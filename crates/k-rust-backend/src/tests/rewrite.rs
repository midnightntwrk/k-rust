//! Crate-internal contracts of `crate::rewrite` (`pub(crate)` entry points).

use k_rust_kore::kore::parser::{parse_definition, parse_pattern};
use std::sync::Arc;

use crate::{
    definition::{BackendDefinition, constructor_head},
    rewrite::*,
    rule::Predicate,
    simplify::SimplificationOptions,
    smt::NoSolver,
    term::{Sort, Term, Variable},
};

fn existential_equality(bound: &str, free: &str) -> Predicate {
    let sort = Sort::simple("SortS");
    let bound = Variable::new(bound, sort);
    Predicate::Exists(
        bound.clone(),
        Arc::new(Predicate::Equals(
            Term::variable(bound),
            Term::variable(Variable::new(free, sort)),
        )),
    )
}

#[test]
fn recognizes_alpha_equivalent_applicability_exclusions() {
    let excluded = Predicate::Not(Arc::new(existential_equality("Fresh!0", "State")));
    let retried = Predicate::Not(Arc::new(existential_equality("Fresh!1", "State")));
    let different_free_variable =
        Predicate::Not(Arc::new(existential_equality("Fresh!1", "Other")));

    assert!(conjunctively_contains_alpha_equivalent(
        &[Predicate::And(vec![Predicate::True, excluded].into())],
        &retried,
    ));
    assert!(!conjunctively_contains_alpha_equivalent(
        &[different_free_variable],
        &retried,
    ));
}

/// `SortS` carries a hook the backend does not know: the tests read its literals as values,
/// each one element, apart from the others by its text.
fn definition(axioms: &str) -> BackendDefinition {
    let source = format!(
        r#"[]
            module MAIN
                hooked-sort SortS{{}} [hook{{}}("BOX.Box"), hasDomainValues{{}}()]
                sort SortC{{}} []
                symbol wrap{{}}(SortS{{}}) : SortC{{}}
                    [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol done{{}}(SortS{{}}) : SortC{{}}
                    [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol injectiveFunction{{}}(SortS{{}}) : SortS{{}}
                    [function{{}}(), total{{}}(), injective{{}}()]
                {axioms}
            endmodule []"#
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// `f(a)` and `g(a)`, ground applications of two anywhere heads with no equation, under the
/// constructor `cell`. With the heads rigid (`functional{}()` beside `anywhere{}()`), once the
/// simplifier has certified both as normal forms they are two values, so `cell(f(a)) = cell(g(a))`
/// is false. Re-expected for the plain heads (`anywhere{}()`, `injective{}()`, beside a one-value
/// sentence) under the never-rigid ruling: `anywhere{}()` adds no sentence (`kk:t490`), so no
/// normal form of a plain head is apart from another one and the ground equality stays unknown.
/// The other verdicts are the same under both declarations.
#[test]
fn ground_normalized_inequality_is_decided_but_symbolic_inequality_is_not() {
    for (attributes, rigid) in [
        ("functional{}(), anywhere{}(), injective{}()", true),
        ("anywhere{}(), injective{}()", false),
    ] {
        ground_inequality_case(attributes, rigid);
    }
}

fn ground_inequality_case(attributes: &str, rigid: bool) {
    let syntax = parse_definition(
        &r#"[]
            module MAIN
                hooked-sort SortValue{} [hook{}("BOX.Box"), hasDomainValues{}()]
                sort SortCell{} []
                symbol f{}(SortValue{}) : SortValue{} [ATTRIBUTES]
                axiom{R} \exists{R}(Val:SortValue{}, \equals{SortValue{}, R}(f{}(X0:SortValue{}), Val:SortValue{})) []
                symbol g{}(SortValue{}) : SortValue{} [ATTRIBUTES]
                axiom{R} \exists{R}(Val:SortValue{}, \equals{SortValue{}, R}(g{}(X0:SortValue{}), Val:SortValue{})) []
                symbol cell{}(SortValue{}) : SortCell{} [constructor{}(), total{}(), injective{}()]
            endmodule []"#
            .replace("ATTRIBUTES", attributes),
    )
    .expect("ground inequality definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN")
        .expect("ground inequality definition should internalize");
    for head in ["f", "g"] {
        let head_attributes = &definition.symbols()[head].attributes;
        assert_eq!(
            head_attributes.head_role(),
            crate::term::HeadRole::EquationHead
        );
        assert_eq!(head_attributes.has_rigid_normal_forms(), rigid, "{head}");
    }
    let term = |source: &str| {
        definition
            .internalize_term(&parse_pattern(source).unwrap(), &[])
            .unwrap()
    };
    let normalized = |source: &str| {
        crate::simplify::simplify(&definition, &term(source), SimplificationOptions::default())
            .expect("no stop is armed")
            .unwrap()
            .term
    };
    let value = r#"\dv{SortValue{}}("a")"#;
    let left = format!("cell{{}}(f{{}}({value}))");
    let right = format!("cell{{}}(g{{}}({value}))");
    let ground = Predicate::Equals(normalized(&left), normalized(&right));
    // The same ground terms before the simplifier certified `f(a)` and `g(a)` as normal forms:
    // their shape alone does not show that no equation rewrites them (an anywhere equation
    // `f(X) = g(X)` would make them equal).
    let unnormalized = Predicate::Equals(term(&left), term(&right));
    let constructors = Predicate::Equals(
        term(&format!("cell{{}}({value})")),
        term(r#"cell{}(\dv{SortValue{}}("b"))"#),
    );
    let symbolic = Predicate::Equals(
        term("cell{}(f{}(X:SortValue{}))"),
        term(&format!("cell{{}}(g{{}}({value}))")),
    );

    let ground_truth = if rigid { Truth::False } else { Truth::Unknown };
    assert_eq!(predicates_truth(&[ground]), ground_truth, "rigid {rigid}");
    assert_eq!(predicates_truth(&[unnormalized]), Truth::Unknown);
    assert_eq!(predicates_truth(&[constructors]), Truth::False);
    assert_eq!(predicates_truth(&[symbolic]), Truth::Unknown);
}

#[test]
fn rejects_exclusions_covering_a_finite_constructor_sort() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortS{} []
                symbol a{}() : SortS{} [constructor{}()]
                symbol b{}() : SortS{} [constructor{}()]
                symbol c{}() : SortS{} [constructor{}()]
                axiom{} \or{SortS{}}(
                    a{}(),
                    \or{SortS{}}(b{}(), c{}(), \bottom{SortS{}}())
                ) [constructor{}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let variable = Term::variable(Variable::new("X", Sort::simple("SortS")));
    let excluded = ["a", "b", "c"]
        .into_iter()
        .map(|name| {
            let constructor = definition
                .internalize_term(&parse_pattern(&format!("{name}{{}}()")).unwrap(), &[])
                .unwrap();
            Predicate::Not(Arc::new(Predicate::Equals(variable.clone(), constructor)))
        })
        .collect::<Vec<_>>();

    assert!(!violates_finite_constructor_domain(
        &definition,
        &excluded[..2]
    ));
    assert!(violates_finite_constructor_domain(&definition, &excluded));
}

#[test]
fn omitted_constructor_prevents_a_finite_constructor_domain() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortS{} []
                symbol a{}() : SortS{} [constructor{}()]
                symbol b{}() : SortS{} [constructor{}()]
                axiom{} \or{SortS{}}(a{}(), \bottom{SortS{}}()) [constructor{}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let variable = Term::variable(Variable::new("X", Sort::simple("SortS")));
    let excluded = Predicate::Not(Arc::new(Predicate::Equals(
        variable,
        internal_term(&definition, "a{}()"),
    )));

    assert!(
        definition
            .finite_constructor_heads(&Sort::simple("SortS"))
            .is_none()
    );
    assert!(!violates_finite_constructor_domain(
        &definition,
        &[excluded]
    ));
}

#[test]
fn polymorphic_equation_head_prevents_a_finite_constructor_domain() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortFoo{} []
                symbol g{}() : SortFoo{} [constructor{}()]
                symbol wrap{S}(S) : S [anywhere{}(), functional{}()]
                axiom{} \or{SortFoo{}}(g{}(), \bottom{SortFoo{}}()) [constructor{}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");

    assert!(
        definition
            .finite_constructor_heads(&Sort::simple("SortFoo"))
            .is_none()
    );
}

#[test]
fn complete_parameterized_result_has_its_instance_constructor_head() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortBox{W} []
                sort SortA{} []
                symbol a{}() : SortA{} [constructor{}()]
                symbol box{W}(W) : SortBox{W} [constructor{}()]
                axiom{} \or{SortBox{SortA{}}}(
                    \exists{SortBox{SortA{}}}(X0:SortA{}, box{SortA{}}(X0:SortA{})),
                    \bottom{SortBox{SortA{}}}()
                ) [constructor{}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let instance = internal_term(&definition, "box{SortA{}}(a{}())");
    let domain = definition
        .finite_constructor_heads(&instance.sort())
        .expect("the axiom lists every constructor instance of SortBox{SortA{}}");

    assert!(domain.contains(&constructor_head(&instance).unwrap()));
}

#[test]
fn omitted_parameterized_constructor_prevents_a_finite_constructor_domain() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortBox{W} []
                sort SortA{} []
                symbol a{}() : SortA{} [constructor{}()]
                symbol box{W}(W) : SortBox{W} [constructor{}()]
                symbol other{}() : SortBox{SortA{}} [constructor{}()]
                axiom{} \or{SortBox{SortA{}}}(
                    other{}(), \bottom{SortBox{SortA{}}}()
                ) [constructor{}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let other = internal_term(&definition, "other{}()");

    assert!(definition.finite_constructor_heads(&other.sort()).is_none());
}

#[test]
fn repeated_result_parameters_must_match_consistently_for_finite_domains() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortPair{L, R} []
                sort SortA{} []
                sort SortB{} []
                symbol repeated{W}(W) : SortPair{W, W} [constructor{}()]
                symbol unequal{}() : SortPair{SortA{}, SortB{}} [constructor{}()]
                symbol equal{}() : SortPair{SortA{}, SortA{}} [constructor{}()]
                axiom{} \or{SortPair{SortA{}, SortB{}}}(
                    unequal{}(), \bottom{SortPair{SortA{}, SortB{}}}()
                ) [constructor{}()]
                axiom{} \or{SortPair{SortA{}, SortA{}}}(
                    equal{}(), \bottom{SortPair{SortA{}, SortA{}}}()
                ) [constructor{}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let unequal = internal_term(&definition, "unequal{}()");
    let equal = internal_term(&definition, "equal{}()");

    assert!(
        definition
            .finite_constructor_heads(&unequal.sort())
            .is_some()
    );
    assert!(definition.finite_constructor_heads(&equal.sort()).is_none());
}

#[test]
fn unbound_constructor_parameter_prevents_a_finite_constructor_domain() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortBox{W} []
                sort SortA{} []
                symbol open{W, V}(W) : SortBox{W} [constructor{}()]
                axiom{} \or{SortBox{SortA{}}}(
                    \exists{SortBox{SortA{}}}(
                        X0:SortA{}, open{SortA{}, SortA{}}(X0:SortA{})
                    ),
                    \bottom{SortBox{SortA{}}}()
                ) [constructor{}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let instance = internal_term(&definition, "open{SortA{}, SortA{}}(X0:SortA{})");

    assert!(
        definition
            .finite_constructor_heads(&instance.sort())
            .is_none()
    );
}

#[test]
fn rejects_exclusions_covering_parameterized_constructor_families() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortElement{} []
                sort SortList{} []
                symbol a{}() : SortElement{} [constructor{}()]
                symbol nil{}() : SortList{} [constructor{}()]
                symbol cons{}(SortElement{}, SortList{}) : SortList{} [constructor{}()]
                symbol unknown{}() : SortList{} [function{}(), total{}()]
                axiom{} \or{SortList{}}(
                    nil{}(),
                    \exists{SortList{}}(
                        E:SortElement{},
                        \exists{SortList{}}(
                            T:SortList{},
                            cons{}(E:SortElement{}, T:SortList{})
                        )
                    ),
                    \bottom{SortList{}}()
                ) [constructor{}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let list = Term::variable(Variable::new("L", Sort::simple("SortList")));
    let nil = internal_term(&definition, "nil{}()");
    let element = Variable::new("E0", Sort::simple("SortElement"));
    let tail = Variable::new("T1", Sort::simple("SortList"));
    let cons = internal_term(&definition, "cons{}(E0:SortElement{}, T1:SortList{})");
    let excludes_nil = Predicate::Not(Arc::new(Predicate::Equals(list.clone(), nil)));
    let excludes_every_cons = Predicate::Not(Arc::new(Predicate::Exists(
        element,
        Arc::new(Predicate::Exists(
            tail,
            Arc::new(Predicate::Equals(list.clone(), cons.clone())),
        )),
    )));
    let excludes_one_cons = Predicate::Not(Arc::new(Predicate::Equals(list, cons)));

    assert!(!violates_finite_constructor_domain(
        &definition,
        &[excludes_nil.clone(), excludes_one_cons],
    ));
    assert!(violates_finite_constructor_domain(
        &definition,
        &[excludes_nil, excludes_every_cons],
    ));

    let list = Term::variable(Variable::new("L2", Sort::simple("SortList")));
    let nil = internal_term(&definition, "nil{}()");
    for one_cons in [
        "cons{}(a{}(), nil{}())",
        "cons{}(E1:SortElement{}, nil{}())",
    ] {
        assert!(!violates_finite_constructor_domain(
            &definition,
            &[
                Predicate::Not(Arc::new(Predicate::Equals(list.clone(), nil.clone()))),
                Predicate::Not(Arc::new(Predicate::Equals(
                    list.clone(),
                    internal_term(&definition, one_cons),
                ))),
            ],
        ));
    }

    let unknown = internal_term(&definition, "unknown{}()");
    let nil = internal_term(&definition, "nil{}()");
    let element = Variable::new("E2", Sort::simple("SortElement"));
    let tail = Variable::new("T3", Sort::simple("SortList"));
    let cons = internal_term(&definition, "cons{}(E2:SortElement{}, T3:SortList{})");
    assert!(violates_finite_constructor_domain(
        &definition,
        &[
            Predicate::Not(Arc::new(Predicate::Equals(unknown.clone(), nil))),
            Predicate::Not(Arc::new(Predicate::Exists(
                element,
                Arc::new(Predicate::Exists(
                    tail,
                    Arc::new(Predicate::Equals(unknown, cons)),
                )),
            ))),
        ],
    ));
}

#[test]
fn a_ground_constructor_value_does_not_exclude_its_constructor_head() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                sort SortCell{} []
                symbol f{}(SortS{}) : SortS{}
                    [function{}(), total{}(), no-evaluators{}()]
                symbol cell{}(SortS{}) : SortCell{} [constructor{}()]
                axiom{} \or{SortCell{}}(
                    \exists{SortCell{}}(X:SortS{}, cell{}(X:SortS{})),
                    \bottom{SortCell{}}()
                ) [constructor{}()]
            endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let left = internal_term(&definition, r#"cell{}(f{}(\dv{SortS{}}("a")))"#);
    let right = internal_term(&definition, r#"cell{}(f{}(\dv{SortS{}}("b")))"#);

    assert!(!violates_finite_constructor_domain(
        &definition,
        &[Predicate::Not(Arc::new(Predicate::Equals(left, right)))],
    ));
}

fn internal_term(definition: &BackendDefinition, source: &str) -> Term {
    let syntax = parse_pattern(source).expect("term should parse");
    definition
        .internalize_term(&syntax, &[])
        .expect("term should internalize")
}

#[test]
fn rhs_disjunction_branches_in_all_and_any_modes() {
    let definition = definition(
        r#"
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(\dv{SortS{}}("start")),
                    \top{SortC{}}()
                ),
                \or{SortC{}}(
                    wrap{}(\dv{SortS{}}("left")),
                    wrap{}(\dv{SortS{}}("right"))
                )
            ) [label{}("split-rhs")]
            "#,
    );
    let subject = Pattern {
        term: internal_term(&definition, r#"wrap{}(\dv{SortS{}}("start"))"#),
        constraints: Vec::new(),
    };

    for mode in [ExecutionMode::All, ExecutionMode::Any] {
        let mut fresh = crate::fresh::FreshCounter::default();
        let result = rewrite_step_with_mode(
            &definition,
            &subject,
            &mut fresh,
            SimplificationOptions::default(),
            &NoSolver,
            mode,
            false,
        )
        .expect("no stop is armed");
        let RewriteResult::Branch { branches, .. } = result else {
            panic!("RHS disjunction should branch in {mode:?}: {result:?}");
        };
        assert_eq!(branches.len(), 2);
        let rendered = branches
            .iter()
            .map(|branch| crate::externalize::constrained_pattern(&branch.pattern).to_string())
            .collect::<Vec<_>>();
        assert!(rendered.iter().any(|pattern| pattern.contains("left")));
        assert!(rendered.iter().any(|pattern| pattern.contains("right")));
    }
}

#[cfg(feature = "z3")]
#[test]
fn requires_definedness_unless_the_configuration_is_assumed_defined() {
    let definition = definition(
        r#"
            symbol partial{}(SortS{}) : SortS{} [function{}()]
            axiom{} \rewrites{SortC{}}(
                \and{SortC{}}(
                    wrap{}(X:SortS{}),
                    \top{SortC{}}()
                ),
                done{}(\dv{SortS{}}("done"))
            ) [label{}("variable-match")]
            "#,
    );
    let function = internal_term(&definition, r#"partial{}(\dv{SortS{}}("value"))"#);
    let subject = Pattern {
        term: internal_term(&definition, r#"wrap{}(partial{}(\dv{SortS{}}("value")))"#),
        constraints: Vec::new(),
    };
    let solver = crate::smt::Z3Solver::new(&definition).unwrap();
    let mut fresh = crate::fresh::FreshCounter::default();

    let RewriteResult::Branch {
        branches,
        remainder: Some(remainder),
        ..
    } = rewrite_step_with_solver(&definition, &subject, &mut fresh, &solver)
        .expect("no stop is armed")
    else {
        panic!("partial-function binding should retain applied and undefined branches");
    };
    let [branch] = branches.as_slice() else {
        panic!("expected one conditionally defined match, found {branches:?}");
    };
    assert_eq!(
        branch.pattern.term,
        internal_term(&definition, r#"done{}(\dv{SortS{}}("done"))"#)
    );
    assert_eq!(
        branch.pattern.constraints,
        [Predicate::Ceil(function.clone())]
    );
    assert_eq!(
        remainder.pattern.constraints,
        [Predicate::Not(Arc::new(Predicate::Ceil(function.clone())))]
    );
    assert_eq!(
        branch.substitution.values().collect::<Vec<_>>(),
        [&function]
    );

    let mut fresh = crate::fresh::FreshCounter::default();
    let RewriteResult::Finished(assumed_defined) = rewrite_step_with_mode(
        &definition,
        &subject,
        &mut fresh,
        SimplificationOptions::default(),
        &solver,
        ExecutionMode::All,
        true,
    )
    .expect("no stop is armed") else {
        panic!("the defined configuration should rewrite without a side branch");
    };
    assert_eq!(
        assumed_defined.pattern.term,
        internal_term(&definition, r#"done{}(\dv{SortS{}}("done"))"#)
    );
    assert!(assumed_defined.pattern.constraints.is_empty());
}

/// OMCHECK probe (krust-overmember3 df5b9b8c8d's matcher part, at the step). Over the text of
/// `tests/fixtures/overload-members-no-one-way.kore` with the rule
/// `top(p(X, a)) => res(X)` at `top(p(one, a))`: `p` is a member of the family {g, p, s} with no
/// written form F3 and no `injective{}()`, so that `X = one` is the only match, and the step's
/// one successor `res(one)` its whole successor set, rests on `p`'s injectivity, whose only
/// ground here is kk:t407-overload-uncovered's `overload-equal` (T407SELF, KCore 2026-12-04).
/// So the step is complete in default mode recording `overload-equal`; strict mode stops at
/// overload-uncovered-arguments; outside every scope it is neither complete nor stuck (either
/// would be a value resting on no reading taken).
#[test]
fn a_member_match_completes_a_step_only_on_its_injectivity_ground() {
    use crate::open_point::{ReadingMode, ReadingScope};
    let source = r#"[]
        module MAIN
          sort SortInt{} []
          sort SortKey{} []
          sort SortExp{} []
          sort SortTag{} []
          sort SortState{} []
          symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
          symbol one{}() : SortInt{} [constructor{}(), functional{}()]
          symbol key{}() : SortKey{} [constructor{}(), functional{}()]
          symbol c{}() : SortExp{} [constructor{}(), functional{}()]
          symbol a{}() : SortTag{} [constructor{}(), functional{}()]
          symbol b{}() : SortTag{} [constructor{}(), functional{}()]
          symbol g{}(SortExp{}, SortTag{}) : SortExp{} [constructor{}(), functional{}(), injective{}()]
          symbol p{}(SortInt{}, SortTag{}) : SortExp{} [constructor{}(), functional{}()]
          symbol s{}(SortKey{}, SortTag{}) : SortExp{} [constructor{}(), functional{}(), injective{}()]
          symbol k{}(SortExp{}, SortTag{}) : SortExp{} [constructor{}(), functional{}()]
          symbol top{}(SortExp{}) : SortState{} [constructor{}(), functional{}()]
          symbol res{}(SortInt{}) : SortState{} [constructor{}(), functional{}()]
          axiom{R} \exists{R}(V:SortExp{}, \equals{SortExp{}, R}(V:SortExp{}, inj{SortInt{}, SortExp{}}(F:SortInt{})))
              [subsort{SortInt{}, SortExp{}}()]
          axiom{R} \exists{R}(V:SortExp{}, \equals{SortExp{}, R}(V:SortExp{}, inj{SortKey{}, SortExp{}}(F:SortKey{})))
              [subsort{SortKey{}, SortExp{}}()]
          axiom{R} \equals{SortExp{}, R}(g{}(inj{SortInt{}, SortExp{}}(X:SortInt{}), Z:SortTag{}), p{}(X:SortInt{}, Z:SortTag{}))
              [symbol-overload{}(g{}(), p{}())]
          axiom{R} \equals{SortExp{}, R}(g{}(inj{SortKey{}, SortExp{}}(X:SortKey{}), Z:SortTag{}), s{}(X:SortKey{}, Z:SortTag{}))
              [symbol-overload{}(g{}(), s{}())]
          axiom{} \rewrites{SortState{}}(
              \and{SortState{}}(top{}(p{}(X:SortInt{}, a{}())), \top{SortState{}}()),
              res{}(X:SortInt{})
          ) [label{}("member-match")]
        endmodule []"#;
    let syntax = parse_definition(source).expect("the definition parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let subject = Pattern {
        term: internal_term(&definition, "top{}(p{}(one{}(), a{}()))"),
        constraints: Vec::new(),
    };
    let mut got = Vec::new();
    for mode in [None, Some(ReadingMode::Default), Some(ReadingMode::Strict)] {
        let scope = mode.map(ReadingScope::enter);
        let mut fresh = crate::fresh::FreshCounter::default();
        let result = rewrite_step(&definition, &subject, &mut fresh);
        let (readings, opened) = scope
            .as_ref()
            .map(|scope| {
                (
                    scope
                        .readings()
                        .iter()
                        .map(|reading| format!("{}#{}", reading.parameter, reading.reading))
                        .collect::<Vec<_>>(),
                    scope.opened().map(|points| {
                        points
                            .iter()
                            .map(|point| point.parameter_name().to_owned())
                            .collect::<Vec<_>>()
                    }),
                )
            })
            .unwrap_or_default();
        drop(scope);
        let outcome = match &result {
            Err(_) => "stop",
            Ok(RewriteResult::Finished(_)) => "finished",
            Ok(RewriteResult::Stuck(_)) => "stuck",
            Ok(RewriteResult::Branch { .. }) => "branch",
            Ok(RewriteResult::Indeterminate { .. }) => "indeterminate",
            Ok(_) => "other",
        };
        got.push((mode, outcome, readings, opened));
    }
    let [unscoped, default, strict] = got.as_slice() else {
        unreachable!()
    };
    let ok = !matches!(unscoped.1, "finished" | "stuck")
        && default.1 == "finished"
        && default
            .2
            .iter()
            .any(|reading| reading == "overload-uncovered-arguments#overload-equal")
        && !matches!(strict.1, "finished" | "stuck")
        && strict.3.as_ref().is_some_and(|points| {
            points
                .iter()
                .any(|point| point == "overload-uncovered-arguments")
        });
    assert!(ok, "{got:?}");
}
