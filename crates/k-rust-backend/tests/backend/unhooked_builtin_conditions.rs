//! A condition over a `SortBool` declared without the hook `BOOL.Bool` goes to the solver as an
//! opaque proposition. Such a sort is a sort with domain values and no hook: its values are
//! not SMT-LIB's Booleans (it need not have only `true` and `false`), so no term of it is read as
//! SMT `Bool`. A condition the solver therefore cannot read leaves the step undecided, so the
//! step branches with the condition as its rule predicate; the condition is never refused as
//! untranslatable.
//!
//! A condition that holds a domain value of such a sort, `\dv{SortBool{}}("true")`, holds a
//! hookless literal (`hookless-token-literal`, kk:t440-hookless-token-dv): what the literal
//! denotes is left open, and in the readings where two hookless values are apart the condition
//! may be refuted where its opaque proposition is not. So the query answers that point before it
//! abstracts the condition: in a default-mode scope it takes `distinct-elements`, records it,
//! and answers as the abstraction does; a strict scope stops at the point, and work with no
//! scope leaves the query undecided at the literal. A condition at such a sort that holds no
//! hookless literal is abstracted with no reading in every mode.
#![cfg(feature = "z3")]

use std::sync::Arc;

use k_rust_backend::{
    definition::BackendDefinition,
    open_point::{OpenPoint, OpenPoints, ParameterReading, ReadingMode, ReadingScope},
    rewrite::{
        ExecutionBranchMode, ExecutionOptions, HaltReason, IndeterminateReason, OpenPointAt,
        Pattern, execute_with_solver,
    },
    rule::Predicate,
    smt::{SmtError, SmtSolver, TranslationError, Validity, Z3Solver},
    substitution::Substitution,
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

const POINT: OpenPoint = OpenPoint::HOOKLESS_TOKEN_LITERAL;
const DISTINCT: ParameterReading = ParameterReading {
    parameter: "hookless-token-literal",
    reading: "distinct-elements",
};
/// kk:t400's `one-value` and kk:t397's `functional-axiom`, the pair an end records where its
/// path wrote a `functional{}()` constructor (T400-END).
const END_COUNT: [ParameterReading; 2] =
    [crate::support::ONE_VALUE, crate::support::FUNCTIONAL_AXIOM];

/// `state(X)` rewrites to `done()` where `opaqueEq(X, 0)` equals `\dv{SortBool}("{value}")`.
/// `opaqueEq` is hooked `TEST.eq`, a hook no evaluator computes, so only the solver can decide
/// the condition. `SortBool` carries the hook `BOOL.Bool` when `hooked`, and otherwise only
/// `hasDomainValues`.
fn definition(hooked: bool, value: &str) -> BackendDefinition {
    let bool_sort = if hooked {
        r#"hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]"#
    } else {
        "sort SortBool{} [hasDomainValues{}()]"
    };
    let source = format!(
        r#"[]
        module MAIN
            hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
            {bool_sort}
            sort SortS{{}} []
            hooked-symbol opaqueEq{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("TEST.eq")]
            symbol state{{}}(SortInt{{}}) : SortS{{}}
                [constructor{{}}(), functional{{}}(), injective{{}}()]
            symbol done{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
            axiom{{}} \rewrites{{SortS{{}}}}(
                \and{{SortS{{}}}}(
                    state{{}}(X:SortInt{{}}),
                    \equals{{SortBool{{}}, SortS{{}}}}(
                        opaqueEq{{}}(X:SortInt{{}}, \dv{{SortInt{{}}}}("0")),
                        \dv{{SortBool{{}}}}("{value}")
                    )
                ),
                done{{}}()
            ) [UNIQUE'Unds'ID{{}}("opaque-rule")]
        endmodule []"#
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// `opaqueEq(X, 0) = \dv{SortBool}(value)`, the atom the rule's condition is about.
fn opaque_equals(definition: &BackendDefinition, value: &str) -> Predicate {
    Predicate::Equals(
        internal_term(
            definition,
            r#"opaqueEq{}(X:SortInt{}, \dv{SortInt{}}("0"))"#,
        ),
        internal_term(definition, &format!(r#"\dv{{SortBool{{}}}}("{value}")"#)),
    )
}

/// What a query told and what the scope it ran in recorded: its validity, the readings taken,
/// and the point it stopped at.
type Checked = (
    Result<Validity, SmtError>,
    Vec<ParameterReading>,
    Option<OpenPoints>,
);

/// `known` implies `checked`, asked of `solver` in a `mode` scope, or with no scope open.
fn check(
    solver: &Z3Solver,
    mode: Option<ReadingMode>,
    known: &[Predicate],
    checked: &[Predicate],
) -> Checked {
    let scope = mode.map(ReadingScope::enter);
    let validity = solver
        .check_predicates(known, &Substitution::new(), checked)
        .map_err(|stop| stop.into_cause())
        .expect("the query should not stop");
    let readings = scope
        .as_ref()
        .map(ReadingScope::readings)
        .unwrap_or_default();
    let opened = scope.as_ref().and_then(ReadingScope::opened);
    (validity, readings, opened)
}

/// Whether `validity` is the query left undecided at the hookless literal `\dv{SortBool}(value)`.
fn undecided_at(
    definition: &BackendDefinition,
    validity: &Result<Validity, SmtError>,
    value: &str,
) -> bool {
    let literal = internal_term(definition, &format!(r#"\dv{{SortBool{{}}}}("{value}")"#));
    matches!(
        validity,
        Err(SmtError::Translation(TranslationError::MayDenoteSeveral(term))) if *term == literal
    )
}

/// The query from `known` to `checked` over a hookless `SortBool` whose literal is
/// `\dv{SortBool}(value)`, read in each mode: a default-mode scope answers `expected` and records
/// `distinct-elements` (asked twice, so that a cached answer is read the same); a strict scope
/// stops at the point, taking no reading; with no scope the query is undecided at the literal.
fn assert_query_reads_the_literal(
    definition: &BackendDefinition,
    known: &[Predicate],
    checked: &[Predicate],
    value: &str,
    expected: Validity,
) {
    let solver = Z3Solver::new(definition).unwrap();
    for _ in 0..2 {
        assert_eq!(
            check(&solver, Some(ReadingMode::Default), known, checked),
            (Ok(expected.clone()), vec![DISTINCT], None),
            "default"
        );
    }
    let (validity, readings, opened) = check(&solver, Some(ReadingMode::Strict), known, checked);
    assert!(
        undecided_at(definition, &validity, value),
        "strict: {validity:?}"
    );
    assert_eq!((readings, opened), (vec![], Some(POINT.into())), "strict");
    let (validity, readings, opened) = check(&solver, None, known, checked);
    assert!(
        undecided_at(definition, &validity, value),
        "no scope: {validity:?}"
    );
    assert_eq!((readings, opened), (vec![], None), "no scope");
}

/// One step from `state(X)` under `constraints` in `mode`, stopping at a branch, as an RPC
/// `execute` does: how its leaf halted, and the readings it took.
fn step(
    definition: &BackendDefinition,
    constraints: Vec<Predicate>,
    mode: ReadingMode,
) -> (HaltReason, Vec<ParameterReading>) {
    let solver = Z3Solver::new(definition).unwrap();
    let execution = execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, "state{}(X:SortInt{})"),
            constraints,
        },
        ExecutionOptions {
            max_depth: 1,
            branch_mode: ExecutionBranchMode::StopAtBranch,
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        &solver,
    );
    let leaf = execution
        .leaves
        .last()
        .unwrap_or_else(|| panic!("the step has a leaf: {execution:#?}"));
    (leaf.halt_reason.clone(), leaf.readings())
}

/// Whether `halt` is a branch on `opaque-rule` alone whose rule predicate holds `atom`.
fn branches_on(halt: &HaltReason, atom: &Predicate) -> bool {
    matches!(
        halt,
        HaltReason::Branch { branches, .. }
            if branches.len() == 1
                && branches[0].unique_id == "opaque-rule"
                && branches[0].rule_predicates.contains(atom)
    )
}

/// Whether `halt` is the stop at the hookless point, taking no reading.
fn stops_at_the_point(halt: &HaltReason) -> bool {
    matches!(
        halt,
        HaltReason::Indeterminate(IndeterminateReason::OpenPoint { points, .. }) if *points == POINT
    )
}

/// The condition `opaqueEq(X, 0) = true` at a hookless `SortBool` holds the hookless literal
/// `true`. A default-mode query takes `distinct-elements`, under which the condition may or may
/// not hold (`Contingent`), and the step branches with the equality as its rule predicate,
/// recording the reading: the condition is not refused as untranslatable. A strict query and a
/// strict step stop at the point, taking no reading, since in another reading the opaque
/// proposition's answer is not the condition's.
#[test]
fn an_undecided_condition_over_a_hookless_sort_bool_branches_in_default_mode_and_stops_in_strict() {
    let hookless = definition(false, "true");
    let atom = opaque_equals(&hookless, "true");
    assert_query_reads_the_literal(
        &hookless,
        &[],
        std::slice::from_ref(&atom),
        "true",
        Validity::Contingent,
    );

    let (halt, readings) = step(&hookless, Vec::new(), ReadingMode::Default);
    assert!(branches_on(&halt, &atom), "{halt:#?}");
    assert_eq!(readings, [DISTINCT]);
    let (halt, readings) = step(&hookless, Vec::new(), ReadingMode::Strict);
    assert!(stops_at_the_point(&halt), "strict: {halt:#?}");
    assert_eq!(readings, []);
}

/// Where `opaqueEq(X, 0)` is known not to be `true`, the condition `opaqueEq(X, 0) = false`
/// follows only if `false` is the sort's one other value. At a `SortBool` hooked `BOOL.Bool` it
/// is, so the solver decides the condition (`Valid`) and the rule applies without branching, in
/// every mode and taking no reading. At a hookless `SortBool` the sort may hold other values even
/// where its two literals are apart, so the condition is undecided: a default-mode query reads
/// each atom over that sort as an opaque proposition, never as SMT `Bool`, answers `Contingent`,
/// and the step branches, recording `distinct-elements`; a strict query and step stop at the
/// point.
#[test]
fn a_hookless_sort_bool_is_not_read_as_two_valued_and_a_hooked_one_is() {
    for hooked in [true, false] {
        let definition = definition(hooked, "false");
        let not_true = Predicate::Not(Arc::new(opaque_equals(&definition, "true")));
        let is_false = opaque_equals(&definition, "false");
        let known = std::slice::from_ref(&not_true);
        let checked = std::slice::from_ref(&is_false);
        if hooked {
            let solver = Z3Solver::new(&definition).unwrap();
            for mode in [Some(ReadingMode::Default), Some(ReadingMode::Strict), None] {
                assert_eq!(
                    check(&solver, mode, known, checked),
                    (Ok(Validity::Valid), vec![], None),
                    "hooked: {mode:?}"
                );
            }
            // The rule applies unconditionally, reading nothing of the hookless point. Its
            // successor `done()` is a `functional{}()` constructor the rule wrote that no
            // one-value sentence speaks of, and two claims rest on its count (T400-END): under
            // `StopAtBranch` that the one candidate is the state's one successor, no branch (a
            // step's), and that the depth-bound leaf's elements are each reached (the end's). A
            // default-mode run records the pair at the leaf; a strict one stops at the first,
            // at the step, naming the pair's two points together (ruling a8 2026-12-02: either
            // reading suffices, so the stop is the joint set, `open_point::answer_either`).
            let (halt, readings) = step(&definition, vec![not_true.clone()], ReadingMode::Default);
            assert!(
                matches!(halt, HaltReason::DepthBound { open: None }),
                "hooked: the rule applies unconditionally: {halt:#?}"
            );
            assert_eq!(readings, END_COUNT, "hooked: default");
            let (halt, readings) = step(&definition, vec![not_true.clone()], ReadingMode::Strict);
            assert!(
                matches!(
                    &halt,
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint {
                        points,
                        at: OpenPointAt::Step,
                        ..
                    }) if *points == OpenPoints::of([
                        OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING,
                        OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT,
                    ]).expect("two points")
                ),
                "hooked: the one successor's count stops the step: {halt:#?}"
            );
            assert_eq!(readings, [], "hooked: strict");
        } else {
            assert_query_reads_the_literal(
                &definition,
                known,
                checked,
                "true",
                Validity::Contingent,
            );
            let (halt, readings) = step(&definition, vec![not_true.clone()], ReadingMode::Default);
            assert!(branches_on(&halt, &is_false), "hookless: {halt:#?}");
            assert_eq!(readings, [DISTINCT]);
            let (halt, readings) = step(&definition, vec![not_true.clone()], ReadingMode::Strict);
            assert!(stops_at_the_point(&halt), "hookless, strict: {halt:#?}");
            assert_eq!(readings, []);
        }
    }
}

/// `false` as a predicate (`Predicate::Term`, as a term-level conjunction's conjunct is read)
/// states that it is the Boolean `true`. At a `SortBool` hooked `BOOL.Bool` it is the Boolean
/// `false`, so its negation is valid in every mode, taking no reading. At a hookless `SortBool`
/// the text `false` is no Boolean, and the solver never reads it as SMT `false`: the predicate
/// holds a hookless literal, so a default-mode query takes `distinct-elements`, records it, and
/// answers as the opaque proposition does (`Contingent`, not `Valid`); a strict query stops at
/// the point, and with no scope the query is undecided at the literal.
#[test]
fn a_hookless_sort_bool_literal_as_a_predicate_is_never_the_smt_false() {
    for hooked in [true, false] {
        let definition = definition(hooked, "false");
        let literal = internal_term(&definition, r#"\dv{SortBool{}}("false")"#);
        let negation = Predicate::Not(Arc::new(Predicate::Term(literal)));
        let checked = std::slice::from_ref(&negation);
        if hooked {
            let solver = Z3Solver::new(&definition).unwrap();
            for mode in [Some(ReadingMode::Default), Some(ReadingMode::Strict), None] {
                assert_eq!(
                    check(&solver, mode, &[], checked),
                    (Ok(Validity::Valid), vec![], None),
                    "{mode:?}"
                );
            }
        } else {
            assert_query_reads_the_literal(
                &definition,
                &[],
                checked,
                "false",
                Validity::Contingent,
            );
        }
    }
}

/// The contrast: `opaqueEq(X, 0) = opaqueEq(X, 1)` is a condition at the hookless `SortBool` that
/// holds no hookless literal. It is abstracted as an opaque proposition that rests on no reading
/// of the point: every mode answers `Contingent`, taking no reading and stopping nowhere.
#[test]
fn a_hookless_sort_bool_condition_without_a_literal_is_opaque_and_reads_nothing() {
    let hookless = definition(false, "true");
    let atom = Predicate::Equals(
        internal_term(&hookless, r#"opaqueEq{}(X:SortInt{}, \dv{SortInt{}}("0"))"#),
        internal_term(&hookless, r#"opaqueEq{}(X:SortInt{}, \dv{SortInt{}}("1"))"#),
    );
    let solver = Z3Solver::new(&hookless).unwrap();
    for mode in [Some(ReadingMode::Default), Some(ReadingMode::Strict), None] {
        assert_eq!(
            check(&solver, mode, &[], std::slice::from_ref(&atom)),
            (Ok(Validity::Contingent), vec![], None),
            "{mode:?}"
        );
    }
}
