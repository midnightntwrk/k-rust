//! A condition over a `SortBool` declared without the hook `BOOL.Bool` goes to the solver as an
//! opaque proposition. Such a sort is a sort with domain values and no hook: its values are
//! not SMT-LIB's Booleans (it need not have only `true` and `false`), so no term of it is read as
//! SMT `Bool`. A condition the solver therefore cannot read leaves the step undecided, so the
//! step branches with the condition as its rule predicate; the condition is never refused and
//! the step is never aborted for it.
#![cfg(feature = "z3")]

use std::sync::Arc;

use k_rust_backend::{
    definition::BackendDefinition,
    rewrite::{ExecutionBranchMode, ExecutionOptions, HaltReason, Pattern, execute_with_solver},
    rule::Predicate,
    smt::{SmtSolver, Validity, Z3Solver},
    substitution::Substitution,
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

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

/// One step from `state(X)` under `constraints`, stopping at a branch, as an RPC `execute` does.
fn step(definition: &BackendDefinition, constraints: Vec<Predicate>) -> HaltReason {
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
            ..ExecutionOptions::default()
        },
        &solver,
    );
    let leaf = execution
        .leaves
        .last()
        .unwrap_or_else(|| panic!("the step has a leaf: {execution:#?}"));
    leaf.halt_reason.clone()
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

/// The condition `opaqueEq(X, 0) = true` at a hookless `SortBool` is an equality of hookless
/// values that nothing decides: the solver is asked, answers that the condition may or may not
/// hold (`Contingent`), and the step branches with the equality as its rule predicate. It is
/// not refused as untranslatable, which would abort the step.
#[test]
fn an_undecided_condition_over_a_hookless_sort_bool_branches_and_is_not_refused() {
    let hookless = definition(false, "true");
    let atom = opaque_equals(&hookless, "true");
    let solver = Z3Solver::new(&hookless).unwrap();
    let validity = solver
        .check_predicates(&[], &Substitution::new(), std::slice::from_ref(&atom))
        .map_err(|stop| stop.into_cause())
        .expect("the query should not stop");
    assert_eq!(validity, Ok(Validity::Contingent), "{atom:?}");

    let halt = step(&hookless, Vec::new());
    assert!(branches_on(&halt, &atom), "{halt:#?}");
}

/// Where `opaqueEq(X, 0)` is known not to be `true`, the condition `opaqueEq(X, 0) = false`
/// follows only if `false` is the sort's one other value. At a `SortBool` hooked `BOOL.Bool` it
/// is, so the solver decides the condition (`Valid`) and the rule applies without branching. At
/// a hookless `SortBool` the sort may hold other values, so the condition is undecided: the
/// solver reads each atom over that sort as an opaque proposition, never as SMT `Bool`, answers
/// `Contingent`, and the step branches. Neither is refused.
#[test]
fn a_hookless_sort_bool_is_not_read_as_two_valued_and_a_hooked_one_is() {
    for hooked in [true, false] {
        let definition = definition(hooked, "false");
        let not_true = Predicate::Not(Arc::new(opaque_equals(&definition, "true")));
        let is_false = opaque_equals(&definition, "false");
        let solver = Z3Solver::new(&definition).unwrap();
        let validity = solver
            .check_predicates(
                std::slice::from_ref(&not_true),
                &Substitution::new(),
                std::slice::from_ref(&is_false),
            )
            .map_err(|stop| stop.into_cause())
            .expect("the query should not stop");
        let expected = if hooked {
            Validity::Valid
        } else {
            Validity::Contingent
        };
        assert_eq!(validity, Ok(expected), "hooked: {hooked}");

        let halt = step(&definition, vec![not_true]);
        if hooked {
            assert!(
                matches!(halt, HaltReason::DepthBound),
                "hooked: the rule applies unconditionally: {halt:#?}"
            );
        } else {
            assert!(branches_on(&halt, &is_false), "hookless: {halt:#?}");
        }
    }
}
