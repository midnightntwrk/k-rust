//! A ground overloaded list case executes to one leaf without symbolic recovery.

#![cfg(all(feature = "measure", feature = "z3"))]

use k_rust_backend::{
    definition::BackendDefinition,
    rewrite::{ExecutionOptions, HaltReason, Pattern, execute_with_solver},
    simplify::SimplificationError,
    smt::Z3Solver,
};
use k_rust_kore::{
    kore::parser::{parse_definition, parse_pattern},
    measure::{Counter, Snapshot, snapshot},
};

const OVERLOADED_LIST_OWISE: &str = include_str!("fixtures/overloaded-list-owise.kore");

fn definition_in(source: &str, module: &str) -> BackendDefinition {
    let syntax = parse_definition(source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, module).expect("definition should internalize")
}

fn pattern(definition: &BackendDefinition, source: &str) -> Pattern {
    definition
        .admit_unverified(&parse_pattern(source).expect("pattern should parse"), &[])
        .internalize_pattern()
        .expect("pattern should internalize")
}

fn nonzero(snapshot: &Snapshot) -> Vec<(&'static str, u64)> {
    snapshot.iter().filter(|(_, value)| *value > 0).collect()
}

fn measured<T>(work: impl FnOnce() -> T) -> (T, Snapshot) {
    let before = snapshot();
    let result = work();
    (result, snapshot().delta(&before))
}

/// `state(getMatchingAux(.Bottoms, (1, .Bottoms)))` is left as it is, in one leaf, without a
/// branch, an indeterminate recovery or an SMT query.
///
/// Moved: stepped once to `failed()` before (cause: OVLTOP-3b, 7f61c16189; KCore's ruling Q-O8).
/// The fixture's nil and cons families are unclean, and the refutations of `getMatchingAux`'s
/// positive equations would rest on overload-equal (`overload-uncovered-arguments`), which
/// holds of a clean family alone: the application is left unevaluated and the run halts at that
/// point before any rule applies. That commit re-expected the twin
/// `blocked_total_function_does_not_narrow_a_ground_configuration` in
/// `tests/backend/overloaded_list_owise.rs`.
#[test]
fn ground_nil_cons_case_selection_does_not_branch_or_query_smt() {
    let definition = definition_in(OVERLOADED_LIST_OWISE, "OVERLOADED-LIST-OWISE");
    let solver = Z3Solver::new(&definition).unwrap();
    let initial = pattern(
        &definition,
        "state{}(getMatchingAux{}(inj{SortBottoms{}, SortExps{}}(dotBottoms{}()), vals{}(one{}(), inj{SortBottoms{}, SortVals{}}(dotBottoms{}()))))",
    );
    let initial_term = initial.term.clone();
    let (result, delta) = measured(|| {
        execute_with_solver(
            &definition,
            initial,
            ExecutionOptions {
                max_depth: 1,
                ..ExecutionOptions::default()
            },
            &solver,
        )
    });
    eprintln!("ground nil/cons: {:?}", nonzero(&delta));
    for leaf in &result.leaves {
        eprintln!(
            "overloaded list leaf: depth={} constraints={} halt={:?}",
            leaf.depth,
            leaf.pattern.constraints.len(),
            leaf.halt_reason
        );
    }
    assert_eq!(result.leaves.len(), 1, "{result:#?}");
    assert_eq!(result.leaves[0].depth, 0);
    assert_eq!(result.leaves[0].pattern.term, initial_term);
    assert!(
        matches!(
            &result.leaves[0].halt_reason,
            HaltReason::Simplification(SimplificationError::OpenPoint { points, .. })
                if points.to_string() == "overload-uncovered-arguments"
        ),
        "{:?}",
        result.leaves[0].halt_reason
    );
    assert_eq!(delta.get(Counter::RewriteRulesApplied), 0);
    assert_eq!(delta.get(Counter::RewriteIndeterminateRecoveries), 0);
    assert_eq!(delta.get(Counter::SmtQueries), 0);
}
