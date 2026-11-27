//! A feasibility query the solver does not decide never makes a step's answer larger.
//!
//! Where a step keeps a branch, a successor or an undefined part unless the solver refutes its
//! constraints, an answer that is neither `Unsat` nor `Sat` (an `Unknown` within the solver's
//! bounds, its per-query timeout among them, or no solver at all) leaves the branch undecided:
//! the step, or the part's leaf, ends `Indeterminate` with the solver's answer, never a definite
//! successor or a `Trivial` leaf whose instances were never shown to exist. `Sat` keeps the
//! branch and `Unsat` refutes it.

use k_rust_backend::{
    definition::BackendDefinition,
    diagnostic::BackendDiagnostic,
    rewrite::{
        ExecutionLeaf, ExecutionOptions, HaltReason, IndeterminateReason, Pattern, RewriteResult,
        execute_with_solver, rewrite_step_with_solver,
    },
    rule::Predicate,
    smt::{NoSolver, Satisfiability, SmtError, SmtSolver, Validity},
    stop::Stoppable,
    substitution::Substitution,
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

/// A solver that answers every satisfiability query with `satisfiability` and every validity
/// query with `validity`.
struct Fixed {
    satisfiability: Result<Satisfiability, SmtError>,
    validity: Result<Validity, SmtError>,
}

impl SmtSolver for Fixed {
    fn is_sat(
        &self,
        _predicates: &[Predicate],
        _substitution: &Substitution,
    ) -> Stoppable<Result<Satisfiability, SmtError>> {
        Ok(self.satisfiability.clone())
    }

    fn check_predicates(
        &self,
        _known: &[Predicate],
        _substitution: &Substitution,
        _checked: &[Predicate],
    ) -> Stoppable<Result<Validity, SmtError>> {
        Ok(self.validity.clone())
    }
}

/// A solver whose every query is undecided for `reason`: `Unknown` within its bounds.
fn unknown(reason: &str) -> Fixed {
    Fixed {
        satisfiability: Ok(Satisfiability::Unknown(reason.into())),
        validity: Ok(Validity::Unknown(reason.into())),
    }
}

/// The three undecided answers, each with the solver error the `Indeterminate` cause names:
/// an `Unknown`, the per-query timeout's `Unknown` (the text the Z3 adapter reports), and no
/// solver.
fn undecided_solvers() -> Vec<(Box<dyn SmtSolver>, SmtError)> {
    vec![
        (
            Box::new(unknown("incomplete")),
            SmtError::Unknown("incomplete".into()),
        ),
        (
            Box::new(unknown("query timed out")),
            SmtError::Unknown("query timed out".into()),
        ),
        (Box::new(NoSolver), SmtError::Unavailable),
    ]
}

fn sat() -> Fixed {
    Fixed {
        satisfiability: Ok(Satisfiability::Sat),
        validity: Ok(Validity::Contingent),
    }
}

fn unsat() -> Fixed {
    Fixed {
        satisfiability: Ok(Satisfiability::Unsat),
        validity: Ok(Validity::Unknown("unsat fixture".into())),
    }
}

fn definition(axioms: &str) -> BackendDefinition {
    let source = format!(
        r#"[]
        module MAIN
            hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
            hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
            sort SortS{{}} [hasDomainValues{{}}()]
            sort SortC{{}} []
            hooked-symbol gtInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                [function{{}}(), total{{}}(), hook{{}}("INT.gt"), smt-hook{{}}(">")]
            hooked-symbol iteI{{}}(SortBool{{}}, SortInt{{}}, SortInt{{}}) : SortInt{{}}
                [function{{}}(), total{{}}(), hook{{}}("KEQUAL.ite")]
            hooked-symbol iteS{{}}(SortBool{{}}, SortS{{}}, SortS{{}}) : SortS{{}}
                [function{{}}(), total{{}}(), hook{{}}("KEQUAL.ite")]
            symbol undef{{}}() : SortS{{}} [function{{}}()]
            symbol go{{}}() : SortC{{}} [constructor{{}}()]
            symbol pick{{}}(SortInt{{}}) : SortC{{}} [constructor{{}}()]
            symbol done{{}}(SortS{{}}) : SortC{{}} [constructor{{}}()]
            symbol second{{}}() : SortC{{}} [constructor{{}}()]
            {axioms}
        endmodule []"#
    );
    let syntax = parse_definition(&source).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
}

/// `pick(2) => second()` (`second`), from `pick(iteI(X > 0, 1, 2))`: the rule matches only the
/// conditional's second operand, so the step splits on the condition, and whether each branch
/// is kept is the solver's answer on the branch condition.
fn conditional_step(solver: &dyn SmtSolver) -> RewriteResult {
    let definition = definition(
        r#"
        axiom{} \rewrites{SortC{}}(
            \and{SortC{}}(pick{}(\dv{SortInt{}}("2")), \top{SortC{}}()),
            \and{SortC{}}(second{}(), \top{SortC{}}())
        ) [label{}("second")]
        "#,
    );
    let pattern = Pattern {
        term: internal_term(
            &definition,
            r#"pick{}(iteI{}(gtInt{}(X:SortInt{}, \dv{SortInt{}}("0")), \dv{SortInt{}}("1"), \dv{SortInt{}}("2")))"#,
        ),
        constraints: Vec::new(),
    };
    rewrite_step_with_solver(
        &definition,
        &pattern,
        &mut k_rust_backend::fresh::FreshCounter::default(),
        solver,
    )
    .expect("the step does not stop")
}

/// A conditional branch whose condition the solver leaves undecided is neither kept nor
/// dropped: the attempt of the rule ends `Indeterminate`, naming the rule and the solver's
/// answer, for an `Unknown`, a timeout and no solver alike. On `main` the branch was kept and
/// the step had the successor `second()`. The contrast: `Sat` keeps the branch, so the rule
/// applies on it; `Unsat` refutes both branches, so the rule does not apply and the subject is
/// stuck.
#[test]
fn an_undecided_conditional_branch_ends_the_rule_attempt_undecided() {
    for (solver, error) in undecided_solvers() {
        let result = conditional_step(solver.as_ref());
        assert!(
            matches!(
                &result,
                RewriteResult::Indeterminate {
                    reason: IndeterminateReason::Smt { rule_id, error: found },
                    ..
                } if rule_id == "second" && *found == error
            ),
            "{error:?}: {result:#?}"
        );
    }
    let kept = conditional_step(&sat());
    let second = |applied: &k_rust_backend::rewrite::AppliedRule| applied.unique_id == "second";
    assert!(
        match &kept {
            RewriteResult::Finished(applied) => second(applied),
            RewriteResult::Branch { branches, .. } => branches.iter().any(second),
            _ => false,
        },
        "{kept:#?}"
    );
    let refuted = conditional_step(&unsat());
    assert!(matches!(refuted, RewriteResult::Stuck(_)), "{refuted:#?}");
}

/// `go() => done(iteS(true, "1", undef()))` (`go`) with a partial `undef` that has no equation:
/// the step's result is `done("1")` where `undef()` is defined, and its undefined instances are
/// those where it is not, which only the solver can show to exist.
fn undefined_part_run(solver: &dyn SmtSolver) -> Vec<HaltReason> {
    let definition = definition(
        r#"
        axiom{} \rewrites{SortC{}}(
            \and{SortC{}}(go{}(), \top{SortC{}}()),
            done{}(iteS{}(\dv{SortBool{}}("true"), \dv{SortS{}}("1"), undef{}()))
        ) [label{}("go")]
        "#,
    );
    let initial = Pattern {
        term: internal_term(&definition, "go{}()"),
        constraints: Vec::new(),
    };
    execute_with_solver(&definition, initial, ExecutionOptions::default(), solver)
        .leaves
        .into_iter()
        .map(|leaf| leaf.halt_reason)
        .collect()
}

/// An undefined part whose emptiness the solver leaves undecided is no `Trivial` leaf: its leaf
/// ends `Indeterminate`, naming the rule and the solver's answer, for an `Unknown`, a timeout
/// and no solver alike. On `main` it was a `Trivial` leaf. The contrast: `Sat` shows the part
/// non-empty, so its leaf is `Trivial`; `Unsat` shows it empty, so it has no leaf.
#[test]
fn an_undecided_undefined_part_is_an_undecided_leaf_never_a_trivial_one() {
    let trivial = |halt: &HaltReason| matches!(halt, HaltReason::Trivial { rule_id: Some(rule), .. } if rule == "go");
    for (solver, error) in undecided_solvers() {
        let halts = undefined_part_run(solver.as_ref());
        assert!(!halts.iter().any(trivial), "{error:?}: {halts:#?}");
        assert!(
            halts.iter().any(|halt| matches!(
                halt,
                HaltReason::Indeterminate(IndeterminateReason::Smt { rule_id, error: found })
                    if rule_id == "go" && *found == error
            )),
            "{error:?}: {halts:#?}"
        );
    }
    let shown = undefined_part_run(&sat());
    assert!(shown.iter().any(trivial), "{shown:#?}");
    assert!(
        !shown
            .iter()
            .any(|halt| matches!(halt, HaltReason::Indeterminate(_))),
        "{shown:#?}"
    );
    let empty = undefined_part_run(&unsat());
    assert!(!empty.iter().any(trivial), "{empty:#?}");
    assert!(
        !empty
            .iter()
            .any(|halt| matches!(halt, HaltReason::Indeterminate(_))),
        "{empty:#?}"
    );
}

/// The run of the initial configuration `done(undef())`, which no rule rewrites, with a partial
/// `undef` that has no equation: the configuration is defined only where `undef()` is, which
/// only the solver can show to happen.
fn undefined_initial_run(solver: &dyn SmtSolver) -> Vec<ExecutionLeaf> {
    let definition = definition("");
    let initial = Pattern {
        term: internal_term(&definition, "done{}(undef{}())"),
        constraints: Vec::new(),
    };
    execute_with_solver(&definition, initial, ExecutionOptions::default(), solver).leaves
}

/// Whether `leaf` names the definedness of `undef()` as the condition its run carried from the
/// initial configuration.
fn carries_the_definedness_of_undef(leaf: &ExecutionLeaf) -> bool {
    leaf.diagnostics.iter().any(|diagnostic| {
        matches!(
            diagnostic,
            BackendDiagnostic::UndefinedInitialInstances { definedness }
                if matches!(definedness.as_slice(), [Predicate::Ceil(_)])
        )
    })
}

/// An initial configuration whose defined instances the solver leaves undecided is not read as
/// empty: with none it would be a `Vacuous` leaf, which the solver never showed. It is stepped
/// on its instances where it is defined, carrying that definedness as the condition of its
/// leaf, which is `Stuck` only where `undef()` is defined, for an `Unknown`, a timeout and no
/// solver alike. The contrast: `Sat` shows a defined instance, and the configuration is stuck
/// under the same condition; `Unsat` shows none, so it is a `Vacuous` leaf.
#[test]
fn an_undecided_initial_definedness_is_carried_as_the_run_condition() {
    for (solver, error) in undecided_solvers() {
        let leaves = undefined_initial_run(solver.as_ref());
        assert!(
            matches!(
                leaves.as_slice(),
                [leaf @ ExecutionLeaf { halt_reason: HaltReason::Stuck, .. }]
                    if carries_the_definedness_of_undef(leaf)
            ),
            "{error:?}: {leaves:#?}"
        );
    }
    let shown = undefined_initial_run(&sat());
    assert!(
        matches!(
            shown.as_slice(),
            [leaf @ ExecutionLeaf { halt_reason: HaltReason::Stuck, .. }]
                if carries_the_definedness_of_undef(leaf)
        ),
        "{shown:#?}"
    );
    let empty = undefined_initial_run(&unsat());
    assert!(
        matches!(
            empty.as_slice(),
            [ExecutionLeaf {
                halt_reason: HaltReason::Vacuous { .. },
                ..
            }]
        ),
        "{empty:#?}"
    );
}
