//! An application of a partial hooked symbol whose hook has no evaluator and whose symbol has no
//! equation (`STRING.category`), on constructor-like arguments, is a term whose value and
//! definedness the backend does not compute. Leaving it unevaluated picks nothing, so wherever no
//! step depends on it there is no error and no stop: in a discarded operand, in `Proof`
//! evaluation, inside a withholding scope, and at the load. Its `\ceil` is never taken to hold.
//! Only an execution step that depends on it, through a rule condition, the definedness of its
//! result, or a final state holding it, is the unsupported-hook refusal naming the hook
//! (`UnsupportedHookReason::NotImplemented`), in both reading modes.
//!
//! `categoryChar` (`STRING.category`) is such a hook by meaning, not only for now. It is declared
//! `function` and not `total` (domains.md:1882), with no equation in the module, and K's text
//! states no value of it at any argument and no argument where it has none
//! (kk:t530-string-category-directionality, settled): an evaluator could name no value. The
//! backend's dispatch has no builtin at it (`builtin::evaluated`'s `NOT_EVALUATED`, checked against
//! the dispatch). (Moved: the hook was `BYTES.memset`, which now has a value where its run lies
//! inside `dest`.)

use k_rust_backend::builtin::UnsupportedHookReason;
use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::diagnostic::BackendDiagnostic;
use k_rust_backend::evaluation::{EvaluationMode, with_evaluation};
use k_rust_backend::open_point::{OpenPoint, ReadingMode, ReadingScope};
use k_rust_backend::rewrite::{
    ExecutionOptions, ExecutionResult, HaltReason, IndeterminateReason, OpenPointAt, Pattern,
};
use k_rust_backend::rule::Predicate;
use k_rust_backend::simplify::{
    ConditionIndeterminacy, SimplificationError, SimplificationOptions,
};
use k_rust_backend::smt::{NoSolver, Satisfiability, SmtError, SmtSolver, Validity};
use k_rust_backend::stop::Stoppable;
use k_rust_backend::substitution::Substitution;
use k_rust_backend::term::Term;
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{
    internal_term,
    unstopped::{simplify, simplify_predicate_with_solver},
};

const MODES: [ReadingMode; 2] = [ReadingMode::Default, ReadingMode::Strict];

/// `Int`, `Bool` and `String`, the partial `categoryChar` (`STRING.category`, no evaluator, no
/// equation), the `total` hooks over them that discard or read an operand, and the constructors
/// of the states.
const PRELUDE: &str = r#"
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
  hooked-symbol categoryChar{}(SortString{}) : SortString{}
    [function{}(), hook{}("STRING.category")]
  hooked-symbol lengthString{}(SortString{}) : SortInt{}
    [function{}(), total{}(), hook{}("STRING.length")]
  hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
    [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]
  hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
    [function{}(), total{}(), hook{}("BOOL.and"), smt-hook{}("and")]
  hooked-symbol andThenBool{}(SortBool{}, SortBool{}) : SortBool{}
    [function{}(), total{}(), hook{}("BOOL.andThen"), smt-hook{}("and")]
  hooked-symbol ite{}(SortBool{}, SortInt{}, SortInt{}) : SortInt{}
    [function{}(), total{}(), hook{}("KEQUAL.ite")]
  hooked-symbol missingTotal{}(SortInt{}) : SortInt{}
    [function{}(), total{}(), hook{}("TEST.missingTotal")]

  sort SortC{} []
  symbol go{}() : SortC{} [constructor{}()]
  symbol goI{}(SortInt{}) : SortC{} [constructor{}()]
  symbol goS{}(SortString{}) : SortC{} [constructor{}()]
  symbol doneI{}(SortInt{}) : SortC{} [constructor{}()]
  symbol doneS{}(SortString{}) : SortC{} [constructor{}()]
  symbol doneBool{}(SortBool{}) : SortC{} [constructor{}()]
"#;

fn definition(axioms: &str) -> BackendDefinition {
    let source = format!("[]\nmodule MAIN\n{PRELUDE}\n{axioms}\nendmodule []\n");
    let syntax = parse_definition(&source).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
}

fn int(value: i64) -> String {
    format!(r#"\dv{{SortInt{{}}}}("{value}")"#)
}

fn boolean(value: bool) -> String {
    format!(r#"\dv{{SortBool{{}}}}("{value}")"#)
}

/// `categoryChar("A")`: a partial application with no evaluator and no equation, on a value.
fn category() -> String {
    r#"categoryChar{}(\dv{SortString{}}("A"))"#.to_owned()
}

/// `lengthString(categoryChar("A")) ==Int 2`: a `Bool` that reads the application's value, which
/// no sentence names, so the comparison has no stated answer either way.
fn reads_category() -> String {
    format!("eqInt{{}}(lengthString{{}}({}), {})", category(), int(2))
}

/// The rewrite axiom `left => right requires condition`, labelled `label`.
fn rule(label: &str, left: &str, condition: Option<&str>, right: &str) -> String {
    let condition = condition.map_or_else(
        || "\\top{SortC{}}()".to_owned(),
        |condition| {
            format!(
                "\\equals{{SortBool{{}}, SortC{{}}}}({condition}, {})",
                boolean(true)
            )
        },
    );
    format!(
        r#"axiom{{}} \rewrites{{SortC{{}}}}(
            \and{{SortC{{}}}}({left}, {condition}),
            {right}
        ) [label{{}}("{label}")]"#
    )
}

/// Whether `error` is the unsupported-hook refusal of `STRING.category` for want of an evaluator.
fn refuses_category(error: &SimplificationError) -> bool {
    matches!(
        error,
        SimplificationError::UnsupportedHook {
            hook,
            reason: UnsupportedHookReason::NotImplemented,
            ..
        } if hook == "STRING.category"
    )
}

/// The run of `definition` from `initial` in reading mode `mode` with `solver`.
fn run(
    definition: &BackendDefinition,
    initial: &str,
    mode: ReadingMode,
    solver: &dyn SmtSolver,
) -> ExecutionResult {
    k_rust_backend::rewrite::execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, initial),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        solver,
    )
}

/// The run from `initial` halts in one leaf, at depth `depth` on `at`, with the refusal of
/// `STRING.category`, taking no reading, in both reading modes, without a solver and (with the `z3`
/// feature) with Z3.
fn assert_run_refuses(definition: &BackendDefinition, initial: &str, at: &str, depth: u64) {
    #[cfg(feature = "z3")]
    let z3 = k_rust_backend::smt::Z3Solver::new(definition).expect("the solver starts");
    let solvers: Vec<(&str, &dyn SmtSolver)> = vec![
        ("no solver", &NoSolver),
        #[cfg(feature = "z3")]
        ("z3", &z3),
    ];
    for (name, solver) in solvers {
        for mode in MODES {
            let result = run(definition, initial, mode, solver);
            let [leaf] = result.leaves.as_slice() else {
                panic!("{initial} {mode:?} {name}: {:#?}", result.leaves);
            };
            assert!(
                matches!(&leaf.halt_reason, HaltReason::Simplification(error) if refuses_category(error)),
                "{initial} {mode:?} {name}: {:#?}",
                leaf.halt_reason
            );
            assert_eq!(leaf.depth, depth, "{initial} {mode:?} {name}");
            assert_eq!(
                leaf.pattern.term,
                internal_term(definition, at),
                "{initial} {mode:?} {name}"
            );
            assert!(leaf.readings().is_empty(), "{initial} {mode:?} {name}");
        }
    }
}

/// `term` simplifies without an error, in both evaluation modes, to `expected`.
fn simplifies_to(definition: &BackendDefinition, term: &str, expected: &str) -> Vec<Predicate> {
    let mut constraints = Vec::new();
    for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
        let simplified = with_evaluation(mode, || {
            simplify(
                definition,
                &internal_term(definition, term),
                SimplificationOptions::default(),
            )
        })
        .unwrap_or_else(|error| panic!("{term} {mode:?}: {error:?}"));
        assert_eq!(
            simplified.term,
            internal_term(definition, expected),
            "{term} {mode:?}"
        );
        constraints = simplified.constraints();
    }
    constraints
}

/// The predicate `\ceil(term)` simplifies to, without a solver.
fn ceil(definition: &BackendDefinition, term: &Term) -> Predicate {
    simplify_predicate_with_solver(
        definition,
        &Predicate::Ceil(term.clone()),
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .unwrap_or_else(|error| panic!("{term:?}: {error:?}"))
}

/// A subterm that the simplifier discards, or that a short-circuit never evaluates, fails
/// nothing: `false andBool B`, `false andThenBool B` and `#if true #then 1 #else E #fi` simplify,
/// in both evaluation modes, without an error. The discarded application's `\ceil` is not taken
/// to hold: `false andBool B` is `false` under an obligation that still names the application,
/// since `andBool` is strict and `categoryChar` partial.
#[test]
fn a_discarded_unimplemented_partial_application_fails_nothing() {
    let definition = definition("");
    let read = reads_category();
    let constraints = simplifies_to(
        &definition,
        &format!("andBool{{}}({}, {read})", boolean(false)),
        &boolean(false),
    );
    let obligation = format!("{constraints:?}");
    assert!(
        obligation.contains("categoryChar"),
        "the obligation is on the application: {obligation}"
    );
    simplifies_to(
        &definition,
        &format!("andThenBool{{}}({}, {read})", boolean(false)),
        &boolean(false),
    );
    simplifies_to(
        &definition,
        &format!(
            "ite{{}}({}, {}, lengthString{{}}({}))",
            boolean(true),
            int(1),
            category()
        ),
        &int(1),
    );
}

/// In `Proof` evaluation and inside a withholding scope the application stays as written,
/// without an error, and its `\ceil` stays open: neither `\top` nor `\bottom`.
#[test]
fn an_unimplemented_partial_application_stays_unevaluated_with_its_definedness_unknown() {
    let definition = definition("");
    let application = internal_term(&definition, &category());
    for withholding in [false, true] {
        let _scope = withholding.then(ReadingScope::withholding);
        for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
            with_evaluation(mode, || {
                let simplified =
                    simplify(&definition, &application, SimplificationOptions::default())
                        .unwrap_or_else(|error| panic!("{mode:?} {withholding}: {error:?}"));
                assert_eq!(simplified.term, application, "{mode:?} {withholding}");
                assert_eq!(
                    ceil(&definition, &application),
                    Predicate::Ceil(application.clone()),
                    "{mode:?} {withholding}"
                );
            });
        }
    }
}

/// The load simplifies each rule's right-hand side to discharge its definedness, in a scope that
/// withholds every point: a rule whose result holds the application loads without an error, and
/// its definedness, resting on the application's unknown `\ceil`, is not discharged.
#[test]
fn a_rule_over_an_unimplemented_partial_application_loads() {
    let definition = definition(&rule(
        "go",
        "go{}()",
        None,
        &format!("doneS{{}}({})", category()),
    ));
    let discharged = definition
        .rewrite_theory()
        .values()
        .flat_map(|groups| groups.values())
        .flatten()
        .map(|rule| rule.rule.computed_attributes.definedness_discharged)
        .collect::<Vec<_>>();
    assert_eq!(discharged, [false]);
}

/// A step that depends on the application refuses, naming the hook, in both reading modes, with
/// and without a solver, and takes no reading:
///
/// - a rule whose condition reads the application's value (`requires lengthString(C) ==Int 2`);
/// - a rule whose result holds the application, whose definedness rests on its `\ceil`;
/// - a rule whose result holds it only in the operand a decided `#if` discards, whose
///   definedness rests on its `\ceil` all the same (`#if` is strict);
/// - a rule whose result discards it (`false andBool B`), which carries its `\ceil`;
/// - a state that no rule rewrites, which would end the run on it.
#[test]
fn a_step_that_depends_on_an_unimplemented_partial_application_refuses_it() {
    let read = reads_category();
    let conditional = definition(&rule(
        "conditional",
        "go{}()",
        Some(&read),
        &format!("doneI{{}}({})", int(1)),
    ));
    assert_run_refuses(&conditional, "go{}()", "go{}()", 0);

    let holding = definition(&rule(
        "holding",
        "go{}()",
        None,
        &format!("doneS{{}}({})", category()),
    ));
    assert_run_refuses(&holding, "go{}()", "go{}()", 0);

    let untaken = definition(&rule(
        "untaken",
        "go{}()",
        None,
        &format!(
            "doneI{{}}(ite{{}}({}, {}, lengthString{{}}({})))",
            boolean(true),
            int(1),
            category()
        ),
    ));
    assert_run_refuses(&untaken, "go{}()", "go{}()", 0);

    let discarded = definition(&rule(
        "discarded",
        "go{}()",
        None,
        &format!("doneBool{{}}(andBool{{}}({}, {read}))", boolean(false)),
    ));
    assert_run_refuses(&discarded, "go{}()", "go{}()", 0);

    let ending = definition("");
    let state = format!("doneS{{}}({})", category());
    assert_run_refuses(&ending, &state, &state, 0);

    // A condition the solver can prove for every value of the application still rests on its
    // `\ceil`, which is never taken as held.
    let tautology = definition(&rule(
        "tautology",
        "go{}()",
        Some(&format!(
            "eqInt{{}}(lengthString{{}}({m}), lengthString{{}}({m}))",
            m = category()
        )),
        &format!("doneI{{}}({})", int(1)),
    ));
    assert_run_refuses(&tautology, "go{}()", "go{}()", 0);
}

/// A state that no rule rewrites, whose path condition is the `\ceil` of a `total` application
/// over the partial one (`\ceil(lengthString(C))`), would end the run on a condition resting on
/// the application's unknown `\ceil`: the run refuses it instead of reporting it stuck.
#[test]
fn a_final_condition_on_the_definedness_of_an_unimplemented_partial_application_refuses_it() {
    let definition = definition("");
    let state = format!("doneI{{}}({})", int(1));
    let condition = Predicate::Ceil(internal_term(
        &definition,
        &format!("lengthString{{}}({})", category()),
    ));
    for mode in MODES {
        let result = k_rust_backend::rewrite::execute(
            &definition,
            Pattern {
                term: internal_term(&definition, &state),
                constraints: vec![condition.clone()],
            },
            ExecutionOptions {
                reading_mode: mode,
                ..ExecutionOptions::default()
            },
        );
        let [leaf] = result.leaves.as_slice() else {
            panic!("{mode:?}: {:#?}", result.leaves);
        };
        assert!(
            matches!(&leaf.halt_reason, HaltReason::Simplification(error) if refuses_category(error)),
            "{mode:?}: {:#?}",
            leaf.halt_reason
        );
    }
}

/// A rule that drops the application from a state holding it (`goS(S) => doneI(1)`) binds it,
/// and the step's applicability rests on the binding's `\ceil`: unless the state is assumed
/// defined, the step depends on that `\ceil` and refuses, with and without a solver. Where the
/// state is assumed defined (`assume_initial_defined`), the state's own definedness entails the
/// application's, the step depends on nothing the backend did not compute, and it goes ahead:
/// the run ends at `doneI(1)`, in both reading modes. That end, at the constructor the rule
/// wrote, rests on its count (T400-END): a default-mode run ends stuck there, recording
/// `one-value`, and a strict one stops there, at the end, naming constructor-term-value-count;
/// neither asks anything of the dropped application.
#[test]
fn a_step_that_drops_an_unimplemented_partial_application_rests_only_on_its_definedness() {
    let definition = definition(&rule(
        "drop",
        "goS{}(S:SortString{})",
        None,
        &format!("doneI{{}}({})", int(1)),
    ));
    let initial = format!("goS{{}}({})", category());
    assert_run_refuses(&definition, &initial, &initial, 0);
    for mode in MODES {
        let result = k_rust_backend::rewrite::execute(
            &definition,
            Pattern {
                term: internal_term(&definition, &initial),
                constraints: Vec::new(),
            },
            ExecutionOptions {
                reading_mode: mode,
                assume_initial_defined: true,
                ..ExecutionOptions::default()
            },
        );
        let [leaf] = result.leaves.as_slice() else {
            panic!("{mode:?}: {:#?}", result.leaves);
        };
        match mode {
            ReadingMode::Strict => assert!(
                matches!(
                    &leaf.halt_reason,
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint {
                        rule_id,
                        points,
                        at: OpenPointAt::End,
                    }) if rule_id == "drop" && *points == OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT
                ),
                "{mode:?}: {:#?}",
                leaf.halt_reason
            ),
            _ => {
                assert!(
                    matches!(leaf.halt_reason, HaltReason::Stuck),
                    "{mode:?}: {:#?}",
                    leaf.halt_reason
                );
                assert_eq!(
                    leaf.readings()
                        .iter()
                        .map(|reading| (reading.parameter, reading.reading))
                        .collect::<Vec<_>>(),
                    [("constructor-term-value-count", "one-value")],
                    "{mode:?}"
                );
            }
        }
        assert_eq!(
            leaf.pattern.term,
            internal_term(&definition, &format!("doneI{{}}({})", int(1))),
            "{mode:?}"
        );
        assert!(
            leaf.pattern.constraints.is_empty(),
            "{mode:?}: {:?}",
            leaf.pattern.constraints
        );
    }
}

/// A solver that finds every query satisfiable and decides no validity: it answers unknown.
struct UnknownValidity;

impl SmtSolver for UnknownValidity {
    fn is_sat(
        &self,
        _predicates: &[Predicate],
        _substitution: &Substitution,
    ) -> Stoppable<Result<Satisfiability, SmtError>> {
        Ok(Ok(Satisfiability::Sat))
    }

    fn check_predicates(
        &self,
        _known: &[Predicate],
        _substitution: &Substitution,
        _checked: &[Predicate],
    ) -> Stoppable<Result<Validity, SmtError>> {
        Ok(Ok(Validity::Unknown("undecided by the test".into())))
    }
}

/// The one leaf of the run from `initial` in mode `mode` with `solver`.
fn one_leaf(
    definition: &BackendDefinition,
    initial: &str,
    mode: ReadingMode,
    solver: &dyn SmtSolver,
) -> k_rust_backend::rewrite::ExecutionLeaf {
    let result = run(definition, initial, mode, solver);
    let [leaf] = <[_; 1]>::try_from(result.leaves).unwrap_or_else(|leaves| {
        panic!("{initial} {mode:?}: one leaf expected, found {leaves:#?}")
    });
    leaf
}

/// A `requires` over an application of symbolic arguments, which the backend does not compute
/// either (`missingTotal(X)`, a `total` hook without an evaluator), is the solver's to decide:
/// a computing backend would leave the application as it is, too. Undecided, the attempt stays
/// indeterminate for the solver's reason, the `requires` without a solver and the solver's
/// unknown with one that answers unknown, and is no unsupported-hook refusal, in both modes.
#[test]
fn an_undecided_condition_over_a_symbolic_application_stays_the_solvers() {
    let definition = definition(&rule(
        "symbolic",
        "goI{}(X:SortInt{})",
        Some(&format!(
            "eqInt{{}}(missingTotal{{}}(X:SortInt{{}}), {})",
            int(3)
        )),
        &format!("doneI{{}}({})", int(1)),
    ));
    let initial = "goI{}(V:SortInt{})";
    for mode in MODES {
        let leaf = one_leaf(&definition, initial, mode, &NoSolver);
        assert!(
            matches!(
                &leaf.halt_reason,
                HaltReason::Indeterminate(IndeterminateReason::Requires { rule_id, predicates })
                    if rule_id == "symbolic" && !predicates.is_empty()
            ),
            "{mode:?} no solver: {:#?}",
            leaf.halt_reason
        );
        let leaf = one_leaf(&definition, initial, mode, &UnknownValidity);
        assert!(
            matches!(
                &leaf.halt_reason,
                HaltReason::Indeterminate(IndeterminateReason::Smt {
                    rule_id,
                    error: SmtError::Unknown(reason),
                }) if rule_id == "symbolic" && reason == "undecided by the test"
            ),
            "{mode:?} unknown: {:#?}",
            leaf.halt_reason
        );
    }
}

/// The same undecided `requires` over the application on constructor-like arguments is the
/// refusal naming `STRING.category`, and the solver's outcome is kept beside it as the
/// `UndecidedPredicate` diagnostic of the condition: `NoSolver` without a solver, the unknown
/// with one that answers unknown.
#[test]
fn an_undecided_condition_over_a_concrete_application_keeps_the_solver_outcome() {
    let definition = definition(&rule(
        "conditional",
        "go{}()",
        Some(&reads_category()),
        &format!("doneI{{}}({})", int(1)),
    ));
    let solvers: [(&dyn SmtSolver, ConditionIndeterminacy); 2] = [
        (&NoSolver, ConditionIndeterminacy::NoSolver),
        (
            &UnknownValidity,
            ConditionIndeterminacy::SmtUnknown("undecided by the test".into()),
        ),
    ];
    for (solver, outcome) in solvers {
        for mode in MODES {
            let leaf = one_leaf(&definition, "go{}()", mode, solver);
            assert!(
                matches!(&leaf.halt_reason, HaltReason::Simplification(error) if refuses_category(error)),
                "{mode:?} {outcome:?}: {:#?}",
                leaf.halt_reason
            );
            assert!(
                leaf.diagnostics.iter().any(|diagnostic| matches!(
                    diagnostic,
                    BackendDiagnostic::UndecidedPredicate { reason, .. } if *reason == outcome
                )),
                "{mode:?} {outcome:?}: {:#?}",
                leaf.diagnostics
            );
        }
    }
}

/// The assumption that the state is defined is of the state a step starts from. An application
/// that a rule's result produces is not covered by it: the step that produces it carries its
/// `\ceil` as the definedness of its result, and refuses, naming `STRING.category`, before the
/// state that holds it exists. So from `go()`, with `go() => goS(C)` and `goS(S) => doneI(1)`,
/// a run assuming its initial state defined halts at `go()` with the refusal and never reaches
/// the rule that drops the application, in both modes, with and without a solver.
#[test]
fn the_initial_definedness_assumption_does_not_cover_a_produced_application() {
    let definition = definition(&format!(
        "{}\n{}",
        rule(
            "produce",
            "go{}()",
            None,
            &format!("goS{{}}({})", category())
        ),
        rule(
            "drop",
            "goS{}(S:SortString{})",
            None,
            &format!("doneI{{}}({})", int(1))
        ),
    ));
    #[cfg(feature = "z3")]
    let z3 = k_rust_backend::smt::Z3Solver::new(&definition).expect("the solver starts");
    let solvers: Vec<(&str, &dyn SmtSolver)> = vec![
        ("no solver", &NoSolver),
        #[cfg(feature = "z3")]
        ("z3", &z3),
    ];
    for (name, solver) in solvers {
        for mode in MODES {
            let result = k_rust_backend::rewrite::execute_with_solver(
                &definition,
                Pattern {
                    term: internal_term(&definition, "go{}()"),
                    constraints: Vec::new(),
                },
                ExecutionOptions {
                    reading_mode: mode,
                    assume_initial_defined: true,
                    ..ExecutionOptions::default()
                },
                solver,
            );
            let [leaf] = result.leaves.as_slice() else {
                panic!("{mode:?} {name}: {:#?}", result.leaves);
            };
            assert!(
                matches!(&leaf.halt_reason, HaltReason::Simplification(error) if refuses_category(error)),
                "{mode:?} {name}: {:#?}",
                leaf.halt_reason
            );
            assert_eq!(leaf.depth, 0, "{mode:?} {name}");
            assert_eq!(
                leaf.pattern.term,
                internal_term(&definition, "go{}()"),
                "{mode:?} {name}"
            );
        }
    }
}
