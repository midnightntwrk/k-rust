//! The two zero tokens of one Float format at the term layer: `float-zero-literal-sign`
//! (kk:t290-float-literal-neg-zero).
//!
//! `0.0` and `-0.0` are two terms. Under `written-sign`, the default reading, they name two
//! zeros and are different values; under the point's other readings they may name one. So every
//! answer that separates them rests on the point: a default-mode run takes `written-sign` and
//! records it, a strict run stops (`open(float-zero-literal-sign)`), and work no run answers
//! withholds. Equal zero tokens are one term in every reading and read nothing, and a zero
//! against a nonzero value is apart in every reading: each family has both controls.

use k_rust_backend::{
    definition::BackendDefinition,
    matching::{MatchMode, MatchResult, UndecidedReason, match_terms_in_definition},
    open_point::{OpenPoint, ReadingMode, ReadingScope},
    rewrite::{ExecutionOptions, ExecutionResult, HaltReason, IndeterminateReason, Pattern, execute},
    rule::{Predicate, applicable_rewrite_groups, subject_index},
    simplify::{SimplificationError, SimplificationOptions},
    smt::NoSolver,
    substitution::Substitution,
    term::Term,
    unification::{UnificationResult, unify_term_pairs},
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{internal_term, unstopped};

const POINT: OpenPoint = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
const WRITTEN_SIGN: (&str, &str) = ("float-zero-literal-sign", "written-sign");

/// `atF(0.0) => done()` (label `zero`) and `atF(1.0) => done()` (label `one`).
const FIXTURE: &str = r#"[]
module MAIN
  hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  sort SortC{} []
  symbol atF{}(SortFloat{}) : SortC{} [constructor{}()]
  symbol done{}() : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(atF{}(\dv{SortFloat{}}("0.0")), \top{SortC{}}()),
      done{}()) [label{}("zero")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(atF{}(\dv{SortFloat{}}("1.0")), \top{SortC{}}()),
      done{}()) [label{}("one")]
endmodule []"#;

fn definition() -> BackendDefinition {
    let syntax = parse_definition(FIXTURE).expect("the zero-pair fixture parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the zero-pair fixture loads")
}

fn float(token: &str) -> String {
    format!(r#"\dv{{SortFloat{{}}}}("{token}")"#)
}

fn at(token: &str) -> String {
    format!("atF{{}}({})", float(token))
}

/// The three scopes an answer is asked in: a strict run's, a default-mode run's, and work no
/// run answers.
#[derive(Clone, Copy, Debug)]
enum Scope {
    Strict,
    Default,
    Withholding,
}

const SCOPES: [Scope; 3] = [Scope::Strict, Scope::Default, Scope::Withholding];

/// `body`'s value in `scope`, the readings the scope recorded and the point it stopped at.
fn in_scope<T>(
    scope: Scope,
    body: impl FnOnce() -> T,
) -> (T, Vec<(&'static str, &'static str)>, Option<OpenPoint>) {
    let entered = match scope {
        Scope::Strict => ReadingScope::enter(ReadingMode::Strict),
        Scope::Default => ReadingScope::enter(ReadingMode::Default),
        Scope::Withholding => ReadingScope::withholding(),
    };
    let value = body();
    let readings = entered
        .readings()
        .iter()
        .map(|reading| (reading.parameter, reading.reading))
        .collect();
    (value, readings, entered.opened())
}

fn matched(definition: &BackendDefinition, pattern: &str, subject: &str) -> MatchResult {
    match_terms_in_definition(
        MatchMode::Rewrite,
        definition,
        &internal_term(definition, pattern),
        &internal_term(definition, subject),
    )
}

/// The matcher refutes `atF(0.0)` against `atF(-0.0)` only under `written-sign`: a default scope
/// records it and the match fails, a strict scope stops at the point, and a withholding scope
/// leaves the match undecided at the point, taking nothing. `atF(0.0)` against itself matches,
/// and against `atF(1.0)` fails, in every scope with no reading.
#[test]
fn the_matcher_separates_the_two_zero_tokens_only_under_written_sign() {
    let definition = definition();
    let zero_pattern = at("0.0");
    let (result, readings, opened) =
        in_scope(Scope::Default, || matched(&definition, &zero_pattern, &at("-0.0")));
    assert!(matches!(result, MatchResult::Failed(_)), "{result:?}");
    assert_eq!((readings, opened), (vec![WRITTEN_SIGN], None));
    for (scope, stopped) in [(Scope::Strict, Some(POINT)), (Scope::Withholding, None)] {
        let (result, readings, opened) =
            in_scope(scope, || matched(&definition, &zero_pattern, &at("-0.0")));
        assert!(
            matches!(result, MatchResult::Undecided(UndecidedReason::ReadingPair(point)) if point == POINT),
            "{scope:?}: {result:?}"
        );
        assert_eq!((readings, opened), (vec![], stopped), "{scope:?}");
    }
    for scope in SCOPES {
        let (result, readings, opened) =
            in_scope(scope, || matched(&definition, &zero_pattern, &zero_pattern));
        assert!(matches!(result, MatchResult::Success(_)), "{scope:?}: {result:?}");
        assert_eq!((readings, opened), (vec![], None), "{scope:?}: equal");
        let (result, readings, opened) =
            in_scope(scope, || matched(&definition, &zero_pattern, &at("1.0")));
        assert!(matches!(result, MatchResult::Failed(_)), "{scope:?}: {result:?}");
        assert_eq!((readings, opened), (vec![], None), "{scope:?}: nonzero");
    }
}

/// The unifier keeps the equation `0.0 = -0.0` for the predicate layer in every scope, taking
/// no reading; the predicate layer then refutes it under `written-sign` (a default scope records
/// it), leaves it as written in a strict scope, which stops at the point, and leaves it as
/// written, taking nothing, in a withholding one. Equal zeros
/// unify with no equation and `0.0 = 1.0` is refuted by the unifier, in every scope with no
/// reading.
#[test]
fn the_unifier_keeps_the_equation_of_the_two_zero_tokens_for_the_predicate_layer() {
    let definition = definition();
    let (zero, negative_zero) = (
        internal_term(&definition, &float("0.0")),
        internal_term(&definition, &float("-0.0")),
    );
    let unify = |left: &Term, right: &Term| {
        unify_term_pairs(&definition, Substitution::new(), [(left.clone(), right.clone())])
    };
    for scope in SCOPES {
        let (unified, readings, opened) = in_scope(scope, || unify(&zero, &negative_zero));
        let constraints = match unified {
            UnificationResult::Unified(unification) => unification.constraints,
            UnificationResult::Unsupported { constraints, .. } => constraints,
            UnificationResult::Bottom(failure) => panic!("{scope:?}: refuted: {failure:?}"),
        };
        assert_eq!(
            constraints,
            [Predicate::Equals(zero.clone(), negative_zero.clone())],
            "{scope:?}"
        );
        assert_eq!((readings, opened), (vec![], None), "{scope:?}: unifier");
        let (unified, readings, opened) = in_scope(scope, || unify(&zero, &zero));
        assert!(
            matches!(&unified, UnificationResult::Unified(unification) if unification.constraints.is_empty()),
            "{scope:?}: {unified:?}"
        );
        assert_eq!((readings, opened), (vec![], None), "{scope:?}: equal");
        let (unified, readings, opened) =
            in_scope(scope, || unify(&zero, &internal_term(&definition, &float("1.0"))));
        assert!(matches!(unified, UnificationResult::Bottom(_)), "{scope:?}: {unified:?}");
        assert_eq!((readings, opened), (vec![], None), "{scope:?}: nonzero");
    }
    let equation = Predicate::Equals(zero.clone(), negative_zero.clone());
    let simplified = |scope| {
        in_scope(scope, || {
            unstopped::simplify_predicate_with_solver(
                &definition,
                &equation,
                &[],
                SimplificationOptions::default(),
                &NoSolver,
            )
        })
    };
    let (result, readings, opened) = simplified(Scope::Default);
    assert_eq!(result, Ok(Predicate::False));
    assert_eq!((readings, opened), (vec![WRITTEN_SIGN], None));
    let (result, readings, opened) = simplified(Scope::Strict);
    assert_eq!(result, Ok(equation.clone()), "strict");
    assert_eq!((readings, opened), (vec![], Some(POINT)), "strict");
    let (result, readings, opened) = simplified(Scope::Withholding);
    assert_eq!(result, Ok(equation.clone()), "withholding");
    assert_eq!((readings, opened), (vec![], None), "withholding");
}

/// One leaf: its term as the internal term prints, its readings, and the open point it halted
/// at, before a step or in the simplification of its state.
type Leaf = (String, Vec<(&'static str, &'static str)>, Option<OpenPoint>);

fn leaves(result: &ExecutionResult) -> Vec<Leaf> {
    result
        .leaves
        .iter()
        .map(|leaf| {
            (
                format!("{:?}", leaf.pattern.term),
                leaf.readings()
                    .iter()
                    .map(|reading| (reading.parameter, reading.reading))
                    .collect(),
                match &leaf.halt_reason {
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint { point, .. })
                    | HaltReason::Simplification(SimplificationError::OpenPoint {
                        point, ..
                    }) => Some(*point),
                    _ => None,
                },
            )
        })
        .collect()
}

fn run(definition: &BackendDefinition, initial: &str, mode: ReadingMode) -> Vec<Leaf> {
    leaves(&execute(
        definition,
        Pattern {
            term: internal_term(definition, initial),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
    ))
}

fn printed(definition: &BackendDefinition, source: &str) -> String {
    format!("{:?}", internal_term(definition, source))
}

/// The rule index keys a zero token without its text, so the rule `zero` (`atF(0.0)`) is a
/// candidate for the subject `atF(-0.0)`. The step then answers the point: a strict run stops at
/// `atF(-0.0)`, and a default-mode run records `written-sign` and is stuck there, no rule
/// applying. `atF(0.0)` steps to `done()`, and `atF(2.0)` is stuck, in both modes with no reading.
#[test]
fn the_rule_index_keeps_a_rule_apart_from_the_subject_only_at_the_zero_sign() {
    let definition = definition();
    let selected = |subject: &str, label: &str| {
        applicable_rewrite_groups(
            &definition,
            &subject_index(&definition, &internal_term(&definition, subject)),
        )
        .into_values()
        .flatten()
        .any(|candidate| candidate.attributes.label.as_deref() == Some(label))
    };
    assert!(selected(&at("-0.0"), "zero"));
    assert!(selected(&at("0.0"), "zero"));
    let negative = at("-0.0");
    assert_eq!(
        run(&definition, &negative, ReadingMode::Strict),
        [(printed(&definition, &negative), vec![], Some(POINT))]
    );
    assert_eq!(
        run(&definition, &negative, ReadingMode::Default),
        [(printed(&definition, &negative), vec![WRITTEN_SIGN], None)]
    );
    for mode in [ReadingMode::Strict, ReadingMode::Default] {
        assert_eq!(
            run(&definition, &at("0.0"), mode),
            [(printed(&definition, "done{}()"), vec![], None)],
            "{mode:?}: equal"
        );
        assert_eq!(
            run(&definition, &at("2.0"), mode),
            [(printed(&definition, &at("2.0")), vec![], None)],
            "{mode:?}: nonzero"
        );
    }
}
