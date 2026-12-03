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
    open_point::{OpenPoint, OpenPoints, ReadingMode, ReadingScope},
    rewrite::{
        ExecutionOptions, ExecutionResult, HaltReason, IndeterminateReason, Pattern, execute,
    },
    rule::{Predicate, applicable_rewrite_groups, subject_index},
    simplify::{SimplificationError, SimplificationOptions},
    smt::NoSolver,
    substitution::Substitution,
    term::Term,
    unification::{UnificationResult, unify_term_pairs},
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{internal_term, unstopped, with_constructor_axioms};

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

/// [`FIXTURE`] with kompile's no-confusion and injectivity sentences for `atF` and `done`
/// (`support::with_constructor_axioms`): `atF` decomposes by a written sentence, so a separation
/// of two `atF` applications rests on their zero tokens alone.
fn definition() -> BackendDefinition {
    let syntax =
        with_constructor_axioms(parse_definition(FIXTURE).expect("the zero-pair fixture parses"));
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
) -> (T, Vec<(&'static str, &'static str)>, Option<OpenPoints>) {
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
    let (result, readings, opened) = in_scope(Scope::Default, || {
        matched(&definition, &zero_pattern, &at("-0.0"))
    });
    assert!(matches!(result, MatchResult::Failed(_)), "{result:?}");
    assert_eq!((readings, opened), (vec![WRITTEN_SIGN], None));
    for (scope, stopped) in [
        (Scope::Strict, Some(OpenPoints::from(POINT))),
        (Scope::Withholding, None),
    ] {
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
        assert!(
            matches!(result, MatchResult::Success(_)),
            "{scope:?}: {result:?}"
        );
        assert_eq!((readings, opened), (vec![], None), "{scope:?}: equal");
        let (result, readings, opened) =
            in_scope(scope, || matched(&definition, &zero_pattern, &at("1.0")));
        assert!(
            matches!(result, MatchResult::Failed(_)),
            "{scope:?}: {result:?}"
        );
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
        unify_term_pairs(
            &definition,
            Substitution::new(),
            [(left.clone(), right.clone())],
        )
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
        let (unified, readings, opened) = in_scope(scope, || {
            unify(&zero, &internal_term(&definition, &float("1.0")))
        });
        assert!(
            matches!(unified, UnificationResult::Bottom(_)),
            "{scope:?}: {unified:?}"
        );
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
    assert_eq!(
        (readings, opened),
        (vec![], Some(OpenPoints::from(POINT))),
        "strict"
    );
    let (result, readings, opened) = simplified(Scope::Withholding);
    assert_eq!(result, Ok(equation.clone()), "withholding");
    assert_eq!((readings, opened), (vec![], None), "withholding");
}

/// One leaf: its term as the internal term prints, its readings, and the open point it halted
/// at, before a step or in the simplification of its state.
type Leaf = (
    String,
    Vec<(&'static str, &'static str)>,
    Option<OpenPoints>,
);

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
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint {
                        points, ..
                    })
                    | HaltReason::Simplification(SimplificationError::OpenPoint {
                        points, ..
                    }) => Some(*points),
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
/// applying. `atF(0.0)` steps to `done()`, and `atF(2.0)` is stuck, in both modes with no reading
/// of the point. The end `done()`, a constructor the rule wrote, rests on its count (T400-END):
/// a default-mode run records `one-value` there, and a strict one stops there, at the end, naming
/// constructor-term-value-count. `atF(2.0)` is reached by no step and owes nothing.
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
        [(
            printed(&definition, &negative),
            vec![],
            Some(OpenPoints::from(POINT))
        )]
    );
    assert_eq!(
        run(&definition, &negative, ReadingMode::Default),
        [(printed(&definition, &negative), vec![WRITTEN_SIGN], None)]
    );
    assert_eq!(
        run(&definition, &at("0.0"), ReadingMode::Strict),
        [(
            printed(&definition, "done{}()"),
            vec![],
            Some(OpenPoints::from(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT))
        )],
        "strict: equal"
    );
    assert_eq!(
        run(&definition, &at("0.0"), ReadingMode::Default),
        [(
            printed(&definition, "done{}()"),
            vec![("constructor-term-value-count", "one-value")],
            None
        )],
        "default: equal"
    );
    for mode in [ReadingMode::Strict, ReadingMode::Default] {
        assert_eq!(
            run(&definition, &at("2.0"), mode),
            [(printed(&definition, &at("2.0")), vec![], None)],
            "{mode:?}: nonzero"
        );
    }
}

/// A map from `KItem` to `KItem`, `inKeys` (`MAP.in_keys`) and a constructor `doneM` over maps.
const MAP_FIXTURE: &str = r#"[]
module MAIN
  sort SortKItem{} []
  hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortFloat{}, SortKItem{}}(From:SortFloat{})))
      [subsort{SortFloat{}, SortKItem{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{})))
      [subsort{SortInt{}, SortKItem{}}()]
  hooked-sort SortMap{}
    [hook{}("MAP.Map"), unit{}(Lbl'Stop'Map{}()), element{}(Lbl'UndsPipe'-'-GT-Unds'{}()),
     concat{}(Lbl'Unds'Map'Unds'{}())]
  hooked-symbol Lbl'Stop'Map{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol Lbl'UndsPipe'-'-GT-Unds'{}(SortKItem{}, SortKItem{}) : SortMap{}
    [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol Lbl'Unds'Map'Unds'{}(SortMap{}, SortMap{}) : SortMap{}
    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
  hooked-symbol inKeys{}(SortKItem{}, SortMap{}) : SortBool{}
    [function{}(), total{}(), hook{}("MAP.in_keys")]
  sort SortC{} []
  symbol doneM{}(SortMap{}) : SortC{} [constructor{}()]
endmodule []"#;

fn map_definition() -> BackendDefinition {
    let syntax = parse_definition(MAP_FIXTURE).expect("the zero-key map fixture parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the zero-key map fixture loads")
}

fn float_key(token: &str) -> String {
    format!("inj{{SortFloat{{}}, SortKItem{{}}}}({})", float(token))
}

/// The map binding each of `keys` to a distinct `Int`, written as a concatenation of bindings.
fn map_of(keys: &[&str]) -> String {
    keys.iter()
        .enumerate()
        .map(|(index, key)| {
            format!(
                r#"Lbl'UndsPipe'-'-GT-Unds'{{}}({}, inj{{SortInt{{}}, SortKItem{{}}}}(\dv{{SortInt{{}}}}("{index}")))"#,
                float_key(key)
            )
        })
        .reduce(|left, right| format!("Lbl'Unds'Map'Unds'{{}}({left}, {right})"))
        .unwrap_or_else(|| "Lbl'Stop'Map{}()".to_owned())
}

/// A map whose keys are `0.0` and `-0.0` is defined, two keys, only under `written-sign`: its
/// definedness (`\ceil`) is `\top` in a default scope, recording the reading, and stays as
/// written in a strict scope, which stops at the point, and in a withholding one, which takes
/// nothing. So with four keys, where the keys are grouped by skeleton. A default-mode run keeps
/// both keys and records the reading; a strict run stops at its start, open at the point, taking
/// nothing: the start's simplification meets the map's definedness, and its stop is polled
/// (before, the run kept both keys under `\not(0.0 = -0.0)`, which holds in every reading). The
/// controls, a map with keys `0.0`
/// and `1.0` and a map with one zero key, are defined with no reading in every scope.
#[test]
fn a_map_with_the_two_zero_keys_is_defined_only_under_written_sign() {
    let definition = map_definition();
    let ceil = |keys: &[&str]| Predicate::Ceil(internal_term(&definition, &map_of(keys)));
    let simplified = |scope, predicate: &Predicate| {
        in_scope(scope, || {
            unstopped::simplify_predicate_with_solver(
                &definition,
                predicate,
                &[],
                SimplificationOptions::default(),
                &NoSolver,
            )
        })
    };
    for keys in [&["0.0", "-0.0"][..], &["1.0", "0.0", "2.0", "-0.0"]] {
        let predicate = ceil(keys);
        let (result, readings, opened) = simplified(Scope::Default, &predicate);
        assert_eq!(result, Ok(Predicate::True), "{keys:?}");
        assert_eq!((readings, opened), (vec![WRITTEN_SIGN], None), "{keys:?}");
        for (scope, stopped) in [
            (Scope::Strict, Some(OpenPoints::from(POINT))),
            (Scope::Withholding, None),
        ] {
            let (result, readings, opened) = simplified(scope, &predicate);
            assert!(
                !matches!(result, Ok(Predicate::True | Predicate::False)),
                "{keys:?} {scope:?}: {result:?}"
            );
            assert_eq!((readings, opened), (vec![], stopped), "{keys:?} {scope:?}");
        }
    }
    for keys in [
        &["0.0", "1.0"][..],
        &["-0.0"],
        &["1.0", "0.0", "2.0", "3.0"],
    ] {
        let predicate = ceil(keys);
        for scope in SCOPES {
            let (result, readings, opened) = simplified(scope, &predicate);
            assert_eq!(result, Ok(Predicate::True), "{keys:?} {scope:?}");
            assert_eq!((readings, opened), (vec![], None), "{keys:?} {scope:?}");
        }
    }
    let state = format!("doneM{{}}({})", map_of(&["0.0", "-0.0"]));
    let both_keys = printed(&definition, &state);
    assert_eq!(
        run(&definition, &state, ReadingMode::Default),
        [(both_keys.clone(), vec![WRITTEN_SIGN], None)]
    );
    let strict = execute(
        &definition,
        Pattern {
            term: internal_term(&definition, &state),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: ReadingMode::Strict,
            ..ExecutionOptions::default()
        },
    );
    let [leaf] = &strict.leaves[..] else {
        panic!("one leaf: {:?}", strict.leaves);
    };
    assert!(leaf.readings().is_empty(), "{:?}", leaf.readings());
    assert_eq!(format!("{:?}", leaf.pattern.term), both_keys);
    // The strict run stops at its start, open(float-zero-literal-sign): the start's
    // simplification asks the map's definedness, which stops at the point as the strict scope
    // above does, and the loop head polls that stop, withdrawing it only for a refutation
    // (re-expected from a leaf kept under `\not(-0.0 = 0.0)`; that end held in every reading,
    // so the stop is sound and weaker, not a correction of a wrong end).
    assert!(
        matches!(
            &leaf.halt_reason,
            HaltReason::Simplification(SimplificationError::OpenPoint { points, .. })
                if *points == POINT
        ),
        "{:?}",
        leaf.halt_reason
    );
    assert!(
        leaf.pattern.constraints.is_empty(),
        "{:?}",
        leaf.pattern.constraints
    );
}

/// `-0.0` is absent from a map whose one key is `0.0` only under `written-sign`: `inKeys` is
/// `false` in a default scope, recording it, and stays as written in a strict scope, which
/// stops, and in a withholding one. `0.0` is found and `1.0` is absent with no reading.
#[test]
fn a_zero_key_is_absent_from_a_map_of_the_other_zero_only_under_written_sign() {
    let definition = map_definition();
    let map = map_of(&["0.0"]);
    let in_keys = |key: &str| {
        internal_term(
            &definition,
            &format!("inKeys{{}}({}, {map})", float_key(key)),
        )
    };
    let boolean =
        |value: bool| internal_term(&definition, &format!(r#"\dv{{SortBool{{}}}}("{value}")"#));
    let simplified = |scope, term: &Term| {
        in_scope(scope, || {
            unstopped::simplify(&definition, term, SimplificationOptions::default())
                .map(|simplification| simplification.term)
        })
    };
    let absent = in_keys("-0.0");
    let (result, readings, opened) = simplified(Scope::Default, &absent);
    assert_eq!(result, Ok(boolean(false)));
    assert_eq!((readings, opened), (vec![WRITTEN_SIGN], None));
    let (result, readings, opened) = simplified(Scope::Strict, &absent);
    assert!(
        matches!(&result, Err(SimplificationError::OpenPoint { points, .. }) if *points == POINT),
        "strict: {result:?}"
    );
    assert_eq!(
        (readings, opened),
        (vec![], Some(OpenPoints::from(POINT))),
        "strict"
    );
    let (result, readings, opened) = simplified(Scope::Withholding, &absent);
    assert_eq!(result, Ok(absent.clone()), "withholding");
    assert_eq!((readings, opened), (vec![], None), "withholding");
    for scope in SCOPES {
        for (key, expected) in [("0.0", true), ("1.0", false)] {
            let (result, readings, opened) = simplified(scope, &in_keys(key));
            assert_eq!(result, Ok(boolean(expected)), "{key} {scope:?}");
            assert_eq!((readings, opened), (vec![], None), "{key} {scope:?}");
        }
    }
}
