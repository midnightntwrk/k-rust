//! `signFloat` is "the value of the sign bit", and a format has one NaN, which every spelling of
//! `NaN` in one format names (determined by `Float2String`'s round trip through the one `NaN`
//! lexeme per format), whose sign bit `domains.md` does not give: the hook is total, so
//! `signFloat` of a NaN has a Bool value in every model. The registry row
//! float-nan-literal-identity decides it (point nan-literal-sign; `one-positive-nan`: the one NaN
//! every NaN literal of a format names has a positive sign), read at `signFloat` of a NaN as any
//! decided point is: a default-mode run takes `false` and records the reading, a strict run stops
//! there, and work in no scope leaves the application unevaluated as a defined value. The NaN
//! `--Float` gives of a NaN is the rest row float-nan-sign-after-negation, read at `--Float`:
//! a NaN no sentence names, the application left unevaluated in default mode; so is the NaN a
//! zero divisor gives (`0.0 /Float 0.0`). Every other sign is determined and evaluated in every
//! mode.

use k_rust_backend::{
    definition::BackendDefinition,
    diagnostic::{self, BackendDiagnostic},
    evaluation::{EvaluationMode, current, with_evaluation},
    open_point::{OpenPoint, ReadingMode, ReadingScope},
    rule::Predicate,
    simplify::{SimplificationError, SimplificationOptions},
    smt::NoSolver,
    term::Term,
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{internal_term, unstopped};

const FIXTURE: &str = r#"[]
module MAIN
  hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-symbol signFloat{}(SortFloat{}) : SortBool{}
    [function{}(), total{}(), hook{}("FLOAT.sign")]
  hooked-symbol mulFloat{}(SortFloat{}, SortFloat{}) : SortFloat{}
    [function{}(), total{}(), hook{}("FLOAT.mul")]
  hooked-symbol negFloat{}(SortFloat{}) : SortFloat{}
    [function{}(), total{}(), hook{}("FLOAT.neg")]
  hooked-symbol divFloat{}(SortFloat{}, SortFloat{}) : SortFloat{}
    [function{}(), hook{}("FLOAT.div")]
endmodule []"#;

fn definition() -> BackendDefinition {
    let syntax = parse_definition(FIXTURE).expect("NaN sign fixture should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("NaN sign fixture should internalize")
}

fn sign(token: &str) -> String {
    format!(r#"signFloat{{}}(\dv{{SortFloat{{}}}}("{token}"))"#)
}

fn boolean(value: bool) -> String {
    format!(r#"\dv{{SortBool{{}}}}("{value}")"#)
}

/// The simplification of `source`, and the diagnostics it emitted.
fn simplified(definition: &BackendDefinition, source: &str) -> (Term, Vec<BackendDiagnostic>) {
    let term = internal_term(definition, source);
    let (result, diagnostics) = diagnostic::collect(|| {
        unstopped::simplify(definition, &term, SimplificationOptions::default())
    });
    (
        result.expect("signFloat simplifies without an error").term,
        diagnostics,
    )
}

/// The NaN of binary64, binary32 and a format the backend does not compute.
const NANS: [&str; 5] = ["NaN", "NaNd", "NaNf", "NaNp24x8", "NaNp113x15"];

/// Work in no reading scope withholds at `signFloat` of a NaN, in either evaluation mode: the
/// application stays unevaluated, without the unsupported-hook warning, and is a defined value
/// (its `\ceil` holds).
#[test]
fn the_sign_of_a_nan_stays_unevaluated_and_defined_in_no_scope() {
    let definition = definition();
    assert_eq!(current(), EvaluationMode::Proof);
    for (mode, nan) in [EvaluationMode::Proof, EvaluationMode::Execution]
        .into_iter()
        .flat_map(|mode| NANS.map(|nan| (mode, nan)))
    {
        let source = sign(nan);
        let (term, diagnostics) = with_evaluation(mode, || simplified(&definition, &source));
        assert_eq!(
            term,
            internal_term(&definition, &source),
            "{mode:?} {source}: {term:?}"
        );
        assert!(diagnostics.is_empty(), "{mode:?} {source}: {diagnostics:?}");
        let ceil = unstopped::simplify_predicate_with_solver(
            &definition,
            &Predicate::Ceil(term),
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("the definedness of signFloat of a NaN simplifies");
        assert_eq!(ceil, Predicate::True, "{source}");
    }
}

/// A strict run stops at `signFloat` of a NaN, naming the point nan-literal-sign and taking
/// no reading, in either evaluation mode.
#[test]
fn the_sign_of_a_nan_halts_a_strict_run() {
    let definition = definition();
    for mode in [EvaluationMode::Execution, EvaluationMode::Proof] {
        for nan in NANS {
            let source = sign(nan);
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let result = with_evaluation(mode, || attempt(&definition, &source));
            assert!(
                matches!(&result, Err(SimplificationError::OpenPoint { points, .. })
                    if *points == OpenPoint::FLOAT_NAN_LITERAL_IDENTITY),
                "{mode:?} {source}: {result:?}"
            );
            assert_eq!(taken(&scope), vec![], "{mode:?} {source}");
            assert_eq!(
                scope.opened(),
                Some(OpenPoint::FLOAT_NAN_LITERAL_IDENTITY.into()),
                "{mode:?} {source}"
            );
        }
    }
}

/// The sign of every other value is its sign bit, in every mode.
///
/// GAP K3: the infinities are also reached by a product's overflow. An overflowing product is no
/// datum of its format, so its value is the open point float-inexact-arithmetic-rounding: an
/// execution takes `nearest-even` (the infinity of the sign), records it and reads that
/// infinity's sign; work that must hold in every reading leaves the product unevaluated, so those
/// cases are execution-only. An exact product's sign is evaluated in every mode. GAP A2: the
/// `Infinity` lexemes K3 removed are back beside them, an `Infinity` lexeme naming the infinity of
/// its sign (`docs/amendments.md`, AM-8), so a request holding one is evaluated in every mode;
/// `Infinityp113x15` is of a format whose arithmetic k-rust does not compute, its sign read from
/// the token.
#[test]
fn every_other_sign_is_evaluated_in_every_mode() {
    let definition = definition();
    let float = |token: &str| format!(r#"\dv{{SortFloat{{}}}}("{token}")"#);
    let product =
        |left: &str, right: &str| format!("mulFloat{{}}({}, {})", float(left), float(right));
    // The sign of a zero token is which zero the token names, `float-zero-literal-sign`'s point:
    // an execution takes `written-sign`, work that must hold in every reading takes nothing and
    // leaves the application as written.
    for (operand, negative) in [(float("-0.0"), true), (float("0.0"), false)] {
        let source = format!("signFloat{{}}({operand})");
        let scope = ReadingScope::enter(ReadingMode::Default);
        let (term, _) = with_evaluation(EvaluationMode::Execution, || {
            simplified(&definition, &source)
        });
        assert_eq!(
            term,
            internal_term(&definition, &boolean(negative)),
            "Execution {operand}"
        );
        assert!(
            scope
                .readings()
                .iter()
                .any(|taken| taken.parameter == "float-zero-literal-sign"
                    && taken.reading == "written-sign"),
            "Execution {operand}: {:?}",
            scope.readings()
        );
        drop(scope);
        let (term, _) = with_evaluation(EvaluationMode::Proof, || simplified(&definition, &source));
        for value in [true, false] {
            assert_ne!(
                term,
                internal_term(&definition, &boolean(value)),
                "Proof {operand}"
            );
        }
    }
    for (operand, negative) in [
        (product("-1.0e308", "10.0"), true),
        (product("-3.0e38f", "10.0f"), true),
        (product("1.0e308", "10.0"), false),
    ] {
        let source = format!("signFloat{{}}({operand})");
        let scope = ReadingScope::enter(ReadingMode::Default);
        let (term, _) = with_evaluation(EvaluationMode::Execution, || {
            simplified(&definition, &source)
        });
        assert_eq!(
            term,
            internal_term(&definition, &boolean(negative)),
            "Execution {operand}"
        );
        assert!(
            scope.readings().iter().any(|taken| {
                taken.parameter == "float-inexact-arithmetic-rounding"
                    && taken.reading == "nearest-even"
            }),
            "Execution {operand}: {:?}",
            scope.readings()
        );
    }
    for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
        for (operand, negative) in [
            (product("-1.5", "2.0"), true),
            (float("-1e0p113x15"), true),
            (float("-Infinity"), true),
            (float("-Infinityf"), true),
            (float("Infinityp113x15"), false),
            (product("1.5f", "2.0f"), false),
            (float("1e0p113x15"), false),
            (float("1.5f"), false),
        ] {
            let source = format!("signFloat{{}}({operand})");
            let (term, _) = with_evaluation(mode, || simplified(&definition, &source));
            assert_eq!(
                term,
                internal_term(&definition, &boolean(negative)),
                "{mode:?} {operand}"
            );
        }
    }
}

/// `0.0 /Float 0.0`, a NaN of binary64 no datum of which is named (float-zero-divisor's per-case
/// pick `nan-and-negative-zero` at a zero dividend).
const ZERO_OVER_ZERO: &str = r#"divFloat{}(\dv{SortFloat{}}("0.0"), \dv{SortFloat{}}("0.0"))"#;

/// `--Float` of the NaN token `nan`.
fn negated(nan: &str) -> String {
    format!(r#"negFloat{{}}(\dv{{SortFloat{{}}}}("{nan}"))"#)
}

/// The simplification of `source` in the current scope, its error kept.
fn attempt(definition: &BackendDefinition, source: &str) -> Result<Term, SimplificationError> {
    let term = internal_term(definition, source);
    unstopped::simplify(definition, &term, SimplificationOptions::default())
        .map(|simplification| simplification.term)
}

/// The readings `scope` recorded, as (parameter, reading) pairs.
fn taken(scope: &ReadingScope) -> Vec<(&'static str, &'static str)> {
    scope
        .readings()
        .iter()
        .map(|reading| (reading.parameter, reading.reading))
        .collect()
}

/// float-nan-literal-identity's `one-positive-nan`: the one NaN every NaN literal of a format
/// names has a positive sign. In a default-mode scope `signFloat` of each literal is `false`,
/// the decided default, taken and recorded at the application, in either evaluation mode.
///
/// `0.0 /Float 0.0` is no literal: float-zero-divisor's `nan-and-negative-zero` says a zero
/// divisor gives NaN and names no datum, so the quotient stays (a NaN of binary64), its own point
/// recorded, and `signFloat` of it reads no literal's sign: unevaluated, float-nan-literal-identity
/// not read (KCore's ruling 2026-12-04, a NaN an operation's row gives leaves its sign unnamed).
/// The contrast differs only in the NaN being a written literal. Moved: `signFloat(0.0 /Float
/// 0.0)` was `false`, the quotient written as the token `NaN` (a wrong value).
#[test]
fn a_literal_nan_is_positive_and_the_nan_of_zero_over_zero_has_no_named_sign() {
    let definition = definition();
    let identity = ("float-nan-literal-identity", "one-positive-nan");
    for mode in [EvaluationMode::Execution, EvaluationMode::Proof] {
        for nan in NANS {
            let source = sign(nan);
            let scope = ReadingScope::enter(ReadingMode::Default);
            let (term, _) = with_evaluation(mode, || simplified(&definition, &source));
            assert_eq!(
                term,
                internal_term(&definition, &boolean(false)),
                "{mode:?} {source}"
            );
            assert_eq!(taken(&scope), vec![identity], "{mode:?} {source}");
        }
        let source = format!("signFloat{{}}({ZERO_OVER_ZERO})");
        let scope = ReadingScope::enter(ReadingMode::Default);
        let (term, _) = with_evaluation(mode, || simplified(&definition, &source));
        assert_eq!(
            term,
            internal_term(&definition, &source),
            "{mode:?} {source}"
        );
        assert_eq!(
            taken(&scope),
            vec![("float-zero-divisor", "nan-and-negative-zero")],
            "{mode:?} {source}"
        );
    }
}

/// `--Float` of a NaN reads float-neg-nan (a NaN of the operand's format, which datum not said)
/// and the rest row float-nan-sign-after-negation (which NaN), whose one reading `rest` names
/// none (kk:t143-float-special-operands (c)). A default-mode execution records both and leaves
/// the application unevaluated, a NaN no sentence names, so `signFloat` of it reads no sign:
/// neither `false` nor `true`, and float-nan-literal-identity, which speaks of what a literal
/// names, is not read. The contrast is `signFloat(NaN)` itself, the literal's element, whose sign
/// that row decides (`false`, above). Moved: a default-mode run took krust's pick `sign-kept`,
/// the literal's element, and gave `false` (cause: a8's ruling of 2026-12-01, a NaN whose datum
/// the row leaves unnamed is given unnamed).
#[test]
fn the_sign_of_a_negated_nan_is_left_unnamed() {
    let definition = definition();
    for nan in ["NaN", "NaNf"] {
        let scope = ReadingScope::enter(ReadingMode::Default);
        let (term, _) = with_evaluation(EvaluationMode::Execution, || {
            simplified(&definition, &negated(nan))
        });
        assert_eq!(
            term,
            internal_term(&definition, &negated(nan)),
            "{nan}: --Float {nan} is left unevaluated"
        );
        assert_eq!(
            taken(&scope),
            vec![
                ("float-nan-sign-after-negation", "rest"),
                ("float-neg-nan", "neg-nan"),
            ],
            "{nan}"
        );
        drop(scope);
        let source = format!("signFloat{{}}({})", negated(nan));
        let scope = ReadingScope::enter(ReadingMode::Default);
        let (term, _) = with_evaluation(EvaluationMode::Execution, || {
            simplified(&definition, &source)
        });
        for value in [false, true] {
            assert_ne!(
                term,
                internal_term(&definition, &boolean(value)),
                "{source}"
            );
        }
        assert!(
            !taken(&scope).contains(&("float-nan-literal-identity", "one-positive-nan")),
            "{source}: {:?}",
            taken(&scope)
        );
        drop(scope);
    }
}

/// A strict run stops at `--Float` of a NaN, taking no reading; work in no scope withholds, the
/// application left as written.
#[test]
fn a_negated_nan_halts_strict_and_withholds_in_no_scope() {
    let definition = definition();
    let source = format!("signFloat{{}}({})", negated("NaN"));
    let written = internal_term(&definition, &source);
    for mode in [EvaluationMode::Execution, EvaluationMode::Proof] {
        let scope = ReadingScope::enter(ReadingMode::Strict);
        let result = with_evaluation(mode, || attempt(&definition, &source));
        assert!(
            matches!(&result, Err(SimplificationError::OpenPoint { points, .. })
                if *points == OpenPoint::FLOAT_NEG_NAN),
            "{mode:?} strict: {result:?}"
        );
        assert_eq!(taken(&scope), vec![], "{mode:?} strict");
        assert_eq!(
            scope.opened(),
            Some(OpenPoint::FLOAT_NEG_NAN.into()),
            "{mode:?} strict"
        );
        drop(scope);

        let result = with_evaluation(mode, || attempt(&definition, &source));
        assert_eq!(result, Ok(written.clone()), "{mode:?} no scope");
    }
}
