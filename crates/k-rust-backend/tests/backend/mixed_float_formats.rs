//! A Float operation over a binary32 and a binary64 operand has a result whose format domains.md
//! does not name. At the seven operations kk:t145-float-arith-two-formats names (`+Float`,
//! `-Float`, `*Float`, `/Float`, `%Float`, `^Float`, `atan2Float`) that is the registry's point
//! float-arith-mixed-formats, decided some-value: the result is a Float of a format no text
//! names, so a run takes that reading and leaves the application unevaluated as a defined value,
//! in either evaluation mode, and work in no scope withholds. (Moved: `/Float` was k-rust's
//! binary64 pick inside an execution, class float-destination.) `minFloat` and `maxFloat` over two
//! finite formats' values that differ are the operand they select, in its own format
//! (kk:t821-float-max-min-formats (3)); at one value they are one of the two data, unnamed (t821
//! (4)), and at a NaN or an infinity no entry rules them (t821 (7)): unevaluated, no class.

use k_rust_backend::{
    builtin::{HookOutcome, UnsupportedHookReason, chosen_value},
    definition::BackendDefinition,
    diagnostic::{self, BackendDiagnostic},
    evaluation::{EvaluationMode, current, with_evaluation},
    ill_formed::IllFormed,
    open_point::{OpenPoint, ReadingMode, ReadingScope},
    rule::Predicate,
    simplify::SimplificationOptions,
    smt::NoSolver,
    term::Term,
};
use k_rust_domain::float::FloatFormat;
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{internal_term, unstopped};

const FIXTURE: &str = r#"[]
module MAIN
  hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-symbol divFloat{}(SortFloat{}, SortFloat{}) : SortFloat{}
    [function{}(), hook{}("FLOAT.div")]
  hooked-symbol addFloat{}(SortFloat{}, SortFloat{}) : SortFloat{}
    [function{}(), hook{}("FLOAT.add")]
  hooked-symbol maxFloat{}(SortFloat{}, SortFloat{}) : SortFloat{}
    [function{}(), hook{}("FLOAT.max")]
  hooked-symbol minFloat{}(SortFloat{}, SortFloat{}) : SortFloat{}
    [function{}(), hook{}("FLOAT.min")]
  hooked-symbol gtFloat{}(SortFloat{}, SortFloat{}) : SortBool{}
    [function{}(), hook{}("FLOAT.gt")]
endmodule []"#;

fn definition() -> BackendDefinition {
    let syntax = parse_definition(FIXTURE).expect("mixed Float fixture should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("mixed Float fixture should internalize")
}

fn float(token: &str) -> String {
    format!(r#"\dv{{SortFloat{{}}}}("{token}")"#)
}

fn apply(symbol: &str, left: &str, right: &str) -> String {
    format!("{symbol}{{}}({}, {})", float(left), float(right))
}

/// The simplification of `source`, and the diagnostics it emitted.
fn simplified(definition: &BackendDefinition, source: &str) -> (Term, Vec<BackendDiagnostic>) {
    let term = internal_term(definition, source);
    let (result, diagnostics) = diagnostic::collect(|| {
        unstopped::simplify(definition, &term, SimplificationOptions::default())
    });
    (
        result
            .expect("a Float application simplifies without an error")
            .term,
        diagnostics,
    )
}

const BINARY32: [&str; 3] = ["0.1f", "0.1p24x8", "0.1p024x008"];
const BINARY64: [&str; 3] = ["2.0", "2.0d", "2.0p53x11"];

/// Every spelling of a binary32 operand against every spelling of a binary64 one, in both orders.
fn mixed_pairs() -> Vec<(&'static str, &'static str)> {
    let mut pairs = Vec::new();
    for single in BINARY32 {
        for double in BINARY64 {
            pairs.push((single, double));
            pairs.push((double, single));
        }
    }
    pairs
}

/// In a default-mode run a mixed `/Float` takes float-arith-mixed-formats' some-value and
/// records it, in either evaluation mode: it stays unevaluated (no binary64 quotient, not even
/// inside an execution), without the unsupported-hook warning, and is a defined value: its
/// `\ceil` holds. Every spelling of each format is read as that format, so none slips past to
/// be evaluated. Outside a run a mixed `+Float` is not evaluated either.
#[test]
fn a_mixed_format_operation_stays_unevaluated_and_defined_in_a_run() {
    let definition = definition();
    assert_eq!(current(), EvaluationMode::Proof);
    for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
        for (left, right) in mixed_pairs() {
            let source = apply("divFloat", left, right);
            let scope = ReadingScope::enter(ReadingMode::Default);
            let (term, diagnostics) = with_evaluation(mode, || simplified(&definition, &source));
            assert_eq!(
                term,
                internal_term(&definition, &source),
                "{mode:?} {source}: {term:?}"
            );
            assert!(diagnostics.is_empty(), "{mode:?} {source}: {diagnostics:?}");
            let ceil = with_evaluation(mode, || {
                unstopped::simplify_predicate_with_solver(
                    &definition,
                    &Predicate::Ceil(term),
                    &[],
                    SimplificationOptions::default(),
                    &NoSolver,
                )
            })
            .expect("the definedness of a mixed Float operation simplifies");
            assert_eq!(ceil, Predicate::True, "{mode:?} {source}");
            assert!(
                scope.readings().iter().any(|taken| {
                    taken.parameter == "float-arith-mixed-formats" && taken.reading == "some-value"
                }),
                "{mode:?} {source}: {:?}",
                scope.readings()
            );
        }
    }
    let source = apply("addFloat", "0.1f", "0.2");
    let (term, _) = simplified(&definition, &source);
    assert_eq!(term, internal_term(&definition, &source), "{source}");
}

/// kk:t821-float-max-min-formats (3): `maxFloat(1.5f, 1.0)` is `1.5f` and `minFloat(1.5f, 1.0)`
/// is `1.0`, the operand itself in its own format, in either order and in every evaluation mode,
/// with no diagnostic: no text leaves it open. (Moved: outside an execution it stayed
/// unevaluated, k-rust's binary64 widening, class float-destination.) The contrast differs only
/// in the values: `maxFloat(1.0f, 1.0)`, two data of one value of which the text names neither
/// (t821 (4)), stays unevaluated as a defined value in every mode, and `maxFloat(Infinityf,
/// 1.0)`, which no entry rules (t821 (7)), stays unevaluated with its definedness unknown at no
/// point, while `maxFloat(NaNf, 1.0)`, unruled too, takes the declaration reading, t468's point.
/// (Moved: the first was class float-destination, the NaN the operand `1.0`.)
#[test]
fn min_and_max_over_two_formats_give_the_selected_operand_in_every_mode() {
    let definition = definition();
    for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
        for (symbol, expected) in [
            ("maxFloat", "1.50000000e+00p24x8"),
            ("minFloat", "1.0000000000000000e+00p53x11"),
        ] {
            for (left, right) in [("1.5f", "1.0"), ("1.0", "1.5f")] {
                let source = apply(symbol, left, right);
                let (term, diagnostics) =
                    with_evaluation(mode, || simplified(&definition, &source));
                assert_eq!(
                    term,
                    internal_term(&definition, &float(expected)),
                    "{mode:?} {source}"
                );
                assert!(diagnostics.is_empty(), "{mode:?} {source}: {diagnostics:?}");
            }
        }
    }
    for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
        // One value, two data (t821 (4)): unevaluated, defined, so no warning.
        let source = apply("maxFloat", "1.0f", "1.0");
        let (term, diagnostics) = with_evaluation(mode, || simplified(&definition, &source));
        assert_eq!(
            term,
            internal_term(&definition, &source),
            "{mode:?} {source}"
        );
        assert!(diagnostics.is_empty(), "{mode:?} {source}: {diagnostics:?}");
        // An infinity at two formats, unruled (t821 (7)): unevaluated, its definedness unknown
        // at `maxFloat`, declared not `total`, so warned, at no open point. (Re-pinned at the
        // FLOATMERGE-6 merge from `NaNf`: a NaN operand takes the declaration reading.)
        let source = apply("maxFloat", "Infinityf", "1.0");
        let (term, diagnostics) = with_evaluation(mode, || simplified(&definition, &source));
        assert_eq!(
            term,
            internal_term(&definition, &source),
            "{mode:?} {source}"
        );
        assert!(
            !diagnostics.is_empty()
                && diagnostics.iter().all(|diagnostic| matches!(
                    diagnostic,
                    BackendDiagnostic::UnsupportedHookUnevaluated {
                        reason: UnsupportedHookReason::Unspecified { point: None, .. },
                        ..
                    }
                )),
            "{mode:?} {source}: {diagnostics:?}"
        );
        // A NaN at two formats, unruled too: the declaration reading
        // (`builtin::declaration_reading`), kk:t468-rand-uuid-results's point at `maxFloat`,
        // declared not `total`, which work in no reading scope withholds.
        let source = apply("maxFloat", "NaNf", "1.0");
        let (term, diagnostics) = with_evaluation(mode, || simplified(&definition, &source));
        assert_eq!(
            term,
            internal_term(&definition, &source),
            "{mode:?} {source}"
        );
        assert!(
            !diagnostics.is_empty()
                && diagnostics.iter().all(|diagnostic| matches!(
                    diagnostic,
                    BackendDiagnostic::UnsupportedHookUnevaluated {
                        reason: UnsupportedHookReason::Unspecified { point: Some(point), .. },
                        ..
                    } if point.parameter_name() == "random-and-uuid-results"
                )),
            "{mode:?} {source}: {diagnostics:?}"
        );
    }
    // No class at two formats, whatever the values: no execution picks a datum there.
    let class = |left: &str, right: &str| {
        let arguments = [
            internal_term(&definition, &float(left)),
            internal_term(&definition, &float(right)),
        ];
        chosen_value("FLOAT.max", &arguments, HookOutcome::Unknown, false)
            .map(|chosen| chosen.class)
    };
    assert_eq!(class("1.0f", "1.0"), None);
    assert_eq!(class("1.5f", "1.0"), None);
    assert_eq!(class("NaNf", "NaN"), None);
}

/// Work in no reading scope withholds at a mixed `/Float`, in either evaluation mode: the
/// application stays unevaluated, warned as at the point float-arith-mixed-formats with its
/// definedness unknown, since such work takes no reading of the point.
#[test]
fn a_mixed_format_operation_withholds_in_no_scope() {
    let definition = definition();
    for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
        for (left, right) in mixed_pairs() {
            let source = apply("divFloat", left, right);
            let (term, diagnostics) = with_evaluation(mode, || simplified(&definition, &source));
            assert_eq!(
                term,
                internal_term(&definition, &source),
                "{mode:?} {source}: {term:?}"
            );
            assert!(
                !diagnostics.is_empty()
                    && diagnostics.iter().all(|diagnostic| matches!(
                        diagnostic,
                        BackendDiagnostic::UnsupportedHookUnevaluated {
                            hook,
                            reason: UnsupportedHookReason::Unspecified {
                                point: Some(point),
                                defined: false,
                                ..
                            },
                        } if hook == "FLOAT.div" && *point == OpenPoint::FLOAT_ARITH_MIXED_FORMATS
                    )),
                "{mode:?} {source}: {diagnostics:?}"
            );
        }
    }
}

/// One format is evaluated in every mode, and so is a comparison of two formats, which needs no
/// result format.
#[test]
fn one_format_and_mixed_comparisons_are_evaluated_in_every_mode() {
    let definition = definition();
    for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
        let (term, _) = with_evaluation(mode, || {
            simplified(&definition, &apply("divFloat", "0.1f", "2.0f"))
        });
        assert_eq!(
            term,
            internal_term(&definition, &float("5.00000007e-02p24x8")),
            "{mode:?}"
        );
        let (term, _) = with_evaluation(mode, || {
            simplified(&definition, &apply("gtFloat", "0.1f", "0.1"))
        });
        assert_eq!(
            term,
            internal_term(&definition, r#"\dv{SortBool{}}("true")"#),
            "{mode:?}"
        );
    }
}

/// A definition with one nullary function `head` of sort `Float` per pair of `equations`, each
/// defined by its equation `head() = right` labelled `head`. `seed()` and `degree()` are `Int`
/// functions without equations, so no load folds what holds them.
fn equations_definition(equations: &[(&str, String)]) -> BackendDefinition {
    let symbols = equations
        .iter()
        .map(|(head, _)| format!("  symbol {head}{{}}() : SortFloat{{}} [function{{}}()]\n"))
        .collect::<String>();
    let axioms = equations
        .iter()
        .map(|(head, right)| {
            format!(
                "  axiom{{R}} \\implies{{R}}(\\and{{R}}(\\top{{R}}(), \\top{{R}}()), \\equals{{SortFloat{{}}, R}}({head}{{}}(), \\and{{SortFloat{{}}}}({right}, \\top{{SortFloat{{}}}}()))) [label{{}}(\"{head}\")]\n"
            )
        })
        .collect::<String>();
    let source = format!(
        r#"[]
module MAIN
  hooked-sort SortFloat{{}} [hook{{}}("FLOAT.Float"), hasDomainValues{{}}()]
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  hooked-symbol addFloat{{}}(SortFloat{{}}, SortFloat{{}}) : SortFloat{{}}
    [function{{}}(), hook{{}}("FLOAT.add")]
  hooked-symbol maxFloat{{}}(SortFloat{{}}, SortFloat{{}}) : SortFloat{{}}
    [function{{}}(), hook{{}}("FLOAT.max")]
  hooked-symbol int2Float{{}}(SortInt{{}}, SortInt{{}}, SortInt{{}}) : SortFloat{{}}
    [function{{}}(), hook{{}}("FLOAT.int2float")]
  hooked-symbol rootFloat{{}}(SortFloat{{}}, SortInt{{}}) : SortFloat{{}}
    [function{{}}(), hook{{}}("FLOAT.root")]
  symbol seed{{}}() : SortInt{{}} [function{{}}()]
  symbol degree{{}}() : SortInt{{}} [function{{}}()]
{symbols}{axioms}endmodule []"#
    );
    let syntax = parse_definition(&source).expect("the equations should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the equations should internalize")
}

fn int(value: &str) -> String {
    format!(r#"\dv{{SortInt{{}}}}("{value}")"#)
}

/// The labels of the equations the load names as mixed-format applications, each with the two
/// formats it names, in the order the load names them.
fn named_mixed(definition: &BackendDefinition) -> Vec<(String, FloatFormat, FloatFormat)> {
    k_rust_backend::ill_formed::ill_formed_uses(definition)
        .into_iter()
        .map(|found| match found.found {
            IllFormed::MixedFormats { left, right, .. } => (
                found
                    .attributes
                    .label
                    .clone()
                    .expect("every equation is labelled"),
                left,
                right,
            ),
            other => panic!("only mixed applications are written: {other:?}"),
        })
        .collect()
}

/// The load's scan for ill-formed Float applications reads each node's evident format once: a
/// left-nested chain of 20,000 binary32 additions under a binary64 operand is named once, as
/// the outermost application, and the scan takes a time linear in the chain (it read the
/// chain's whole left spine again at every level, quadratic in its depth, and recursed once per
/// level on the calling thread).
#[test]
fn the_load_reads_the_formats_of_a_deep_float_chain_in_linear_time() {
    let mut chain = format!("int2Float{{}}(seed{{}}(), {}, {})", int("24"), int("8"));
    for _ in 0..20_000 {
        chain = format!("addFloat{{}}({chain}, {})", float("1.0f"));
    }
    let chain = format!("addFloat{{}}({chain}, {})", float("2.0"));
    let definition = equations_definition(&[("chain", chain)]);
    let start = std::time::Instant::now();
    let named = named_mixed(&definition);
    let elapsed = start.elapsed();
    assert_eq!(
        named,
        vec![(
            "chain".to_owned(),
            FloatFormat::of(24, 8),
            FloatFormat::of(53, 11)
        )]
    );
    assert!(
        elapsed < std::time::Duration::from_secs(5),
        "the scan of a 20,000-level chain took {elapsed:?}"
    );
}

/// `rootFloat` has its radicand's format only where the amendments fix its result (AM-4, AM-11):
/// a positive odd degree, or a positive even one at a radicand literal whose sign bit is clear.
/// A degree of 0 or below, an even root of a negative value or of `-0.0`, a degree the form does
/// not fix and an even root of a radicand whose sign the form does not fix are outside-domain in
/// some model, where every `Float`, of either format, is a value, so their sum with a binary64
/// operand is not named. So is a root of a NaN (`rootFloat(NaNf, 2)`): no sentence states a value
/// there, only the declaration constrains the application, and the Float it is may be of any
/// format (`builtin::evident_format`; moved, cause FLOATNAN-K-3: it was named, binary32).
#[test]
fn a_root_has_its_operands_format_only_where_the_amendments_fix_its_result() {
    let unknown = format!("int2Float{{}}(seed{{}}(), {}, {})", int("24"), int("8"));
    let sum = |radicand: &str, degree: &str| {
        format!(
            "addFloat{{}}(rootFloat{{}}({radicand}, {degree}), {})",
            float("1.0")
        )
    };
    let equations = [
        ("even", sum(&float("4.0f"), &int("2"))),
        ("evenzero", sum(&float("0.0f"), &int("2"))),
        ("evennan", sum(&float("NaNf"), &int("2"))),
        ("odd", sum(&float("-8.0f"), &int("3"))),
        ("oddunknown", sum(&unknown, &int("3"))),
        ("zero", sum(&float("4.0f"), &int("0"))),
        ("negative", sum(&float("4.0f"), &int("-3"))),
        ("symbolic", sum(&float("4.0f"), "degree{}()")),
        ("evennegative", sum(&float("-8.0f"), &int("2"))),
        ("evenminuszero", sum(&float("-0.0f"), &int("2"))),
        ("evenunknown", sum(&unknown, &int("2"))),
    ];
    let definition = equations_definition(&equations);
    let mut named = named_mixed(&definition)
        .into_iter()
        .map(|(label, left, right)| {
            assert_eq!(
                (left, right),
                (FloatFormat::of(24, 8), FloatFormat::of(53, 11))
            );
            label
        })
        .collect::<Vec<_>>();
    named.sort();
    assert_eq!(named, ["even", "evenzero", "odd", "oddunknown"]);
}

/// The load names no `maxFloat` over two formats: its declaration takes every pair of floats and
/// its value is one of the operands (kk:t523-float-max-min (2)), so it is no ill-formed use, and
/// its result has no evident format, which one of the two is not fixed by the form (`mixed`,
/// `sum`). (Moved: `maxFloat` over two evident formats was named.) The contrast differs only in
/// the formats agreeing: `maxFloat` of two binary32 operands is binary32, so its sum with a
/// binary64 operand is named (`one`).
#[test]
fn the_load_names_no_max_over_two_formats() {
    let max = |left: &str, right: &str| format!("maxFloat{{}}({}, {})", float(left), float(right));
    let equations = [
        ("mixed", max("1.0f", "2.0")),
        (
            "sum",
            format!("addFloat{{}}({}, {})", max("1.0f", "2.0"), float("1.0")),
        ),
        (
            "one",
            format!("addFloat{{}}({}, {})", max("1.0f", "2.0f"), float("1.0")),
        ),
    ];
    let definition = equations_definition(&equations);
    assert_eq!(
        named_mixed(&definition),
        [(
            "one".to_owned(),
            FloatFormat::of(24, 8),
            FloatFormat::of(53, 11)
        )]
    );
}
