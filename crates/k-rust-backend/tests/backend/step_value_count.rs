//! kk:t400-ctor-functional's `one-value` (registry row `constructor-term-value-count`) at a
//! rewrite step's successor (a8's parting test 3(a), 2026-11-30).
//!
//! A rewrite axiom `a => b` states that each element of `a` has a successor among the elements
//! of `b`, not that every element of `b` is one. Where `b` applies a symbol t400's reader's test
//! selects ([ruling.kore] (3)), `b` denotes one element under `one-value` and may denote two
//! under `at-least-one`, the at-most part of `b`'s written one-value sentence being the erratum
//! there. With two, the finals are `{b1}` in one model and `{b2}` in another, and no list of
//! patterns, `[b]` included, denotes both: the end `[b]` is the end under `one-value` alone. So
//! a default-mode run records that reading, a strict run stops at
//! `open(constructor-term-value-count)` there, and a run under the named reading takes it.
//!
//! What does not part the end (TEST.md items 1, 2 and 4): a right side that is a variable, which
//! denotes one element of the term it is bound to at each match, so that each element of a
//! two-element start steps; a `function{}()` application, whose at most one value bounds the
//! selected term its equation gives; and a domain value of a hooked sort.

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::open_point::{NamedReadings, ReadingMode};
use k_rust_backend::rewrite::{
    ExecutionLeaf, ExecutionOptions, HaltReason, IndeterminateReason, Pattern,
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

const POINT: &str = "constructor-term-value-count";
const ONE_VALUE: (&str, &str) = ("constructor-term-value-count", "one-value");

/// `a`, `b`, `w`, `p` and `d` are selected by t400's test (symbol sentences at `SortS`, none of
/// the excluded attributes) and have their one-value sentences written; `f` is `function{}()`
/// and `total{}()` with the equation `f() = d()`, which bounds `d()`'s count, not `b()`'s (an
/// equation naming `b()` would bound `b()` too, TEST.md item 4, and `a => b` would part
/// nothing); and the hooked sort `Int` steps `0` to `1`.
const TEXT: &str = r#"
[]
module MAIN
  sort SortS{} []
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  symbol a{}() : SortS{} [constructor{}()]
  symbol b{}() : SortS{} [constructor{}()]
  symbol w{}(SortS{}) : SortS{} [constructor{}()]
  symbol p{}() : SortS{} [constructor{}()]
  symbol d{}() : SortS{} [constructor{}()]
  symbol f{}() : SortS{} [function{}(), total{}()]
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, a{}())) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, b{}())) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, w{}(K0:SortS{}))) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, p{}())) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, d{}())) []
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \top{R}()),
      \equals{SortS{}, R}(f{}(), \and{SortS{}}(d{}(), \top{SortS{}}()))
  ) []
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(a{}(), \top{SortS{}}()),
      \and{SortS{}}(b{}(), \top{SortS{}}())
  ) [label{}("written")]
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(w{}(X:SortS{}), \top{SortS{}}()),
      \and{SortS{}}(X:SortS{}, \top{SortS{}}())
  ) [label{}("bound")]
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(p{}(), \top{SortS{}}()),
      \and{SortS{}}(f{}(), \top{SortS{}}())
  ) [label{}("function")]
  axiom{} \rewrites{SortInt{}}(
      \and{SortInt{}}(\dv{SortInt{}}("0"), \top{SortInt{}}()),
      \and{SortInt{}}(\dv{SortInt{}}("1"), \top{SortInt{}}())
  ) [label{}("literal")]
endmodule []
"#;

fn definition() -> BackendDefinition {
    definition_of(TEXT)
}

fn definition_of(text: &str) -> BackendDefinition {
    let syntax = parse_definition(text).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
}

/// kk:t397-functional-attribute-alone's `functional-axiom`, as a leaf records it.
const FUNCTIONAL_AXIOM: (&str, &str) = ("functional-attribute-meaning", "functional-axiom");

/// Every symbol is selected by t400's test. `g` and `m` are written `functional{}()` beside
/// `constructor{}()`, `h` `injective{}()` beside it, `b` neither. `q => g` writes a functional
/// application alone; `r => h` an injective one; `s => m(b)` a functional one over `b`.
const FUNCTIONAL_TEXT: &str = r#"
[]
module MAIN
  sort SortS{} []
  symbol q{}() : SortS{} [constructor{}()]
  symbol r{}() : SortS{} [constructor{}()]
  symbol s{}() : SortS{} [constructor{}()]
  symbol b{}() : SortS{} [constructor{}()]
  symbol g{}() : SortS{} [constructor{}(), functional{}()]
  symbol m{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol h{}() : SortS{} [constructor{}(), injective{}()]
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(q{}(), \top{SortS{}}()),
      \and{SortS{}}(g{}(), \top{SortS{}}())
  ) [label{}("functional")]
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(r{}(), \top{SortS{}}()),
      \and{SortS{}}(h{}(), \top{SortS{}}())
  ) [label{}("injective")]
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(s{}(), \top{SortS{}}()),
      \and{SortS{}}(m{}(b{}()), \top{SortS{}}())
  ) [label{}("mixed")]
endmodule []
"#;

/// Each leaf of the run from `start` in `mode` under `named`: its term, its readings, and the
/// open point it stopped at, if any.
fn leaves(
    definition: &BackendDefinition,
    start: &str,
    mode: ReadingMode,
    named: NamedReadings,
) -> Vec<(
    k_rust_backend::term::Term,
    Vec<(String, String)>,
    Option<String>,
)> {
    let leaves: Vec<ExecutionLeaf> = k_rust_backend::rewrite::execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, start),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            named_readings: named,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
    .leaves;
    leaves
        .into_iter()
        .map(|leaf| {
            let readings = leaf
                .readings()
                .iter()
                .map(|reading| (reading.parameter.to_string(), reading.reading.to_string()))
                .collect();
            let halted = match &leaf.halt_reason {
                HaltReason::Indeterminate(IndeterminateReason::OpenPoint { point, .. })
                | HaltReason::Simplification(
                    k_rust_backend::simplify::SimplificationError::OpenPoint { point, .. },
                ) => Some(point.parameter_name().to_string()),
                _ => None,
            };
            (leaf.pattern.term, readings, halted)
        })
        .collect()
}

fn one_value(readings: &[(String, String)]) -> bool {
    has(readings, ONE_VALUE)
}

fn has(readings: &[(String, String)], wanted: (&str, &str)) -> bool {
    readings
        .iter()
        .any(|(parameter, reading)| (parameter.as_str(), reading.as_str()) == wanted)
}

fn named(ids: &[&str]) -> NamedReadings {
    NamedReadings::from_ids(ids).expect("the readings are named")
}

/// `q => g` with `g` written `functional{}()`: kk:t397's `functional-axiom` fixes `g()`'s count
/// to one whatever t400 reads (TEST.md item 4), so kk:t397 is asked first and t400 is not asked
/// where it reads. Default mode ends at `g` recording `functional-axiom` and not `one-value`;
/// strict mode with no named reading stops at the step, at kk:t397, the end being open on both;
/// a strict run under either named reading ends at `g`, recording that reading alone (under
/// `one-value`, kk:t397's stop is withdrawn).
#[test]
fn a_step_to_a_written_functional_term_rests_on_the_functional_axiom_first() {
    let definition = definition_of(FUNCTIONAL_TEXT);
    let g = internal_term(&definition, "g{}()");
    let run = |mode, ids: &[&str]| leaves(&definition, "q{}()", mode, named(ids));
    type Leaf = (
        k_rust_backend::term::Term,
        Vec<(String, String)>,
        Option<String>,
    );
    let ends_at_g_with = |leaves: &[Leaf], wanted: (&str, &str), other: (&str, &str)| {
        matches!(leaves, [(term, readings, None)]
            if *term == g && has(readings, wanted) && !has(readings, other))
    };
    let default = run(ReadingMode::Default, &[]);
    assert!(
        ends_at_g_with(&default, FUNCTIONAL_AXIOM, ONE_VALUE),
        "{default:#?}"
    );
    let strict = run(ReadingMode::Strict, &[]);
    assert!(
        matches!(strict.as_slice(), [(term, readings, Some(point))]
            if *term != g && readings.is_empty() && point == "functional-attribute-meaning"),
        "{strict:#?}"
    );
    let t397 = run(
        ReadingMode::Strict,
        &["kk:t397-functional-attribute-alone#functional-axiom"],
    );
    assert!(
        ends_at_g_with(&t397, FUNCTIONAL_AXIOM, ONE_VALUE),
        "{t397:#?}"
    );
    let t400 = run(ReadingMode::Strict, &["kk:t400-ctor-functional#one-value"]);
    assert!(ends_at_g_with(&t400, ONE_VALUE, FUNCTIONAL_AXIOM), "{t400:#?}");
    // krust has no code path under `stated-laws-only`: no run is named it.
    assert!(matches!(
        NamedReadings::from_ids(&["kk:t397-functional-attribute-alone#stated-laws-only"]),
        Err(k_rust_backend::open_point::NamedReadingError::NoCodePath { .. })
    ));
}

/// `injective{}()` states no value count (kk:t493's `injectivity-unless-equated`), so `r => h`
/// rests on t400's `one-value`; and `s => m(b)` writes `b` beside the functional `m`, whose
/// count kk:t397 does not fix, so it too rests on `one-value` alone. Each ends at its final in
/// default mode recording `one-value` and not `functional-axiom`, and a strict run stops at
/// `constructor-term-value-count`.
#[test]
fn an_injective_term_and_a_mixed_right_side_rest_on_one_value() {
    let definition = definition_of(FUNCTIONAL_TEXT);
    for (start, end) in [("r{}()", "h{}()"), ("s{}()", "m{}(b{}())")] {
        let end = internal_term(&definition, end);
        let default = leaves(
            &definition,
            start,
            ReadingMode::Default,
            NamedReadings::default(),
        );
        assert!(
            matches!(default.as_slice(), [(term, readings, None)]
                if *term == end && one_value(readings) && !has(readings, FUNCTIONAL_AXIOM)),
            "{start}: {default:#?}"
        );
        let strict = leaves(
            &definition,
            start,
            ReadingMode::Strict,
            NamedReadings::default(),
        );
        assert!(
            matches!(strict.as_slice(), [(term, _, Some(point))]
                if *term != end && point == POINT),
            "{start}: {strict:#?}"
        );
    }
}

/// `a => b` with `b` selected: default mode ends at `b` recording `one-value`; strict mode stops
/// at the step, short of `b`, taking no reading; a strict run under the named reading
/// `one-value` ends at `b` and records it.
#[test]
fn a_step_to_a_written_selected_term_rests_on_one_value() {
    let definition = definition();
    let b = internal_term(&definition, "b{}()");
    let default = leaves(
        &definition,
        "a{}()",
        ReadingMode::Default,
        NamedReadings::default(),
    );
    assert!(
        matches!(default.as_slice(), [(term, readings, None)]
            if *term == b && one_value(readings)),
        "{default:#?}"
    );
    let strict = leaves(
        &definition,
        "a{}()",
        ReadingMode::Strict,
        NamedReadings::default(),
    );
    assert!(
        matches!(strict.as_slice(), [(term, readings, Some(point))]
            if *term != b && !one_value(readings) && point == POINT),
        "{strict:#?}"
    );
    let granted = NamedReadings::from_ids(&["kk:t400-ctor-functional#one-value"])
        .expect("the reading is named");
    let granted = leaves(&definition, "a{}()", ReadingMode::Strict, granted);
    assert!(
        matches!(granted.as_slice(), [(term, readings, None)]
            if *term == b && one_value(readings)),
        "{granted:#?}"
    );
}

/// The non-parting controls: `w(X) => X` from `w(b)` (the right side a variable, so each
/// element of the start steps to itself and the finals are `[b]` in every model), `p => f` with
/// `f() = d()` (`f`'s at most one value bounds `d()`'s count), and `0 => 1` (a domain value of a
/// hooked sort). In both modes each ends at its final, recording no `one-value` and stopping
/// nowhere.
#[test]
fn a_bound_variable_a_function_and_a_domain_value_rest_on_no_count() {
    let definition = definition();
    for (start, end) in [
        ("w{}(b{}())", "b{}()"),
        ("p{}()", "d{}()"),
        (r#"\dv{SortInt{}}("0")"#, r#"\dv{SortInt{}}("1")"#),
    ] {
        let end = internal_term(&definition, end);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let leaves = leaves(&definition, start, mode, NamedReadings::default());
            assert!(
                matches!(leaves.as_slice(), [(term, readings, None)]
                    if *term == end && !one_value(readings)),
                "{start} {mode:?}: {leaves:#?}"
            );
        }
    }
}
