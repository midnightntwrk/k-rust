//! kk:t400-ctor-functional's `one-value` (registry row `constructor-term-value-count`) at the
//! end a rewrite step's successor reaches (a8's parting test 3(a), 2026-11-30; ruling a8, which
//! sites ask t400: the end, not the step).
//!
//! A rewrite axiom `a => b` states that each element of `a` has a successor among the elements
//! of `b`, not that every element of `b` is one. Where `b` applies a symbol t400's reader's test
//! selects ([ruling.kore] (3)), `b` denotes one element under `one-value` and may denote two
//! under `at-least-one`, the at-most part of `b`'s written one-value sentence being the erratum
//! there. The step itself is sound under both readings: the successors lie among `b`'s elements
//! either way. With two, the finals are `{b1}` in one model and `{b2}` in another, and no list
//! of patterns, `[b]` included, denotes both: the end `[b]` is the end under `one-value` alone.
//! So the count the step introduced is carried to the leaf, and a default-mode run records the
//! reading there, a strict run stops at `open(constructor-term-value-count)` at the leaf holding
//! `b`, and a run under the named reading takes it.
//!
//! What does not part the end (TEST.md items 1, 2 and 4): a right side that is a variable, which
//! denotes one element of the term it is bound to at each match, so that each element of a
//! two-element start steps; a `function{}()` application, whose at most one value bounds the
//! selected term its equation gives, the selected arguments the rule writes in it owing only
//! where the value still holds them; the unit of a selected symbol's unit law, which the law
//! bounds to one element; and a domain value of a hooked sort.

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

/// A leaf as [`leaves`] gives it: its term, its readings, and the open point it stopped at.
type Leaf = (
    k_rust_backend::term::Term,
    Vec<(String, String)>,
    Option<String>,
);

/// Each leaf of the run from `start` in `mode` under `named`: its term, its readings, and the
/// open point it stopped at, if any.
fn leaves(
    definition: &BackendDefinition,
    start: &str,
    mode: ReadingMode,
    named: NamedReadings,
) -> Vec<Leaf> {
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
                HaltReason::Indeterminate(IndeterminateReason::OpenPoint { points, .. })
                | HaltReason::Simplification(
                    k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. },
                ) => Some(points.to_string()),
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

/// `q => g` with `g`, selected by t400's test, written `functional{}()` and no one-value
/// sentence. `g()` denotes more than one element only where both t400 reads `at-least-one` and
/// kk:t397's reading of the attribute states nothing; under t397's `functional-axiom` the
/// attribute is the sentence `∃y. g() = y`, exactly one value, and under t400's `one-value` so
/// is `g()` (ruling a8, 2026-12-02, from KRS's T400K survey; it replaces ruling a8 (1)'s t397
/// alone here). So the end rests on the pair, either sufficing. Default mode ends at `g`
/// recording both readings; a strict run naming neither halts at the leaf holding `g`, its stop
/// naming its whole open set {t397, t400}, either of which a named reading answers (ruling
/// STOPSET: a stop names every point of its set); a strict run naming either reading alone ends at `g`
/// recording that one and not the other. The strict halt is at the leaf, not short of it: the
/// step `q => g` is sound under both readings (its successor lies among `g`'s elements), and
/// only the leaf's claim that each element of `g` is a reached end parts them. Contrast:
/// [`an_injective_term_rests_on_one_value`], `h` written no `functional{}()`, rests on t400
/// alone.
#[test]
fn a_step_to_a_written_functional_term_rests_on_either_reading_of_the_pair() {
    let definition = definition_of(FUNCTIONAL_TEXT);
    let g = internal_term(&definition, "g{}()");
    let run = |mode, ids: &[&str]| leaves(&definition, "q{}()", mode, named(ids));
    let ends_at_g_with = |leaves: &[Leaf], wanted: (&str, &str), other: (&str, &str)| {
        matches!(leaves, [(term, readings, None)]
            if *term == g && has(readings, wanted) && !has(readings, other))
    };
    let default = run(ReadingMode::Default, &[]);
    assert!(
        matches!(default.as_slice(), [(term, readings, None)]
            if *term == g && has(readings, FUNCTIONAL_AXIOM) && one_value(readings)),
        "{default:#?}"
    );
    let strict = run(ReadingMode::Strict, &[]);
    assert!(
        matches!(strict.as_slice(), [(term, readings, Some(point))]
            if *term == g
                && readings.is_empty()
                && point == "functional-attribute-meaning, constructor-term-value-count"),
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
    assert!(
        ends_at_g_with(&t400, ONE_VALUE, FUNCTIONAL_AXIOM),
        "{t400:#?}"
    );
    // krust has no code path under `stated-laws-only`: no run is named it.
    assert!(matches!(
        NamedReadings::from_ids(&["kk:t397-functional-attribute-alone#stated-laws-only"]),
        Err(k_rust_backend::open_point::NamedReadingError::NoCodePath { .. })
    ));
}

/// `injective{}()` states no value count (kk:t493's `injectivity-unless-equated`), and nothing
/// else is written of `h`, so `r => h` rests on t400's `one-value` alone. It ends at `h` in
/// default mode recording `one-value` and not `functional-axiom`, and a strict run halts at
/// `constructor-term-value-count` at the leaf holding `h`: the step is sound under both
/// readings, and only the leaf's end claim parts them.
#[test]
fn an_injective_term_rests_on_one_value() {
    let definition = definition_of(FUNCTIONAL_TEXT);
    let (start, end) = ("r{}()", "h{}()");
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
            if *term == end && point == POINT),
        "{start}: {strict:#?}"
    );
}

/// `s => m(b)` writes `b`, of which nothing is written (t400's `one-value` alone), beside `m`,
/// written `functional{}()` with no one-value sentence (the pair, t400's `one-value` or
/// kk:t397's `functional-axiom`, either sufficing; ruling a8, 2026-12-02): the end rests on `b`'s
/// reading and on `m`'s pair. Default mode ends at `m(b)` recording both readings; a strict run
/// naming nothing halts at the leaf `m(b)` at `constructor-term-value-count`, `b`'s single
/// reading asked before the pair; one naming `functional-axiom` alone halts there too, `b`
/// resting on t400 alone; one naming `one-value` alone ends at `m(b)`, which answers `b` and
/// `m`'s pair at once; one naming both ends at `m(b)`. The strict halts hold the leaf: the step
/// is sound under both readings, and only the leaf's end claim parts them.
#[test]
fn a_mixed_right_side_rests_on_each_applications_reading() {
    let definition = definition_of(FUNCTIONAL_TEXT);
    let end = internal_term(&definition, "m{}(b{}())");
    let run = |mode, ids: &[&str]| leaves(&definition, "s{}()", mode, named(ids));
    let default = run(ReadingMode::Default, &[]);
    assert!(
        matches!(default.as_slice(), [(term, readings, None)]
            if *term == end && one_value(readings) && has(readings, FUNCTIONAL_AXIOM)),
        "{default:#?}"
    );
    let t400 = run(ReadingMode::Strict, &["kk:t400-ctor-functional#one-value"]);
    assert!(
        matches!(t400.as_slice(), [(term, readings, None)]
            if *term == end && one_value(readings) && !has(readings, FUNCTIONAL_AXIOM)),
        "{t400:#?}"
    );
    for (ids, stop) in [
        (&[][..], POINT),
        (
            &["kk:t397-functional-attribute-alone#functional-axiom"][..],
            POINT,
        ),
    ] {
        let strict = run(ReadingMode::Strict, ids);
        assert!(
            matches!(strict.as_slice(), [(term, _, Some(point))]
                if *term == end && point == stop),
            "{ids:?}: {strict:#?}"
        );
    }
    let both = run(
        ReadingMode::Strict,
        &[
            "kk:t397-functional-attribute-alone#functional-axiom",
            "kk:t400-ctor-functional#one-value",
        ],
    );
    assert!(
        matches!(both.as_slice(), [(term, readings, None)]
            if *term == end && one_value(readings) && has(readings, FUNCTIONAL_AXIOM)),
        "{both:#?}"
    );
}

/// `a => b` with `b` selected: default mode ends at `b` recording `one-value`; strict mode halts
/// at the leaf holding `b`, taking no reading; a strict run under the named reading `one-value`
/// ends at `b` and records it. The strict halt is at the leaf, not short of `b`: the step
/// `a => b` is sound under both readings (`a`'s successor lies among `b`'s elements either way),
/// and only the leaf's claim that each element of `b` is a reached end parts them.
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
            if *term == b && !one_value(readings) && point == POINT),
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

/// Steps whose right side writes the selected `doneB`, `doneS` or `doneI`, at which the step's
/// answer is settled by something else before any successor exists: `refused` writes
/// `memsetBytes` (`BYTES.memset`, no equation) at constructor-like arguments past the end of its
/// bytes (kk:t179-memset-bounds, off the hook's stated values, which it is not evaluated at), so
/// the step is the unsupported-hook refusal; `held`'s `requires` reads `2 ^Int -1`
/// (int-pow-negative, kk:t202-int-pow-negative), at which a strict run stops before the step;
/// `blocked` writes `chrChar(-1)`, which has no value under chr-ord-off-range's default
/// `no-value`, so a default-mode step has no successor and takes `applied-blocks`.
const SETTLED_TEXT: &str = r#"
[]
module MAIN
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
  hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
  hooked-symbol memsetBytes{}(SortBytes{}, SortInt{}, SortInt{}, SortInt{}) : SortBytes{}
    [function{}(), hook{}("BYTES.memset")]
  hooked-symbol pow{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.pow")]
  hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
    [function{}(), total{}(), hook{}("INT.eq")]
  hooked-symbol chrChar{}(SortInt{}) : SortString{} [function{}(), hook{}("STRING.chr")]
  sort SortC{} []
  symbol refused{}() : SortC{} [constructor{}()]
  symbol held{}() : SortC{} [constructor{}()]
  symbol blocked{}() : SortC{} [constructor{}()]
  symbol doneB{}(SortBytes{}) : SortC{} [constructor{}()]
  symbol doneS{}(SortString{}) : SortC{} [constructor{}()]
  symbol doneI{}(SortInt{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(refused{}(), \top{SortC{}}()),
      doneB{}(memsetBytes{}(\dv{SortBytes{}}("abc"), \dv{SortInt{}}("1"), \dv{SortInt{}}("5"),
          \dv{SortInt{}}("120")))
  ) [label{}("refused")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(held{}(), \equals{SortBool{}, SortC{}}(
          eqInt{}(pow{}(\dv{SortInt{}}("2"), \dv{SortInt{}}("-1")), \dv{SortInt{}}("0")),
          \dv{SortBool{}}("true"))),
      doneI{}(\dv{SortInt{}}("1"))
  ) [label{}("held")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(blocked{}(), \top{SortC{}}()),
      doneS{}(chrChar{}(\dv{SortInt{}}("-1")))
  ) [label{}("blocked")]
endmodule []
"#;

/// The named reading `one-value`, or none.
fn granted(grant: bool) -> NamedReadings {
    if grant {
        named(&["kk:t400-ctor-functional#one-value"])
    } else {
        NamedReadings::default()
    }
}

/// `readings` as a run with or without the named `one-value` lists them: a run under named
/// readings takes each before its first step and lists it on every path, whatever its steps ask
/// (`open_point::take_load_readings`), so a granted run's leaves list `one-value` beside what its
/// steps recorded, and nothing else. That listing is by design and is not a step's record: a
/// named reading is the run's, stated of the whole run by its request, so every path is under
/// it; what a step records is only what that step used. So the grant moves nothing but the
/// listed reading: the records of the steps and the halts are those of the unnamed run.
fn listed(grant: bool, readings: &[(String, String)]) -> Vec<(String, String)> {
    let mut readings = readings.to_vec();
    if grant && !one_value(&readings) {
        readings.push((ONE_VALUE.0.to_string(), ONE_VALUE.1.to_string()));
        readings.sort_unstable();
    }
    readings
}

/// The depth and halt of each leaf of the run from `start` of [`SETTLED_TEXT`] in `mode`, with or
/// without the named `one-value`.
fn halts(start: &str, mode: ReadingMode, grant: bool) -> Vec<(u64, HaltReason)> {
    let definition = definition_of(SETTLED_TEXT);
    k_rust_backend::rewrite::execute_with_solver(
        &definition,
        Pattern {
            term: internal_term(&definition, start),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            named_readings: granted(grant),
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
    .leaves
    .into_iter()
    .map(|leaf| (leaf.depth, leaf.halt_reason))
    .collect()
}

/// `refused => doneB(memsetBytes(...))`: the step is the unsupported-hook refusal of
/// `BYTES.memset`, no step taken, in both modes, with or without the named reading; no
/// successor exists, so nothing rests on its count: the leaf records no reading of the step
/// (a granted run lists its named one alone, [`listed`]) and stops at no point.
#[test]
fn a_refused_step_records_no_count() {
    let definition = definition_of(SETTLED_TEXT);
    let start = internal_term(&definition, "refused{}()");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        for grant in [false, true] {
            let leaves = leaves(&definition, "refused{}()", mode, granted(grant));
            assert!(
                matches!(leaves.as_slice(), [(term, readings, None)]
                    if *term == start && *readings == listed(grant, &[])),
                "{mode:?} {grant}: {leaves:#?}"
            );
            let halts = halts("refused{}()", mode, grant);
            assert!(
                matches!(halts.as_slice(), [(0, HaltReason::Simplification(
                    k_rust_backend::simplify::SimplificationError::UnsupportedHook { hook, .. },
                ))] if hook == "BYTES.memset"),
                "{mode:?} {grant}: {halts:#?}"
            );
        }
    }
}

/// `held => doneI(1) requires 2 ^Int -1 ==Int 0`: a strict run stops before the step at
/// int-pow-negative, with or without the named `one-value`, and reports that point, not the
/// step's count, recording nothing of the step (a granted run lists its named reading alone,
/// [`listed`]): the step is not taken.
#[test]
fn a_hook_stop_before_the_step_reports_the_hook_point_and_records_no_count() {
    let definition = definition_of(SETTLED_TEXT);
    let start = internal_term(&definition, "held{}()");
    for grant in [false, true] {
        let leaves = leaves(&definition, "held{}()", ReadingMode::Strict, granted(grant));
        assert!(
            matches!(leaves.as_slice(), [(term, readings, Some(point))]
                if *term == start && *readings == listed(grant, &[])
                    && point == "int-pow-negative"),
            "{grant}: {leaves:#?}"
        );
    }
}

/// `blocked => doneS(chrChar(-1))` in default mode: `chrChar(-1)` has no value under
/// `no-value`, so the step has no successor and takes `applied-blocks`; nothing rests on a
/// successor's count, so no leaf of the unnamed run records `one-value`, and naming that
/// reading changes nothing a default run ends with, nor what its steps record: its leaves list
/// the named reading beside the same records ([`listed`]).
#[test]
fn a_default_step_with_no_successor_records_no_count_named_or_not() {
    let definition = definition_of(SETTLED_TEXT);
    let unnamed = leaves(
        &definition,
        "blocked{}()",
        ReadingMode::Default,
        granted(false),
    );
    let named = leaves(
        &definition,
        "blocked{}()",
        ReadingMode::Default,
        granted(true),
    );
    assert!(
        !unnamed.is_empty() && unnamed.iter().all(|(_, readings, _)| !one_value(readings)),
        "{unnamed:#?}"
    );
    let unnamed_listed: Vec<_> = unnamed
        .iter()
        .map(|(term, readings, point)| (term.clone(), listed(true, readings), point.clone()))
        .collect();
    assert_eq!(unnamed_listed, named);
    assert_eq!(
        halts("blocked{}()", ReadingMode::Default, false),
        halts("blocked{}()", ReadingMode::Default, true)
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

/// Steps whose right side writes the selected `done`, at which only the successor's own
/// normalization settles the step: `nothing` and `power` are `function{}()` and `total{}()`, so
/// the step carries no definedness obligation of them (the attribute is trusted) and their
/// equations are first evaluated in the successor's normalization. `gone => done(nothing())`:
/// `nothing() = \bottom`, so the successor is undefined and the step has none.
/// `held => done(power())`: `power() = doneI(2 ^Int -1)`, at which a strict run stops at
/// int-pow-negative (kk:t202-int-pow-negative) in the successor's normalization.
/// `7 => size(done(z()))`: `size(X) = 1` at every `X`, so the normalized successor is the domain
/// value `1`, which holds no application of a selected symbol.
const PRODUCER_TEXT: &str = r#"
[]
module MAIN
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-symbol pow{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.pow")]
  sort SortC{} []
  symbol gone{}() : SortC{} [constructor{}()]
  symbol held{}() : SortC{} [constructor{}()]
  symbol z{}() : SortC{} [constructor{}()]
  symbol done{}(SortC{}) : SortC{} [constructor{}()]
  symbol doneI{}(SortInt{}) : SortC{} [constructor{}()]
  symbol nothing{}() : SortC{} [function{}(), total{}()]
  symbol power{}() : SortC{} [function{}(), total{}()]
  symbol size{}(SortC{}) : SortInt{} [function{}(), total{}()]
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \top{R}()),
      \equals{SortC{}, R}(nothing{}(), \and{SortC{}}(\bottom{SortC{}}(), \top{SortC{}}()))
  ) []
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \top{R}()),
      \equals{SortC{}, R}(power{}(), \and{SortC{}}(
          doneI{}(pow{}(\dv{SortInt{}}("2"), \dv{SortInt{}}("-1"))), \top{SortC{}}()))
  ) []
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortC{}, R}(X0:SortC{}, Y:SortC{}), \top{R}())),
      \equals{SortInt{}, R}(size{}(X0:SortC{}), \and{SortInt{}}(\dv{SortInt{}}("1"),
          \top{SortInt{}}()))
  ) []
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(gone{}(), \top{SortC{}}()),
      \and{SortC{}}(done{}(nothing{}()), \top{SortC{}}())
  ) [label{}("undefined")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(held{}(), \top{SortC{}}()),
      \and{SortC{}}(done{}(power{}()), \top{SortC{}}())
  ) [label{}("held")]
  axiom{} \rewrites{SortInt{}}(
      \and{SortInt{}}(\dv{SortInt{}}("7"), \top{SortInt{}}()),
      \and{SortInt{}}(size{}(done{}(z{}())), \top{SortInt{}}())
  ) [label{}("evaluated")]
endmodule []
"#;

/// The depth and halt of each leaf of the run from `start` of [`PRODUCER_TEXT`] in `mode`, with
/// no named reading.
fn producer_halts(start: &str, mode: ReadingMode) -> Vec<(u64, HaltReason)> {
    let definition = definition_of(PRODUCER_TEXT);
    k_rust_backend::rewrite::execute_with_solver(
        &definition,
        Pattern {
            term: internal_term(&definition, start),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
    .leaves
    .into_iter()
    .map(|leaf| (leaf.depth, leaf.halt_reason))
    .collect()
}

/// `gone => done(nothing())` with `nothing() = \bottom` and `nothing` `total{}()`: the step
/// applies, and only its successor's normalization finds `done(nothing())` undefined, so the
/// step is undefined on `gone` and has no successor. Nothing rests on the count of a successor
/// that does not exist: in both modes, with no named reading, the run ends at `gone` with the
/// undefined step's `Trivial` leaf, recording no `one-value` and stopping at no point.
#[test]
fn a_successor_its_normalization_shows_undefined_records_no_count() {
    let definition = definition_of(PRODUCER_TEXT);
    let start = internal_term(&definition, "gone{}()");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let leaves = leaves(&definition, "gone{}()", mode, NamedReadings::default());
        assert!(
            matches!(leaves.as_slice(), [(term, readings, None)]
                if *term == start && !one_value(readings)),
            "{mode:?}: {leaves:#?}"
        );
        let halts = producer_halts("gone{}()", mode);
        assert!(
            matches!(
                halts.as_slice(),
                [(
                    _,
                    HaltReason::Trivial {
                        rule_id: Some(_),
                        ..
                    }
                )]
            ),
            "{mode:?}: {halts:#?}"
        );
    }
}

/// `held => done(power())` with `power() = doneI(2 ^Int -1)`: a strict run with no named
/// reading meets int-pow-negative in the successor's normalization, before the step's answer is
/// settled, and stops there: it reports that point, not the step's count, which nothing has yet
/// rested on.
#[test]
fn a_strict_stop_in_the_successors_normalization_comes_before_the_count() {
    let definition = definition_of(PRODUCER_TEXT);
    let leaves = leaves(
        &definition,
        "held{}()",
        ReadingMode::Strict,
        NamedReadings::default(),
    );
    assert!(
        matches!(leaves.as_slice(), [(_, readings, Some(point))]
            if !one_value(readings) && point == "int-pow-negative"),
        "{leaves:#?}"
    );
    // The step is taken and the stop is the successor's: its leaf is at depth 1, the halt of its
    // normalization, as for any point a successor's normalization meets.
    let halts = producer_halts("held{}()", ReadingMode::Strict);
    assert!(
        matches!(
            halts.as_slice(),
            [(
                1,
                HaltReason::Simplification(
                    k_rust_backend::simplify::SimplificationError::OpenPoint { .. }
                )
            )]
        ),
        "{halts:#?}"
    );
}

/// `7 => size(done(z()))` with `size(X) = 1`: the right side as written applies the
/// selected `done`, but the successor's normalization, a chain of equalities, shows it the one
/// domain value `1`, which holds no selected application: its count is fixed whatever t400
/// reads, so no run records `one-value` and a strict run with no named reading ends at `1`.
#[test]
fn a_written_selected_application_normalization_evaluates_away_rests_on_no_count() {
    let definition = definition_of(PRODUCER_TEXT);
    let end = internal_term(&definition, r#"\dv{SortInt{}}("1")"#);
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let leaves = leaves(
            &definition,
            r#"\dv{SortInt{}}("7")"#,
            mode,
            NamedReadings::default(),
        );
        assert!(
            matches!(leaves.as_slice(), [(term, readings, None)]
                if *term == end && !one_value(readings)),
            "{mode:?}: {leaves:#?}"
        );
    }
}

/// A selected application the match binds beside one the right side writes. `keep(A, N) = A`,
/// `pick(A, B) = B` and `size(X) = 1`, each `function{}()` and `total{}()`.
/// `wrap(X) => keep(X, size(done(z())))`: the written `done(z())` is evaluated away and the
/// successor is the term bound to `X`. `swap(X) => pick(X, done(z()))`: the successor is the
/// written `done(z())`, equal to the term bound to `X` from `swap(done(z()))`. `mk() = done(z())`,
/// `function{}()` and `total{}()`, and `again(X) => pick(X, pick(z(), mk()))`, whose written
/// `z()` is evaluated away: the equation's right side is ground, so every evaluation of `mk()`
/// gives the equation's own node. From `again(mk())`, the match binds `X` to that node, and the
/// step's normalization gives the written `mk()` as the same node.
const BOUND_TEXT: &str = r#"
[]
module MAIN
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortC{} []
  symbol wrap{}(SortC{}) : SortC{} [constructor{}()]
  symbol swap{}(SortC{}) : SortC{} [constructor{}()]
  symbol again{}(SortC{}) : SortC{} [constructor{}()]
  symbol mk{}() : SortC{} [function{}(), total{}()]
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \top{R}()),
      \equals{SortC{}, R}(mk{}(),\and{SortC{}}(done{}(z{}()), \top{SortC{}}()))
  ) []
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(again{}(X:SortC{}), \top{SortC{}}()),
      \and{SortC{}}(pick{}(X:SortC{}, pick{}(z{}(), mk{}())), \top{SortC{}}())
  ) [label{}("given-as-the-bound-node")]
  symbol z{}() : SortC{} [constructor{}()]
  symbol done{}(SortC{}) : SortC{} [constructor{}()]
  symbol keep{}(SortC{}, SortInt{}) : SortC{} [function{}(), total{}()]
  symbol pick{}(SortC{}, SortC{}) : SortC{} [function{}(), total{}()]
  symbol size{}(SortC{}) : SortInt{} [function{}(), total{}()]
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortC{}, R}(X0:SortC{}, VarA:SortC{}),
          \and{R}(\in{SortInt{}, R}(X1:SortInt{}, VarN:SortInt{}), \top{R}()))),
      \equals{SortC{}, R}(keep{}(X0:SortC{}, X1:SortInt{}),
          \and{SortC{}}(VarA:SortC{}, \top{SortC{}}()))
  ) []
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortC{}, R}(X0:SortC{}, VarA:SortC{}),
          \and{R}(\in{SortC{}, R}(X1:SortC{}, VarB:SortC{}), \top{R}()))),
      \equals{SortC{}, R}(pick{}(X0:SortC{}, X1:SortC{}),
          \and{SortC{}}(VarB:SortC{}, \top{SortC{}}()))
  ) []
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortC{}, R}(X0:SortC{}, Y:SortC{}), \top{R}())),
      \equals{SortInt{}, R}(size{}(X0:SortC{}), \and{SortInt{}}(\dv{SortInt{}}("1"),
          \top{SortInt{}}()))
  ) []
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(wrap{}(X:SortC{}), \top{SortC{}}()),
      \and{SortC{}}(keep{}(X:SortC{}, size{}(done{}(z{}()))), \top{SortC{}}())
  ) [label{}("evaluated-beside-bound")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(swap{}(X:SortC{}), \top{SortC{}}()),
      \and{SortC{}}(pick{}(X:SortC{}, done{}(z{}())), \top{SortC{}}())
  ) [label{}("written-equal-to-bound")]
endmodule []
"#;

/// `wrap(done(z())) => keep(done(z()), size(done(z())))`: the successor is `done(z())`, the term
/// the match bound to `X`, and the written `done(z())` is evaluated away, so by meaning the step
/// rests on no count. The gate reads by position (`Term::introduced_selected_count`), and the
/// root `keep` is a function the normalization rewrote: nothing in the normalized `done(z())`
/// says it came from `X` and not from the written side, as `pick`'s does in
/// `again(X) => pick(X, pick(z(), mk()))` below. So this is an over-ask, pinned as one: a default-mode run
/// ends at `done(z())` recording `one-value`, and a strict run with no named reading stops at the
/// count. Telling it apart needs the normalization to say which argument an equation gave.
#[test]
fn a_bound_selected_application_beside_a_written_one_evaluated_away_is_an_over_ask() {
    let definition = definition_of(BOUND_TEXT);
    let end = internal_term(&definition, "done{}(z{}())");
    let start = "wrap{}(done{}(z{}()))";
    let default = leaves(
        &definition,
        start,
        ReadingMode::Default,
        NamedReadings::default(),
    );
    assert!(
        matches!(default.as_slice(), [(term, readings, None)]
            if *term == end && one_value(readings)),
        "{default:#?}"
    );
    let strict = leaves(
        &definition,
        start,
        ReadingMode::Strict,
        NamedReadings::default(),
    );
    assert!(
        matches!(strict.as_slice(), [(_, readings, Some(point))]
            if point == POINT && !one_value(readings)),
        "{strict:#?}"
    );
}

/// `swap(done(z())) => pick(done(z()), done(z()))`: the successor is the written `done(z())`,
/// equal to the bound one but another occurrence, whose count is the step's. Default mode ends
/// at `done(z())` recording `one-value`; a strict run with no named reading stops at the count.
#[test]
fn a_written_selected_application_equal_to_a_bound_one_rests_on_one_value() {
    let definition = definition_of(BOUND_TEXT);
    let end = internal_term(&definition, "done{}(z{}())");
    let start = "swap{}(done{}(z{}()))";
    let default = leaves(
        &definition,
        start,
        ReadingMode::Default,
        NamedReadings::default(),
    );
    assert!(
        matches!(default.as_slice(), [(term, readings, None)]
            if *term == end && one_value(readings)),
        "{default:#?}"
    );
    let strict = leaves(
        &definition,
        start,
        ReadingMode::Strict,
        NamedReadings::default(),
    );
    assert!(
        matches!(strict.as_slice(), [(_, readings, Some(point))]
            if point == POINT && !one_value(readings)),
        "{strict:#?}"
    );
}

/// A leaf as [`leaves_under`] gives it: its term, its readings, its depth, and the open point it
/// stopped at.
type DepthLeaf = (
    k_rust_backend::term::Term,
    Vec<(String, String)>,
    u64,
    Option<String>,
);

/// The term, readings, depth and open point of each leaf of the run from `start` in `mode`
/// under `options`, with no named reading.
fn leaves_under(
    definition: &BackendDefinition,
    start: &str,
    mode: ReadingMode,
    options: ExecutionOptions,
) -> Vec<DepthLeaf> {
    k_rust_backend::rewrite::execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, start),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            ..options
        },
        &k_rust_backend::smt::NoSolver,
    )
    .leaves
    .into_iter()
    .map(|leaf| {
        let readings = leaf
            .readings()
            .iter()
            .map(|reading| (reading.parameter.to_string(), reading.reading.to_string()))
            .collect();
        let halted = match &leaf.halt_reason {
            HaltReason::Indeterminate(IndeterminateReason::OpenPoint { points, .. }) => {
                Some(points.to_string())
            }
            _ => None,
        };
        (leaf.pattern.term, readings, leaf.depth, halted)
    })
    .collect()
}

/// A single successor under `StopAtBranch`, and a terminal rule's step. `a => b` from `a` has
/// one candidate, which `StopAtBranch` takes as no branch point, and a terminal rule as the
/// state's one successor: under `at-least-one` `b` may denote two elements, so `a` may have two
/// successor states, and "one successor" rests on `one-value`. So the count is asked at the
/// step: default mode records `one-value` and ends at `b`; a strict run stops at `a`, before
/// the step, at depth 0, not at the leaf `b` an end alone would stop at. The contrast, differing
/// only in the right side being a variable: `w(X) => X` from `w(b)` has one successor per element
/// of `b`, the start's own, so no count is asked: both modes end at `b` stopping nowhere and
/// recording no `one-value`.
#[test]
fn a_single_successor_under_stop_at_branch_or_a_terminal_rule_rests_on_one_value() {
    use k_rust_backend::rewrite::ExecutionBranchMode;
    let definition = definition();
    let (a, b) = (
        internal_term(&definition, "a{}()"),
        internal_term(&definition, "b{}()"),
    );
    let stopping = || ExecutionOptions {
        branch_mode: ExecutionBranchMode::StopAtBranch,
        ..ExecutionOptions::default()
    };
    let terminal = || ExecutionOptions {
        terminal_rules: ["written".to_owned()].into(),
        ..ExecutionOptions::default()
    };
    for (name, options) in [
        ("stop-at-branch", stopping as fn() -> ExecutionOptions),
        ("terminal", terminal),
    ] {
        let default = leaves_under(&definition, "a{}()", ReadingMode::Default, options());
        assert!(
            matches!(default.as_slice(), [(term, readings, 1, None)]
                if *term == b && one_value(readings)),
            "{name}: {default:#?}"
        );
        let strict = leaves_under(&definition, "a{}()", ReadingMode::Strict, options());
        assert!(
            matches!(strict.as_slice(), [(term, readings, 0, Some(point))]
                if *term == a && !one_value(readings) && point == POINT),
            "{name}: {strict:#?}"
        );
    }
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let leaves = leaves_under(&definition, "w{}(b{}())", mode, stopping());
        assert!(
            matches!(leaves.as_slice(), [(term, readings, 1, None)]
                if *term == b && !one_value(readings)),
            "{mode:?}: {leaves:#?}"
        );
    }
}

/// The count a step introduces, carried to the end. `b` is selected; `hold`, `keep`, `out`,
/// `done` and the starts are at `SortK`, which t400's test leaves out ([ruling.kore] (3)), so
/// they owe nothing. `go => hold(b)` introduces `b`; `hold(X) => done` discards it. `go2 =>
/// keep(b)` introduces `b`; `keep(X) => out(X)` binds it and keeps it.
const CARRY_TEXT: &str = r#"
[]
module MAIN
  sort SortS{} []
  sort SortK{} []
  symbol b{}() : SortS{} [constructor{}()]
  symbol go{}() : SortK{} [constructor{}()]
  symbol go2{}() : SortK{} [constructor{}()]
  symbol hold{}(SortS{}) : SortK{} [constructor{}()]
  symbol keep{}(SortS{}) : SortK{} [constructor{}()]
  symbol out{}(SortS{}) : SortK{} [constructor{}()]
  symbol done{}() : SortK{} [constructor{}()]
  axiom{} \rewrites{SortK{}}(
      \and{SortK{}}(go{}(), \top{SortK{}}()),
      \and{SortK{}}(hold{}(b{}()), \top{SortK{}}())
  ) [label{}("introduce")]
  axiom{} \rewrites{SortK{}}(
      \and{SortK{}}(hold{}(X:SortS{}), \top{SortK{}}()),
      \and{SortK{}}(done{}(), \top{SortK{}}())
  ) [label{}("discard")]
  axiom{} \rewrites{SortK{}}(
      \and{SortK{}}(go2{}(), \top{SortK{}}()),
      \and{SortK{}}(keep{}(b{}()), \top{SortK{}}())
  ) [label{}("introduce-kept")]
  axiom{} \rewrites{SortK{}}(
      \and{SortK{}}(keep{}(X:SortS{}), \top{SortK{}}()),
      \and{SortK{}}(out{}(X:SortS{}), \top{SortK{}}())
  ) [label{}("kept")]
endmodule []
"#;

/// `go => hold(b) => done`: the `b` the first step introduced is discarded by the second, so the
/// leaf `done` claims nothing of `b`'s elements, and the run owes nothing at its end: both modes
/// end at `done`, recording no `one-value` and stopping nowhere. The intermediate state
/// `hold(b)` asks nothing either: the steps are sound under both readings. Its contrast,
/// differing only in that the second step keeps the bound `b`: `go2 => keep(b) => out(b)` ends
/// at `out(b)` recording `one-value` in default mode, and a strict run halts at the leaf
/// `out(b)` at the count, the `b` the first step introduced being an element of the end.
#[test]
fn a_count_introduced_then_discarded_is_owed_at_no_end() {
    let definition = definition_of(CARRY_TEXT);
    let done = internal_term(&definition, "done{}()");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let leaves = leaves(&definition, "go{}()", mode, NamedReadings::default());
        assert!(
            matches!(leaves.as_slice(), [(term, readings, None)]
                if *term == done && !one_value(readings)),
            "{mode:?}: {leaves:#?}"
        );
    }
    let out = internal_term(&definition, "out{}(b{}())");
    let default = leaves(
        &definition,
        "go2{}()",
        ReadingMode::Default,
        NamedReadings::default(),
    );
    assert!(
        matches!(default.as_slice(), [(term, readings, None)]
            if *term == out && one_value(readings)),
        "{default:#?}"
    );
    let strict = leaves(
        &definition,
        "go2{}()",
        ReadingMode::Strict,
        NamedReadings::default(),
    );
    assert!(
        matches!(strict.as_slice(), [(term, readings, Some(point))]
            if *term == out && !one_value(readings) && point == POINT),
        "{strict:#?}"
    );
}

/// An execution's depth-bound leaf is an end the user's bound made: its pattern is the state the
/// bound stopped at, which claims each element of its term is a reached state, so it asks the
/// count its path owes (ruling a8, 2026-12-02). From `a` under a depth bound of 1, `a => b`
/// reaches `b` at the bound: default mode ends at the depth-bound leaf `b` recording `one-value`
/// and naming no open point; a strict run ends at the same depth-bound leaf, `b` at depth 1,
/// carrying `open(constructor-term-value-count)` and recording nothing: the run hit the user's
/// limit, so the leaf stays that limit, never an `Indeterminate` halt of its own. Contrasts, which
/// owe nothing and so ask nothing in either mode: from `w(b)`, `w(X) => X` reaches `b` through
/// the variable its match bound; under a bound of 0 the start `a` itself is the leaf.
#[test]
fn an_execution_depth_bound_leaf_stays_the_users_limit_carrying_its_open_point() {
    let definition = definition();
    let (a, b) = (
        internal_term(&definition, "a{}()"),
        internal_term(&definition, "b{}()"),
    );
    // Each leaf as its term, its depth, the open point a depth-bound leaf carries (`Ok`) or the
    // leaf's other halt (`Err`), and whether it records `one-value`.
    type BoundLeaf = (
        k_rust_backend::term::Term,
        u64,
        Result<Option<String>, HaltReason>,
        bool,
    );
    let run = |start: &str, mode: ReadingMode, depth: u64| -> Vec<BoundLeaf> {
        k_rust_backend::rewrite::execute_with_solver(
            &definition,
            Pattern {
                term: internal_term(&definition, start),
                constraints: Vec::new(),
            },
            ExecutionOptions {
                max_depth: depth,
                reading_mode: mode,
                ..ExecutionOptions::default()
            },
            &k_rust_backend::smt::NoSolver,
        )
        .leaves
        .into_iter()
        .map(|leaf| {
            let one_value = records_one_value(&leaf.readings());
            let halt = match leaf.halt_reason {
                HaltReason::DepthBound { open: None } => Ok(None),
                HaltReason::DepthBound {
                    open: Some(IndeterminateReason::OpenPoint { points, .. }),
                } => Ok(Some(points.to_string())),
                other => Err(other),
            };
            (leaf.pattern.term, leaf.depth, halt, one_value)
        })
        .collect()
    };
    assert_eq!(
        run("a{}()", ReadingMode::Default, 1),
        [(b.clone(), 1, Ok(None), true)]
    );
    assert_eq!(
        run("a{}()", ReadingMode::Strict, 1),
        [(b.clone(), 1, Ok(Some(POINT.to_owned())), false)]
    );
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            run("w{}(b{}())", mode, 1),
            [(b.clone(), 1, Ok(None), false)],
            "{mode:?} contrast"
        );
        assert_eq!(
            run("a{}()", mode, 0),
            [(a.clone(), 0, Ok(None), false)],
            "{mode:?} start"
        );
    }
}

/// A terminal rule's leaf is an end the user's stop made: its pattern is the successor of the
/// selected rule's step, which claims each element of its term is a reached state, so it asks
/// the count its path owes, and a strict run that finds it open keeps the leaf the user's stop,
/// carrying the point, as a depth-bound leaf does (ruling a8, 2026-12-02). From `go2`,
/// `go2 => keep(b)` introduces `b`, and the terminal rule `kept`, `keep(X) => out(X)`, keeps it
/// through its bound variable, introducing nothing itself (so no single-successor count is asked
/// before its step): default mode ends at the terminal leaf `out(b)`, depth 2, recording
/// `one-value` and naming no open point; a strict run ends at the same terminal leaf carrying
/// `open(constructor-term-value-count)` and recording nothing, never an `Indeterminate` halt.
/// The contrast, differing only in the terminal rule discarding `b`: from `go`, the terminal
/// rule `discard`, `hold(X) => done`, ends at `done` owing nothing, so both modes end at the
/// terminal leaf with no open point and no `one-value`.
#[test]
fn a_terminal_rule_leaf_stays_the_users_stop_carrying_its_open_point() {
    let definition = definition_of(CARRY_TEXT);
    let (out, done) = (
        internal_term(&definition, "out{}(b{}())"),
        internal_term(&definition, "done{}()"),
    );
    // Each leaf as its term, its depth, the terminal rule and the open point a terminal leaf
    // carries (`Ok`) or the leaf's other halt (`Err`), and whether it records `one-value`.
    type TerminalLeaf = (
        k_rust_backend::term::Term,
        u64,
        Result<(String, Option<String>), Box<HaltReason>>,
        bool,
    );
    let run = |start: &str, rule: &str, mode: ReadingMode| -> Vec<TerminalLeaf> {
        k_rust_backend::rewrite::execute_with_solver(
            &definition,
            Pattern {
                term: internal_term(&definition, start),
                constraints: Vec::new(),
            },
            ExecutionOptions {
                terminal_rules: [rule.to_owned()].into(),
                reading_mode: mode,
                ..ExecutionOptions::default()
            },
            &k_rust_backend::smt::NoSolver,
        )
        .leaves
        .into_iter()
        .map(|leaf| {
            let one_value = records_one_value(&leaf.readings());
            let halt = match leaf.halt_reason {
                HaltReason::TerminalRule { rule, open: None } => Ok((rule, None)),
                HaltReason::TerminalRule {
                    rule,
                    open: Some(IndeterminateReason::OpenPoint { points, .. }),
                } => Ok((rule, Some(points.to_string()))),
                other => Err(Box::new(other)),
            };
            (leaf.pattern.term, leaf.depth, halt, one_value)
        })
        .collect()
    };
    let kept = |open: Option<&str>| Ok(("kept".to_owned(), open.map(str::to_owned)));
    assert_eq!(
        run("go2{}()", "kept", ReadingMode::Default),
        [(out.clone(), 2, kept(None), true)]
    );
    assert_eq!(
        run("go2{}()", "kept", ReadingMode::Strict),
        [(out.clone(), 2, kept(Some(POINT)), false)]
    );
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            run("go{}()", "discard", mode),
            [(done.clone(), 2, Ok(("discard".to_owned(), None)), false)],
            "{mode:?} contrast"
        );
    }
}

/// A cut-point rule's leaf is an end the user's stop made too: it is the state the selected rule
/// applies to, reported as reached, each element of its pattern claimed a reached state, so it
/// asks the count its path owes, and a strict run that finds it open keeps the leaf the user's
/// stop, carrying the point, as a terminal leaf does (ruling a8, 2026-12-02). From `go2`,
/// `go2 => keep(b)` introduces `b`, and the cut-point rule `kept` applies at `keep(b)`: default
/// mode ends at the cut-point leaf `keep(b)`, depth 1, recording `one-value` and naming no open
/// point; a strict run ends at the same cut-point leaf carrying
/// `open(constructor-term-value-count)` and recording nothing, never an `Indeterminate` halt.
/// The contrast, differing only in the path that reaches `keep(b)`: a run starting there takes no
/// step before the cut point, so its leaf owes nothing, and both modes end at the cut-point leaf
/// `keep(b)`, depth 0, with no open point and no `one-value`.
#[test]
fn a_cut_point_rule_leaf_stays_the_users_stop_carrying_its_open_point() {
    let definition = definition_of(CARRY_TEXT);
    let keep = internal_term(&definition, "keep{}(b{}())");
    // Each leaf as its term, its depth, the cut-point rule and the open point a cut-point leaf
    // carries (`Ok`) or the leaf's other halt (`Err`), and whether it records `one-value`.
    type CutPointLeaf = (
        k_rust_backend::term::Term,
        u64,
        Result<(String, Option<String>), Box<HaltReason>>,
        bool,
    );
    let run = |start: &str, mode: ReadingMode| -> Vec<CutPointLeaf> {
        k_rust_backend::rewrite::execute_with_solver(
            &definition,
            Pattern {
                term: internal_term(&definition, start),
                constraints: Vec::new(),
            },
            ExecutionOptions {
                cut_point_rules: ["kept".to_owned()].into(),
                reading_mode: mode,
                ..ExecutionOptions::default()
            },
            &k_rust_backend::smt::NoSolver,
        )
        .leaves
        .into_iter()
        .map(|leaf| {
            let one_value = records_one_value(&leaf.readings());
            let halt = match leaf.halt_reason {
                HaltReason::CutPointRule {
                    rule, open: None, ..
                } => Ok((rule, None)),
                HaltReason::CutPointRule {
                    rule,
                    open: Some(IndeterminateReason::OpenPoint { points, .. }),
                    ..
                } => Ok((rule, Some(points.to_string()))),
                other => Err(Box::new(other)),
            };
            (leaf.pattern.term, leaf.depth, halt, one_value)
        })
        .collect()
    };
    let kept = |open: Option<&str>| Ok(("kept".to_owned(), open.map(str::to_owned)));
    assert_eq!(
        run("go2{}()", ReadingMode::Default),
        [(keep.clone(), 1, kept(None), true)]
    );
    assert_eq!(
        run("go2{}()", ReadingMode::Strict),
        [(keep.clone(), 1, kept(Some(POINT)), false)]
    );
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            run("keep{}(b{}())", mode),
            [(keep.clone(), 0, kept(None), false)],
            "{mode:?} contrast"
        );
    }
}

/// [`CARRY_TEXT`]'s sorts and symbols with the rule `introduce-kept` (`go2 => keep(b)`) and two
/// rules at `keep(X)`, `keep(X) => out(X)` and `keep(X) => hold(X)`, so the step from `keep(..)`
/// branches.
const FORK_TEXT: &str = r#"
[]
module MAIN
  sort SortS{} []
  sort SortK{} []
  symbol b{}() : SortS{} [constructor{}()]
  symbol go2{}() : SortK{} [constructor{}()]
  symbol hold{}(SortS{}) : SortK{} [constructor{}()]
  symbol keep{}(SortS{}) : SortK{} [constructor{}()]
  symbol out{}(SortS{}) : SortK{} [constructor{}()]
  axiom{} \rewrites{SortK{}}(
      \and{SortK{}}(go2{}(), \top{SortK{}}()),
      \and{SortK{}}(keep{}(b{}()), \top{SortK{}}())
  ) [label{}("introduce-kept")]
  axiom{} \rewrites{SortK{}}(
      \and{SortK{}}(keep{}(X:SortS{}), \top{SortK{}}()),
      \and{SortK{}}(out{}(X:SortS{}), \top{SortK{}}())
  ) [label{}("fork-out")]
  axiom{} \rewrites{SortK{}}(
      \and{SortK{}}(keep{}(X:SortS{}), \top{SortK{}}()),
      \and{SortK{}}(hold{}(X:SortS{}), \top{SortK{}}())
  ) [label{}("fork-hold")]
endmodule []
"#;

/// A branch leaf under `StopAtBranch` reports the state at the branch point as reached, so it is
/// an end and asks the count its path owes (ruling a8, 2026-12-02, scope (B)). From `go2`,
/// `go2 => keep(b)` introduces `b`, and the step from `keep(b)` branches by `fork-out` and
/// `fork-hold`: default mode ends at the branch leaf `keep(b)`, depth 1, recording `one-value`.
/// A strict run stops earlier, at `go2`, by the single-successor ask a step under `StopAtBranch`
/// makes (C3, a step's stop), so `HaltReason::Branch::open` is not reached here. The contrast, differing only in the path that reaches `keep(b)`: a run starting there takes
/// no step before the branch, so its leaf owes nothing, and both modes end at the branch leaf
/// `keep(b)`, depth 0, with no open point and no `one-value`.
#[test]
fn a_branch_leaf_asks_the_count_its_path_owes() {
    let definition = definition_of(FORK_TEXT);
    let keep = internal_term(&definition, "keep{}(b{}())");
    // Each leaf as its term, its depth, the open point a branch leaf carries (`Ok`) or the leaf's
    // other halt (`Err`), and whether it records `one-value`.
    type BranchLeaf = (
        k_rust_backend::term::Term,
        u64,
        Result<Option<String>, Box<HaltReason>>,
        bool,
    );
    let run = |start: &str, mode: ReadingMode| -> Vec<BranchLeaf> {
        k_rust_backend::rewrite::execute_with_solver(
            &definition,
            Pattern {
                term: internal_term(&definition, start),
                constraints: Vec::new(),
            },
            ExecutionOptions {
                branch_mode: k_rust_backend::rewrite::ExecutionBranchMode::StopAtBranch,
                reading_mode: mode,
                ..ExecutionOptions::default()
            },
            &k_rust_backend::smt::NoSolver,
        )
        .leaves
        .into_iter()
        .map(|leaf| {
            let one_value = records_one_value(&leaf.readings());
            let halt = match leaf.halt_reason {
                HaltReason::Branch { open: None, .. } => Ok(None),
                HaltReason::Branch {
                    open: Some(IndeterminateReason::OpenPoint { points, .. }),
                    ..
                } => Ok(Some(points.to_string())),
                other => Err(Box::new(other)),
            };
            (leaf.pattern.term, leaf.depth, halt, one_value)
        })
        .collect()
    };
    assert_eq!(
        run("go2{}()", ReadingMode::Default),
        [(keep.clone(), 1, Ok(None), true)]
    );
    // A strict run never reaches that branch leaf owing the count: under `StopAtBranch` the
    // single-successor ask before `go2`'s step (C3) asks the same count first, and stops there,
    // at depth 0, before the step.
    let strict = run("go2{}()", ReadingMode::Strict);
    let go2 = internal_term(&definition, "go2{}()");
    assert!(
        matches!(strict.as_slice(), [(term, 0, Err(halt), false)]
            if *term == go2
                && matches!(halt.as_ref(), HaltReason::Indeterminate(
                    IndeterminateReason::OpenPoint { points, .. })
                    if points.to_string() == POINT)),
        "{strict:?}"
    );
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            run("keep{}(b{}())", mode),
            [(keep.clone(), 0, Ok(None), false)],
            "{mode:?} contrast"
        );
    }
}

/// A strict stop at the count tells where it stands (`IndeterminateReason::OpenPoint::at`, ruling
/// a8, 2026-12-02, T400-END (C)). On [`FORK_TEXT`] from `go2`, one point, two places: under
/// `StopAtBranch` the run asks the count before `go2`'s step, whose one successor it would take
/// (a step's stop, `OpenPointAt::Step`: the leaf is `go2`, depth 0, the step not taken); exploring
/// all branches, no step asks it, and each path ends stuck at `out(b)` and `hold(b)`, depth 2, whose
/// claim to be reached rests on the count (an end's stop, `OpenPointAt::End`: the state is the
/// end's, kept).
#[test]
fn a_strict_count_stop_tells_an_end_from_a_step() {
    use k_rust_backend::rewrite::{ExecutionBranchMode, OpenPointAt};
    let definition = definition_of(FORK_TEXT);
    let run = |branch_mode| -> Vec<(k_rust_backend::term::Term, u64, String, OpenPointAt)> {
        k_rust_backend::rewrite::execute_with_solver(
            &definition,
            Pattern {
                term: internal_term(&definition, "go2{}()"),
                constraints: Vec::new(),
            },
            ExecutionOptions {
                branch_mode,
                reading_mode: ReadingMode::Strict,
                ..ExecutionOptions::default()
            },
            &k_rust_backend::smt::NoSolver,
        )
        .leaves
        .into_iter()
        .map(|leaf| match leaf.halt_reason {
            HaltReason::Indeterminate(IndeterminateReason::OpenPoint { points, at, .. })
                if points.to_string() == POINT =>
            {
                (leaf.pattern.term, leaf.depth, POINT.to_owned(), at)
            }
            other => panic!("expected a stop at {POINT}: {other:?}"),
        })
        .collect()
    };
    assert_eq!(
        run(ExecutionBranchMode::StopAtBranch),
        [(
            internal_term(&definition, "go2{}()"),
            0,
            POINT.to_owned(),
            OpenPointAt::Step
        )]
    );
    let mut ends = run(ExecutionBranchMode::ExploreAll);
    ends.sort_by_key(|(term, ..)| format!("{term:?}"));
    let mut expected = ["out{}(b{}())", "hold{}(b{}())"]
        .map(|end| {
            (
                internal_term(&definition, end),
                2,
                POINT.to_owned(),
                OpenPointAt::End,
            )
        })
        .to_vec();
    expected.sort_by_key(|(term, ..)| format!("{term:?}"));
    assert_eq!(ends, expected);
}

/// What a search reports, as [`searched`] and [`searched_paths`] give it.
#[derive(Debug)]
struct Searched {
    /// Each result's term, and whether it records `one-value`.
    results: Vec<(k_rust_backend::term::Term, bool)>,
    /// Each incomplete entry: the term of a state stopped at an open point with the point's
    /// name, `None` for an entry of another kind.
    incomplete: Vec<Option<(k_rust_backend::term::Term, String)>>,
    /// Whether the search ended at its result bound.
    result_bound: bool,
}

fn records_one_value(readings: &[k_rust_backend::open_point::ParameterReading]) -> bool {
    readings.iter().any(|reading| {
        (
            reading.parameter.to_string().as_str(),
            reading.reading.to_string().as_str(),
        ) == ONE_VALUE
    })
}

fn open_points(
    incomplete: &[k_rust_backend::search::IncompleteSearch],
) -> Vec<Option<(k_rust_backend::term::Term, String)>> {
    incomplete
        .iter()
        .map(|entry| match entry {
            k_rust_backend::search::IncompleteSearch::Indeterminate {
                state,
                reason: IndeterminateReason::OpenPoint { points, .. },
            } => Some((state.pattern.term.clone(), points.to_string())),
            _ => None,
        })
        .collect()
}

fn search_options(
    search_type: k_rust_backend::search::SearchType,
    mode: ReadingMode,
    named: NamedReadings,
    max_results: Option<usize>,
) -> k_rust_backend::search::SearchOptions {
    k_rust_backend::search::SearchOptions {
        search_type,
        max_results,
        reading_mode: mode,
        named_readings: named,
        ..k_rust_backend::search::SearchOptions::default()
    }
}

/// The configuration search (`search_graph`) from `start`.
fn searched(
    definition: &BackendDefinition,
    start: &str,
    options: k_rust_backend::search::SearchOptions,
) -> Searched {
    let result = k_rust_backend::search::search_graph(
        definition,
        Pattern {
            term: internal_term(definition, start),
            constraints: Vec::new(),
        },
        options,
    );
    Searched {
        results: result
            .states
            .iter()
            .map(|state| {
                (
                    state.pattern.term.clone(),
                    records_one_value(&state.readings()),
                )
            })
            .collect(),
        incomplete: open_points(&result.incomplete),
        result_bound: matches!(
            result.end,
            k_rust_backend::search::SearchEnd::ResultBound(_)
        ),
    }
}

/// The path search (`search_paths`) from `start`.
fn searched_paths(
    definition: &BackendDefinition,
    start: &str,
    options: k_rust_backend::search::SearchOptions,
) -> Searched {
    let result = k_rust_backend::search::search_paths(
        definition,
        Pattern {
            term: internal_term(definition, start),
            constraints: Vec::new(),
        },
        options,
    );
    Searched {
        results: result
            .witnesses
            .iter()
            .map(|witness| {
                (
                    witness.pattern.term.clone(),
                    records_one_value(&k_rust_backend::diagnostic::parameter_readings(
                        &witness.diagnostics,
                    )),
                )
            })
            .collect(),
        incomplete: open_points(&result.incomplete),
        result_bound: matches!(
            result.end,
            k_rust_backend::search::SearchEnd::ResultBound(_)
        ),
    }
}

/// A search's result claims that the reached states that match are its pattern's elements, a
/// `=>*`, `=>+` or `=>1` result as much as a `=>!` one, and that rests on the count the steps of
/// its path introduced, as a run's final leaf does (ruling a8: search results are ends). From
/// `a`, the step `a => b` writes `b`: each search's result `b` records `one-value` in default
/// mode, and a strict search with no named reading retains no result `b` and reports the state
/// `b` at `open(constructor-term-value-count)` instead; one naming `one-value` retains it. The
/// `=>*` search's result `a`, the request's own start, owes nothing: it is retained in both
/// modes recording nothing, beside the open `b`, so the strict stop is the count's alone. The
/// path search's witnesses ask alike. Contrast, differing only in the step's right side: from
/// `w(b)`, `w(X) => X` gives `b` through the variable its match bound, which introduces no
/// count, so every search retains `b` in both modes recording nothing and stops nowhere.
#[test]
fn a_search_result_rests_on_the_count_its_path_introduced() {
    use k_rust_backend::search::SearchType;
    let definition = definition();
    let a = internal_term(&definition, "a{}()");
    let b = internal_term(&definition, "b{}()");
    let bound = internal_term(&definition, "w{}(b{}())");
    for search_type in [
        SearchType::Final,
        SearchType::Plus,
        SearchType::One,
        SearchType::Star,
    ] {
        let star = search_type == SearchType::Star;
        let start: Vec<_> = star.then(|| (a.clone(), false)).into_iter().collect();
        let default = searched(
            &definition,
            "a{}()",
            search_options(
                search_type,
                ReadingMode::Default,
                NamedReadings::default(),
                None,
            ),
        );
        let mut expected = start.clone();
        expected.push((b.clone(), true));
        assert!(
            default.results == expected && default.incomplete.is_empty(),
            "{search_type:?} default: {default:#?}"
        );
        let strict = searched(
            &definition,
            "a{}()",
            search_options(
                search_type,
                ReadingMode::Strict,
                NamedReadings::default(),
                None,
            ),
        );
        assert!(
            strict.results == start && strict.incomplete == [Some((b.clone(), POINT.to_owned()))],
            "{search_type:?} strict: {strict:#?}"
        );
        let named = searched(
            &definition,
            "a{}()",
            search_options(search_type, ReadingMode::Strict, granted(true), None),
        );
        assert!(
            named.results.last() == Some(&(b.clone(), true)) && named.incomplete.is_empty(),
            "{search_type:?} named: {named:#?}"
        );
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let contrast = searched(
                &definition,
                "w{}(b{}())",
                search_options(search_type, mode, NamedReadings::default(), None),
            );
            let mut expected: Vec<_> = star.then(|| (bound.clone(), false)).into_iter().collect();
            expected.push((b.clone(), false));
            assert!(
                contrast.results == expected && contrast.incomplete.is_empty(),
                "{search_type:?} {mode:?} contrast: {contrast:#?}"
            );
        }
    }
    for (start, mode, results, incomplete) in [
        (
            "a{}()",
            ReadingMode::Default,
            vec![(b.clone(), true)],
            vec![],
        ),
        (
            "a{}()",
            ReadingMode::Strict,
            vec![],
            vec![Some((b.clone(), POINT.to_owned()))],
        ),
        (
            "w{}(b{}())",
            ReadingMode::Strict,
            vec![(b.clone(), false)],
            vec![],
        ),
    ] {
        let paths = searched_paths(
            &definition,
            start,
            search_options(SearchType::Final, mode, NamedReadings::default(), None),
        );
        assert!(
            paths.results == results && paths.incomplete == incomplete,
            "paths {start} {mode:?}: {paths:#?}"
        );
    }
}

/// A result bound (`--bound N`) counts the retained results as states, which rests on each one's
/// count; every result is asked as it is retained, so the bound counts only results whose count
/// is answered. The `=>+` search from `w(a)` reaches `a` by `w(X) => X`, owing nothing, then `b`
/// by `a => b`, owing its count. Under a bound of 2, the default search reaches the bound at
/// `b`, which records `one-value`; a strict search retains `a` alone, reports `b` at
/// `open(constructor-term-value-count)`, and does not reach the bound. Contrast, a bound of 1,
/// reached at `a`, which owes nothing: both modes retain `a` recording nothing, end at the bound
/// with `a`'s step unexplored, and stop nowhere.
#[test]
fn a_result_bound_counts_only_results_whose_count_is_answered() {
    use k_rust_backend::search::SearchType;
    let definition = definition();
    let a = internal_term(&definition, "a{}()");
    let b = internal_term(&definition, "b{}()");
    let start = "w{}(a{}())";
    let default = searched(
        &definition,
        start,
        search_options(
            SearchType::Plus,
            ReadingMode::Default,
            NamedReadings::default(),
            Some(2),
        ),
    );
    assert!(
        default.results == [(a.clone(), false), (b.clone(), true)] && default.incomplete.is_empty(),
        "{default:#?}"
    );
    let strict = searched(
        &definition,
        start,
        search_options(
            SearchType::Plus,
            ReadingMode::Strict,
            NamedReadings::default(),
            Some(2),
        ),
    );
    assert!(
        strict.results == [(a.clone(), false)]
            && strict.incomplete == [Some((b, POINT.to_owned()))]
            && !strict.result_bound,
        "{strict:#?}"
    );
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let contrast = searched(
            &definition,
            start,
            search_options(SearchType::Plus, mode, NamedReadings::default(), Some(1)),
        );
        assert!(
            contrast.results == [(a.clone(), false)]
                && contrast.incomplete.is_empty()
                && contrast.result_bound,
            "{mode:?}: {contrast:#?}"
        );
    }
}

/// Each incomplete entry of a search as (kind, the term its state reports, whether the state
/// records `one-value`), the kind `"depth"` for a depth-bound entry, `"depth <point>"` for one
/// carrying the open point its term rests on, and the open point's name for an entry stopped at
/// one; `None` for an entry of another kind.
fn entries(
    incomplete: &[k_rust_backend::search::IncompleteSearch],
) -> Vec<Option<(String, k_rust_backend::term::Term, bool)>> {
    use k_rust_backend::search::IncompleteSearch;
    incomplete
        .iter()
        .map(|entry| match entry {
            IncompleteSearch::DepthBound { state, open } => Some((
                match open {
                    None => "depth".to_owned(),
                    Some(IndeterminateReason::OpenPoint { points, .. }) => {
                        format!("depth {points}")
                    }
                    Some(other) => format!("depth {other:?}"),
                },
                state.pattern.term.clone(),
                records_one_value(&state.readings()),
            )),
            IncompleteSearch::Indeterminate {
                state,
                reason: IndeterminateReason::OpenPoint { points, .. },
            } => Some((
                points.to_string(),
                state.pattern.term.clone(),
                records_one_value(&state.readings()),
            )),
            _ => None,
        })
        .collect()
}

/// A depth-bounded entry reports the term its state reached: it claims, as a final result does,
/// that after its depth's steps the configuration is that term's elements (`krun --depth N`), so
/// it asks the count its path owes (ruling a8, 2026-12-02). From `a` under a depth bound of 1,
/// `a => b` reaches `b` at the bound: the default `=>!` search, and the path search, list `b` as
/// a result and as a depth-bound entry, each recording `one-value`; a strict one retains no result
/// and lists `b` once, as a depth-bound entry carrying `open(constructor-term-value-count)`: the
/// search hit the user's bound, so the entry stays the user's limit (never an `Indeterminate`
/// failure), and the `=>!` result only the bound selects makes that entry's claim, so it lists
/// no entry of its own (ruling a8, 2026-12-02). Contrasts, which report a term owing nothing and
/// so ask nothing in either mode: from `w(b)`, `w(X) => X` reaches `b` through the variable its
/// match bound, and under a bound of 0 the start `a` itself is the entry, no step having
/// introduced anything. No search entry reports no term (each depth-bound entry carries its
/// state), so the entry asking nothing is the one whose term owes nothing.
#[test]
fn a_depth_bound_entry_reporting_its_term_rests_on_the_count_its_path_introduced() {
    use k_rust_backend::search::{SearchType, search_graph, search_paths};
    let definition = definition();
    let a = internal_term(&definition, "a{}()");
    let b = internal_term(&definition, "b{}()");
    let run = |start: &str, mode: ReadingMode, depth: u64, paths: bool| {
        let options = k_rust_backend::search::SearchOptions {
            max_depth: depth,
            ..search_options(SearchType::Final, mode, NamedReadings::default(), None)
        };
        let start = Pattern {
            term: internal_term(&definition, start),
            constraints: Vec::new(),
        };
        if paths {
            let result = search_paths(&definition, start, options);
            let results: Vec<_> = result
                .witnesses
                .iter()
                .map(|witness| {
                    (
                        witness.pattern.term.clone(),
                        records_one_value(&k_rust_backend::diagnostic::parameter_readings(
                            &witness.diagnostics,
                        )),
                    )
                })
                .collect();
            (results, entries(&result.incomplete))
        } else {
            let result = search_graph(&definition, start, options);
            let results: Vec<_> = result
                .states
                .iter()
                .map(|state| {
                    (
                        state.pattern.term.clone(),
                        records_one_value(&state.readings()),
                    )
                })
                .collect();
            (results, entries(&result.incomplete))
        }
    };
    for paths in [false, true] {
        assert_eq!(
            run("a{}()", ReadingMode::Default, 1, paths),
            (
                vec![(b.clone(), true)],
                vec![Some(("depth".to_owned(), b.clone(), true))]
            ),
            "paths {paths} default"
        );
        assert_eq!(
            run("a{}()", ReadingMode::Strict, 1, paths),
            (
                vec![],
                vec![Some((format!("depth {POINT}"), b.clone(), false))]
            ),
            "paths {paths} strict"
        );
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                run("w{}(b{}())", mode, 1, paths),
                (
                    vec![(b.clone(), false)],
                    vec![Some(("depth".to_owned(), b.clone(), false))]
                ),
                "paths {paths} {mode:?} contrast"
            );
            assert_eq!(
                run("a{}()", mode, 0, paths),
                (
                    vec![(a.clone(), false)],
                    vec![Some(("depth".to_owned(), a.clone(), false))]
                ),
                "paths {paths} {mode:?} start"
            );
        }
    }
    // A `=>*` result at the bound is a result in its own right, not one only the bound selects:
    // a strict search stops it as any result (its `Indeterminate` entry), and the depth-bound
    // entry beside it stays the user's limit, carrying the same open point.
    let strict_star = search_graph(
        &definition,
        Pattern {
            term: a.clone(),
            constraints: Vec::new(),
        },
        k_rust_backend::search::SearchOptions {
            max_depth: 1,
            ..search_options(
                SearchType::Star,
                ReadingMode::Strict,
                NamedReadings::default(),
                None,
            )
        },
    );
    assert_eq!(
        entries(&strict_star.incomplete),
        [
            Some((POINT.to_owned(), b.clone(), false)),
            Some((format!("depth {POINT}"), b.clone(), false))
        ],
        "{strict_star:#?}"
    );
}

/// `c => b` and `c => w(b)`: from `c`, one step reaches a frontier of two states, each holding
/// applications the step wrote.
const BREADTH_TEXT: &str = r#"
[]
module MAIN
  sort SortS{} []
  symbol b{}() : SortS{} [constructor{}()]
  symbol c{}() : SortS{} [constructor{}()]
  symbol w{}(SortS{}) : SortS{} [constructor{}()]
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, b{}())) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, c{}())) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, w{}(K0:SortS{}))) []
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(c{}(), \top{SortS{}}()),
      \and{SortS{}}(b{}(), \top{SortS{}}())
  ) [label{}("left")]
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(c{}(), \top{SortS{}}()),
      \and{SortS{}}(w{}(b{}()), \top{SortS{}}())
  ) [label{}("right")]
endmodule []
"#;

/// A breadth bound's frontier reports the terms its states reached, each claiming, as a
/// depth-bound entry does, that its term's elements are reached: each asks the count its path
/// owes (ruling a8, 2026-12-02). From `c` under a breadth bound of 1, the step reaches `b` and
/// `w(b)`, both written by the step: a default search records `one-value` on each and lists no
/// open point; a strict one lists both states, each at `open(constructor-term-value-count)`,
/// still one breadth-bound entry (the user's limit). The contrast: under a breadth bound of 0
/// the start `c` is the frontier, owing nothing, and asks nothing in either mode.
#[test]
fn a_breadth_bound_frontier_reporting_its_terms_rests_on_the_count_their_paths_introduced() {
    use k_rust_backend::search::{
        IncompleteSearch, SearchEnd, SearchType, search_graph, search_paths,
    };
    let definition = definition_of(BREADTH_TEXT);
    let start = || Pattern {
        term: internal_term(&definition, "c{}()"),
        constraints: Vec::new(),
    };
    // Each frontier state as (its term, whether it records `one-value`, the open point its claim
    // stopped at), and whether the search ended at the breadth bound.
    let frontier = |incomplete: &[IncompleteSearch]| -> Vec<(k_rust_backend::term::Term, bool, Option<String>)> {
        let [IncompleteSearch::BreadthBound { states, open }] = incomplete else {
            panic!("expected one breadth-bound entry: {incomplete:#?}");
        };
        states
            .iter()
            .enumerate()
            .map(|(index, state)| {
                let point = open.iter().find(|(at, _)| *at == index).map(|(_, reason)| {
                    let IndeterminateReason::OpenPoint { points, .. } = reason else {
                        panic!("expected an open point: {reason:?}");
                    };
                    points.to_string()
                });
                (
                    state.pattern.term.clone(),
                    records_one_value(&state.readings()),
                    point,
                )
            })
            .collect()
    };
    let options = |mode: ReadingMode, breadth: usize| k_rust_backend::search::SearchOptions {
        max_breadth: Some(breadth),
        ..search_options(SearchType::Final, mode, NamedReadings::default(), None)
    };
    let b = internal_term(&definition, "b{}()");
    let wb = internal_term(&definition, "w{}(b{}())");
    let c = internal_term(&definition, "c{}()");
    for paths in [false, true] {
        let run = |mode: ReadingMode, breadth: usize| {
            if paths {
                let result = search_paths(&definition, start(), options(mode, breadth));
                assert!(
                    matches!(result.end, SearchEnd::BreadthBound(_)),
                    "{result:#?}"
                );
                let mut states = frontier(&result.incomplete);
                states.sort_by(|left, right| left.0.cmp(&right.0));
                states
            } else {
                let result = search_graph(&definition, start(), options(mode, breadth));
                assert!(
                    matches!(result.end, SearchEnd::BreadthBound(_)),
                    "{result:#?}"
                );
                let mut states = frontier(&result.incomplete);
                states.sort_by(|left, right| left.0.cmp(&right.0));
                states
            }
        };
        let expected = |recorded: bool, open: Option<&str>| {
            let mut states = vec![
                (b.clone(), recorded, open.map(str::to_owned)),
                (wb.clone(), recorded, open.map(str::to_owned)),
            ];
            states.sort_by(|left, right| left.0.cmp(&right.0));
            states
        };
        assert_eq!(
            run(ReadingMode::Default, 1),
            expected(true, None),
            "paths {paths}"
        );
        assert_eq!(
            run(ReadingMode::Strict, 1),
            expected(false, Some(POINT)),
            "paths {paths}"
        );
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                run(mode, 0),
                [(c.clone(), false, None)],
                "paths {paths} {mode:?}"
            );
        }
    }
}

/// `d => f(a)` with `f` `function{}()` and its one equation `f(X0) = b` where `X0` is in `a`
/// (the shape of native/controls c7, c11, c15 and c77), and `e => g(a)` with `g(X0) = w(X0)`.
/// `a`, `b`, `w`, `d` and `e` are selected by t400's test, with their one-value sentences
/// written.
const EQUATION_VALUE_TEXT: &str = r#"
[]
module MAIN
  sort SortS{} []
  symbol a{}() : SortS{} [constructor{}()]
  symbol b{}() : SortS{} [constructor{}()]
  symbol w{}(SortS{}) : SortS{} [constructor{}()]
  symbol d{}() : SortS{} [constructor{}()]
  symbol e{}() : SortS{} [constructor{}()]
  symbol f{}(SortS{}) : SortS{} [function{}()]
  symbol g{}(SortS{}) : SortS{} [function{}()]
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, a{}())) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, b{}())) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, w{}(K0:SortS{}))) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, d{}())) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, e{}())) []
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X0:SortS{}, a{}()), \top{R}())),
      \equals{SortS{}, R}(f{}(X0:SortS{}), \and{SortS{}}(b{}(), \top{SortS{}}()))
  ) []
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X0:SortS{}, Y:SortS{}), \top{R}())),
      \equals{SortS{}, R}(g{}(X0:SortS{}), \and{SortS{}}(w{}(X0:SortS{}), \top{SortS{}}()))
  ) []
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(d{}(), \top{SortS{}}()),
      \and{SortS{}}(f{}(a{}()), \top{SortS{}}())
  ) [label{}("constant-value")]
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(e{}(), \top{SortS{}}()),
      \and{SortS{}}(g{}(a{}()), \top{SortS{}}())
  ) [label{}("carried-argument")]
endmodule []
"#;

/// [`EQUATION_VALUE_TEXT`]'s first shape at constants apart by written sentences (c15's form):
/// `pd => h(pa)` with `h(X0) = pb` where `X0` is in `pa`. `pa` carries the attributes
/// `attributes` (c15's carries none), and `extra` adds sentences.
fn plain_equation_value_text(attributes: &str, extra: &str) -> String {
    [
        PLAIN_EQUATION_VALUE_HEAD,
        attributes,
        PLAIN_EQUATION_VALUE_BODY,
        extra,
        "\nendmodule []\n",
    ]
    .concat()
}

const PLAIN_EQUATION_VALUE_HEAD: &str = r#"
[]
module MAIN
  sort SortS{} []
  symbol pa{}() : SortS{} ["#;

const PLAIN_EQUATION_VALUE_BODY: &str = r#"]
  symbol pb{}() : SortS{} []
  symbol pd{}() : SortS{} []
  symbol h{}(SortS{}) : SortS{} [function{}()]
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, pa{}())) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, pb{}())) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, pd{}())) []
  axiom{} \not{SortS{}}(\and{SortS{}}(pa{}(), pb{}())) []
  axiom{} \not{SortS{}}(\and{SortS{}}(pa{}(), pd{}())) []
  axiom{} \not{SortS{}}(\and{SortS{}}(pb{}(), pd{}())) []
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X0:SortS{}, pa{}()), \top{R}())),
      \equals{SortS{}, R}(h{}(X0:SortS{}), \and{SortS{}}(pb{}(), \top{SortS{}}()))
  ) []
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(pd{}(), \top{SortS{}}()),
      \and{SortS{}}(h{}(pa{}()), \top{SortS{}}())
  ) [label{}("plain-constant-value")]"#;

/// `d => f(a)` ends at `b`, the value `f`'s equation gives `f(a)`. The rule writes `f(a)`, not
/// `b`; the equation states `f(x) = b` at each element `x` of `a`, and `function{}()` bounds
/// `f(x)` to at most one element (kk:t244-eq-many-valued-no-functional [ruling.kore] (5)), so
/// `b` is one element whatever `a` denotes and the end `[b]` rests on no reading of t400: both
/// modes end at `b`, recording no `one-value` and stopping nowhere. The written `a` no longer
/// stands in the end. The same holds at constants that carry no attribute
/// ([`plain_equation_value_text`]): no attribute gives them a role and no equation is indexed at
/// them, so the normalization keeps their heads
/// ([`a_functions_value_over_a_plain_head_followed_leaves_out_is_an_over_ask`] pins each kind
/// left out). Contrast, differing in the equation alone:
/// `e => g(a)` with
/// `g(X0) = w(X0)` ends at `w(a)`, which holds `g(a1)` and `g(a2)` where `a` denotes two, so the
/// end still rests on `a`'s count: default mode records `one-value` and a strict run halts at
/// the leaf `w(a)`.
#[test]
fn a_functions_value_that_drops_the_written_argument_rests_on_no_count() {
    let plain = definition_of(&plain_equation_value_text("", ""));
    let definition = definition_of(EQUATION_VALUE_TEXT);
    for (definition, start, end) in [
        (&definition, "d{}()", "b{}()"),
        (&plain, "pd{}()", "pb{}()"),
    ] {
        let end = internal_term(definition, end);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let leaves = leaves(definition, start, mode, NamedReadings::default());
            assert!(
                matches!(leaves.as_slice(), [(term, readings, None)]
                    if *term == end && !one_value(readings)),
                "{start} {mode:?}: {leaves:#?}"
            );
        }
    }
    let wa = internal_term(&definition, "w{}(a{}())");
    let default = leaves(
        &definition,
        "e{}()",
        ReadingMode::Default,
        NamedReadings::default(),
    );
    assert!(
        matches!(default.as_slice(), [(term, readings, None)]
            if *term == wa && one_value(readings)),
        "{default:#?}"
    );
    let strict = leaves(
        &definition,
        "e{}()",
        ReadingMode::Strict,
        NamedReadings::default(),
    );
    assert!(
        matches!(strict.as_slice(), [(term, readings, Some(point))]
            if *term == wa && !one_value(readings) && point == POINT),
        "{strict:#?}"
    );
}

/// [`plain_equation_value_text`]'s `pd => h(pa)`, `h(X0) = pb` where `X0` is in `pa`, with `pa`
/// a head the normalization may rewrite, one contrast per kind `step::introduced_count`'s
/// `followed` leaves out of the plain heads it reads as rebuilt: `pa` carries an attribute that
/// gives it another role (`comm{}()`, an algebraic head; `anywhere{}()`, `macro{}()` and
/// `alias{}()` would take `pa` out of t400's selection, so the rule would write no selected
/// application, and a plain symbol's `hook{}()` is refused at load); a simplification equation is
/// indexed at `pa`; `pa` belongs to an overload family (`symbol-overload{}(pq{}(), pa{}())`).
/// The run still ends at `pb`, but `followed` no longer vouches that the value holds `pa` only
/// where the written argument put it, so the position is read whole and `pb` counts: default
/// mode records `one-value` at `pb` and a strict run halts at the leaf `pb`.
///
/// Each is a named over-ask: sound, and incomplete by meaning. Here the attribute, the equation
/// (`pa = pa`) and the overload (`pq = pa`) leave `pa` as written, and the end `pb` is still
/// `h`'s value, one element by kk:t244-eq-many-valued-no-functional [ruling.kore] (5). They
/// pin where `followed` stops reading, not a count the end rests on.
#[test]
fn a_functions_value_over_a_plain_head_followed_leaves_out_is_an_over_ask() {
    let simplification = r#"
  axiom{R} \implies{R}(
      \top{R}(),
      \equals{SortS{}, R}(pa{}(), \and{SortS{}}(pa{}(), \top{SortS{}}()))
  ) [simplification{}()]"#;
    let overload = r#"
  symbol pq{}() : SortS{} []
  axiom{} \equals{SortS{}, SortS{}}(pq{}(), pa{}())
      [symbol-overload{}(pq{}(), pa{}())]"#;
    for (kind, attributes, extra) in [
        ("attribute", "comm{}()", ""),
        ("equation", "", simplification),
        ("overload family", "", overload),
    ] {
        let definition = definition_of(&plain_equation_value_text(attributes, extra));
        let end = internal_term(&definition, "pb{}()");
        let default = leaves(
            &definition,
            "pd{}()",
            ReadingMode::Default,
            NamedReadings::default(),
        );
        assert!(
            matches!(default.as_slice(), [(term, readings, None)]
                if *term == end && one_value(readings)),
            "{kind}: {default:#?}"
        );
        let strict = leaves(
            &definition,
            "pd{}()",
            ReadingMode::Strict,
            NamedReadings::default(),
        );
        assert!(
            matches!(strict.as_slice(), [(term, readings, Some(point))]
                if *term == end && !one_value(readings) && point == POINT),
            "{kind}: {strict:#?}"
        );
    }
}

/// `x => e` where `plus : S, S -> S` carries `unit{}(e())` (the text of native/controls c98,
/// started at `x`). The attribute states `plus(K, e) = K` and `plus(e, K) = K`
/// (kk:t100-ctor-unit [ruling.kore] (2)), and `plus`, selected by t400's test, has a value at
/// elements in both readings (reason (2)); so `e` is one element in both: with two elements
/// `e1`, `e2`, `plus(e1, e2)` would lie within `{e2}` and within `{e1}`. The end `[e]` rests on
/// no reading: both modes end at `e` recording no `one-value`. Contrasts, each differing in one
/// declaration: `plus` without `unit{}(..)` states no law, and `plus` written `function{}()`,
/// which t400's test leaves out, may denote nothing at `e1, e2`; in each, default mode records
/// `one-value` at `e` and a strict run halts at the leaf `e`.
#[test]
fn the_unit_of_a_selected_symbols_unit_law_rests_on_no_count() {
    let text = |plus: &str| {
        format!(
            r#"
[]
module MAIN
  sort SortS{{}} []
  symbol e{{}}() : SortS{{}} []
  {plus}
  symbol x{{}}() : SortS{{}} []
  axiom{{R}} \exists{{R}}(Val:SortS{{}}, \equals{{SortS{{}}, R}}(Val:SortS{{}}, e{{}}())) []
  axiom{{R}} \exists{{R}}(Val:SortS{{}}, \equals{{SortS{{}}, R}}(Val:SortS{{}}, x{{}}())) []
  axiom{{}} \not{{SortS{{}}}}(\and{{SortS{{}}}}(e{{}}(), x{{}}())) []
  axiom{{}} \rewrites{{SortS{{}}}}(x{{}}(), e{{}}()) []
endmodule []
"#
        )
    };
    let unit = "symbol plus{}(SortS{}, SortS{}) : SortS{} [unit{}(e{}())]";
    let no_law = "symbol plus{}(SortS{}, SortS{}) : SortS{} []";
    let unselected = "symbol plus{}(SortS{}, SortS{}) : SortS{} [function{}(), unit{}(e{}())]";
    let definition = definition_of(&text(unit));
    let end = internal_term(&definition, "e{}()");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let leaves = leaves(&definition, "x{}()", mode, NamedReadings::default());
        assert!(
            matches!(leaves.as_slice(), [(term, readings, None)]
                if *term == end && !one_value(readings)),
            "{mode:?}: {leaves:#?}"
        );
    }
    for plus in [no_law, unselected] {
        let definition = definition_of(&text(plus));
        let end = internal_term(&definition, "e{}()");
        let default = leaves(
            &definition,
            "x{}()",
            ReadingMode::Default,
            NamedReadings::default(),
        );
        assert!(
            matches!(default.as_slice(), [(term, readings, None)]
                if *term == end && one_value(readings)),
            "{plus}: {default:#?}"
        );
        let strict = leaves(
            &definition,
            "x{}()",
            ReadingMode::Strict,
            NamedReadings::default(),
        );
        assert!(
            matches!(strict.as_slice(), [(term, readings, Some(point))]
                if *term == end && !one_value(readings) && point == POINT),
            "{plus}: {strict:#?}"
        );
    }
}

/// `again(done(z())) => pick(done(z()), pick(z(), mk()))`, the start `again(mk())` normalized to
/// `again(done(z()))`: the written `z()` is evaluated away, and the successor is the written
/// `mk()`'s value `done(z())`, which its normalization gives as the very node the match bound
/// to `X` (the equation's ground right side, which the start's normalization gave too). A gate
/// that told bound from introduced by node identity took the step asking nothing.
///
/// A named over-ask: sound, and incomplete by meaning. `mk()` is a declared `function{}()`, so
/// its value is at most one element (kk:t244-eq-many-valued-no-functional [ruling.kore] (5))
/// and the end `[done(z())]` rests on no reading of t400. The count is still asked because the
/// function-value arm of `Term::introduced_selected_count` counts the value's applications of
/// any symbol the written arguments hold, and the value's `z()` shares its symbol with the
/// rule-written `z()` beside `mk()`. Pinned as it stands: default mode ends at `done(z())`
/// recording `one-value`; a strict run with no named reading stops at the count.
#[test]
fn a_functions_value_sharing_a_symbol_with_a_written_argument_is_an_over_ask() {
    let definition = definition_of(BOUND_TEXT);
    let end = internal_term(&definition, "done{}(z{}())");
    let start = "again{}(mk{}())";
    let default = leaves(
        &definition,
        start,
        ReadingMode::Default,
        NamedReadings::default(),
    );
    assert!(
        matches!(default.as_slice(), [(term, readings, None)]
            if *term == end && one_value(readings)),
        "{default:#?}"
    );
    let strict = leaves(
        &definition,
        start,
        ReadingMode::Strict,
        NamedReadings::default(),
    );
    assert!(
        matches!(strict.as_slice(), [(_, readings, Some(point))]
            if point == POINT && !one_value(readings)),
        "{strict:#?}"
    );
}

/// A probe's mark is an end site of the count (ruling T400-END (C): a probe's Latch is an end
/// site, a8 2026-12-03). A `Latch` answer makes a mark whose leaf is the leaf a `Differs` answer
/// makes at the same point, halt aside: that leaf reports the point's state as reached, each
/// element of its pattern claimed a reached state, which rests on the count its path owes, and
/// so does the mark. The run goes on as under `Continue`.
///
/// At the after point of [`FUNCTIONAL_TEXT`]'s `q => g`, `g` written `functional{}()` beside
/// `constructor{}()`: a default-mode mark records the pair [`FUNCTIONAL_AXIOM`] and [`ONE_VALUE`],
/// as the `Differs` leaf does; a strict mark keeps its halt and carries the stop at the end, open
/// at {t397, t400} together, naming `functional`, taking no reading. The contrast differs only in
/// the cause: at the after point of [`EQUATION_VALUE_TEXT`]'s `d => f(a)`, the state `b` is
/// `f`'s value, which the rule did not write and `function{}()` bounds to one element
/// (kk:t244-eq-many-valued-no-functional [ruling.kore] (5)), so nothing is owed and the mark, like
/// the `Differs` leaf, records neither reading and carries no point in either mode.
#[test]
fn a_probes_latch_mark_asks_the_count_its_path_owes_as_the_difference_leaf_does() {
    use k_rust_backend::open_point::{OpenPoint, OpenPoints};
    use k_rust_backend::rewrite::{
        ExecutionResult, OpenPointAt, Probe, ProbeArrival, ProbeDecision, ProbeLeaf, ProbeRules,
        StopSide,
    };

    /// Answers `decision` at every after point, else continues.
    struct Answering(ProbeDecision);

    impl Probe for Answering {
        fn observe(&mut self, point: &ProbeArrival<'_>) -> ProbeDecision {
            if point.side() == StopSide::After {
                self.0.clone()
            } else {
                ProbeDecision::Continue
            }
        }

        fn ended(&mut self, _leaf: &ProbeLeaf<'_>) {}
    }

    let run = |definition: &BackendDefinition,
               start: &str,
               rule: &str,
               mode: ReadingMode,
               decision: ProbeDecision|
     -> ExecutionResult {
        let rules = || std::collections::BTreeSet::from([rule.to_owned()]);
        k_rust_backend::rewrite::execute_with_probe(
            definition,
            Pattern {
                term: internal_term(definition, start),
                constraints: Vec::new(),
            },
            ExecutionOptions {
                reading_mode: mode,
                probe_rules: ProbeRules {
                    before: rules(),
                    after: rules(),
                },
                ..ExecutionOptions::default()
            },
            &k_rust_backend::smt::NoSolver,
            None,
            None,
            &mut Answering(decision),
        )
        .expect("no stop condition")
    };
    let readings = |leaf: &ExecutionLeaf| -> Vec<(String, String)> {
        leaf.readings()
            .iter()
            .map(|reading| (reading.parameter.to_string(), reading.reading.to_string()))
            .collect()
    };
    let pair = OpenPoints::of([
        OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING,
        OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT,
    ])
    .expect("two points");
    let functional = definition_of(FUNCTIONAL_TEXT);
    let equation = definition_of(EQUATION_VALUE_TEXT);
    for (definition, start, rule, end, owed) in [
        (&functional, "q{}()", "functional", "g{}()", true),
        (&equation, "d{}()", "constant-value", "b{}()", false),
    ] {
        let end = internal_term(definition, end);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let case = format!("{rule} {mode:?}");
            let latched = run(
                definition,
                start,
                rule,
                mode,
                ProbeDecision::Latch("seen".into()),
            );
            let differed = run(
                definition,
                start,
                rule,
                mode,
                ProbeDecision::Differs("seen".into()),
            );
            let continued = run(definition, start, rule, mode, ProbeDecision::Continue);
            // The run goes on as under `Continue`: its leaves and facts are the same, the final
            // leaf's own claim included.
            assert_eq!(
                ExecutionResult {
                    marks: Vec::new(),
                    ..latched.clone()
                },
                continued,
                "{case}"
            );
            let [mark] = latched.marks.as_slice() else {
                panic!("{case}: one mark, found {:#?}", latched.marks);
            };
            let HaltReason::ProbeMark {
                rule: marked,
                side: StopSide::After,
                reason,
                open,
            } = &mark.leaf.halt_reason
            else {
                panic!("{case}: {:?}", mark.leaf.halt_reason);
            };
            assert_eq!((marked.as_str(), reason.as_str()), (rule, "seen"), "{case}");
            assert_eq!(mark.leaf.pattern.term, end, "{case}");
            // The mark's leaf is the `Differs` leaf of its point, halt aside, its readings and
            // its open point included; so is its own leaf among the leaves it lists.
            let [difference] = differed.leaves.as_slice() else {
                panic!("{case}: one leaf, found {:#?}", differed.leaves);
            };
            assert_eq!(
                ExecutionLeaf {
                    halt_reason: HaltReason::ProbeDifference {
                        rule: rule.to_owned(),
                        side: StopSide::After,
                        reason: "seen".into(),
                        open: open.clone(),
                    },
                    ..mark.leaf.clone()
                },
                *difference,
                "{case}"
            );
            assert_eq!(mark.leaves.last(), Some(&mark.leaf), "{case}");
            let read = readings(&mark.leaf);
            match (owed, mode) {
                (true, ReadingMode::Default) => {
                    assert!(
                        has(&read, FUNCTIONAL_AXIOM) && one_value(&read) && open.is_none(),
                        "{case}: {read:?} {open:?}"
                    );
                }
                (true, ReadingMode::Strict) => {
                    assert!(read.is_empty(), "{case}: {read:?}");
                    assert!(
                        matches!(
                            open,
                            Some(IndeterminateReason::OpenPoint {
                                rule_id,
                                points,
                                at: OpenPointAt::End,
                            }) if rule_id == "functional" && *points == pair
                        ),
                        "{case}: {open:?}"
                    );
                }
                (false, _) => assert!(
                    !has(&read, FUNCTIONAL_AXIOM) && !one_value(&read) && open.is_none(),
                    "{case}: {read:?} {open:?}"
                ),
            }
        }
    }
}

/// `k` is a constructor selected by t400's test with its one-value sentence written, so its at
/// most one value rests on t400's `one-value` alone. `a`, `c`, `o`, `t` and `pr` are written
/// `functional{}()` and no one-value sentence: an application the right side writes of one of
/// them rests on the pair of t400's `one-value` and kk:t397's `functional-axiom`, either
/// sufficing, which naming `functional-axiom` answers. `a(X) => c(X, X)` writes its binding
/// twice, `o(X) => t(X)` once, and `pr(X) => t(X)` uses it once more in its `requires`.
const DUPLICATE_TEXT: &str = r#"
[]
module MAIN
  sort SortS{} []
  symbol k{}() : SortS{} [constructor{}()]
  symbol a{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol c{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol o{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol t{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol pr{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, k{}())) []
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(a{}(X:SortS{}), \top{SortS{}}()),
      \and{SortS{}}(c{}(X:SortS{}, X:SortS{}), \top{SortS{}}())
  ) [label{}("twice")]
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(o{}(X:SortS{}), \top{SortS{}}()),
      \and{SortS{}}(t{}(X:SortS{}), \top{SortS{}}())
  ) [label{}("once")]
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(pr{}(X:SortS{}), \not{SortS{}}(\equals{SortS{}, SortS{}}(X:SortS{}, c{}(X:SortS{}, X:SortS{})))),
      \and{SortS{}}(t{}(X:SortS{}), \top{SortS{}}())
  ) [label{}("in-requires")]
endmodule []
"#;

/// A leaf as [`placed_leaves`] gives it: its term, its readings, and the open point it stopped
/// at with where it stood.
type PlacedLeaf = (
    k_rust_backend::term::Term,
    Vec<(String, String)>,
    Option<(String, k_rust_backend::rewrite::OpenPointAt)>,
);

/// [`leaves`], keeping where each stop stood (`OpenPointAt`).
fn placed_leaves(
    definition: &BackendDefinition,
    start: &str,
    mode: ReadingMode,
    named: NamedReadings,
) -> Vec<PlacedLeaf> {
    k_rust_backend::rewrite::execute_with_solver(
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
    .leaves
    .into_iter()
    .map(|leaf| {
        let readings = leaf
            .readings()
            .iter()
            .map(|reading| (reading.parameter.to_string(), reading.reading.to_string()))
            .collect();
        let halted = match &leaf.halt_reason {
            HaltReason::Indeterminate(IndeterminateReason::OpenPoint { points, at, .. }) => {
                Some((points.to_string(), *at))
            }
            _ => None,
        };
        (leaf.pattern.term, readings, halted)
    })
    .collect()
}

/// `a(k()) => c(k(), k())`, the binding of `X` written twice (the shape of control c250, whose
/// second step writes its bound list twice). Each element `x` of `k()` steps to `c(x, x)`, and
/// `c(k(), k())` also holds `c(x, y)` for two elements of `k()` where it has two: the built term
/// holds every successor in every reading, so the step rests on no count, and only the end's
/// claim that each element of `c(k(), k())` is reached rests on `k()`'s at most one value
/// (ruling a8, which sites ask t400: the end, not the step). So the binding's count is carried
/// to the end beside the written `c`'s. Default mode ends at `c(k(), k())` recording
/// `one-value`; a strict run with nothing named stops at the end leaf, at `End`; a strict run
/// naming `functional-axiom`, which answers the written `c` alone, still stops there at
/// constructor-term-value-count, which only the duplicated binding owes; naming `one-value` too
/// ends at `c(k(), k())`. Contrast: `o(k()) => t(k())` writes the binding once, so a strict run
/// naming `functional-axiom` ends at `t(k())` asking nothing of `k()`.
#[test]
fn a_binding_the_right_side_writes_twice_owes_its_count_at_the_end_not_the_step() {
    use k_rust_backend::rewrite::OpenPointAt;
    let definition = definition_of(DUPLICATE_TEXT);
    let end = internal_term(&definition, "c{}(k{}(), k{}())");
    let functional = "kk:t397-functional-attribute-alone#functional-axiom";
    let start = "a{}(k{}())";

    let default = placed_leaves(
        &definition,
        start,
        ReadingMode::Default,
        NamedReadings::default(),
    );
    assert!(
        matches!(default.as_slice(), [(term, readings, None)]
            if *term == end && one_value(readings)),
        "{default:#?}"
    );
    for named_ids in [&[][..], &[functional][..]] {
        let strict = placed_leaves(&definition, start, ReadingMode::Strict, named(named_ids));
        assert!(
            matches!(strict.as_slice(), [(term, readings, Some((point, OpenPointAt::End)))]
                if *term == end && point == POINT && !one_value(readings)),
            "{named_ids:?}: {strict:#?}"
        );
    }
    let granted = placed_leaves(
        &definition,
        start,
        ReadingMode::Strict,
        named(&[functional, "kk:t400-ctor-functional#one-value"]),
    );
    assert!(
        matches!(granted.as_slice(), [(term, readings, None)]
            if *term == end && one_value(readings)),
        "{granted:#?}"
    );

    let once = placed_leaves(
        &definition,
        "o{}(k{}())",
        ReadingMode::Strict,
        named(&[functional]),
    );
    assert!(
        matches!(once.as_slice(), [(term, readings, None)]
            if *term == internal_term(&definition, "t{}(k{}())") && !one_value(readings)),
        "{once:#?}"
    );
}

/// `pr(X) => t(X)` whose `requires` uses `X` too: the predicate is no union over `k()`'s
/// elements (`\equals(p(P), a)` states each element of `p(P)` is `a`), so whether the rule
/// applies to `pr(k())` is decided of the instance only where `k()` denotes at most one element:
/// the step itself rests on the count, and a strict run naming `functional-axiom` stops there,
/// at `Step`, naming constructor-term-value-count. The contrast is
/// [`a_binding_the_right_side_writes_twice_owes_its_count_at_the_end_not_the_step`]'s `a(k())`,
/// whose binding no predicate uses and which stops at `End`.
#[test]
fn a_binding_a_requires_uses_owes_its_count_at_the_step() {
    use k_rust_backend::rewrite::OpenPointAt;
    let definition = definition_of(DUPLICATE_TEXT);
    let strict = placed_leaves(
        &definition,
        "pr{}(k{}())",
        ReadingMode::Strict,
        named(&["kk:t397-functional-attribute-alone#functional-axiom"]),
    );
    assert!(
        matches!(strict.as_slice(), [(term, readings, Some((point, OpenPointAt::Step)))]
            if *term == internal_term(&definition, "pr{}(k{}())")
                && point == POINT
                && !one_value(readings)),
        "{strict:#?}"
    );
}
