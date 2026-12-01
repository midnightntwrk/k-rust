//! A stop a run's scope records where the work reads it as an undecided outcome and raises
//! nothing is polled at the phase that recorded it (`open_point::polled`), so a strict run
//! states no end from work whose outcome may differ between the parameter's readings: it stops
//! there, at `open(<parameter>)`. A default-mode run takes the reading, records it, and goes on.
//!
//! The probe: a start holding a map whose two keys `k(X)` and `j(Y)` are apart only by the
//! clash of two constructors that `constructor{}()` alone declares (no written no-confusion
//! sentence), so whether the map is defined rests on kk:t396-ctor-attribute-alone's reading
//! `constructors-unless-equated` (`definedness::elements_are_apart_read`). Without it the
//! definedness walk states the keys' disequality, which holds in every reading, and records a
//! stop that it raises nowhere.

use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

use crate::{
    definition::BackendDefinition,
    diagnostic::BackendDiagnostic,
    open_point::{CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ReadingMode},
    rewrite::{ExecutionOptions, HaltReason, Pattern, execute},
    rule::Predicate,
    search::{IncompleteSearch, SearchOptions, SearchType, search_graph},
    simplify::SimplificationError,
    term::Term,
};

const DEFINITION: &str = r#"
[] module MAIN
    sort SortS{} []
    sort SortKey{} []
    hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
    hooked-sort SortC{} [hook{}("MAP.Map"), unit{}(cUnit{}()), element{}(cItem{}()), concat{}(cConcat{}())]
    hooked-symbol cUnit{}() : SortC{} [function{}(), total{}(), hook{}("MAP.unit")]
    hooked-symbol cItem{}(SortKey{}, SortInt{}) : SortC{} [function{}(), total{}(), hook{}("MAP.element")]
    hooked-symbol cConcat{}(SortC{}, SortC{}) : SortC{}
        [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}(), unit{}(cUnit{}())]
    symbol k{}(SortInt{}) : SortKey{} [constructor{}(), functional{}(), injective{}()]
    symbol j{}(SortInt{}) : SortKey{} [constructor{}(), functional{}(), injective{}()]
    symbol wrap{}(SortC{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
    symbol box{}(SortC{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
    symbol done{}() : SortS{} [constructor{}(), functional{}()]
    axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(\top{SortS{}}(), box{}(M:SortC{})),
        done{}()
    ) []
endmodule []
"#;

/// `wrap({k(X) |-> 1, j(Y) |-> 2})`: the map is defined exactly where its keys differ, which
/// the clash of `k` and `j` decides only under `constructors-unless-equated`.
const START: &str = r#"wrap{}(cConcat{}(cItem{}(k{}(X:SortInt{}), \dv{SortInt{}}("1")), cItem{}(j{}(Y:SortInt{}), \dv{SortInt{}}("2"))))"#;

fn load() -> BackendDefinition {
    let syntax = parse_definition(DEFINITION).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
}

fn term(definition: &BackendDefinition, text: &str) -> Term {
    definition
        .internalize_term(&parse_pattern(text).expect("the term parses"), &[])
        .expect("the term internalizes")
}

fn start(definition: &BackendDefinition) -> Pattern {
    Pattern {
        term: term(definition, START),
        constraints: Vec::new(),
    }
}

fn open_at(error: &SimplificationError) -> Option<OpenPoint> {
    match error {
        SimplificationError::OpenPoint { point, .. } => Some(*point),
        _ => None,
    }
}

/// An execution that does not assume its start defined decides the start's definedness before
/// the first step. Strict: the walk's unraised stop at the keys' apartness is polled there, and
/// the run stops at `open(constructor-attribute-meaning)` instead of ending stuck. Default: the
/// run takes the reading, the keys are apart, and the start is stuck with the reading recorded.
#[test]
fn a_strict_execution_stops_where_its_starts_definedness_stopped() {
    let definition = load();
    let run = |reading_mode| {
        execute(
            &definition,
            start(&definition),
            ExecutionOptions {
                reading_mode,
                assume_initial_defined: false,
                ..ExecutionOptions::default()
            },
        )
    };

    let strict = run(ReadingMode::Strict);
    let [leaf] = strict.leaves.as_slice() else {
        panic!("one leaf: {:#?}", strict.leaves);
    };
    let HaltReason::Simplification(error) = &leaf.halt_reason else {
        panic!("strict: the start stops, {:#?}", leaf.halt_reason);
    };
    assert_eq!(
        open_at(error),
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING),
        "{error:?}"
    );

    let default = run(ReadingMode::Default);
    let [leaf] = default.leaves.as_slice() else {
        panic!("one leaf: {:#?}", default.leaves);
    };
    assert!(
        matches!(leaf.halt_reason, HaltReason::Stuck),
        "default: {:#?}",
        leaf.halt_reason
    );
    assert!(
        leaf.readings().contains(&CONSTRUCTORS_UNLESS_EQUATED),
        "{:?}",
        leaf.readings()
    );
}

/// The same start, searched. No rule applies to `wrap(..)`, so its one final is the start
/// itself: where the keys coincide the start denotes nothing, and so does the final, its term
/// being the start's, in every reading of the point. A strict search's start stop is therefore
/// withdrawn at the end and named on the final's path (`WithdrawnStartStop`), with no reading
/// taken; a default one reaches the same final with the reading on its path. (Moved by
/// STOPPOLL-3, a8's start-phase withdrawal of 2026-12-02: the strict search listed the start as
/// stopped at the point before any step.) The contrast, where the stop stands, is
/// [`a_strict_search_keeps_its_start_stop_where_a_result_is_not_known`].
#[test]
fn a_strict_search_withdraws_its_start_stop_where_its_final_is_the_start() {
    let definition = load();
    let run = |reading_mode| {
        search_graph(
            &definition,
            start(&definition),
            SearchOptions {
                search_type: SearchType::Final,
                reading_mode,
                ..SearchOptions::default()
            },
        )
    };

    let strict = run(ReadingMode::Strict);
    assert!(strict.incomplete.is_empty(), "{:#?}", strict.incomplete);
    let [final_] = strict.states.as_slice() else {
        panic!("strict: one final, {:#?}", strict.states);
    };
    assert_eq!(final_.pattern.term, start(&definition).term, "{final_:#?}");
    assert!(
        final_
            .diagnostics
            .contains(&BackendDiagnostic::WithdrawnStartStop {
                point: OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING
            }),
        "{:#?}",
        final_.diagnostics
    );
    assert!(strict.readings.is_empty(), "{:?}", strict.readings);

    let default = run(ReadingMode::Default);
    assert!(default.incomplete.is_empty(), "{:#?}", default.incomplete);
    assert_eq!(default.states.len(), 1, "{:#?}", default.states);
    assert!(
        default.readings.contains(&CONSTRUCTORS_UNLESS_EQUATED),
        "{:?}",
        default.readings
    );
}

/// The contrast of [`a_strict_search_withdraws_its_start_stop_where_its_final_is_the_start`]:
/// `box({k(X) |-> 1, j(Y) |-> 2})`, whose start stops at the same point, searched with a depth
/// bound of 0. The rule `box(M) => done` applies, so the bound leaves the start's step unexplored
/// and the run does not know every result: whether a result rests on the start's definedness is
/// not decided, so the stop stands, and the strict search lists the start as stopped at the
/// point before any step, as without the withdrawal, naming no withdrawal.
#[test]
fn a_strict_search_keeps_its_start_stop_where_a_result_is_not_known() {
    let definition = load();
    let strict = search_graph(
        &definition,
        Pattern {
            term: term(
                &definition,
                r#"box{}(cConcat{}(cItem{}(k{}(X:SortInt{}), \dv{SortInt{}}("1")), cItem{}(j{}(Y:SortInt{}), \dv{SortInt{}}("2"))))"#,
            ),
            constraints: Vec::new(),
        },
        SearchOptions {
            search_type: SearchType::Final,
            reading_mode: ReadingMode::Strict,
            max_depth: 0,
            ..SearchOptions::default()
        },
    );
    assert!(strict.states.is_empty(), "{:#?}", strict.states);
    let [IncompleteSearch::Simplification { error, state }] = strict.incomplete.as_slice() else {
        panic!("strict: the start stops, {:#?}", strict.incomplete);
    };
    assert_eq!(
        open_at(error),
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING),
        "{error:?}"
    );
    assert!(
        !state
            .diagnostics
            .iter()
            .any(|diagnostic| matches!(diagnostic, BackendDiagnostic::WithdrawnStartStop { .. })),
        "{:#?}",
        state.diagnostics
    );
}

/// `box(.Map) ∧ ⌈{k(X) |-> 1, j(Y) |-> 2}⌉`, which the rule `box(M) => done` rewrites: the
/// loop head's constraint simplification is the first work to meet the keys' apartness, and
/// records the stop without raising it. Strict: the state stops there, at depth 0 on `box`,
/// before any step; unpolled, the run stepped to `done` and stopped only at depth 1, where the
/// leaf's externalisation met the stop again. Default: the run takes the reading and steps.
#[test]
fn a_strict_execution_stops_where_its_loop_heads_constraint_simplification_stopped() {
    let definition = load();
    let run = |reading_mode| {
        execute(
            &definition,
            Pattern {
                term: term(&definition, r#"box{}(cUnit{}())"#),
                constraints: vec![Predicate::Ceil(term(
                    &definition,
                    r#"cConcat{}(cItem{}(k{}(X:SortInt{}), \dv{SortInt{}}("1")), cItem{}(j{}(Y:SortInt{}), \dv{SortInt{}}("2")))"#,
                ))],
            },
            ExecutionOptions {
                reading_mode,
                assume_initial_defined: true,
                ..ExecutionOptions::default()
            },
        )
    };

    let raises = || crate::rewrite::PHASE_RAISES.get();
    let before = raises();
    let strict = run(ReadingMode::Strict);
    // The loop head's phase raised the stop (`execute::raise_stopped`), not the start's facts
    // decision or the leaf's externalisation, which poll their own.
    assert_eq!(raises(), before + 1);
    let [leaf] = strict.leaves.as_slice() else {
        panic!("one leaf: {:#?}", strict.leaves);
    };
    let HaltReason::Simplification(error) = &leaf.halt_reason else {
        panic!("strict: the start stops, {:#?}", leaf.halt_reason);
    };
    assert_eq!(
        open_at(error),
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING),
        "{error:?}"
    );
    assert_eq!(leaf.depth, 0, "{leaf:#?}");
    assert_eq!(
        leaf.pattern.term,
        term(&definition, r#"box{}(cUnit{}())"#),
        "{leaf:#?}"
    );

    let default = run(ReadingMode::Default);
    let [leaf] = default.leaves.as_slice() else {
        panic!("one leaf: {:#?}", default.leaves);
    };
    assert_eq!(leaf.depth, 1, "default: the step is taken, {leaf:#?}");
    assert_eq!(leaf.pattern.term, term(&definition, r#"done{}()"#));
    assert!(
        leaf.readings().contains(&CONSTRUCTORS_UNLESS_EQUATED),
        "{:?}",
        leaf.readings()
    );
}
