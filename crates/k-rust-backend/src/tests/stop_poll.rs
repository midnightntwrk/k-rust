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
    open_point::{CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ReadingMode},
    rewrite::{ExecutionOptions, HaltReason, Pattern, execute},
    search::{IncompleteSearch, SearchOptions, SearchType, search_graph},
    simplify::SimplificationError,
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
endmodule []
"#;

/// `wrap({k(X) |-> 1, j(Y) |-> 2})`: the map is defined exactly where its keys differ, which
/// the clash of `k` and `j` decides only under `constructors-unless-equated`.
const START: &str = r#"wrap{}(cConcat{}(cItem{}(k{}(X:SortInt{}), \dv{SortInt{}}("1")), cItem{}(j{}(Y:SortInt{}), \dv{SortInt{}}("2"))))"#;

fn load() -> BackendDefinition {
    let syntax = parse_definition(DEFINITION).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
}

fn start(definition: &BackendDefinition) -> Pattern {
    Pattern {
        term: definition
            .internalize_term(&parse_pattern(START).expect("the start parses"), &[])
            .expect("the start internalizes"),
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

/// The same start, searched: a strict search lists it as stopped at the point before any step,
/// a default one reaches it as a final result with the reading on its path.
#[test]
fn a_strict_search_stops_where_its_starts_definedness_stopped() {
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
    assert!(strict.states.is_empty(), "{:#?}", strict.states);
    let [IncompleteSearch::Simplification { error, .. }] = strict.incomplete.as_slice() else {
        panic!("strict: the start stops, {:#?}", strict.incomplete);
    };
    assert_eq!(
        open_at(error),
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING),
        "{error:?}"
    );

    let default = run(ReadingMode::Default);
    assert!(default.incomplete.is_empty(), "{:#?}", default.incomplete);
    assert_eq!(default.states.len(), 1, "{:#?}", default.states);
    assert!(
        default.readings.contains(&CONSTRUCTORS_UNLESS_EQUATED),
        "{:?}",
        default.readings
    );
}
