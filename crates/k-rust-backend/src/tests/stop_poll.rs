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
    search::{IncompleteSearch, SearchOptions, SearchType, search_graph, search_pattern},
    simplify::SimplificationError,
    substitution::substitute,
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
    hooked-symbol plus{}(SortInt{}, SortInt{}) : SortInt{}
        [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
    sort SortP{} []
    symbol f{}() : SortP{} [function{}(), functional{}()]
    symbol p{}(SortP{}) : SortKey{} [constructor{}(), functional{}(), injective{}()]
    symbol hold{}(SortKey{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
    symbol drop{}(SortKey{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
    axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(\top{SortS{}}(), box{}(M:SortC{})),
        done{}()
    ) []
    axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(\top{SortS{}}(), drop{}(K:SortKey{})),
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

/// The keys' apartness of `{k(X) |-> 1, j(Y) |-> 2}`, held only in the constraint `⌈..⌉`.
fn keys_apart_constraint(definition: &BackendDefinition) -> Predicate {
    Predicate::Ceil(term(
        definition,
        r#"cConcat{}(cItem{}(k{}(X:SortInt{}), \dv{SortInt{}}("1")), cItem{}(j{}(Y:SortInt{}), \dv{SortInt{}}("2")))"#,
    ))
}

fn strict_final_search(
    definition: &BackendDefinition,
    start: Pattern,
) -> crate::search::SearchResult {
    search_graph(
        definition,
        start,
        SearchOptions {
            search_type: SearchType::Final,
            reading_mode: ReadingMode::Strict,
            ..SearchOptions::default()
        },
    )
}

/// The start's own normalization meets the point (a8, 2026-12-02, STOPPOLL-5 item 6 (1)):
/// `wrap({k(Z) |-> 3}) ∧ ⌈{k(X) |-> 1, j(Y) |-> 2}⌉`, whose constraints' phase meets the keys'
/// apartness and leaves the constraint as written, and whose term phase leaves the term as
/// written. The normalization only carried the start, so its result rests on nothing the stop
/// decided; no rule applies to `wrap`, and the one final is the start with its constraint, which
/// denotes nothing wherever the start does. The strict search withdraws the stop and names it on
/// the final's path. (Moved: the loop head's poll stopped the start at depth 0.) The contrast,
/// [`a_strict_search_keeps_its_normalizations_stop_where_the_normalization_rewrote_the_start`],
/// differs only in a term the normalization rewrites.
#[test]
fn a_strict_search_withdraws_its_normalizations_stop_where_the_normalization_carried_the_start() {
    let definition = load();
    let start = Pattern {
        term: term(
            &definition,
            r#"wrap{}(cItem{}(k{}(Z:SortInt{}), \dv{SortInt{}}("3")))"#,
        ),
        constraints: vec![keys_apart_constraint(&definition)],
    };
    let strict = strict_final_search(&definition, start.clone());
    assert!(strict.incomplete.is_empty(), "{:#?}", strict.incomplete);
    let [final_] = strict.states.as_slice() else {
        panic!("strict: one final, {:#?}", strict.states);
    };
    assert_eq!(final_.pattern.term, start.term, "{final_:#?}");
    assert!(
        final_.pattern.constraints.contains(&start.constraints[0]),
        "{final_:#?}"
    );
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
}

/// The contrast of
/// [`a_strict_search_withdraws_its_normalizations_stop_where_the_normalization_carried_the_start`]:
/// the value `3` written `plus(1, 2)`, which the term phase rewrites. Which rewrite of a
/// normalization rests on the point is not recorded, so a normalization that rewrote the start
/// is not known to rest on nothing the stop decided: the stop stands, and the strict search
/// lists the start as stopped at the point at depth 0, naming no withdrawal.
#[test]
fn a_strict_search_keeps_its_normalizations_stop_where_the_normalization_rewrote_the_start() {
    let definition = load();
    let start = Pattern {
        term: term(
            &definition,
            r#"wrap{}(cItem{}(k{}(Z:SortInt{}), plus{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2"))))"#,
        ),
        constraints: vec![keys_apart_constraint(&definition)],
    };
    let strict = strict_final_search(&definition, start);
    assert!(strict.states.is_empty(), "{:#?}", strict.states);
    let [IncompleteSearch::Simplification { error, state }] = strict.incomplete.as_slice() else {
        panic!("strict: the start stops, {:#?}", strict.incomplete);
    };
    assert_eq!(
        open_at(error),
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING),
        "{error:?}"
    );
    assert_eq!(state.depth, 0, "{state:#?}");
    assert!(
        !state
            .diagnostics
            .iter()
            .any(|diagnostic| matches!(diagnostic, BackendDiagnostic::WithdrawnStartStop { .. })),
        "{:#?}",
        state.diagnostics
    );
}

/// c425's shape (a8, 2026-12-02, STOPPOLL-5 item 6 (2)): `hold(p(f()))`, `f` function and
/// functional with no equation, so the start's definedness `⌈f()⌉` rests on
/// kk:t397-functional-attribute-alone, whose simplification raises the point. The obligation is
/// left unasked by the start's step: no rule applies to `hold`, so the step's choices rest on
/// nothing of `f()`, and the one final is the start's term, which denotes nothing wherever the
/// start does. The strict search withdraws the stop and names it. (Moved: the raised definedness
/// was the start's halt.) The contrast is
/// [`a_strict_search_keeps_its_raised_start_stop_where_a_step_leaves_the_start`].
#[test]
fn a_strict_search_withdraws_its_raised_start_stop_where_its_final_is_the_start() {
    let definition = load();
    let start = Pattern {
        term: term(&definition, r#"hold{}(p{}(f{}()))"#),
        constraints: Vec::new(),
    };
    let strict = strict_final_search(&definition, start.clone());
    assert!(strict.incomplete.is_empty(), "{:#?}", strict.incomplete);
    let [final_] = strict.states.as_slice() else {
        panic!("strict: one final, {:#?}", strict.states);
    };
    assert_eq!(final_.pattern.term, start.term, "{final_:#?}");
    assert!(
        final_
            .diagnostics
            .contains(&BackendDiagnostic::WithdrawnStartStop {
                point: OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING
            }),
        "{:#?}",
        final_.diagnostics
    );
    assert!(strict.readings.is_empty(), "{:?}", strict.readings);
}

/// The contrast of [`a_strict_search_withdraws_its_raised_start_stop_where_its_final_is_the_start`]:
/// `drop(p(f()))`, which the rule `drop(K) => done` rewrites. The final `done` denotes a state
/// where the start denotes nothing, so it rests on the point: the stop stands, and the strict
/// search lists the start as stopped at it, naming no withdrawal.
#[test]
fn a_strict_search_keeps_its_raised_start_stop_where_a_step_leaves_the_start() {
    let definition = load();
    let start = Pattern {
        term: term(&definition, r#"drop{}(p{}(f{}()))"#),
        constraints: Vec::new(),
    };
    let strict = strict_final_search(&definition, start);
    assert!(strict.states.is_empty(), "{:#?}", strict.states);
    let [IncompleteSearch::Simplification { error, state }] = strict.incomplete.as_slice() else {
        panic!("strict: the start stops, {:#?}", strict.incomplete);
    };
    assert_eq!(
        open_at(error),
        Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING),
        "{error:?}"
    );
    assert_eq!(state.depth, 0, "{state:#?}");
    assert!(
        !state
            .diagnostics
            .iter()
            .any(|diagnostic| matches!(diagnostic, BackendDiagnostic::WithdrawnStartStop { .. })),
        "{:#?}",
        state.diagnostics
    );
}

/// A search target's ways polled one by one (STOPPOLL-3 item 2), end to end. `k` heads the
/// equation `k(0) = j(0)`, so no reading of kk:t396-ctor-attribute-alone's (4) gives its terms
/// no confusion, and whether `j(Y) = k(X)` fails rests on the point. The start
/// `held({1 |-> k(X), 2 |-> j(Y)})` (keys two Int literals, apart in every reading) has two ways
/// into the target `held({I |-> V} R) ∧ V = k(X)`. At key 1 the condition `k(X) = k(X)` holds of
/// one term, in every reading: a solution. At key 2 only that way's work meets the point. Strict:
/// the first way is a solution and the second an incomplete entry at
/// `open(constructor-attribute-meaning)`; polled as one, the stop dropped both ways.
#[test]
fn a_strict_pattern_search_keeps_the_way_decided_apart_from_a_stop() {
    let definition = {
        let text = DEFINITION.replace(
            "endmodule []",
            r#"
    hooked-sort SortD{} [hook{}("MAP.Map"), unit{}(dUnit{}()), element{}(dItem{}()), concat{}(dConcat{}())]
    hooked-symbol dUnit{}() : SortD{} [function{}(), total{}(), hook{}("MAP.unit")]
    hooked-symbol dItem{}(SortInt{}, SortKey{}) : SortD{} [function{}(), total{}(), hook{}("MAP.element")]
    hooked-symbol dConcat{}(SortD{}, SortD{}) : SortD{}
        [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}(), unit{}(dUnit{}())]
    symbol held{}(SortD{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
    axiom{R} \implies{R}(\top{R}(), \equals{SortKey{}, R}(k{}(\dv{SortInt{}}("0")), \and{SortKey{}}(j{}(\dv{SortInt{}}("0")), \top{SortKey{}}()))) []
endmodule []"#,
        );
        let syntax = parse_definition(&text).expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
    };
    let start = Pattern {
        term: term(
            &definition,
            r#"held{}(dConcat{}(dItem{}(\dv{SortInt{}}("1"), k{}(X:SortInt{})), dItem{}(\dv{SortInt{}}("2"), j{}(Y:SortInt{}))))"#,
        ),
        constraints: Vec::new(),
    };
    let target = Pattern {
        term: term(
            &definition,
            r#"held{}(dConcat{}(dItem{}(I:SortInt{}, V:SortKey{}), R:SortD{}))"#,
        ),
        constraints: vec![Predicate::Equals(
            term(&definition, "V:SortKey{}"),
            term(&definition, "k{}(X:SortInt{})"),
        )],
    };
    let strict = search_pattern(
        &definition,
        start,
        &target,
        SearchOptions {
            search_type: SearchType::Final,
            reading_mode: ReadingMode::Strict,
            ..SearchOptions::default()
        },
    );
    let [found] = strict.matches.as_slice() else {
        panic!(
            "strict: one solution, {:#?} {:#?}",
            strict.matches, strict.incomplete
        );
    };
    assert_eq!(
        substitute(&term(&definition, "I:SortInt{}"), &found.substitution),
        term(&definition, r#"\dv{SortInt{}}("1")"#),
        "{found:#?}"
    );
    let [IncompleteSearch::Simplification { error, .. }] = strict.incomplete.as_slice() else {
        panic!(
            "strict: the other way stops, {:#?} {:#?}",
            strict.matches, strict.incomplete
        );
    };
    assert_eq!(
        open_at(error),
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING),
        "{error:?}"
    );
}
