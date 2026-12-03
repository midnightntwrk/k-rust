//! A stop a run's scope records where the work reads it as an undecided outcome and raises
//! nothing is polled at the phase that recorded it (`open_point::polled`), so a strict run
//! states no end from work whose outcome may differ between the parameter's readings: it stops
//! there, at `open(<parameter>)`. A default-mode run takes the reading, records it, and goes on.
//!
//! The probe: a start holding a map whose two keys `k(X)` and `j(Y)` are apart only by the
//! clash of two constructors a written sentence equates with a variable of their sort
//! (`SymbolAttributes::equated_with_variable`), so whether the map is defined rests on
//! kk:t396-ctor-attribute-alone's reading `constructors-unless-equated`
//! (`head::ConstructorGround::AttributeOnly`, `definedness::elements_are_apart_read`). Without
//! it the definedness walk states the keys' disequality, which holds in every reading, and
//! records a stop that it raises nowhere. No text the backend loads writes such a sentence, so
//! the mark is set on the loaded symbol table
//! (`BackendDefinition::with_constructors_equated_with_variable`; ruling a8 2026-12-02 keeps
//! the path, reachable once the constructor-headed equation loader is complete). Over the text
//! as loaded, `k` and `j` are free constructors no sentence equates, apart in every reading
//! (t396 (4)): nothing stops and nothing is read
//! ([`a_clash_of_free_constructors_stops_nothing_and_reads_nothing`]).

use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

use crate::{
    definition::BackendDefinition,
    open_point::{CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, OpenPoints, ReadingMode},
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
/// the clash of `k` and `j`, equated with a variable ([`load`]), decides only under
/// `constructors-unless-equated`.
const START: &str = r#"wrap{}(cConcat{}(cItem{}(k{}(X:SortInt{}), \dv{SortInt{}}("1")), cItem{}(j{}(Y:SortInt{}), \dv{SortInt{}}("2"))))"#;

/// [`DEFINITION`] as the backend loads it: `k` and `j` free constructors (t396 (4)).
fn load_free() -> BackendDefinition {
    let syntax = parse_definition(DEFINITION).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
}

/// [`DEFINITION`] with `k` and `j` equated with a variable of their sort, so that their clash
/// rests on `constructors-unless-equated` alone.
fn load() -> BackendDefinition {
    let definition = load_free().with_constructors_equated_with_variable(&["k", "j"]);
    let start = start(&definition);
    let crate::term::TermKind::Application { arguments, .. } = start.term.kind() else {
        panic!("wrap(..): {:?}", start.term);
    };
    let crate::term::TermKind::Map { entries, .. } = arguments[0].kind() else {
        panic!("a map: {:?}", arguments[0]);
    };
    let keys = entries.iter().map(|(key, _)| key).collect::<Vec<_>>();
    let [k, j] = keys.as_slice() else {
        panic!("two keys: {keys:?}");
    };
    assert_eq!(
        crate::term::head::ConstructorGround::of_differing_roots(k, j),
        Some(crate::term::head::ConstructorGround::AttributeOnly),
        "the keys' clash rests on the attribute alone"
    );
    definition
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

fn open_at(error: &SimplificationError) -> Option<OpenPoints> {
    match error {
        SimplificationError::OpenPoint { points, .. } => Some(*points),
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
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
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
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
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
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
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

/// The contrast of the three tests above, the cause of their stops: over [`DEFINITION`] as
/// loaded, `k` and `j` are free constructors no sentence equates, whose clash holds in every
/// reading of kk:t396-ctor-attribute-alone (t396 (4)). The start's definedness and the loop
/// head's constraint are decided reading nothing: in either mode the execution ends stuck on
/// the start, the search reaches it as a final state, and the loop head steps to `done`, with
/// no stop and no reading of kk:t396; only the end's count is asked there (T400-END).
#[test]
fn a_clash_of_free_constructors_stops_nothing_and_reads_nothing() {
    let definition = load_free();
    for reading_mode in [ReadingMode::Strict, ReadingMode::Default] {
        let executed = execute(
            &definition,
            start(&definition),
            ExecutionOptions {
                reading_mode,
                assume_initial_defined: false,
                ..ExecutionOptions::default()
            },
        );
        let [leaf] = executed.leaves.as_slice() else {
            panic!("{reading_mode:?}: one leaf: {:#?}", executed.leaves);
        };
        assert!(
            matches!(leaf.halt_reason, HaltReason::Stuck),
            "{reading_mode:?}: {:#?}",
            leaf.halt_reason
        );
        assert_eq!(leaf.readings(), Vec::new(), "{reading_mode:?}");

        let searched = search_graph(
            &definition,
            start(&definition),
            SearchOptions {
                search_type: SearchType::Final,
                reading_mode,
                ..SearchOptions::default()
            },
        );
        assert!(searched.incomplete.is_empty(), "{:#?}", searched.incomplete);
        assert_eq!(searched.states.len(), 1, "{:#?}", searched.states);
        assert_eq!(searched.readings, Vec::new(), "{reading_mode:?}");

        let stepped = execute(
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
        );
        let [leaf] = stepped.leaves.as_slice() else {
            panic!("{reading_mode:?}: one leaf: {:#?}", stepped.leaves);
        };
        assert_eq!(leaf.depth, 1, "{reading_mode:?}: {leaf:#?}");
        assert_eq!(leaf.pattern.term, term(&definition, r#"done{}()"#));
        // The step itself reads nothing of kk:t396. Its end `done()`, a constructor the rule
        // writes and declares `functional{}()` with no one-value sentence, owes its count
        // (T400-END, ruling a8 2026-12-02): a default run records the pair {t400 `one-value`,
        // t397 `functional-axiom`} there, and a strict run ends open at both points together.
        let open = match &leaf.halt_reason {
            HaltReason::Indeterminate(crate::rewrite::IndeterminateReason::OpenPoint {
                points,
                ..
            }) => Some(*points),
            _ => None,
        };
        if reading_mode == ReadingMode::Strict {
            assert_eq!(leaf.readings(), Vec::new(), "{reading_mode:?}");
            assert_eq!(
                open,
                OpenPoints::of([
                    OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT,
                    OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING,
                ]),
                "{:#?}",
                leaf.halt_reason
            );
        } else {
            assert_eq!(
                leaf.readings(),
                vec![
                    crate::open_point::ONE_VALUE,
                    crate::open_point::FUNCTIONAL_AXIOM
                ],
                "{reading_mode:?}"
            );
            assert_eq!(open, None, "{:#?}", leaf.halt_reason);
        }
    }
}
