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
//!
//! The map is the library's Map, its element at `(KItem, KItem)` (kk:t405-hook-attribute
//! [ruling.kore] (2)), whose concatenation K's text states (kk:t36-map-concat): its definedness
//! is its keys' apartness and nothing else, which these tests are about. At a `MAP.Map` sort of
//! the text's own the concatenation is the reading `hook-carries` of hook-at-declared-sort
//! (kk:t207-hook-result-sort (7)) before any key is compared
//! ([`a_strict_execution_carries_the_start_of_a_map_of_the_texts_own_sort`]).

use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

use crate::{
    definition::BackendDefinition,
    diagnostic::BackendDiagnostic,
    open_point::{CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, OpenPoints, ReadingMode},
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
    sort SortKItem{} []
    hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
    symbol inj{From, To}(From) : To [sortInjection{}()]
    axiom{R} \exists{R}(Y:SortKItem{}, \equals{SortKItem{}, R}(Y:SortKItem{}, inj{SortInt{}, SortKItem{}}(X:SortInt{})))
        [subsort{SortInt{}, SortKItem{}}()]
    hooked-sort SortC{} [hook{}("MAP.Map"), unit{}(cUnit{}()), element{}(cItem{}()), concat{}(cConcat{}())]
    hooked-symbol cUnit{}() : SortC{} [function{}(), total{}(), hook{}("MAP.unit")]
    hooked-symbol cItem{}(SortKItem{}, SortKItem{}) : SortC{} [function{}(), total{}(), hook{}("MAP.element")]
    hooked-symbol cConcat{}(SortC{}, SortC{}) : SortC{}
        [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}(), unit{}(cUnit{}())]
    symbol k{}(SortInt{}) : SortKItem{} [constructor{}(), functional{}(), injective{}()]
    symbol j{}(SortInt{}) : SortKItem{} [constructor{}(), functional{}(), injective{}()]
    symbol wrap{}(SortC{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
    symbol box{}(SortC{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
    symbol done{}() : SortS{} [constructor{}(), functional{}()]
    hooked-symbol plus{}(SortInt{}, SortInt{}) : SortInt{}
        [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
    sort SortP{} []
    symbol f{}() : SortP{} [function{}(), functional{}()]
    symbol p{}(SortP{}) : SortKItem{} [constructor{}(), functional{}(), injective{}()]
    symbol hold{}(SortKItem{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
    symbol drop{}(SortKItem{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
    axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(\top{SortS{}}(), box{}(M:SortC{})),
        done{}()
    ) []
    axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(\top{SortS{}}(), drop{}(K:SortKItem{})),
        done{}()
    ) []
endmodule []
"#;

/// `wrap({k(X) |-> 1, j(Y) |-> 2})`: the map is defined exactly where its keys differ, which
/// the clash of `k` and `j`, equated with a variable ([`load`]), decides only under
/// `constructors-unless-equated`.
const START: &str = r#"wrap{}(cConcat{}(cItem{}(k{}(X:SortInt{}), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))), cItem{}(j{}(Y:SortInt{}), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2")))))"#;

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

/// The start of [`a_strict_execution_stops_where_its_starts_definedness_stopped`] with its map at
/// a `MAP.Map` sort of the text's own (its element at `(KItem, Int)`, no F1 written): the map's
/// value is its element symbol's and its concatenation's, which K's text does not state there
/// (kk:t207-hook-result-sort (7)), so its definedness is the reading `hook-carries` of
/// hook-at-declared-sort before any key is compared. Strict takes no reading: the start's
/// definedness stays one opaque `\ceil` of the map, and no rule applies to `wrap(..)`, so the
/// run ends stuck where the start is defined (a8 Q62/Q69, e1 2026-12-04); nothing the run
/// answers needs the decision, so nothing stops. The leaf states that condition as its
/// constraint (a8 Q-C3): "stuck" with no constraint would read as unconditional, so the
/// undecided `\ceil` is carried explicitly, though the leaf's term entails it. Default takes
/// `hook-carries`, under which the keys' apartness is then read as over the library's map,
/// records both readings, and its leaf carries no `\ceil`, the start's definedness being
/// decided.
#[test]
fn a_strict_execution_carries_the_start_of_a_map_of_the_texts_own_sort() {
    let definition = {
        let text = DEFINITION.replace(
            "hooked-symbol cItem{}(SortKItem{}, SortKItem{})",
            "hooked-symbol cItem{}(SortKItem{}, SortInt{})",
        );
        let syntax = parse_definition(&text).expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN")
            .expect("the definition internalizes")
            .with_constructors_equated_with_variable(&["k", "j"])
    };
    let map = term(
        &definition,
        r#"cConcat{}(cItem{}(k{}(X:SortInt{}), \dv{SortInt{}}("1")), cItem{}(j{}(Y:SortInt{}), \dv{SortInt{}}("2")))"#,
    );
    let crate::term::TermKind::Map {
        definition: collection,
        ..
    } = map.kind()
    else {
        panic!("a map: {map:?}");
    };
    assert!(
        matches!(
            collection.map_kind,
            crate::term::CollectionSortKind::Other { .. }
        ),
        "{:?}",
        collection.map_kind
    );
    let run = |reading_mode| {
        execute(
            &definition,
            Pattern {
                term: term(
                    &definition,
                    r#"wrap{}(cConcat{}(cItem{}(k{}(X:SortInt{}), \dv{SortInt{}}("1")), cItem{}(j{}(Y:SortInt{}), \dv{SortInt{}}("2"))))"#,
                ),
                constraints: Vec::new(),
            },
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
    assert!(
        matches!(leaf.halt_reason, HaltReason::Stuck),
        "strict: {:#?}",
        leaf.halt_reason
    );
    // The leaf keeps the start's term, the map in it, and is stuck exactly where the start is
    // defined (`rewrite::initial_definedness`), in every reading. That condition, the
    // undecided `\ceil` of the map, is its one constraint (a8 Q-C3).
    assert_eq!(
        leaf.pattern.term,
        term(
            &definition,
            r#"wrap{}(cConcat{}(cItem{}(k{}(X:SortInt{}), \dv{SortInt{}}("1")), cItem{}(j{}(Y:SortInt{}), \dv{SortInt{}}("2"))))"#,
        ),
        "strict: {leaf:#?}"
    );
    assert_eq!(
        leaf.pattern.constraints,
        vec![Predicate::Ceil(map.clone())],
        "strict: {leaf:#?}"
    );
    assert_eq!(leaf.readings(), Vec::new(), "strict");

    let default = run(ReadingMode::Default);
    let [leaf] = default.leaves.as_slice() else {
        panic!("one leaf: {:#?}", default.leaves);
    };
    assert!(
        matches!(leaf.halt_reason, HaltReason::Stuck),
        "default: {:#?}",
        leaf.halt_reason
    );
    let readings = leaf.readings();
    assert!(
        readings.contains(&crate::open_point::parameter_reading!(
            OpenPoint::HOOK_AT_DECLARED_SORT,
            crate::open_point::HOOK_CARRIES
        )) && readings.contains(&CONSTRUCTORS_UNLESS_EQUATED),
        "{readings:?}"
    );
    // Decided under `hook-carries`: no opaque `\ceil` is left to carry.
    assert!(
        !leaf
            .pattern
            .constraints
            .iter()
            .any(|constraint| matches!(constraint, Predicate::Ceil(_))),
        "default: {:#?}",
        leaf.pattern.constraints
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
                points: OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()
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
                r#"box{}(cConcat{}(cItem{}(k{}(X:SortInt{}), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))), cItem{}(j{}(Y:SortInt{}), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2")))))"#,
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
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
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
                    r#"cConcat{}(cItem{}(k{}(X:SortInt{}), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))), cItem{}(j{}(Y:SortInt{}), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2"))))"#,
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

/// The contrast of the tests above over [`load`], the cause of their stops (held, or withdrawn
/// at the end where the search's final is the start): over [`DEFINITION`] as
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
        let [final_] = searched.states.as_slice() else {
            panic!("{reading_mode:?}: one final, {:#?}", searched.states);
        };
        assert_eq!(searched.readings, Vec::new(), "{reading_mode:?}");
        // No stop was held and withdrawn either: what tells this final apart from the
        // withdrawal over [`load`]
        // (`a_strict_search_withdraws_its_start_stop_where_its_final_is_the_start`).
        assert!(
            !final_.diagnostics.iter().any(|diagnostic| matches!(
                diagnostic,
                BackendDiagnostic::WithdrawnStartStop { .. }
            )),
            "{reading_mode:?}: {:#?}",
            final_.diagnostics
        );

        let stepped = execute(
            &definition,
            Pattern {
                term: term(&definition, r#"box{}(cUnit{}())"#),
                constraints: vec![Predicate::Ceil(term(
                    &definition,
                    r#"cConcat{}(cItem{}(k{}(X:SortInt{}), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))), cItem{}(j{}(Y:SortInt{}), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2"))))"#,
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

/// The keys' apartness of `{k(X) |-> 1, j(Y) |-> 2}`, held only in the constraint `⌈..⌉`.
fn keys_apart_constraint(definition: &BackendDefinition) -> Predicate {
    Predicate::Ceil(term(
        definition,
        r#"cConcat{}(cItem{}(k{}(X:SortInt{}), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))), cItem{}(j{}(Y:SortInt{}), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2"))))"#,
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
/// `wrap({k(Z) |-> 3}) ∧ ⌈{k(X) |-> 1, j(Y) |-> 2}⌉`, whose term phase leaves the term as
/// written, but whose constraints' phase meets the keys' apartness and does not leave the
/// constraint as written: it drops it. A normalization that rewrote the start is not known to
/// rest on nothing the stop decided (which rewrite rests on the point is not recorded), so the
/// stop stands and the strict search lists the start as stopped at the point at depth 0, with
/// the constraint gone from the entry's state (the cause), naming no withdrawal. (STOPPOLL-5
/// wrote this case as a withdrawal; traced in STOPPOLL-6, the constraints' phase gives no
/// constraint back, so the guard rightly fails. The withdrawal itself is pinned through the
/// start's externalisation by
/// [`a_strict_search_withdraws_its_raised_start_stop_where_its_final_is_the_start`].)
#[test]
fn a_strict_search_keeps_its_normalizations_stop_where_the_constraints_phase_dropped_the_constraint()
 {
    let definition = load();
    let start = Pattern {
        term: term(
            &definition,
            r#"wrap{}(cItem{}(k{}(Z:SortInt{}), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("3"))))"#,
        ),
        constraints: vec![keys_apart_constraint(&definition)],
    };
    let strict = strict_final_search(&definition, start.clone());
    assert!(strict.states.is_empty(), "{:#?}", strict.states);
    let [IncompleteSearch::Simplification { error, state }] = strict.incomplete.as_slice() else {
        panic!("strict: the start stops, {:#?}", strict.incomplete);
    };
    assert_eq!(
        open_at(error),
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
        "{error:?}"
    );
    assert_eq!(state.depth, 0, "{state:#?}");
    assert_eq!(state.pattern.term, start.term, "{state:#?}");
    assert!(
        !state.pattern.constraints.contains(&start.constraints[0]),
        "{state:#?}"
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

/// Beside
/// [`a_strict_search_keeps_its_normalizations_stop_where_the_constraints_phase_dropped_the_constraint`]:
/// the value `3` written `plus(1, 2)`, which the term phase rewrites too. Which rewrite of a
/// normalization rests on the point is not recorded, so a normalization that rewrote the start
/// is not known to rest on nothing the stop decided: the stop stands, and the strict search
/// lists the start as stopped at the point at depth 0, naming no withdrawal.
#[test]
fn a_strict_search_keeps_its_normalizations_stop_where_the_normalization_rewrote_the_start() {
    let definition = load();
    let start = Pattern {
        term: term(
            &definition,
            r#"wrap{}(cItem{}(k{}(Z:SortInt{}), inj{SortInt{}, SortKItem{}}(plus{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2")))))"#,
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
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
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
                points: OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into()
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
        Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into()),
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
///
/// Ignored (STOPPOLL-6): the load refuses the fixture. An equation headed by a symbol declared
/// `constructor{}()` fails verification ("Expected function symbol, but found constructor
/// symbol"), in the binder form and with `anywhere{}()` on the symbol and the axiom alike, so
/// this definition has no equated constructor `k` to search over. It needs a fixture whose load
/// marks a constructor equated by another route.
#[test]
#[ignore = "fixture: the load refuses an equation headed by a constructor (STOPPOLL-6)"]
fn a_strict_pattern_search_keeps_the_way_decided_apart_from_a_stop() {
    let definition = {
        let text = DEFINITION.replace(
            "endmodule []",
            r#"
    hooked-sort SortD{} [hook{}("MAP.Map"), unit{}(dUnit{}()), element{}(dItem{}()), concat{}(dConcat{}())]
    hooked-symbol dUnit{}() : SortD{} [function{}(), total{}(), hook{}("MAP.unit")]
    hooked-symbol dItem{}(SortInt{}, SortKItem{}) : SortD{} [function{}(), total{}(), hook{}("MAP.element")]
    hooked-symbol dConcat{}(SortD{}, SortD{}) : SortD{}
        [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}(), unit{}(dUnit{}())]
    symbol held{}(SortD{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
    axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, \dv{SortInt{}}("0")), \top{R}())), \equals{SortKItem{}, R}(k{}(X0:SortInt{}), \and{SortKItem{}}(j{}(\dv{SortInt{}}("0")), \top{SortKItem{}}()))) [anywhere{}()]
endmodule []"#,
        )
        .replace(
            "symbol k{}(SortInt{}) : SortKItem{} [constructor{}(), functional{}(), injective{}()]",
            "symbol k{}(SortInt{}) : SortKItem{} [constructor{}(), functional{}(), injective{}(), anywhere{}()]",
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
            r#"held{}(dConcat{}(dItem{}(I:SortInt{}, V:SortKItem{}), R:SortD{}))"#,
        ),
        constraints: vec![Predicate::Equals(
            term(&definition, "V:SortKItem{}"),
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
        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
        "{error:?}"
    );
}

/// a8's T400-SMT (7) at a strict consumer of "not refuted" (`rewrite::solver_refutation`, which
/// a step's refutations, an application's emptiness and a proof's emptiness ask).
/// `¬(p(c) = true) ∧ ¬(p(c) = false)` is refuted only by reading both occurrences of the
/// constructor term `c()` as one element (kk:t400-ctor-functional, `one-value`): a strict query
/// stops at `constructor-term-value-count` and the solver answers `Unknown`. The consumer is
/// undecided at that point, named, not by a bare solver `Unknown`. Contrast: over `f()`, a
/// function's application of at most one value, the query is refuted, asking nothing. Default:
/// the run reads `one-value` and the query is refuted.
#[cfg(feature = "z3")]
#[test]
fn a_strict_refutation_left_unknown_at_an_unread_value_count_is_undecided_at_that_point() {
    use crate::open_point::{ONE_VALUE, ReadingScope};
    use crate::rewrite::{Refutation, UndecidedCause, solver_refutation};
    let definition = BackendDefinition::internalize(
        &parse_definition(
            r#"[]
        module MAIN
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            sort SortS{} []
            symbol c{}() : SortS{} [constructor{}()]
            symbol f{}() : SortS{} [function{}(), total{}()]
            symbol p{}(SortS{}) : SortBool{} [function{}(), total{}()]
        endmodule []"#,
        )
        .expect("the definition parses"),
        "MAIN",
    )
    .expect("the definition internalizes");
    let solver = crate::smt::Z3Solver::new(&definition).expect("the solver starts");
    let neither = |operand: &str| -> Vec<Predicate> {
        let applied = term(&definition, &format!("p{{}}({operand})"));
        ["true", "false"]
            .into_iter()
            .map(|value| {
                Predicate::Not(std::sync::Arc::new(Predicate::Equals(
                    term(&definition, &format!(r#"\dv{{SortBool{{}}}}("{value}")"#)),
                    applied.clone(),
                )))
            })
            .collect()
    };

    {
        let _strict = ReadingScope::enter(ReadingMode::Strict);
        let refutation = solver_refutation(&solver, &neither("c{}()"));
        assert!(
            matches!(
                &refutation,
                Ok(Refutation::Undecided(UndecidedCause::Point(point)))
                    if *point == OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT
            ),
            "{refutation:?}"
        );
    }
    {
        let strict = ReadingScope::enter(ReadingMode::Strict);
        let refutation = solver_refutation(&solver, &neither("f{}()"));
        assert!(
            matches!(refutation, Ok(Refutation::Refuted)),
            "{refutation:?}"
        );
        assert_eq!(strict.opened(), None);
    }
    {
        let default = ReadingScope::enter(ReadingMode::Default);
        let refutation = solver_refutation(&solver, &neither("c{}()"));
        assert!(
            matches!(refutation, Ok(Refutation::Refuted)),
            "{refutation:?}"
        );
        assert_eq!(default.readings(), [ONE_VALUE]);
    }
}

/// The native control c5305 (PAIRPROBE): r is `check(p(one, a)) => fin`, the start
/// `check(p(one, b))`, `p` the least member of a family closed under meets, `a` apart from `b`.
/// The step leaves `fin` conditioned on `check(p(one, a)) = check(p(one, b))`, which only
/// kk:t407-overload-uncovered's `overload-equal` refutes (T407SELF: `p(one, a)` and `p(one, b)`
/// share no element), and the start as a remainder conditioned on the negation. The test of
/// whether a state's constraints are false ends the state's normalization and runs in a phase
/// of it (`search::constraints_false`); before PHASEFACT it ran outside every phase of the run, a
/// stray note (`path_facts::report_stray`). Now the reading it takes is on each final's own path,
/// not only on the run record.
///
/// Pinned as measured (2026-12-05): a default search ends in both conditioned finals, `fin` and
/// the start, each carrying `overload-equal`. Sound, imprecise: under the reading `fin`'s
/// condition is false and the start's holds, the end's one final `check(p(one, b))`; deciding
/// the written condition under a reading the run took is queued separately. A strict search
/// stops at the point, with no final and no reading.
#[cfg(feature = "z3")]
#[test]
fn a_successor_refuted_on_a_reading_leaves_the_reading_on_the_final_path() {
    use crate::{open_point::ParameterReading, search::search_graph_with_solver};
    const CONTROL: &str = include_str!(
        "../../../../krs/semantics/kore/native/controls/c5305-pairprobe-member-self-rule-lhs-apart-arg/c5305-pairprobe-member-self-rule-lhs-apart-arg.kore"
    );
    let syntax = parse_definition(CONTROL).expect("the control parses");
    let definition =
        BackendDefinition::internalize(&syntax, "C5305-PAIRPROBE-MEMBER-SELF-RULE-LHS-APART-ARG")
            .expect("the control loads");
    let start = Pattern {
        term: term(&definition, "check{}(p{}(one{}(), b{}()))"),
        constraints: Vec::new(),
    };
    let solver = crate::smt::Z3Solver::new(&definition).expect("the solver starts");
    let run = |reading_mode| {
        search_graph_with_solver(
            &definition,
            start.clone(),
            SearchOptions {
                search_type: SearchType::Final,
                reading_mode,
                ..SearchOptions::default()
            },
            &solver,
        )
    };
    let overload_equal =
        ParameterReading::at(OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS, "overload-equal");
    let default = run(ReadingMode::Default);
    assert!(default.incomplete.is_empty(), "{:#?}", default.incomplete);
    let [fin, start_final] = default.states.as_slice() else {
        panic!("default: two conditioned finals, {:#?}", default.states);
    };
    assert_eq!(start_final.pattern.term, start.term, "{start_final:#?}");
    assert_eq!(start_final.pattern.constraints.len(), 1, "{start_final:#?}");
    assert_ne!(fin.pattern.term, start.term, "{fin:#?}");
    assert_eq!(fin.pattern.constraints.len(), 1, "{fin:#?}");
    for final_ in [fin, start_final] {
        assert!(
            final_.readings().contains(&overload_equal),
            "{:?}",
            final_.readings()
        );
    }
    assert!(
        default.readings.contains(&overload_equal),
        "{:?}",
        default.readings
    );
    let strict = run(ReadingMode::Strict);
    assert!(strict.states.is_empty(), "{:#?}", strict.states);
    assert!(!strict.incomplete.is_empty());
    assert!(strict.readings.is_empty(), "{:?}", strict.readings);
}
