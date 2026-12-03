//! Rewrite axioms whose marks state several numbers (kk:t410-two-priority-attributes,
//! kk:t424-rewrite-owise-beside-another-priority): a step from a sort where the order of the
//! rewrite axioms differs between the numbers answers the parameter's open point in strict mode
//! (and with no reading scope open, as a bare step has), steps on the parameter's default or
//! policy pick in default mode and records it on the leaves, and elsewhere the rules run in the
//! one order every number gives (`rule_order`).

use k_rust_backend::definition::{BackendDefinition, DefinitionError};
use k_rust_backend::fresh::FreshCounter;
use k_rust_backend::open_point::{
    NamedReadings, OpenPoint, OpenPoints, ParameterReading, ReadingMode, ReadingScope,
};
use k_rust_backend::rewrite::{
    ExecutionOptions, HaltReason, IndeterminateReason, Pattern, RewriteResult, rewrite_step,
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

/// The texts of t410 and t424 with constructor constants: a => b with `first`, and a => c with
/// `second` where it is given.
fn text(first: &str, second: Option<&str>) -> String {
    text_from("Lbla", first, second)
}

/// [`text`] with the second rule rewriting `source` to c.
fn text_from(source: &str, first: &str, second: Option<&str>) -> String {
    let rule = |from: &str, target: &str, attributes: &str| {
        format!(
            "  axiom{{}} \\rewrites{{SortS{{}}}}(\\and{{SortS{{}}}}(\\top{{SortS{{}}}}(), {from}{{}}()), \\and{{SortS{{}}}}(\\top{{SortS{{}}}}(), {target}{{}}())) [{attributes}]\n"
        )
    };
    let mut text = String::from("[]\nmodule M\n  sort SortS{} []\n");
    for constant in ["Lbla", "Lblb", "Lblc"] {
        text.push_str(&format!(
            "  symbol {constant}{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]\n"
        ));
    }
    text.push_str(&rule("Lbla", "Lblb", first));
    if let Some(second) = second {
        text.push_str(&rule(source, "Lblc", second));
    }
    text.push_str("endmodule []\n");
    text
}

fn load(first: &str, second: Option<&str>) -> Result<BackendDefinition, DefinitionError> {
    BackendDefinition::internalize(&parse_definition(&text(first, second)).unwrap(), "M")
}

/// The step from a: the point it answers, or the one successor it steps to.
fn step(first: &str, second: Option<&str>) -> Result<OpenPoints, String> {
    let definition = load(first, second).expect("the text loads");
    let subject = Pattern {
        term: internal_term(&definition, "Lbla{}()"),
        constraints: Vec::new(),
    };
    match rewrite_step(&definition, &subject, &mut FreshCounter::default()).expect("not stopped") {
        RewriteResult::Indeterminate {
            reason: IndeterminateReason::OpenPoint { points, .. },
            ..
        } => Ok(points),
        RewriteResult::Finished(applied) => Err(format!("{:?}", applied.pattern.term)),
        RewriteResult::Branch { branches, .. } if branches.len() == 1 => {
            Err(format!("{:?}", branches[0].pattern.term))
        }
        other => panic!("unexpected step: {other:#?}"),
    }
}

fn steps_to(first: &str, second: Option<&str>, constant: &str) {
    let definition = load(first, second).expect("the text loads");
    let expected = format!(
        "{:?}",
        internal_term(&definition, &format!("{constant}{{}}()"))
    );
    assert_eq!(step(first, second), Err(expected), "{first} / {second:?}");
}

const FORTY_SIXTY: &str = r#"priority{}("40"), priority{}("60")"#;
const SIXTY_FORTY: &str = r#"priority{}("60"), priority{}("40")"#;
const OWISE_FORTY: &str = r#"owise{}(), priority{}("40")"#;

/// t410's text, in either order of its attributes, is open; t422's control, which states one
/// number twice, steps a to b.
#[test]
fn two_numbers_beside_a_number_between_them_are_an_open_point() {
    assert_eq!(
        step(FORTY_SIXTY, Some("")),
        Ok(OpenPoint::RULE_WITH_TWO_PRIORITIES.into())
    );
    assert_eq!(
        step(SIXTY_FORTY, Some("")),
        Ok(OpenPoint::RULE_WITH_TWO_PRIORITIES.into())
    );
    assert_eq!(
        step(FORTY_SIXTY, Some(r#"priority{}("60")"#)),
        Ok(OpenPoint::RULE_WITH_TWO_PRIORITIES.into())
    );
    steps_to(r#"priority{}("40"), priority{}("040")"#, Some(""), "Lblb");
}

/// The readings a default run records at its depth-bound leaf b, c or a: the constants are
/// written `constructor{}()` and `functional{}()`, so the leaf's claim that each element of its
/// term is a reached state rests on the {t397, t400} pair, `one-value` or `functional-axiom`,
/// either sufficing, and default mode records both (ruling a8, 2026-12-02). They sort before
/// every reading of the priority rows these tests are about.
///
/// Re-recorded (ruling a8 (b), (c)): a depth-bound leaf asks the count its path owes, which these
/// fixtures' leaves did not before.
const PAIR: [(&str, &str); 2] = [
    ("constructor-term-value-count", "one-value"),
    ("functional-attribute-meaning", "functional-axiom"),
];

/// [`PAIR`] followed by `readings`: what a default run's leaf b records whose step took
/// `readings`.
fn counted(readings: &[(&'static str, &'static str)]) -> Vec<(&'static str, &'static str)> {
    PAIR.iter().chain(readings).copied().collect()
}

/// The leaf b of a run from a in `mode` whose step took no reading of a priority row: default
/// mode records [`PAIR`]; a strict run ends at the same depth-bound leaf carrying the open
/// points of the pair together, either reading sufficing (kk:t397's and kk:t400's ends: open on
/// both; re-pinned from the one point `functional-attribute-meaning` when the pair's stop became
/// a set), the user's bound being the stop (ruling a8 (b)), and records nothing.
fn reached(
    b: &str,
    mode: ReadingMode,
) -> (
    String,
    Vec<(&'static str, &'static str)>,
    Option<OpenPoints>,
) {
    match mode {
        ReadingMode::Strict => (
            b.to_owned(),
            vec![],
            OpenPoints::of(
                PAIR.map(|(parameter, _)| OpenPoint::of_listed(parameter).expect("a registry row")),
            ),
        ),
        _ => (b.to_owned(), counted(&[]), None),
    }
}

/// The run from a in `mode`, one step deep: each leaf's term as the internal term prints, its
/// readings as (parameter, reading), and the open point it halted at, if it did, or that its
/// depth-bound leaf carries (`HaltReason::DepthBound::open`).
#[allow(clippy::type_complexity)]
fn run(
    first: &str,
    second: Option<&str>,
    mode: ReadingMode,
) -> Vec<(
    String,
    Vec<(&'static str, &'static str)>,
    Option<OpenPoints>,
)> {
    run_under(first, second, mode, NamedReadings::default())
}

/// [`run`] under the named readings `named` (`ExecutionOptions::named_readings`).
#[allow(clippy::type_complexity)]
fn run_under(
    first: &str,
    second: Option<&str>,
    mode: ReadingMode,
    named: NamedReadings,
) -> Vec<(
    String,
    Vec<(&'static str, &'static str)>,
    Option<OpenPoints>,
)> {
    let definition = load(first, second).expect("the text loads");
    let subject = Pattern {
        term: internal_term(&definition, "Lbla{}()"),
        constraints: Vec::new(),
    };
    let result = k_rust_backend::rewrite::execute_with_solver(
        &definition,
        subject,
        ExecutionOptions {
            max_depth: 1,
            reading_mode: mode,
            named_readings: named,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    );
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
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint { points, .. })
                    | HaltReason::DepthBound {
                        open: Some(IndeterminateReason::OpenPoint { points, .. }),
                    }
                    | HaltReason::Simplification(
                        k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. },
                    ) => Some(*points),
                    _ => None,
                },
            )
        })
        .collect()
}

fn printed(definition_of: (&str, Option<&str>), constant: &str) -> String {
    let definition = load(definition_of.0, definition_of.1).expect("the text loads");
    format!(
        "{:?}",
        internal_term(&definition, &format!("{constant}{{}}()"))
    )
}

/// Strict mode keeps the open answer, with no reading recorded; default mode steps on the
/// parameter's choice (40, `priority-smaller`, before the unstated 50: a to b) and the leaf
/// records the reading. A run that meets no open point records nothing.
#[test]
fn default_mode_steps_on_the_choice_and_records_it_and_strict_mode_answers_open() {
    let b = printed((FORTY_SIXTY, Some("")), "Lblb");
    let a = printed((FORTY_SIXTY, Some("")), "Lbla");
    assert_eq!(
        run(FORTY_SIXTY, Some(""), ReadingMode::Strict),
        [(
            a,
            vec![],
            Some(OpenPoints::from(OpenPoint::RULE_WITH_TWO_PRIORITIES))
        )]
    );
    // The leaf b also records the count's pair ([`PAIR`]), beside the step's reading.
    assert_eq!(
        run(FORTY_SIXTY, Some(""), ReadingMode::Default),
        [(
            b.clone(),
            counted(&[("rule-with-two-priorities", "priority-smaller")]),
            None
        )]
    );
    // Owise beside 40, before the 50: the policy picks the attribute's number, so a steps to b.
    assert_eq!(
        run(
            OWISE_FORTY,
            Some(r#"priority{}("50")"#),
            ReadingMode::Default
        ),
        [(
            b.clone(),
            counted(&[("rule-owise-beside-priority", "priority-attribute")]),
            None
        )]
    );
    // Owise beside 300, beside a 250: the policy picks owise's 200, so a steps to b.
    assert_eq!(
        run(
            r#"owise{}(), priority{}("300")"#,
            Some(r#"priority{}("250")"#),
            ReadingMode::Default
        ),
        [(
            b.clone(),
            counted(&[("rule-owise-beside-priority", "priority-owise")]),
            None
        )]
    );
    // Owise beside 300 and 400, beside a 250: the rank is the least candidate, owise's 200, which
    // composes both parameters' choices, so a steps to b and records both readings; strict mode
    // stops there, taking no reading.
    let both = r#"owise{}(), priority{}("300"), priority{}("400")"#;
    assert_eq!(
        run(both, Some(r#"priority{}("250")"#), ReadingMode::Default),
        [(
            b.clone(),
            counted(&[
                ("rule-owise-beside-priority", "priority-owise"),
                ("rule-with-two-priorities", "priority-smaller")
            ]),
            None
        )]
    );
    assert_eq!(
        run(both, Some(r#"priority{}("250")"#), ReadingMode::Strict)[0].2,
        Some(OpenPoints::from(OpenPoint::RULE_WITH_TWO_PRIORITIES))
    );
    // Where every number gives one order, no step takes a reading of a priority row, in either
    // mode: only the leaf's count is asked ([`reached`]).
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(run(FORTY_SIXTY, None, mode), [reached(&b, mode)]);
    }
}

/// A search records the reading on the states whose path stepped from the open sort, as an
/// execution's leaves do; in strict mode it reaches no successor and takes none.
#[test]
fn a_search_records_the_reading_on_its_states() {
    use k_rust_backend::search::{SearchOptions, SearchType, search_graph};
    let definition = load(FORTY_SIXTY, Some("")).expect("the text loads");
    let search = |mode| {
        search_graph(
            &definition,
            Pattern {
                term: internal_term(&definition, "Lbla{}()"),
                constraints: Vec::new(),
            },
            SearchOptions {
                search_type: SearchType::One,
                reading_mode: mode,
                ..SearchOptions::default()
            },
        )
    };
    let default = search(ReadingMode::Default);
    assert_eq!(default.states.len(), 1, "{default:#?}");
    // The state b, a result, also records the count's pair ([`PAIR`]; re-recorded, ruling a8
    // (c)).
    assert_eq!(
        default.states[0].readings(),
        [
            crate::support::ONE_VALUE,
            crate::support::FUNCTIONAL_AXIOM,
            ParameterReading {
                parameter: "rule-with-two-priorities",
                reading: "priority-smaller",
            }
        ]
    );
    let strict = search(ReadingMode::Strict);
    assert!(strict.states.is_empty(), "{strict:#?}");
}

/// A bare step opens no reading scope, so it takes no reading it would not record; inside a
/// default-mode scope it steps and the scope records the reading.
#[test]
fn a_step_takes_a_reading_only_inside_a_default_mode_scope() {
    let scope = ReadingScope::enter(ReadingMode::Default);
    steps_to(FORTY_SIXTY, Some(""), "Lblb");
    assert_eq!(
        scope.readings(),
        [ParameterReading {
            parameter: "rule-with-two-priorities",
            reading: "priority-smaller",
        }]
    );
    drop(scope);
    let _strict = ReadingScope::enter(ReadingMode::Strict);
    assert_eq!(
        step(FORTY_SIXTY, Some("")),
        Ok(OpenPoint::RULE_WITH_TWO_PRIORITIES.into())
    );
}

/// Where every number gives one order the step runs: the form alone at its sort, or beside a
/// number outside its interval.
#[test]
fn two_numbers_that_give_one_order_run() {
    steps_to(FORTY_SIXTY, None, "Lblb");
    steps_to(FORTY_SIXTY, Some(r#"priority{}("70")"#), "Lblb");
    steps_to(FORTY_SIXTY, Some(r#"priority{}("30")"#), "Lblc");
}

/// t424's text is open; alone, or beside a number below both of its own, it runs.
#[test]
fn owise_beside_a_number_is_an_open_point_where_the_order_differs() {
    assert_eq!(
        step(OWISE_FORTY, Some("")),
        Ok(OpenPoint::RULE_OWISE_BESIDE_PRIORITY.into())
    );
    steps_to(OWISE_FORTY, None, "Lblb");
    steps_to(OWISE_FORTY, Some(r#"priority{}("30")"#), "Lblc");
    steps_to(
        r#"owise{}(), priority{}("200")"#,
        Some(r#"priority{}("40")"#),
        "Lblc",
    );
}

/// Two axioms of two numbers whose candidates order each other load: strict mode answers
/// rule-with-two-priorities, and default mode runs each at its least number (40 before 50: a to
/// b), recording the reading.
#[test]
fn two_axioms_of_two_numbers_that_meet_load_and_run() {
    let second = Some(r#"priority{}("50"), priority{}("70")"#);
    assert_eq!(
        step(FORTY_SIXTY, second),
        Ok(OpenPoint::RULE_WITH_TWO_PRIORITIES.into())
    );
    assert_eq!(
        run(FORTY_SIXTY, second, ReadingMode::Default),
        [(
            printed((FORTY_SIXTY, second), "Lblb"),
            counted(&[("rule-with-two-priorities", "priority-smaller")]),
            None
        )]
    );
}

const PLUS_FIVE: &str = r#"priority{}("+5")"#;

/// priority-not-a-numeral (kk:t409-priority-not-numeral), policy
/// `nonnegative-numeral-else-unstated`: `"+5"` is 5 by the pick `as-integer`, and under the
/// row's other pick, `unstated`, any natural, so its order against the unstated 50 beside it
/// rests on the pick. A strict run stops at a, naming the point and taking no reading (before
/// its first step, since the load's record of the reading covers its own verdicts too,
/// `open_point::unread_load_verdict_reading`; a bare step from the sort stops there as well); a
/// default-mode run steps a to b (5 before 50) and its leaf records `as-integer`.
#[test]
fn a_plus_signed_priority_whose_order_bears_stops_strict_and_records_as_integer() {
    let b = printed((PLUS_FIVE, Some("")), "Lblb");
    let a = printed((PLUS_FIVE, Some("")), "Lbla");
    assert_eq!(
        run(PLUS_FIVE, Some(""), ReadingMode::Strict),
        [(
            a,
            vec![],
            Some(OpenPoints::from(OpenPoint::PRIORITY_NOT_A_NUMERAL))
        )]
    );
    assert_eq!(
        run(PLUS_FIVE, Some(""), ReadingMode::Default),
        [(
            b.clone(),
            counted(&[("priority-not-a-numeral", "as-integer")]),
            None
        )]
    );
    // The load records it too, where some order rests on the pick.
    assert_eq!(
        load(PLUS_FIVE, Some(""))
            .expect("the text loads")
            .load_readings(),
        [ParameterReading {
            parameter: "priority-not-a-numeral",
            reading: "as-integer",
        }]
    );
    // Beside an axiom of the same number, the pick still decides the order (a tie under it).
    assert_eq!(
        step(PLUS_FIVE, Some(r#"priority{}("5")"#)),
        Ok(OpenPoint::PRIORITY_NOT_A_NUMERAL.into())
    );
}

/// Naming the decided reading `kk:t409-priority-not-numeral#as-integer` grants it to a strict
/// run: the load's record of `as-integer` is taken as named, so the run passes the stop before
/// its first step (`open_point::unread_load_verdict_reading`) and the step whose order rests on
/// the pick (`rule_order`'s verdict), steps a to b (5 before 50), and lists the reading. Without
/// it the strict run still stops at a (above); the row's other pick, `unstated`, which krust does
/// not compute, stays refused as a hypothesis krust cannot apply.
#[test]
fn a_strict_run_naming_as_integer_steps_past_its_halts_and_lists_it() {
    let named = NamedReadings::from_ids(&["kk:t409-priority-not-numeral#as-integer"])
        .expect("as-integer is a reading krust takes");
    let b = printed((PLUS_FIVE, Some("")), "Lblb");
    let a = printed((PLUS_FIVE, Some("")), "Lbla");
    // The leaf b's claim also rests on the count of b ([`PAIR`]): a strict run that must reach b
    // as a leaf naming no open point is granted `one-value` too, which it lists; default mode
    // records the pair (re-recorded, ruling a8 (b), (c)).
    let granted = NamedReadings::from_ids(&[
        "kk:t409-priority-not-numeral#as-integer",
        "kk:t400-ctor-functional#one-value",
    ])
    .expect("both are readings krust takes");
    assert_eq!(
        run_under(PLUS_FIVE, Some(""), ReadingMode::Strict, granted),
        [(
            b.clone(),
            vec![
                ("constructor-term-value-count", "one-value"),
                ("priority-not-a-numeral", "as-integer")
            ],
            None
        )]
    );
    assert_eq!(
        run_under(PLUS_FIVE, Some(""), ReadingMode::Default, named.clone()),
        [(
            b.clone(),
            counted(&[("priority-not-a-numeral", "as-integer")]),
            None
        )]
    );
    assert_eq!(
        run(PLUS_FIVE, Some(""), ReadingMode::Strict),
        [(
            a,
            vec![],
            Some(OpenPoints::from(OpenPoint::PRIORITY_NOT_A_NUMERAL))
        )]
    );
    let unstated = NamedReadings::from_ids(&["kk:t409-priority-not-numeral#unstated"])
        .expect_err("krust does not compute unstated");
    assert!(unstated.could_not_apply(), "{unstated}");
}

/// An axiom whose number `as-integer` read alone at its sort is ordered against nothing, so no
/// order rests on its number: it runs in both modes and nothing records the pick, the load
/// included. A numeral of digits only is no point of the row.
#[test]
fn a_plus_signed_priority_alone_or_a_digits_numeral_reads_nothing() {
    let b = printed((PLUS_FIVE, None), "Lblb");
    // No reading of priority-not-a-numeral in either mode; only the leaf's count is asked
    // ([`reached`]).
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(run(PLUS_FIVE, None, mode), [reached(&b, mode)]);
        assert_eq!(
            run(r#"priority{}("5")"#, Some(""), mode),
            [reached(&b, mode)]
        );
    }
    assert!(
        load(PLUS_FIVE, None)
            .expect("the text loads")
            .load_readings()
            .is_empty()
    );
}

/// Valid KORE the backend does not run is refused as unsupported, naming its ticket.
#[test]
fn unranked_numbers_are_unsupported() {
    for (first, second, ticket) in [
        (
            r#"priority{}("9007199254740992")"#,
            None,
            "krust-priority-numbers",
        ),
        (
            "owise{}()",
            Some(r#"priority{}("18446744073709551616")"#),
            "krust-priority-numbers",
        ),
    ] {
        let error = load(first, second).expect_err("refused").to_string();
        assert!(
            error.starts_with("unsupported: ")
                && error.contains(ticket)
                && !error.contains("Invalid"),
            "{first} / {second:?}: {error}"
        );
    }
}

/// priority-not-a-numeral's pick `as-integer` is taken only where a step that orders the axiom
/// records it (ruling a8). No step over a rewrite axiom with sort parameters (outside the order
/// of a sort's rewrite axioms, `rule_order`) nor over a ceil axiom records it, so a `"+5"` there
/// refuses the definition at load, in every mode, as unsupported, naming the row; the same axiom
/// with `"5"` loads.
#[test]
fn a_plus_signed_priority_on_a_sort_parameterized_rewrite_or_a_ceil_axiom_is_refused() {
    // The module of `text` with its constants and no rule, and `axiom` with one sort parameter.
    let with = |axiom: &str| {
        let mut text = String::from("[]\nmodule M\n  sort SortS{} []\n");
        for constant in ["Lbla", "Lblb", "Lblc"] {
            text.push_str(&format!(
                "  symbol {constant}{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]\n"
            ));
        }
        text.push_str(&format!("  axiom{{R}} {axiom}\nendmodule []\n"));
        BackendDefinition::internalize(&parse_definition(&text).unwrap(), "M")
    };
    let parameterized = |priority: &str| {
        with(&format!(
            "\\rewrites{{SortS{{}}}}(\\and{{SortS{{}}}}(\\top{{SortS{{}}}}(), Lblb{{}}()), \\and{{SortS{{}}}}(\\top{{SortS{{}}}}(), Lblc{{}}())) [priority{{}}(\"{priority}\")]"
        ))
    };
    let ceil = |priority: &str| {
        with(&format!(
            "\\implies{{R}}(\\top{{R}}(), \\equals{{SortS{{}}, R}}(\\ceil{{SortS{{}}, SortS{{}}}}(Lblb{{}}()), \\top{{SortS{{}}}}())) [priority{{}}(\"{priority}\")]"
        ))
    };
    for (place, refused) in [
        ("sort parameters", parameterized("+5")),
        ("ceil", ceil("+5")),
    ] {
        let error = refused.expect_err(place).to_string();
        assert!(
            error.contains("unsupported: ")
                && error.contains("priority-not-a-numeral")
                && error.contains("krust-priority-as-integer-unasked"),
            "{place}: {error}"
        );
    }
    parameterized("5").expect("a digits priority loads on a sort-parameterized rewrite axiom");
    ceil("5").expect("a digits priority loads on a ceil axiom");
}

/// The successors of the step from a, each as the internal term prints, sorted.
fn successors(first: &str, second: Option<&str>) -> Vec<String> {
    let definition = load(first, second).expect("the text loads");
    let subject = Pattern {
        term: internal_term(&definition, "Lbla{}()"),
        constraints: Vec::new(),
    };
    let mut found = match rewrite_step(&definition, &subject, &mut FreshCounter::default())
        .expect("not stopped")
    {
        RewriteResult::Finished(applied) => vec![format!("{:?}", applied.pattern.term)],
        RewriteResult::Branch { branches, .. } => branches
            .iter()
            .map(|branch| format!("{:?}", branch.pattern.term))
            .collect(),
        other => panic!("unexpected step: {other:#?}"),
    };
    found.sort();
    found
}

/// owise ranks 200, as K's text gives it (kk:t02-step-successors (1)): before a rule of 210, so
/// a steps to b; after a rule of 190, so a steps to c; beside a rule of 200 a tie, so a steps to
/// both. A priority past a byte, alone, loads and runs.
#[test]
fn owise_ranks_200_among_the_rewrite_rules() {
    steps_to("owise{}()", Some(r#"priority{}("210")"#), "Lblb");
    steps_to("owise{}()", Some(r#"priority{}("190")"#), "Lblc");
    let definition = load("owise{}()", Some(r#"priority{}("200")"#)).expect("the text loads");
    let mut both = ["Lblb", "Lblc"]
        .map(|constant| {
            format!(
                "{:?}",
                internal_term(&definition, &format!("{constant}{{}}()"))
            )
        })
        .to_vec();
    both.sort();
    assert_eq!(successors("owise{}()", Some(r#"priority{}("200")"#)), both);
    steps_to(r#"priority{}("300")"#, None, "Lblb");
    steps_to(
        r#"priority{}("9007199254740991")"#,
        Some(r#"priority{}("300")"#),
        "Lblc",
    );
}

/// A function `f` with an owise equation f(X) = c and an equation f(a) = b with `attributes`.
fn equations(attributes: &str) -> Result<BackendDefinition, DefinitionError> {
    let equation = |argument: &str, result: &str, attributes: &str| {
        format!(
            "  axiom{{R}} \\implies{{R}}(\\and{{R}}(\\top{{R}}(), \\and{{R}}(\\in{{SortS{{}}, R}}(X0:SortS{{}}, {argument}), \\top{{R}}())), \\equals{{SortS{{}}, R}}(Lblf{{}}(X0:SortS{{}}), \\and{{SortS{{}}}}({result}{{}}(), \\top{{SortS{{}}}}()))) [{attributes}]\n"
        )
    };
    let mut text = String::from("[]\nmodule M\n  sort SortS{} []\n");
    for constant in ["Lbla", "Lblb", "Lblc"] {
        text.push_str(&format!(
            "  symbol {constant}{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]\n"
        ));
    }
    text.push_str("  symbol Lblf{}(SortS{}) : SortS{} [function{}()]\n");
    text.push_str(&equation(
        "VarO:SortS{}",
        "Lblc",
        r#"label{}("f-owise"), owise{}()"#,
    ));
    text.push_str(&equation("Lbla{}()", "Lblb", attributes));
    text.push_str("endmodule []\n");
    BackendDefinition::internalize(&parse_definition(&text).unwrap(), "M")
}

/// An owise function equation ranks 200 beside its function's other equations, as K's text gives
/// it: the function loads whatever its sibling's number, below, at or above 200, or none.
#[test]
fn an_owise_equation_beside_any_sibling_loads() {
    for number in ["199", "200", "210", "300"] {
        equations(&format!(
            r#"label{{}}("f-sibling"), priority{{}}("{number}")"#
        ))
        .unwrap_or_else(|error| panic!("{number}: {error}"));
    }
    equations(r#"label{}("f-plain")"#).expect("a sibling of no stated number loads");
}
