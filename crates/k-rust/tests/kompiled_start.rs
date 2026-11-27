//! The admission of a kompiled start (`KompiledStart::admit`): the constructor pattern the
//! initializers' written equations give, with each configuration variable's value in place of
//! its lookup (kk:t439-kompiled-start [ruling.kore] (4), kk:t231-generated-symbol-definition
//! (2)(a), kk:t265-config-variable-input). The definitions are written in KORE, so that each
//! refusal's cause is one written sentence; each refusal has a contrast that differs only there.

use k_rust::{
    k_rust_backend::{
        definition::BackendDefinition,
        open_point::{
            Assignment, ExploreGap, GapCause, OpenPoint, ParameterReading, ReadingMode,
            ReadingScope,
        },
    },
    kompile::{ConfigurationError, ContentReading, KompiledStart, StartRefusal},
    kore::{
        ast::Pattern,
        parser::{parse_definition, parse_pattern},
    },
};

/// A top cell `<generatedTop>(<t>(<k>, <mode>), <generatedCounter>)` whose initializers read
/// `$PGM` and `$MODE`. `MODE_BODY` stands for the right side of `initModeCell`'s equation,
/// `EXTRA` for further sentences, `ATTRIBUTES` for the definition's attributes.
const TEMPLATE: &str = r#"[ATTRIBUTES]
module MAIN
  sort SortKItem{} []
  sort SortKConfigVar{} [hasDomainValues{}(), token{}()]
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{})))
      [subsort{SortInt{}, SortKItem{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{},
        inj{SortKConfigVar{}, SortKItem{}}(From:SortKConfigVar{})))
      [subsort{SortKConfigVar{}, SortKItem{}}()]
  hooked-sort SortMap{}
    [hook{}("MAP.Map"), unit{}(Lbl'Stop'Map{}()), element{}(Lbl'UndsPipe'-'-GT-Unds'{}()),
     concat{}(Lbl'Unds'Map'Unds'{}())]
  hooked-symbol Lbl'Stop'Map{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol Lbl'UndsPipe'-'-GT-Unds'{}(SortKItem{}, SortKItem{}) : SortMap{}
    [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol Lbl'Unds'Map'Unds'{}(SortMap{}, SortMap{}) : SortMap{}
    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
  hooked-symbol LblMap'Coln'lookup{}(SortMap{}, SortKItem{}) : SortKItem{}
    [function{}(), hook{}("MAP.lookup")]
  hooked-symbol LblsizeMap{}(SortMap{}) : SortInt{} [function{}(), total{}(), hook{}("MAP.size")]

  sort SortKCell{} []
  sort SortModeCell{} []
  sort SortTCell{} []
  sort SortGeneratedCounterCell{} []
  sort SortGeneratedTopCell{} []
  symbol Lbl'-LT-'k'-GT-'{}(SortKItem{}) : SortKCell{} [constructor{}()]
  symbol Lbl'-LT-'mode'-GT-'{}(SortKItem{}) : SortModeCell{} [constructor{}()]
  symbol Lbl'-LT-'t'-GT-'{}(SortKCell{}, SortModeCell{}) : SortTCell{} [constructor{}()]
  symbol Lbl'-LT-'generatedCounter'-GT-'{}(SortInt{}) : SortGeneratedCounterCell{}
    [constructor{}()]
  symbol Lbl'-LT-'generatedTop'-GT-'{}(SortTCell{}, SortGeneratedCounterCell{})
    : SortGeneratedTopCell{} [constructor{}()]
  symbol LblinitGeneratedTopCell{}(SortMap{}) : SortGeneratedTopCell{} [function{}()]
  symbol LblinitTCell{}(SortMap{}) : SortTCell{} [function{}()]
  symbol LblinitKCell{}(SortMap{}) : SortKCell{} [function{}()]
  symbol LblinitModeCell{}(SortMap{}) : SortModeCell{} [function{}()]
  symbol LblinitGeneratedCounterCell{}() : SortGeneratedCounterCell{}
    [function{}(), functional{}(), total{}()]

  axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortMap{}, R}(X0:SortMap{}, VarInit:SortMap{}), \top{R}())),
    \equals{SortGeneratedTopCell{}, R}(LblinitGeneratedTopCell{}(X0:SortMap{}),
      \and{SortGeneratedTopCell{}}(Lbl'-LT-'generatedTop'-GT-'{}(LblinitTCell{}(VarInit:SortMap{}),
        LblinitGeneratedCounterCell{}()), \top{SortGeneratedTopCell{}}()))) []
  axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortMap{}, R}(X0:SortMap{}, VarInit:SortMap{}), \top{R}())),
    \equals{SortTCell{}, R}(LblinitTCell{}(X0:SortMap{}),
      \and{SortTCell{}}(Lbl'-LT-'t'-GT-'{}(LblinitKCell{}(VarInit:SortMap{}),
        LblinitModeCell{}(VarInit:SortMap{})), \top{SortTCell{}}()))) []
  axiom{R} \implies{R}(\and{R}(KPREMISE, \and{R}(\in{SortMap{}, R}(X0:SortMap{}, VarInit:SortMap{}), \top{R}())),
    \equals{SortKCell{}, R}(LblinitKCell{}(X0:SortMap{}),
      \and{SortKCell{}}(Lbl'-LT-'k'-GT-'{}(LblMap'Coln'lookup{}(VarInit:SortMap{},
        inj{SortKConfigVar{}, SortKItem{}}(\dv{SortKConfigVar{}}("$PGM")))), \top{SortKCell{}}()))) []
  axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortMap{}, R}(X0:SortMap{}, VarInit:SortMap{}), \top{R}())),
    \equals{SortModeCell{}, R}(LblinitModeCell{}(X0:SortMap{}),
      \and{SortModeCell{}}(Lbl'-LT-'mode'-GT-'{}(MODE_BODY), \top{SortModeCell{}}()))) []
  axiom{R} \implies{R}(\and{R}(\top{R}(), \top{R}()),
    \equals{SortGeneratedCounterCell{}, R}(LblinitGeneratedCounterCell{}(),
      \and{SortGeneratedCounterCell{}}(Lbl'-LT-'generatedCounter'-GT-'{}(\dv{SortInt{}}("0")),
        \top{SortGeneratedCounterCell{}}()))) []
EXTRA
endmodule []
"#;

const TOP: &str = "topCellInitializer{}(LblinitGeneratedTopCell{}())";
/// The first conjunct of `initKCell`'s premise beside `\in(X0, VarInit)`.
const TOP_PREMISE: &str = r"\top{R}()";
/// `initModeCell` reads `$MODE` by a lookup, as a kompiled text writes it.
const LOOKUP_MODE: &str = r#"LblMap'Coln'lookup{}(VarInit:SortMap{}, inj{SortKConfigVar{}, SortKItem{}}(\dv{SortKConfigVar{}}("$MODE")))"#;

fn definition(attributes: &str, mode_body: &str, extra: &str) -> BackendDefinition {
    definition_with(attributes, TOP_PREMISE, mode_body, extra)
}

fn definition_with(
    attributes: &str,
    k_premise: &str,
    mode_body: &str,
    extra: &str,
) -> BackendDefinition {
    let source = TEMPLATE
        .replace("ATTRIBUTES", attributes)
        .replace("KPREMISE", k_premise)
        .replace("MODE_BODY", mode_body)
        .replace("EXTRA", extra);
    let syntax = parse_definition(&source).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
}

fn pattern(source: &str) -> Pattern {
    parse_pattern(source).expect("the pattern parses")
}

fn key(name: &str) -> String {
    format!(r#"inj{{SortKConfigVar{{}}, SortKItem{{}}}}(\dv{{SortKConfigVar{{}}}}("${name}"))"#)
}

fn value(number: i64) -> String {
    format!(r#"inj{{SortInt{{}}, SortKItem{{}}}}(\dv{{SortInt{{}}}}("{number}"))"#)
}

/// The application the assembler builds: `initGeneratedTopCell` at the map of `bindings`, in
/// order (`top_cell_initializer`).
fn start(bindings: &[(&str, i64)]) -> KompiledStart {
    let map = bindings
        .iter()
        .map(|(name, number)| {
            format!(
                "Lbl'UndsPipe'-'-GT-Unds'{{}}({}, {})",
                key(name),
                value(*number)
            )
        })
        .reduce(|left, right| format!("Lbl'Unds'Map'Unds'{{}}({left}, {right})"))
        .expect("a binding");
    KompiledStart {
        pattern: pattern(&format!("LblinitGeneratedTopCell{{}}({map})")),
        content_readings: Vec::new(),
    }
}

/// The constructor start of `$PGM = pgm` and `$MODE = mode`.
fn constructor(pgm: i64, mode: i64) -> Pattern {
    pattern(&format!(
        "Lbl'-LT-'generatedTop'-GT-'{{}}(Lbl'-LT-'t'-GT-'{{}}(Lbl'-LT-'k'-GT-'{{}}({}), \
         Lbl'-LT-'mode'-GT-'{{}}({})), Lbl'-LT-'generatedCounter'-GT-'{{}}(\\dv{{SortInt{{}}}}(\"0\")))",
        value(pgm),
        value(mode)
    ))
}

fn counter_reading() -> ContentReading {
    ContentReading {
        path: vec![1, 0],
        symbols: vec![
            "Lbl'-LT-'generatedTop'-GT-'".to_owned(),
            "Lbl'-LT-'generatedCounter'-GT-'".to_owned(),
        ],
        parameter: "start-counter",
        reading: "initializer-value",
    }
}

const MODES: [ReadingMode; 2] = [ReadingMode::Default, ReadingMode::Strict];

/// Both variables supplied: the start unfolds the initializers through the map passed whole to
/// the child cells' initializers, writes each variable's value in place of its lookup, writes the
/// counter's initializer value itself, and records the counter's position and reading. It holds
/// no `KConfigVar` key, in either mode.
#[test]
fn the_admitted_start_is_the_constructor_pattern() {
    let definition = definition(TOP, LOOKUP_MODE, "");
    for mode in MODES {
        let admitted = start(&[("PGM", 1), ("MODE", 2)])
            .admit(&definition, mode)
            .unwrap();
        assert_eq!(admitted.pattern, constructor(1, 2), "{mode:?}");
        assert_eq!(admitted.content_readings, [counter_reading()], "{mode:?}");
    }
}

/// `$PGM` alone, where `initModeCell` looks up `$MODE`: refused in both modes, naming `$MODE`
/// (kk:t265-config-variable-input). The contrast supplies it
/// (`the_admitted_start_is_the_constructor_pattern`).
#[test]
fn a_variable_an_initializer_looks_up_must_be_supplied() {
    let definition = definition(TOP, LOOKUP_MODE, "");
    for mode in MODES {
        match start(&[("PGM", 1)]).admit(&definition, mode) {
            Err(ConfigurationError::Missing { names }) => assert_eq!(names, ["$MODE"]),
            other => panic!("{mode:?}: {other:?}"),
        }
    }
}

/// The cause of each refusal, against the contrast that differs only there: a strict admission
/// refuses with the named variant, and a default-mode one starts from the application.
fn assert_refused(definition: &BackendDefinition, expected: &StartRefusal) {
    let start = start(&[("PGM", 1), ("MODE", 2)]);
    match start.admit(definition, ReadingMode::Strict) {
        Err(ConfigurationError::StartUnsupported(refusal)) => assert_eq!(&refusal, expected),
        other => panic!("strict: {other:?}"),
    }
    let default = start.admit(definition, ReadingMode::Default).unwrap();
    assert_eq!(default.pattern, start.pattern);
    assert!(default.content_readings.is_empty());
}

/// The map passed whole to `size`: not an initializer, so the start is refused in strict mode.
#[test]
fn the_map_passed_to_another_symbol_is_refused() {
    assert_refused(
        &definition(
            TOP,
            "inj{SortInt{}, SortKItem{}}(LblsizeMap{}(VarInit:SortMap{}))",
            "",
        ),
        &StartRefusal::MapPassedWhole {
            symbol: "LblsizeMap".to_owned(),
        },
    );
}

/// What an Explore admission of `start` under `assignment` gave, with what an enclosing Explore
/// scope recorded of it: the readings taken, the point needed, and the gaps.
type Explored = (
    Result<Pattern, ConfigurationError>,
    Vec<ParameterReading>,
    Option<OpenPoint>,
    Vec<ExploreGap>,
);

fn admit_explored(
    definition: &BackendDefinition,
    start: &KompiledStart,
    assignment: Assignment,
) -> Explored {
    let mode = ReadingMode::explore(assignment);
    let scope = ReadingScope::enter(mode);
    let admitted = start
        .admit(definition, mode)
        .map(|admitted| admitted.pattern);
    (admitted, scope.readings(), scope.needed(), scope.gaps())
}

/// The map passed whole to `size`, so the start is no constructor start, admitted in an Explore
/// mode. The application is the start only where the run reads the evaluation of the map's
/// `KConfigVar` keys, which krust computes under `hookless-token-literal`'s `distinct-elements`
/// alone:
///
/// - assigned `distinct-elements`: the start is the application, and the reading is recorded;
/// - assigned `distinct-texts`, a reading the evaluation does not compute: refused for the cause
///   the constructor start names, the assigned reading recorded as a gap, no point needed;
/// - unassigned: refused, the point recorded as needed, no gap.
///
/// The contrast is a constructor start, which rests on no reading of the point: admitted as the
/// constructor pattern under the empty assignment, recording nothing.
#[test]
fn an_explore_admission_of_the_application_reads_the_point_as_assigned() {
    const POINT: OpenPoint = OpenPoint::HOOKLESS_TOKEN_LITERAL;
    let definition = definition(
        TOP,
        "inj{SortInt{}, SortKItem{}}(LblsizeMap{}(VarInit:SortMap{}))",
        "",
    );
    let start = start(&[("PGM", 1), ("MODE", 2)]);
    let assigned = |reading: &str| {
        Assignment::empty()
            .with(POINT.parameter, reading)
            .expect("a reading of the entry")
    };
    let refusal = StartRefusal::MapPassedWhole {
        symbol: "LblsizeMap".to_owned(),
    };

    let refused = |admitted: &Result<Pattern, ConfigurationError>| match admitted {
        Err(ConfigurationError::StartUnsupported(cause)) => cause == &refusal,
        _ => false,
    };

    let (admitted, readings, needed, gaps) =
        admit_explored(&definition, &start, assigned("distinct-elements"));
    assert_eq!(admitted.unwrap(), start.pattern);
    assert_eq!(
        readings,
        [ParameterReading {
            parameter: POINT.parameter,
            reading: "distinct-elements",
        }]
    );
    assert_eq!((needed, gaps), (None, vec![]));

    let (admitted, readings, needed, gaps) =
        admit_explored(&definition, &start, assigned("distinct-texts"));
    assert!(refused(&admitted), "{admitted:?}");
    assert_eq!((readings, needed), (vec![], None));
    assert_eq!(
        gaps,
        [ExploreGap {
            point: POINT,
            reading: "distinct-texts",
            cause: GapCause::NotComputed,
        }]
    );

    let (admitted, readings, needed, gaps) =
        admit_explored(&definition, &start, Assignment::empty());
    assert!(refused(&admitted), "{admitted:?}");
    assert_eq!((readings, needed, gaps), (vec![], Some(POINT), vec![]));

    let constructor_start = self::definition(TOP, LOOKUP_MODE, "");
    let (admitted, readings, needed, gaps) =
        admit_explored(&constructor_start, &start, Assignment::empty());
    assert_eq!(admitted.unwrap(), constructor(1, 2));
    assert_eq!((readings, needed, gaps), (vec![], None, vec![]));
}

/// A lookup at a key that is no configuration variable (an `Int`).
#[test]
fn a_lookup_at_another_key_is_refused() {
    assert_refused(
        &definition(
            TOP,
            &format!("LblMap'Coln'lookup{{}}(VarInit:SortMap{{}}, {})", value(3)),
            "",
        ),
        &StartRefusal::LookupKey {
            symbol: "LblMap'Coln'lookup".to_owned(),
        },
    );
}

/// A child initializer with a second equation: its equations do not fix it at every map.
#[test]
fn an_initializer_with_a_second_equation_is_refused() {
    let second = r#"axiom{R} \implies{R}(\and{R}(\top{R}(),
      \and{R}(\in{SortMap{}, R}(X0:SortMap{}, Lbl'Stop'Map{}()), \top{R}())),
    \equals{SortModeCell{}, R}(LblinitModeCell{}(X0:SortMap{}),
      \and{SortModeCell{}}(Lbl'-LT-'mode'-GT-'{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("9"))),
        \top{SortModeCell{}}()))) []"#;
    assert_refused(
        &definition(TOP, LOOKUP_MODE, second),
        &StartRefusal::InitializerEquations {
            symbol: "LblinitModeCell".to_owned(),
            equations: 2,
        },
    );
}

/// A definition with no `topCellInitializer` attribute names no top initializer.
#[test]
fn a_definition_without_a_top_cell_initializer_is_refused() {
    assert_refused(
        &definition("", LOOKUP_MODE, ""),
        &StartRefusal::NoTopCellInitializer,
    );
}

/// A premise conjunct `\equals(P, P)`, as a `requires true` compiles to, holds in every model:
/// the equation is of form (a) still.
#[test]
fn a_premise_equal_to_itself_is_no_condition() {
    let definition = definition_with(
        TOP,
        r#"\equals{SortInt{}, R}(\dv{SortInt{}}("1"), \dv{SortInt{}}("1"))"#,
        LOOKUP_MODE,
        "",
    );
    let admitted = start(&[("PGM", 1), ("MODE", 2)])
        .admit(&definition, ReadingMode::Strict)
        .unwrap();
    assert_eq!(admitted.pattern, constructor(1, 2));
}
