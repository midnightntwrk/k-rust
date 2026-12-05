//! Values the definition leaves to the implementation are computed only inside an execution.
//!
//! `keys_list`, `values` and `Set2List` of two or more items list them in an order domains.md does
//! not fix. Outside an execution (`EvaluationMode::Proof`, the mode when no execution or search is
//! running) such an application stays unevaluated, as a defined value; inside a default-mode one
//! it is the listing in k-rust's order, the reading `value-order` of collection-member-order
//! (kk:t451-collection-member-order), which the run records. With zero or one item every listing
//! is the same, so it is evaluated in every mode.

use k_rust_backend::{
    builtin::{BuiltinEffect, UnsupportedHookReason},
    definition::BackendDefinition,
    diagnostic::{self, BackendDiagnostic},
    evaluation::{EvaluationMode, current, with_evaluation},
    rewrite::{ExecutionOptions, Pattern, execute_with_solver_and_observer},
    rule::Predicate,
    search::{SearchOptions, SearchType, search_graph_with_solver_and_observer},
    simplify::SimplificationOptions,
    smt::NoSolver,
    term::{Term, TermKind},
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{internal_term, unstopped};

const FIXTURE: &str = r#"[]
module MAIN
  sort SortK{} []
  sort SortKItem{} []
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{})))
      [subsort{SortInt{}, SortKItem{}}()]

  hooked-sort SortList{}
    [hook{}("LIST.List"), unit{}(Lbl'Stop'List{}()), element{}(LblListItem{}()),
     concat{}(Lbl'Unds'List'Unds'{}())]
  hooked-symbol Lbl'Stop'List{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
  hooked-symbol LblListItem{}(SortKItem{}) : SortList{}
    [function{}(), total{}(), hook{}("LIST.element")]
  hooked-symbol Lbl'Unds'List'Unds'{}(SortList{}, SortList{}) : SortList{}
    [function{}(), total{}(), hook{}("LIST.concat"), assoc{}()]

  hooked-sort SortSet{}
    [hook{}("SET.Set"), unit{}(Lbl'Stop'Set{}()), element{}(LblSetItem{}()),
     concat{}(Lbl'Unds'Set'Unds'{}())]
  hooked-symbol Lbl'Stop'Set{}() : SortSet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol LblSetItem{}(SortKItem{}) : SortSet{}
    [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol Lbl'Unds'Set'Unds'{}(SortSet{}, SortSet{}) : SortSet{}
    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]

  hooked-sort SortMap{}
    [hook{}("MAP.Map"), unit{}(Lbl'Stop'Map{}()), element{}(Lbl'UndsPipe'-'-GT-Unds'{}()),
     concat{}(Lbl'Unds'Map'Unds'{}())]
  hooked-symbol Lbl'Stop'Map{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol Lbl'UndsPipe'-'-GT-Unds'{}(SortKItem{}, SortKItem{}) : SortMap{}
    [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol Lbl'Unds'Map'Unds'{}(SortMap{}, SortMap{}) : SortMap{}
    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]

  hooked-symbol keysList{}(SortMap{}) : SortList{} [function{}(), hook{}("MAP.keys_list")]
  hooked-symbol values{}(SortMap{}) : SortList{} [function{}(), hook{}("MAP.values")]
  hooked-symbol setToList{}(SortSet{}) : SortList{}
    [function{}(), total{}(), hook{}("SET.set2list")]

  symbol dotk{}() : SortK{} [constructor{}()]
  hooked-symbol log{}(SortString{}) : SortK{} [function{}(), total{}(), hook{}("IO.logString")]
  symbol partial{}(SortKItem{}) : SortKItem{} [function{}()]
endmodule []"#;

fn definition() -> BackendDefinition {
    let syntax = parse_definition(FIXTURE).expect("evaluation mode fixture should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("evaluation mode fixture should internalize")
}

fn int(value: i64) -> String {
    format!(r#"inj{{SortInt{{}}, SortKItem{{}}}}(\dv{{SortInt{{}}}}("{value}"))"#)
}

/// The map binding each key to `key + 100`.
fn map(keys: &[i64]) -> String {
    keys.iter()
        .map(|key| {
            format!(
                "Lbl'UndsPipe'-'-GT-Unds'{{}}({}, {})",
                int(*key),
                int(key + 100)
            )
        })
        .reduce(|left, right| format!("Lbl'Unds'Map'Unds'{{}}({left}, {right})"))
        .unwrap_or_else(|| "Lbl'Stop'Map{}()".into())
}

fn set(elements: &[i64]) -> String {
    elements
        .iter()
        .map(|element| format!("LblSetItem{{}}({})", int(*element)))
        .reduce(|left, right| format!("Lbl'Unds'Set'Unds'{{}}({left}, {right})"))
        .unwrap_or_else(|| "Lbl'Stop'Set{}()".into())
}

/// Every listing application of the test: `keys_list`, `values` and `Set2List` over `items`.
fn listings(items: &[i64]) -> [String; 3] {
    [
        format!("keysList{{}}({})", map(items)),
        format!("values{{}}({})", map(items)),
        format!("setToList{{}}({})", set(items)),
    ]
}

/// The simplification of `source`, and the diagnostics it emitted.
fn simplified(definition: &BackendDefinition, source: &str) -> (Term, Vec<BackendDiagnostic>) {
    let term = internal_term(definition, source);
    let (result, diagnostics) = diagnostic::collect(|| {
        unstopped::simplify(definition, &term, SimplificationOptions::default())
    });
    (
        result.expect("a listing simplifies without an error").term,
        diagnostics,
    )
}

fn is_list(term: &Term) -> bool {
    matches!(term.kind(), TermKind::List { rest: None, .. })
}

/// Outside an execution, a listing of two or more items stays unevaluated, without the
/// unsupported-hook warning (the outcome is the documented one), while a listing of zero or one
/// item, which every order gives alike, is evaluated.
#[test]
fn a_listing_of_two_or_more_items_stays_unevaluated_outside_an_execution() {
    let definition = definition();
    assert_eq!(current(), EvaluationMode::Proof);
    for source in listings(&[10, 2, -1]) {
        let (term, diagnostics) = simplified(&definition, &source);
        assert_eq!(
            term,
            internal_term(&definition, &source),
            "{source}: {term:?}"
        );
        assert!(diagnostics.is_empty(), "{source}: {diagnostics:?}");
    }
    for items in [&[][..], &[7][..]] {
        for source in listings(items) {
            let (term, _) = simplified(&definition, &source);
            assert!(is_list(&term), "{source}: {term:?}");
        }
    }
}

/// Inside an execution too, in both reading modes and with no reading scope, a listing of two or
/// more items stays unevaluated and records no reading: its order is the open point
/// collection-member-order (kk:t451-collection-member-order), which the text names in no model,
/// so the application itself is its value in every one (ruling a8, 2026-11-30). A listing of
/// zero or one item is evaluated. (Moved: a default-mode execution listed the keys in k-rust's
/// order, `-1, 10, 2`, recording `value-order`.)
#[test]
fn a_listing_of_several_items_is_left_unevaluated_inside_an_execution() {
    use k_rust_backend::open_point::{ReadingMode, ReadingScope};
    let definition = definition();
    for source in listings(&[10, 2, -1]) {
        for mode in [Some(ReadingMode::Default), Some(ReadingMode::Strict), None] {
            let scope = mode.map(ReadingScope::enter);
            let (term, _) = with_evaluation(EvaluationMode::Execution, || {
                simplified(&definition, &source)
            });
            assert_eq!(
                term,
                internal_term(&definition, &source),
                "{source}: {mode:?}"
            );
            if let Some(scope) = scope {
                assert!(scope.readings().is_empty(), "{source}: {mode:?}");
            }
        }
    }
    for items in [&[][..], &[7][..]] {
        for source in listings(items) {
            let _scope = ReadingScope::enter(ReadingMode::Default);
            let (term, _) = with_evaluation(EvaluationMode::Execution, || {
                simplified(&definition, &source)
            });
            assert!(is_list(&term), "{source}: {term:?}");
        }
    }
}

/// A listing left unevaluated is a defined value: a closed map with distinct constructor-like
/// keys has a listing, so the `\ceil` of the partial `keys_list` and `values` holds.
#[test]
fn an_unevaluated_listing_is_defined() {
    let definition = definition();
    for source in listings(&[10, 2, -1]) {
        let predicate = Predicate::Ceil(internal_term(&definition, &source));
        let simplified = unstopped::simplify_predicate_with_solver(
            &definition,
            &predicate,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("the definedness of a listing simplifies");
        assert_eq!(simplified, Predicate::True, "{source}");
    }
}

/// A request that does not say it runs a program evaluates only consequences of the definition.
#[test]
fn execution_and_search_options_default_to_proof() {
    assert_eq!(
        ExecutionOptions::default().evaluation,
        EvaluationMode::Proof
    );
    assert_eq!(SearchOptions::default().evaluation, EvaluationMode::Proof);
}

/// An effect observer is the caller's code, not part of the run: whatever it evaluates while an
/// execution or a search in `Execution` mode reports an effect is outside the execution, so a
/// listing of two or more items stays unevaluated there.
#[test]
fn an_effect_observer_evaluates_outside_the_execution() {
    let definition = definition();
    let listing = internal_term(&definition, &listings(&[10, 2, -1])[0]);
    let initial = Pattern {
        term: internal_term(&definition, r#"log{}(\dv{SortString{}}("effect"))"#),
        constraints: Vec::new(),
    };
    let observe = |modes: &mut Vec<(EvaluationMode, bool)>, effect: &BuiltinEffect| {
        assert_eq!(*effect, BuiltinEffect::UserLog("effect".into()));
        let evaluated =
            unstopped::simplify(&definition, &listing, SimplificationOptions::default())
                .expect("a listing simplifies")
                .term;
        modes.push((current(), is_list(&evaluated)));
    };

    let mut executed = Vec::new();
    let result = execute_with_solver_and_observer(
        &definition,
        initial.clone(),
        ExecutionOptions {
            evaluation: EvaluationMode::Execution,
            ..ExecutionOptions::default()
        },
        &NoSolver,
        |effect| observe(&mut executed, effect),
    );
    assert_eq!(result.effects.len(), 1, "{result:?}");
    assert_eq!(executed, [(EvaluationMode::Proof, false)]);

    let mut searched = Vec::new();
    search_graph_with_solver_and_observer(
        &definition,
        initial,
        SearchOptions {
            search_type: SearchType::Star,
            evaluation: EvaluationMode::Execution,
            ..SearchOptions::default()
        },
        &NoSolver,
        |effect| observe(&mut searched, effect),
    );
    assert!(!searched.is_empty());
    assert!(
        searched
            .iter()
            .all(|observed| *observed == (EvaluationMode::Proof, false)),
        "{searched:?}"
    );
    assert_eq!(current(), EvaluationMode::Proof);
}

/// A listing over a map whose keys are constructor-like and whose values are symbolic stays
/// unevaluated outside an execution too, and is defined exactly when the map is: with element
/// variables as values, the map, and so the listing, is defined.
#[test]
fn a_listing_of_a_map_with_symbolic_values_is_as_defined_as_the_map() {
    let definition = definition();
    let map = format!(
        "Lbl'Unds'Map'Unds'{{}}(Lbl'UndsPipe'-'-GT-Unds'{{}}({}, X:SortKItem{{}}), Lbl'UndsPipe'-'-GT-Unds'{{}}({}, {}))",
        int(1),
        int(2),
        int(3)
    );
    for source in [format!("keysList{{}}({map})"), format!("values{{}}({map})")] {
        let (term, _) = simplified(&definition, &source);
        assert_eq!(term, internal_term(&definition, &source), "{source}");
        let simplified = unstopped::simplify_predicate_with_solver(
            &definition,
            &Predicate::Ceil(term),
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("the definedness of a listing simplifies");
        assert_eq!(simplified, Predicate::True, "{source}");
    }
}

/// The `UnsupportedHookUnevaluated` warnings `diagnostics` names for `hook`.
fn warnings_for<'a>(
    diagnostics: &'a [BackendDiagnostic],
    hook: &str,
) -> Vec<&'a BackendDiagnostic> {
    diagnostics
        .iter()
        .filter(|diagnostic| {
            matches!(
                diagnostic,
                BackendDiagnostic::UnsupportedHookUnevaluated { hook: warned, .. } if warned == hook
            )
        })
        .collect()
}

/// A value only an execution chooses is left unevaluated outside one by design, so the
/// simplifier warns of it nowhere, over an argument that may denote nothing too: `keys_list` of
/// a map one of whose values is an application of a partial function nothing evaluates
/// (`partial`) is the withheld listing, of unknown definedness there (application is pointwise,
/// so the map and its listing denote nothing wherever that value does), and it is warned of no
/// more than the listing over defined values is. Its definedness being unknown is the
/// argument's, not a gap of the hook. Contrast: an outcome whose definedness is unknown even at
/// defined arguments, a failed `ecdsaRecover` at a partial symbol (class `outside-domain`,
/// where `\bottom` is a model too), is still warned of, as it was.
///
/// (Moved: over the residual value the listing carried `defined: false` since it is left of
/// unknown definedness, and the warning, which was suppressed only for `defined: true`, fired;
/// it is now suppressed for every outcome defined at defined arguments.)
#[test]
fn a_chosen_value_over_an_argument_that_may_denote_nothing_is_not_warned_of() {
    let definition = definition();
    assert_eq!(current(), EvaluationMode::Proof);
    let map = |second: &str| {
        format!(
            "Lbl'Unds'Map'Unds'{{}}(Lbl'UndsPipe'-'-GT-Unds'{{}}({}, {}), Lbl'UndsPipe'-'-GT-Unds'{{}}({}, {second}))",
            int(1),
            int(10),
            int(2)
        )
    };
    let residual = format!("keysList{{}}({})", map(&format!("partial{{}}({})", int(3))));
    let ground = format!("keysList{{}}({})", map(&int(20)));
    for (source, defined) in [(&ground, true), (&residual, false)] {
        let (term, diagnostics) = simplified(&definition, source);
        assert_eq!(term, internal_term(&definition, source), "{source}");
        assert_eq!(
            warnings_for(&diagnostics, "MAP.keys_list"),
            Vec::<&BackendDiagnostic>::new(),
            "{source}"
        );
        let ceil = unstopped::simplify_predicate_with_solver(
            &definition,
            &Predicate::Ceil(term),
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("the definedness of a listing simplifies");
        assert_eq!(ceil == Predicate::True, defined, "{source}: {ceil:?}");
    }

    let syntax = parse_definition(OPEN_OUTCOMES).expect("the fixture parses");
    let open = BackendDefinition::internalize(&syntax, "MAIN").expect("it internalizes");
    let empty = r#"\dv{SortBytes{}}("")"#;
    let failed = format!(r#"rec{{}}({empty}, \dv{{SortInt{{}}}}("29"), {empty}, {empty})"#);
    let (term, diagnostics) = simplified(&open, &failed);
    assert_eq!(term, internal_term(&open, &failed));
    assert!(
        matches!(
            warnings_for(&diagnostics, "KRYPTO.ecdsaRecover").as_slice(),
            [BackendDiagnostic::UnsupportedHookUnevaluated {
                reason: UnsupportedHookReason::Unspecified {
                    defined: false,
                    defined_at_defined_arguments: false,
                    ..
                },
                ..
            }]
        ),
        "{diagnostics:?}"
    );
}

/// GAP K1: hooks whose outcome the declaring text leaves open, at partial and `total` symbols.
const OPEN_OUTCOMES: &str = r#"[]
module MAIN
  sort SortK{} []
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
  hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
  sort SortG1Point{} []
  symbol g1{}(SortInt{}, SortInt{}) : SortG1Point{} [constructor{}()]
  hooked-symbol add{}(SortG1Point{}, SortG1Point{}) : SortG1Point{}
    [function{}(), hook{}("KRYPTO.bn128add")]
  hooked-symbol totalAdd{}(SortG1Point{}, SortG1Point{}) : SortG1Point{}
    [function{}(), total{}(), hook{}("KRYPTO.bn128add")]
  hooked-symbol rec{}(SortBytes{}, SortInt{}, SortBytes{}, SortBytes{}) : SortBytes{}
    [function{}(), hook{}("KRYPTO.ecdsaRecover")]
  hooked-symbol totalRec{}(SortBytes{}, SortInt{}, SortBytes{}, SortBytes{}) : SortBytes{}
    [function{}(), total{}(), hook{}("KRYPTO.ecdsaRecover")]
  hooked-symbol s2b{}(SortString{}) : SortBytes{}
    [function{}(), total{}(), hook{}("BYTES.string2bytes")]
endmodule []"#;

/// The `\ceil` of `source` simplified in `mode`.
fn definedness(definition: &BackendDefinition, source: &str, mode: EvaluationMode) -> Predicate {
    let predicate = Predicate::Ceil(internal_term(definition, source));
    with_evaluation(mode, || {
        unstopped::simplify_predicate_with_solver(
            definition,
            &predicate,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("the definedness simplifies")
    })
}

/// GAP K1: outside an execution a value of class `outside-domain` at a partial symbol is of
/// unknown definedness, since `\bottom` is a model too: the `\ceil` of a BN128 sum of a
/// non-point (k-rust's pick is `\bottom`) and of a failed recovery (k-rust's pick is the empty
/// `Bytes`) is neither true nor false. At a `total` symbol the application is defined: the failed
/// recovery's, and `String2Bytes` of a Latin-1 string, whose value the settled
/// kk:t461-bytes-string-char-map states (latin1). An execution takes k-rust's pick. Before K1 the proof routes read the pick: the sum was undefined and the recovery
/// defined.
#[test]
fn an_open_outcome_of_a_partial_symbol_is_of_unknown_definedness_outside_an_execution() {
    let syntax = parse_definition(OPEN_OUTCOMES).expect("the fixture parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("it internalizes");
    let int = |value: i64| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
    let sum = format!(
        "add{{}}(g1{{}}({}, {}), g1{{}}({}, {}))",
        int(0),
        int(0),
        int(1),
        int(3)
    );
    let empty = r#"\dv{SortBytes{}}("")"#;
    let failed = |symbol: &str| format!("{symbol}{{}}({empty}, {}, {empty}, {empty})", int(29));
    for source in [sum.as_str(), failed("rec").as_str()] {
        let proof = definedness(&definition, source, EvaluationMode::Proof);
        assert!(
            !matches!(proof, Predicate::True | Predicate::False),
            "{source}: {proof:?}"
        );
    }
    for source in [
        failed("totalRec"),
        r#"s2b{}(\dv{SortString{}}("a"))"#.to_owned(),
    ] {
        assert_eq!(
            definedness(&definition, &source, EvaluationMode::Proof),
            Predicate::True,
            "{source}"
        );
    }
    // A `total` BN128 sum of a non-point is defined in every model, and no text gives its value:
    // no route takes k-rust's `\bottom` (GAP K2 fix round 1).
    let total_sum = sum.replacen("add{}", "totalAdd{}", 1);
    for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
        assert_eq!(
            definedness(&definition, &total_sum, mode),
            Predicate::True,
            "{mode:?}"
        );
    }
    assert_eq!(
        definedness(&definition, &sum, EvaluationMode::Execution),
        Predicate::False
    );
    assert_eq!(
        definedness(&definition, &failed("rec"), EvaluationMode::Execution),
        Predicate::True
    );
}

/// GAP A1: hooks whose values the amendments AM-2 and AM-3 of `docs/amendments.md` determine,
/// `replaceAtBytes` short of the end of its `Bytes`, which K's text determines, and `String2Bytes`
/// and `Bytes2String`, whose map AM-1 once determined and which the settled
/// kk:t461-bytes-string-char-map now states (latin1).
const AMENDED: &str = r#"[]
module MAIN
  sort SortK{} []
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
  hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
  sort SortG1Point{} []
  symbol g1{}(SortInt{}, SortInt{}) : SortG1Point{} [constructor{}()]
  hooked-symbol add{}(SortG1Point{}, SortG1Point{}) : SortG1Point{}
    [function{}(), hook{}("KRYPTO.bn128add")]
  hooked-symbol valid{}(SortG1Point{}) : SortBool{} [function{}(), hook{}("KRYPTO.bn128valid")]
  hooked-symbol keccak{}(SortBytes{}) : SortString{} [function{}(), hook{}("KRYPTO.keccak256")]
  hooked-symbol s2b{}(SortString{}) : SortBytes{}
    [function{}(), total{}(), hook{}("BYTES.string2bytes")]
  hooked-symbol b2s{}(SortBytes{}) : SortString{}
    [function{}(), total{}(), hook{}("BYTES.bytes2string")]
  hooked-symbol rep{}(SortBytes{}, SortInt{}, SortBytes{}) : SortBytes{}
    [function{}(), hook{}("BYTES.replaceAt")]
endmodule []"#;

/// GAP A1: a value an amendment determines is evaluated outside an execution, as in one, without
/// a warning: a hex digest in lowercase (AM-2), a BN128 sum of points and the validity of a pair
/// (AM-3), and a replacement short of the end of the `Bytes`. Before A1 each stayed unevaluated
/// outside an execution. (Moved: the replacement was one up to the end, AM-7's reading; that end
/// is now the open point replaceat-end-bound, kk:t178-replaceat-end-bound, which no evaluation
/// outside a run's scope reads. Moved too: `String2Bytes` and `Bytes2String` were evaluated here
/// as AM-1's one byte per code point; AM-1 is retired, and the settled
/// kk:t461-bytes-string-char-map states their map, `the_byte_conversions_are_the_settled_map`.)
#[test]
fn an_amended_value_is_evaluated_outside_an_execution() {
    let syntax = parse_definition(AMENDED).expect("the fixture parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("it internalizes");
    let int = |value: i64| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
    let point = |x: i64, y: i64| format!("g1{{}}({}, {})", int(x), int(y));
    let cases = [
        (
            r#"keccak{}(\dv{SortBytes{}}(""))"#.to_owned(),
            r#"\dv{SortString{}}("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")"#
                .to_owned(),
        ),
        (
            format!("add{{}}({}, {})", point(0, 0), point(1, 2)),
            point(1, 2),
        ),
        (
            format!("valid{{}}({})", point(1, 2)),
            r#"\dv{SortBool{}}("true")"#.to_owned(),
        ),
        (
            format!("valid{{}}({})", point(1, 3)),
            r#"\dv{SortBool{}}("false")"#.to_owned(),
        ),
        (
            format!(
                r#"rep{{}}(\dv{{SortBytes{{}}}}("\x01\x02\x03"), {}, \dv{{SortBytes{{}}}}("\x00\x00"))"#,
                int(0)
            ),
            r#"\dv{SortBytes{}}("\x00\x00\x03")"#.to_owned(),
        ),
    ];
    for (source, expected) in &cases {
        let expected = internal_term(&definition, expected);
        for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
            let (term, diagnostics) = with_evaluation(mode, || simplified(&definition, source));
            assert_eq!(term, expected, "{source} {mode:?}");
            assert!(diagnostics.is_empty(), "{source} {mode:?}: {diagnostics:?}");
        }
    }
}

/// kk:t461-bytes-string-char-map, settled: the text states which code point a byte stands for,
/// and which byte a code point at most 255 does (latin1), so `String2Bytes` and `Bytes2String` of
/// a value read no open point. Outside a run's reading scope, and in a default-mode or strict
/// run's, in either evaluation mode, each gives each byte the code point of its value and each
/// code point the byte of its value, without a warning, records no reading and does not stop.
/// (Moved: both were evaluated outside an execution as AM-1's value, in
/// `an_amended_value_is_evaluated_outside_an_execution`, before AM-1 was retired; then they were
/// the decided open point bytes-string-char-map, evaluated only where a run took `latin1`, until
/// the entry settled.)
#[test]
fn the_byte_conversions_are_the_settled_map() {
    use k_rust_backend::open_point::{ReadingMode, ReadingScope};
    let syntax = parse_definition(AMENDED).expect("the fixture parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("it internalizes");
    for (source, expected) in [
        (
            r#"s2b{}(\dv{SortString{}}("a\xe9\xff"))"#,
            r#"\dv{SortBytes{}}("a\xe9\xff")"#,
        ),
        (
            r#"b2s{}(\dv{SortBytes{}}("a\xe9\xff"))"#,
            r#"\dv{SortString{}}("a\xe9\xff")"#,
        ),
    ] {
        let expected = internal_term(&definition, expected);
        for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
            let (term, diagnostics) = with_evaluation(mode, || simplified(&definition, source));
            assert_eq!(term, expected, "{source} {mode:?}, no scope");
            assert!(diagnostics.is_empty(), "{source} {mode:?}: {diagnostics:?}");
            for reading_mode in [ReadingMode::Default, ReadingMode::Strict] {
                let scope = ReadingScope::enter(reading_mode);
                let (term, diagnostics) = with_evaluation(mode, || simplified(&definition, source));
                assert_eq!(term, expected, "{source} {mode:?} {reading_mode:?}");
                assert!(
                    diagnostics.is_empty(),
                    "{source} {mode:?} {reading_mode:?}: {diagnostics:?}"
                );
                assert_eq!(
                    (scope.readings(), scope.opened()),
                    (Vec::new(), None),
                    "{source} {mode:?} {reading_mode:?}"
                );
            }
        }
    }
}

/// GAP A1 fix round 1: hooks at partial (`p*`) and `total` (`t*`) symbols, applied to symbolic
/// arguments below.
const SYMBOLIC_DEFINEDNESS: &str = r#"[]
module MAIN
  sort SortK{} []
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
  hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
  sort SortG1Point{} []
  sort SortG2Point{} []
  symbol g1{}(SortInt{}, SortInt{}) : SortG1Point{} [constructor{}()]
  hooked-symbol pkec{}(SortBytes{}) : SortString{} [function{}(), hook{}("KRYPTO.keccak256")]
  hooked-symbol psha{}(SortBytes{}) : SortString{} [function{}(), hook{}("KRYPTO.sha256")]
  hooked-symbol prip{}(SortBytes{}) : SortString{} [function{}(), hook{}("KRYPTO.ripemd160")]
  hooked-symbol phkec{}(SortBytes{}) : SortString{} [function{}(), hook{}("HASH.keccak256")]
  hooked-symbol psha3{}(SortBytes{}) : SortString{} [function{}(), hook{}("KRYPTO.sha3256")]
  hooked-symbol phsha{}(SortBytes{}) : SortString{} [function{}(), hook{}("HASH.sha256")]
  hooked-symbol phsha3{}(SortBytes{}) : SortString{} [function{}(), hook{}("HASH.sha3_256")]
  hooked-symbol phrip{}(SortBytes{}) : SortString{} [function{}(), hook{}("HASH.ripemd160")]
  hooked-symbol pkraw{}(SortBytes{}) : SortBytes{} [function{}(), hook{}("KRYPTO.keccak256raw")]
  hooked-symbol pshraw{}(SortBytes{}) : SortBytes{} [function{}(), hook{}("KRYPTO.sha256raw")]
  hooked-symbol psh512raw{}(SortBytes{}) : SortBytes{}
    [function{}(), hook{}("KRYPTO.sha512_256raw")]
  hooked-symbol pripraw{}(SortBytes{}) : SortBytes{} [function{}(), hook{}("KRYPTO.ripemd160raw")]
  hooked-symbol find{}(SortString{}, SortString{}, SortInt{}) : SortInt{}
    [function{}(), hook{}("STRING.find")]
  hooked-symbol pvalid{}(SortG1Point{}) : SortBool{} [function{}(), hook{}("KRYPTO.bn128valid")]
  hooked-symbol pvalid2{}(SortG2Point{}) : SortBool{} [function{}(), hook{}("KRYPTO.bn128g2valid")]
  hooked-symbol pb2s{}(SortBytes{}) : SortString{} [function{}(), hook{}("BYTES.bytes2string")]
  hooked-symbol ps2b{}(SortString{}) : SortBytes{} [function{}(), hook{}("BYTES.string2bytes")]
  hooked-symbol ts2b{}(SortString{}) : SortBytes{}
    [function{}(), total{}(), hook{}("BYTES.string2bytes")]
  hooked-symbol tb2s{}(SortBytes{}) : SortString{}
    [function{}(), total{}(), hook{}("BYTES.bytes2string")]
  hooked-symbol skec{}(SortString{}) : SortString{} [function{}(), hook{}("KRYPTO.keccak256")]
  hooked-symbol padd{}(SortG1Point{}, SortG1Point{}) : SortG1Point{}
    [function{}(), hook{}("KRYPTO.bn128add")]
endmodule []"#;

/// GAP A1 fix round 1 and K9: outside an execution, the `\ceil` of a hook whose text gives it a
/// value on every argument of its sorts is true on symbolic arguments, at a partial symbol too:
/// `isValidPoint` of every point term (`krypto.md`:100 with AM-3), the eight hex digest hooks and
/// the four raw ones of every byte string (:26-30, :47, AM-2), and `Bytes2String` of every byte
/// sequence (`domains.md` declares it `total`, and the settled kk:t461-bytes-string-char-map
/// states its value at every `Bytes`, latin1). `String2Bytes` at a
/// partial symbol stays undecided: no reading names a value of a string holding a code point
/// above 255 (one `Bytes` no sentence names, kk:t461-bytes-string-char-map (3); moved: the
/// cause was the pending row string-to-bytes-wide-char, now dropped). A `total` symbol is
/// defined by its declaration. `findString` gives an integer at every two strings and index
/// (kk:t172, t184, t185, t245 (4); its row of the host hook-domain table). Undecided too: a
/// digest declared over a `String`, which no text describes, and the BN128 sum, described on
/// points only (`builtin::defined_on_every_argument`). Before the A1 fix round `isValidPoint` and
/// the byte conversions had lost the `defined` flag of their former classes, and before K9 the
/// digests and a partial `Bytes2String` were undecided: listing them made the predicate
/// simplifier recur without end (`a_defined_argument_ends_the_definedness_of_its_partial_parent`).
#[test]
fn a_hook_whose_text_gives_every_argument_a_value_is_defined_on_symbolic_arguments() {
    let syntax = parse_definition(SYMBOLIC_DEFINEDNESS).expect("the fixture parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("it internalizes");
    let defined = [
        "pvalid{}(P:SortG1Point{})",
        r#"pvalid{}(g1{}(X:SortInt{}, \dv{SortInt{}}("2")))"#,
        "pvalid2{}(Q:SortG2Point{})",
        "ts2b{}(S:SortString{})",
        "tb2s{}(B:SortBytes{})",
        "pb2s{}(B:SortBytes{})",
        "pkec{}(B:SortBytes{})",
        "psha{}(B:SortBytes{})",
        "prip{}(B:SortBytes{})",
        "phkec{}(B:SortBytes{})",
        "psha3{}(B:SortBytes{})",
        "phsha{}(B:SortBytes{})",
        "phsha3{}(B:SortBytes{})",
        "phrip{}(B:SortBytes{})",
        "pkraw{}(B:SortBytes{})",
        "pshraw{}(B:SortBytes{})",
        "psh512raw{}(B:SortBytes{})",
        "pripraw{}(B:SortBytes{})",
        "pkec{}(pkraw{}(B:SortBytes{}))",
        r#"find{}(S:SortString{}, \dv{SortString{}}("0x"), I:SortInt{})"#,
        r#"find{}(pkec{}(B:SortBytes{}), \dv{SortString{}}("0x"), \dv{SortInt{}}("0"))"#,
    ];
    for source in defined {
        assert_eq!(
            definedness(&definition, source, EvaluationMode::Proof),
            Predicate::True,
            "{source}"
        );
    }
    for source in [
        "ps2b{}(S:SortString{})",
        "skec{}(S:SortString{})",
        "padd{}(P:SortG1Point{}, P:SortG1Point{})",
        "pkec{}(ps2b{}(S:SortString{}))",
    ] {
        let proof = definedness(&definition, source, EvaluationMode::Proof);
        assert!(
            !matches!(proof, Predicate::True | Predicate::False),
            "{source}: {proof:?}"
        );
    }
}

/// GAP K9: the `\ceil` of a partial `findString` of a digest or of a partial `Bytes2String` of a
/// symbolic `B`, KEVM's hex parse's shape, simplifies to itself alone: the definedness of the
/// argument, which its text states wherever `B` is defined, is no obligation left beside it.
/// Before K9 the expansion of the `\ceil` stated `\ceil(Keccak256(B))` beside it again, the pass
/// over that conjunction discharged it and was left with the `\ceil` alone, which is the same
/// simplification, and the two recurred until the iteration limit. The parent is now a partial
/// `String2Bytes`, which stays undecided on a symbolic string: `findString` has since a row of
/// the host hook-domain table and is defined at these arguments
/// (`a_hook_whose_text_gives_every_argument_a_value_is_defined_on_symbolic_arguments`), so a
/// `findString` parent no longer tests the recurrence (moved by HOOKDOMAIN).
#[test]
fn a_defined_argument_ends_the_definedness_of_its_partial_parent() {
    let syntax = parse_definition(SYMBOLIC_DEFINEDNESS).expect("the fixture parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("it internalizes");
    for argument in [
        "pkec{}(B:SortBytes{})",
        "pb2s{}(B:SortBytes{})",
        "pkec{}(pkraw{}(B:SortBytes{}))",
    ] {
        let source = format!("ps2b{{}}({argument})");
        assert_eq!(
            definedness(&definition, &source, EvaluationMode::Proof),
            Predicate::Ceil(internal_term(&definition, &source)),
            "{source}"
        );
    }
}

/// The `\ceil` of `source` simplified under `known_predicates` in proof mode, with the default
/// budget.
fn definedness_under(
    definition: &BackendDefinition,
    source: &str,
    known_predicates: &[Predicate],
) -> Predicate {
    let predicate = Predicate::Ceil(internal_term(definition, source));
    with_evaluation(EvaluationMode::Proof, || {
        unstopped::simplify_predicate_with_solver(
            definition,
            &predicate,
            known_predicates,
            SimplificationOptions::default(),
            &NoSolver,
        )
        .expect("the definedness simplifies")
    })
}

/// GAP K10: the `\ceil` of a partial application whose expansion keeps a member that its further
/// pass discharges because the `\ceil` itself, a sibling there, states the member's subject
/// defined. `ps2b(skec(pkec(B)))` expands to itself and `\ceil(skec(pkec(B)))`
/// (`\ceil(pkec(B))` holds by its hook's text and is dropped, K9); the pass discharges
/// `\ceil(skec(pkec(B)))` under the sibling `\ceil(ps2b(..))`, whose expansion beside it still
/// held `\ceil(pkec(B))`, and is left with the `\ceil` alone. The same with an argument the
/// known predicates state defined (`skec(S)` under `\ceil(ps2b(skec(S)))`). Before K10 the pass
/// simplified the `\ceil` alone again, which expanded it to the same members, and the two
/// recurred until the iteration limit (the native stack under `kore-simplify`'s unbounded one).
/// The parent is now a partial `String2Bytes` (`ps2b`), which stays undecided on a symbolic
/// string, in place of `findString`, which has since a row of the host hook-domain table and is
/// defined at defined arguments (moved by HOOKDOMAIN; the pin's point is a partial parent).
#[test]
fn a_member_its_parent_states_defined_ends_the_further_pass() {
    let syntax = parse_definition(SYMBOLIC_DEFINEDNESS).expect("the fixture parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("it internalizes");
    let find = |argument: &str| format!("ps2b{{}}({argument})");
    let digest = find("skec{}(pkec{}(B:SortBytes{}))");
    assert_eq!(
        definedness_under(&definition, &digest, &[]),
        Predicate::Ceil(internal_term(&definition, &digest)),
    );
    let nested = find("skec{}(skec{}(S:SortString{}))");
    let known = [Predicate::Ceil(internal_term(
        &definition,
        "ps2b{}(skec{}(S:SortString{}))",
    ))];
    assert_eq!(
        definedness_under(&definition, &nested, &known),
        Predicate::Ceil(internal_term(&definition, &nested)),
    );
}

/// GAP K10: a conditional ceil equation on `fun` whose condition the known predicates state,
/// written as an axiom (a `simplification` ceil claim at the unhooked `fun` is withheld,
/// kk:t217-simp-ens).
const CONDITIONAL_CEIL: &str = r#"[]
module MAIN
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortKey{} [hasDomainValues{}()]
  sort SortValue{} [hasDomainValues{}()]
  sort SortKItem{} []
  symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
  axiom{R} \exists{R}(
    Value:SortKItem{},
    \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortKey{}, SortKItem{}}(From:SortKey{}))
  ) [subsort{SortKey{}, SortKItem{}}()]
  axiom{R} \exists{R}(
    Value:SortKItem{},
    \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortValue{}, SortKItem{}}(From:SortValue{}))
  ) [subsort{SortValue{}, SortKItem{}}()]
  hooked-sort SortMap{}
    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
  hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{}
    [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
  symbol isFun{}(SortInt{}) : SortBool{} [function{}(), total{}()]
  symbol fun{}(SortInt{}) : SortInt{} [function{}()]
  symbol funMap{}(SortInt{}) : SortMap{} [function{}()]
  symbol outer{}(SortInt{}) : SortInt{} [function{}()]
  axiom{R, Q} \implies{R}(
    \equals{SortBool{}, R}(isFun{}(X:SortInt{}), \dv{SortBool{}}("true")),
    \equals{Q, R}(\ceil{SortInt{}, Q}(fun{}(X:SortInt{})), \and{Q}(\top{Q}(), \top{Q}()))
  ) [label{}("ceil-fun")]
  axiom{R, Q} \implies{R}(
    \equals{SortBool{}, R}(isFun{}(X:SortInt{}), \dv{SortBool{}}("true")),
    \equals{Q, R}(\ceil{SortMap{}, Q}(funMap{}(X:SortInt{})), \and{Q}(\top{Q}(), \top{Q}()))
  ) [label{}("ceil-fun-map")]
endmodule []"#;

/// GAP K10: a member of the expansion that a conditional ceil equation decides under the known
/// predicates: `\ceil(outer(fun(X)))` expands to itself and `\ceil(fun(X))`, which the pass
/// decides by `ceil-fun` under `isFun(X) = true`; and the definedness of a map with an entry
/// beside an opaque `funMap(X)`, whose expansion is the key's absence from it (no membership
/// function is declared) and `\ceil(funMap(X))`, decided the same way. Each pass was left with
/// the atom alone (the `\ceil`; the absence, after the member that precedes it in the same
/// round) and, before K10, simplified it again, recurring until the iteration limit.
#[test]
fn a_member_a_conditional_ceil_equation_decides_ends_the_further_pass() {
    let syntax = parse_definition(CONDITIONAL_CEIL).expect("the fixture parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("it internalizes");
    let known = [Predicate::Equals(
        internal_term(&definition, "isFun{}(X:SortInt{})"),
        internal_term(&definition, r#"\dv{SortBool{}}("true")"#),
    )];
    let nested = "outer{}(fun{}(X:SortInt{}))";
    assert_eq!(
        definedness_under(&definition, nested, &known),
        Predicate::Ceil(internal_term(&definition, nested)),
    );
    // The library Map (key and value declared at `KItem`): at a Map sort of the text's own the
    // item's value would rest on the reading `hook-carries` of hook-at-declared-sort
    // (kk:t207-hook-result-sort (7)), which this recurrence is not about.
    let key = "inj{SortKey{}, SortKItem{}}(K:SortKey{})";
    let map = format!(
        r#"mapConcat{{}}(mapItem{{}}({key}, inj{{SortValue{{}}, SortKItem{{}}}}(\dv{{SortValue{{}}}}("1"))), funMap{{}}(X:SortInt{{}}))"#
    );
    // The key's absence from the opaque rest, kept as it is: the member `\ceil(funMap(X))` the
    // pass decided is gone.
    let absence = definedness_under(&definition, &map, &known);
    let Predicate::Absent(atom) = &absence else {
        panic!("not an absence: {absence:?}");
    };
    assert_eq!(atom.key(), &internal_term(&definition, key));
    assert_eq!(
        atom.rest(),
        &internal_term(&definition, "funMap{}(X:SortInt{})")
    );
}

/// GAP K10: a map-key disequality, a member of the expansion of `\ceil(outer(M))`, that a
/// predicate equation decides: `X +Int 1` and `X +Int 2` are not shown apart, so the expansion
/// states `\not(X +Int 1 = X +Int 2)`, and `different-offsets` refutes the equality in the
/// pass. Before K10 the pass was left with the `\ceil` alone and recurred as above.
#[test]
fn a_map_key_disequality_a_predicate_equation_decides_ends_the_further_pass() {
    let syntax = parse_definition(
        r#"[]
module MAIN
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortValue{} [hasDomainValues{}()]
  sort SortKItem{} []
  symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
  axiom{R} \exists{R}(
    Value:SortKItem{},
    \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{}))
  ) [subsort{SortInt{}, SortKItem{}}()]
  axiom{R} \exists{R}(
    Value:SortKItem{},
    \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortValue{}, SortKItem{}}(From:SortValue{}))
  ) [subsort{SortValue{}, SortKItem{}}()]
  hooked-sort SortMap{}
    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
  hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{}
    [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
  hooked-symbol add{}(SortInt{}, SortInt{}) : SortInt{}
    [function{}(), total{}(), hook{}("INT.add")]
  symbol outer{}(SortMap{}) : SortInt{} [function{}()]
  axiom{R, Q} \implies{R}(
    \not{R}(\equals{SortInt{}, R}(J:SortInt{}, K:SortInt{})),
    \equals{Q, R}(
      \equals{SortInt{}, Q}(add{}(I:SortInt{}, J:SortInt{}), add{}(I:SortInt{}, K:SortInt{})),
      \and{Q}(\bottom{Q}(), \top{Q}())
    )
  ) [label{}("different-offsets"), simplification{}()]
endmodule []"#,
    )
    .expect("the fixture parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("it internalizes");
    // The library Map (key and value declared at `KItem`), as in
    // `a_member_a_conditional_ceil_equation_decides_ends_the_further_pass`.
    let entry = |offset: i64| {
        format!(
            r#"mapItem{{}}(inj{{SortInt{{}}, SortKItem{{}}}}(add{{}}(X:SortInt{{}}, \dv{{SortInt{{}}}}("{offset}"))), inj{{SortValue{{}}, SortKItem{{}}}}(\dv{{SortValue{{}}}}("1")))"#
        )
    };
    let source = format!("outer{{}}(mapConcat{{}}({}, {}))", entry(1), entry(2));
    assert_eq!(
        definedness_under(&definition, &source, &[]),
        Predicate::Ceil(internal_term(&definition, &source)),
    );
}

/// GAP K10: a deferred atom of the expansion that its own arm decides: `#if` never evaluates the
/// branch `X /Int 2`, so the expansion of `\ceil(outer(#if C #then X /Int 2 #else 0 #fi))` is
/// itself and the deferred definedness of the branch, which `crate::deferred` establishes in
/// the pass by `ceil-div` with `2 =/=Int 0` decided by its hook. Before K10 the pass was left
/// with the `\ceil` alone and recurred as above.
#[test]
fn a_deferred_member_its_own_arm_decides_ends_the_further_pass() {
    let syntax = parse_definition(
        r#"[]
module MAIN
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-symbol tdiv{}(SortInt{}, SortInt{}) : SortInt{}
    [function{}(), hook{}("INT.tdiv"), smt-hook{}("div")]
  hooked-symbol neInt{}(SortInt{}, SortInt{}) : SortBool{}
    [function{}(), total{}(), hook{}("INT.ne"), smt-hook{}("distinct")]
  hooked-symbol ite{}(SortBool{}, SortInt{}, SortInt{}) : SortInt{}
    [function{}(), total{}(), hook{}("KEQUAL.ite")]
  symbol outer{}(SortInt{}) : SortInt{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{R, R}(
    \ceil{SortInt{}, R}(tdiv{}(I1:SortInt{}, I2:SortInt{})),
    \and{R}(
      \equals{SortBool{}, R}(neInt{}(I2:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")),
      \top{R}())))
    [label{}("ceil-div"), simplification{}()]
endmodule []"#,
    )
    .expect("the fixture parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("it internalizes");
    let source = r#"outer{}(ite{}(C:SortBool{}, tdiv{}(X:SortInt{}, \dv{SortInt{}}("2")), \dv{SortInt{}}("0")))"#;
    assert_eq!(
        definedness_under(&definition, source, &[]),
        Predicate::Ceil(internal_term(&definition, source)),
    );
}

/// GAP K2: partial and `total` symbols hooked at a scoped site (`decodeBytes`), at the settled
/// point string2int-off-syntax (`String2Int`), at the settled no value of kk:t174-chr-off-range
/// (`ordChar`, `chrChar`), and `replaceAtBytes`.
const OUTSIDE_BOTTOMS: &str = r#"[]
module MAIN
  sort SortK{} []
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
  hooked-symbol ord{}(SortString{}) : SortInt{} [function{}(), hook{}("STRING.ord")]
  hooked-symbol totalOrd{}(SortString{}) : SortInt{}
    [function{}(), total{}(), hook{}("STRING.ord")]
  hooked-symbol s2i{}(SortString{}) : SortInt{} [function{}(), hook{}("STRING.string2int")]
  hooked-symbol totalS2i{}(SortString{}) : SortInt{}
    [function{}(), total{}(), hook{}("STRING.string2int")]
  hooked-symbol chr{}(SortInt{}) : SortString{} [function{}(), hook{}("STRING.chr")]
  hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
  hooked-symbol rep{}(SortBytes{}, SortInt{}, SortBytes{}) : SortBytes{}
    [function{}(), hook{}("BYTES.replaceAt")]
  hooked-symbol dec{}(SortString{}, SortBytes{}) : SortString{}
    [function{}(), hook{}("BYTES.decodeBytes")]
  hooked-symbol totalDec{}(SortString{}, SortBytes{}) : SortString{}
    [function{}(), total{}(), hook{}("BYTES.decodeBytes")]
endmodule []"#;

/// GAP K2: where a partial hook's description covers only some arguments, `\bottom` and every
/// value are models outside them. `decodeBytes("UTF-8", "\xff")` is no such site now: an
/// ill-formed sequence is kk:t541-decodebytes-ill-formed's point at every declaration, and
/// outside a run's reading scope its `\ceil` is neither true nor false in either mode (moved:
/// false in an execution, which took k-rust's scoped `\bottom`; cause: DECPART). At the `total`
/// `totalDec` the application is defined on every route.
///
/// Moved: `String2Int("x")` was the scoped site here, its `\ceil` neither true nor false in a
/// proof; off INT's syntax it has no value in every model
/// (kk:t466-string-int-conversions-off-syntax, point string2int-off-syntax, settled), so its
/// `\ceil` is false in both evaluation modes, and `decodeBytes` stands for the scoped site.
///
/// `ordChar("ab")` and `chrChar(-1)` have no value (kk:t174-chr-off-range, settled), so their
/// `\ceil` is false on every route, at the `total` `totalOrd` too, whose declaration the text
/// contradicts there. Moved: they were kk:t174's registry row, whose `\ceil` outside a run's
/// reading scope was neither true nor false, and `totalOrd("ab")` stood for the defined
/// `total` application at a scoped site (cause: CHRROWS). `totalS2i("x")` stood for it next;
/// with string2int-off-syntax settled its no value is stated, so the `total` declaration is
/// contradicted there too and its `\ceil` is false on every route, and the `total`
/// `totalDec("UTF-8", "\xff")` stands for the defined application at the scoped site (cause:
/// the CHRROWS, PENDROWS co-land). `replaceAtBytes` at the end of its `Bytes` is the open point
/// replaceat-end-bound (kk:t178-replaceat-end-bound): outside a run's reading scope, as here,
/// it takes no reading, and its `\ceil` is neither true nor false in either evaluation mode
/// (the end bound was true by AM-7). `replaceAtBytes` at a negative index
/// whose end is an index is the open point bytes-negative-start
/// (kk:t447-replaceat-memset-negative-start), no longer an `outside-domain` `\bottom`: it was
/// refused while the entry had no registry row; its parameter is now named (default `no-value`,
/// which only a default-mode run takes), so outside a run its `\ceil` is neither true nor false
/// in either evaluation mode too.
#[test]
fn a_bottom_outside_a_described_domain_is_of_unknown_definedness_outside_an_execution() {
    let syntax = parse_definition(OUTSIDE_BOTTOMS).expect("the fixture parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("it internalizes");
    let string = |value: &str| format!(r#"\dv{{SortString{{}}}}("{value}")"#);
    let rep = |index: i64| {
        format!(
            r#"rep{{}}(\dv{{SortBytes{{}}}}("\x01\x02\x03"), \dv{{SortInt{{}}}}("{index}"), \dv{{SortBytes{{}}}}("\x00\x00"))"#
        )
    };
    // `replaceAtBytes` short of the end is defined, and at an end past the length or below 0 it
    // has no value, on every route.
    for (index, defined) in [
        (0, Predicate::True),
        (2, Predicate::False),
        (-3, Predicate::False),
    ] {
        for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
            assert_eq!(
                definedness(&definition, &rep(index), mode),
                defined,
                "{index} {mode:?}"
            );
        }
    }
    for source in [
        format!("ord{{}}({})", string("ab")),
        format!("totalOrd{{}}({})", string("ab")),
        r#"chr{}(\dv{SortInt{}}("-1"))"#.to_owned(),
    ] {
        for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
            assert_eq!(
                definedness(&definition, &source, mode),
                Predicate::False,
                "{source} {mode:?}"
            );
        }
    }
    for source in [rep(1), rep(-1)] {
        for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
            let unknown = definedness(&definition, &source, mode);
            assert!(
                !matches!(unknown, Predicate::True | Predicate::False),
                "{source} {mode:?}: {unknown:?}"
            );
        }
    }
    for settled in [
        format!("s2i{{}}({})", string("x")),
        format!("totalS2i{{}}({})", string("x")),
    ] {
        for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
            assert_eq!(
                definedness(&definition, &settled, mode),
                Predicate::False,
                "{settled} {mode:?}"
            );
        }
    }
    // The partial `dec` at an ill-formed sequence is the open point decodebytes-ill-formed-input
    // (kk:t541-decodebytes-ill-formed), read at every declaration: outside a run's reading scope
    // it takes no reading, so its `\ceil` is neither true nor false in either evaluation mode.
    // Moved: an execution took the scoped `outside-domain` `\bottom` there, `\ceil` false
    // (cause: DECPART).
    let point = format!(
        r#"dec{{}}({}, \dv{{SortBytes{{}}}}("\xff"))"#,
        string("UTF-8")
    );
    for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
        let unknown = definedness(&definition, &point, mode);
        assert!(
            !matches!(unknown, Predicate::True | Predicate::False),
            "{point} {mode:?}: {unknown:?}"
        );
    }
    let total = format!(
        r#"totalDec{{}}({}, \dv{{SortBytes{{}}}}("\xff"))"#,
        string("UTF-8")
    );
    for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
        assert_eq!(
            definedness(&definition, &total, mode),
            Predicate::True,
            "{mode:?}"
        );
        assert_eq!(
            definedness(&definition, &format!("ord{{}}({})", string("a")), mode),
            Predicate::True,
            "{mode:?}"
        );
    }
}

/// `decodeBytes` declared `function{}()` and `functional{}()` and not `total{}()`, with no
/// written one-value sentence: its totality rests on `functional{}()` alone, kk:t397's reading
/// `functional-axiom`. The dispatch hands that totality to the evaluation unasked, and it is
/// asked only where the outcome depends on it: at `\xff`, outside the arguments the hook's
/// description covers, whether the application has a value is the declaration's; at `a`, the
/// description gives the value in every reading.
#[test]
fn a_totality_resting_on_functional_alone_is_asked_only_where_the_outcome_depends_on_it() {
    use k_rust_backend::open_point::{OpenPoint, ParameterReading, ReadingMode, ReadingScope};
    let source = OUTSIDE_BOTTOMS.replace(
        "endmodule []",
        "hooked-symbol funcDec{}(SortString{}, SortBytes{}) : SortString{}\n    [function{}(), functional{}(), hook{}(\"BYTES.decodeBytes\")]\nendmodule []",
    );
    let syntax = parse_definition(&source).expect("the fixture parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("it internalizes");
    let application = |bytes: &str| {
        internal_term(
            &definition,
            &format!(
                r#"funcDec{{}}(\dv{{SortString{{}}}}("UTF-8"), \dv{{SortBytes{{}}}}("{bytes}"))"#
            ),
        )
    };
    let reading = ParameterReading {
        parameter: "functional-attribute-meaning",
        reading: "functional-axiom",
    };
    let simplify = |term: &Term| {
        let _ =
            k_rust_backend::simplify::simplify(&definition, term, SimplificationOptions::default());
    };
    // Where the declaration decides the outcome, a default-mode scope takes the reading and
    // records it, beside decodebytes-ill-formed-input's `no-value`, the decided row the claimed
    // one value makes the evaluator read (ruling REACH), whose no value the one value then meets;
    // a strict scope stops at that row first. Moved: the evaluator gave the scoped `\bottom` and
    // read no row, the default scope recording `functional-axiom` alone and the strict scope
    // stopping at t397's point.
    let outside = application(r"\xff");
    {
        let scope = ReadingScope::enter(ReadingMode::Default);
        simplify(&outside);
        assert_eq!(
            scope.readings(),
            [
                ParameterReading {
                    parameter: "decodebytes-ill-formed-input",
                    reading: "no-value",
                },
                reading
            ]
        );
        assert_eq!(scope.opened(), None);
    }
    {
        let scope = ReadingScope::enter(ReadingMode::Strict);
        simplify(&outside);
        assert_eq!(
            scope.opened(),
            Some(OpenPoint::DECODEBYTES_ILL_FORMED_INPUT.into())
        );
    }
    // Where the description gives the value, the same symbol's totality does not matter: no
    // mode records or stops at it. The contrast differs only in the argument.
    let inside = application("a");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let scope = ReadingScope::enter(mode);
        let simplified =
            unstopped::simplify(&definition, &inside, SimplificationOptions::default())
                .expect("the application simplifies");
        assert!(
            matches!(simplified.term.kind(), TermKind::DomainValue { .. }),
            "{mode:?}: {:?}",
            simplified.term
        );
        assert!(scope.readings().is_empty(), "{mode:?}");
        assert_eq!(scope.opened(), None, "{mode:?}");
    }
}

/// `vals(\and(ListItem(V), Rest)) => got(V, Rest)`: a rewrite rule whose left side is an `as`
/// pattern on a list, the form kompile gives `vals(ListItem(V) #as _)`, and `ev`, a function
/// whose one equation gives `vals(ListItem(X))` for an argument that is a list of at least one
/// item `X`.
#[cfg(feature = "z3")]
fn as_pattern_definition() -> BackendDefinition {
    let rule = r#"
  sort SortS{} []
  symbol vals{}(SortList{}) : SortS{} [constructor{}(), functional{}()]
  symbol got{}(SortKItem{}, SortList{}) : SortS{} [constructor{}(), functional{}()]
  axiom{} \rewrites{SortS{}}(
      \and{SortS{}}(
          vals{}(\and{SortList{}}(LblListItem{}(VarV:SortKItem{}), VarRest:SortList{})),
          \top{SortS{}}()),
      \and{SortS{}}(got{}(VarV:SortKItem{}, VarRest:SortList{}), \top{SortS{}}())
  ) [label{}("vals-one")]
  symbol ev{}(SortList{}) : SortS{} [function{}()]
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortList{}, R}(X0:SortList{},
          Lbl'Unds'List'Unds'{}(LblListItem{}(VarX:SortKItem{}), VarR:SortList{})), \top{R}())),
      \equals{SortS{}, R}(ev{}(X0:SortList{}),
          \and{SortS{}}(vals{}(LblListItem{}(VarX:SortKItem{})), \top{SortS{}}()))
  ) [label{}("ev-first")]
endmodule []"#;
    let source = FIXTURE.replace("endmodule []", rule);
    let syntax = parse_definition(&source).expect("the as-pattern fixture parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the as-pattern fixture internalizes")
}

/// The leaves of an execution of the variable-free `source` with Z3, as krun runs one.
#[cfg(feature = "z3")]
fn executed(
    definition: &BackendDefinition,
    source: &str,
) -> Vec<k_rust_backend::rewrite::ExecutionLeaf> {
    let term = internal_term(definition, source);
    assert!(term.attributes().variables.is_empty(), "{source}");
    let solver = k_rust_backend::smt::Z3Solver::new(definition).expect("Z3 starts");
    execute_with_solver_and_observer(
        definition,
        Pattern {
            term,
            constraints: Vec::new(),
        },
        ExecutionOptions {
            max_depth: 4,
            ..ExecutionOptions::default()
        },
        &solver,
        |_| {},
    )
    .leaves
}

/// A rule's left side `vals(\and(ListItem(V), Rest))` against a variable-free configuration.
///
/// Where the subject evaluates to a list of one item (`vals(ListItem(7))`, `keys_list` of a
/// one-key map, which every order lists alike, and `ev(ListItem(7))`, which `ev-first` evaluates
/// to `vals(ListItem(7))` first), the rule applies and binds both conjuncts' variables.
///
/// `keys_list` of a two-key map lists its keys in an order the text leaves open
/// (kk:t451-collection-member-order), so it stays an application, and whether it is one
/// `ListItem` is not decided. Under `ev`, whose one equation cannot decide that argument,
/// `ev(...)` stays an application too, and nothing of `vals(...)` is matched against it: `V`
/// and `Rest` are bound by no part of the subject. The configuration denotes one state, so some
/// values would bind them wherever the rule applies; that the match leaves them unbound says
/// only that the matcher has not decided whether the unevaluated `ev(...)` is a `vals(...)`.
/// The attempt is an undecided match naming that subject, never a match that reaches the
/// rule's instantiation with its variables unbound. The contrast, `vals` straight over the same
/// listing, differs only in the unevaluated application's head: the variable conjunct binds
/// `Rest` there, and the undecided pair is `ListItem(V)` against the listing.
#[cfg(feature = "z3")]
#[test]
fn an_unevaluated_subject_of_an_as_pattern_is_an_undecided_match_naming_it() {
    use k_rust_backend::{
        rewrite::{HaltReason, IndeterminateReason},
        term::Variable,
    };
    let definition = as_pattern_definition();
    for source in [
        format!("vals{{}}(LblListItem{{}}({}))", int(7)),
        format!("vals{{}}(keysList{{}}({}))", map(&[7])),
        format!("ev{{}}(LblListItem{{}}({}))", int(7)),
    ] {
        let leaves = executed(&definition, &source);
        let [leaf] = leaves.as_slice() else {
            panic!("{source}: expected one leaf: {leaves:#?}");
        };
        let expected = internal_term(
            &definition,
            &format!("got{{}}({}, LblListItem{{}}({}))", int(7), int(7)),
        );
        assert_eq!(leaf.pattern.term, expected, "{source}: {leaf:#?}");
        assert_eq!(leaf.depth, 1, "{source}");
    }

    let names = |variables: &mut dyn Iterator<Item = &Variable>| {
        let mut names = variables
            .map(|variable| variable.name.to_string())
            .collect::<Vec<_>>();
        names.sort();
        names
    };
    let undecided = |source: &str| {
        let leaves = executed(&definition, source);
        let [leaf] = leaves.as_slice() else {
            panic!("{source}: expected one halted leaf: {leaves:#?}");
        };
        assert_eq!(leaf.depth, 0, "{source}");
        let HaltReason::Indeterminate(reason) = &leaf.halt_reason else {
            panic!("{source}: expected an indeterminate halt: {leaf:#?}");
        };
        let IndeterminateReason::Match {
            rule_id,
            substitution,
            remainder,
        } = reason
        else {
            panic!("{source}: expected an undecided match: {reason:#?}");
        };
        assert_eq!(rule_id, "vals-one", "{source}");
        (substitution.clone(), remainder.clone())
    };

    let listing = format!("keysList{{}}({})", map(&[1, 2]));
    let source = format!("vals{{}}({listing})");
    let (substitution, remainder) = undecided(&source);
    assert_eq!(
        names(&mut substitution.keys()),
        ["Rule#VarRest"],
        "{source}"
    );
    let listing_term = internal_term(&definition, &listing);
    assert!(
        remainder
            .iter()
            .any(|(_, subject)| *subject == listing_term),
        "{source}: {remainder:#?}"
    );

    let source = format!("ev{{}}({listing})");
    let (substitution, remainder) = undecided(&source);
    assert!(
        names(&mut substitution.keys()).is_empty(),
        "{source}: {substitution:#?}"
    );
    let subject = internal_term(&definition, &source);
    let [(rule_side, named)] = remainder.as_slice() else {
        panic!("{source}: expected one undecided pair: {remainder:#?}");
    };
    assert_eq!(*named, subject, "{source}");
    assert_eq!(
        names(&mut rule_side.attributes().variables.iter()),
        ["Rule#VarRest", "Rule#VarV"],
        "{source}"
    );
}
