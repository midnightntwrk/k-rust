//! Hookless literals: the parameter `hookless-token-literal` (kk:t440-hookless-token-dv).
//!
//! A domain value of a sort declared with `hasDomainValues{}()` and no hook, `\dv{SortKey{}}`,
//! denotes what the text leaves open: that two of different texts are apart is sentence (a) of
//! the entry, and that each is one element sentence (b). A step whose outcome rests on either
//! stops in a strict run (`open(hookless-token-literal)`), and in a default-mode run takes the
//! registry default `distinct-elements` and records it. Each negative test has a contrast that
//! differs only in its cause: the same text at a hooked `Int` key, or a pair that a reading-free
//! position separates.

use k_rust_backend::definition::{BackendDefinition, DefinitionError};
use k_rust_backend::evaluation::EvaluationMode;
use k_rust_backend::open_point::{OpenPoint, ReadingMode};
use k_rust_backend::rewrite::{
    ExecutionOptions, ExecutionResult, HaltReason, IndeterminateReason, Pattern, execute,
};
use k_rust_backend::simplify::SimplificationError;
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

const POINT: OpenPoint = OpenPoint::HOOKLESS_TOKEN_LITERAL;
const DISTINCT: (&str, &str) = ("hookless-token-literal", "distinct-elements");

const PRELUDE: &str = r#"
  sort SortKItem{} []
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  sort SortKey{} [hasDomainValues{}()]
  hooked-sort SortOdd{} [hook{}("ODD.Odd"), hasDomainValues{}()]
  sort SortP{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{})))
      [subsort{SortInt{}, SortKItem{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortKey{}, SortKItem{}}(From:SortKey{})))
      [subsort{SortKey{}, SortKItem{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortOdd{}, SortKItem{}}(From:SortOdd{})))
      [subsort{SortOdd{}, SortKItem{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortP{}, SortKItem{}}(From:SortP{})))
      [subsort{SortP{}, SortKItem{}}()]
  symbol pair{}(SortInt{}, SortKey{}) : SortP{} [constructor{}(), functional{}(), injective{}()]

  hooked-sort SortMap{}
    [hook{}("MAP.Map"), unit{}(Lbl'Stop'Map{}()), element{}(Lbl'UndsPipe'-'-GT-Unds'{}()),
     concat{}(Lbl'Unds'Map'Unds'{}())]
  hooked-symbol Lbl'Stop'Map{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol Lbl'UndsPipe'-'-GT-Unds'{}(SortKItem{}, SortKItem{}) : SortMap{}
    [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol Lbl'Unds'Map'Unds'{}(SortMap{}, SortMap{}) : SortMap{}
    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
  hooked-symbol inKeys{}(SortKItem{}, SortMap{}) : SortBool{}
    [function{}(), total{}(), hook{}("MAP.in_keys")]
  hooked-symbol eqK{}(SortKItem{}, SortKItem{}) : SortBool{}
    [function{}(), total{}(), hook{}("KEQUAL.eq")]

  sort SortC{} []
  symbol done{}(SortBool{}) : SortC{} [constructor{}()]
  symbol doneM{}(SortMap{}) : SortC{} [constructor{}()]
  symbol inK{}(SortKItem{}, SortMap{}) : SortC{} [constructor{}()]
  symbol eq{}(SortKItem{}, SortKItem{}) : SortC{} [constructor{}()]
  symbol atK{}(SortKey{}) : SortC{} [constructor{}()]
  symbol atI{}(SortInt{}) : SortC{} [constructor{}()]
  symbol chk{}(SortKey{}) : SortC{} [constructor{}()]
"#;

/// The rules of the tests: `inK(K, M) => done(inKeys(K, M))`, `eq(X, Y) => done(X ==K Y)`, each
/// variable used once on the right-hand side.
const RULES: &str = r#"
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(inK{}(K:SortKItem{}, M:SortMap{}), \top{SortC{}}()),
      done{}(inKeys{}(K:SortKItem{}, M:SortMap{}))) [label{}("in")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(eq{}(X:SortKItem{}, Y:SortKItem{}), \top{SortC{}}()),
      done{}(eqK{}(X:SortKItem{}, Y:SortKItem{}))) [label{}("eq")]
"#;

fn definition(axioms: &str) -> BackendDefinition {
    let source = format!("[]\nmodule MAIN\n{PRELUDE}\n{RULES}\n{axioms}\nendmodule []\n");
    let syntax = parse_definition(&source).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
}

fn key(text: &str) -> String {
    format!(r#"inj{{SortKey{{}}, SortKItem{{}}}}(\dv{{SortKey{{}}}}("{text}"))"#)
}

fn int(value: i64) -> String {
    format!(r#"inj{{SortInt{{}}, SortKItem{{}}}}(\dv{{SortInt{{}}}}("{value}"))"#)
}

fn odd(text: &str) -> String {
    format!(r#"inj{{SortOdd{{}}, SortKItem{{}}}}(\dv{{SortOdd{{}}}}("{text}"))"#)
}

fn binding(key: &str, value: &str) -> String {
    format!("Lbl'UndsPipe'-'-GT-Unds'{{}}({key}, {value})")
}

fn concat(left: &str, right: &str) -> String {
    format!("Lbl'Unds'Map'Unds'{{}}({left}, {right})")
}

fn pair(number: i64, text: &str) -> String {
    format!(
        r#"inj{{SortP{{}}, SortKItem{{}}}}(pair{{}}(\dv{{SortInt{{}}}}("{number}"), \dv{{SortKey{{}}}}("{text}")))"#
    )
}

fn run_in(
    definition: &BackendDefinition,
    initial: &str,
    mode: ReadingMode,
    evaluation: EvaluationMode,
) -> ExecutionResult {
    execute(
        definition,
        Pattern {
            term: internal_term(definition, initial),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            evaluation,
            ..ExecutionOptions::default()
        },
    )
}

fn run(definition: &BackendDefinition, initial: &str, mode: ReadingMode) -> ExecutionResult {
    run_in(definition, initial, mode, EvaluationMode::Execution)
}

/// One leaf: its term as the internal term prints, its readings, and the open point it halted
/// at, before a step or in the simplification of its state.
type Leaf = (String, Vec<(&'static str, &'static str)>, Option<OpenPoint>);

fn leaves(result: &ExecutionResult) -> Vec<Leaf> {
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
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint { point, .. })
                    | HaltReason::Simplification(SimplificationError::OpenPoint {
                        point, ..
                    }) => Some(*point),
                    _ => None,
                },
            )
        })
        .collect()
}

fn printed(definition: &BackendDefinition, source: &str) -> String {
    format!("{:?}", internal_term(definition, source))
}

/// The step from `start` rests on the point: a strict run stops before it, taking no reading,
/// and a default-mode run reaches `end`, recording `distinct-elements`.
fn assert_reads(definition: &BackendDefinition, start: &str, end: &str) {
    assert_eq!(
        leaves(&run(definition, start, ReadingMode::Strict)),
        [(printed(definition, start), vec![], Some(POINT))],
        "{start}: strict"
    );
    assert_eq!(
        leaves(&run(definition, start, ReadingMode::Default)),
        [(printed(definition, end), vec![DISTINCT], None)],
        "{start}: default"
    );
}

/// The step from `start` rests on no reading: both modes reach `end` and record nothing.
fn assert_decided(definition: &BackendDefinition, start: &str, end: &str) {
    for mode in [ReadingMode::Strict, ReadingMode::Default] {
        assert_eq!(
            leaves(&run(definition, start, mode)),
            [(printed(definition, end), vec![], None)],
            "{start}: {mode:?}"
        );
    }
}

/// A key absent from a map whose keys are hookless literals of other texts (`MAP.in_keys`,
/// through the map hooks' absence check): sentence (a). The contrast is the same text at `Int`
/// keys, which the hook decides with no reading.
#[test]
fn a_key_absent_among_hookless_keys_reads_the_point() {
    let definition = definition("");
    assert_reads(
        &definition,
        &format!("inK{{}}({}, {})", key("k2"), binding(&key("k1"), &int(0))),
        r#"done{}(\dv{SortBool{}}("false"))"#,
    );
    assert_decided(
        &definition,
        &format!("inK{{}}({}, {})", int(2), binding(&int(1), &int(0))),
        r#"done{}(\dv{SortBool{}}("false"))"#,
    );
}

/// A key bound syntactically is found with no reading: `in_keys` of a bound key reads neither
/// sentence. Contrast to the absent key above, which differs only in the key's text.
#[test]
fn a_key_bound_syntactically_is_found_with_no_reading() {
    let definition = definition("");
    assert_decided(
        &definition,
        &format!("inK{{}}({}, {})", key("k1"), binding(&key("k1"), &int(0))),
        r#"done{}(\dv{SortBool{}}("true"))"#,
    );
}

/// `KEQUAL` of two hookless literals of different texts is `false` under sentence (a), and of a
/// literal with itself `true` under sentence (b): both read the point. Two `Int` literals decide
/// both with no reading.
#[test]
fn kequal_of_hookless_literals_reads_the_point_either_way() {
    let definition = definition("");
    let eq = |left: &str, right: &str| format!("eq{{}}({left}, {right})");
    let done = |value: &str| format!(r#"done{{}}(\dv{{SortBool{{}}}}("{value}"))"#);
    assert_reads(&definition, &eq(&key("k1"), &key("k2")), &done("false"));
    assert_reads(&definition, &eq(&key("k1"), &key("k1")), &done("true"));
    assert_decided(&definition, &eq(&int(1), &int(2)), &done("false"));
    assert_decided(&definition, &eq(&int(1), &int(1)), &done("true"));
}

/// Positional apartness: `pair(1, k1)` and `pair(2, k2)` are apart at their `Int` arguments, so
/// `KEQUAL` is `false` with no reading, though they also differ at hookless literals. The
/// contrast `pair(1, k1)` and `pair(1, k2)` differs only at the literals, and reads the point.
#[test]
fn a_reading_free_position_decides_before_a_hookless_one() {
    let definition = definition("");
    let eq = |left: &str, right: &str| format!("eq{{}}({left}, {right})");
    let done_false = r#"done{}(\dv{SortBool{}}("false"))"#;
    assert_decided(&definition, &eq(&pair(1, "k1"), &pair(2, "k2")), done_false);
    assert_reads(&definition, &eq(&pair(1, "k1"), &pair(1, "k2")), done_false);
}

/// A rule whose left side holds the literal `k1` attempted on `k2` fails only at the two
/// literals (sentence (a)): a strict run stops at the attempt, and a default-mode run records
/// the reading and finds no rule that applies. The contrast is the same rule at `Int` literals,
/// `1` against `2`, which fails with no reading.
#[test]
fn a_match_failing_only_at_hookless_literals_reads_the_point() {
    let definition = definition(
        r#"axiom{} \rewrites{SortC{}}(
            \and{SortC{}}(atK{}(\dv{SortKey{}}("k1")), \top{SortC{}}()),
            done{}(\dv{SortBool{}}("true"))) [label{}("k1")]
        axiom{} \rewrites{SortC{}}(
            \and{SortC{}}(atI{}(\dv{SortInt{}}("1")), \top{SortC{}}()),
            done{}(\dv{SortBool{}}("true"))) [label{}("one")]"#,
    );
    let start = r#"atK{}(\dv{SortKey{}}("k2"))"#;
    assert_eq!(
        leaves(&run(&definition, start, ReadingMode::Strict)),
        [(printed(&definition, start), vec![], Some(POINT))]
    );
    assert_eq!(
        leaves(&run(&definition, start, ReadingMode::Default)),
        [(printed(&definition, start), vec![DISTINCT], None)]
    );
    let contrast = r#"atI{}(\dv{SortInt{}}("2"))"#;
    for mode in [ReadingMode::Strict, ReadingMode::Default] {
        assert_eq!(
            leaves(&run(&definition, contrast, mode)),
            [(printed(&definition, contrast), vec![], None)],
            "{mode:?}"
        );
    }
}

/// A `requires` that holds because the literal it compares is the subject's, syntactically,
/// records nothing; one that fails at two literals of different texts rests on sentence (a) and
/// records the reading (a strict run stops at the attempt).
#[test]
fn a_requires_over_a_hookless_literal_reads_only_where_it_fails() {
    let definition = definition(
        r#"axiom{} \rewrites{SortC{}}(
            \and{SortC{}}(chk{}(K:SortKey{}),
                \equals{SortKey{}, SortC{}}(K:SortKey{}, \dv{SortKey{}}("k1"))),
            done{}(\dv{SortBool{}}("true"))) [label{}("chk")]"#,
    );
    assert_decided(
        &definition,
        r#"chk{}(\dv{SortKey{}}("k1"))"#,
        r#"done{}(\dv{SortBool{}}("true"))"#,
    );
    let failing = r#"chk{}(\dv{SortKey{}}("k2"))"#;
    assert_eq!(
        leaves(&run(&definition, failing, ReadingMode::Strict)),
        [(printed(&definition, failing), vec![], Some(POINT))]
    );
    assert_eq!(
        leaves(&run(&definition, failing, ReadingMode::Default)),
        [(printed(&definition, failing), vec![DISTINCT], None)]
    );
}

/// A map binding one hookless literal twice is `\bottom` only where the literal denotes at most
/// one element (sentence (b)): a strict run stops at the start's simplification, and a
/// default-mode run reads the point. The contrast, an `Int` key bound twice, is `\bottom` with
/// no reading.
#[test]
fn a_repeated_hookless_key_reads_the_point() {
    let definition = definition("");
    let repeated = |key: &str| {
        format!(
            "doneM{{}}({})",
            concat(&binding(key, &int(1)), &binding(key, &int(2)))
        )
    };
    let strict = leaves(&run(
        &definition,
        &repeated(&key("k1")),
        ReadingMode::Strict,
    ));
    assert!(
        strict
            .iter()
            .all(|(_, readings, point)| readings.is_empty() && *point == Some(POINT)),
        "{strict:#?}"
    );
    assert!(!strict.is_empty());
    let default = leaves(&run(
        &definition,
        &repeated(&key("k1")),
        ReadingMode::Default,
    ));
    let contrast = leaves(&run(&definition, &repeated(&int(7)), ReadingMode::Strict));
    assert_eq!(default.len(), contrast.len(), "{default:#?}\n{contrast:#?}");
    assert!(
        default
            .iter()
            .all(|(_, readings, point)| readings == &[DISTINCT] && point.is_none()),
        "{default:#?}"
    );
    assert!(
        contrast
            .iter()
            .all(|(_, readings, point)| readings.is_empty() && point.is_none()),
        "{contrast:#?}"
    );
}

/// Work that must hold in every reading (a `Proof` evaluation) takes no reading of the point
/// and does not stop: the comparison is left undecided. The contrast is the same comparison in
/// an execution, which a default-mode run decides and records.
#[test]
fn a_proof_evaluation_withholds_the_point() {
    let definition = definition("");
    let start = format!("eq{{}}({}, {})", key("k1"), key("k2"));
    for mode in [ReadingMode::Strict, ReadingMode::Default] {
        let proof = leaves(&run_in(&definition, &start, mode, EvaluationMode::Proof));
        assert!(
            proof
                .iter()
                .all(|(term, readings, point)| readings.is_empty()
                    && *point != Some(POINT)
                    && *term != printed(&definition, r#"done{}(\dv{SortBool{}}("false"))"#)),
            "{mode:?}: {proof:#?}"
        );
    }
    assert_eq!(
        leaves(&run(&definition, &start, ReadingMode::Default)),
        [(
            printed(&definition, r#"done{}(\dv{SortBool{}}("false"))"#),
            vec![DISTINCT],
            None
        )]
    );
}

/// No cache serves a default-mode decision to a strict run: on one definition, a default run
/// then a strict run of one start, the strict one stops (`open_point::answered`).
#[test]
fn a_strict_run_stops_after_a_default_one() {
    let definition = definition("");
    let start = format!("eq{{}}({}, {})", key("k1"), key("k2"));
    assert_eq!(
        leaves(&run(&definition, &start, ReadingMode::Default))[0].1,
        vec![DISTINCT]
    );
    assert_eq!(
        leaves(&run(&definition, &start, ReadingMode::Strict)),
        [(printed(&definition, &start), vec![], Some(POINT))]
    );
}

/// The scope is the hook (kk:t440-hookless-token-dv [ruling.kore] (3)): a sort with domain values
/// and a hook the backend does not know is outside it, and its literals are compared as before,
/// with no reading. The contrast, the same comparison at the hookless `SortKey`, reads the point
/// (`kequal_of_hookless_literals_reads_the_point_either_way`).
#[test]
fn a_sort_with_an_unknown_hook_is_outside_the_point() {
    let definition = definition("");
    let eq = |left: &str, right: &str| format!("eq{{}}({left}, {right})");
    assert_decided(
        &definition,
        &eq(&odd("a"), &odd("b")),
        r#"done{}(\dv{SortBool{}}("false"))"#,
    );
    assert_reads(
        &definition,
        &eq(&key("a"), &key("b")),
        r#"done{}(\dv{SortBool{}}("false"))"#,
    );
}

/// A domain value of a hookless sort with a sort argument is outside the point's scope, and the
/// backend builds no value of it, in either mode: its internalization refuses it with a named
/// error. The contrast is the same sort with a hook, whose domain value internalizes.
#[test]
fn a_hookless_domain_value_at_a_parametric_sort_is_refused() {
    let internalized = |declaration: &str| {
        let source = format!(
            "[]\nmodule MAIN\n  sort SortC{{}} []\n  {declaration}\n  \
             symbol c{{}}(SortBox{{SortC{{}}}}) : SortC{{}} [constructor{{}}()]\nendmodule []\n"
        );
        let definition =
            BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN").unwrap();
        let pattern =
            k_rust_kore::kore::parser::parse_pattern(r#"c{}(\dv{SortBox{SortC{}}}("a"))"#).unwrap();
        definition
            .admit_unverified(&pattern, &[])
            .internalize_term()
            .map(|_| ())
    };
    assert!(matches!(
        internalized("sort SortBox{S} [hasDomainValues{}()]"),
        Err(DefinitionError::HooklessParametricDomainValue { .. })
    ));
    assert!(
        internalized(r#"hooked-sort SortBox{S} [hasDomainValues{}(), hook{}("BOX.Box")]"#).is_ok()
    );
}
