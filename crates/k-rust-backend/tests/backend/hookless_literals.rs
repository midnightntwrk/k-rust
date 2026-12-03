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
use k_rust_backend::open_point::{OpenPoint, OpenPoints, ReadingMode};
use k_rust_backend::rewrite::{
    ExecutionOptions, ExecutionResult, HaltReason, IndeterminateReason, Pattern, execute,
};
use k_rust_backend::simplify::SimplificationError;
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{internal_term, with_constructor_axioms};

const POINT: OpenPoint = OpenPoint::HOOKLESS_TOKEN_LITERAL;
const DISTINCT: (&str, &str) = ("hookless-token-literal", "distinct-elements");
#[cfg(feature = "z3")]
const APPLIED_BLOCKS: (&str, &str) = ("rule-blocks-with-undefined-result", "applied-blocks");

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
    // kompile's no-confusion and injectivity sentences for the constructors, so a match or a
    // definedness question that fails only at hookless literals reads that point alone, not
    // kk:t396-ctor-attribute-alone as well.
    let syntax = with_constructor_axioms(parse_definition(&source).expect("the definition parses"));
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
type Leaf = (
    String,
    Vec<(&'static str, &'static str)>,
    Option<OpenPoints>,
);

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
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint {
                        points, ..
                    })
                    | HaltReason::Simplification(SimplificationError::OpenPoint {
                        points, ..
                    }) => Some(*points),
                    _ => None,
                },
            )
        })
        .collect()
}

fn printed(definition: &BackendDefinition, source: &str) -> String {
    format!("{:?}", internal_term(definition, source))
}

/// The value of the application `application` of a `total` hooked symbol, which the rule from
/// `start` writes as `wrap(application)`, rests on the point. The application is defined in
/// every reading, so the step applies in both modes: a strict run then stops when it simplifies
/// the step's result, the application left as written, taking no reading, and a default-mode
/// run reaches `end`, recording `distinct-elements`, and `one-value` for the count its path owes
/// ([`END_COUNT`]).
fn assert_reads(definition: &BackendDefinition, start: &str, stopped: &str, end: &str) {
    assert_eq!(
        leaves(&run(definition, start, ReadingMode::Strict)),
        [(
            printed(definition, stopped),
            vec![],
            Some(OpenPoints::from(POINT))
        )],
        "{start}: strict"
    );
    assert_eq!(
        leaves(&run(definition, start, ReadingMode::Default)),
        [(printed(definition, end), vec![END_COUNT, DISTINCT], None)],
        "{start}: default"
    );
}

/// kk:t400-ctor-functional's `one-value`, the count a path owes where its rule wrote an
/// application of a constructor no sentence gives one value (the rules' `done(..)`, `atK(..)`,
/// `atI(..)`). T400-END: a final leaf is an end, its state claimed reached, which rests on that
/// count, so a default-mode run records it there and a strict one stops there
/// ([`assert_decided`]). It is no reading of the hookless point these tests are about.
const END_COUNT: (&str, &str) = ("constructor-term-value-count", "one-value");

/// The step from `start` rests on no reading of the hookless point: both modes reach `end`. Only
/// the end's own count ([`END_COUNT`]) is read there: a default-mode run records it, and a strict
/// one stops at the end, its state `end`, naming the count's point, not the hookless one.
fn assert_decided(definition: &BackendDefinition, start: &str, end: &str) {
    assert_eq!(
        leaves(&run(definition, start, ReadingMode::Strict)),
        [(
            printed(definition, end),
            vec![],
            Some(OpenPoints::from(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT))
        )],
        "{start}: strict"
    );
    assert_eq!(
        leaves(&run(definition, start, ReadingMode::Default)),
        [(printed(definition, end), vec![END_COUNT], None)],
        "{start}: default"
    );
}

/// A key absent from a map whose keys are hookless literals of other texts (`MAP.in_keys`,
/// through the map hooks' absence check): sentence (a). The contrast is the same text at `Int`
/// keys, which the hook decides with no reading.
#[test]
fn a_key_absent_among_hookless_keys_reads_the_point() {
    let definition = definition("");
    let map = binding(&key("k1"), &int(0));
    assert_reads(
        &definition,
        &format!("inK{{}}({}, {map})", key("k2")),
        &format!("done{{}}(inKeys{{}}({}, {map}))", key("k2")),
        r#"done{}(\dv{SortBool{}}("false"))"#,
    );
    assert_decided(
        &definition,
        &format!("inK{{}}({}, {})", int(2), binding(&int(1), &int(0))),
        r#"done{}(\dv{SortBool{}}("false"))"#,
    );
}

/// A key bound syntactically is found only where the literal is one element: `in_keys` of the
/// key `k1` in `k1 |-> 0` is `true` only where the operand `k1` and the bound `k1` are one
/// element, sentence (b), which `KEQUAL`'s `true` on `k1` and itself reads too (where `k1`
/// denotes several elements the operand may be one the map does not bind). A strict run stops,
/// a default-mode run records `distinct-elements`. The contrast is the same binding at an `Int`
/// key, which the hook decides with no reading. Moved: the bound hookless key was found with no
/// reading.
#[test]
fn a_key_bound_syntactically_reads_the_point_at_a_hookless_literal() {
    let definition = definition("");
    let map = binding(&key("k1"), &int(0));
    assert_reads(
        &definition,
        &format!("inK{{}}({}, {map})", key("k1")),
        &format!("done{{}}(inKeys{{}}({}, {map}))", key("k1")),
        r#"done{}(\dv{SortBool{}}("true"))"#,
    );
    assert_decided(
        &definition,
        &format!("inK{{}}({}, {})", int(1), binding(&int(1), &int(0))),
        r#"done{}(\dv{SortBool{}}("true"))"#,
    );
}

/// A `LIST.List` sort of `KItem` items, `SET.in`, `LIST.in` and `MAP.lookupOrDefault`, and the
/// rules `inS(E, S) => done(inSet(E, S))`, `inL(E, L) => done(inList(E, L))` and
/// `lkD(M, K, D) => doneK(lookupOrDefault(M, K, D))`, each variable used once on the right-hand
/// side. Used beside [`SETS`].
const MEMBERSHIPS: &str = r#"
  hooked-sort SortList{}
    [hook{}("LIST.List"), unit{}(Lbl'Stop'List{}()), element{}(LblListItem{}()),
     concat{}(Lbl'Unds'List'Unds'{}())]
  hooked-symbol Lbl'Stop'List{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
  hooked-symbol LblListItem{}(SortKItem{}) : SortList{}
    [function{}(), total{}(), hook{}("LIST.element")]
  hooked-symbol Lbl'Unds'List'Unds'{}(SortList{}, SortList{}) : SortList{}
    [function{}(), total{}(), hook{}("LIST.concat"), assoc{}()]
  hooked-symbol inSet{}(SortKItem{}, SortSet{}) : SortBool{}
    [function{}(), total{}(), hook{}("SET.in")]
  hooked-symbol inList{}(SortKItem{}, SortList{}) : SortBool{}
    [function{}(), total{}(), hook{}("LIST.in")]
  hooked-symbol lookupOrDefault{}(SortMap{}, SortKItem{}, SortKItem{}) : SortKItem{}
    [function{}(), total{}(), hook{}("MAP.lookupOrDefault")]
  symbol inS{}(SortKItem{}, SortSet{}) : SortC{} [constructor{}()]
  symbol inL{}(SortKItem{}, SortList{}) : SortC{} [constructor{}()]
  symbol lkD{}(SortMap{}, SortKItem{}, SortKItem{}) : SortC{} [constructor{}()]
  symbol doneK{}(SortKItem{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(inS{}(E:SortKItem{}, S:SortSet{}), \top{SortC{}}()),
      done{}(inSet{}(E:SortKItem{}, S:SortSet{}))) [label{}("inS")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(inL{}(E:SortKItem{}, L:SortList{}), \top{SortC{}}()),
      done{}(inList{}(E:SortKItem{}, L:SortList{}))) [label{}("inL")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(lkD{}(M:SortMap{}, K:SortKItem{}, D:SortKItem{}), \top{SortC{}}()),
      doneK{}(lookupOrDefault{}(M:SortMap{}, K:SortKItem{}, D:SortKItem{}))) [label{}("lkD")]
"#;

/// `SET.union`, `SET.intersection`, `SET.inclusion`, `MAP.inclusion`, `MAP.difference` and
/// `MAP.updateAll`, each applied by a rule `c(X, Y) => wrap(hook(X, Y))` that uses each variable
/// once on the right-hand side. Used beside [`SETS`] and [`MEMBERSHIPS`].
const COMBINATIONS: &str = r#"
  hooked-symbol unionS{}(SortSet{}, SortSet{}) : SortSet{}
    [function{}(), total{}(), hook{}("SET.union")]
  hooked-symbol interS{}(SortSet{}, SortSet{}) : SortSet{}
    [function{}(), total{}(), hook{}("SET.intersection")]
  hooked-symbol inclS{}(SortSet{}, SortSet{}) : SortBool{}
    [function{}(), total{}(), hook{}("SET.inclusion")]
  hooked-symbol inclM{}(SortMap{}, SortMap{}) : SortBool{}
    [function{}(), total{}(), hook{}("MAP.inclusion")]
  hooked-symbol diffM{}(SortMap{}, SortMap{}) : SortMap{}
    [function{}(), total{}(), hook{}("MAP.difference")]
  hooked-symbol updAllM{}(SortMap{}, SortMap{}) : SortMap{}
    [function{}(), total{}(), hook{}("MAP.updateAll")]
  symbol doneS{}(SortSet{}) : SortC{} [constructor{}()]
  symbol uS{}(SortSet{}, SortSet{}) : SortC{} [constructor{}()]
  symbol iS{}(SortSet{}, SortSet{}) : SortC{} [constructor{}()]
  symbol cS{}(SortSet{}, SortSet{}) : SortC{} [constructor{}()]
  symbol cM{}(SortMap{}, SortMap{}) : SortC{} [constructor{}()]
  symbol dM{}(SortMap{}, SortMap{}) : SortC{} [constructor{}()]
  symbol aM{}(SortMap{}, SortMap{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(uS{}(X:SortSet{}, Y:SortSet{}), \top{SortC{}}()),
      doneS{}(unionS{}(X:SortSet{}, Y:SortSet{}))) [label{}("uS")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(iS{}(X:SortSet{}, Y:SortSet{}), \top{SortC{}}()),
      doneS{}(interS{}(X:SortSet{}, Y:SortSet{}))) [label{}("iS")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(cS{}(X:SortSet{}, Y:SortSet{}), \top{SortC{}}()),
      done{}(inclS{}(X:SortSet{}, Y:SortSet{}))) [label{}("cS")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(cM{}(X:SortMap{}, Y:SortMap{}), \top{SortC{}}()),
      done{}(inclM{}(X:SortMap{}, Y:SortMap{}))) [label{}("cM")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(dM{}(X:SortMap{}, Y:SortMap{}), \top{SortC{}}()),
      doneM{}(diffM{}(X:SortMap{}, Y:SortMap{}))) [label{}("dM")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(aM{}(X:SortMap{}, Y:SortMap{}), \top{SortC{}}()),
      doneM{}(updAllM{}(X:SortMap{}, Y:SortMap{}))) [label{}("aM")]
"#;

fn memberships() -> BackendDefinition {
    definition(&format!("{SETS}\n{MEMBERSHIPS}\n{COMBINATIONS}"))
}

/// The one-element set of `item`.
fn set_of(item: &str) -> String {
    format!("LblSetItem{{}}({item})")
}

/// `wrap(hook(left, right))` read at a hookless literal through `c(left, right)`, and at an `Int`
/// through `c(int_left, int_right)` with no reading, each giving its `end`.
fn assert_combination_reads(
    definition: &BackendDefinition,
    (constructor, wrap, hook): (&str, &str, &str),
    (left, right, end): (&str, &str, &str),
    (int_left, int_right, int_end): (&str, &str, &str),
) {
    assert_reads(
        definition,
        &format!("{constructor}{{}}({left}, {right})"),
        &format!("{wrap}{{}}({hook}{{}}({left}, {right}))"),
        end,
    );
    assert_decided(
        definition,
        &format!("{constructor}{{}}({int_left}, {int_right})"),
        int_end,
    );
}

/// An element found syntactically in a set (`SET.in`) is the element only where the operand and
/// the set's element, the same hookless literal `k1`, are one element: sentence (b), the point
/// `in_keys` and `KEQUAL`'s `true` read on the same literal. A strict run stops, a default-mode
/// run records `distinct-elements`. The contrast is the same set of an `Int`, which the hook
/// decides with no reading. Moved: the found hookless element was `true` with no reading.
#[test]
fn an_element_found_syntactically_in_a_set_reads_the_point_at_a_hookless_literal() {
    let definition = memberships();
    let set = |item: &str| format!("LblSetItem{{}}({item})");
    assert_reads(
        &definition,
        &format!("inS{{}}({}, {})", key("k1"), set(&key("k1"))),
        &format!("done{{}}(inSet{{}}({}, {}))", key("k1"), set(&key("k1"))),
        r#"done{}(\dv{SortBool{}}("true"))"#,
    );
    assert_decided(
        &definition,
        &format!("inS{{}}({}, {})", int(1), set(&int(1))),
        r#"done{}(\dv{SortBool{}}("true"))"#,
    );
}

/// An item found syntactically in a list (`LIST.in`) reads sentence (b) at a hookless literal,
/// as `SET.in` does; the `Int` contrast reads nothing. Moved: the found hookless item was
/// `true` with no reading.
#[test]
fn an_item_found_syntactically_in_a_list_reads_the_point_at_a_hookless_literal() {
    let definition = memberships();
    let list = |item: &str| format!("LblListItem{{}}({item})");
    assert_reads(
        &definition,
        &format!("inL{{}}({}, {})", key("k1"), list(&key("k1"))),
        &format!("done{{}}(inList{{}}({}, {}))", key("k1"), list(&key("k1"))),
        r#"done{}(\dv{SortBool{}}("true"))"#,
    );
    assert_decided(
        &definition,
        &format!("inL{{}}({}, {})", int(1), list(&int(1))),
        r#"done{}(\dv{SortBool{}}("true"))"#,
    );
}

/// `lookupOrDefault` of a key bound syntactically gives the bound value only where the operand
/// and the bound key, the same hookless literal `k1`, are one element: sentence (b). Where `k1`
/// denotes several elements the operand may be one the map does not bind, whose value is the
/// default `9`, not the bound `0`. The `Int` contrast reads nothing. Moved: the bound value was
/// given with no reading.
#[test]
fn a_lookup_or_default_at_a_bound_key_reads_the_point_at_a_hookless_literal() {
    let definition = memberships();
    let map = binding(&key("k1"), &int(0));
    assert_reads(
        &definition,
        &format!("lkD{{}}({map}, {}, {})", key("k1"), int(9)),
        &format!(
            "doneK{{}}(lookupOrDefault{{}}({map}, {}, {}))",
            key("k1"),
            int(9)
        ),
        &format!("doneK{{}}({})", int(0)),
    );
    let map = binding(&int(1), &int(0));
    assert_decided(
        &definition,
        &format!("lkD{{}}({map}, {}, {})", int(1), int(9)),
        &format!("doneK{{}}({})", int(0)),
    );
}

/// The union and the intersection of `{k1}` with itself keep the element both hold once, which
/// is one element only where the two occurrences of the hookless literal `k1` are one element:
/// sentence (b). Each stops a strict run and records `distinct-elements` in a default one; the
/// same sets of an `Int` read nothing. Moved: the shared hookless element was kept once with no
/// reading.
#[test]
fn a_set_union_or_intersection_keeping_a_shared_element_reads_the_point_at_a_hookless_literal() {
    let definition = memberships();
    let (hookless, number) = (set_of(&key("k1")), set_of(&int(1)));
    let (end, int_end) = (
        format!("doneS{{}}({hookless})"),
        format!("doneS{{}}({number})"),
    );
    for (constructor, hook) in [("uS", "unionS"), ("iS", "interS")] {
        assert_combination_reads(
            &definition,
            (constructor, "doneS", hook),
            (&hookless, &hookless, &end),
            (&number, &number, &int_end),
        );
    }
}

/// `SET.inclusion` of `{k1}` in itself and `MAP.inclusion` of `k1 |-> 0` in itself are `true`
/// only where the left literal `k1` is the right one, which it is only where `k1` denotes one
/// element: sentence (b). The `Int` contrasts read nothing. Moved: both were `true` with no
/// reading.
#[test]
fn a_set_or_map_inclusion_at_true_reads_the_point_at_a_hookless_literal() {
    let definition = memberships();
    let done_true = r#"done{}(\dv{SortBool{}}("true"))"#;
    let (hookless, number) = (set_of(&key("k1")), set_of(&int(1)));
    assert_combination_reads(
        &definition,
        ("cS", "done", "inclS"),
        (&hookless, &hookless, done_true),
        (&number, &number, done_true),
    );
    let (hookless, number) = (binding(&key("k1"), &int(0)), binding(&int(1), &int(0)));
    assert_combination_reads(
        &definition,
        ("cM", "done", "inclM"),
        (&hookless, &hookless, done_true),
        (&number, &number, done_true),
    );
}

/// `MAP.difference` of `k1 |-> 0` and itself is empty only where its bindings are read as the
/// same ones, and `MAP.updateAll` of `k1 |-> 0` by `k1 |-> 1` replaces the binding only where
/// the two `k1` are one key: both rest on sentence (b) at the hookless literal. The `Int`
/// contrasts read nothing. Moved: both were decided with no reading.
#[test]
fn a_map_difference_or_update_all_at_a_shared_key_reads_the_point_at_a_hookless_literal() {
    let definition = memberships();
    let (zero, one) = (binding(&key("k1"), &int(0)), binding(&key("k1"), &int(1)));
    let (int_zero, int_one) = (binding(&int(1), &int(0)), binding(&int(1), &int(1)));
    let empty = "doneM{}(Lbl'Stop'Map{}())";
    assert_combination_reads(
        &definition,
        ("dM", "doneM", "diffM"),
        (&zero, &zero, empty),
        (&int_zero, &int_zero, empty),
    );
    assert_combination_reads(
        &definition,
        ("aM", "doneM", "updAllM"),
        (&zero, &one, &format!("doneM{{}}({one})")),
        (&int_zero, &int_one, &format!("doneM{{}}({int_one})")),
    );
}

/// `SET.inclusion` of `{k1}` in `{k2}` is `false`, `MAP.inclusion` of `k1 |-> 0` in `k2 |-> 0`
/// (a missing key) and of `1 |-> k1` in `1 |-> k2` (a different value) are `false`, and the
/// intersection of `{k1}` and `{k2}` drops `k1`, each only where `k1` and `k2` are apart:
/// sentence (a), the point `KEQUAL`'s `false` reads on the same literals. Each stops a strict
/// run and records `distinct-elements` in a default one; the same collections of `Int`s read
/// nothing. Moved: each was decided by the terms' syntactic difference with no reading.
#[test]
fn an_inclusion_false_or_an_intersection_dropping_an_element_reads_the_point_at_hookless_literals()
{
    let definition = memberships();
    let done_false = r#"done{}(\dv{SortBool{}}("false"))"#;
    let (k1, k2, one, two) = (
        set_of(&key("k1")),
        set_of(&key("k2")),
        set_of(&int(1)),
        set_of(&int(2)),
    );
    assert_combination_reads(
        &definition,
        ("cS", "done", "inclS"),
        (&k1, &k2, done_false),
        (&one, &two, done_false),
    );
    let empty = "doneS{}(Lbl'Stop'Set{}())";
    assert_combination_reads(
        &definition,
        ("iS", "doneS", "interS"),
        (&k1, &k2, empty),
        (&one, &two, empty),
    );
    for ((left, right), (int_left, int_right)) in [
        (
            (binding(&key("k1"), &int(0)), binding(&key("k2"), &int(0))),
            (binding(&int(1), &int(0)), binding(&int(2), &int(0))),
        ),
        (
            (binding(&int(1), &key("k1")), binding(&int(1), &key("k2"))),
            (binding(&int(1), &int(1)), binding(&int(1), &int(2))),
        ),
    ] {
        assert_combination_reads(
            &definition,
            ("cM", "done", "inclM"),
            (&left, &right, done_false),
            (&int_left, &int_right, done_false),
        );
    }
}

/// The absence arms that already read sentence (a), through `values_differ` and the hooks'
/// `absent` (`Term::apart_with`, `head::ReadingPair::HooklessTexts`): `SET.in` and `LIST.in` of
/// `k2` among `{k1}` are `false`, and `lookupOrDefault` of `k2` in `k1 |-> 0` takes the default.
/// The `Int` contrasts read nothing.
#[test]
fn an_element_or_key_absent_among_hookless_literals_reads_the_point() {
    let definition = memberships();
    let done_false = r#"done{}(\dv{SortBool{}}("false"))"#;
    for (constructor, hook, collection) in [
        ("inS", "inSet", "LblSetItem"),
        ("inL", "inList", "LblListItem"),
    ] {
        assert_reads(
            &definition,
            &format!(
                "{constructor}{{}}({}, {collection}{{}}({}))",
                key("k2"),
                key("k1")
            ),
            &format!(
                "done{{}}({hook}{{}}({}, {collection}{{}}({})))",
                key("k2"),
                key("k1")
            ),
            done_false,
        );
        assert_decided(
            &definition,
            &format!(
                "{constructor}{{}}({}, {collection}{{}}({}))",
                int(2),
                int(1)
            ),
            done_false,
        );
    }
    let map = binding(&key("k1"), &int(0));
    assert_reads(
        &definition,
        &format!("lkD{{}}({map}, {}, {})", key("k2"), int(9)),
        &format!(
            "doneK{{}}(lookupOrDefault{{}}({map}, {}, {}))",
            key("k2"),
            int(9)
        ),
        &format!("doneK{{}}({})", int(9)),
    );
    let map = binding(&int(1), &int(0));
    assert_decided(
        &definition,
        &format!("lkD{{}}({map}, {}, {})", int(2), int(9)),
        &format!("doneK{{}}({})", int(9)),
    );
}

/// `KEQUAL` of two hookless literals of different texts is `false` under sentence (a), and of a
/// literal with itself `true` under sentence (b): both read the point. Two `Int` literals decide
/// both with no reading.
#[test]
fn kequal_of_hookless_literals_reads_the_point_either_way() {
    let definition = definition("");
    let eq = |left: &str, right: &str| format!("eq{{}}({left}, {right})");
    let stopped = |left: &str, right: &str| format!("done{{}}(eqK{{}}({left}, {right}))");
    let done = |value: &str| format!(r#"done{{}}(\dv{{SortBool{{}}}}("{value}"))"#);
    let (k1, k2) = (key("k1"), key("k2"));
    assert_reads(
        &definition,
        &eq(&k1, &k2),
        &stopped(&k1, &k2),
        &done("false"),
    );
    assert_reads(
        &definition,
        &eq(&k1, &k1),
        &stopped(&k1, &k1),
        &done("true"),
    );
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
    let (left, right) = (pair(1, "k1"), pair(1, "k2"));
    assert_reads(
        &definition,
        &eq(&left, &right),
        &format!("done{{}}(eqK{{}}({left}, {right}))"),
        done_false,
    );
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
        [(
            printed(&definition, start),
            vec![],
            Some(OpenPoints::from(POINT))
        )]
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
        [(
            printed(&definition, failing),
            vec![],
            Some(OpenPoints::from(POINT))
        )]
    );
    assert_eq!(
        leaves(&run(&definition, failing, ReadingMode::Default)),
        [(printed(&definition, failing), vec![DISTINCT], None)]
    );
}

/// The rule `wr(X) => atK(k1)` and the equation `fw(X) = atK(k1)`: each writes the literal `k1`
/// its left side does not hold.
const WRITES_K1: &str = r#"
  symbol wr{}(SortKItem{}) : SortC{} [constructor{}()]
  symbol fw{}(SortKItem{}) : SortC{} [function{}(), total{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(wr{}(X:SortKItem{}), \top{SortC{}}()),
      atK{}(\dv{SortKey{}}("k1"))) [label{}("wr")]
  axiom{R} \implies{R}(
      \and{R}(\top{R}(),
          \and{R}(\in{SortKItem{}, R}(X0:SortKItem{}, X:SortKItem{}), \top{R}())),
      \equals{SortC{}, R}(fw{}(X0:SortKItem{}),
          \and{SortC{}}(atK{}(\dv{SortKey{}}("k1")), \top{SortC{}}()))) [label{}("fw")]
"#;

/// A rule that writes a hookless literal states that literal's definedness, which rests on
/// sentence (b) where nothing the subject holds is that literal: from `wr(k2)` a strict run stops
/// at the attempt and a default-mode run takes the step recording `distinct-elements`. From
/// `wr(k1)` the match binds `X` to a term holding `k1`, a subterm of the defined subject, so the
/// written copy, the same pattern, is defined by the subject's premise: both modes take the step
/// and record nothing.
#[test]
fn a_rule_writing_a_literal_reads_the_point_only_where_the_subject_lacks_it() {
    let definition = definition(WRITES_K1);
    let end = r#"atK{}(\dv{SortKey{}}("k1"))"#;
    assert_decided(&definition, &format!("wr{{}}({})", key("k1")), end);
    let lacking = format!("wr{{}}({})", key("k2"));
    assert_eq!(
        leaves(&run(&definition, &lacking, ReadingMode::Strict)),
        [(
            printed(&definition, &lacking),
            vec![],
            Some(OpenPoints::from(POINT))
        )]
    );
    assert_eq!(
        leaves(&run(&definition, &lacking, ReadingMode::Default)),
        [(printed(&definition, end), vec![END_COUNT, DISTINCT], None)]
    );
}

/// The same for an equation, at the start's simplification: `fw(k1)` evaluates to `atK(k1)` in
/// both modes with no reading, the bound argument holding the written literal (a kompiled
/// start's initializer writes `$PGM`, which its configuration map binds, so). `fw(k2)` stops in
/// strict mode, the application left as written, and evaluates recording `distinct-elements` in
/// default mode. The leaf `atK(k1)` is reached by no rewrite step, so its end owes no count
/// ([`END_COUNT`]): no mode reads one there, unlike the rule's leaf above.
#[test]
fn an_equation_writing_a_literal_reads_the_point_only_where_the_subject_lacks_it() {
    let definition = definition(WRITES_K1);
    let end = r#"atK{}(\dv{SortKey{}}("k1"))"#;
    let bound = format!("fw{{}}({})", key("k1"));
    for mode in [ReadingMode::Strict, ReadingMode::Default] {
        assert_eq!(
            leaves(&run(&definition, &bound, mode)),
            [(printed(&definition, end), vec![], None)],
            "{mode:?}"
        );
    }
    let lacking = format!("fw{{}}({})", key("k2"));
    assert_eq!(
        leaves(&run(&definition, &lacking, ReadingMode::Strict)),
        [(
            printed(&definition, &lacking),
            vec![],
            Some(OpenPoints::from(POINT))
        )]
    );
    assert_eq!(
        leaves(&run(&definition, &lacking, ReadingMode::Default)),
        [(printed(&definition, end), vec![DISTINCT], None)]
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
            .all(|(_, readings, point)| readings.is_empty()
                && *point == Some(OpenPoints::from(POINT))),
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

/// A map binding one constructor term twice is `\bottom` only where the term denotes at most one
/// element, which kk:t400-ctor-functional's `one-value` states of a constructor no written
/// sentence gives one value (the simplifier's repeated-collection step asks it, beside the
/// hookless literal's sentence (b) above): a strict run stops at constructor-term-value-count
/// and a default-mode run records `one-value`. With the constructor's one-value sentence (F1)
/// written, the same: `box` is a constructor kk:t400's reader's test selects, and under
/// `at-least-one` its F1 sentence states its at-least part alone, so the at most one element is
/// still t400's point (ruling a8 (1), `open_point::value_count_reading`).
#[test]
fn a_repeated_constructor_key_reads_one_value() {
    const BOX: &str = "symbol box{}(SortInt{}) : SortP{} [constructor{}()]";
    const F1: &str = r#"axiom{R} \exists{R}(Val:SortP{}, \equals{SortP{}, R}(Val:SortP{}, box{}(X:SortInt{}))) []"#;
    const ONE_VALUE: (&str, &str) = ("constructor-term-value-count", "one-value");
    let boxed = r#"inj{SortP{}, SortKItem{}}(box{}(\dv{SortInt{}}("1")))"#;
    let repeated = format!(
        "doneM{{}}({})",
        concat(&binding(boxed, &int(1)), &binding(boxed, &int(2)))
    );
    let definition = self::definition(BOX);
    let strict = leaves(&run(&definition, &repeated, ReadingMode::Strict));
    assert!(
        !strict.is_empty()
            && strict
                .iter()
                .all(|(_, _, point)| *point == Some(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into())),
        "{strict:#?}"
    );
    let default = leaves(&run(&definition, &repeated, ReadingMode::Default));
    assert!(
        !default.is_empty()
            && default
                .iter()
                .all(|(_, readings, point)| readings.contains(&ONE_VALUE) && point.is_none()),
        "{default:#?}"
    );
    let stated = self::definition(&format!("{BOX}\n{F1}"));
    let strict = leaves(&run(&stated, &repeated, ReadingMode::Strict));
    assert!(
        !strict.is_empty()
            && strict
                .iter()
                .all(|(_, _, point)| *point == Some(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into())),
        "{strict:#?}"
    );
    let default = leaves(&run(&stated, &repeated, ReadingMode::Default));
    assert!(
        !default.is_empty()
            && default
                .iter()
                .all(|(_, readings, point)| readings.contains(&ONE_VALUE) && point.is_none()),
        "{default:#?}"
    );
}

/// A run in the `Proof` evaluation mode is still a run: it answers the point as an execution
/// does, stopping in strict mode and reading `distinct-elements` in default mode. (Work that
/// no run answers with, which withholds the point, is `builtin`'s unit test
/// `kequal_of_hookless_literals_is_left_open_where_the_point_is_withheld`.)
#[test]
fn a_proof_evaluation_answers_the_point_as_a_run() {
    let definition = definition("");
    let start = format!("eq{{}}({}, {})", key("k1"), key("k2"));
    let stopped = format!("done{{}}(eqK{{}}({}, {}))", key("k1"), key("k2"));
    let end = r#"done{}(\dv{SortBool{}}("false"))"#;
    assert_eq!(
        leaves(&run_in(
            &definition,
            &start,
            ReadingMode::Strict,
            EvaluationMode::Proof
        )),
        [(
            printed(&definition, &stopped),
            vec![],
            Some(OpenPoints::from(POINT))
        )]
    );
    assert_eq!(
        leaves(&run_in(
            &definition,
            &start,
            ReadingMode::Default,
            EvaluationMode::Proof
        )),
        [(printed(&definition, end), vec![END_COUNT, DISTINCT], None)]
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
        vec![END_COUNT, DISTINCT]
    );
    assert_eq!(
        leaves(&run(&definition, &start, ReadingMode::Strict)),
        [(
            printed(
                &definition,
                &format!("done{{}}(eqK{{}}({}, {}))", key("k1"), key("k2"))
            ),
            vec![],
            Some(OpenPoints::from(POINT))
        )]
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
    let (a, b) = (key("a"), key("b"));
    assert_reads(
        &definition,
        &eq(&a, &b),
        &format!("done{{}}(eqK{{}}({a}, {b}))"),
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

/// Two definitions alive in one process, `SortKey` hooked (`STRING.String`) in one and unhooked
/// in the other: their domain values of one text are built with different marks, and the runs
/// decide differently, interleaved so that a cache shared across definitions and keyed on the
/// terms' text would serve one definition's decision to the other. In the hooked definition the
/// literals `k1` and `k2` are different strings, so `KEQUAL` is `false` with no reading in both
/// modes; in the unhooked one the same comparison reads the point (sentence (a)).
#[test]
fn equal_texts_at_a_sort_hooked_in_one_definition_only_are_not_conflated() {
    let hooked = {
        let unhooked = "sort SortKey{} [hasDomainValues{}()]";
        assert!(PRELUDE.contains(unhooked));
        let prelude = PRELUDE.replace(
            unhooked,
            r#"hooked-sort SortKey{} [hook{}("STRING.String"), hasDomainValues{}()]"#,
        );
        let source = format!("[]\nmodule MAIN\n{prelude}\n{RULES}\nendmodule []\n");
        BackendDefinition::internalize(
            &parse_definition(&source).expect("the definition parses"),
            "MAIN",
        )
        .expect("the definition loads")
    };
    let unhooked = definition("");
    let literal = r#"\dv{SortKey{}}("k1")"#;
    assert!(!internal_term(&hooked, literal).holds_hookless_literal());
    assert!(internal_term(&unhooked, literal).holds_hookless_literal());
    let (k1, k2) = (key("k1"), key("k2"));
    let start = format!("eq{{}}({k1}, {k2})");
    let stopped = format!("done{{}}(eqK{{}}({k1}, {k2}))");
    let done_false = r#"done{}(\dv{SortBool{}}("false"))"#;
    for _ in 0..2 {
        assert_decided(&hooked, &start, done_false);
        assert_reads(&unhooked, &start, &stopped, done_false);
        assert_decided(&hooked, &start, done_false);
    }
}

/// A `SET.Set` sort of `KItem` elements, below `KItem`, so that a set is an element of another.
const SETS: &str = r#"
  hooked-sort SortSet{}
    [hook{}("SET.Set"), unit{}(Lbl'Stop'Set{}()), element{}(LblSetItem{}()),
     concat{}(Lbl'Unds'Set'Unds'{}())]
  hooked-symbol Lbl'Stop'Set{}() : SortSet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol LblSetItem{}(SortKItem{}) : SortSet{}
    [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol Lbl'Unds'Set'Unds'{}(SortSet{}, SortSet{}) : SortSet{}
    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortSet{}, SortKItem{}}(From:SortSet{})))
      [subsort{SortSet{}, SortKItem{}}()]
"#;

/// `depth` one-element sets nested in one another as `KItem`s, the innermost holding the
/// hookless literal `text`.
fn nested_sets(depth: usize, text: &str) -> String {
    (0..depth).fold(key(text), |inner, _| {
        format!("inj{{SortSet{{}}, SortKItem{{}}}}(LblSetItem{{}}({inner}))")
    })
}

/// `KEQUAL` of two one-element sets nested in one another, whose innermost elements are the
/// hookless literals `k1` and `k2`, so that they differ only there, at every depth: a strict run
/// stops, and a default-mode run gives `false` reading `distinct-elements`.
#[test]
fn kequal_of_hookless_sets_nested_in_one_another_reads_their_innermost_literals() {
    let definition = definition(SETS);
    for depth in [8, 9, 64] {
        let (left, right) = (nested_sets(depth, "k1"), nested_sets(depth, "k2"));
        assert_reads(
            &definition,
            &format!("eq{{}}({left}, {right})"),
            &format!("done{{}}(eqK{{}}({left}, {right}))"),
            r#"done{}(\dv{SortBool{}}("false"))"#,
        );
    }
}

/// Two rules that split `chkI(N)` on `N >Int 0` and `N <=Int 0`, over an uninterpreted total
/// function of a `SortKey` (`fK`) or of a `SortOdd` (`fO`) value. Only the solver refutes the
/// remainder `¬(N > 0) ∧ ¬(N <= 0)`, and it can only by reading `N` as one value.
#[cfg(feature = "z3")]
const SPLIT: &str = r#"
  symbol fK{}(SortKey{}) : SortInt{} [function{}(), total{}()]
  symbol fO{}(SortOdd{}) : SortInt{} [function{}(), total{}()]
  hooked-symbol gtI{}(SortInt{}, SortInt{}) : SortBool{}
    [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
  hooked-symbol leI{}(SortInt{}, SortInt{}) : SortBool{}
    [function{}(), total{}(), hook{}("INT.le"), smt-hook{}("<=")]
  symbol chkI{}(SortInt{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(chkI{}(N:SortInt{}),
          \equals{SortBool{}, SortC{}}(\dv{SortBool{}}("true"),
              gtI{}(N:SortInt{}, \dv{SortInt{}}("0")))),
      atI{}(\dv{SortInt{}}("1"))) [label{}("pos")]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(chkI{}(N:SortInt{}),
          \equals{SortBool{}, SortC{}}(\dv{SortBool{}}("true"),
              leI{}(N:SortInt{}, \dv{SortInt{}}("0")))),
      atI{}(\dv{SortInt{}}("2"))) [label{}("nonpos")]
"#;

#[cfg(feature = "z3")]
fn run_with(
    definition: &BackendDefinition,
    solver: &k_rust_backend::smt::Z3Solver,
    initial: &str,
    mode: ReadingMode,
) -> Vec<Leaf> {
    leaves(&k_rust_backend::rewrite::execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, initial),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        solver,
    ))
}

/// The leaves' terms, sorted, with their readings and halts.
#[cfg(feature = "z3")]
fn sorted(mut leaves: Vec<Leaf>) -> Vec<Leaf> {
    leaves.sort();
    leaves
}

/// An SMT query over a term holding a hookless literal gives it one value, which is sentence
/// (b): the solver refutes the split's remainder only so. Declining to pose the query would keep
/// the remainder as a third, stuck leaf, a final the readings with (b) do not have, so a strict
/// run stops at the point instead, and a default-mode run reads it and reaches the hooked
/// answer. The contrast is the same split over a `SortOdd` value (an unknown hook, outside the
/// point): two leaves and no reading of the hookless point, in both modes. Each leaf `atI(n)` is
/// an end at a constructor the rule wrote, which reads only its own count ([`END_COUNT`]): a
/// default-mode run records it, and a strict one stops at each end, its state kept, naming the
/// count's point.
#[cfg(feature = "z3")]
#[test]
fn a_query_refuting_a_branch_over_a_hookless_literal_reads_the_point() {
    let definition = definition(SPLIT);
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("the solver starts");
    let hookless = r#"chkI{}(fK{}(\dv{SortKey{}}("a")))"#;
    let opaque = r#"chkI{}(fO{}(\dv{SortOdd{}}("a")))"#;
    let finals = |readings: Vec<(&'static str, &'static str)>, point: Option<OpenPoints>| {
        sorted(
            ["1", "2"]
                .into_iter()
                .map(|value| {
                    (
                        printed(
                            &definition,
                            &format!(r#"atI{{}}(\dv{{SortInt{{}}}}("{value}"))"#),
                        ),
                        readings.clone(),
                        point,
                    )
                })
                .collect(),
        )
    };
    assert_eq!(
        sorted(run_with(&definition, &solver, opaque, ReadingMode::Strict)),
        finals(vec![], Some(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into())),
    );
    assert_eq!(
        sorted(run_with(&definition, &solver, opaque, ReadingMode::Default)),
        finals(vec![END_COUNT], None),
    );
    assert_eq!(
        sorted(run_with(
            &definition,
            &solver,
            hookless,
            ReadingMode::Default
        )),
        finals(vec![END_COUNT, DISTINCT], None)
    );
    let strict = run_with(&definition, &solver, hookless, ReadingMode::Strict);
    assert!(
        strict
            .iter()
            .any(|(_, _, point)| *point == Some(OpenPoints::from(POINT)))
            && strict.iter().all(|(_, readings, _)| readings.is_empty()),
        "{strict:#?}"
    );
}

/// The solver's typed cache keeps no answer whose query read the point: on one solver, a strict
/// run of the split after a default-mode one still stops, where a kept `Unsat` of the remainder
/// would serve it the default-mode answer with no reading; a default-mode run after the strict
/// one still reaches the hooked answer and records the reading (the strict run's refusal is no
/// cached negative). The contrast, the `SortOdd` split, is answered from the cache in both.
#[cfg(feature = "z3")]
#[test]
fn a_cached_query_answer_is_not_shared_between_reading_modes() {
    let definition = definition(SPLIT);
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("the solver starts");
    let hookless = r#"chkI{}(fK{}(\dv{SortKey{}}("a")))"#;
    let stops = |leaves: &[Leaf]| {
        leaves
            .iter()
            .any(|(_, _, point)| *point == Some(OpenPoints::from(POINT)))
            && leaves.iter().all(|(_, readings, _)| readings.is_empty())
    };
    // Each final `atI(n)` also records its end's own count ([`END_COUNT`]).
    let reads = |leaves: &[Leaf]| {
        leaves.len() == 2
            && leaves
                .iter()
                .all(|(_, readings, point)| readings == &[END_COUNT, DISTINCT] && point.is_none())
    };
    for _ in 0..2 {
        let default = run_with(&definition, &solver, hookless, ReadingMode::Default);
        assert!(reads(&default), "{default:#?}");
        let strict = run_with(&definition, &solver, hookless, ReadingMode::Strict);
        assert!(stops(&strict), "{strict:#?}");
    }
    let opaque = r#"chkI{}(fO{}(\dv{SortOdd{}}("a")))"#;
    for mode in [
        ReadingMode::Default,
        ReadingMode::Strict,
        ReadingMode::Default,
    ] {
        // No reading of the hookless point; each end reads only its own count ([`END_COUNT`]),
        // which a default run records and at which a strict one stops.
        let leaves = run_with(&definition, &solver, opaque, mode);
        let (count, point) = match mode {
            ReadingMode::Strict => (
                vec![],
                Some(OpenPoints::from(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT)),
            ),
            _ => (vec![END_COUNT], None),
        };
        assert!(
            leaves.len() == 2
                && leaves
                    .iter()
                    .all(|(_, readings, stop)| *readings == count && *stop == point),
            "{mode:?}: {leaves:#?}"
        );
    }
}

/// A conditional subject `chkI(ite(gtI(F, 0), 1, 2))` on a path where `gtI(F, 5)`, and a rule
/// that matches only the second operand. Only the solver refutes the second branch's condition
/// `¬(F > 0) ∧ F > 5`, and only by reading `F` as one value.
#[cfg(feature = "z3")]
const CONDITIONAL: &str = r#"
  hooked-symbol iteI{}(SortBool{}, SortInt{}, SortInt{}) : SortInt{}
    [function{}(), total{}(), hook{}("KEQUAL.ite")]
  symbol pick{}(SortInt{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(pick{}(\dv{SortInt{}}("2")), \top{SortC{}}()),
      atI{}(\dv{SortInt{}}("2"))) [label{}("second")]
"#;

#[cfg(feature = "z3")]
fn conditional_step(
    definition: &BackendDefinition,
    solver: &k_rust_backend::smt::Z3Solver,
    value: &str,
) -> k_rust_backend::rewrite::RewriteResult {
    let compare = |bound: &str| {
        internal_term(
            definition,
            &format!(r#"gtI{{}}({value}, \dv{{SortInt{{}}}}("{bound}"))"#),
        )
    };
    let start = format!(
        r#"pick{{}}(iteI{{}}(gtI{{}}({value}, \dv{{SortInt{{}}}}("0")), \dv{{SortInt{{}}}}("1"), \dv{{SortInt{{}}}}("2")))"#
    );
    let truth = internal_term(definition, r#"\dv{SortBool{}}("true")"#);
    let pattern = Pattern {
        term: internal_term(definition, &start),
        constraints: vec![k_rust_backend::rule::Predicate::Equals(truth, compare("5"))],
    };
    k_rust_backend::rewrite::rewrite_step_with_solver(
        definition,
        &pattern,
        &mut k_rust_backend::fresh::FreshCounter::default(),
        solver,
    )
    .expect("the step does not stop")
}

/// A step with no reading scope withholds the point, so the solver does not pose the query that
/// refutes the conditional's second branch. Keeping that branch would give the step a successor
/// `atI(2)` that the readings with sentence (b) do not have, so the step ends undecided at the
/// point, naming the rule, rather than with that extra final. The contrast is the same subject
/// over a `SortOdd` value (an unknown hook, outside the point): the solver refutes the branch, the
/// rule does not apply, and the subject is stuck.
#[cfg(feature = "z3")]
#[test]
fn a_query_withheld_at_a_hookless_literal_leaves_the_branch_undecided() {
    use k_rust_backend::rewrite::RewriteResult;
    let source = format!("{SPLIT}{CONDITIONAL}");
    let definition = definition(&source);
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("the solver starts");
    let hookless = conditional_step(&definition, &solver, r#"fK{}(\dv{SortKey{}}("a"))"#);
    assert!(
        matches!(
            &hookless,
            RewriteResult::Indeterminate {
                reason: IndeterminateReason::OpenPoint { rule_id, points, .. },
                ..
            } if rule_id == "second" && *points == POINT
        ),
        "{hookless:#?}"
    );
    let opaque = conditional_step(&definition, &solver, r#"fO{}(\dv{SortOdd{}}("a"))"#);
    assert!(matches!(opaque, RewriteResult::Stuck(_)), "{opaque:#?}");
}

/// `drop(N)` rewrites to no result. All-path claims from `drop(F)` on a path where `F > 0` to
/// `atI(1)`, for `F` an uninterpreted function of a `SortKey` (`fK`) or of a `SortOdd` (`fO`)
/// value. The claim's left side has instances only where `F > 0` has one, and only the solver
/// can show that, over `fK` only by reading `F` as one value; in a reading where the literal
/// denotes no element the left side is empty and the claim holds vacuously. `vanish(N)` rewrites
/// to the defined `atI(N)` under a false `ensures`, which empties the result alone; its claim
/// is the hookless one over it.
#[cfg(feature = "z3")]
const DROP: &str = r#"
  alias weakAlwaysFinally{S}(S) : S where weakAlwaysFinally{S}(@X:S) := @X:S []
  symbol drop{}(SortInt{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(drop{}(N:SortInt{}), \top{SortC{}}()),
      \bottom{SortC{}}()) [label{}("drop")]
  claim{} \implies{SortC{}}(
      \and{SortC{}}(drop{}(fK{}(\dv{SortKey{}}("a"))),
          \equals{SortBool{}, SortC{}}(\dv{SortBool{}}("true"),
              gtI{}(fK{}(\dv{SortKey{}}("a")), \dv{SortInt{}}("0")))),
      weakAlwaysFinally{SortC{}}(atI{}(\dv{SortInt{}}("1")))) [label{}("hookless-drop")]
  claim{} \implies{SortC{}}(
      \and{SortC{}}(drop{}(fO{}(\dv{SortOdd{}}("a"))),
          \equals{SortBool{}, SortC{}}(\dv{SortBool{}}("true"),
              gtI{}(fO{}(\dv{SortOdd{}}("a")), \dv{SortInt{}}("0")))),
      weakAlwaysFinally{SortC{}}(atI{}(\dv{SortInt{}}("1")))) [label{}("opaque-drop")]
  symbol vanish{}(SortInt{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(vanish{}(N:SortInt{}), \top{SortC{}}()),
      \and{SortC{}}(atI{}(N:SortInt{}),
          \equals{SortBool{}, SortC{}}(\dv{SortBool{}}("true"), \dv{SortBool{}}("false"))))
      [label{}("vanish")]
  claim{} \implies{SortC{}}(
      \and{SortC{}}(vanish{}(fK{}(\dv{SortKey{}}("a"))),
          \equals{SortBool{}, SortC{}}(\dv{SortBool{}}("true"),
              gtI{}(fK{}(\dv{SortKey{}}("a")), \dv{SortInt{}}("0")))),
      weakAlwaysFinally{SortC{}}(atI{}(\dv{SortInt{}}("1")))) [label{}("hookless-vanish")]
"#;

/// A strict proof whose state's emptiness query needs a reading of a hookless literal leaves
/// that emptiness undecided: the leaf is `Indeterminate` at the point, in both vacuity modes,
/// never kept as a state with instances (its undefined step would make the claim `Failed`
/// though the readings where the left side is empty prove it). So for both shapes of an
/// undefined step: `drop`'s right-hand side with no value, where the step itself asks the
/// emptiness before it reads rule-blocks-with-undefined-result, and `vanish`'s result emptied by
/// its `ensures` alone, which depends on no such reading and leaves the emptiness to the
/// undefined step's part. The contrasts are decided: the `SortOdd` claim (an unknown hook,
/// outside the point), where the solver shows the state non-empty with no reading and the strict
/// step then stops at rule-blocks-with-undefined-result, and the hookless claims in default mode,
/// which read the point and record it, `Failed` at the undefined step's `Trivial` leaf.
#[cfg(feature = "z3")]
#[test]
fn a_strict_proof_leaves_a_state_whose_emptiness_reads_a_hookless_literal_undecided() {
    use k_rust_backend::proof::{
        ProofIndeterminateReason, ProofLeaf, ProofLeafOutcome, ProofOptions, ProofResult,
        ProofStatus, prove_claim,
    };
    let definition = definition(&format!("{SPLIT}{DROP}"));
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("the solver starts");
    let prove = |label: &str, mode: ReadingMode, allow_vacuous: bool| -> ProofResult {
        let claim = definition
            .reachability_claims()
            .iter()
            .find(|claim| claim.attributes.label.as_deref() == Some(label))
            .expect("the claim is declared");
        let options = ProofOptions {
            reading_mode: mode,
            allow_vacuous,
            ..ProofOptions::default()
        };
        prove_claim(&definition, claim, &[], options, &solver).expect("the proof runs")
    };
    let unproven = |result: &ProofResult| -> Vec<ProofLeaf> {
        result
            .leaves
            .iter()
            .filter(|leaf| !matches!(leaf.outcome, ProofLeafOutcome::Proven(_)))
            .cloned()
            .collect()
    };
    for label in ["hookless-drop", "hookless-vanish"] {
        for allow_vacuous in [false, true] {
            let strict = prove(label, ReadingMode::Strict, allow_vacuous);
            assert_eq!(
                strict.status,
                ProofStatus::Indeterminate,
                "{label}: {strict:#?}"
            );
            assert!(strict.readings.is_empty(), "{label}: {strict:#?}");
            let [leaf] = <[ProofLeaf; 1]>::try_from(unproven(&strict))
                .unwrap_or_else(|_| panic!("{label}: one leaf not proven: {strict:#?}"));
            assert_eq!(
                (leaf.depth, &leaf.outcome),
                (
                    0,
                    &ProofLeafOutcome::Indeterminate(
                        ProofIndeterminateReason::EmptinessOpenPoint {
                            points: OpenPoints::from(POINT)
                        }
                    )
                ),
                "{label}: {strict:#?}"
            );
        }
    }
    let trivial = |result: &ProofResult| {
        matches!(
            unproven(result).as_slice(),
            [leaf] if leaf.outcome == ProofLeafOutcome::Trivial
        )
    };
    // The opaque state is shown non-empty with no reading, so its step's undefined right side
    // is a point where the readings of rule-blocks-with-undefined-result differ (by finality,
    // d having no rule of a larger priority number), at which the strict proof stops: the
    // emptiness was decided, and the next point met is the step's own.
    let opaque = prove("opaque-drop", ReadingMode::Strict, false);
    let [leaf] = <[ProofLeaf; 1]>::try_from(unproven(&opaque))
        .unwrap_or_else(|_| panic!("one leaf not proven: {opaque:#?}"));
    assert!(
        opaque.status == ProofStatus::Indeterminate
            && opaque.readings.is_empty()
            && matches!(
                &leaf.outcome,
                ProofLeafOutcome::Indeterminate(ProofIndeterminateReason::Rewrite(
                    IndeterminateReason::OpenPoint { rule_id, points, .. }
                )) if rule_id == "drop"
                    && *points == OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
            ),
        "{opaque:#?}"
    );
    let readings = |result: &ProofResult| {
        result
            .readings
            .iter()
            .map(|reading| (reading.parameter, reading.reading))
            .collect::<Vec<_>>()
    };
    // In default mode both read the point and are `Failed` at the undefined step. `drop`'s
    // right-hand side has no value, so its step also takes `applied-blocks`; `vanish`'s result is
    // emptied by its `ensures` alone, its right side defined, which blocks under both readings.
    let default = prove("hookless-drop", ReadingMode::Default, false);
    assert!(
        default.status == ProofStatus::Failed && trivial(&default),
        "{default:#?}"
    );
    assert_eq!(readings(&default), [DISTINCT, APPLIED_BLOCKS]);
    let default = prove("hookless-vanish", ReadingMode::Default, false);
    assert!(
        default.status == ProofStatus::Failed && trivial(&default),
        "{default:#?}"
    );
    assert_eq!(readings(&default), [DISTINCT]);
}

/// A definition whose `SortBool` has domain values and no hook `BOOL.Bool`, as one compiled
/// without K's prelude declares it, and the rule `chk(B) => ok() requires B = true`, the
/// frontend's encoding of the condition `B`.
const UNHOOKED_BOOL_CONDITION: &str = r#"[]
module MAIN
  sort SortBool{} [hasDomainValues{}()]
  sort SortC{} []
  symbol chk{}(SortBool{}) : SortC{} [constructor{}()]
  symbol ok{}() : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
      \and{SortC{}}(chk{}(B:SortBool{}),
          \equals{SortBool{}, SortC{}}(B:SortBool{}, \dv{SortBool{}}("true"))),
      ok{}()) [label{}("chk")]
endmodule []
"#;

/// The condition `B = true` of a rule at an unhooked `SortBool` is the equality of hookless
/// values. With `B` bound to `false` it fails only if `false` and `true` share no element,
/// sentence (a): a strict run stops at the attempt, taking no reading, and a default-mode run
/// takes `distinct-elements`, records it, and the rule does not apply. The contrast, `B` bound to
/// `true`, holds by identity in every reading: both modes take the step and record nothing.
#[test]
fn a_failing_condition_at_an_unhooked_sort_bool_reads_the_point() {
    let syntax = parse_definition(UNHOOKED_BOOL_CONDITION).expect("the definition parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    assert_decided(&definition, r#"chk{}(\dv{SortBool{}}("true"))"#, "ok{}()");
    let failing = r#"chk{}(\dv{SortBool{}}("false"))"#;
    assert_eq!(
        leaves(&run(&definition, failing, ReadingMode::Strict)),
        [(
            printed(&definition, failing),
            vec![],
            Some(OpenPoints::from(POINT))
        )]
    );
    assert_eq!(
        leaves(&run(&definition, failing, ReadingMode::Default)),
        [(printed(&definition, failing), vec![DISTINCT], None)]
    );
}

/// `K` with `kseq` and `dotk`, `KEQUAL.eq` (`eqK`) on it, and the hookless token sort `Key`
/// below `KItem`: the goal side reads `KEQUAL` comparisons of one-item sequences. Written F1
/// sentences state the one value of `kseq` and `dotk`, which under `functional{}()` alone would
/// rest on kk:t397-functional-attribute-alone.
const GOAL_KEQUAL: &str = r#"
[] module MAIN
  sort SortKItem{} []
  sort SortK{} []
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  sort SortKey{} [hasDomainValues{}()]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortKey{}, SortKItem{}}(From:SortKey{})))
      [subsort{SortKey{}, SortKItem{}}()]
  symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), functional{}()]
  symbol dotk{}() : SortK{} [constructor{}(), functional{}()]
  axiom{R} \exists{R}(Result:SortK{},
      \equals{SortK{}, R}(kseq{}(K0:SortKItem{}, K1:SortK{}), Result:SortK{})) [functional{}()]
  axiom{R} \exists{R}(Result:SortK{}, \equals{SortK{}, R}(dotk{}(), Result:SortK{}))
      [functional{}()]
  hooked-symbol eqK{}(SortK{}, SortK{}) : SortBool{}
    [function{}(), total{}(), hook{}("KEQUAL.eq")]
endmodule []
"#;

/// The goal side's `eqK(k1, k1) = true` is `\top` only where the literal `k1` denotes exactly one
/// element: `==K` applies pointwise (kk:t32-keq-ite), so over a `k1` of two elements the
/// comparison is `true` and `false` both, and over none it has no value (a8 2026-12-02 KEQUAL).
/// That is kk:t440-hookless-token-dv's sentence (b): a default-mode request takes
/// `distinct-elements` and records it, a strict one stops at the point, and work in no scope
/// leaves the predicate as written, as the hook leaves `k1 ==K k1`. The cause, a contrast
/// differing in it alone: `X ==K X = true`, over an element variable, one element in every
/// reading, is `\top` in every mode and in no scope, reading nothing.
#[test]
fn the_goal_side_reads_sentence_b_at_a_hookless_literal_compared_with_itself() {
    use k_rust_backend::open_point::{RequestAnswer, read_request};
    use k_rust_backend::rule::Predicate;
    use k_rust_backend::simplify::SimplificationOptions;

    let syntax = parse_definition(GOAL_KEQUAL).expect("the definition parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let k = |item: &str| format!("kseq{{}}({item}, dotk{{}}())");
    let predicate = |left: &str, right: &str| {
        let source = format!(
            r#"\equals{{SortBool{{}}, SortKItem{{}}}}(eqK{{}}({}, {}), \dv{{SortBool{{}}}}("true"))"#,
            k(left),
            k(right)
        );
        let syntax = k_rust_kore::kore::parser::parse_pattern(&source).expect("parses");
        definition
            .admit_unverified(&syntax, &[])
            .internalize_predicate()
            .expect("internalizes")
            .0
    };
    let simplified = |predicate: &Predicate| {
        crate::support::unstopped::simplify_predicate_with_solver(
            &definition,
            predicate,
            &[],
            SimplificationOptions::default(),
            &k_rust_backend::smt::NoSolver,
        )
        .ok()
    };
    let request = |mode, predicate: &Predicate| match read_request(mode, &definition, &[], || {
        simplified(predicate)
    }) {
        RequestAnswer::Answered { value, readings } => Ok((
            value,
            readings
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>(),
        )),
        RequestAnswer::Open(points) => Err(points),
    };

    let literal = key("k1");
    let identity = predicate(&literal, &literal);
    assert_eq!(
        request(ReadingMode::Default, &identity),
        Ok((Some(Predicate::True), vec![DISTINCT]))
    );
    assert_eq!(
        request(ReadingMode::Strict, &identity),
        Err(OpenPoints::from(POINT))
    );
    assert_eq!(simplified(&identity), Some(identity.clone()));

    let variable = "X:SortKItem{}";
    let with_variable = predicate(variable, variable);
    let rewritten = Ok((Some(Predicate::True), vec![]));
    assert_eq!(request(ReadingMode::Default, &with_variable), rewritten);
    assert_eq!(request(ReadingMode::Strict, &with_variable), rewritten);
    assert_eq!(simplified(&with_variable), Some(Predicate::True));
}
