//! The hooks whose applications off their described arguments K's text leaves silent.
//!
//! A hook with no evaluator (`LIST.fill`, `STRING.replace`, `BYTES.memset`, the `RANGEMAP`
//! hooks) is a partial function with no equation: a step whose result holds one of its
//! applications on values takes its successor under `⌈f(a)⌉` and keeps a trivial leaf under
//! `¬⌈f(a)⌉`, assuming neither (the parameters kk:t356-list-off-range for `fillList`,
//! kk:t175-replace-negative-count, kk:t179-memset-bounds and kk:t355-rangemap-off-domain are
//! never read there).

use std::sync::Arc;

use k_rust_backend::builtin::UnsupportedHookReason;
use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::open_point::{OpenPoint, ReadingMode};
use k_rust_backend::rewrite::{
    ExecutionOptions, HaltReason, IndeterminateReason, Pattern, execute,
};
use k_rust_backend::rule::Predicate;
use k_rust_backend::simplify::SimplificationError;
use k_rust_backend::term::Term;
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

const MODES: [ReadingMode; 2] = [ReadingMode::Default, ReadingMode::Strict];

/// The sorts and hooks of the tests: `Int`, `String`, `Bytes`, a `List` of `KItem`, a
/// `RangeMap`, and the unevaluated hooks over them.
const PRELUDE: &str = r#"
  sort SortKItem{} []
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
  hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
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
  hooked-symbol fillList{}(SortList{}, SortInt{}, SortInt{}, SortKItem{}) : SortList{}
    [function{}(), hook{}("LIST.fill")]

  hooked-symbol replace{}(SortString{}, SortString{}, SortString{}, SortInt{}) : SortString{}
    [function{}(), hook{}("STRING.replace")]
  hooked-symbol memsetBytes{}(SortBytes{}, SortInt{}, SortInt{}, SortInt{}) : SortBytes{}
    [function{}(), hook{}("BYTES.memset")]

  hooked-sort SortRangeMap{}
    [hook{}("RANGEMAP.RangeMap"), unit{}(Lbl'Stop'RangeMap{}()),
     element{}(Lbl'Unds'r'PipeDash-GT-Unds'{}()), concat{}(Lbl'Unds'RangeMap'Unds'{}())]
  hooked-symbol Lbl'Stop'RangeMap{}() : SortRangeMap{}
    [function{}(), total{}(), hook{}("RANGEMAP.unit")]
  hooked-symbol Lbl'Unds'RangeMap'Unds'{}(SortRangeMap{}, SortRangeMap{}) : SortRangeMap{}
    [function{}(), hook{}("RANGEMAP.concat"), assoc{}(), comm{}()]
  hooked-symbol Lbl'Unds'r'PipeDash-GT-Unds'{}(SortKItem{}, SortKItem{}) : SortRangeMap{}
    [function{}(), hook{}("RANGEMAP.elementRng")]
  hooked-symbol rangeLookup{}(SortRangeMap{}, SortKItem{}) : SortKItem{}
    [function{}(), hook{}("RANGEMAP.lookup")]

  hooked-symbol pow{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.pow")]
  hooked-symbol powmod{}(SortInt{}, SortInt{}, SortInt{}) : SortInt{}
    [function{}(), hook{}("INT.powmod")]
  hooked-symbol ite{}(SortBool{}, SortInt{}, SortInt{}) : SortInt{}
    [function{}(), total{}(), hook{}("KEQUAL.ite")]
  hooked-symbol get{}(SortList{}, SortInt{}) : SortKItem{} [function{}(), hook{}("LIST.get")]
  hooked-symbol set{}(SortList{}, SortInt{}, SortKItem{}) : SortList{}
    [function{}(), hook{}("LIST.update")]
  hooked-symbol updateList{}(SortList{}, SortInt{}, SortList{}) : SortList{}
    [function{}(), hook{}("LIST.updateAll")]
  hooked-symbol makeList{}(SortInt{}, SortKItem{}) : SortList{} [function{}(), hook{}("LIST.make")]
  hooked-symbol range{}(SortList{}, SortInt{}, SortInt{}) : SortList{}
    [function{}(), hook{}("LIST.range")]

  hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
    [function{}(), total{}(), hook{}("INT.eq")]
  hooked-symbol geInt{}(SortInt{}, SortInt{}) : SortBool{}
    [function{}(), total{}(), hook{}("INT.ge"), smt-hook{}(">=")]
  hooked-symbol orBool{}(SortBool{}, SortBool{}) : SortBool{}
    [function{}(), total{}(), hook{}("BOOL.or")]
  symbol goI{}(SortInt{}) : SortC{} [constructor{}()]
  symbol doneII{}(SortInt{}, SortInt{}) : SortC{} [constructor{}()]
  hooked-symbol sizeList{}(SortList{}) : SortInt{} [function{}(), total{}(), hook{}("LIST.size")]
  symbol f{}(SortInt{}) : SortInt{} [function{}()]

  sort SortC{} []
  symbol go{}() : SortC{} [constructor{}()]
  symbol doneI{}(SortInt{}) : SortC{} [constructor{}()]
  symbol goL{}(SortList{}) : SortC{} [constructor{}()]
  symbol goS{}(SortString{}) : SortC{} [constructor{}()]
  symbol goB{}(SortBytes{}) : SortC{} [constructor{}()]
  symbol goR{}(SortRangeMap{}) : SortC{} [constructor{}()]
  symbol doneL{}(SortList{}) : SortC{} [constructor{}()]
  symbol doneS{}(SortString{}) : SortC{} [constructor{}()]
  symbol doneB{}(SortBytes{}) : SortC{} [constructor{}()]
  symbol doneK{}(SortKItem{}) : SortC{} [constructor{}()]
"#;

fn definition(axioms: &str) -> BackendDefinition {
    let source = format!("[]\nmodule MAIN\n{PRELUDE}\n{axioms}\nendmodule []\n");
    let syntax = parse_definition(&source).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
}

fn int(value: i64) -> String {
    format!(r#"\dv{{SortInt{{}}}}("{value}")"#)
}

fn item(value: i64) -> String {
    format!(r#"inj{{SortInt{{}}, SortKItem{{}}}}({})"#, int(value))
}

/// The list of `items`, as `ListItem(..) ListItem(..)`.
fn list(items: &[i64]) -> String {
    items
        .iter()
        .map(|value| format!("LblListItem{{}}({})", item(*value)))
        .reduce(|left, right| format!("Lbl'Unds'List'Unds'{{}}({left}, {right})"))
        .unwrap_or_else(|| "Lbl'Stop'List{}()".into())
}

/// The rewrite axiom `left => wrap(application)`, labelled `go`.
fn go(left: &str, wrap: &str, application: &str) -> String {
    format!(
        r#"axiom{{}} \rewrites{{SortC{{}}}}(
            \and{{SortC{{}}}}({left}, \top{{SortC{{}}}}()),
            {wrap}{{}}({application})
        ) [label{{}}("go")]"#
    )
}

/// The run of `definition` from `initial` in reading mode `mode`.
fn run(
    definition: &BackendDefinition,
    initial: &str,
    mode: ReadingMode,
) -> k_rust_backend::rewrite::ExecutionResult {
    execute(
        definition,
        Pattern {
            term: internal_term(definition, initial),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
    )
}

/// The run from `go()` of `go() => wrap(application)`, `application` a hook's application to
/// values, stops before the step in both reading modes: the hook has no evaluator, and a hooked
/// application on values that it cannot evaluate is the unsupported-hook refusal of `hook` (the
/// first such application the step's result holds). No reading is taken.
fn assert_refused(wrap: &str, application: &str, hook: &str) {
    let definition = definition(&go("go{}()", wrap, application));
    for mode in MODES {
        let result = run(&definition, "go{}()", mode);
        let [leaf] = result.leaves.as_slice() else {
            panic!(
                "{application} {mode:?}: expected one leaf, found {:#?}",
                result.leaves
            );
        };
        assert_eq!(leaf.depth, 0, "{application} {mode:?}");
        assert_eq!(
            leaf.pattern.term,
            internal_term(&definition, "go{}()"),
            "{application} {mode:?}"
        );
        assert!(
            matches!(
                &leaf.halt_reason,
                HaltReason::Simplification(SimplificationError::UnsupportedHook {
                    hook: refused,
                    reason: UnsupportedHookReason::NotImplemented,
                    ..
                }) if refused == hook
            ),
            "{application} {mode:?}: {:#?}",
            leaf.halt_reason
        );
        assert!(leaf.readings().is_empty(), "{application} {mode:?}");
    }
}

/// The run from `start` of `left => wrap(application)` splits on the application's definedness
/// in both reading modes: a trivial leaf under `¬⌈instance⌉` and the successor under
/// `⌈instance⌉`, the application kept unevaluated (`instance`: `application` as the step
/// instantiates it).
fn assert_splits_on_definedness(
    left: &str,
    start: &str,
    wrap: &str,
    application: &str,
    instance: &str,
) {
    let definition = definition(&go(left, wrap, application));
    for mode in MODES {
        assert_splits_in(&definition, start, wrap, instance, mode);
    }
}

fn assert_splits_in(
    definition: &BackendDefinition,
    start: &str,
    wrap: &str,
    application: &str,
    mode: ReadingMode,
) {
    let initial = Pattern {
        term: internal_term(definition, start),
        constraints: Vec::new(),
    };
    let applied = internal_term(definition, application);
    // The opaque `\ceil` of an application whose operand is symbolic.
    let obligation = Predicate::Ceil(applied.clone());
    let result = run(definition, start, mode);
    let [first, second] = result.leaves.as_slice() else {
        panic!(
            "{application} {mode:?}: expected two leaves, found {:#?}",
            result.leaves
        );
    };
    let (trivial, guarded) = if matches!(first.halt_reason, HaltReason::Trivial { .. }) {
        (first, second)
    } else {
        (second, first)
    };
    assert!(
        matches!(&trivial.halt_reason, HaltReason::Trivial { depth: 1, rule_id: Some(rule), .. } if rule == "go"),
        "{application}: {trivial:#?}"
    );
    assert_eq!(trivial.pattern.term, initial.term, "{application}");
    assert_eq!(
        trivial.pattern.constraints,
        vec![Predicate::Not(Arc::new(obligation.clone()))],
        "{application}: {trivial:#?}"
    );
    assert!(
        matches!(guarded.halt_reason, HaltReason::Stuck),
        "{application}: {guarded:#?}"
    );
    assert_eq!(
        guarded.pattern.term,
        internal_term(definition, &format!("{wrap}{{}}({application})")),
        "{application}"
    );
    // The successor's term holds the application, so its own definedness entails the
    // obligation, which the leaf drops.
    assert_eq!(
        guarded.pattern.constraints,
        Vec::new(),
        "{application}: {guarded:#?}"
    );
    assert!(
        result.leaves.iter().all(|leaf| leaf.readings().is_empty()),
        "{application}: {:#?}",
        result.leaves
    );
}

/// `fillList(L, index, length, 0)` with `L` as given.
fn fill(list: &str, index: i64, length: i64) -> String {
    format!(
        "fillList{{}}({list}, {}, {}, {})",
        int(index),
        int(length),
        item(0)
    )
}

fn replace(source: &str) -> String {
    format!(
        r#"replace{{}}({source}, \dv{{SortString{{}}}}("a"), \dv{{SortString{{}}}}("b"), {})"#,
        int(-1)
    )
}

fn memset(bytes: &str) -> String {
    format!(
        "memsetBytes{{}}({bytes}, {}, {}, {})",
        int(1),
        int(5),
        int(0)
    )
}

fn range_lookup(map: &str) -> String {
    format!("rangeLookup{{}}({map}, {})", item(1))
}

/// On values each of these hooks is refused, in both modes, before any step: no successor, no
/// `⌈f(a)⌉` split and no reading. So a strict run at `fillList(L, -1, 1, 0)` (t356's band (4))
/// gives this refusal, not `open(list-off-range)`, and a default run no value and no reading.
/// A `RangeMap` value is itself an application of a `RANGEMAP` hook, which is refused first.
#[test]
fn the_unevaluated_hooks_are_refused_on_values_off_their_described_arguments() {
    let pair = list(&[1, 2]);
    // kk:t356-list-off-range: past the end (band (2)'s analogue), and band (4).
    assert_refused("doneL", &fill(&pair, 1, 2), "LIST.fill");
    assert_refused("doneL", &fill(&pair, -1, 1), "LIST.fill");
    // kk:t175-replace-negative-count.
    assert_refused(
        "doneS",
        &replace(r#"\dv{SortString{}}("aa")"#),
        "STRING.replace",
    );
    // kk:t179-memset-bounds.
    assert_refused(
        "doneB",
        &memset(r#"\dv{SortBytes{}}("ab")"#),
        "BYTES.memset",
    );
    // kk:t355-rangemap-off-domain.
    assert_refused(
        "doneK",
        &range_lookup("Lbl'Stop'RangeMap{}()"),
        "RANGEMAP.unit",
    );
}

/// On a symbolic operand each of these hooks is a partial function with no equation: the step
/// takes its successor under `⌈f(a)⌉` and keeps a trivial leaf under `¬⌈f(a)⌉`, in both modes,
/// taking no reading.
#[test]
fn the_unevaluated_hooks_split_on_their_definedness_at_a_symbolic_operand() {
    let variable = |sort: &str| format!("X:{sort}{{}}");
    let start = |sort: &str| format!("V:{sort}{{}}");
    // The constructor and sort of the start, the result's wrapper, and the application of the
    // operand.
    type Case = (&'static str, &'static str, &'static str, fn(&str) -> String);
    let cases: [Case; 5] = [
        ("goL", "SortList", "doneL", |list| fill(list, -1, 1)),
        ("goL", "SortList", "doneL", |list| fill(list, 1, 2)),
        ("goS", "SortString", "doneS", replace),
        ("goB", "SortBytes", "doneB", memset),
        ("goR", "SortRangeMap", "doneK", range_lookup),
    ];
    for (go, sort, wrap, application) in cases {
        assert_splits_on_definedness(
            &format!("{go}{{}}({})", variable(sort)),
            &format!("{go}{{}}({})", start(sort)),
            wrap,
            &application(&variable(sort)),
            &application(&start(sort)),
        );
    }
}

/// One leaf of a run: its term as the internal term prints, its readings as (parameter,
/// reading), and the open point it halted at, if it did.
type Leaf = (String, Vec<(&'static str, &'static str)>, Option<OpenPoint>);

fn leaves(result: &k_rust_backend::rewrite::ExecutionResult) -> Vec<Leaf> {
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
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint { point, .. }) => {
                        Some(*point)
                    }
                    _ => None,
                },
            )
        })
        .collect()
}

/// What a default-mode run gives at an open point: the successor's argument, or no value.
enum Pick {
    Value(String),
    NoValue,
}

/// The run of `go() => wrap(application)` from `go()`, `application` at the open point `point`:
/// a strict run stops before the step at `open(<parameter>)`, taking no reading; a default-mode
/// run takes the reading `reading` the registry's choice gives there, records it on its leaf,
/// and gives the successor `wrap(value)`, or none where the reading gives the application no
/// value (the leaf is then `go()` itself, which no rule rewrites).
fn assert_reads(
    wrap: &str,
    application: &str,
    point: OpenPoint,
    reading: &'static str,
    pick: Pick,
) {
    let definition = definition(&go("go{}()", wrap, application));
    let printed = |source: &str| format!("{:?}", internal_term(&definition, source));
    let start = printed("go{}()");
    assert_eq!(
        leaves(&run(&definition, "go{}()", ReadingMode::Strict)),
        [(start.clone(), vec![], Some(point))],
        "{application}: strict"
    );
    let end = match pick {
        Pick::Value(value) => printed(&format!("{wrap}{{}}({value})")),
        Pick::NoValue => start,
    };
    assert_eq!(
        leaves(&run(&definition, "go{}()", ReadingMode::Default)),
        [(end, vec![(point.parameter, reading)], None)],
        "{application}: default"
    );
}

fn pow(base: i64, exponent: i64) -> String {
    format!("pow{{}}({}, {})", int(base), int(exponent))
}

fn powmod(base: i64, exponent: i64, modulus: i64) -> String {
    format!(
        "powmod{{}}({}, {}, {})",
        int(base),
        int(exponent),
        int(modulus)
    )
}

/// kk:t202-int-pow-negative's instances: at a negative exponent, for every base, the open point
/// int-pow-negative. The policy picks `integer-power` at `|A| = 1` (`1 ^Int -3 = 1`,
/// `(-1) ^Int -3 = -1`) and `no-value` elsewhere (`2 ^Int -1`, `0 ^Int -1`).
#[test]
fn a_negative_power_is_the_point_int_pow_negative() {
    let point = OpenPoint::INT_POW_NEGATIVE;
    for (base, exponent, value) in [(1, -3, 1), (-1, -3, -1), (-1, -2, 1)] {
        assert_reads(
            "doneI",
            &pow(base, exponent),
            point,
            "integer-power",
            Pick::Value(int(value)),
        );
    }
    for (base, exponent) in [(2, -1), (0, -1), (-3, -2)] {
        assert_reads(
            "doneI",
            &pow(base, exponent),
            point,
            "no-value",
            Pick::NoValue,
        );
    }
}

/// kk:t208-int-powmod-negative's instances: at a negative exponent and a modulus that is not 0,
/// the open point int-powmod-negative, whose policy picks as int-pow-negative's at the same base
/// and exponent: `1 ^%Int -3 5 = 1`, and `2 ^%Int -1 5` has no value. (The entry's
/// `(-1) ^%Int -3 5 = -1` is the t-division remainder; k-rust's remainder there is Euclidean,
/// 4, a separate question this test does not settle.) A zero modulus is no point.
#[test]
fn a_negative_power_modulo_is_the_point_int_powmod_negative() {
    let point = OpenPoint::INT_POWMOD_NEGATIVE;
    assert_reads(
        "doneI",
        &powmod(1, -3, 5),
        point,
        "integer-power",
        Pick::Value(int(1)),
    );
    assert_reads("doneI", &powmod(2, -1, 5), point, "no-value", Pick::NoValue);
    let definition = definition(&go("go{}()", "doneI", &powmod(2, -1, 0)));
    for mode in MODES {
        assert_eq!(
            leaves(&run(&definition, "go{}()", mode)),
            [(
                format!("{:?}", internal_term(&definition, "go{}()")),
                vec![],
                None
            )],
            "{mode:?}"
        );
    }
}

/// kk:t356-list-off-range's instances at `L = ListItem(1) ListItem(2)`, each the open point
/// list-off-range, whose default `no-value` a default-mode run takes: `range(L, 1, 2)`, `L[2]`,
/// `L[-3]`, `L[2 <- 9]`, `makeList(-1, 0)`, `updateList(L, 1, ListItem(8) ListItem(9))` (band
/// (2)); the from-end band (4), `L[-1 <- 9]` and `updateList(L, -1, ListItem(8))`, whose
/// `from-back-update` answer is the update from the end (`builtin::list`'s tests), but whose
/// default answer is `no-value`'s; and band (3), `updateList(L, -1, ListItem(8) ListItem(9))`.
/// (`fillList` has no evaluator: `the_unevaluated_hooks_are_refused_on_values_off_their_described_arguments`.)
#[test]
fn a_list_operation_off_its_range_is_the_point_list_off_range() {
    let pair = list(&[1, 2]);
    let point = OpenPoint::LIST_OFF_RANGE;
    for (wrap, application) in [
        (
            "doneL",
            format!("range{{}}({pair}, {}, {})", int(1), int(2)),
        ),
        ("doneK", format!("get{{}}({pair}, {})", int(2))),
        ("doneK", format!("get{{}}({pair}, {})", int(-3))),
        ("doneL", format!("set{{}}({pair}, {}, {})", int(2), item(9))),
        ("doneL", format!("makeList{{}}({}, {})", int(-1), item(0))),
        (
            "doneL",
            format!("updateList{{}}({pair}, {}, {})", int(1), list(&[8, 9])),
        ),
        (
            "doneL",
            format!("set{{}}({pair}, {}, {})", int(-1), item(9)),
        ),
        (
            "doneL",
            format!("updateList{{}}({pair}, {}, {})", int(-1), list(&[8])),
        ),
        (
            "doneL",
            format!("updateList{{}}({pair}, {}, {})", int(-1), list(&[8, 9])),
        ),
    ] {
        assert_reads(wrap, &application, point, "no-value", Pick::NoValue);
    }
    // Within the list every operation is determined, in both modes.
    for (wrap, application, value) in [
        ("doneK", format!("get{{}}({pair}, {})", int(-2)), item(1)),
        (
            "doneL",
            format!("set{{}}({pair}, {}, {})", int(1), item(9)),
            list(&[1, 9]),
        ),
        (
            "doneL",
            format!("updateList{{}}({pair}, {}, {})", int(1), list(&[8])),
            list(&[1, 8]),
        ),
    ] {
        let definition = definition(&go("go{}()", wrap, &application));
        for mode in MODES {
            assert_eq!(
                leaves(&run(&definition, "go{}()", mode)),
                [(
                    format!(
                        "{:?}",
                        internal_term(&definition, &format!("{wrap}{{}}({value})"))
                    ),
                    vec![],
                    None
                )],
                "{application} {mode:?}"
            );
        }
    }
}

/// `#if true #then 1 #else 2 ^Int -1 #fi`: a hooked application is strict in its arguments
/// (`σ(…⊥…) = ⊥`), so the untaken branch's point decides whether the conditional has a value.
/// A strict run stops there; a default-mode run takes `no-value`, records it, and the step has
/// no successor.
#[test]
fn an_untaken_branch_at_an_open_point_is_read() {
    assert_reads(
        "doneI",
        &format!(
            r#"ite{{}}(\dv{{SortBool{{}}}}("true"), {}, {})"#,
            int(1),
            pow(2, -1)
        ),
        OpenPoint::INT_POW_NEGATIVE,
        "no-value",
        Pick::NoValue,
    );
}

/// Whether the load discharged the definedness of each rewrite rule.
fn rules_discharged(definition: &BackendDefinition) -> Vec<bool> {
    definition
        .rewrite_theory()
        .values()
        .flat_map(|groups| groups.values())
        .flatten()
        .map(|rule| rule.rule.computed_attributes.definedness_discharged)
        .collect()
}

/// The attributes of a sentence of k-rust's embedded `domains.md` at line `line`, as kompile
/// writes them.
fn embedded_domains(line: u32) -> String {
    format!(
        r#"org'Stop'kframework'Stop'attributes'Stop'Source{{}}("Source(krust-builtin://domains.md)"), org'Stop'kframework'Stop'attributes'Stop'Location{{}}("Location({line},3,{line},155)")"#
    )
}

/// k-rust's ceil equation of `^Int` (`domains.md`:3082, AM-12), as the embedded `domains.md`
/// gives it: `⌈I1 ^Int I2⌉ = (I2 >=Int 0 orBool I1 ==Int 1 orBool I1 ==Int -1)`, the policy's
/// readings of int-pow-negative.
fn power_ceil_equation() -> String {
    ceil_equation_of_pow(
        &format!(
            "orBool{{}}(geInt{{}}(I2:SortInt{{}}, {zero}), orBool{{}}(eqInt{{}}(I1:SortInt{{}}, {one}), eqInt{{}}(I1:SortInt{{}}, {minus})))",
            zero = int(0),
            one = int(1),
            minus = int(-1),
        ),
        &embedded_domains(3082),
    )
}

/// The ceil equation `⌈I1 ^Int I2⌉ = (condition == true)` with `attributes` beside
/// `simplification`.
fn ceil_equation_of_pow(condition: &str, attributes: &str) -> String {
    format!(
        r#"axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{R, R}}(
            \ceil{{SortInt{{}}, R}}(pow{{}}(I1:SortInt{{}}, I2:SortInt{{}})),
            \equals{{SortBool{{}}, R}}({condition}, \dv{{SortBool{{}}}}("true"))
        )) [simplification{{}}(), {attributes}]"#
    )
}

/// The load takes no reading (it withholds every point): a rule whose right side's definedness
/// rests on an open point keeps its obligation, whatever the default would answer there. With
/// the ceil equation of `^Int`, `goI(X) => doneI(1 ^Int X)` is defined for every `X` under
/// `integer-power` (`1 ^Int X` is 1 at a negative `X`), which the load does not take, in
/// whatever scope it is loaded in; `goI(X) => doneI(X ^Int 2)` is at no point, and is
/// discharged.
#[test]
fn the_load_keeps_the_obligation_of_a_rule_at_an_open_point() {
    let x = "X:SortInt{}";
    for scope in [None, Some(ReadingMode::Default)] {
        let _scope = scope.map(k_rust_backend::open_point::ReadingScope::enter);
        for (application, discharged) in [
            (format!("pow{{}}({}, {x})", int(1)), false),
            (format!("pow{{}}({x}, {})", int(2)), true),
        ] {
            let rule = go(&format!("goI{{}}({x})"), "doneI", &application);
            assert_eq!(
                rules_discharged(&definition(&format!("{}\n{rule}", power_ceil_equation()))),
                [discharged],
                "{application} {scope:?}"
            );
        }
    }
}

/// k-rust's ceil equation of `^Int` at an exponent that may be negative, where the open region
/// `V < 0` is feasible, is read only by a default-mode run, which takes the policy's reading at
/// the base and records it: from `goI(V)`, `doneI(1 ^Int V)` is defined (`integer-power`), one
/// successor. A strict run takes no reading and does not stop: the step splits on what every
/// reading gives (`V >= 0`, or the opaque atom), a successor under it and a trivial leaf under
/// its negation, which holds in every reading.
#[test]
fn a_symbolic_power_domain_is_read_only_in_default_mode() {
    let x = "X:SortInt{}";
    let rule = go(
        &format!("goI{{}}({x})"),
        "doneI",
        &format!("pow{{}}({}, {x})", int(1)),
    );
    let definition = definition(&format!("{}\n{rule}", power_ceil_equation()));
    let start = "goI{}(V:SortInt{})";
    let successor = format!(
        "{:?}",
        internal_term(
            &definition,
            &format!("doneI{{}}(pow{{}}({}, V:SortInt{{}}))", int(1))
        )
    );
    assert_eq!(
        leaves(&run(&definition, start, ReadingMode::Default)),
        [(
            successor.clone(),
            vec![("int-pow-negative", "integer-power")],
            None
        )]
    );
    let strict = leaves(&run(&definition, start, ReadingMode::Strict));
    assert_eq!(strict.len(), 2, "{strict:#?}");
    assert!(
        strict
            .iter()
            .all(|(_, readings, open)| readings.is_empty() && open.is_none()),
        "{strict:#?}"
    );
    assert!(
        strict.iter().any(|(term, _, _)| *term == successor),
        "{strict:#?}"
    );
}

/// The run of `definition` from `start` under the path condition `constraint`, in `mode`, with
/// `solver`.
fn run_under(
    definition: &BackendDefinition,
    start: &str,
    constraint: &str,
    mode: ReadingMode,
    solver: &dyn k_rust_backend::smt::SmtSolver,
) -> k_rust_backend::rewrite::ExecutionResult {
    k_rust_backend::rewrite::execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, start),
            constraints: vec![Predicate::Term(internal_term(definition, constraint))],
        },
        ExecutionOptions {
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        solver,
    )
}

/// A run's leaves as (term, halt, readings), for messages.
fn summary(
    result: &k_rust_backend::rewrite::ExecutionResult,
) -> Vec<(
    &Term,
    &HaltReason,
    Vec<k_rust_backend::open_point::ParameterReading>,
)> {
    result
        .leaves
        .iter()
        .map(|leaf| (&leaf.pattern.term, &leaf.halt_reason, leaf.readings()))
        .collect()
}

/// The run from `start` under `constraint` has one leaf, `successor`, stuck, with no reading,
/// in both modes: the step decided the definedness exactly, splitting on nothing.
#[cfg(feature = "z3")]
fn assert_decided_exactly(
    definition: &BackendDefinition,
    start: &str,
    constraint: &str,
    successor: &str,
) {
    let solver = k_rust_backend::smt::Z3Solver::new(definition).expect("the solver starts");
    let successor = internal_term(definition, successor);
    for mode in MODES {
        let result = run_under(definition, start, constraint, mode, &solver);
        let [leaf] = result.leaves.as_slice() else {
            panic!("{mode:?}: one leaf: {:#?}", summary(&result));
        };
        assert_eq!(
            leaf.pattern.term,
            successor,
            "{mode:?}: {:#?}",
            summary(&result)
        );
        assert!(
            matches!(leaf.halt_reason, HaltReason::Stuck),
            "{mode:?}: {:#?}",
            summary(&result)
        );
        assert!(
            leaf.readings().is_empty(),
            "{mode:?}: {:#?}",
            summary(&result)
        );
    }
}

/// (a) Where the path condition excludes the open region, the domain is decided exactly in
/// every mode, with no reading and no stop: from `goI(V)` under `V >=Int 0`,
/// `goI(X) => doneI(1 ^Int X)` steps to its one successor, though `1 ^Int V` is defined under
/// the default's `integer-power` at a negative `V` too.
#[cfg(feature = "z3")]
#[test]
fn a_power_whose_open_region_the_path_excludes_is_decided_exactly() {
    let rule = go(
        "goI{}(X:SortInt{})",
        "doneI",
        &format!("pow{{}}({}, X:SortInt{{}})", int(1)),
    );
    let definition = definition(&format!("{}\n{rule}", power_ceil_equation()));
    assert_decided_exactly(
        &definition,
        "goI{}(V:SortInt{})",
        &format!("geInt{{}}(V:SortInt{{}}, {})", int(0)),
        &format!("doneI{{}}(pow{{}}({}, V:SortInt{{}}))", int(1)),
    );
}

/// (b) The same at a list: from `goL(V)` under `size(V) >=Int 2`, `goL(X) => doneK(X[1])` steps
/// to its one successor in both modes, with no reading, past the end of `V` being excluded.
/// Without the condition a default-mode run reads list-off-range's `no-value`, recorded, and a
/// strict one splits on the definedness.
#[cfg(feature = "z3")]
#[test]
fn a_list_read_whose_open_region_the_path_excludes_is_decided_exactly() {
    let rule = go(
        "goL{}(X:SortList{})",
        "doneK",
        &format!("get{{}}(X:SortList{{}}, {})", int(1)),
    );
    let definition = definition(&rule);
    let successor = format!("doneK{{}}(get{{}}(V:SortList{{}}, {}))", int(1));
    assert_decided_exactly(
        &definition,
        "goL{}(V:SortList{})",
        &format!("geInt{{}}(sizeList{{}}(V:SortList{{}}), {})", int(2)),
        &successor,
    );
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("the solver starts");
    let free = |mode| {
        k_rust_backend::rewrite::execute_with_solver(
            &definition,
            Pattern {
                term: internal_term(&definition, "goL{}(V:SortList{})"),
                constraints: Vec::new(),
            },
            ExecutionOptions {
                reading_mode: mode,
                ..ExecutionOptions::default()
            },
            &solver,
        )
    };
    let default = free(ReadingMode::Default);
    assert!(
        default.leaves.iter().all(|leaf| leaf
            .readings()
            .iter()
            .any(|reading| reading.parameter == "list-off-range" && reading.reading == "no-value")),
        "{:#?}",
        summary(&default)
    );
    let strict = free(ReadingMode::Strict);
    assert_eq!(strict.leaves.len(), 2, "{:#?}", summary(&strict));
    assert!(
        strict.leaves.iter().all(|leaf| leaf.readings().is_empty()),
        "{:#?}",
        summary(&strict)
    );
}

/// A solver that answers every satisfiability question `unknown` and leaves validity to Z3.
#[cfg(feature = "z3")]
struct UnknownSatisfiability<'a>(&'a k_rust_backend::smt::Z3Solver);

#[cfg(feature = "z3")]
impl k_rust_backend::smt::SmtSolver for UnknownSatisfiability<'_> {
    fn is_sat(
        &self,
        _predicates: &[Predicate],
        _substitution: &k_rust_backend::substitution::Substitution,
    ) -> k_rust_backend::stop::Stoppable<
        Result<k_rust_backend::smt::Satisfiability, k_rust_backend::smt::SmtError>,
    > {
        Ok(Ok(k_rust_backend::smt::Satisfiability::Unknown(
            "forced".into(),
        )))
    }

    fn check_predicates(
        &self,
        known: &[Predicate],
        substitution: &k_rust_backend::substitution::Substitution,
        checked: &[Predicate],
    ) -> k_rust_backend::stop::Stoppable<
        Result<k_rust_backend::smt::Validity, k_rust_backend::smt::SmtError>,
    > {
        self.0.check_predicates(known, substitution, checked)
    }
}

/// (c) Only `unsat` excludes the open region: under `V >=Int 5`, which excludes `V < 0` only
/// semantically, Z3's `unsat` decides `1 ^Int V`'s definedness exactly with no reading, while a
/// solver answering `unknown` leaves the region feasible, so that a default-mode run reads the
/// policy's `integer-power` there and records it.
#[cfg(feature = "z3")]
#[test]
fn an_unknown_answer_leaves_the_open_region_feasible() {
    let rule = go(
        "goI{}(X:SortInt{})",
        "doneI",
        &format!("pow{{}}({}, X:SortInt{{}})", int(1)),
    );
    let definition = definition(&format!("{}\n{rule}", power_ceil_equation()));
    let start = "goI{}(V:SortInt{})";
    let constraint = format!("geInt{{}}(V:SortInt{{}}, {})", int(5));
    assert_decided_exactly(
        &definition,
        start,
        &constraint,
        &format!("doneI{{}}(pow{{}}({}, V:SortInt{{}}))", int(1)),
    );
    let z3 = k_rust_backend::smt::Z3Solver::new(&definition).expect("the solver starts");
    let unknown = UnknownSatisfiability(&z3);
    let result = run_under(
        &definition,
        start,
        &constraint,
        ReadingMode::Default,
        &unknown,
    );
    assert!(
        result.leaves.iter().any(|leaf| leaf
            .readings()
            .iter()
            .any(|reading| reading.parameter == "int-pow-negative"
                && reading.reading == "integer-power")),
        "{:#?}",
        summary(&result)
    );
}

/// A ceil equation of `^Int` the definition writes itself is an axiom of it, no reading of an
/// open point, and is read in every mode: with `⌈I1 ^Int I2⌉ = (I1 ==Int 7)`,
/// `goI(X) => doneI(7 ^Int X)` steps to one successor in a strict run too, with no reading.
/// The same equation as k-rust's own `domains.md` writes it (its `Source`) is read only in
/// default mode, and a strict run splits on the definedness.
#[test]
fn a_definitions_own_ceil_equation_of_a_power_is_read_in_strict_mode() {
    let rule = go(
        "goI{}(X:SortInt{})",
        "doneI",
        &format!("pow{{}}({}, X:SortInt{{}})", int(7)),
    );
    let condition = format!("eqInt{{}}(I1:SortInt{{}}, {})", int(7));
    let successor = format!(
        "{:?}",
        internal_term(
            &definition(&rule),
            &format!("doneI{{}}(pow{{}}({}, V:SortInt{{}}))", int(7))
        )
    );
    let own = definition(&format!(
        "{}\n{rule}",
        ceil_equation_of_pow(&condition, r#"label{}("user-pow")"#)
    ));
    for mode in MODES {
        assert_eq!(
            leaves(&run(&own, "goI{}(V:SortInt{})", mode)),
            [(successor.clone(), vec![], None)],
            "{mode:?}"
        );
    }
    let builtin = definition(&format!(
        "{}\n{rule}",
        ceil_equation_of_pow(&condition, &embedded_domains(3082))
    ));
    let strict = leaves(&run(&builtin, "goI{}(V:SortInt{})", ReadingMode::Strict));
    assert_eq!(strict.len(), 2, "{strict:#?}");
}

/// kk:t208-int-powmod-negative: `^%Int`'s point is answered by int-pow-negative's policy at the
/// same base and exponent, and recorded under its own parameter: a default-mode run applying
/// `1 ^Int -3` and `1 ^%Int -3 5` (and `-1 ^Int -3`, `-1 ^%Int -3 5`) records both parameters at
/// one pick, `integer-power`.
#[test]
fn a_power_and_its_remainder_at_one_base_and_exponent_take_one_pick() {
    for (base, power, remainder) in [(1, 1, 1), (-1, -1, 4)] {
        let definition = definition(&go(
            "go{}()",
            "doneII",
            &format!("{}, {}", pow(base, -3), powmod(base, -3, 5)),
        ));
        assert_eq!(
            leaves(&run(&definition, "go{}()", ReadingMode::Default)),
            [(
                format!(
                    "{:?}",
                    internal_term(
                        &definition,
                        &format!("doneII{{}}({}, {})", int(power), int(remainder))
                    )
                ),
                vec![
                    ("int-pow-negative", "integer-power"),
                    ("int-powmod-negative", "integer-power")
                ],
                None
            )],
            "{base}"
        );
    }
}

/// A strict run's split at a symbolic power whose open region is feasible: the successor's side,
/// run to its end, keeps the opaque definedness in its path condition, so its end is no decided
/// one (k-rust-fuzz's decided end has no constraint and no variable, `exec::run`). From `goI(V)`,
/// `goI(X) => doneI(#if true #then 0 #else 1 ^Int X #fi)`: the conditional is strict in its
/// untaken branch, the step's result `doneI(0)` holds no power, and its leaf carries the atom.
#[test]
fn a_split_end_keeps_its_opaque_definedness_and_is_no_decided_end() {
    let rule = go(
        "goI{}(X:SortInt{})",
        "doneI",
        &format!(
            r#"ite{{}}(\dv{{SortBool{{}}}}("true"), {}, pow{{}}({}, X:SortInt{{}}))"#,
            int(0),
            int(1)
        ),
    );
    let definition = definition(&format!("{}\n{rule}", power_ceil_equation()));
    let result = run(&definition, "goI{}(V:SortInt{})", ReadingMode::Strict);
    let end = internal_term(&definition, &format!("doneI{{}}({})", int(0)));
    let [successor] = result
        .leaves
        .iter()
        .filter(|leaf| leaf.pattern.term == end)
        .collect::<Vec<_>>()[..]
    else {
        panic!("one end at doneI(0): {:#?}", summary(&result));
    };
    assert!(
        matches!(successor.halt_reason, HaltReason::Stuck),
        "{:#?}",
        summary(&result)
    );
    let carried = format!("{:?}", successor.pattern.constraints);
    assert!(
        carried.contains("Defined(") && carried.contains("\"pow\""),
        "the end carries the atom: {carried}"
    );
    let decided = successor.pattern.constraints.is_empty()
        && successor.pattern.term.attributes().variables.is_empty();
    assert!(!decided, "{carried}");
    assert!(successor.readings().is_empty(), "{carried}");
}

/// A condition whose decision read an open point is decided again on every path, so that each
/// takes (and records) the reading in its own scope, and a strict scope stops there: the
/// condition memo keeps no verdict that answered a point. `f(X) = X requires X ^Int -1 ==Int X`,
/// with the request `f(1)` four times on one thread: default, default, strict, default.
#[test]
fn a_memoised_condition_that_read_an_open_point_reads_it_again_on_every_path() {
    use k_rust_backend::open_point::{ParameterReading, RequestAnswer, read_request};
    use k_rust_backend::simplify::SimplificationOptions;
    let equation = format!(
        r#"axiom{{R}} \implies{{R}}(
            \and{{R}}(
                \equals{{SortBool{{}}, R}}(
                    eqInt{{}}(pow{{}}(X:SortInt{{}}, {}), X:SortInt{{}}),
                    \dv{{SortBool{{}}}}("true")
                ),
                \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, X:SortInt{{}}), \top{{R}}())
            ),
            \equals{{SortInt{{}}, R}}(f{{}}(X0:SortInt{{}}), \and{{SortInt{{}}}}(X:SortInt{{}}, \top{{SortInt{{}}}}()))
        ) [label{{}}("f-pow")]"#,
        int(-1)
    );
    let definition = definition(&equation);
    let subject = internal_term(&definition, &format!("f{{}}({})", int(1)));
    let request = |mode| {
        read_request(mode, &[], || {
            crate::support::unstopped::simplify(
                &definition,
                &subject,
                SimplificationOptions::default(),
            )
            .map(|simplified| simplified.term)
        })
    };
    let read = RequestAnswer::Answered {
        value: Ok(internal_term(&definition, &int(1))),
        readings: vec![ParameterReading {
            parameter: "int-pow-negative",
            reading: "integer-power",
        }],
    };
    assert_eq!(request(ReadingMode::Default), read);
    assert_eq!(request(ReadingMode::Default), read);
    assert_eq!(
        request(ReadingMode::Strict),
        RequestAnswer::Open(OpenPoint::INT_POW_NEGATIVE)
    );
    assert_eq!(request(ReadingMode::Default), read);
}
