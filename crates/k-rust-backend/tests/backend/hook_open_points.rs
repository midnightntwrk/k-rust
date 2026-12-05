//! The hooks whose applications off their described arguments K's text leaves silent.
//!
//! A hook with no evaluator (`LIST.fill`, `STRING.replace`), or one whose evaluator refuses
//! off its stated values (`BYTES.memset`, here at a run that leaves `dest`), is a partial
//! function with no equation: a step whose result
//! holds one of its applications on a symbolic operand takes its successor under `⌈f(a)⌉` and
//! keeps a leaf under `¬⌈f(a)⌉`, assuming neither (the parameters kk:t356-list-off-range
//! for `fillList`, kk:t175-replace-negative-count, kk:t179-memset-bounds and
//! kk:t355-rangemap-off-domain are never read there; `rangeLookup` of a symbolic map is left
//! unevaluated as such a hook is). Under `¬⌈f(a)⌉` the rule applies with a right-hand side that
//! has no value, which rule-blocks-with-undefined-result decides (kk:t03-applied-rule-blocks):
//! a default-mode step records `applied-blocks`, a strict run stops before the step. On values
//! the application is a term whose value and definedness the
//! backend does not compute: that split would rest on its unknown `⌈f(a)⌉`, so the step is the
//! unsupported-hook refusal instead.

use std::sync::Arc;

use k_rust_backend::builtin::UnsupportedHookReason;
use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::evaluation::EvaluationMode;
use k_rust_backend::open_point::{OpenPoint, OpenPoints, ReadingMode};
use k_rust_backend::rewrite::{
    ExecutionOptions, HaltReason, IndeterminateReason, Pattern, execute,
};
use k_rust_backend::rule::Predicate;
use k_rust_backend::simplify::{OneValueFacts, SimplificationError};
use k_rust_backend::smt::SmtError;
use k_rust_backend::term::{Term, TermKind};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{internal_term, with_constructor_axioms};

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
  sort SortRange{} []
  symbol rng{}(SortKItem{}, SortKItem{}) : SortRange{} [constructor{}()]
  hooked-symbol Lbl'Unds'r'PipeDash-GT-Unds'{}(SortRange{}, SortKItem{}) : SortRangeMap{}
    [function{}(), hook{}("RANGEMAP.elementRng"), injective{}()]
  hooked-symbol rangeLookup{}(SortRangeMap{}, SortKItem{}) : SortKItem{}
    [function{}(), hook{}("RANGEMAP.lookup")]
  hooked-symbol rangeLookupOrDefault{}(SortRangeMap{}, SortKItem{}, SortKItem{}) : SortKItem{}
    [function{}(), total{}(), hook{}("RANGEMAP.lookupOrDefault")]
  hooked-symbol rangeInKeys{}(SortKItem{}, SortRangeMap{}) : SortBool{}
    [function{}(), total{}(), hook{}("RANGEMAP.in_keys")]
  hooked-symbol findRange{}(SortRangeMap{}, SortKItem{}) : SortRange{}
    [function{}(), hook{}("RANGEMAP.find_range")]
  hooked-symbol rangeSize{}(SortRangeMap{}) : SortInt{}
    [function{}(), total{}(), hook{}("RANGEMAP.size")]
  hooked-symbol rangeIncluded{}(SortRangeMap{}, SortRangeMap{}) : SortBool{}
    [function{}(), total{}(), hook{}("RANGEMAP.inclusion")]
  hooked-symbol rangeChoice{}(SortRangeMap{}) : SortKItem{}
    [function{}(), hook{}("RANGEMAP.choice")]
  hooked-symbol rangeUpdate{}(SortRangeMap{}, SortRange{}, SortKItem{}) : SortRangeMap{}
    [function{}(), hook{}("RANGEMAP.updateRng")]
  hooked-symbol rangeRemove{}(SortRangeMap{}, SortRange{}) : SortRangeMap{}
    [function{}(), hook{}("RANGEMAP.removeRng")]
  hooked-symbol rangeRemoveAll{}(SortRangeMap{}, SortRangeSet{}) : SortRangeMap{}
    [function{}(), hook{}("RANGEMAP.removeAll")]
  hooked-symbol rangeDifference{}(SortRangeMap{}, SortRangeMap{}) : SortRangeMap{}
    [function{}(), total{}(), hook{}("RANGEMAP.difference")]
  hooked-symbol rangeUpdateAll{}(SortRangeMap{}, SortRangeMap{}) : SortRangeMap{}
    [function{}(), total{}(), hook{}("RANGEMAP.updateAll")]
  hooked-symbol rangeKeys{}(SortRangeMap{}) : SortRangeSet{}
    [function{}(), total{}(), hook{}("RANGEMAP.keys")]
  hooked-symbol rangeKeysList{}(SortRangeMap{}) : SortList{}
    [function{}(), hook{}("RANGEMAP.keys_list")]
  hooked-symbol rangeValues{}(SortRangeMap{}) : SortList{}
    [function{}(), hook{}("RANGEMAP.values")]
  symbol doneT{}(SortRangeSet{}) : SortC{} [constructor{}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortRange{}, SortKItem{}}(From:SortRange{})))
      [subsort{SortRange{}, SortKItem{}}()]
  hooked-sort SortRangeSet{}
    [hook{}("SET.Set"), unit{}(rangeSetUnit{}()), element{}(rangeSetItem{}()),
     concat{}(rangeSetConcat{}())]
  hooked-symbol rangeSetUnit{}() : SortRangeSet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol rangeSetItem{}(SortKItem{}) : SortRangeSet{}
    [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol rangeSetConcat{}(SortRangeSet{}, SortRangeSet{}) : SortRangeSet{}
    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]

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
  symbol doneR{}(SortRange{}) : SortC{} [constructor{}()]
  symbol doneZ{}(SortBool{}) : SortC{} [constructor{}()]
"#;

fn definition(axioms: &str) -> BackendDefinition {
    let source = format!("[]\nmodule MAIN\n{PRELUDE}\n{axioms}\nendmodule []\n");
    // kompile's no-confusion and injectivity sentences for the constructors: the tests are
    // about the hooks, not about kk:t396-ctor-attribute-alone.
    let syntax = with_constructor_axioms(parse_definition(&source).expect("the definition parses"));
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
    k_rust_backend::rewrite::execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, initial),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
}

/// The run from `go()` of `go() => wrap(application)`, `application` a hook's application to
/// values, stops before the step in both reading modes: the hook has no evaluator, so the
/// application's value and definedness are not computed, and the step, whose result's
/// definedness rests on that application's `\ceil`, is the unsupported-hook refusal of `hook`
/// (the first such application the step's carried conditions hold). No reading is taken.
///
/// (Moved cause, same outcome: the simplification of the step's result was the refusal at once;
/// it now leaves the application unevaluated, and the attempt refuses the `\ceil` it would carry,
/// `simplify::refuse_uncomputed_applications`.)
fn assert_refused(wrap: &str, application: &str, hook: &str) {
    assert_refused_in("", wrap, application, hook);
}

/// [`assert_refused`] in a definition holding `sentences` beside the prelude.
fn assert_refused_in(sentences: &str, wrap: &str, application: &str, hook: &str) {
    let definition = definition(&format!("{sentences}\n{}", go("go{}()", wrap, application)));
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
/// in default mode: the instances under `¬⌈instance⌉` and the successor under `⌈instance⌉`,
/// the application kept unevaluated (`instance`: `application` as the step instantiates it).
/// The run has no solver, so nothing shows that the undefined instances exist: their leaf ends
/// `Indeterminate` for the missing solver, naming the rule, never a trivial leaf. Nothing
/// refutes them either, and at them the rule applies with a right-hand side that has no value,
/// so the step records `applied-blocks` ([`APPLIED_BLOCKS`]): under it they have no successor
/// and are not final, under `undefined-rhs-does-not-block` no rule applies to them and they are
/// final. A strict run so stops before the step at `open(rule-blocks-with-undefined-result)`
/// ([`assert_stops_at_blocking`]).
fn assert_splits_on_definedness(
    left: &str,
    start: &str,
    wrap: &str,
    application: &str,
    instance: &str,
) {
    let definition = definition(&go(left, wrap, application));
    assert_splits_in(
        &definition,
        start,
        wrap,
        instance,
        ReadingMode::Default,
        &[APPLIED_BLOCKS],
    );
    assert_stops_at_blocking(&definition, start);
}

/// The strict run of `definition` from `start` stops before its first step at
/// `open(rule-blocks-with-undefined-result)`, taking no reading: the step's rule applies at
/// instances not refuted with a right-hand side that has no value, where the readings of the
/// parameter differ (kk:t03-applied-rule-blocks, kk:t06-final-configuration).
fn assert_stops_at_blocking(definition: &BackendDefinition, start: &str) {
    assert_eq!(
        leaves(&run(definition, start, ReadingMode::Strict)),
        [(
            format!("{:?}", internal_term(definition, start)),
            vec![],
            Some(OpenPoints::from(
                OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
            ))
        )],
        "{start}: strict"
    );
}

/// [`assert_splits_on_definedness`]'s split in reading mode `mode`, every leaf recording
/// `readings` (parameter, reading).
fn assert_splits_in(
    definition: &BackendDefinition,
    start: &str,
    wrap: &str,
    application: &str,
    mode: ReadingMode,
    readings: &[(&'static str, &'static str)],
) {
    let result = run(definition, start, mode);
    let [first, second] = result.leaves.as_slice() else {
        panic!(
            "{application} {mode:?}: expected two leaves, found {:#?}",
            result.leaves
        );
    };
    let undecided_part = |halt: &HaltReason| {
        matches!(
            halt,
            HaltReason::Indeterminate(IndeterminateReason::Smt {
                rule_id,
                error: SmtError::Unavailable,
            }) if rule_id == "go"
        )
    };
    let (undefined, guarded) = if undecided_part(&first.halt_reason) {
        (first, second)
    } else {
        (second, first)
    };
    assert!(
        undecided_part(&undefined.halt_reason),
        "{application}: {undefined:#?}"
    );
    assert!(
        !result
            .leaves
            .iter()
            .any(|leaf| matches!(leaf.halt_reason, HaltReason::Trivial { .. })),
        "{application}: {:#?}",
        result.leaves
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
    let listed = |leaf: &k_rust_backend::rewrite::ExecutionLeaf| {
        leaf.readings()
            .iter()
            .map(|reading| (reading.parameter, reading.reading))
            .collect::<Vec<_>>()
    };
    // The undecided part claims no end and asks no count; the guarded successor, an end the
    // step wrote, also records its count ([`END_COUNT`]; re-recorded, ruling a8). The two differ
    // only there: `readings` (the split's own, `applied-blocks`) is on both, the count on the
    // end alone. The split's definedness `⌈wrap(a)⌉ = ⌈a⌉` rests on the wrapper's at least one
    // value, which kk:t400-ctor-functional's two readings both give (its reason (2), (5)), so it
    // asks nothing; its at most one value, the count, rests only on the end's claim, never on a
    // leaf beside it (`step::ask_owed_count_at_end`).
    assert_eq!(
        undefined.pattern.term,
        internal_term(definition, start),
        "{application}: the undefined part is the start"
    );
    assert_eq!(listed(undefined), readings, "{application}: undefined part");
    let mut ended = readings.to_vec();
    ended.push(END_COUNT);
    ended.sort_unstable();
    assert_eq!(listed(guarded), ended, "{application}: guarded end");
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

const RANGE_UNIT: &str = "Lbl'Stop'RangeMap{}()";

/// The range `[low, high)`.
fn range(low: i64, high: i64) -> String {
    format!("rng{{}}({}, {})", item(low), item(high))
}

/// `[low, high) r|-> value`.
fn range_element(low: i64, high: i64, value: i64) -> String {
    format!(
        "Lbl'Unds'r'PipeDash-GT-Unds'{{}}({}, {})",
        range(low, high),
        item(value)
    )
}

/// The concatenation `left right`.
fn range_concat(left: &str, right: &str) -> String {
    format!("Lbl'Unds'RangeMap'Unds'{{}}({left}, {right})")
}

/// `map [ [low, high) <- 1 ]`.
fn range_update(map: &str, low: i64, high: i64) -> String {
    format!("rangeUpdate{{}}({map}, {}, {})", range(low, high), item(1))
}

/// `map [ [low, high) <- undef ]`.
fn range_remove(map: &str, low: i64, high: i64) -> String {
    format!("rangeRemove{{}}({map}, {})", range(low, high))
}

/// `removeAll(map, SetItem([low, high)) ..)`.
fn range_remove_all(map: &str, ranges: &[(i64, i64)]) -> String {
    let set = ranges
        .iter()
        .map(|(low, high)| {
            format!(
                "rangeSetItem{{}}(inj{{SortRange{{}}, SortKItem{{}}}}({}))",
                range(*low, *high)
            )
        })
        .reduce(|left, right| format!("rangeSetConcat{{}}({left}, {right})"))
        .unwrap_or_else(|| "rangeSetUnit{}()".into());
    format!("rangeRemoveAll{{}}({map}, {set})")
}

/// The range map of `pieces`, `[low, high) r|-> value` each, concatenated.
fn range_map(pieces: &[(i64, i64, i64)]) -> String {
    pieces
        .iter()
        .map(|(low, high, value)| range_element(*low, *high, *value))
        .reduce(|left, right| range_concat(&left, &right))
        .unwrap_or_else(|| RANGE_UNIT.to_owned())
}

/// The value the run of `go() => wrap(application)` gives in both reading modes, taking no
/// reading of the hook: the RANGEMAP hooks whose answers rest on no open point. The end
/// `wrap(value)` the step wrote asks only its count: a default-mode run records it, a strict
/// one reaches the end and stops there ([`END_COUNT`]; re-recorded, ruling a8).
fn assert_range_value(wrap: &str, application: &str, value: &str) {
    let definition = definition(&go("go{}()", wrap, application));
    let end = format!(
        "{:?}",
        internal_term(&definition, &format!("{wrap}{{}}({value})"))
    );
    assert_eq!(
        leaves(&run(&definition, "go{}()", ReadingMode::Strict)),
        [stopped_at_end(end.clone())],
        "{application}: strict"
    );
    assert_eq!(
        leaves(&run(&definition, "go{}()", ReadingMode::Default)),
        [(end, vec![END_COUNT], None)],
        "{application}: default"
    );
}

/// The RANGEMAP hooks on ground range maps with Int bounds (domains.md, "Range Maps"), where no
/// open point is read: `[A, B)` holds the keys `A <= K < B`, the concatenation binds both maps'
/// keys, and lookup, membership, the default lookup and inclusion (kk:t467-rangemap-inclusion)
/// read keys and values only, whatever the writing.
#[test]
fn range_map_hooks_on_ground_maps_read_keys_and_values() {
    let map = range_concat(&range_element(0, 2, 1), &range_element(5, 7, 2));
    let split = range_concat(&range_element(0, 1, 1), &range_element(1, 2, 1));
    let lookup = |map: &str, key: i64| format!("rangeLookup{{}}({map}, {})", item(key));
    assert_range_value("doneK", &lookup(&map, 0), &item(1));
    assert_range_value("doneK", &lookup(&map, 1), &item(1));
    assert_range_value("doneK", &lookup(&map, 6), &item(2));
    // A split writing of one value binds its keys as one range does.
    assert_range_value("doneK", &lookup(&split, 1), &item(1));
    let or_default = |key: i64| {
        format!(
            "rangeLookupOrDefault{{}}({map}, {}, {})",
            item(key),
            item(9)
        )
    };
    assert_range_value("doneK", &or_default(5), &item(2));
    assert_range_value("doneK", &or_default(2), &item(9));
    assert_range_value("doneK", &or_default(7), &item(9));
    let in_keys = |key: i64| format!("rangeInKeys{{}}({}, {map})", item(key));
    let truth = |value: bool| format!(r#"\dv{{SortBool{{}}}}("{value}")"#);
    assert_range_value("doneZ", &in_keys(1), &truth(true));
    assert_range_value("doneZ", &in_keys(2), &truth(false));
    assert_range_value("doneZ", &in_keys(-1), &truth(false));
    assert_range_value(
        "doneZ",
        &format!("rangeInKeys{{}}({}, {RANGE_UNIT})", item(0)),
        &truth(false),
    );
    // find_range and size of a writing that fuses nothing read no writing.
    assert_range_value(
        "doneR",
        &format!("findRange{{}}({map}, {})", item(6)),
        &range(5, 7),
    );
    assert_range_value("doneI", &format!("rangeSize{{}}({map})"), &int(2));
    assert_range_value("doneI", &format!("rangeSize{{}}({RANGE_UNIT})"), &int(0));
    // Contiguous ranges of different values are two ranges.
    let two_values = range_concat(&range_element(0, 1, 1), &range_element(1, 2, 2));
    assert_range_value("doneI", &format!("rangeSize{{}}({two_values})"), &int(2));
    // kk:t467-rangemap-inclusion's points.
    let included = |left: &str, right: &str| format!("rangeIncluded{{}}({left}, {right})");
    for (left, right, value) in [
        (range_element(0, 2, 1), range_element(0, 5, 1), true),
        (range_element(0, 5, 1), range_element(0, 2, 1), false),
        (range_element(0, 2, 1), range_element(1, 3, 1), false),
        (range_element(0, 2, 1), range_element(0, 2, 2), false),
        (range_element(0, 2, 1), split.clone(), true),
        (split.clone(), range_element(0, 2, 1), true),
        (map.clone(), map.clone(), true),
        (RANGE_UNIT.to_owned(), map.clone(), true),
        (map.clone(), RANGE_UNIT.to_owned(), false),
    ] {
        assert_range_value("doneZ", &included(&left, &right), &truth(value));
    }
    // choice of a map binding one key gives the key under choice-key, recorded.
    assert_reads(
        "doneK",
        &format!("rangeChoice{{}}({})", range_element(3, 4, 1)),
        OpenPoint::RANGEMAP_CHOICE_KEY_OR_RANGE,
        "choice-key",
        Pick::Value(item(3)),
    );
}

/// kk:t355-rangemap-off-domain: `M [ K ]` and `find_range(M, K)` at a key `M` does not bind,
/// and the concatenation of two maps whose ranges overlap, of different values or of one
/// (t355 (5)), have no value under the row's `no-value`: a strict run stops at the point, a
/// default run records the reading and has no successor.
#[test]
fn range_map_lookup_and_find_range_off_the_map_read_no_value() {
    let point = OpenPoint::RANGEMAP_OFF_DOMAIN;
    let map = range_element(0, 2, 1);
    for (wrap, application) in [
        ("doneK", format!("rangeLookup{{}}({map}, {})", item(5))),
        ("doneK", format!("rangeLookup{{}}({map}, {})", item(2))),
        ("doneK", range_lookup(RANGE_UNIT)),
        ("doneR", format!("findRange{{}}({map}, {})", item(5))),
        (
            "goR",
            range_concat(&range_element(0, 2, 1), &range_element(1, 3, 2)),
        ),
        (
            "goR",
            range_concat(&range_element(0, 2, 1), &range_element(1, 3, 1)),
        ),
    ] {
        assert_reads(wrap, &application, point, "no-value", Pick::NoValue);
    }
}

/// kk:t469-rangemap-element-choice-writings (3): `R r|-> V` at a range that holds no key, empty
/// or reversed, has no value under rangemap-empty-range-element's `empty-range-no-value`,
/// recorded at the element itself, also where a hook reads the map it is part of.
#[test]
fn range_map_element_at_an_empty_range_has_no_value() {
    let point = OpenPoint::RANGEMAP_EMPTY_RANGE_ELEMENT;
    for (wrap, application) in [
        ("goR", range_element(3, 3, 1)),
        ("goR", range_element(5, 3, 1)),
        // Beside a proper element that stands, the improper one still answers its own point.
        (
            "goR",
            range_concat(&range_element(0, 2, 1), &range_element(3, 3, 1)),
        ),
        (
            "doneI",
            format!("rangeSize{{}}({})", range_element(3, 3, 1)),
        ),
        ("doneK", range_lookup(&range_element(5, 3, 1))),
    ] {
        assert_reads(
            wrap,
            &application,
            point,
            "empty-range-no-value",
            Pick::NoValue,
        );
    }
}

/// kk:t469-rangemap-element-choice-writings (4): `choice(.RangeMap)` has no value under
/// rangemap-choice-empty's `empty-no-value`; at a map binding two or more keys `choice-key`
/// gives a bound key the text does not select (kk:t716-rangemap-choice-which-key, decided
/// `rest`): a strict run stops at rangemap-choice-which-key, and a default-mode run takes the
/// decided `rest`, recorded beside `choice-key`: the application stays unevaluated, one key the
/// map binds that no sentence names, at every writing of the map (one range of two keys, two
/// ranges concatenated in either order). Moved: the default-mode run took krust's pick
/// `least-first` and ended at the least key, 0, a value models of `rest` that choose another
/// key falsify (cause: a8's ruling of 2026-12-04, T716REST).
#[test]
fn range_map_choice_reads_its_rows() {
    assert_reads(
        "doneK",
        &format!("rangeChoice{{}}({RANGE_UNIT})"),
        OpenPoint::RANGEMAP_CHOICE_EMPTY,
        "empty-no-value",
        Pick::NoValue,
    );
    let point = OpenPoint::RANGEMAP_CHOICE_WHICH_KEY;
    let low = range_element(0, 1, 1);
    let high = range_element(10, 11, 2);
    // Every reading gives the application a value (a key `M` binds), so the step applies in
    // both modes; a strict run stops when it simplifies the step's result.
    for map in [
        range_element(0, 2, 1),
        range_concat(&low, &high),
        range_concat(&high, &low),
    ] {
        let application = format!("rangeChoice{{}}({map})");
        let definition = definition(&go("go{}()", "doneK", &application));
        let end = format!(
            "{:?}",
            internal_term(&definition, &format!("doneK{{}}({application})"))
        );
        assert_eq!(
            leaves(&execution(&definition, "go{}()", ReadingMode::Default)),
            // The end the step wrote also records its count ([`END_COUNT`]; re-recorded,
            // ruling a8).
            [(
                end,
                vec![
                    END_COUNT,
                    (
                        OpenPoint::RANGEMAP_CHOICE_KEY_OR_RANGE.parameter_name(),
                        "choice-key"
                    ),
                    (point.parameter_name(), "rest"),
                ],
                None
            )],
            "{application}: default"
        );
        let strict = strict_leaves(&execution(&definition, "go{}()", ReadingMode::Strict));
        assert!(
            strict.len() == 1 && strict[0].1.is_empty() && strict[0].2 == Some(point.into()),
            "{application}: strict: {strict:?}"
        );
    }
}

/// kk:t469-rangemap-element-choice-writings (5): `size` and `find_range` of
/// `([0, 1) r|-> 1) ([1, 2) r|-> 1)` rest on rangemap-contiguous-split-writing, whose `merged`
/// gives one range, `[0, 2)`.
#[test]
fn range_map_split_writing_reads_merged() {
    let point = OpenPoint::RANGEMAP_CONTIGUOUS_SPLIT_WRITING;
    let split = range_concat(&range_element(0, 1, 1), &range_element(1, 2, 1));
    assert_reads(
        "doneI",
        &format!("rangeSize{{}}({split})"),
        point,
        "merged",
        Pick::Value(int(1)),
    );
    assert_reads(
        "doneR",
        &format!("findRange{{}}({split}, {})", item(0)),
        point,
        "merged",
        Pick::Value(range(0, 2)),
    );
}

/// The range `[low, high)` as a `KItem`, an element of a `Set` or a `List` of the library's.
fn range_item(low: i64, high: i64) -> String {
    format!("inj{{SortRange{{}}, SortKItem{{}}}}({})", range(low, high))
}

/// The set of the ranges `ranges`.
fn range_set(ranges: &[(i64, i64)]) -> String {
    ranges
        .iter()
        .map(|(low, high)| format!("rangeSetItem{{}}({})", range_item(*low, *high)))
        .reduce(|left, right| format!("rangeSetConcat{{}}({left}, {right})"))
        .unwrap_or_else(|| "rangeSetUnit{}()".into())
}

/// The list of the `KItem`s `entries`, in order.
fn item_list(entries: &[String]) -> String {
    entries
        .iter()
        .map(|entry| format!("LblListItem{{}}({entry})"))
        .reduce(|left, right| format!("Lbl'Unds'List'Unds'{{}}({left}, {right})"))
        .unwrap_or_else(|| "Lbl'Stop'List{}()".into())
}

/// kk:t736-rangemap-keys-size and domains.md:621-625: `keys(M)` is the `Set` of the ranges of `M`,
/// determined at every map (a set has no order), in both modes with no reading. Of a split
/// writing of one value, `([0, 1) r|-> 1) ([1, 2) r|-> 1)`, it rests on
/// rangemap-contiguous-split-writing as `size` does, whose `merged` gives `SetItem([0, 2))`.
#[test]
fn range_map_keys_is_the_set_of_its_ranges() {
    let keys = |map: &str| format!("rangeKeys{{}}({map})");
    for (pieces, ranges) in [
        (vec![], vec![]),
        (vec![(3, 4, 1)], vec![(3, 4)]),
        (vec![(5, 7, 2), (0, 2, 1)], vec![(0, 2), (5, 7)]),
        // Contiguous ranges of different values are two ranges.
        (vec![(0, 1, 1), (1, 2, 2)], vec![(0, 1), (1, 2)]),
    ] {
        assert_range_value("doneT", &keys(&range_map(&pieces)), &range_set(&ranges));
    }
    let split = range_concat(&range_element(0, 1, 1), &range_element(1, 2, 1));
    assert_reads(
        "doneT",
        &keys(&split),
        OpenPoint::RANGEMAP_CONTIGUOUS_SPLIT_WRITING,
        "merged",
        Pick::Value(range_set(&[(0, 2)])),
    );
}

/// kk:t566-rangemap-keys-list-values: at zero or one pair, and at pairs whose values are all one
/// value, `keys_list(M)` and `values(M)` are determined, in both modes and in an execution with
/// no reading and no mark: `.List`, `ListItem([0, 2))` and `ListItem(1)`, and `values` of
/// `([0, 1) r|-> 5) ([3, 4) r|-> 5)` `ListItem(5) ListItem(5)` (t566 (4)).
#[test]
fn range_map_keys_list_and_values_at_one_pair_are_determined() {
    let one = range_map(&[(0, 2, 1)]);
    let same = range_map(&[(3, 4, 5), (0, 1, 5)]);
    for (application, value) in [
        (format!("rangeKeysList{{}}({RANGE_UNIT})"), item_list(&[])),
        (format!("rangeValues{{}}({RANGE_UNIT})"), item_list(&[])),
        (
            format!("rangeKeysList{{}}({one})"),
            item_list(&[range_item(0, 2)]),
        ),
        (format!("rangeValues{{}}({one})"), item_list(&[item(1)])),
        (
            format!("rangeValues{{}}({same})"),
            item_list(&[item(5), item(5)]),
        ),
    ] {
        assert_range_value("doneL", &application, &value);
        let definition = definition(&go("go{}()", "doneL", &application));
        let end = format!(
            "{:?}",
            internal_term(&definition, &format!("doneL{{}}({value})"))
        );
        // The end the step wrote asks only its count: recorded in default mode, a strict run's
        // stop at the end ([`END_COUNT`]; re-recorded, ruling a8).
        for mode in MODES {
            let result = execution(&definition, "go{}()", mode);
            let expected = match mode {
                ReadingMode::Default => (end.clone(), vec![END_COUNT], None),
                ReadingMode::Strict => stopped_at_end(end.clone()),
            };
            assert_eq!(leaves(&result), [expected], "{application}: {mode:?}");
            assert!(
                result.implementation_chosen_values.is_empty(),
                "{application}: {mode:?}"
            );
        }
    }
}

/// kk:t566-rangemap-keys-list-values (3): at two or more pairs the order of `keys_list(M)` and
/// `values(M)` is not stated, and it is no registry point. A default-mode execution takes krust's
/// order, ascending by lower bound whatever the writing, records no reading, and marks the class
/// `rangemap-order`, which names no registry row and cites t566. A strict execution takes no
/// order: the application is left unevaluated, defined, with no reading and no mark, as outside
/// an execution, and its final state holds it over the standing range map, with no refusal.
#[test]
fn range_map_keys_list_and_values_at_two_pairs_take_krusts_ascending_order() {
    use k_rust_backend::builtin::ChosenClass;
    use k_rust_backend::diagnostic::BackendDiagnostic;
    let map = range_map(&[(5, 7, 2), (0, 2, 1), (10, 11, 3)]);
    for (hook, application, value) in [
        (
            "RANGEMAP.keys_list",
            format!("rangeKeysList{{}}({map})"),
            item_list(&[range_item(0, 2), range_item(5, 7), range_item(10, 11)]),
        ),
        (
            "RANGEMAP.values",
            format!("rangeValues{{}}({map})"),
            item_list(&[item(1), item(2), item(3)]),
        ),
    ] {
        let definition = definition(&go("go{}()", "doneL", &application));
        let printed = |source: &str| format!("{:?}", internal_term(&definition, source));
        let default = execution(&definition, "go{}()", ReadingMode::Default);
        // The end the step wrote records its count ([`END_COUNT`]; re-recorded, ruling a8).
        assert_eq!(
            leaves(&default),
            [(
                printed(&format!("doneL{{}}({value})")),
                vec![END_COUNT],
                None
            )],
            "{application}: default"
        );
        let [chosen] = default.implementation_chosen_values.as_slice() else {
            panic!(
                "{application}: default: {:?}",
                default.implementation_chosen_values
            );
        };
        assert_eq!(
            (&*chosen.hook, chosen.class),
            (hook, ChosenClass::RangeMapOrder)
        );
        assert_eq!(chosen.class.name(), "rangemap-order");
        assert_eq!(
            chosen.class.ruling(),
            Some("kk:t566-rangemap-keys-list-values")
        );
        assert_eq!(
            k_rust_backend::registry_rows::chosen_row(hook, chosen.class),
            None
        );
        assert!(
            default.leaves[0]
                .diagnostics
                .iter()
                .any(|diagnostic| matches!(
                    diagnostic,
                    BackendDiagnostic::ImplementationChosenValue { hook: marked, class }
                        if &**marked == hook && *class == ChosenClass::RangeMapOrder
                )),
            "{application}: {:?}",
            default.leaves[0].diagnostics
        );
        let strict = execution(&definition, "go{}()", ReadingMode::Strict);
        let [leaf] = strict.leaves.as_slice() else {
            panic!("{application}: strict: {:#?}", strict.leaves);
        };
        assert_eq!(
            leaf.pattern.term,
            internal_term(&definition, &format!("doneL{{}}({application})")),
            "{application}: strict: {leaf:#?}"
        );
        assert!(leaf.readings().is_empty(), "{application}: strict");
        assert!(
            strict.implementation_chosen_values.is_empty(),
            "{application}: strict"
        );
        // The withheld application's detail names t566 (`builtin`'s
        // `the_range_map_order_cites_its_ruling`); the leaf, a final state holding it over the
        // range map argument, which stands as the map's writing, is no refusal (before, it was
        // refused at the element).
        // The final the step wrote asks its count ([`END_COUNT`]): the strict run stops there,
        // its state kept (re-recorded, ruling a8).
        assert!(
            matches!(
                leaf.halt_reason,
                HaltReason::Indeterminate(IndeterminateReason::OpenPoint { points, .. })
                    if points == OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT
            ),
            "{application}: strict halt: {:?}",
            leaf.halt_reason
        );
        assert!(
            !reports_an_unevaluated_hook(leaf),
            "{application}: strict: {leaf:#?}"
        );
    }
}

/// kk:t471-float2string-spelling: `Float2String(F)` is one string of Float's syntax that reads
/// back as `F`, and the text names none, no registry point. A default-mode execution takes
/// krust's canonical text, records no reading, and marks the class `float-spelling`, which names
/// no registry row and cites t471. A strict execution takes no spelling: the application is left
/// unevaluated, with no reading and no mark. At a zero token the string rests on
/// float-zero-literal-sign too: a default-mode execution records `written-sign` beside the mark,
/// and a strict one stops at that point, before the spelling is asked.
#[test]
fn float_to_string_takes_krusts_spelling_only_in_a_default_mode_execution() {
    use k_rust_backend::builtin::ChosenClass;
    const FLOAT_SPELLING: &str = r#"
  hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
  hooked-symbol float2String{}(SortFloat{}) : SortString{}
    [function{}(), total{}(), hook{}("STRING.float2string")]
"#;
    let float = |text: &str| format!(r#"\dv{{SortFloat{{}}}}("{text}")"#);
    let string = |text: &str| format!(r#"\dv{{SortString{{}}}}("{text}")"#);
    for (token, text, readings) in [
        ("1.5", "1.5000000000000000e+00p53x11", vec![]),
        ("1.5p20x8", "15e-1p20x8", vec![]),
        (
            "-0.0",
            "-0e+00p53x11",
            vec![("float-zero-literal-sign", "written-sign")],
        ),
    ] {
        let application = format!("float2String{{}}({})", float(token));
        let definition = definition(&format!(
            "{FLOAT_SPELLING}{}",
            go("go{}()", "doneS", &application)
        ));
        let printed = |source: &str| format!("{:?}", internal_term(&definition, source));
        let default = execution(&definition, "go{}()", ReadingMode::Default);
        // The end the step wrote also records its count ([`END_COUNT`]; re-recorded, ruling a8).
        let mut ended = readings;
        ended.push(END_COUNT);
        ended.sort_unstable();
        assert_eq!(
            leaves(&default),
            [(
                printed(&format!("doneS{{}}({})", string(text))),
                ended,
                None
            )],
            "{token}: default"
        );
        let [chosen] = default.implementation_chosen_values.as_slice() else {
            panic!(
                "{token}: default: {:?}",
                default.implementation_chosen_values
            );
        };
        assert_eq!(
            (&*chosen.hook, chosen.class),
            ("STRING.float2string", ChosenClass::FloatSpelling)
        );
        assert_eq!(chosen.class.name(), "float-spelling");
        assert_eq!(chosen.class.ruling(), Some("kk:t471-float2string-spelling"));
        assert_eq!(
            k_rust_backend::registry_rows::chosen_row("STRING.float2string", chosen.class),
            None
        );
        let strict = execution(&definition, "go{}()", ReadingMode::Strict);
        assert!(
            strict.implementation_chosen_values.is_empty(),
            "{token}: strict"
        );
        let [(term, readings, point)] = strict_leaves(&strict)
            .try_into()
            .unwrap_or_else(|leaves: Vec<Leaf>| panic!("{token}: strict: {leaves:?}"));
        assert!(readings.is_empty(), "{token}: strict");
        if token == "-0.0" {
            assert_eq!(
                point,
                Some(OpenPoint::FLOAT_ZERO_LITERAL_SIGN.into()),
                "{token}: strict"
            );
        } else {
            // The end the step wrote asks its count: the strict run stops there ([`END_COUNT`]).
            assert_eq!(
                term,
                printed(&format!("doneS{{}}({application})")),
                "{token}: strict"
            );
            assert_eq!(
                point,
                Some(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into()),
                "{token}: strict"
            );
        }
    }
}

/// Outside an execution no reading is taken: the applications at the rows' points are left
/// unevaluated.
#[test]
fn range_map_points_withhold_outside_an_execution() {
    let definition = definition("");
    let split = range_concat(&range_element(0, 1, 1), &range_element(1, 2, 1));
    for source in [
        format!("rangeLookup{{}}({}, {})", range_element(0, 2, 1), item(5)),
        format!("rangeSize{{}}({split})"),
        format!("rangeChoice{{}}({RANGE_UNIT})"),
        // The least key, krust's pick at rangemap-choice-which-key, is withheld (class `item`).
        format!("rangeChoice{{}}({})", range_element(0, 2, 1)),
        // The order of two pairs (class `rangemap-order`, kk:t566) is withheld, and so is keys
        // of a split writing, which rests on rangemap-contiguous-split-writing.
        format!("rangeKeysList{{}}({})", range_map(&[(0, 2, 1), (5, 7, 2)])),
        format!("rangeValues{{}}({})", range_map(&[(0, 2, 1), (5, 7, 2)])),
        format!("rangeKeys{{}}({split})"),
        range_element(3, 3, 1),
    ] {
        let term = internal_term(&definition, &source);
        let simplified = crate::support::unstopped::simplify(
            &definition,
            &term,
            k_rust_backend::simplify::SimplificationOptions::default(),
        )
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
        assert_eq!(simplified.term, term, "{source}");
    }
}

/// The RANGEMAP hooks that build a range map compute the bindings their descriptions state,
/// read through the observers, in both modes and with no reading: each result binds exactly the
/// keys of `expected` to its values (inclusion both ways, kk:t467-rangemap-inclusion), and has
/// `expected`'s number of ranges. Where no inserted range is contiguous to a range of one value,
/// the update fuses nothing and takes no reading.
#[test]
fn range_map_builders_compute_the_bindings_they_describe() {
    let truth = |value: bool| format!(r#"\dv{{SortBool{{}}}}("{value}")"#);
    let two_pieces = [(0, 2, 1), (5, 7, 2)];
    let two = range_map(&two_pieces);
    let five = range_map(&[(0, 5, 1)]);
    let update = |map: &str, low: i64, high: i64, value: i64| {
        format!(
            "rangeUpdate{{}}({map}, {}, {})",
            range(low, high),
            item(value)
        )
    };
    // A case: the application's text and the `[low, high) r|-> value` pieces of its value.
    type Case = (String, Vec<(i64, i64, i64)>);
    let cases: Vec<Case> = vec![
        // domains.md:564-566: the update binds the range to its value over the map.
        (update(&two, 1, 6, 3), vec![(0, 1, 1), (1, 6, 3), (6, 7, 2)]),
        (update(RANGE_UNIT, 0, 2, 1), vec![(0, 2, 1)]),
        (
            update(&five, 1, 2, 2),
            vec![(0, 1, 1), (1, 2, 2), (2, 5, 1)],
        ),
        // 574-577: the removal unbinds the range's keys, present or not.
        (range_remove(&five, 2, 3), vec![(0, 2, 1), (3, 5, 1)]),
        (range_remove(&five, 3, 9), vec![(0, 3, 1)]),
        (range_remove(&five, 7, 9), vec![(0, 5, 1)]),
        (range_remove(&two, 0, 7), vec![]),
        // 610-613: every range of the set.
        (
            range_remove_all(&five, &[(0, 1), (3, 4)]),
            vec![(1, 3, 1), (4, 5, 1)],
        ),
        (range_remove_all(&five, &[]), vec![(0, 5, 1)]),
        // 584-588: only the keys bound to the same value in both are removed.
        (
            format!(
                "rangeDifference{{}}({five}, {})",
                range_map(&[(2, 3, 1), (3, 4, 2)])
            ),
            vec![(0, 2, 1), (3, 5, 1)],
        ),
        (
            format!("rangeDifference{{}}({two}, {RANGE_UNIT})"),
            two_pieces.to_vec(),
        ),
        // 596-602: the second map's bindings over the first's.
        (
            format!("rangeUpdateAll{{}}({five}, {})", range_map(&[(3, 8, 2)])),
            vec![(0, 3, 1), (3, 8, 2)],
        ),
        (
            format!("rangeUpdateAll{{}}({RANGE_UNIT}, {two})"),
            two_pieces.to_vec(),
        ),
    ];
    for (built, pieces) in cases {
        let expected = range_map(&pieces);
        let included = |left: &str, right: &str| format!("rangeIncluded{{}}({left}, {right})");
        assert_range_value("doneZ", &included(&built, &expected), &truth(true));
        assert_range_value("doneZ", &included(&expected, &built), &truth(true));
        assert_range_value(
            "doneI",
            &format!("rangeSize{{}}({built})"),
            &int(pieces.len() as i64),
        );
    }
    // A result range is written with the bounds its arguments write: [1, 6) of the update.
    assert_range_value(
        "doneR",
        &format!("findRange{{}}({}, {})", update(&two, 1, 6, 3), item(3)),
        &range(1, 6),
    );
}

/// kk:t736-rangemap-keys-size: an update whose inserted range is contiguous to a range of the map
/// it updates, of one value, rests on rangemap-adjacent-keys-and-size, whose `merged` gives the
/// one range they make: `size` 1 and `find_range` `[0, 2)`, observed of a result written as one
/// range, which takes no further reading. A strict run stops at the update.
#[test]
fn range_map_update_beside_a_range_of_its_value_reads_merged() {
    let point = OpenPoint::RANGEMAP_ADJACENT_KEYS_AND_SIZE;
    let low = range_map(&[(0, 1, 1)]);
    let updated = range_update(&low, 1, 2);
    assert_reads(
        "doneI",
        &format!("rangeSize{{}}({updated})"),
        point,
        "merged",
        Pick::Value(int(1)),
    );
    assert_reads(
        "doneR",
        &format!("findRange{{}}({updated}, {})", item(0)),
        point,
        "merged",
        Pick::Value(range(0, 2)),
    );
    // An overlap of one value fuses too: [0, 5) |-> 1 updated at [3, 8) to 1 is one range.
    assert_reads(
        "doneI",
        &format!(
            "rangeSize{{}}({})",
            range_update(&range_map(&[(0, 5, 1)]), 3, 8)
        ),
        point,
        "merged",
        Pick::Value(int(1)),
    );
    assert_reads(
        "doneI",
        &format!(
            "rangeSize{{}}(rangeUpdateAll{{}}({low}, {}))",
            range_map(&[(1, 2, 1)])
        ),
        point,
        "merged",
        Pick::Value(int(1)),
    );
}

/// kk:t717-rangemap-update-improper-range: `M [ R <- V ]` at a range that holds no key, empty or
/// reversed, has no value under rangemap-update-improper-range's `update-no-value`, of a map
/// with keys and of `.RangeMap`; a strict run stops at the point.
#[test]
fn range_map_update_at_an_improper_range_reads_no_value() {
    let point = OpenPoint::RANGEMAP_UPDATE_IMPROPER_RANGE;
    let five = range_map(&[(0, 5, 1)]);
    for application in [
        range_update(&five, 3, 3),
        range_update(&five, 4, 2),
        range_update(&five, 9, 7),
        range_update(RANGE_UNIT, 3, 3),
    ] {
        assert_reads(
            "doneI",
            &format!("rangeSize{{}}({application})"),
            point,
            "update-no-value",
            Pick::NoValue,
        );
    }
}

/// kk:t717-rangemap-update-improper-range (2): a range that holds no key, empty or reversed,
/// unbinds none, so `M [ R <- undef ]` there is `M` and `removeAll(M, S)` the removal of `S`'s
/// other ranges (KCore's rel51 settles the point at `M` and drops its row). Both modes give that
/// map, record no reading and stop nowhere.
#[test]
fn range_map_removal_at_an_improper_range_is_the_map_unchanged() {
    let five = range_map(&[(0, 5, 1)]);
    let included = |left: &str, right: &str| format!("rangeIncluded{{}}({left}, {right})");
    let truth = r#"\dv{SortBool{}}("true")"#;
    // Each removal, beside the map it gives: M itself, or M less the proper ranges of the set.
    for (application, unchanged) in [
        (range_remove(&five, 3, 3), five.clone()),
        (range_remove(&five, 9, 7), five.clone()),
        (range_remove_all(&five, &[(4, 2)]), five.clone()),
        (
            range_remove_all(&five, &[(0, 1), (9, 9)]),
            range_map(&[(1, 5, 1)]),
        ),
    ] {
        assert_range_value("doneI", &format!("rangeSize{{}}({application})"), &int(1));
        assert_range_value("doneZ", &included(&unchanged, &application), truth);
        assert_range_value("doneZ", &included(&application, &unchanged), truth);
    }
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
    // (Moved: `.RangeMap [ [0, 2) <- 1 ]` was refused here, at the unit, for want of an update
    // evaluator; it is now `[0, 2) r|-> 1` (`range_map_builders_compute_the_bindings_they_describe`),
    // and a final state holding a range map is refused there, after the step
    // (`the_refusal_of_an_unevaluated_hook_names_its_registry_rows`).)
}

/// The message of the leaf of `go() => wrap(application)` in default mode, the refusal's or
/// none.
fn halt_message(wrap: &str, application: &str) -> (u64, Option<String>) {
    let definition = definition(&go("go{}()", wrap, application));
    let result = run(&definition, "go{}()", ReadingMode::Default);
    let [leaf] = result.leaves.as_slice() else {
        panic!(
            "{application}: expected one leaf, found {:#?}",
            result.leaves
        );
    };
    let message = match &leaf.halt_reason {
        HaltReason::Simplification(error) => Some(error.to_string()),
        _ => None,
    };
    (leaf.depth, message)
}

/// The refusal of a hook without an evaluator names the registry rows whose points are its
/// applications off their described arguments (`registry_rows::refusal_rows`): `fillList` at a
/// negative length alone (list-fill-negative-length, beside list-off-range), `replace` at a
/// negative count, and `memsetBytes` off its stated values (memset-bounds, memset-value-range,
/// bytes-negative-start, memset-negative-count, memset-empty-value-range,
/// memset-empty-off-range). Contrast: `L[i <- v]` in its range has an evaluator, steps, and names
/// no row, and no `RANGEMAP` refusal names one: the rows of its hooks are read by their
/// evaluators (a hook without an evaluator and without rows is `registry_rows`' unit test's).
#[test]
fn the_refusal_of_an_unevaluated_hook_names_its_registry_rows() {
    let pair = list(&[1, 2]);
    for (wrap, application, rows) in [
        (
            "doneL",
            fill(&pair, 0, -1),
            "registry row list-off-range, list-fill-negative-length",
        ),
        (
            "doneS",
            replace(r#"\dv{SortString{}}("aa")"#),
            "registry row replace-negative-count",
        ),
        (
            "doneB",
            memset(r#"\dv{SortBytes{}}("ab")"#),
            "registry row memset-bounds, memset-value-range, bytes-negative-start, \
             memset-negative-count, memset-empty-value-range, memset-empty-off-range",
        ),
    ] {
        let (depth, message) = halt_message(wrap, &application);
        let message = message.unwrap_or_else(|| panic!("{application}: expected the refusal"));
        assert_eq!(depth, 0, "{application}: {message}");
        assert!(message.contains("unsupported hook"), "{message}");
        assert!(message.contains(rows), "{application}: {message}");
    }
    // A range map in a final state is no refusal: its writing, `.RangeMap` included, is the
    // map's normal form (`range_map_writings_stand_in_a_final_state`).
    assert_eq!(halt_message("goR", &range_element(0, 2, 1)), (1, None));
    assert_eq!(
        halt_message("goR", &range_remove(RANGE_UNIT, 0, 2)),
        (1, None)
    );
    // In range, with an evaluator: the step is taken, no refusal, no row.
    assert_eq!(
        halt_message(
            "doneL",
            &format!("set{{}}({pair}, {}, {})", int(1), item(9))
        ),
        (1, None)
    );
}

/// Whether `leaf` carries an `unsupported-hook-unevaluated` diagnostic.
fn reports_an_unevaluated_hook(leaf: &k_rust_backend::rewrite::ExecutionLeaf) -> bool {
    leaf.diagnostics.iter().any(|diagnostic| {
        matches!(
            diagnostic,
            k_rust_backend::diagnostic::BackendDiagnostic::UnsupportedHookUnevaluated { .. }
        )
    })
}

/// A range map written with `.RangeMap`, `r|->` at proper Int ranges and constructor-like values,
/// and the concatenation of disjoint ones is the map's normal form (k-rust-a8's ruling of
/// 2026-11-29): an application of a function denotes the function's value at its arguments'
/// values, so the writing denotes the map wherever its parts do, and nothing is left to compute.
/// A run whose final state holds one ends there, the writing kept as it is (no order imposed:
/// `[5, 7) r|-> 2` before `[0, 2) r|-> 1`), with no refusal and no unsupported-hook report, in
/// both reading modes and taking no reading. Before, the final state was refused at the element
/// or the unit.
#[test]
fn range_map_writings_stand_in_a_final_state() {
    for map in [
        RANGE_UNIT.to_owned(),
        range_element(0, 2, 1),
        range_concat(&range_element(5, 7, 2), &range_element(0, 2, 1)),
        range_concat(RANGE_UNIT, &range_element(0, 2, 1)),
    ] {
        let definition = definition(&go("go{}()", "goR", &map));
        let printed = format!(
            "{:?}",
            internal_term(&definition, &format!("goR{{}}({map})"))
        );
        for mode in MODES {
            let result = run(&definition, "go{}()", mode);
            let [leaf] = result.leaves.as_slice() else {
                panic!("{map} {mode:?}: {:#?}", result.leaves);
            };
            assert_eq!(
                format!("{:?}", leaf.pattern.term),
                printed,
                "{map} {mode:?}"
            );
            // The final `goR(map)` the step wrote asks only its count, never a point of the
            // map: recorded in default mode, the strict run's stop at the end, the writing kept
            // ([`END_COUNT`]; re-recorded, ruling a8).
            let (count_asked, readings) = match mode {
                ReadingMode::Default => (
                    matches!(leaf.halt_reason, HaltReason::Stuck),
                    vec![END_COUNT],
                ),
                ReadingMode::Strict => (
                    matches!(
                        leaf.halt_reason,
                        HaltReason::Indeterminate(IndeterminateReason::OpenPoint { points, .. })
                            if points == OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT
                    ),
                    vec![],
                ),
            };
            assert!(count_asked, "{map} {mode:?}: {:?}", leaf.halt_reason);
            let listed = leaf
                .readings()
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>();
            assert_eq!(listed, readings, "{map} {mode:?}");
            assert!(
                !reports_an_unevaluated_hook(leaf),
                "{map} {mode:?}: {leaf:#?}"
            );
        }
    }
}

/// An observer reads a range map that stands in the configuration: `go() => goR(M)` with `M`
/// written by `elementRng` and `concat`, then `goR(M) => wrap(observe(M))`. The run ends on the
/// observer's value in both modes, with no unsupported-hook report on the way.
#[test]
fn an_observer_reads_a_range_map_standing_in_the_configuration() {
    let map = range_concat(&range_element(5, 7, 2), &range_element(0, 2, 1));
    for (wrap, observe, value) in [
        ("doneI", "rangeSize{}(M:SortRangeMap{})".to_owned(), int(2)),
        (
            "doneK",
            format!("rangeLookup{{}}(M:SortRangeMap{{}}, {})", item(6)),
            item(2),
        ),
        (
            "doneK",
            format!(
                "rangeLookupOrDefault{{}}(M:SortRangeMap{{}}, {}, {})",
                item(3),
                item(9)
            ),
            item(9),
        ),
    ] {
        let axioms = format!(
            r#"{}
            axiom{{}} \rewrites{{SortC{{}}}}(
                \and{{SortC{{}}}}(goR{{}}(M:SortRangeMap{{}}), \top{{SortC{{}}}}()),
                {wrap}{{}}({observe})
            ) [label{{}}("observe")]"#,
            go("go{}()", "goR", &map)
        );
        let definition = definition(&axioms);
        let printed = format!(
            "{:?}",
            internal_term(&definition, &format!("{wrap}{{}}({value})"))
        );
        for mode in MODES {
            let result = run(&definition, "go{}()", mode);
            let [leaf] = result.leaves.as_slice() else {
                panic!("{observe} {mode:?}: {:#?}", result.leaves);
            };
            assert_eq!(
                format!("{:?}", leaf.pattern.term),
                printed,
                "{observe} {mode:?}"
            );
            assert_eq!(leaf.depth, 2, "{observe} {mode:?}");
            // The end `wrap(value)` the second step wrote asks its count (`goR(M)`'s left the
            // term with that step): recorded in default mode, the strict run's stop at the end
            // ([`END_COUNT`]; re-recorded, ruling a8).
            let listed = leaf
                .readings()
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>();
            match mode {
                ReadingMode::Default => {
                    assert_eq!(listed, [END_COUNT], "{observe} {mode:?}");
                }
                ReadingMode::Strict => {
                    assert!(listed.is_empty(), "{observe} {mode:?}");
                    assert!(
                        matches!(
                            leaf.halt_reason,
                            HaltReason::Indeterminate(IndeterminateReason::OpenPoint {
                                points,
                                ..
                            }) if points == OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT
                        ),
                        "{observe} {mode:?}: {:?}",
                        leaf.halt_reason
                    );
                }
            }
            assert!(
                !reports_an_unevaluated_hook(leaf),
                "{observe} {mode:?}: {leaf:#?}"
            );
        }
    }
}

/// Two writings of one range map are never told apart by comparing them: `A B` and `B A`, and a
/// split writing `[0, 1) r|-> 1 [1, 2) r|-> 1` and `[0, 2) r|-> 1`, denote one map each. A
/// `KEQUAL.eq` over them never ends on `false`.
#[test]
fn equality_of_two_writings_of_one_range_map_is_never_false() {
    let eq = r#"hooked-symbol eqR{}(SortRangeMap{}, SortRangeMap{}) : SortBool{}
        [function{}(), total{}(), hook{}("KEQUAL.eq")]"#;
    let (a, b) = (range_element(0, 2, 1), range_element(5, 7, 2));
    for (left, right) in [
        (range_concat(&a, &b), range_concat(&b, &a)),
        (
            range_concat(&range_element(0, 1, 1), &range_element(1, 2, 1)),
            range_element(0, 2, 1),
        ),
    ] {
        let application = format!("eqR{{}}({left}, {right})");
        let definition = definition(&format!("{eq}\n{}", go("go{}()", "doneZ", &application)));
        let falsity = format!(
            "{:?}",
            internal_term(&definition, r#"doneZ{}(\dv{SortBool{}}("false"))"#)
        );
        for mode in MODES {
            let result = run(&definition, "go{}()", mode);
            for leaf in &result.leaves {
                assert_ne!(
                    format!("{:?}", leaf.pattern.term),
                    falsity,
                    "{application} {mode:?}"
                );
            }
        }
    }
}

/// What a rule over a range map's writing does at a state holding another writing
/// ([`a_rule_over_a_range_map_writing_matches_by_the_map_it_denotes`]).
#[derive(Clone, Copy, Debug)]
enum WritingMatch {
    /// The two writings denote one map in every reading: the rule applies, taking no reading.
    Applies,
    /// They bind every key alike and split their ranges differently: one map under
    /// rangemap-contiguous-split-writing's `merged`, two under `as-written`. A default-mode run
    /// takes `merged` and the rule applies; a strict run stops at the point.
    AppliesUnderMerged,
    /// They bind some key differently, different maps in every reading: the rule does not apply
    /// and the state is final.
    Refuted,
    /// The pattern's writing has variables: the match is left undecided, never refuted.
    Undecided,
}

/// A rule whose left-hand side holds a range map's writing applies to every state holding a
/// writing of the same map, whatever its order or split: the writing denotes the map, so
/// `goR(P) => doneZ(true)` matches `goR(S)` exactly where `P` and `S` denote one map. A run from
/// `go() => goR(S)` so never ends `Stuck` at `goR(S)` where the rule rewrites it.
///
/// Before, with the writings standing as their maps' normal forms, the matcher left `P` against
/// `S` as a pair of function applications for a path condition: with no solver the step was
/// indeterminate, and with Z3, which reads the writing's symbols uninterpreted, the step split
/// into the rule's successor under `P = S` and a `Stuck` leaf `goR(S)` under `P =/= S`, a final
/// state the rule rewrites (`P` `A B` and `S` `B A`). Now the two writings are compared by their maps
/// (`builtin::same_range_map`): matched where they denote one map, refuted where they denote
/// different maps, and left undecided otherwise, so the step is indeterminate there. Each case
/// is run with no solver and, with the `z3` feature, with Z3.
#[test]
fn a_rule_over_a_range_map_writing_matches_by_the_map_it_denotes() {
    let (a, b) = (range_element(0, 2, 1), range_element(5, 7, 2));
    let split = range_concat(&range_element(0, 1, 1), &range_element(1, 2, 1));
    let free = "Lbl'Unds'RangeMap'Unds'{}(\
        Lbl'Unds'r'PipeDash-GT-Unds'{}(R:SortRange{}, V:SortKItem{}), M:SortRangeMap{})";
    for (pattern, subject, expected) in [
        (
            range_concat(&a, &b),
            range_concat(&b, &a),
            WritingMatch::Applies,
        ),
        (
            a.clone(),
            range_concat(RANGE_UNIT, &a),
            WritingMatch::Applies,
        ),
        (
            RANGE_UNIT.to_owned(),
            range_concat(RANGE_UNIT, RANGE_UNIT),
            WritingMatch::Applies,
        ),
        (
            range_element(0, 2, 1),
            split.clone(),
            WritingMatch::AppliesUnderMerged,
        ),
        (
            split.clone(),
            range_element(0, 2, 1),
            WritingMatch::AppliesUnderMerged,
        ),
        (
            range_element(0, 2, 1),
            range_element(0, 2, 2),
            WritingMatch::Refuted,
        ),
        (range_element(0, 3, 1), split.clone(), WritingMatch::Refuted),
        (
            free.to_owned(),
            range_concat(&a, &b),
            WritingMatch::Undecided,
        ),
    ] {
        let axioms = format!(
            r#"{}
            axiom{{}} \rewrites{{SortC{{}}}}(
                \and{{SortC{{}}}}(goR{{}}({pattern}), \top{{SortC{{}}}}()),
                doneZ{{}}(\dv{{SortBool{{}}}}("true"))
            ) [label{{}}("match")]"#,
            go("go{}()", "goR", &subject)
        );
        let definition = definition(&axioms);
        let held = format!(
            "{:?}",
            internal_term(&definition, &format!("goR{{}}({subject})"))
        );
        let applied = format!(
            "{:?}",
            internal_term(&definition, r#"doneZ{}(\dv{SortBool{}}("true"))"#)
        );
        for mode in MODES {
            for result in runs_with_and_without_z3(&definition, mode) {
                let at = format!("{pattern} against {subject} {mode:?}");
                let [leaf] = result.leaves.as_slice() else {
                    panic!("{at}: {:#?}", result.leaves);
                };
                let readings: Vec<_> = leaf
                    .readings()
                    .iter()
                    .map(|reading| (reading.parameter, reading.reading))
                    .collect();
                let term = format!("{:?}", leaf.pattern.term);
                match (expected, mode) {
                    (WritingMatch::AppliesUnderMerged, ReadingMode::Strict) => {
                        assert!(
                            matches!(
                                &leaf.halt_reason,
                                HaltReason::Indeterminate(IndeterminateReason::OpenPoint {
                                    points,
                                    ..
                                }) if *points == OpenPoint::RANGEMAP_CONTIGUOUS_SPLIT_WRITING
                            ),
                            "{at}: {leaf:#?}"
                        );
                        assert_eq!(term, held, "{at}");
                    }
                    (WritingMatch::Applies | WritingMatch::AppliesUnderMerged, _) => {
                        assert_eq!(term, applied, "{at}: {leaf:#?}");
                        assert_eq!(leaf.depth, 2, "{at}");
                        // The end `match` wrote, `doneZ(true)`, asks its count ([`END_COUNT`]):
                        // recorded in default mode, a strict run's stop at the end (re-pinned,
                        // ruling a8).
                        let taken = match (expected, mode) {
                            (_, ReadingMode::Strict) => vec![],
                            (WritingMatch::AppliesUnderMerged, _) => {
                                vec![END_COUNT, ("rangemap-contiguous-split-writing", "merged")]
                            }
                            _ => vec![END_COUNT],
                        };
                        assert_eq!(readings, taken, "{at}");
                        assert_eq!(
                            stopped_at_count(&leaf.halt_reason),
                            mode == ReadingMode::Strict,
                            "{at}"
                        );
                    }
                    (WritingMatch::Refuted, _) => {
                        // The final state `go` wrote, `goR(..)`, asks its count the same way.
                        assert_eq!(term, held, "{at}");
                        match mode {
                            ReadingMode::Default => {
                                assert!(
                                    matches!(leaf.halt_reason, HaltReason::Stuck),
                                    "{at}: {leaf:#?}"
                                );
                                assert_eq!(readings, [END_COUNT], "{at}");
                            }
                            ReadingMode::Strict => {
                                assert!(stopped_at_count(&leaf.halt_reason), "{at}");
                                assert!(readings.is_empty(), "{at}");
                            }
                        }
                    }
                    (WritingMatch::Undecided, _) => {
                        assert_eq!(term, held, "{at}");
                        assert!(
                            matches!(
                                &leaf.halt_reason,
                                HaltReason::Indeterminate(IndeterminateReason::Match {
                                    rule_id,
                                    ..
                                }) if rule_id == "match"
                            ),
                            "{at}: {leaf:#?}"
                        );
                    }
                }
            }
        }
    }
}

/// The same holds where the pattern meets a writing other than directly: a variable written twice
/// binds the map, so `goRR(M, M)` matches `goRR(A B, B A)`; a list item holding `A B` matches one
/// holding `B A`. Each run applies the rule, in both modes and with or without Z3, taking no
/// reading. And a pair of writings that split one binding differently, whose match rests on
/// rangemap-contiguous-split-writing, beside a pair of different maps: the match is refuted in
/// every reading, so the state is final in both modes, taking no reading and stopping at no
/// point.
#[test]
fn a_range_map_writing_matches_by_its_map_wherever_the_pattern_meets_it() {
    let (a, b) = (range_element(0, 2, 1), range_element(5, 7, 2));
    let (ab, ba) = (range_concat(&a, &b), range_concat(&b, &a));
    let split = range_concat(&range_element(0, 1, 1), &range_element(1, 2, 1));
    let decls = r#"
        symbol goRR{}(SortRangeMap{}, SortRangeMap{}) : SortC{} [constructor{}()]
        axiom{R} \exists{R}(Value:SortKItem{},
            \equals{SortKItem{}, R}(Value:SortKItem{},
                inj{SortRangeMap{}, SortKItem{}}(From:SortRangeMap{})))
            [subsort{SortRangeMap{}, SortKItem{}}()]
    "#;
    let item_list =
        |map: &str| format!("LblListItem{{}}(inj{{SortRangeMap{{}}, SortKItem{{}}}}({map}))");
    for (pattern, subject, applies) in [
        (
            "goRR{}(M:SortRangeMap{}, M:SortRangeMap{})".to_owned(),
            format!("goRR{{}}({ab}, {ba})"),
            true,
        ),
        (
            format!("goL{{}}({})", item_list(&ab)),
            format!("goL{{}}({})", item_list(&ba)),
            true,
        ),
        (
            format!("goRR{{}}({}, {a})", range_element(0, 2, 1)),
            format!("goRR{{}}({split}, {b})"),
            false,
        ),
    ] {
        let axioms = format!(
            r#"{decls}
            axiom{{}} \rewrites{{SortC{{}}}}(
                \and{{SortC{{}}}}(go{{}}(), \top{{SortC{{}}}}()),
                {subject}
            ) [label{{}}("go")]
            axiom{{}} \rewrites{{SortC{{}}}}(
                \and{{SortC{{}}}}({pattern}, \top{{SortC{{}}}}()),
                doneZ{{}}(\dv{{SortBool{{}}}}("true"))
            ) [label{{}}("match")]"#
        );
        let definition = definition(&axioms);
        let (end, depth) = if applies {
            (r#"doneZ{}(\dv{SortBool{}}("true"))"#, 2)
        } else {
            (subject.as_str(), 1)
        };
        let end = format!("{:?}", internal_term(&definition, end));
        for mode in MODES {
            for result in runs_with_and_without_z3(&definition, mode) {
                let at = format!("{pattern} against {subject} {mode:?}");
                let [leaf] = result.leaves.as_slice() else {
                    panic!("{at}: {:#?}", result.leaves);
                };
                assert_eq!(format!("{:?}", leaf.pattern.term), end, "{at}");
                assert_eq!(leaf.depth, depth, "{at}");
                assert!(leaf.pattern.constraints.is_empty(), "{at}: {leaf:#?}");
                // The final state a rule wrote (`doneZ(true)` by `match`, the subject by `go`)
                // asks its count ([`END_COUNT`]): recorded in default mode, a strict run's stop
                // at the end (re-pinned, ruling a8).
                let readings: Vec<_> = leaf
                    .readings()
                    .iter()
                    .map(|reading| (reading.parameter, reading.reading))
                    .collect();
                match mode {
                    ReadingMode::Default => {
                        assert!(
                            matches!(leaf.halt_reason, HaltReason::Stuck),
                            "{at}: {leaf:#?}"
                        );
                        assert_eq!(readings, [END_COUNT], "{at}");
                    }
                    ReadingMode::Strict => {
                        assert!(stopped_at_count(&leaf.halt_reason), "{at}");
                        assert!(readings.is_empty(), "{at}");
                    }
                }
            }
        }
    }
}

/// The runs from `go()` of `definition` in `mode` with no solver and, with the `z3` feature, with
/// Z3.
fn runs_with_and_without_z3(
    definition: &BackendDefinition,
    mode: ReadingMode,
) -> Vec<k_rust_backend::rewrite::ExecutionResult> {
    #[allow(unused_mut)]
    let mut results = vec![run(definition, "go{}()", mode)];
    #[cfg(feature = "z3")]
    results.push(k_rust_backend::rewrite::execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, "go{}()"),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::Z3Solver::new(definition).expect("the solver starts"),
    ));
    results
}

/// A standing range map is read as a value (`simplify::read_as_value`), so an observer that meets
/// one and gives no value is still uncomputed and refused, as on constructor-like arguments: here
/// a key that is no Int (a range injected into `KItem`), which the evaluators do not read. The
/// partial `lookup` is refused at the step; the total `lookupOrDefault`, left unevaluated, is
/// refused where the final state holds it.
#[test]
fn an_observer_that_gives_no_value_at_a_standing_range_map_is_still_refused() {
    let map = range_concat(&range_element(5, 7, 2), &range_element(0, 2, 1));
    let key = format!("inj{{SortRange{{}}, SortKItem{{}}}}({})", range(0, 1));
    for (application, hook) in [
        (format!("rangeLookup{{}}({map}, {key})"), "RANGEMAP.lookup"),
        (
            format!("rangeLookupOrDefault{{}}({map}, {key}, {})", item(9)),
            "RANGEMAP.lookupOrDefault",
        ),
    ] {
        let (depth, message) = halt_message("doneK", &application);
        let message =
            message.unwrap_or_else(|| panic!("{application}: expected the refusal ({depth})"));
        assert!(
            message.contains(&format!("unsupported hook '{hook}'")),
            "{application} ({depth}): {message}"
        );
    }
}

/// On a symbolic operand each of these hooks is a partial function with no equation: the step
/// takes its successor under `⌈f(a)⌉` and keeps a leaf under `¬⌈f(a)⌉`, reading none of the
/// hook's own points. Under `¬⌈f(a)⌉` the rule applies with a right-hand side that has no
/// value, which `rule-blocks-with-undefined-result` decides: a default-mode run records
/// `applied-blocks`, a strict run stops before the step.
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

/// The contrast of [`the_unevaluated_hooks_split_on_their_definedness_at_a_symbolic_operand`]
/// where the wrapper's at least one value rests on a reading: `wrapF`, declared `functional{}()`
/// alone, no constructor and no sentence speaking of it, has a value only under
/// kk:t397-functional-attribute-alone's `functional-axiom` (under `stated-laws-only` the
/// attribute states nothing). The split's `⌈wrapF(a)⌉` rests on that reading, so a default-mode
/// run records it on both leaves of the split, the successor set resting on it, and a strict run
/// stops before the step at its point. `wrapF` is no constructor, so the end asks no count.
#[test]
fn a_split_under_a_wrapper_whose_value_rests_on_a_reading_records_that_reading() {
    let application = |operand: &str| fill(operand, 1, 2);
    let definition = definition(&format!(
        "symbol wrapF{{}}(SortList{{}}) : SortC{{}} [functional{{}}()]\n{}",
        go("goL{}(X:SortList{})", "wrapF", &application("X:SortList{}"))
    ));
    let start = "goL{}(V:SortList{})";
    let printed = |source: &str| format!("{:?}", internal_term(&definition, source));
    let axiom = ("functional-attribute-meaning", "functional-axiom");
    assert_eq!(
        leaves(&run(&definition, start, ReadingMode::Default)),
        [
            (printed(start), vec![axiom, APPLIED_BLOCKS], None),
            (
                printed(&format!("wrapF{{}}({})", application("V:SortList{}"))),
                vec![axiom, APPLIED_BLOCKS],
                None
            ),
        ],
        "default"
    );
    assert_eq!(
        leaves(&run(&definition, start, ReadingMode::Strict)),
        [(
            printed(start),
            vec![],
            Some(OpenPoints::from(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING))
        )],
        "strict"
    );
}

/// One leaf of a run: its term as the internal term prints, its readings as (parameter,
/// reading), and the open points it halted at, if it did.
type Leaf = (
    String,
    Vec<(&'static str, &'static str)>,
    Option<OpenPoints>,
);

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
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint {
                        points, ..
                    }) => Some(*points),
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

/// `rule-blocks-with-undefined-result`'s default, which a default-mode step takes where its rule
/// applies with a right-hand side that has no value (kk:t03-applied-rule-blocks): the rule
/// applies, so the state has no successor and is not final, while under
/// `undefined-rhs-does-not-block` no rule applies to it and it is final.
const APPLIED_BLOCKS: (&str, &str) = ("rule-blocks-with-undefined-result", "applied-blocks");

/// kk:t400-ctor-functional's `one-value`, which a default-mode run records at an end whose state
/// its path's steps reached by writing an application of a constructor (`doneI(..)`, `doneK(..)`,
/// ...) that no sentence gives one value: the leaf claims each element of that state reached, which
/// rests on how many elements the application denotes (ruling a8, 2026-12-02: the count is asked
/// at the end, not at the step). A state no step wrote (a run's start) owes nothing.
const END_COUNT: (&str, &str) = ("constructor-term-value-count", "one-value");

/// The leaf at which a strict run that reaches the end `end` (printed) stops: kk:t400's count,
/// which it does not read, its state kept and no reading taken ([`END_COUNT`]).
fn stopped_at_end(end: String) -> Leaf {
    (
        end,
        vec![],
        Some(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into()),
    )
}

/// The leaf of a run in `mode` that reaches `end` (printed), a state its last step wrote, where a
/// strict run reads nothing before it: a default-mode run records the end's count
/// ([`END_COUNT`]) beside `readings`, sorted by parameter; a strict one stops at the end
/// ([`stopped_at_end`]).
fn ended_at(end: String, mode: ReadingMode, readings: &[(&'static str, &'static str)]) -> Leaf {
    match mode {
        ReadingMode::Default => {
            let mut readings = readings.to_vec();
            readings.push(END_COUNT);
            readings.sort_unstable();
            (end, readings, None)
        }
        ReadingMode::Strict => stopped_at_end(end),
    }
}

/// Whether `halt` is a strict run's stop at an end at kk:t400's count ([`stopped_at_end`]).
fn stopped_at_count(halt: &HaltReason) -> bool {
    matches!(
        halt,
        HaltReason::Indeterminate(IndeterminateReason::OpenPoint { points, .. })
            if *points == OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT
    )
}

/// A probe's answer that ends the path makes an end (T400-END): the leaf reports the point's
/// observed state as reached, each element of its pattern claimed a reached state, which rests
/// on the count its path owes, as at a final or a bound. With `go() => doneI(1)`, the probe
/// answering `Done` or `Differs` after `go` ends the path at `doneI(1)`, which the step wrote, a
/// constructor no sentence gives one value: a default-mode run records [`END_COUNT`] on that
/// leaf, and a strict run keeps the probe's stop and carries the open point on it, at the end,
/// naming `go` and taking no reading (ruling a8, 2026-12-02: a user's stop keeps its
/// disposition). The contrast differs only in that cause: answered before `go`, the path ends at
/// `go()`, the start, which no step wrote, so it owes nothing and the leaf records no reading
/// and carries no point in either mode.
#[test]
fn a_probe_ended_leaf_asks_the_count_its_path_owes() {
    use k_rust_backend::rewrite::{
        OpenPointAt, Probe, ProbeArrival, ProbeDecision, ProbeLeaf, ProbeRules, StopSide,
    };

    /// Answers `decision` at every point on `side`, else continues.
    struct Answering {
        side: StopSide,
        decision: ProbeDecision,
    }

    impl Probe for Answering {
        fn observe(&mut self, point: &ProbeArrival<'_>) -> ProbeDecision {
            if point.side() == self.side {
                self.decision.clone()
            } else {
                ProbeDecision::Continue
            }
        }

        fn ended(&mut self, _leaf: &ProbeLeaf<'_>) {}
    }

    let definition = definition(&go("go{}()", "doneI", &int(1)));
    let rules = || std::collections::BTreeSet::from(["go".to_owned()]);
    for decision in [ProbeDecision::Done, ProbeDecision::Differs("seen".into())] {
        for side in [StopSide::Before, StopSide::After] {
            for mode in MODES {
                let mut probe = Answering {
                    side,
                    decision: decision.clone(),
                };
                let result = k_rust_backend::rewrite::execute_with_probe(
                    &definition,
                    Pattern {
                        term: internal_term(&definition, "go{}()"),
                        constraints: Vec::new(),
                    },
                    ExecutionOptions {
                        reading_mode: mode,
                        probe_rules: ProbeRules {
                            before: rules(),
                            after: rules(),
                        },
                        ..ExecutionOptions::default()
                    },
                    &k_rust_backend::smt::NoSolver,
                    None,
                    None,
                    &mut probe,
                )
                .expect("no stop condition");
                let case = format!("{decision:?} {side:?} {mode:?}");
                let [leaf] = result.leaves.as_slice() else {
                    panic!("{case}: one leaf, found {:#?}", result.leaves);
                };
                let (rule, ended_side, open) = match (&leaf.halt_reason, &decision) {
                    (HaltReason::ProbeDone { rule, side, open }, ProbeDecision::Done)
                    | (
                        HaltReason::ProbeDifference {
                            rule, side, open, ..
                        },
                        ProbeDecision::Differs(_),
                    ) => (rule, *side, open),
                    (other, _) => panic!("{case}: {other:?}"),
                };
                assert_eq!((rule.as_str(), ended_side), ("go", side), "{case}");
                let readings = leaf
                    .readings()
                    .iter()
                    .map(|reading| (reading.parameter, reading.reading))
                    .collect::<Vec<_>>();
                let at_count = matches!(
                    open,
                    Some(IndeterminateReason::OpenPoint {
                        rule_id,
                        points,
                        at: OpenPointAt::End,
                    }) if rule_id == "go" && *points == OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT
                );
                match side {
                    // The start, which no step wrote: nothing is owed.
                    StopSide::Before => {
                        assert_eq!(
                            leaf.pattern.term,
                            internal_term(&definition, "go{}()"),
                            "{case}"
                        );
                        assert_eq!((readings, open.is_none()), (vec![], true), "{case}");
                    }
                    StopSide::After => {
                        assert_eq!(
                            leaf.pattern.term,
                            internal_term(&definition, &format!("doneI{{}}({})", int(1))),
                            "{case}"
                        );
                        match mode {
                            ReadingMode::Default => assert_eq!(
                                (readings, open.is_none()),
                                (vec![END_COUNT], true),
                                "{case}: {open:?}"
                            ),
                            ReadingMode::Strict => {
                                assert_eq!(readings, [], "{case}");
                                assert!(at_count, "{case}: {open:?}");
                            }
                        }
                    }
                }
            }
        }
    }
}

/// The run of `go() => wrap(application)` from `go()`, `application` at the open point `point`:
/// a strict run stops before the step at `open(<parameter>)`, taking no reading; a default-mode
/// run takes the reading `reading` the registry's choice gives there, records it on its leaf,
/// and gives the successor `wrap(value)`, or none where the reading gives the application no
/// value (the leaf is then `go()` itself, to which the rule applies with an undefined result,
/// so the leaf also records `applied-blocks`, [`APPLIED_BLOCKS`]).
fn assert_reads(
    wrap: &str,
    application: &str,
    point: OpenPoint,
    reading: &'static str,
    pick: Pick,
) {
    assert_reads_beside("", wrap, application, point, reading, pick);
}

/// [`assert_reads`] in the definition that also declares `declarations`.
fn assert_reads_beside(
    declarations: &str,
    wrap: &str,
    application: &str,
    point: OpenPoint,
    reading: &'static str,
    pick: Pick,
) {
    assert_reads_with_beside(
        declarations,
        wrap,
        application,
        point,
        vec![(point.parameter_name(), reading)],
        pick,
    );
}

/// [`assert_reads_beside`] where the application reads `readings` together, `point`'s own
/// among them, listed by parameter: a strict run stops at `point`, and a default-mode run
/// records every one of them.
fn assert_reads_with_beside(
    declarations: &str,
    wrap: &str,
    application: &str,
    point: OpenPoint,
    readings: Vec<(&'static str, &'static str)>,
    pick: Pick,
) {
    let definition = definition(&format!(
        "{declarations}\n{}",
        go("go{}()", wrap, application)
    ));
    let printed = |source: &str| format!("{:?}", internal_term(&definition, source));
    let start = printed("go{}()");
    assert_eq!(
        leaves(&run(&definition, "go{}()", ReadingMode::Strict)),
        [(start.clone(), vec![], Some(OpenPoints::from(point)))],
        "{application}: strict"
    );
    let mut readings = readings;
    let end = match pick {
        // The end `wrap(value)` the step wrote also records its count ([`END_COUNT`]).
        Pick::Value(value) => {
            readings.push(END_COUNT);
            printed(&format!("{wrap}{{}}({value})"))
        }
        Pick::NoValue => {
            readings.push(APPLIED_BLOCKS);
            start
        }
    };
    // A leaf lists its readings by parameter.
    readings.sort_unstable();
    assert_eq!(
        leaves(&run(&definition, "go{}()", ReadingMode::Default)),
        [(end, readings, None)],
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
/// and exponent: `1 ^%Int -3 5 = 1` and `(-1) ^%Int -3 5 = -1`, the t-division remainder of the
/// power (krs/semantics/kore/texts/t208-int-powmod-negative/entry.toml:34, kk:t203-int-powmod),
/// and `2 ^%Int -1 5` has no value. A zero modulus is no point of the hook: `2 ^%Int -1 0` has
/// no value by K's text, so the rule applies at `go()` with a right-hand side that has no value,
/// which `rule-blocks-with-undefined-result` decides (under `applied-blocks` `go()` has no
/// successor and is not final, under `undefined-rhs-does-not-block` it is final): a default-mode
/// run records `applied-blocks` ([`APPLIED_BLOCKS`]), a strict run stops before the step.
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
    assert_reads(
        "doneI",
        &powmod(-1, -3, 5),
        point,
        "integer-power",
        Pick::Value(int(-1)),
    );
    assert_reads("doneI", &powmod(2, -1, 5), point, "no-value", Pick::NoValue);
    let definition = definition(&go("go{}()", "doneI", &powmod(2, -1, 0)));
    assert_eq!(
        leaves(&run(&definition, "go{}()", ReadingMode::Default)),
        [(
            format!("{:?}", internal_term(&definition, "go{}()")),
            vec![APPLIED_BLOCKS],
            None
        )],
        "default"
    );
    assert_stops_at_blocking(&definition, "go{}()");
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
        // The end `go` wrote asks its count (re-pinned, ruling a8).
        for mode in MODES {
            assert_eq!(
                leaves(&run(&definition, "go{}()", mode)),
                [ended_at(
                    format!(
                        "{:?}",
                        internal_term(&definition, &format!("{wrap}{{}}({value})"))
                    ),
                    mode,
                    &[]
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

/// The sorts and hooks of the scalar and collection points beyond [`PRELUDE`]'s: `MInt{8}`,
/// `Float`, a `Set` and a `Map` of `KItem`, `Endianness` and `Signedness`, and their wrappers.
const SCALARS: &str = r#"
  sort Sort8{} []
  hooked-sort SortMInt{S} [hasDomainValues{}(), hook{}("MINT.MInt")]
  hooked-symbol sdivMInt{}(SortMInt{Sort8{}}, SortMInt{Sort8{}}) : SortMInt{Sort8{}}
    [function{}(), hook{}("MINT.sdiv")]
  hooked-symbol sremMInt{}(SortMInt{Sort8{}}, SortMInt{Sort8{}}) : SortMInt{Sort8{}}
    [function{}(), hook{}("MINT.srem")]
  hooked-symbol udivMInt{}(SortMInt{Sort8{}}, SortMInt{Sort8{}}) : SortMInt{Sort8{}}
    [function{}(), hook{}("MINT.udiv")]
  hooked-symbol uremMInt{}(SortMInt{Sort8{}}, SortMInt{Sort8{}}) : SortMInt{Sort8{}}
    [function{}(), hook{}("MINT.urem")]
  symbol doneM{}(SortMInt{Sort8{}}) : SortC{} [constructor{}()]

  hooked-symbol chrChar{}(SortInt{}) : SortString{} [function{}(), hook{}("STRING.chr")]
  hooked-symbol ordChar{}(SortString{}) : SortInt{} [function{}(), hook{}("STRING.ord")]

  hooked-sort SortSet{}
    [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
  hooked-symbol setUnit{}() : SortSet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol setItem{}(SortKItem{}) : SortSet{} [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{}
    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
  hooked-symbol setChoice{}(SortSet{}) : SortKItem{} [function{}(), hook{}("SET.choice")]
  hooked-sort SortMap{}
    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
  hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{}
    [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
  hooked-symbol mapChoice{}(SortMap{}) : SortKItem{} [function{}(), hook{}("MAP.choice")]

  hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
  hooked-symbol roundFloat{}(SortFloat{}, SortInt{}, SortInt{}) : SortFloat{}
    [function{}(), hook{}("FLOAT.round")]
  hooked-symbol int2Float{}(SortInt{}, SortInt{}, SortInt{}) : SortFloat{}
    [function{}(), hook{}("FLOAT.int2float")]
  hooked-symbol maxValueFloat{}(SortInt{}, SortInt{}) : SortFloat{}
    [function{}(), hook{}("FLOAT.maxValue")]
  hooked-symbol minValueFloat{}(SortInt{}, SortInt{}) : SortFloat{}
    [function{}(), hook{}("FLOAT.minValue")]
  symbol doneF{}(SortFloat{}) : SortC{} [constructor{}()]

  sort SortEndianness{} []
  symbol LbllittleEndianBytes{}() : SortEndianness{}
    [constructor{}(), symbol'Kywd'{}("littleEndianBytes")]
  symbol LblbigEndianBytes{}() : SortEndianness{} [constructor{}(), symbol'Kywd'{}("bigEndianBytes")]
  sort SortSignedness{} []
  symbol LblsignedBytes{}() : SortSignedness{} [constructor{}(), symbol'Kywd'{}("signedBytes")]
  symbol LblunsignedBytes{}() : SortSignedness{}
    [constructor{}(), symbol'Kywd'{}("unsignedBytes")]
  hooked-symbol bytes2Int{}(SortBytes{}, SortEndianness{}, SortSignedness{}) : SortInt{}
    [function{}(), total{}(), hook{}("BYTES.bytes2int")]
"#;

fn mint(text: &str) -> String {
    format!(r#"\dv{{SortMInt{{Sort8{{}}}}}}("{text}")"#)
}

/// kk:t441-mint-division-by-zero's instances: `7p8 /sMInt 0p8`, `7p8 %sMInt 0p8`, `7p8 /uMInt
/// 0p8` and `7p8 %uMInt 0p8`, each the open point mint-division-by-zero. A strict run stops
/// there; a default-mode run takes the default `no-value` and records it: none of the four has
/// a value.
#[test]
fn a_machine_integer_division_by_zero_is_the_point_mint_division_by_zero() {
    let point = OpenPoint::MINT_DIVISION_BY_ZERO;
    let operands = format!("{}, {}", mint("7p8"), mint("0p8"));
    for division in ["sdivMInt", "sremMInt", "udivMInt", "uremMInt"] {
        assert_reads_beside(
            SCALARS,
            "doneM",
            &format!("{division}{{}}({operands})"),
            point,
            "no-value",
            Pick::NoValue,
        );
    }
}

/// kk:t174-chr-off-range's instances, settled: `chrChar(1114112)`, `chrChar(-1)` and
/// `ordChar("ab")` (and `ordChar("")`) have no value, which the hook gives with no reading in
/// either mode. The step's rule then applies with no value on its right-hand side, which is
/// rule-blocks-with-undefined-result's point and no other: a default-mode run records its
/// `applied-blocks` alone, and a strict run stops there, at that row, not at the hook. Moved: a
/// default-mode run recorded `no-value` at kk:t174's registry row and a strict run stopped at
/// that row (cause: CHRROWS, kk:t174 settled). At the `total` `totalChrChar` and
/// `totalOrdChar` the declaration contradicts the text there, and the application is `\bottom`
/// as the text states; the declaration states the right-hand side defined, so no reading of
/// rule-blocks-with-undefined-result is taken either: the run in either mode ends at `go()`,
/// reading nothing and stopping at no point. Moved: there the application was left
/// unevaluated, defined, reading nothing, the declaration excluding the row's `no-value`, and
/// the step applied (cause: CHRROWS).
#[test]
fn a_conversion_off_the_code_points_has_no_value_and_reads_nothing() {
    let applications = [1_114_112, -1]
        .map(|number| ("doneS", format!("{{}}({})", int(number))))
        .into_iter()
        .chain(
            ["ab", ""].map(|text| ("doneI", format!(r#"{{}}(\dv{{SortString{{}}}}("{text}"))"#))),
        )
        .flat_map(|(wrap, arguments)| {
            let (partial, total) = if wrap == "doneS" {
                ("chrChar", "totalChrChar")
            } else {
                ("ordChar", "totalOrdChar")
            };
            [partial, total].map(|symbol| (wrap, format!("{symbol}{arguments}")))
        });
    for (wrap, application) in applications {
        let definition = totals_definition(wrap, &application);
        let start = format!("{:?}", internal_term(&definition, "go{}()"));
        if application.starts_with("total") {
            for mode in MODES {
                let result = run(&definition, "go{}()", mode);
                assert_eq!(
                    leaves(&result),
                    [(start.clone(), vec![], None)],
                    "{application}: {mode:?} {:?}",
                    result
                        .leaves
                        .iter()
                        .map(|leaf| &leaf.halt_reason)
                        .collect::<Vec<_>>()
                );
                assert_eq!(
                    hook_contradictions(&result),
                    [(internal_term(&definition, &application), true)],
                    "{application}: {mode:?} {:#?}",
                    result.contradicted_claims
                );
            }
            continue;
        }
        assert_eq!(
            leaves(&run(&definition, "go{}()", ReadingMode::Default)),
            [(start.clone(), vec![APPLIED_BLOCKS], None)],
            "{application}: default"
        );
        assert_stops_at_blocking(&definition, "go{}()");
    }
}

/// The applications whose `total` claim a run noted contradicted by their own hook
/// (`ContradictingAxiom::Hook`), each with whether the record is ground; a claim of any other
/// kind fails the test.
fn hook_contradictions(result: &k_rust_backend::rewrite::ExecutionResult) -> Vec<(Term, bool)> {
    result
        .contradicted_claims
        .iter()
        .map(|claim| {
            let total = claim.total().expect("only total claims are contradicted");
            let k_rust_backend::simplify::ContradictingAxiom::Hook(hook) = &total.axiom else {
                panic!("an equation's record: {total:#?}");
            };
            assert_eq!(total.rule_id, format!("builtin:{hook}"));
            assert_eq!(total.undefined_term, total.application);
            (total.application.clone(), claim.ground)
        })
        .collect()
}

/// A `total` symbol whose hook's settled answer is `\bottom` at defined arguments, reached
/// through a `total` equation `viaChr(X) = totalChrChar(X)`: the hook's record is the innermost
/// contradiction and the only one named; `viaChr`'s equation is not, its result being undefined
/// only because `totalChrChar`'s two axioms contradict each other (kk:t340, kk:t174).
#[test]
fn a_total_hook_stating_no_value_is_the_contradiction_named_not_the_equation_reaching_it() {
    let via = r#"
  symbol viaChr{}(SortInt{}) : SortString{} [function{}(), total{}()]
  axiom{R} \implies{R}(
    \and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, N:SortInt{}), \top{R}())),
    \equals{SortString{}, R}(
      viaChr{}(X0:SortInt{}),
      \and{SortString{}}(totalChrChar{}(N:SortInt{}), \top{SortString{}}())
    )
  ) [label{}("via-chr")]
"#;
    let definition = definition(&format!(
        "{SCALARS}\n{TOTALS}\n{via}\n{}",
        go("go{}()", "doneS", &format!("viaChr{{}}({})", int(-1)))
    ));
    for mode in MODES {
        let result = run(&definition, "go{}()", mode);
        assert_eq!(
            hook_contradictions(&result),
            [(
                internal_term(&definition, &format!("totalChrChar{{}}({})", int(-1))),
                true
            )],
            "{mode:?} {:#?}",
            result.contradicted_claims
        );
    }
}

/// A hook route record cites the entry that settles its own hook's no value at the
/// application, not one entry for every hook: `chrChar(-1)` is kk:t174-chr-off-range's,
/// `String2Int("abc")` and `String2Base("g", 16)` (off the radix's digits) are
/// kk:t466-string-int-conversions-off-syntax's, and `String2Base("12", 37)` (a radix outside
/// `2..36`) is kk:t173-string2base-sign's. Moved: every hook route record cited
/// kk:t174-chr-off-range (cause: the CHRROWS, PENDROWS co-land, String2Int off INT's syntax
/// settled as no value).
#[test]
fn a_contradicted_total_hook_cites_the_entry_that_settles_its_no_value() {
    let conversions = r#"
  hooked-symbol totalString2Int{}(SortString{}) : SortInt{}
    [function{}(), total{}(), hook{}("STRING.string2int")]
  hooked-symbol totalString2Base{}(SortString{}, SortInt{}) : SortInt{}
    [function{}(), total{}(), hook{}("STRING.string2base")]
"#;
    let string = |text: &str| format!(r#"\dv{{SortString{{}}}}("{text}")"#);
    for (wrap, application, entry) in [
        (
            "doneS",
            format!("totalChrChar{{}}({})", int(-1)),
            "kk:t174-chr-off-range",
        ),
        (
            "doneI",
            format!("totalString2Int{{}}({})", string("abc")),
            "kk:t466-string-int-conversions-off-syntax",
        ),
        (
            "doneI",
            format!("totalString2Base{{}}({}, {})", string("g"), int(16)),
            "kk:t466-string-int-conversions-off-syntax",
        ),
        (
            "doneI",
            format!("totalString2Base{{}}({}, {})", string("12"), int(37)),
            "kk:t173-string2base-sign",
        ),
    ] {
        let definition = definition(&format!(
            "{SCALARS}\n{TOTALS}\n{conversions}\n{}",
            go("go{}()", wrap, &application)
        ));
        for mode in MODES {
            let result = run(&definition, "go{}()", mode);
            assert_eq!(
                hook_contradictions(&result),
                [(internal_term(&definition, &application), true)],
                "{application}: {mode:?} {:#?}",
                result.contradicted_claims
            );
            let entries = result
                .contradicted_claims
                .iter()
                .map(|claim| claim.total().and_then(|total| total.hook_entry()))
                .collect::<Vec<_>>();
            assert_eq!(entries, [Some(entry)], "{application}: {mode:?}");
        }
    }
}

/// A contradicted claim's record names the facts that state the one value its hook's no value
/// contradicts, each alone sufficing: `function{}()` beside `total{}()`
/// (kk:t465-total-with-function), a written one-value sentence (form F1,
/// introduction-to-matching-logic.tex:960-964), and `functional{}()` alone under the reading
/// `functional-axiom` of kk:t397-functional-attribute-alone, which a default-mode run takes.
/// The same hook at the same argument, `chrChar(-1)` (kk:t174-chr-off-range), under each set of
/// facts; the record's other fields do not tell them apart. Every record is ground, the one that
/// rests on t397's reading too (ANSWERKIND-D item 1; KCore 2026-12-04: the hook route answers
/// like c4464's equation route, a whole-text clash needing no ground run).
#[test]
fn a_contradicted_total_names_the_facts_that_state_its_one_value() {
    let symbols = r#"
  hooked-symbol writtenChrChar{}(SortInt{}) : SortString{}
    [function{}(), hook{}("STRING.chr")]
  hooked-symbol functionalChrChar{}(SortInt{}) : SortString{}
    [functional{}(), hook{}("STRING.chr")]
  axiom{R} \exists{R}(Val:SortString{},
    \equals{SortString{}, R}(Val:SortString{}, writtenChrChar{}(K0:SortInt{}))) []
  axiom{R} \exists{R}(Val:SortString{},
    \equals{SortString{}, R}(Val:SortString{}, totalChrChar{}(K0:SortInt{}))) []
"#;
    let facts = |total_attribute, written_sentence, functional_axiom| OneValueFacts {
        total_attribute,
        written_sentence,
        functional_axiom,
    };
    let cases = [
        // Without the written sentences: the attributes alone.
        ("totalChrChar", false, facts(true, false, false), &MODES[..]),
        ("totalChrChar", true, facts(true, true, false), &MODES[..]),
        (
            "writtenChrChar",
            true,
            facts(false, true, false),
            &MODES[..],
        ),
        (
            "functionalChrChar",
            true,
            facts(false, false, true),
            &[ReadingMode::Default][..],
        ),
    ];
    for (symbol, with_sentences, expected, modes) in cases {
        let application = format!("{symbol}{{}}({})", int(-1));
        let definition = definition(&format!(
            "{SCALARS}\n{TOTALS}\n{}\n{}",
            if with_sentences { symbols } else { "" },
            go("go{}()", "doneS", &application)
        ));
        for mode in modes {
            let result = run(&definition, "go{}()", *mode);
            assert_eq!(
                hook_contradictions(&result),
                [(internal_term(&definition, &application), true)],
                "{application}: {mode:?} {:#?}",
                result.contradicted_claims
            );
            let recorded = result
                .contradicted_claims
                .iter()
                .filter_map(|claim| claim.total().map(|total| total.one_value))
                .collect::<Vec<_>>();
            assert_eq!(
                recorded,
                [expected],
                "{application} ({with_sentences}): {mode:?}"
            );
        }
    }
}

/// kk:t712-chrchar-surrogate's instances: `chrChar(55296)` and `chrChar(57343)`, a surrogate's
/// number, each the open point string-surrogate-code-points (kk:t802-string-surrogate-characters,
/// whose readings t712's are), default `scalar-values-only`, under which no character has the
/// number. At the partial `chrChar` a default-mode run takes the default, records it, and the
/// step has no successor; a strict run stops there. Moved: the point was kk:t712's own row,
/// default `no-value`, now an alias of `scalar-values-only`, the same value (cause: CHRROWS).
/// Moved: `no-value` was krust's own pick at a row decided `rest` before (cause: KCore's
/// rel51). At the `total` `totalChrChar` the declaration's one value meets the decided no value
/// ([`assert_contradicted_at_total`]): a strict run stops at the point, a default-mode run
/// records `scalar-values-only` and has no model (control c4111's mechanism). Moved by ruling REACH
/// (KCore via a8, 2026-12-05): the application was left unevaluated in either mode, taking no
/// reading and stopping nowhere; before that a default-mode run recorded the pick `unspecified`
/// and a strict run stopped, and before that the default-mode run recorded nothing (cause:
/// KCore's rel51).
#[test]
fn a_surrogate_number_is_the_point_string_surrogate_code_points() {
    let point = OpenPoint::STRING_SURROGATE_CODE_POINTS;
    assert!(point.parameter().choice.admits("scalar-values-only"));
    assert!(!point.parameter().krust_pick("scalar-values-only"));
    for number in [0xd800, 0xdfff] {
        assert_reads_beside(
            SCALARS,
            "doneS",
            &format!("chrChar{{}}({})", int(number)),
            point,
            "scalar-values-only",
            Pick::NoValue,
        );
        assert_contradicted_at_total(
            "doneS",
            &format!("totalChrChar{{}}({})", int(number)),
            point,
            "scalar-values-only",
        );
    }
}

/// The `STRING` hooks of the points of kk:t170-substr-invalid-indices,
/// kk:t171-substr-empty-range and kk:t172-find-out-of-range, declared as `domains.md` declares
/// them (`substrString` total, `findString` partial).
const STRINGS: &str = r#"
  hooked-symbol substrString{}(SortString{}, SortInt{}, SortInt{}) : SortString{}
    [function{}(), total{}(), hook{}("STRING.substr")]
  hooked-symbol findString{}(SortString{}, SortString{}, SortInt{}) : SortInt{}
    [function{}(), hook{}("STRING.find")]
"#;

fn text(value: &str) -> String {
    format!(r#"\dv{{SortString{{}}}}("{value}")"#)
}

fn substr(value: &str, start: i64, end: i64) -> String {
    format!(
        "substrString{{}}({}, {}, {})",
        text(value),
        int(start),
        int(end)
    )
}

fn find(haystack: &str, needle: &str, start: i64) -> String {
    format!(
        "findString{{}}({}, {}, {})",
        text(haystack),
        text(needle),
        int(start)
    )
}

/// The run of `go() => wrap(application)` from `go()`, `application` at the open point `point` of
/// a symbol declared `total`: the step's result is defined under every reading, so the step
/// applies; a strict run then stops at the point when it simplifies that result, the application
/// left as written, taking no reading; a default-mode run takes `reading`, records it on its
/// leaf, and gives `wrap(value)` ([`Pick::Value`]).
fn assert_reads_total(
    wrap: &str,
    application: &str,
    point: OpenPoint,
    reading: &'static str,
    pick: Pick,
) {
    let definition = definition(&format!("{STRINGS}\n{}", go("go{}()", wrap, application)));
    let written = format!("{wrap}{{}}({application})");
    let result = run(&definition, "go{}()", ReadingMode::Strict);
    let [leaf] = result.leaves.as_slice() else {
        panic!("{application}: strict: {:#?}", result.leaves);
    };
    assert_eq!(
        leaf.pattern.term,
        internal_term(&definition, &written),
        "{application}: strict"
    );
    assert!(
        matches!(
            &leaf.halt_reason,
            HaltReason::Simplification(SimplificationError::OpenPoint { points: stopped, .. })
                if *stopped == point
        ),
        "{application}: strict: {:#?}",
        leaf.halt_reason
    );
    assert!(leaf.readings().is_empty(), "{application}: strict");
    let end = match pick {
        Pick::Value(value) => format!("{wrap}{{}}({value})"),
        Pick::NoValue => panic!("a total symbol's point gives a value"),
    };
    // The end the step wrote also records its count ([`END_COUNT`]).
    let mut readings = vec![(point.parameter_name(), reading), END_COUNT];
    readings.sort_unstable();
    assert_eq!(
        leaves(&run(&definition, "go{}()", ReadingMode::Default)),
        [(
            format!("{:?}", internal_term(&definition, &end)),
            readings,
            None
        )],
        "{application}: default"
    );
}

/// kk:t170-substr-invalid-indices: `substrString` at every `startIndex > endIndex`, below 0 and
/// past the length included, is the open point substr-start-after-end, whose default
/// `empty-string` a default-mode run takes and records, giving `""`; a strict run stops there
/// (`substrString` is total: when it simplifies the step's result).
#[test]
fn a_substring_from_after_its_end_is_the_point_substr_start_after_end() {
    let point = OpenPoint::SUBSTR_START_AFTER_END;
    assert_eq!(
        point.parameter().reading_id("empty-string"),
        "kk:t170-substr-invalid-indices#empty-string"
    );
    for (start, end) in [(2, 1), (5, 4), (0, -1)] {
        assert_reads_total(
            "doneS",
            &substr("abc", start, end),
            point,
            "empty-string",
            Pick::Value(text("")),
        );
    }
}

/// kk:t171-substr-empty-range: `substrString` of an empty range strictly inside its string is
/// the open point substr-empty-range-inside, whose default `empty-range` a default-mode run
/// takes and records, giving `""`; a strict run stops there.
#[test]
fn an_empty_range_inside_a_string_is_the_point_substr_empty_range_inside() {
    let point = OpenPoint::SUBSTR_EMPTY_RANGE_INSIDE;
    assert_eq!(
        point.parameter().reading_id("empty-range"),
        "kk:t171-substr-empty-range#empty-range"
    );
    for index in [1, 2] {
        assert_reads_total(
            "doneS",
            &substr("abc", index, index),
            point,
            "empty-range",
            Pick::Value(text("")),
        );
    }
}

/// kk:t713-string-code-point-above-255, settled: `findString("aĀb", "b", 0)` is 2,
/// `ordChar("Ā")` 256, `chrChar(256)` the string of U+0100, in every mode, reading nothing.
/// Moved: a strict run stopped at the registry row of the entry and a default-mode run recorded
/// krust's pick `code-points` (cause: KCore's rel51 drops the row, the entry settled).
#[test]
fn an_answer_on_code_points_above_255_is_the_code_point_answer_in_every_mode() {
    for (wrap, application, value) in [
        ("doneI", find("a\\u0100b", "b", 0), int(2)),
        (
            "doneI",
            format!("ordChar{{}}({})", text("\\u0100")),
            int(256),
        ),
        (
            "doneS",
            format!("chrChar{{}}({})", int(256)),
            text("\\u0100"),
        ),
    ] {
        let definition = definition(&format!(
            "{STRINGS}\n{SCALARS}\n{}",
            go("go{}()", wrap, &application)
        ));
        let printed = |source: &str| format!("{:?}", internal_term(&definition, source));
        let end = printed(&format!("{wrap}{{}}({value})"));
        // The end `go` wrote asks its count (re-pinned, ruling a8).
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                leaves(&run(&definition, "go{}()", mode)),
                [ended_at(end.clone(), mode, &[])],
                "{application}: {mode:?}"
            );
        }
    }
}

/// `lengthString("aĀb")` is 3, the number of code points (kk:t713-string-code-point-above-255,
/// settled), in every mode and outside a run, at a step (`go()`) and in the simplification of
/// the starting state (`init()`, whose one equation gives `doneI(lengthString("aĀb"))`),
/// reading nothing; beside the rows at the empty needle a run records only those rows'
/// defaults. Moved: a default-mode run recorded krust's pick `code-points`, a strict run stopped
/// at the row, and work outside a run left the application unevaluated (cause: KCore's rel51
/// drops the row of kk:t713 and kk:t184, and makes the empty-needle rows' values defaults).
#[test]
fn a_length_above_255_is_the_number_of_code_points() {
    const LENGTH: &str = r#"
  hooked-symbol lengthString{}(SortString{}) : SortInt{}
    [function{}(), total{}(), hook{}("STRING.length")]
"#;
    let init = |application: &str| {
        format!(
            r#"symbol init{{}}() : SortC{{}} [function{{}}()]
  axiom{{R}} \implies{{R}}(\and{{R}}(\top{{R}}(), \top{{R}}()),
    \equals{{SortC{{}}, R}}(init{{}}(), \and{{SortC{{}}}}(doneI{{}}({application}), \top{{SortC{{}}}}())))
    [label{{}}("init")]"#
        )
    };
    let wide = format!("lengthString{{}}({})", text("a\\u0100b"));
    let above = definition(&format!(
        "{STRINGS}\n{LENGTH}\n{}\n{}",
        init(&wide),
        go("go{}()", "doneI", &wide)
    ));
    let printed = |source: &str| format!("{:?}", internal_term(&above, source));
    let end = printed(&format!("doneI{{}}({})", int(3)));
    // The end `go` wrote asks its count; the start `init()` simplifies to, which no step wrote,
    // owes none (re-pinned, ruling a8).
    for start in ["go{}()", "init{}()"] {
        for mode in MODES {
            let expected = match start {
                "go{}()" => ended_at(end.clone(), mode, &[]),
                _ => (end.clone(), vec![], None),
            };
            assert_eq!(
                leaves(&execution(&above, start, mode)),
                [expected],
                "{start}: {mode:?}"
            );
        }
    }
    let outside = crate::support::unstopped::simplify(
        &above,
        &internal_term(&above, &wide),
        k_rust_backend::simplify::SimplificationOptions::default(),
    )
    .expect("simplification outside a run");
    assert_eq!(
        format!("{:?}", outside.term),
        printed(&int(3)),
        "outside a run: the value"
    );
    // At the empty needle the run records the rows' defaults alone; a strict run stops there.
    const COUPLED: &str = r#"
  hooked-symbol rfindString{}(SortString{}, SortString{}, SortInt{}) : SortInt{}
    [function{}(), hook{}("STRING.rfind")]
  hooked-symbol countAllOccurrences{}(SortString{}, SortString{}) : SortInt{}
    [function{}(), total{}(), hook{}("STRING.countAllOccurrences")]
  hooked-symbol replaceAll{}(SortString{}, SortString{}, SortString{}) : SortString{}
    [function{}(), total{}(), hook{}("STRING.replaceAll")]
"#;
    let picks_at_length = [
        ("replace-empty-needle", "description"),
        ("count-empty-needle", "description"),
        ("search-at-length", "occurs-at-length"),
    ];
    let replace_all = |replacement: &str| {
        format!(
            "replaceAll{{}}({}, {}, {})",
            text("\\u0100"),
            text(""),
            text(replacement)
        )
    };
    for (wrap, application, value, halt, mut readings) in [
        // At or past the length: 3.
        (
            "doneI",
            format!(
                "rfindString{{}}({}, {}, {})",
                text("a\\u0100b"),
                text(""),
                int(5)
            ),
            int(3),
            OpenPoint::SEARCH_AT_LENGTH,
            vec![
                ("search-at-length", "occurs-at-length"),
                ("rfind-direction", "at-or-before"),
            ],
        ),
        // `n + 1` = 4.
        (
            "doneI",
            format!(
                "countAllOccurrences{{}}({}, {})",
                text("a\\u0100b"),
                text("")
            ),
            int(4),
            OpenPoint::COUNT_EMPTY_NEEDLE,
            vec![
                ("count-empty-needle", "description"),
                ("search-at-length", "occurs-at-length"),
            ],
        ),
        // `R` around each code point.
        (
            "doneS",
            replace_all("x"),
            text("x\\u0100x"),
            OpenPoint::REPLACE_EMPTY_NEEDLE,
            picks_at_length.to_vec(),
        ),
        (
            "doneS",
            replace_all(""),
            text("\\u0100"),
            OpenPoint::REPLACE_EMPTY_NEEDLE,
            picks_at_length.to_vec(),
        ),
    ] {
        let coupled = definition(&format!(
            "{STRINGS}\n{COUPLED}\n{}",
            go("go{}()", wrap, &application)
        ));
        let end = format!(
            "{:?}",
            internal_term(&coupled, &format!("{wrap}{{}}({value})"))
        );
        let default = leaves(&execution(&coupled, "go{}()", ReadingMode::Default));
        assert_eq!(default.len(), 1, "{application}: default: {default:?}");
        let (term, mut taken, stop) = default.into_iter().next().expect("one leaf");
        taken.sort();
        // The end `go` wrote also records its count (re-pinned, ruling a8).
        readings.push(END_COUNT);
        readings.sort();
        assert_eq!(
            (term, taken, stop),
            (end, readings, None),
            "{application}: default"
        );
        let strict = strict_leaves(&execution(&coupled, "go{}()", ReadingMode::Strict));
        assert!(
            strict.len() == 1 && strict[0].2 == Some(halt.into()),
            "{application}: strict: {strict:?}"
        );
    }
    let narrow = format!("lengthString{{}}({})", text("a\\xffb"));
    let below = definition(&format!(
        "{STRINGS}\n{LENGTH}\n{}\n{}",
        init(&narrow),
        go("go{}()", "doneI", &narrow)
    ));
    let end = format!(
        "{:?}",
        internal_term(&below, &format!("doneI{{}}({})", int(3)))
    );
    for start in ["go{}()", "init{}()"] {
        for mode in MODES {
            let expected = match start {
                "go{}()" => ended_at(end.clone(), mode, &[]),
                _ => (end.clone(), vec![], None),
            };
            assert_eq!(
                leaves(&execution(&below, start, mode)),
                [expected],
                "{start}: {mode:?}: below U+0100"
            );
        }
    }
}

/// A String of code points all at most U+00FF rests on nothing of
/// string-code-point-above-255: `"a\xc4\x80b"` is four code points, the byte spelling of
/// `"aĀb"`, and `findString` of `"b"` in it is 3 in every mode, recording nothing; so is a
/// search in `"aĀb"` that both senses answer alike.
#[test]
fn a_string_of_code_points_up_to_255_reads_nothing_of_the_row() {
    for (application, value) in [
        (find("a\\xc4\\x80b", "b", 0), 3),
        (find("a\\u0100b", "a", 0), 0),
    ] {
        let definition = definition(&format!(
            "{STRINGS}\n{}",
            go("go{}()", "doneI", &application)
        ));
        let end = format!(
            "{:?}",
            internal_term(&definition, &format!("doneI{{}}({})", int(value)))
        );
        // The end `go` wrote asks its count (re-pinned, ruling a8).
        for mode in MODES {
            assert_eq!(
                leaves(&run(&definition, "go{}()", mode)),
                [ended_at(end.clone(), mode, &[])],
                "{application} {mode:?}"
            );
        }
    }
}

/// kk:t172-find-out-of-range: `findString` from a start past the end, `I > n`, is -1 at a
/// nonempty and at the empty needle alike, in both modes, with no reading: no occurrence starts
/// past the length, which the text settles, so it is no open point. One leaf, `doneI(-1)`, and
/// no stop.
///
/// Moved: a default-mode run recorded find-past-end's `not-found` here and a strict run stopped
/// (cause: KCore's release drops the row find-past-end).
#[test]
fn a_search_from_past_the_end_is_minus_one_with_no_reading() {
    for (needle, start) in [("c", 5), ("", 4)] {
        let application = find("abc", needle, start);
        let definition = definition(&format!(
            "{STRINGS}\n{}",
            go("go{}()", "doneI", &application)
        ));
        let end = format!(
            "{:?}",
            internal_term(&definition, &format!("doneI{{}}({})", int(-1)))
        );
        // The end `go` wrote asks its count (re-pinned, ruling a8).
        for mode in MODES {
            assert_eq!(
                leaves(&run(&definition, "go{}()", mode)),
                [ended_at(end.clone(), mode, &[])],
                "{application} {mode:?}"
            );
        }
    }
}

/// kk:t183-substr-negative-start and kk:t182-substr-past-length: `substrString` at `START <
/// END` with a negative `START` is the open point substr-negative-start, and at `0 <= START <
/// END` with `END` past the length substr-end-past-length. The default of each,
/// `characters-in-range`, a default-mode run takes and records, giving the code points at the
/// indices of `[START..END)` that exist; a strict run stops there (`substrString` is total: when
/// it simplifies the step's result). The two sets of pairs are disjoint: `(-1, 5)` has a negative
/// start and an end past the length, and reads substr-negative-start alone, one reading
/// recorded. An empty range below 0 or past the length (`(-1, -1)`, `(4, 4)`) is neither
/// entry's, both taking `START < END`: it reads `empty-range` of substr-empty-range-inside
/// (kk:t171-substr-empty-range, whose reading speaks of every empty range).
#[test]
fn substr_reads_its_open_points() {
    let negative = OpenPoint::SUBSTR_NEGATIVE_START;
    let past = OpenPoint::SUBSTR_END_PAST_LENGTH;
    assert_eq!(
        negative.parameter().reading_id("characters-in-range"),
        "kk:t183-substr-negative-start#characters-in-range"
    );
    assert_eq!(
        past.parameter().reading_id("characters-in-range"),
        "kk:t182-substr-past-length#characters-in-range"
    );
    for (start, end, point, value) in [
        (-1, 2, negative, "ab"),
        (-3, -1, negative, ""),
        (-1, 5, negative, "abc"),
        (0, 5, past, "abc"),
        (1, 5, past, "bc"),
        (4, 5, past, ""),
    ] {
        assert_reads_total(
            "doneS",
            &substr("abc", start, end),
            point,
            "characters-in-range",
            Pick::Value(text(value)),
        );
    }
    for index in [-1, 4] {
        assert_reads_total(
            "doneS",
            &substr("abc", index, index),
            OpenPoint::SUBSTR_EMPTY_RANGE_INSIDE,
            "empty-range",
            Pick::Value(text("")),
        );
    }
}

/// kk:t171-substr-empty-range: `substrString("", 0, 0)`, the empty string's one empty range, is
/// `""` by the default `empty-range` of substr-empty-range-inside, read and recorded, and a
/// strict run stops there. The edge derivation that gives `""` at `(0, 0)` and `(n, n)` of a
/// non-empty string in every reading does not reach it (on `""` its search would start at the
/// length), and `substrString` is no search, so the value rests on no search from the length.
/// The contrast is `(0, 0)` of `"abc"`, an edge: `""`, no reading
/// ([`the_string_applications_beside_the_points_take_no_reading`]). This case kills the row's
/// mutant `prose-holds` (KCore's row; the catalogue has no reading of that name yet), the
/// prose's exclusion of `startIndex = endIndex` (domains.md:1745-1748) holding alone, which
/// gives no value here.
#[test]
fn the_empty_strings_one_empty_range_is_empty_by_empty_range() {
    assert_reads_total(
        "doneS",
        &substr("", 0, 0),
        OpenPoint::SUBSTR_EMPTY_RANGE_INSIDE,
        "empty-range",
        Pick::Value(text("")),
    );
}

/// kk:t184-find-negative-index, settled: `findString` from a negative start is the search from
/// 0, 2 here, in every mode, reading nothing.
///
/// Moved: a default-mode run recorded krust's pick `from-start` at the registry row of the
/// entry and a strict run stopped there (cause: KCore's rel51 drops the row, the entry settled).
#[test]
fn a_search_from_a_negative_index_is_the_search_from_0() {
    let application = find("abc", "c", -1);
    let definition = definition(&format!(
        "{STRINGS}\n{}",
        go("go{}()", "doneI", &application)
    ));
    let end = format!(
        "{:?}",
        internal_term(&definition, &format!("doneI{{}}({})", int(2)))
    );
    // The end `go` wrote asks its count (re-pinned, ruling a8).
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            leaves(&run(&definition, "go{}()", mode)),
            [ended_at(end.clone(), mode, &[])],
            "{mode:?}"
        );
    }
}

/// The contrasts beside the `STRING` points take no reading in either mode: a valid range, the
/// empty ranges at 0 and at the length (`""` in every reading), a search for a nonempty needle
/// from the length, and the empty needle below the length (found where the search starts).
///
/// Moved: `findString("abc", "", 3)` was this contrast, 3 with no reading; it is the open point
/// search-at-length now (cause: KCore's row search-at-length, decided rest).
#[test]
fn the_string_applications_beside_the_points_take_no_reading() {
    for (wrap, application, value) in [
        ("doneS", substr("abc", 0, 2), text("ab")),
        ("doneS", substr("abc", 0, 0), text("")),
        ("doneS", substr("abc", 3, 3), text("")),
        ("doneI", find("abc", "c", 3), int(-1)),
        ("doneI", find("abc", "", 2), int(2)),
    ] {
        let definition = definition(&format!("{STRINGS}\n{}", go("go{}()", wrap, &application)));
        let end = format!(
            "{:?}",
            internal_term(&definition, &format!("{wrap}{{}}({value})"))
        );
        // No reading of a `STRING` point; the end `go` wrote asks only its count (re-pinned,
        // ruling a8).
        for mode in MODES {
            assert_eq!(
                leaves(&run(&definition, "go{}()", mode)),
                [ended_at(end.clone(), mode, &[])],
                "{application} {mode:?}"
            );
        }
    }
}

fn set_of(items: &[i64]) -> String {
    items
        .iter()
        .map(|value| format!("setItem{{}}({})", item(*value)))
        .reduce(|left, right| format!("setConcat{{}}({left}, {right})"))
        .unwrap_or_else(|| "setUnit{}()".into())
}

fn map_of(keys: &[i64]) -> String {
    keys.iter()
        .map(|key| format!("mapItem{{}}({}, {})", item(*key), item(0)))
        .reduce(|left, right| format!("mapConcat{{}}({left}, {right})"))
        .unwrap_or_else(|| "mapUnit{}()".into())
}

/// kk:t206-collection-order-choice (4): `choice(.Set)` and `choice(.Map)` are the open point
/// collection-order-and-choice, whose default `empty-no-value` a default-mode run takes; a
/// strict run stops there.
#[test]
fn a_choice_of_an_empty_collection_is_the_point_collection_order_and_choice() {
    let point = OpenPoint::COLLECTION_ORDER_AND_CHOICE;
    for application in [
        format!("setChoice{{}}({})", set_of(&[])),
        format!("mapChoice{{}}({})", map_of(&[])),
    ] {
        assert_reads_beside(
            SCALARS,
            "doneK",
            &application,
            point,
            "empty-no-value",
            Pick::NoValue,
        );
    }
}

/// The listing hooks over `SCALARS`' `Set` and `Map`, KItem constructors over `Int` for
/// elements that are not constructor-like, a start holding a `Set` for an opaque rest, and a map
/// sort whose keys and a `SET.Set` sort whose elements are `Int`, not `KItem`.
const MEMBER_ORDER: &str = r#"
  hooked-symbol setToList{}(SortSet{}) : SortList{} [function{}(), total{}(), hook{}("SET.set2list")]
  hooked-symbol keysList{}(SortMap{}) : SortList{} [function{}(), hook{}("MAP.keys_list")]
  hooked-symbol valuesMap{}(SortMap{}) : SortList{} [function{}(), hook{}("MAP.values")]
  symbol c1{}(SortInt{}) : SortKItem{} [constructor{}()]
  symbol c2{}(SortInt{}) : SortKItem{} [constructor{}()]
  symbol goX{}(SortInt{}) : SortC{} [constructor{}()]
  symbol goSet{}(SortSet{}) : SortC{} [constructor{}()]
  hooked-sort SortISet{}
    [hook{}("SET.Set"), unit{}(isetUnit{}()), element{}(isetItem{}()), concat{}(isetConcat{}())]
  hooked-symbol isetUnit{}() : SortISet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol isetItem{}(SortInt{}) : SortISet{} [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol isetConcat{}(SortISet{}, SortISet{}) : SortISet{}
    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
  hooked-symbol isetChoice{}(SortISet{}) : SortInt{} [function{}(), hook{}("SET.choice")]
  hooked-sort SortIMap{}
    [hook{}("MAP.Map"), unit{}(imapUnit{}()), element{}(imapItem{}()), concat{}(imapConcat{}())]
  hooked-symbol imapUnit{}() : SortIMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol imapItem{}(SortInt{}, SortInt{}) : SortIMap{}
    [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol imapConcat{}(SortIMap{}, SortIMap{}) : SortIMap{}
    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
  hooked-symbol imapChoice{}(SortIMap{}) : SortInt{} [function{}(), hook{}("MAP.choice")]
"#;

/// The map binding each key to `key + 100`, at `KItem` keys.
fn bindings(keys: &[i64]) -> String {
    keys.iter()
        .map(|key| format!("mapItem{{}}({}, {})", item(*key), item(key + 100)))
        .reduce(|left, right| format!("mapConcat{{}}({left}, {right})"))
        .unwrap_or_else(|| "mapUnit{}()".into())
}

/// The run of `definition` from `initial` in reading mode `mode`, in `EvaluationMode::Execution`.
fn execution(
    definition: &BackendDefinition,
    initial: &str,
    mode: ReadingMode,
) -> k_rust_backend::rewrite::ExecutionResult {
    k_rust_backend::rewrite::execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, initial),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            evaluation: EvaluationMode::Execution,
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
}

/// The leaves of a strict run: each one's term, its readings, and the open point it stopped at,
/// before a step (a partial hook) or when it simplified the step's result (a `total` one).
/// `application`, the right side `doneF(application)` of `definition`'s rule `go`, a FLOAT hook
/// not declared `total` at an argument its described sentence is silent on and no entry gives a
/// reading at (KCore's ruling 2026-12-04, (b2); `builtin::withheld_at_a_silence`): withheld, no
/// value, nothing of the hook read or recorded, its definedness unknown. A default-mode run
/// splits on that definedness as at every partial application ([`assert_splits_in`]), recording
/// only kk:t03-applied-rule-blocks's default for the instances without a value, and warns of no
/// unevaluated hook: the held application is a final, as kk:t841's withholding is (re-pinned,
/// cause: main's f9c85d2029; it warned the application unevaluated at no open point). A strict
/// run takes no reading and stops at no point of the hook's: only where the step's answer needs
/// the definedness, at t03's.
fn assert_withheld_at_a_silence(definition: &BackendDefinition, application: &str) {
    let default = run(definition, "go{}()", ReadingMode::Default);
    for leaf in &default.leaves {
        assert!(
            !reports_an_unevaluated_hook(leaf),
            "{application} default: {:?}",
            leaf.diagnostics
        );
    }
    assert_splits_in(
        definition,
        "go{}()",
        "doneF",
        application,
        ReadingMode::Default,
        &[APPLIED_BLOCKS],
    );
    let strict = strict_leaves(&run(definition, "go{}()", ReadingMode::Strict));
    assert!(!strict.is_empty(), "{application}");
    for (_, readings, stop) in strict {
        assert_eq!(readings, [], "{application} strict");
        assert!(
            stop.is_none() || stop == Some(OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT.into()),
            "{application} strict: {stop:?}"
        );
    }
}

fn strict_leaves(result: &k_rust_backend::rewrite::ExecutionResult) -> Vec<Leaf> {
    leaves(result)
        .into_iter()
        .zip(&result.leaves)
        .map(|((term, readings, point), leaf)| {
            let point = point.or(match &leaf.halt_reason {
                HaltReason::Simplification(SimplificationError::OpenPoint { points, .. }) => {
                    Some(*points)
                }
                _ => None,
            });
            (term, readings, point)
        })
        .collect()
}

/// Assert that every leaf of `result`, a strict run, names the start's withheld definedness as
/// the instances of the start it does not cover: `UndefinedInitialInstances` listing exactly the
/// opaque `\ceil` of `set`, a set of `definition` whose value rests on `hook-carries`, which the
/// strict run withheld (a8 Q50). Observed on the leaves, not read from the code: a leaf without
/// it would have decided the start's definedness silently.
fn assert_names_undefined_start(
    definition: &BackendDefinition,
    result: &k_rust_backend::rewrite::ExecutionResult,
    set: &str,
) {
    let expected = k_rust_backend::diagnostic::BackendDiagnostic::UndefinedInitialInstances {
        definedness: vec![Predicate::Ceil(internal_term(definition, set))],
    };
    assert!(!result.leaves.is_empty());
    for leaf in &result.leaves {
        assert!(
            leaf.diagnostics.contains(&expected),
            "a strict leaf without the start's UndefinedInitialInstances: {:?}",
            leaf.diagnostics
        );
    }
}

/// kk:t733-string-count-overlap: `countAllOccurrences(S, N)` where occurrences of `N` overlap
/// (`"aa"` in `"aaa"` at 0 and 1, in `"aaaa"` at 0, 1 and 2) has the prose's count of every
/// index beside the equations' count from the left, string-count-overlapping-occurrences,
/// decided `left-to-right`: a default-mode run takes the default and records it, a strict run
/// stops there (the symbol is total: when it simplifies the step's result). Where
/// the counts agree (`"ab"` in `"abab"`) no reading is taken.
#[test]
fn an_overlapping_count_is_the_point_string_count_overlapping_occurrences() {
    const COUNT: &str = r#"
  hooked-symbol countAllOccurrences{}(SortString{}, SortString{}) : SortInt{}
    [function{}(), total{}(), hook{}("STRING.countAllOccurrences")]
"#;
    let point = OpenPoint::STRING_COUNT_OVERLAPPING_OCCURRENCES;
    for (haystack, needle, value, readings) in [
        (
            "aaa",
            "aa",
            1,
            vec![(point.parameter_name(), "left-to-right")],
        ),
        (
            "aaaa",
            "aa",
            2,
            vec![(point.parameter_name(), "left-to-right")],
        ),
        ("abab", "ab", 2, vec![]),
    ] {
        let application = format!(
            "countAllOccurrences{{}}({}, {})",
            text(haystack),
            text(needle)
        );
        let definition = definition(&format!("{COUNT}\n{}", go("go{}()", "doneI", &application)));
        let end = format!(
            "{:?}",
            internal_term(&definition, &format!("doneI{{}}({})", int(value)))
        );
        let overlapping = !readings.is_empty();
        // The end `go` wrote also asks its count: recorded in default mode, and where nothing
        // else stops a strict run, its stop at the end (re-pinned, ruling a8).
        assert_eq!(
            leaves(&execution(&definition, "go{}()", ReadingMode::Default)),
            [ended_at(end.clone(), ReadingMode::Default, &readings)],
            "{application}: default"
        );
        let strict = strict_leaves(&execution(&definition, "go{}()", ReadingMode::Strict));
        if overlapping {
            assert!(
                strict.len() == 1 && strict[0].2 == Some(point.into()),
                "{application}: strict: {strict:?}"
            );
        } else {
            assert_eq!(
                strict,
                [ended_at(end, ReadingMode::Strict, &[])],
                "{application}: strict"
            );
        }
    }
}

/// kk:t451-collection-member-order (kk:t206-collection-order-choice (3) and (5)): `choice` of a
/// `Set` and of a `Map` of two or more items, `Set2List`, `keys_list` and `values` are the open
/// point collection-member-order. The text gives each application exactly one value and names
/// none, and which member or order it is differs between the interpretations of every reading,
/// `value-order` included, so the application itself is the end in every model (ruling a8,
/// 2026-11-30). Every run, an execution in either reading mode and a `Proof` run, leaves it
/// unevaluated, recording no reading and stopping nowhere: at a closed collection of
/// constructor-like `KItem` members, at a member that is not constructor-like (`c1(X)`,
/// `c2(X)`), at keys of a sort other than `KItem`, and beside an opaque rest. (Moved: at a closed
/// collection of constructor-like `KItem` members a strict run stopped at the point, and a
/// default-mode run took `value-order`, recorded it, and gave krust's least member `10` or its
/// increasing listing `10, 9`.)
///
/// Contrasts computed in every run with no reading: `values` of two bindings whose values are
/// one term, `ListItem(5) ListItem(5)` in every order; and `choice`, `Set2List`, `keys_list` and
/// `values` of one item.
#[test]
fn a_collection_member_or_order_is_the_point_collection_member_order() {
    let declarations = format!("{SCALARS}\n{MEMBER_ORDER}");
    let closed = [
        ("doneK", format!("setChoice{{}}({})", set_of(&[9, 10]))),
        ("doneK", format!("mapChoice{{}}({})", bindings(&[9, 10]))),
        ("doneL", format!("setToList{{}}({})", set_of(&[9, 10]))),
        ("doneL", format!("keysList{{}}({})", bindings(&[9, 10]))),
        ("doneL", format!("valuesMap{{}}({})", bindings(&[9, 10]))),
    ];
    for (wrap, application) in &closed {
        let definition = definition(&format!(
            "{declarations}\n{}",
            go("go{}()", wrap, application)
        ));
        let printed = |source: &str| format!("{:?}", internal_term(&definition, source));
        let unevaluated = printed(&format!("{wrap}{{}}({application})"));
        // No reading of collection-member-order; the end `go` wrote asks only its count
        // (re-pinned, ruling a8).
        assert_eq!(
            strict_leaves(&execution(&definition, "go{}()", ReadingMode::Strict)),
            [ended_at(unevaluated.clone(), ReadingMode::Strict, &[])],
            "{application}: strict"
        );
        assert_eq!(
            leaves(&execution(&definition, "go{}()", ReadingMode::Default)),
            [ended_at(unevaluated.clone(), ReadingMode::Default, &[])],
            "{application}: default"
        );
        for mode in MODES {
            assert_eq!(
                leaves(&run(&definition, "go{}()", mode)),
                [ended_at(unevaluated.clone(), mode, &[])],
                "{application}: proof {mode:?}"
            );
        }
    }
    let shared = format!(
        "mapConcat{{}}(mapItem{{}}({}, {}), mapItem{{}}({}, {}))",
        item(9),
        item(5),
        item(10),
        item(5)
    );
    let computed = [
        ("doneL", format!("valuesMap{{}}({shared})"), list(&[5, 5])),
        ("doneK", format!("setChoice{{}}({})", set_of(&[9])), item(9)),
        (
            "doneK",
            format!("mapChoice{{}}({})", bindings(&[9])),
            item(9),
        ),
        (
            "doneL",
            format!("setToList{{}}({})", set_of(&[9])),
            list(&[9]),
        ),
        (
            "doneL",
            format!("keysList{{}}({})", bindings(&[9])),
            list(&[9]),
        ),
        (
            "doneL",
            format!("valuesMap{{}}({})", bindings(&[9])),
            list(&[109]),
        ),
    ];
    for (wrap, application, value) in &computed {
        let definition = definition(&format!(
            "{declarations}\n{}",
            go("go{}()", wrap, application)
        ));
        let printed = |source: &str| format!("{:?}", internal_term(&definition, source));
        let end = printed(&format!("{wrap}{{}}({value})"));
        // The end `go` wrote asks its count (re-pinned, ruling a8).
        for reading in [ReadingMode::Strict, ReadingMode::Default] {
            assert_eq!(
                leaves(&execution(&definition, "go{}()", reading)),
                [ended_at(end.clone(), reading, &[])],
                "{application}: {reading:?}"
            );
        }
        for mode in MODES {
            assert_eq!(
                leaves(&run(&definition, "go{}()", mode)),
                [ended_at(end.clone(), mode, &[])],
                "{application}: proof {mode:?}"
            );
        }
    }
    let symbolic_set = r"setConcat{}(setItem{}(c1{}(Y:SortInt{})), setItem{}(c2{}(Y:SortInt{})))";
    let symbolic_map = r"mapConcat{}(mapItem{}(c1{}(Y:SortInt{}), c1{}(Y:SortInt{})), mapItem{}(c2{}(Y:SortInt{}), c1{}(Y:SortInt{})))";
    let symbolic = "goX{}(Y:SortInt{})";
    let ground = "go{}()";
    let with_rest = "goSet{}(S:SortSet{})";
    // The fourth field: the readings, beside the end's count, a default-mode run records for
    // the value of the application's own operand. `SortISet`'s element symbol `isetItem` has
    // no one-value sentence, so the value of a set of it rests on the reading `hook-carries` of
    // hook-at-declared-sort (kk:t207-hook-result-sort; a8 Q47 (b), Q50), recorded where the
    // end is written; the library's Set and Map rest on none. `SortIMap` is a `MAP.Map` sort of
    // the text's own whose element is not at `KItem`, where K's text states no concatenation,
    // of distinct keys as of a shared one (kk:t207-hook-result-sort (7)): the value of the map
    // of keys 9 and 10 rests on `hook-carries` too (re-recorded, a8 Q74; was none).
    let none: &[(&str, &str)] = &[];
    let carried: &[(&str, &str)] = &[("hook-at-declared-sort", "hook-carries")];
    let elsewhere = [
        (
            "doneK",
            format!("setChoice{{}}({symbolic_set})"),
            symbolic,
            none,
        ),
        (
            "doneK",
            format!("mapChoice{{}}({symbolic_map})"),
            symbolic,
            none,
        ),
        (
            "doneL",
            format!("setToList{{}}({symbolic_set})"),
            symbolic,
            none,
        ),
        (
            "doneL",
            format!("keysList{{}}({symbolic_map})"),
            symbolic,
            none,
        ),
        (
            "doneL",
            format!("valuesMap{{}}({symbolic_map})"),
            symbolic,
            none,
        ),
        // Keys of sort `Int`, and a `SET.Set` sort of `Int` elements: no order on `KItem`.
        (
            "doneI",
            format!(
                "imapChoice{{}}(imapConcat{{}}(imapItem{{}}({}, {}), imapItem{{}}({}, {})))",
                int(9),
                int(0),
                int(10),
                int(0)
            ),
            ground,
            carried,
        ),
        (
            "doneI",
            format!(
                "isetChoice{{}}(isetConcat{{}}(isetItem{{}}({}), isetItem{{}}({})))",
                int(9),
                int(10)
            ),
            ground,
            carried,
        ),
        // Two stored items beside an opaque rest.
        (
            "doneK",
            format!(
                "setChoice{{}}(setConcat{{}}(setItem{{}}({}), setConcat{{}}(setItem{{}}({}), S:SortSet{{}})))",
                item(9),
                item(10)
            ),
            with_rest,
            none,
        ),
    ];
    for (wrap, application, initial, operand_readings) in &elsewhere {
        let left = *initial;
        let initial = *initial;
        let definition = definition(&format!("{declarations}\n{}", go(left, wrap, application)));
        let printed = |source: &str| format!("{:?}", internal_term(&definition, source));
        let strict = strict_leaves(&execution(&definition, initial, ReadingMode::Strict));
        // The application is left as written, recording nothing of collection-member-order.
        // Beside an opaque rest the step also keeps its start where the set may be undefined
        // (the rest holding 9 or 10): a configuration at which the rule applies with a
        // right-hand side that has no value, so the step records `applied-blocks` (under it the
        // start has no successor there and is not final, under `undefined-rhs-does-not-block` it
        // is final).
        let default = leaves(&execution(&definition, initial, ReadingMode::Default));
        if initial == with_rest {
            // The end `go` wrote also records its count, that leaf's alone (re-pinned, ruling
            // a8); every other leaf records `applied-blocks` only.
            let end = printed(&format!("{wrap}{{}}({application})"));
            let unevaluated = (end.clone(), vec![END_COUNT, APPLIED_BLOCKS], None);
            assert!(default.contains(&unevaluated), "{application}: default");
            assert!(
                default.iter().all(|(term, readings, stopped)| (*term == end
                    || readings.as_slice().eq(&[APPLIED_BLOCKS]))
                    && stopped.is_none()),
                "{application}: default"
            );
            // A strict run stops at the start, not at collection-member-order but at
            // rule-blocks-with-undefined-result, whose reading `applied-blocks` the default-mode
            // run took there (moved: it stopped at collection-member-order, ruling a8).
            assert_eq!(
                strict,
                [(
                    printed(initial),
                    vec![],
                    Some(OpenPoints::from(
                        OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
                    ))
                )],
                "{application}: strict"
            );
        } else {
            let unevaluated = printed(&format!("{wrap}{{}}({application})"));
            assert_eq!(
                default,
                [ended_at(
                    unevaluated.clone(),
                    ReadingMode::Default,
                    operand_readings
                )],
                "{application}: default"
            );
            // That answer rests on no reading of the point, so a strict run does not stop
            // there: it reaches the end the default-mode run does (moved: it stopped at the
            // point whatever the collection, ruling a8), and stops there at the end's count
            // (re-pinned, ruling a8).
            // Where the operand's value rests on `hook-carries` (the set of `isetItem`), a strict
            // run withholds it, so `go`'s right-hand side may have no value there: under
            // `hook-carries` it has one and `go` applies, under the other reading it may have
            // none, and rule-blocks-with-undefined-result then decides the step. The step stops
            // at `go()` naming both points (re-recorded, a8 Q61; was
            // rule-blocks-with-undefined-result alone, a8 Q50), jointly and so conditionally:
            // the second only where the first is not `hook-carries` (re-recorded from
            // alternatives, a8 2026-12-04).
            let expected = if operand_readings.is_empty() {
                ended_at(unevaluated, ReadingMode::Strict, &[])
            } else {
                (
                    printed(initial),
                    vec![],
                    OpenPoints::joint([
                        OpenPoint::HOOK_AT_DECLARED_SORT,
                        OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT,
                    ]),
                )
            };
            assert_eq!(strict, [expected], "{application}: strict");
        }
    }
}

/// A starting state whose simplification meets collection-member-order is simplified everywhere,
/// the open application included, which stays as written: `init()`'s equation gives
/// `doneL(setToList(..))`, and in both reading modes the one leaf is that configuration with the
/// `total` `Set2List` of two items in place, unevaluated, its own value in every model (ruling
/// a8, 2026-11-30), recording no reading and stopping nowhere; so is `go()`'s successor. (Moved:
/// a strict run halted there naming the point, and the default-mode run recorded `value-order`
/// and listed the set. The halt in a starting state's simplification has no other pin here.)
#[test]
fn a_strict_halt_in_a_starting_state_keeps_the_rest_of_it_simplified() {
    let application = format!("setToList{{}}({})", set_of(&[9, 10]));
    let init = format!(
        r#"symbol init{{}}() : SortC{{}} [function{{}}()]
  axiom{{R}} \implies{{R}}(\and{{R}}(\top{{R}}(), \top{{R}}()),
    \equals{{SortC{{}}, R}}(init{{}}(), \and{{SortC{{}}}}(doneL{{}}({application}), \top{{SortC{{}}}}())))
    [label{{}}("init")]"#
    );
    let definition = definition(&format!(
        "{SCALARS}\n{MEMBER_ORDER}\n{init}\n{}",
        go("go{}()", "doneL", &application)
    ));
    let printed = |source: &str| format!("{:?}", internal_term(&definition, source));
    let configuration = printed(&format!("doneL{{}}({application})"));
    // `go()`'s successor, the end `go` wrote, asks its count; `init()`'s simplified start, which
    // no step wrote, owes none (re-pinned, ruling a8).
    let ended = |start: &str, mode: ReadingMode| match start {
        "go{}()" => ended_at(configuration.clone(), mode, &[]),
        _ => (configuration.clone(), vec![], None),
    };
    for start in ["init{}()", "go{}()"] {
        assert_eq!(
            strict_leaves(&execution(&definition, start, ReadingMode::Strict)),
            [ended(start, ReadingMode::Strict)],
            "{start}: strict"
        );
        assert_ne!(
            configuration,
            printed(start),
            "{start}: the start is simplified"
        );
        assert_eq!(
            leaves(&execution(&definition, start, ReadingMode::Default)),
            [ended(start, ReadingMode::Default)],
            "{start}: default"
        );
    }
}

/// An evaluation that reads only an application's definedness (the operand a decided `ite`
/// discards) reads what holds in every reading of collection-member-order: a strict run does
/// not stop there and a default-mode run records nothing.
#[test]
fn a_discarded_listing_is_no_step_at_collection_member_order() {
    let application = format!(
        "ite{{}}(\\dv{{SortBool{{}}}}(\"true\"), {}, sizeList{{}}(setToList{{}}({})))",
        int(7),
        set_of(&[9, 10])
    );
    let definition = definition(&format!(
        "{SCALARS}\n{MEMBER_ORDER}\n{}",
        go("go{}()", "doneI", &application)
    ));
    let printed = |source: &str| format!("{:?}", internal_term(&definition, source));
    // The end `go` wrote asks only its count (re-pinned, ruling a8).
    for mode in MODES {
        assert_eq!(
            leaves(&execution(&definition, "go{}()", mode)),
            [ended_at(
                printed(&format!("doneI{{}}({})", int(7))),
                mode,
                &[]
            )],
            "{mode:?}"
        );
    }
}

/// `andBool`, beside the prelude's `Bool` hooks.
const AND_BOOL: &str = r#"
  hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
    [function{}(), total{}(), hook{}("BOOL.and"), smt-hook{}("and")]
"#;

/// The rewrite axiom `go() => doneI(1) requires condition`, labelled `go`.
fn go_requires(condition: &str) -> String {
    format!(
        r#"axiom{{}} \rewrites{{SortC{{}}}}(
            \and{{SortC{{}}}}(go{{}}(),
                \equals{{SortBool{{}}, SortC{{}}}}({condition}, \dv{{SortBool{{}}}}("true"))),
            doneI{{}}({})
        ) [label{{}}("go")]"#,
        int(1)
    )
}

/// The leaves of a strict run from `go()` of `go_requires(condition)`.
fn strict_from_go(condition: &str) -> Vec<Leaf> {
    let definition = definition(&format!("{AND_BOOL}\n{}", go_requires(condition)));
    leaves(&run(&definition, "go{}()", ReadingMode::Strict))
}

/// A rule whose `requires` is false whatever an open point it reads gives does not depend on
/// the point: `B andBool false` and `false andBool B` are `false` where `B` has a value and
/// `\bottom` where it has none, so no instance satisfies the condition under any reading of
/// int-pow-negative at `2 ^Int -1` (kk:t202-int-pow-negative), which `B` reads. A strict run
/// does not stop at the step: the rule is refuted, and `go()` is a leaf of no open point. The
/// contrast is the same rule with `true` for `false`, whose condition is `B`: it stops with
/// open(int-pow-negative), naming the rule.
/// (Moved: the refuted rule stopped with open(int-pow-negative).)
#[test]
fn a_requires_false_in_every_reading_of_a_point_it_reads_does_not_stop() {
    let reader = format!("eqInt{{}}(pow{{}}({}, {}), {})", int(2), int(-1), int(0));
    let (f, t) = (r#"\dv{SortBool{}}("false")"#, r#"\dv{SortBool{}}("true")"#);
    let start = |condition: &str| {
        let definition = definition(&format!("{AND_BOOL}\n{}", go_requires(condition)));
        format!("{:?}", internal_term(&definition, "go{}()"))
    };
    for condition in [
        format!("andBool{{}}({reader}, {f})"),
        format!("andBool{{}}({f}, {reader})"),
    ] {
        assert_eq!(
            strict_from_go(&condition),
            vec![(start(&condition), vec![], None)],
            "{condition}"
        );
    }
    let contrast = format!("andBool{{}}({reader}, {t})");
    assert_eq!(
        strict_from_go(&contrast),
        vec![(
            start(&contrast),
            vec![],
            Some(OpenPoints::from(OpenPoint::INT_POW_NEGATIVE))
        )],
        "{contrast}"
    );
}

/// A rule whose work met an open point on a route that reads it as undecided, here the
/// definedness of the operand `2 ^Int -1` a decided `ite` discards (int-pow-negative,
/// kk:t202-int-pow-negative: whether the power has a value there is the point), and whose
/// `requires` is false all the same, is refuted under every reading: a strict run does not stop
/// at the step. The contrast is the same rule whose `requires` is the operand's definedness
/// alone (`ite` is strict in its operands), which stops with open(int-pow-negative).
/// (Moved: the refuted rule stopped with open(int-pow-negative).)
#[test]
fn a_rule_refuted_past_a_stop_read_as_undecided_does_not_stop() {
    let discarded = format!(
        "eqInt{{}}(ite{{}}(\\dv{{SortBool{{}}}}(\"true\"), {}, pow{{}}({}, {})), {})",
        int(1),
        int(2),
        int(-1),
        int(1)
    );
    let (f, t) = (r#"\dv{SortBool{}}("false")"#, r#"\dv{SortBool{}}("true")"#);
    let start = |condition: &str| {
        let definition = definition(&format!("{AND_BOOL}\n{}", go_requires(condition)));
        format!("{:?}", internal_term(&definition, "go{}()"))
    };
    let refuted = format!("andBool{{}}({discarded}, {f})");
    assert_eq!(
        strict_from_go(&refuted),
        vec![(start(&refuted), vec![], None)],
        "{refuted}"
    );
    let contrast = format!("andBool{{}}({discarded}, {t})");
    assert_eq!(
        strict_from_go(&contrast),
        vec![(
            start(&contrast),
            vec![],
            Some(OpenPoints::from(OpenPoint::INT_POW_NEGATIVE))
        )],
        "{contrast}"
    );
}

/// over-stop (accepted, named so that its open answer is visibly temporary): a function
/// equation whose condition is false in every reading of a point it reads (`B andBool false`,
/// `B` reading int-pow-negative at `2 ^Int -1`) still stops a strict run with
/// open(int-pow-negative) when the run evaluates the function, where the same condition as a
/// rewrite rule's `requires` does not stop (above). The cause is the point: the equation with
/// the condition `false` alone does not stop at it (the run stops only where `f(0)`, left
/// unevaluated, may have no value: rule-blocks-with-undefined-result).
#[test]
fn an_equation_condition_false_in_every_reading_still_stops_an_over_stop() {
    let reader = format!("eqInt{{}}(pow{{}}({}, {}), {})", int(2), int(-1), int(0));
    let points = |condition: &str| {
        let equation = format!(
            r#"axiom{{R}} \implies{{R}}(
                \and{{R}}(\equals{{SortBool{{}}, R}}({condition}, \dv{{SortBool{{}}}}("true")),
                    \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, VarX:SortInt{{}}), \top{{R}}())),
                \equals{{SortInt{{}}, R}}(f{{}}(X0:SortInt{{}}), \and{{SortInt{{}}}}({}, \top{{SortInt{{}}}}()))
            ) [label{{}}("f")]"#,
            int(1)
        );
        let definition = definition(&format!(
            "{AND_BOOL}\n{equation}\n{}",
            go("go{}()", "doneI", &format!("f{{}}({})", int(0)))
        ));
        strict_leaves(&execution(&definition, "go{}()", ReadingMode::Strict))
            .into_iter()
            .map(|(_, _, point)| point)
            .collect::<Vec<_>>()
    };
    let f = r#"\dv{SortBool{}}("false")"#;
    assert_eq!(
        points(&format!("andBool{{}}({reader}, {f})")),
        [Some(OpenPoints::from(OpenPoint::INT_POW_NEGATIVE))]
    );
    // With no equation that applies, `f(0)` of the partial `f` is opaque, defined or not, so
    // the rule may apply at `go()` with a right-hand side that has no value: the run stops
    // before the step at rule-blocks-with-undefined-result, which no condition of `f` reads,
    // and at no point of the condition.
    assert_eq!(
        points(f),
        [Some(OpenPoints::from(
            OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
        ))],
        "the condition false alone stops at no point of its own"
    );
}

/// `^Int` and `==Int` with the `smt-hook`s `domains.md` gives them, beside the prelude's `pow`
/// and `eqInt`, which have none: a solver reads `spow(A, B)` as the SMT power, and its domain,
/// which no ceil equation states, as an opaque atom.
const SMT_POWER: &str = r#"
  hooked-symbol spow{}(SortInt{}, SortInt{}) : SortInt{}
    [function{}(), hook{}("INT.pow"), smt-hook{}("^")]
  hooked-symbol seqInt{}(SortInt{}, SortInt{}) : SortBool{}
    [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]
"#;

/// The rewrite axiom `go() => doneI(1) requires predicate`, `predicate` a KORE predicate of sort
/// `SortC`, labelled `go`.
fn go_requires_predicate(predicate: &str) -> String {
    format!(
        r#"axiom{{}} \rewrites{{SortC{{}}}}(
            \and{{SortC{{}}}}(go{{}}(), {predicate}),
            doneI{{}}({})
        ) [label{{}}("go")]"#,
        int(1)
    )
}

/// The leaves of a strict run from `go()` of `go_requires_predicate(predicate)` beside `axioms`,
/// each with whether it is stuck (no rule rewrites it: the rule was refuted), with no solver
/// and (with the `z3` feature) with Z3, and the leaves of the two equal.
fn strict_from_go_predicate(axioms: &str, predicate: &str) -> Vec<(Leaf, bool)> {
    let definition = definition(&format!(
        "{AND_BOOL}\n{SMT_POWER}\n{axioms}\n{}",
        go_requires_predicate(predicate)
    ));
    let strict = |solver: &dyn k_rust_backend::smt::SmtSolver| {
        let result = k_rust_backend::rewrite::execute_with_solver(
            &definition,
            Pattern {
                term: internal_term(&definition, "go{}()"),
                constraints: Vec::new(),
            },
            ExecutionOptions {
                reading_mode: ReadingMode::Strict,
                ..ExecutionOptions::default()
            },
            solver,
        );
        let stuck = result
            .leaves
            .iter()
            .map(|leaf| leaf.halt_reason == HaltReason::Stuck);
        (
            leaves(&result).into_iter().zip(stuck).collect::<Vec<_>>(),
            result.leaves,
        )
    };
    let (without, detail) = strict(&k_rust_backend::smt::NoSolver);
    #[cfg(feature = "z3")]
    {
        let z3 = k_rust_backend::smt::Z3Solver::new(&definition).expect("the solver starts");
        let (with, z3_detail) = strict(&z3);
        assert_eq!(
            with, without,
            "{predicate}: Z3 {z3_detail:#?}\nno solver {detail:#?}"
        );
    }
    let _ = detail;
    without
}

/// A KORE `requires` is refuted past an open-point stop only where it is `\bottom` whatever the
/// stopped application gives, a value or none: work that takes no reading leaves the
/// application as written with its definedness unknown, assuming neither.
/// `\not(\ceil(2 ^Int -1))` is `\bottom` where the power has a value and `\top` where it has
/// none (int-pow-negative, kk:t202-int-pow-negative), so the reading-free re-read of the stopped
/// `requires` does not refute it: a strict run stops at the step with open(int-pow-negative),
/// with no solver, and with the same outcome under Z3 (the power's `smt-hook` is a total
/// operation; whether a query over it is posed is not checked here). So does the same `\ceil`
/// under k-rust's own ceil equation of `^Int`, whose condition is the policy's reading and is not
/// read there (the domain every reading gives, `-1 >=Int 0` or the opaque atom). The `\ceil` of `ite(true, 1, 2 ^Int -1)`, which `ite`'s strictness makes the
/// discarded operand's definedness, meets the point on a route that reads it as undecided: the
/// attempt ends undecided, not refuted, and stops there too. And `\not(\ceil(L[2]))` at a list
/// `L` of two items, whose domain is the length bound or the opaque atom past it
/// (list-off-range, kk:t356-list-off-range), stops with open(list-off-range).
/// The contrast is each condition beside `B andBool false` (`B` reading int-pow-negative),
/// `\bottom` in every reading: refuted, `go()` a stuck leaf of no point, as
/// `a_requires_false_in_every_reading_of_a_point_it_reads_does_not_stop` shows of that conjunct
/// alone.
#[test]
fn a_requires_not_ceil_of_a_stopped_application_stops_and_is_not_refuted() {
    let power = format!("spow{{}}({}, {})", int(2), int(-1));
    let not_ceil = |sort: &str, term: &str| {
        format!(r#"\not{{SortC{{}}}}(\ceil{{{sort}{{}}, SortC{{}}}}({term}))"#)
    };
    let discarded = format!(
        r#"ite{{}}(\dv{{SortBool{{}}}}("true"), {}, {power})"#,
        int(1)
    );
    let refuted_beside = |predicate: &str| {
        format!(
            r#"\and{{SortC{{}}}}({predicate}, \equals{{SortBool{{}}, SortC{{}}}}(andBool{{}}(seqInt{{}}({power}, {}), \dv{{SortBool{{}}}}("false")), \dv{{SortBool{{}}}}("true")))"#,
            int(0)
        )
    };
    let start = format!(
        "{:?}",
        internal_term(&definition(&format!("{AND_BOOL}\n{SMT_POWER}")), "go{}()")
    );
    let pow_with_equation = format!("pow{{}}({}, {})", int(2), int(-1));
    let ceil_equation = power_ceil_equation();
    let off_range = format!("get{{}}({}, {})", list(&[1, 2]), int(2));
    for (axioms, predicate, point) in [
        ("", not_ceil("SortInt", &power), OpenPoint::INT_POW_NEGATIVE),
        (
            ceil_equation.as_str(),
            not_ceil("SortInt", &pow_with_equation),
            OpenPoint::INT_POW_NEGATIVE,
        ),
        (
            "",
            not_ceil("SortInt", &discarded),
            OpenPoint::INT_POW_NEGATIVE,
        ),
        (
            "",
            not_ceil("SortKItem", &off_range),
            OpenPoint::LIST_OFF_RANGE,
        ),
    ] {
        assert_eq!(
            strict_from_go_predicate(axioms, &predicate),
            [(
                (start.clone(), vec![], Some(OpenPoints::from(point))),
                false
            )],
            "{predicate}"
        );
        let refuted = refuted_beside(&predicate);
        assert_eq!(
            strict_from_go_predicate(axioms, &refuted),
            [((start.clone(), vec![], None), true)],
            "{refuted}"
        );
    }
}

/// A `requires` that a solver reading the stopped application as a total function would refute
/// is not refuted: with `B` the `Bool` term `2 ^Int -1 ==Int 0`, `\not(B = true) /\ \not(B =
/// false)` is unsatisfiable where `B` has a value, but is `\top` where the power has none
/// (int-pow-negative, kk:t202-int-pow-negative), since `\bottom` equals neither. A strict run
/// stops at the step with open(int-pow-negative), with no solver, and with the same outcome
/// under Z3, whose translation states each equality with its operand's domain (whether a query
/// is posed is not checked here). The contrast is the same condition beside `B andBool false`,
/// `\bottom` in every reading: refuted, `go()` a stuck leaf of no point.
#[test]
fn a_requires_bool_neither_true_nor_false_of_a_stopped_application_stops() {
    let reader = format!("seqInt{{}}(spow{{}}({}, {}), {})", int(2), int(-1), int(0));
    let neither = format!(
        r#"\and{{SortC{{}}}}(\not{{SortC{{}}}}(\equals{{SortBool{{}}, SortC{{}}}}({reader}, \dv{{SortBool{{}}}}("true"))), \not{{SortC{{}}}}(\equals{{SortBool{{}}, SortC{{}}}}({reader}, \dv{{SortBool{{}}}}("false"))))"#
    );
    let refuted = format!(
        r#"\and{{SortC{{}}}}({neither}, \equals{{SortBool{{}}, SortC{{}}}}(andBool{{}}({reader}, \dv{{SortBool{{}}}}("false")), \dv{{SortBool{{}}}}("true")))"#
    );
    let start = format!(
        "{:?}",
        internal_term(&definition(&format!("{AND_BOOL}\n{SMT_POWER}")), "go{}()")
    );
    assert_eq!(
        strict_from_go_predicate("", &neither),
        [(
            (
                start.clone(),
                vec![],
                Some(OpenPoints::from(OpenPoint::INT_POW_NEGATIVE))
            ),
            false
        )],
        "{neither}"
    );
    assert_eq!(
        strict_from_go_predicate("", &refuted),
        [((start, vec![], None), true)],
        "{refuted}"
    );
}

/// The predicate `\ceil(application)` simplifies to over `SCALARS` and `MEMBER_ORDER`, without a
/// solver, knowing `\not(X = Y)` of the `Int` variables `X` and `Y` when `distinct`.
fn member_order_ceil(application: &str, distinct: bool) -> Predicate {
    let definition = definition(&format!("{SCALARS}\n{MEMBER_ORDER}"));
    let known = if distinct {
        vec![Predicate::Not(Arc::new(Predicate::Equals(
            internal_term(&definition, "X:SortInt{}"),
            internal_term(&definition, "Y:SortInt{}"),
        )))]
    } else {
        Vec::new()
    };
    crate::support::unstopped::simplify_predicate_with_solver(
        &definition,
        &Predicate::Ceil(internal_term(&definition, application)),
        &known,
        k_rust_backend::simplify::SimplificationOptions::default(),
        &k_rust_backend::smt::NoSolver,
    )
    .unwrap_or_else(|error| panic!("{application}: {error:?}"))
}

/// `choice` and `keys_list` over two stored items are defined wherever their collection is
/// (`hook_definedness`, symbolic members included): the definedness of
/// `choice(SetItem(X) SetItem(Y))` and of `keys_list(X |-> 0  Y |-> 0)` is exactly the
/// collection's own obligation, that `X` and `Y` differ, so it is neither `\top` nor `\bottom` on
/// its own; knowing `\not(X = Y)` it is `\top`.
#[test]
fn a_member_or_listing_of_two_symbolic_items_is_defined_where_its_collection_is() {
    let x = "inj{SortInt{}, SortKItem{}}(X:SortInt{})";
    let y = "inj{SortInt{}, SortKItem{}}(Y:SortInt{})";
    let set = format!("setConcat{{}}(setItem{{}}({x}), setItem{{}}({y}))");
    let map = format!(
        "mapConcat{{}}(mapItem{{}}({x}, {zero}), mapItem{{}}({y}, {zero}))",
        zero = item(0)
    );
    for (application, collection) in [
        (format!("setChoice{{}}({set})"), &set),
        (format!("keysList{{}}({map})"), &map),
    ] {
        let alone = member_order_ceil(&application, false);
        assert_ne!(alone, Predicate::True, "{application}");
        assert_ne!(alone, Predicate::False, "{application}");
        assert_eq!(
            alone,
            member_order_ceil(collection, false),
            "{application}: the collection's own obligation"
        );
        assert_eq!(
            member_order_ceil(&application, true),
            Predicate::True,
            "{application}: knowing X =/= Y"
        );
    }
}

/// The same definedness read by a step, with Z3: from `goXY(X, Y)`, the rule
/// `goXY(X, Y) => wrap(choice(SetItem(X) SetItem(Y)))` (and the same with `keys_list` of
/// `X |-> 0  Y |-> 0`) splits on the definedness of its result without a path condition (a
/// trivial leaf beside the successor, the step recording `applied-blocks` for the trivial part
/// `X = Y`, where a strict run stops), and under the path condition `X =/=Int Y` steps to its
/// one successor in both modes, with no reading: the condition entails the collection's
/// obligation, which is all the application's definedness asks.
#[cfg(feature = "z3")]
#[test]
fn a_member_or_listing_of_two_symbolic_items_is_defined_under_their_disequality() {
    let x = "inj{SortInt{}, SortKItem{}}(X:SortInt{})";
    let y = "inj{SortInt{}, SortKItem{}}(Y:SortInt{})";
    let set = format!("setConcat{{}}(setItem{{}}({x}), setItem{{}}({y}))");
    let map = format!(
        "mapConcat{{}}(mapItem{{}}({x}, {zero}), mapItem{{}}({y}, {zero}))",
        zero = item(0)
    );
    let start = "goXY{}(X:SortInt{}, Y:SortInt{})";
    for (wrap, application) in [
        ("doneK", format!("setChoice{{}}({set})")),
        ("doneL", format!("keysList{{}}({map})")),
    ] {
        let rule = go(start, wrap, &application);
        let definition = definition(&format!(
            r#"{SCALARS}
{MEMBER_ORDER}
  symbol goXY{{}}(SortInt{{}}, SortInt{{}}) : SortC{{}} [constructor{{}}()]
  hooked-symbol neInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.ne"), smt-hook{{}}("distinct")]
{rule}"#
        ));
        let successor = format!("{wrap}{{}}({application})");
        assert_decided_exactly(
            &definition,
            start,
            "neInt{}(X:SortInt{}, Y:SortInt{})",
            &successor,
        );
        let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("the solver starts");
        let free = |mode| {
            k_rust_backend::rewrite::execute_with_solver(
                &definition,
                Pattern {
                    term: internal_term(&definition, start),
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
        let mut halts = default
            .leaves
            .iter()
            .map(|leaf| match leaf.halt_reason {
                HaltReason::Trivial { .. } => "trivial",
                HaltReason::Stuck => "stuck",
                _ => "other",
            })
            .collect::<Vec<_>>();
        halts.sort_unstable();
        assert_eq!(
            halts,
            ["stuck", "trivial"],
            "{wrap}: {:#?}",
            summary(&default)
        );
        // At `X = Y` the rule applies with a right-hand side that has no value: under
        // `applied-blocks` that state has no successor and is not final, under
        // `undefined-rhs-does-not-block` it is final. The step so records `applied-blocks`, and
        // a strict run stops before it. The stuck end, which the step wrote, also records its
        // count, that leaf's alone (re-pinned, ruling a8).
        assert!(
            default.leaves.iter().all(|leaf| {
                let readings = leaf
                    .readings()
                    .iter()
                    .map(|reading| (reading.parameter, reading.reading))
                    .collect::<Vec<_>>();
                match leaf.halt_reason {
                    HaltReason::Stuck => readings == [END_COUNT, APPLIED_BLOCKS],
                    _ => readings == [APPLIED_BLOCKS],
                }
            }),
            "{wrap}: {:#?}",
            summary(&default)
        );
        assert_eq!(
            leaves(&free(ReadingMode::Strict)),
            [(
                format!("{:?}", internal_term(&definition, start)),
                vec![],
                Some(OpenPoints::from(
                    OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
                ))
            )],
            "{wrap}: strict"
        );
    }
}

/// The comparisons the Boolean facts below are stated with, beside `PRELUDE`'s `eqInt` and
/// `geInt`, and the start `goXY(X, Y)`.
const BOOL_FACTS: &str = r#"
  hooked-symbol neInt{}(SortInt{}, SortInt{}) : SortBool{}
    [function{}(), total{}(), hook{}("INT.ne"), smt-hook{}("distinct")]
  hooked-symbol notBool{}(SortBool{}) : SortBool{}
    [function{}(), total{}(), hook{}("BOOL.not")]
  symbol goXY{}(SortInt{}, SortInt{}) : SortC{} [constructor{}()]
"#;

/// `choice(SetItem(X) SetItem(Y))` and `keys_list(X |-> 0  Y |-> 0)`, each with its collection.
fn two_symbolic_items() -> [(String, String); 2] {
    let x = "inj{SortInt{}, SortKItem{}}(X:SortInt{})";
    let y = "inj{SortInt{}, SortKItem{}}(Y:SortInt{})";
    let set = format!("setConcat{{}}(setItem{{}}({x}), setItem{{}}({y}))");
    let map = format!(
        "mapConcat{{}}(mapItem{{}}({x}, {zero}), mapItem{{}}({y}, {zero}))",
        zero = item(0)
    );
    [
        (format!("setChoice{{}}({set})"), set),
        (format!("keysList{{}}({map})"), map),
    ]
}

/// The predicate `subject` simplifies to over `SCALARS`, `MEMBER_ORDER` and `BOOL_FACTS`,
/// without a solver, knowing the Boolean facts `facts`: `(t, true)` as the atom `t`, the form in
/// which a rule's `requires` or a path condition carries `t = true`, and `(t, false)` as
/// `\equals(t, false)`.
fn simplified_knowing(
    subject: impl Fn(&BackendDefinition) -> Predicate,
    facts: &[(&str, bool)],
) -> Predicate {
    let definition = definition(&format!("{SCALARS}\n{MEMBER_ORDER}\n{BOOL_FACTS}"));
    let known = facts
        .iter()
        .map(|&(fact, value)| {
            let fact = internal_term(&definition, fact);
            if value {
                Predicate::Term(fact)
            } else {
                Predicate::Equals(fact, Term::bool(false))
            }
        })
        .collect::<Vec<_>>();
    let subject = subject(&definition);
    crate::support::unstopped::simplify_predicate_with_solver(
        &definition,
        &subject,
        &known,
        k_rust_backend::simplify::SimplificationOptions::default(),
        &k_rust_backend::smt::NoSolver,
    )
    .unwrap_or_else(|error| panic!("{subject:?} knowing {facts:?}: {error:?}"))
}

fn ceil_of(source: &str) -> impl Fn(&BackendDefinition) -> Predicate + '_ {
    move |definition| Predicate::Ceil(internal_term(definition, source))
}

/// `X = Y` of the `Int` variables `X` and `Y`.
fn x_equals_y(definition: &BackendDefinition) -> Predicate {
    Predicate::Equals(
        internal_term(definition, "X:SortInt{}"),
        internal_term(definition, "Y:SortInt{}"),
    )
}

/// The definedness of `a_member_or_listing_of_two_symbolic_items_is_defined_where_its_collection_is`
/// knowing, without a solver, a Boolean fact that states `X` and `Y` differ, in the form a rule's
/// `requires` or a path condition carries it: `X =/=Int Y`, `(X ==Int Y) = false`, and
/// `notBool(X ==Int Y)`. `INT.ne` and `INT.eq` are total on `Int` and their values are the
/// integers' disequality and equality, and `BOOL.not` negates its operand's value, so each fact
/// states `\not(X = Y)`, which is all the collection's obligation asks: the definedness is
/// `\top`. Knowing `X ==Int Y` instead states `X = Y`, under which the collection repeats an item
/// and is undefined.
#[test]
fn a_member_or_listing_of_two_symbolic_items_is_defined_under_a_bool_fact_of_their_disequality() {
    let distinct = [
        ("neInt{}(X:SortInt{}, Y:SortInt{})", true),
        ("eqInt{}(X:SortInt{}, Y:SortInt{})", false),
        ("notBool{}(eqInt{}(X:SortInt{}, Y:SortInt{}))", true),
    ];
    for (application, collection) in two_symbolic_items() {
        assert_eq!(
            simplified_knowing(ceil_of(&application), &[]),
            simplified_knowing(
                |definition| Predicate::Not(Arc::new(x_equals_y(definition))),
                &[]
            ),
            "{application}: with no fact, the collection's own obligation"
        );
        for fact in distinct {
            for subject in [&application, &collection] {
                assert_eq!(
                    simplified_knowing(ceil_of(subject), &[fact]),
                    Predicate::True,
                    "{subject} knowing {fact:?}"
                );
            }
        }
        let equal = ("eqInt{}(X:SortInt{}, Y:SortInt{})", true);
        assert_eq!(
            simplified_knowing(ceil_of(&application), &[equal]),
            Predicate::False,
            "{application} knowing {equal:?}"
        );
    }
}

/// Negative controls for the Boolean facts of
/// `a_member_or_listing_of_two_symbolic_items_is_defined_under_a_bool_fact_of_their_disequality`.
///
/// `(X =/=Int Y) = false` states `X = Y`, not `\not(X = Y)`: knowing it, `X = Y` is `\top` and
/// `\not(X = Y)` is `\bottom`, and the definedness of `choice` or `keys_list` over `X` and `Y` is
/// `\bottom`, since the collection repeats an item. `X >=Int Y` states no (dis)equality of `X`
/// and `Y` (`INT.ge` is no equality comparison): knowing it, the definedness is exactly the
/// collection's own obligation `\not(X = Y)`, as with no fact.
#[test]
fn a_bool_fact_that_states_no_disequality_leaves_the_obligation_of_two_symbolic_items() {
    let not_distinct = ("neInt{}(X:SortInt{}, Y:SortInt{})", false);
    assert_eq!(
        simplified_knowing(x_equals_y, &[not_distinct]),
        Predicate::True
    );
    assert_eq!(
        simplified_knowing(
            |definition| Predicate::Not(Arc::new(x_equals_y(definition))),
            &[not_distinct]
        ),
        Predicate::False
    );
    let unrelated = ("geInt{}(X:SortInt{}, Y:SortInt{})", true);
    let obligation = simplified_knowing(
        |definition| Predicate::Not(Arc::new(x_equals_y(definition))),
        &[],
    );
    assert!(
        matches!(&obligation, Predicate::Not(inner) if matches!(**inner, Predicate::Equals(..))),
        "{obligation:?}"
    );
    for (application, _) in two_symbolic_items() {
        assert_eq!(
            simplified_knowing(ceil_of(&application), &[not_distinct]),
            Predicate::False,
            "{application} knowing {not_distinct:?}"
        );
        assert_eq!(
            simplified_knowing(ceil_of(&application), &[unrelated]),
            obligation,
            "{application} knowing {unrelated:?}: the collection's own obligation"
        );
    }
}

/// A Boolean fact states its (dis)equality whichever order it writes the operands in: `X` and
/// `Y` differ exactly when `Y` and `X` do, so knowing `Y =/=Int X`, `(Y ==Int X) = false` or
/// `notBool(Y ==Int X)`, the definedness of `choice` or `keys_list` over `X` and `Y`, whose
/// obligation is `\not(X = Y)`, is `\top`, and so is `\not(X = Y)` itself, without a solver.
///
/// The control: knowing `Y =/=Int Z`, which states nothing of `X`, `\not(X = Y)` and the
/// definedness stay exactly as they are with no fact, while `\not(Y = Z)` and its converse
/// `\not(Z = Y)` are `\top`: the fact is read, and what is left is so because its operands are
/// not `X` and `Y`.
#[test]
fn a_bool_fact_of_a_disequality_is_read_in_either_operand_order() {
    let distinct =
        |definition: &BackendDefinition| Predicate::Not(Arc::new(x_equals_y(definition)));
    let reversed = [
        ("neInt{}(Y:SortInt{}, X:SortInt{})", true),
        ("eqInt{}(Y:SortInt{}, X:SortInt{})", false),
        ("notBool{}(eqInt{}(Y:SortInt{}, X:SortInt{}))", true),
    ];
    for fact in reversed {
        assert_eq!(
            simplified_knowing(distinct, &[fact]),
            Predicate::True,
            "\\not(X = Y) knowing {fact:?}"
        );
        for (application, collection) in two_symbolic_items() {
            for subject in [&application, &collection] {
                assert_eq!(
                    simplified_knowing(ceil_of(subject), &[fact]),
                    Predicate::True,
                    "{subject} knowing {fact:?}"
                );
            }
        }
    }

    let elsewhere = ("neInt{}(Y:SortInt{}, Z:SortInt{})", true);
    for (left, right) in [("Y", "Z"), ("Z", "Y")] {
        assert_eq!(
            simplified_knowing(
                |definition| Predicate::Not(Arc::new(Predicate::Equals(
                    internal_term(definition, &format!("{left}:SortInt{{}}")),
                    internal_term(definition, &format!("{right}:SortInt{{}}")),
                ))),
                &[elsewhere]
            ),
            Predicate::True,
            "\\not({left} = {right}) knowing {elsewhere:?}"
        );
    }
    let residue = simplified_knowing(distinct, &[elsewhere]);
    assert_eq!(
        residue,
        simplified_knowing(distinct, &[]),
        "\\not(X = Y) knowing {elsewhere:?}: as with no fact"
    );
    assert!(
        matches!(&residue, Predicate::Not(inner) if matches!(**inner, Predicate::Equals(..))),
        "{residue:?}"
    );
    for (application, _) in two_symbolic_items() {
        assert_eq!(
            simplified_knowing(ceil_of(&application), &[elsewhere]),
            simplified_knowing(ceil_of(&application), &[]),
            "{application} knowing {elsewhere:?}: the collection's own obligation"
        );
    }
}

/// The step of `a_member_or_listing_of_two_symbolic_items_is_defined_under_their_disequality`,
/// without a solver: under the path condition `X =/=Int Y`, or `notBool(X ==Int Y)`, the rule
/// steps to its one successor in both modes, with no trivial leaf and no reading, and with no
/// path condition the instances where the items are equal are left undecided beside the
/// successor: without a solver nothing shows that they exist, so their leaf ends `Indeterminate`
/// for the missing solver, never a trivial leaf. Nothing refutes them either, so that step
/// records `applied-blocks` and a strict run stops before it. The run simplifies the start's
/// constraints before the step, which states the fact as `\not(X = Y)` there, so the step reads
/// the disequality the fact states whichever way it is written.
#[test]
fn a_member_or_listing_of_two_symbolic_items_steps_under_their_disequality_without_a_solver() {
    let start = "goXY{}(X:SortInt{}, Y:SortInt{})";
    let solver = k_rust_backend::smt::NoSolver;
    for ((application, _), wrap) in two_symbolic_items().into_iter().zip(["doneK", "doneL"]) {
        let definition = definition(&format!(
            "{SCALARS}\n{MEMBER_ORDER}\n{BOOL_FACTS}\n{}",
            go(start, wrap, &application)
        ));
        let successor = internal_term(&definition, &format!("{wrap}{{}}({application})"));
        for mode in MODES {
            for condition in [
                "neInt{}(X:SortInt{}, Y:SortInt{})",
                "notBool{}(eqInt{}(X:SortInt{}, Y:SortInt{}))",
            ] {
                let result = run_under(&definition, start, condition, mode, &solver);
                let [leaf] = result.leaves.as_slice() else {
                    panic!(
                        "{wrap} {condition} {mode:?}: one leaf: {:#?}",
                        summary(&result)
                    );
                };
                assert_eq!(leaf.pattern.term, successor, "{wrap} {condition} {mode:?}");
                // The end the step wrote asks its count: recorded in default mode, a strict
                // run's stop at the end (re-pinned, ruling a8).
                let readings = leaf
                    .readings()
                    .iter()
                    .map(|reading| (reading.parameter, reading.reading))
                    .collect::<Vec<_>>();
                let ended = match mode {
                    ReadingMode::Default => {
                        matches!(leaf.halt_reason, HaltReason::Stuck) && readings == [END_COUNT]
                    }
                    ReadingMode::Strict => {
                        stopped_at_count(&leaf.halt_reason) && readings.is_empty()
                    }
                };
                assert!(
                    ended,
                    "{wrap} {condition} {mode:?}: {:#?}",
                    summary(&result)
                );
            }
        }
        let free = |mode| {
            k_rust_backend::rewrite::execute_with_solver(
                &definition,
                Pattern {
                    term: internal_term(&definition, start),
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
        let mut halts = default
            .leaves
            .iter()
            .map(|leaf| match &leaf.halt_reason {
                HaltReason::Trivial { .. } => "trivial",
                HaltReason::Stuck => "stuck",
                HaltReason::Indeterminate(IndeterminateReason::Smt {
                    error: k_rust_backend::smt::SmtError::Unavailable,
                    ..
                }) => "undecided without a solver",
                _ => "other",
            })
            .collect::<Vec<_>>();
        halts.sort_unstable();
        assert_eq!(
            halts,
            ["stuck", "undecided without a solver"],
            "{wrap}: {:#?}",
            summary(&default)
        );
        // Nothing refutes `X = Y`, where the rule applies with a right-hand side that has no
        // value: the step records `applied-blocks`, and a strict run stops before it. The stuck
        // end, which the step wrote, also records its count, that leaf's alone; the undecided
        // part, which stays at the start and claims no end, asks none (re-pinned, ruling a8).
        assert!(
            default.leaves.iter().all(|leaf| {
                let readings = leaf
                    .readings()
                    .iter()
                    .map(|reading| (reading.parameter, reading.reading))
                    .collect::<Vec<_>>();
                match leaf.halt_reason {
                    HaltReason::Stuck => readings == [END_COUNT, APPLIED_BLOCKS],
                    _ => readings == [APPLIED_BLOCKS],
                }
            }),
            "{wrap}: {:#?}",
            summary(&default)
        );
        assert_eq!(
            leaves(&free(ReadingMode::Strict)),
            [(
                format!("{:?}", internal_term(&definition, start)),
                vec![],
                Some(OpenPoints::from(
                    OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
                ))
            )],
            "{wrap}: strict"
        );
    }
}

/// At one item the member `choice` gives is determined, in both modes; no point is met.
#[test]
fn a_choice_of_one_item_is_determined() {
    for single in [
        format!("setChoice{{}}({})", set_of(&[2])),
        format!("mapChoice{{}}({})", map_of(&[2])),
    ] {
        let one = self::definition(&format!("{SCALARS}\n{}", go("go{}()", "doneK", &single)));
        // The end `go` wrote asks only its count (re-pinned, ruling a8).
        for mode in MODES {
            assert_eq!(
                leaves(&run(&one, "go{}()", mode)),
                [ended_at(
                    format!(
                        "{:?}",
                        internal_term(&one, &format!("doneK{{}}({})", item(2)))
                    ),
                    mode,
                    &[]
                )],
                "{single} {mode:?}"
            );
        }
    }
}

/// kk:t442-float-nonpositive-format-field's instances: `roundFloat(1.0, 0, 11)`,
/// `Int2Float(1, 53, 0)`, `maxValueFloat(-1, 11)`, `minValueFloat(53, -1)` and a negative
/// exponent width, each the open point float-format-nonpositive-field, whose default `no-value` a
/// default-mode run takes; a strict run stops there.
#[test]
fn a_float_format_field_that_is_not_positive_is_the_point_float_format_nonpositive_field() {
    let point = OpenPoint::FLOAT_FORMAT_NONPOSITIVE_FIELD;
    let one = r#"\dv{SortFloat{}}("1.0")"#;
    for application in [
        format!("roundFloat{{}}({one}, {}, {})", int(0), int(11)),
        format!("roundFloat{{}}({one}, {}, {})", int(53), int(-1)),
        format!("int2Float{{}}({}, {}, {})", int(1), int(53), int(0)),
        format!("maxValueFloat{{}}({}, {})", int(-1), int(11)),
        format!("minValueFloat{{}}({}, {})", int(53), int(-1)),
    ] {
        assert_reads_beside(
            SCALARS,
            "doneF",
            &application,
            point,
            "no-value",
            Pick::NoValue,
        );
    }
}

/// `minValueFloat(1, 1)`, the smallest positive finite value of `p1x1`, whose finite data are
/// its two zeros (kk:t525-float-bounds-no-positive-datum): the open point
/// float-min-value-off-domain, whose readings t525 (4) says under (3)'s `ieee-encoding` of row
/// float-thin-format-finite-data (a8's ruling, 2026-12-03): a default-mode run takes and
/// records both defaults, leaving the application no value; a strict run stops at the thin row
/// first. Re-pinned (cause: that ruling): float-min-value-off-domain alone was read.
#[test]
fn min_value_float_at_p1x1_is_the_point_float_min_value_off_domain() {
    assert_reads_with_beside(
        SCALARS,
        "doneF",
        &format!("minValueFloat{{}}({}, {})", int(1), int(1)),
        OpenPoint::FLOAT_THIN_FORMAT_FINITE_DATA,
        vec![
            ("float-thin-format-finite-data", "ieee-encoding"),
            ("float-min-value-off-domain", "no-value"),
        ],
        Pick::NoValue,
    );
}

/// `maxValueFloat(1, 1)` is a zero of `p1x1`, the value 0, the datum unnamed
/// (kk:t525-float-bounds-no-positive-datum (5)), under (3)'s reading `ieee-encoding` of row
/// float-thin-format-finite-data, under whose `rest` the value is unstated ((7)): a default-mode
/// run records the row, takes the step and leaves the application as the end's datum; a strict
/// run stops at the row. Re-pinned (cause: (5) holds only under that reading): it took the step
/// in both modes, reading nothing.
#[test]
fn max_value_float_at_p1x1_reads_float_thin_format_finite_data() {
    let application = format!("maxValueFloat{{}}({}, {})", int(1), int(1));
    assert_reads_beside(
        SCALARS,
        "doneF",
        &application,
        OpenPoint::FLOAT_THIN_FORMAT_FINITE_DATA,
        "ieee-encoding",
        Pick::Value(application.clone()),
    );
}

/// A strict run's stop at float-thin-format-finite-data names the application, not an argument
/// holding it: the row states which finite data `p1x1` has, so what rests on it is the value of
/// `maxValueFloat(1, 1)` and of `minValueFloat(1, 1)` (kk:t525-float-bounds-no-positive-datum (3),
/// (5)), as the other float rows speak of the application's value. Neither argument, the Int 1,
/// is at the point. The run starts at `doneF(application)`, so the stop is the simplification's,
/// which names a term (a rule's step names its rule instead).
#[test]
fn a_stop_at_float_thin_format_finite_data_names_the_application() {
    let definition = definition(SCALARS);
    for symbol in ["maxValueFloat", "minValueFloat"] {
        let application = format!("{symbol}{{}}({}, {})", int(1), int(1));
        let result = run(
            &definition,
            &format!("doneF{{}}({application})"),
            ReadingMode::Strict,
        );
        let [leaf] = result.leaves.as_slice() else {
            panic!("{symbol}: {:#?}", result.leaves);
        };
        let expected = internal_term(&definition, &application);
        assert!(
            matches!(
                &leaf.halt_reason,
                HaltReason::Simplification(SimplificationError::OpenPoint { points, term })
                    if *points == OpenPoint::FLOAT_THIN_FORMAT_FINITE_DATA && *term == expected
            ),
            "{symbol}: {:#?}",
            leaf.halt_reason
        );
    }
}

/// `BYTES.lengthMInt` and `LIST.sizeMInt` at `MInt{SortFoo}`, a sort naming no width, declared
/// `function{}()` and `functional{}()` and not `total{}()`, so that whether each application has
/// a value rests on `functional{}()` alone.
const LENGTH_AT_NO_WIDTH: &str = r#"
  sort SortFoo{} []
  hooked-symbol lengthMIntFoo{}(SortBytes{}) : SortMInt{SortFoo{}}
    [function{}(), functional{}(), hook{}("BYTES.lengthMInt")]
  hooked-symbol sizeMIntFoo{}(SortList{}) : SortMInt{SortFoo{}}
    [function{}(), functional{}(), hook{}("LIST.sizeMInt")]
  symbol doneMFoo{}(SortMInt{SortFoo{}}) : SortC{} [constructor{}()]
"#;

/// A strict run's stop at functional-attribute-meaning raised inside an evaluator names the
/// application, not the argument holding it: kk:t397-functional-attribute-alone's
/// `functional-axiom` states that the application has one value, so what rests on the point is
/// the value of `lengthMIntFoo("abc")` and of `sizeMIntFoo(ListItem(1) ListItem(2) ListItem(3))`,
/// whose existence at a sort naming no width rests on that declaration alone. Neither argument,
/// a `Bytes` or a `List` value, is at the point. The run starts at `doneMFoo(application)`, so
/// the stop is the simplification's, which names a term.
#[test]
fn a_stop_at_functional_attribute_meaning_in_an_evaluator_names_the_application() {
    let definition = definition(&format!("{SCALARS}\n{LENGTH_AT_NO_WIDTH}"));
    for (symbol, application) in [
        (
            "lengthMIntFoo",
            format!("lengthMIntFoo{{}}({})", bytes("abc")),
        ),
        (
            "sizeMIntFoo",
            format!("sizeMIntFoo{{}}({})", list(&[1, 2, 3])),
        ),
    ] {
        let result = run(
            &definition,
            &format!("doneMFoo{{}}({application})"),
            ReadingMode::Strict,
        );
        let [leaf] = result.leaves.as_slice() else {
            panic!("{application}: {:#?}", result.leaves);
        };
        let expected = internal_term(&definition, &application);
        assert!(
            matches!(
                &leaf.halt_reason,
                HaltReason::Simplification(SimplificationError::OpenPoint { points, term })
                    if *points == OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING && *term == expected
            ),
            "{application}: {:#?}",
            leaf.halt_reason
        );
        // The stop names the symbol whose `functional{}()` was read: the named term's head is
        // `symbol`, declared with that attribute and no written one value, so its application
        // owes definedness that only the reading would discharge.
        assert!(
            matches!(
                &leaf.halt_reason,
                HaltReason::Simplification(SimplificationError::OpenPoint { term, .. })
                    if matches!(
                        term.kind(),
                        TermKind::Application { symbol: head, .. }
                            if &*head.name == symbol && head.attributes.owes_definedness()
                    )
            ),
            "{symbol}: {:#?}",
            leaf.halt_reason
        );
    }
}

/// `minValueFloat` and `maxValueFloat` at positive fields off that point, in both modes and
/// taking no reading: binary32 and binary64 step (`minValueFloat` to the least subnormal, the
/// smallest positive finite value); `minValueFloat(113, 15)`, which has a value the backend does
/// not compute, is the refusal naming no row.
#[test]
fn float_bounds_off_the_point_name_no_row() {
    let refusal = |symbol: &str, precision: i64, exponent_bits: i64| {
        let definition = definition(&format!(
            "{SCALARS}\n{}",
            go(
                "go{}()",
                "doneF",
                &format!("{symbol}{{}}({}, {})", int(precision), int(exponent_bits))
            )
        ));
        MODES.map(|mode| {
            let result = run(&definition, "go{}()", mode);
            let [leaf] = result.leaves.as_slice() else {
                panic!("{symbol} {mode:?}: {:#?}", result.leaves);
            };
            // A step taken ends at `doneF(..)`, which it wrote: that end asks its count,
            // recorded in default mode, a strict run's stop at the end; a refusal before the
            // step reads nothing (re-pinned, ruling a8).
            let readings = leaf
                .readings()
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>();
            match (leaf.depth, mode) {
                (1, ReadingMode::Default) => {
                    assert_eq!(readings, [END_COUNT], "{symbol} {mode:?}");
                }
                (1, ReadingMode::Strict) => {
                    assert!(readings.is_empty(), "{symbol} {mode:?}");
                    assert!(stopped_at_count(&leaf.halt_reason), "{symbol} {mode:?}");
                }
                _ => assert!(readings.is_empty(), "{symbol} {mode:?}"),
            }
            let detail = match &leaf.halt_reason {
                HaltReason::Simplification(SimplificationError::UnsupportedHook {
                    reason: UnsupportedHookReason::ArgumentOutOfRange { detail },
                    ..
                }) => Some(detail.clone()),
                HaltReason::Simplification(error) => {
                    panic!("{symbol} {mode:?}: another error: {error}")
                }
                _ => None,
            };
            (leaf.depth, detail)
        })
    };
    for symbol in ["minValueFloat", "maxValueFloat"] {
        for [precision, exponent_bits] in [[24, 8], [53, 11], [11, 5]] {
            for outcome in refusal(symbol, precision, exponent_bits) {
                assert_eq!(outcome, (1, None), "{symbol}({precision}, {exponent_bits})");
            }
        }
    }
    // A format with a field of 1 other than p1x1 is refused, naming no row.
    for (symbol, precision, exponent_bits, format) in [("minValueFloat", 24, 1, "p24x1")] {
        for (depth, detail) in refusal(symbol, precision, exponent_bits) {
            let detail = detail.expect("refused");
            assert_eq!(depth, 0, "{detail}");
            assert!(!detail.contains("float-min-value-off-domain"), "{detail}");
            assert!(detail.contains(format), "{detail}");
        }
    }
}

/// The `FLOAT` hooks of kk:t143-float-special-operands' points (`SCALARS` has `doneF`).
const SPECIAL_OPERANDS: &str = r#"
  hooked-symbol absFloat{}(SortFloat{}) : SortFloat{} [function{}(), total{}(), hook{}("FLOAT.abs")]
  hooked-symbol negFloat{}(SortFloat{}) : SortFloat{} [function{}(), total{}(), hook{}("FLOAT.neg")]
  hooked-symbol floorFloat{}(SortFloat{}) : SortFloat{} [function{}(), total{}(), hook{}("FLOAT.floor")]
  hooked-symbol divFloat{}(SortFloat{}, SortFloat{}) : SortFloat{} [function{}(), hook{}("FLOAT.div")]
  hooked-symbol subFloat{}(SortFloat{}, SortFloat{}) : SortFloat{} [function{}(), hook{}("FLOAT.sub")]
  hooked-symbol addFloat{}(SortFloat{}, SortFloat{}) : SortFloat{} [function{}(), hook{}("FLOAT.add")]
"#;

fn float(text: &str) -> String {
    format!(r#"\dv{{SortFloat{{}}}}("{text}")"#)
}

/// `rest` names no value: a consumer may take a recorded `rest` at a row decided `rest` as the
/// registry's answer only because the run that records it neither computes a value nor takes
/// `\bottom` there. So at every site where krust picks its own value, a default-mode run
/// records the pick by its own name, never as `rest`, and every leaf of either mode (default,
/// strict) that records `rest` at one of these rows still holds the hooked application, in its
/// term or in its constraints (the definedness split of a partial one). The row decided `rest`
/// where krust picks its own value is float-to-int-non-finite (`unspecified`).
///
/// Moved: rangemap-choice-which-key (`least-first`) is no pick row: a default-mode run takes its
/// `rest` as the decided default it is and keeps `choice(M)` unevaluated, which this test checks
/// at every leaf of either mode there (cause: a8's ruling of 2026-12-04, T716REST: the least key
/// is a value models of `rest` falsify). This run is no `EvaluationMode::Execution`, where the
/// application is withheld before the row is read (class `item`), so it records no `rest`;
/// `range_map_choice_reads_its_rows` pins the execution's record.
///
/// Moved: float-nan-sign-after-negation (`sign-kept`, `--Float` of a NaN) left the sites: a
/// default-mode run records its `rest` and keeps the application, a NaN no sentence names
/// (cause: a8's ruling of 2026-12-01; `nan_sign.rs`).
///
/// Moved: the sites were also those of find-negative-index, rfind-below-zero,
/// search-at-length, count-empty-needle, replace-empty-needle, kk:t712's former row and
/// replaceat-empty-off-range, rows decided `rest` with krust's pick; none gives `rest` now, so
/// none is a site of this test (cause: KCore's rel51, which drops find-negative-index and makes
/// krust's value each other row's default, and KCore's rel44a, which decides
/// replaceat-empty-off-range `description`). Moved: string-count-overlapping-occurrences left
/// the sites, its pick `left-to-right` now the row's default (cause: KCore's rel64).
#[test]
fn a_leaf_that_records_rest_at_a_krust_pick_row_keeps_the_application_unevaluated() {
    const LOCAL: &str = r#"
  hooked-symbol totalFloat2Int{}(SortFloat{}) : SortInt{}
    [function{}(), total{}(), hook{}("FLOAT.float2int")]
"#;
    const ROWS: [&str; 2] = ["float-to-int-non-finite", "rangemap-choice-which-key"];
    // Each site's `picks`: whether a default-mode run takes krust's own pick there.
    let sites = [
        (
            "doneI",
            "totalFloat2Int",
            format!("totalFloat2Int{{}}({})", float("NaN")),
            LOCAL,
            true,
        ),
        (
            "doneK",
            "rangeChoice",
            format!("rangeChoice{{}}({})", range_element(0, 2, 1)),
            "",
            false,
        ),
    ];
    for (wrap, hooked, application, declarations, picks) in sites {
        let definition = definition(&format!(
            "{SCALARS}\n{declarations}\n{}",
            go("go{}()", wrap, &application)
        ));
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let result = run(&definition, "go{}()", mode);
            assert!(!result.leaves.is_empty(), "{application} {mode:?}");
            for leaf in &result.leaves {
                let rest = leaf
                    .readings()
                    .iter()
                    .filter(|reading| {
                        ROWS.contains(&reading.parameter) && reading.reading == "rest"
                    })
                    .count();
                if mode == ReadingMode::Default && picks {
                    assert_eq!(
                        rest, 0,
                        "{application}: a default-mode pick recorded as rest"
                    );
                }
                // At a row with no pick no leaf of either mode computes a value: the
                // application stays, whether or not this run records `rest` there.
                if rest == 0 && picks {
                    continue;
                }
                let mut holds = false;
                let mut visit = |term: &Term| {
                    term.visit_symbols(&mut |symbol| holds |= symbol.name.as_ref() == hooked)
                };
                visit(&leaf.pattern.term);
                for constraint in &leaf.pattern.constraints {
                    constraint.visit_terms(&mut visit);
                }
                assert!(
                    holds,
                    "{application} {mode:?}: rest recorded or no pick, the application gone: \
                     {leaf:#?}"
                );
            }
        }
    }
}

/// kk:t143-float-special-operands' point float2int-non-finite: `Float2Int` of NaN or an
/// infinity, decided `rest`, at a `totalFloat2Int` declared `total` as `domains.md` declares
/// `Float2Int`. The step applies, the declaration giving its definedness; a default-mode run
/// leaves the application unevaluated, krust's answer there (an integer no reading names), and
/// records it as krust's pick `unspecified`; a strict run stops at the point when it simplifies
/// the step's result. Moved: neither run recorded a reading or stopped (cause: the leaf was
/// returned directly, not through the open-point route).
#[test]
fn float_to_int_of_a_non_finite_operand_is_krusts_pick_unspecified() {
    const FLOAT_TO_INT: &str = r#"
  hooked-symbol totalFloat2Int{}(SortFloat{}) : SortInt{}
    [function{}(), total{}(), hook{}("FLOAT.float2int")]
"#;
    let point = OpenPoint::FLOAT_TO_INT_NON_FINITE;
    for operand in ["NaN", "-Infinity", "Infinityf"] {
        let application = format!("totalFloat2Int{{}}({})", float(operand));
        let definition = definition(&format!(
            "{SCALARS}\n{FLOAT_TO_INT}\n{}",
            go("go{}()", "doneI", &application)
        ));
        let successor = format!(
            "{:?}",
            internal_term(&definition, &format!("doneI{{}}({application})"))
        );
        for mode in MODES {
            // The end `go` wrote also records its count in default mode (re-pinned, ruling
            // a8); a strict run stops at the hook's own point first.
            let (readings, stop) = if mode == ReadingMode::Strict {
                (vec![], Some(OpenPoints::from(point)))
            } else {
                (
                    vec![END_COUNT, ("float-to-int-non-finite", "unspecified")],
                    None,
                )
            };
            assert_eq!(
                strict_leaves(&run(&definition, "go{}()", mode)),
                [(successor.clone(), readings, stop)],
                "{application} {mode:?}"
            );
        }
    }
}

/// The `FLOAT` hooks at operands where no sentence of K's text and no decided row states a
/// value (a NaN), each declared once `total` and once a function alone.
const DECLARATION_READINGS: &str = r#"
  hooked-symbol totalFloor{}(SortFloat{}) : SortFloat{} [function{}(), total{}(), hook{}("FLOAT.floor")]
  hooked-symbol partialFloor{}(SortFloat{}) : SortFloat{} [function{}(), hook{}("FLOAT.floor")]
  hooked-symbol totalExp{}(SortFloat{}) : SortFloat{} [function{}(), total{}(), hook{}("FLOAT.exp")]
  hooked-symbol partialExp{}(SortFloat{}) : SortFloat{} [function{}(), hook{}("FLOAT.exp")]
  hooked-symbol partialLog{}(SortFloat{}) : SortFloat{} [function{}(), hook{}("FLOAT.log")]
  hooked-symbol partialRound{}(SortFloat{}, SortInt{}, SortInt{}) : SortFloat{} [function{}(), hook{}("FLOAT.round")]
  hooked-symbol partialRoot{}(SortFloat{}, SortInt{}) : SortFloat{} [function{}(), hook{}("FLOAT.root")]
  hooked-symbol partialMax{}(SortFloat{}, SortFloat{}) : SortFloat{} [function{}(), hook{}("FLOAT.max")]
  hooked-symbol totalMin{}(SortFloat{}, SortFloat{}) : SortFloat{} [function{}(), total{}(), hook{}("FLOAT.min")]
  hooked-symbol partialAtan2{}(SortFloat{}, SortFloat{}) : SortFloat{} [function{}(), hook{}("FLOAT.atan2")]
  hooked-symbol totalAtan2{}(SortFloat{}, SortFloat{}) : SortFloat{} [function{}(), total{}(), hook{}("FLOAT.atan2")]
"#;

/// A `FLOAT` hook at an operand no sentence and no decided row reaches takes the declaration
/// reading (`builtin::declaration_reading`). Declared `total`, the application is one Float no
/// sentence names (kk:t296-total-silent-hook): left unevaluated, the step taken, no reading of
/// the hook recorded and no stop at it, in both modes; the end `doneF(..)` the rule wrote owes
/// its count there ([`ended_at`], T400-END), as every end below that the step reaches does.
/// Declared a function alone, the hook is described there (its sentence names an operation of
/// numbers) and silent at the argument, with no entry giving a reading: withheld, nothing of the
/// hook read or recorded, no stop of its own, its definedness unknown, so a default-mode run
/// splits on it recording t03's default only, and a strict run stops at most at t03's point
/// ([`assert_withheld_at_a_silence`]). Re-pinned (cause: KCore's ruling 2026-12-04, (b2): t468's
/// point is a hook's described nowhere; and its answer 1c at two formats): each read
/// kk:t468-rand-uuid-results's `rest` (after float-arith-mixed-formats at two formats), and a
/// strict run stopped there. `partialRoot(NaN, 2)` and `partialRoot(Infinity, 2)` read t844's
/// rows (below). Moved before that:
/// before, krust gave IEEE 754's value at a NaN (a NaN for floor, round, max and min), and
/// refused the hooks it has no evaluator for (exp, log, atan2), at any declaration.
///
/// An infinite operand of `expFloat` (kk:t725-float-exp-sin-cos-atan (5): no sentence names a
/// value at what is no real number, under both readings of its point) and an operand of
/// `logFloat` outside its domain (kk:t824-float-log-tan-asin-acos-operands (5),
/// kk:t820-float-log-zero) are such operands too. Moved (cause: lane FLOAT-STATED, t725 (5),
/// t824 (5) and t820 applied): they were the unsupported hook, reading nothing.
///
/// The contrasts, each differing in the cause: a number operand of `floorFloat` has the value
/// the sentence states, reading nothing of the hook (its end owes its count as the others'),
/// and so does `expFloat(0.0)`, 1.0 by
/// kk:t725-float-exp-sin-cos-atan (3), at either declaration (moved, same cause: the
/// unsupported hook); `logFloat(1.0)` is a zero of binary64 whose sign the text does not state
/// (kk:t531-float-log-tan-asin-acos (3)), the application kept, defined, reading nothing;
/// `logFloat(2.0f)`, of a format no entry rules for `logFloat` (t824 (9)), stays the
/// unsupported hook and reads no point. (Moved: atan2's quarter turn at a zero token,
/// `atan2Float(1.0, 0.0)` and `atan2Float(1.0p20x4, 0.0p20x4)`, was the unsupported hook
/// reading nothing; it now reads float-zero-literal-sign, atan2-argument-order and
/// float-atan2-irrational-rounding, pinned in `builtin::float`'s
/// `arctangent_beside_a_zero_reads_the_order_and_the_zero_sign`.) `expFloat(1.0)`,
/// `logFloat(2.0)` and atan2 at two positive operands read their own rounding rows
/// (`an_irrational_float_value_reads_its_rounding_row`).
#[test]
fn a_float_hook_where_no_sentence_states_a_value_takes_its_declaration_reading() {
    let int = |value: i64| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
    let definition_of = |application: &str| {
        definition(&format!(
            "{SCALARS}\n{DECLARATION_READINGS}\n{}",
            go("go{}()", "doneF", application)
        ))
    };
    let total = [
        format!("totalFloor{{}}({})", float("NaN")),
        format!("totalFloor{{}}({})", float("NaNp20x4")),
        format!("totalExp{{}}({})", float("NaNf")),
        format!("totalAtan2{{}}({}, {})", float("NaN"), float("0.0")),
        format!("totalExp{{}}({})", float("Infinity")),
        format!("totalExp{{}}({})", float("-Infinityf")),
        // Not a declaration reading: the zero of binary64 whose sign the text does not state
        // (kk:t531-float-log-tan-asin-acos (3)), defined at either declaration; the same end.
        format!("partialLog{{}}({})", float("1.0")),
    ];
    for application in &total {
        let definition = definition_of(application);
        let successor = format!(
            "{:?}",
            internal_term(&definition, &format!("doneF{{}}({application})"))
        );
        for mode in MODES {
            assert_eq!(
                strict_leaves(&run(&definition, "go{}()", mode)),
                [ended_at(successor.clone(), mode, &[])],
                "{application} {mode:?}"
            );
        }
    }
    let partial = [
        format!("partialFloor{{}}({})", float("NaN")),
        format!("partialExp{{}}({})", float("NaNf")),
        // A target with a field of 1: whether it has a NaN is kk:t141's question, which the
        // row float-round-nan-operand does not answer (FLOATROWS-5).
        format!("partialRound{{}}({}, {}, {})", float("NaN"), int(1), int(8)),
        format!("partialAtan2{{}}({}, {})", float("1.0"), float("NaN")),
        format!("partialExp{{}}({})", float("-Infinity")),
        format!("partialLog{{}}({})", float("-3.0")),
        format!("partialLog{{}}({})", float("-0.0")),
        // Two formats: the one-format silence, the format's row not read, its readings all
        // agreeing there (KCore's answer 1c, 2026-12-04).
        format!("partialAtan2{{}}({}, {})", float("NaN"), float("1.0f")),
    ];
    for application in &partial {
        let definition = definition_of(application);
        assert_withheld_at_a_silence(&definition, application);
    }
    // `rootFloat` at a NaN and N >= 1 is kk:t844-float-root-special-operands's row
    // float-root-nan-operand: `nan-propagates`, a NaN of the operand's format, which datum not
    // named, the application kept, defined: a default-mode run records the row and ends at
    // `doneF(app)`, no split; a strict run stops at the row. At `Infinity`, row
    // float-root-infinite-operand's `infinity-limit` gives the operand, stated under row
    // float-infinity-token-order's `ends`: both recorded, a strict run stopping at the premise
    // first. Moved (cause: t844's rows read, FLOATROWS-4 item 3): `partialRoot(NaN, 2)` read
    // kk:t468-rand-uuid-results's `rest`, split on its definedness, and a strict run stopped
    // at t468's point; `partialRoot(Infinity, 2)` was the declaration reading too.
    let declarations = format!("{SCALARS}\n{DECLARATION_READINGS}");
    let root_at_nan = format!("partialRoot{{}}({}, {})", float("NaN"), int(2));
    assert_reads_with_beside(
        &declarations,
        "doneF",
        &root_at_nan,
        OpenPoint::FLOAT_ROOT_NAN_OPERAND,
        vec![("float-root-nan-operand", "nan-propagates")],
        Pick::Value(root_at_nan.clone()),
    );
    assert_reads_with_beside(
        &declarations,
        "doneF",
        &format!("partialRoot{{}}({}, {})", float("Infinity"), int(2)),
        OpenPoint::FLOAT_INFINITY_TOKEN_ORDER,
        vec![
            ("float-infinity-token-order", "ends"),
            ("float-root-infinite-operand", "infinity-limit"),
        ],
        Pick::Value(float("Infinity")),
    );
    // The infinity rows of kk:t846 (maxFloat, minFloat at one format), kk:t847 (roundFloat at
    // positive fields) and kk:t848 (logFloat at Infinity of binary64), each stated under t144's
    // `ends`, read as t844's infinite-operand is: the row's value, both rows recorded, a strict
    // run stopping at the premise first. Moved: `partialMax(Infinity, 1.0)` and
    // `partialLog(Infinity)` were withheld as silences, and `partialRound(-Infinity, 24, 8)`
    // gave `-Infinityf` reading nothing, a strict run not stopping (cause: FLOATROWS-6).
    for (application, row, value) in [
        (
            format!("partialMax{{}}({}, {})", float("Infinity"), float("1.0")),
            ("float-max-min-infinite-operand", "order-extends"),
            float("Infinity"),
        ),
        (
            format!(
                "partialRound{{}}({}, {}, {})",
                float("-Infinity"),
                int(24),
                int(8)
            ),
            ("float-round-infinite-operand", "infinity-kept"),
            // The canonical text of binary32's negative infinity, which the hook writes.
            float("-Infinityp24x8"),
        ),
        (
            format!("partialLog{{}}({})", float("Infinity")),
            ("float-log-infinity", "infinity-limit"),
            float("Infinity"),
        ),
    ] {
        assert_reads_with_beside(
            &declarations,
            "doneF",
            &application,
            OpenPoint::FLOAT_INFINITY_TOKEN_ORDER,
            vec![("float-infinity-token-order", "ends"), row],
            Pick::Value(value),
        );
    }
    // The nan-operand rows of kk:t846 (maxFloat, minFloat at one format), kk:t847 (roundFloat at
    // positive fields) and kk:t848 (logFloat at a NaN of binary64), each decided
    // `nan-propagates`, read as t844's is: the application kept, a NaN, defined, at either
    // declaration. Moved: `totalMin(2.0, NaN)` ended at `doneF(app)` by the declaration with no
    // row recorded, and `partialLog(NaN)`, `partialRound(NaN, 24, 8)` and `partialMax(NaN, 1.0)`
    // were withheld as silences (cause: FLOATROWS-5; KRS DECIDED7).
    // Declared total: a default-mode run records the row beside the end's count; a strict run
    // stops at the row, at the application in the end the step wrote, before the count is
    // asked (as c3686's end, open on t846, says). Moved: both ended at `doneF(app)` by the
    // declaration, the strict run stopping at the count alone.
    {
        let application = format!("totalMin{{}}({}, {})", float("2.0"), float("NaN"));
        let definition = definition_of(&application);
        let successor = format!(
            "{:?}",
            internal_term(&definition, &format!("doneF{{}}({application})"))
        );
        for mode in MODES {
            let expected = match mode {
                ReadingMode::Strict => (
                    successor.clone(),
                    vec![],
                    Some(OpenPoint::FLOAT_MAX_MIN_NAN_OPERAND.into()),
                ),
                _ => ended_at(
                    successor.clone(),
                    mode,
                    &[("float-max-min-nan-operand", "nan-propagates")],
                ),
            };
            assert_eq!(
                strict_leaves(&run(&definition, "go{}()", mode)),
                [expected],
                "{application} {mode:?}"
            );
        }
    }
    for (application, point, row) in [
        (
            format!("partialMax{{}}({}, {})", float("NaN"), float("1.0")),
            OpenPoint::FLOAT_MAX_MIN_NAN_OPERAND,
            "float-max-min-nan-operand",
        ),
        (
            format!(
                "partialRound{{}}({}, {}, {})",
                float("NaN"),
                int(24),
                int(8)
            ),
            OpenPoint::FLOAT_ROUND_NAN_OPERAND,
            "float-round-nan-operand",
        ),
        (
            format!("partialLog{{}}({})", float("NaN")),
            OpenPoint::FLOAT_TRANSCENDENTAL_NAN_OPERAND,
            "float-transcendental-nan-operand",
        ),
    ] {
        assert_reads_with_beside(
            &declarations,
            "doneF",
            &application,
            point,
            vec![(row, "nan-propagates")],
            Pick::Value(application.clone()),
        );
    }
    // The contrast, differing only in that no reading is taken: work outside every run's scope
    // withholds the point, and the same application is warned.
    let point = OpenPoint::FLOAT_ROOT_NAN_OPERAND;
    let application = root_at_nan;
    let definition = definition_of(&application);
    let term = internal_term(&definition, &application);
    let (simplified, diagnostics) = k_rust_backend::diagnostic::collect(|| {
        crate::support::unstopped::simplify(
            &definition,
            &term,
            k_rust_backend::simplify::SimplificationOptions::default(),
        )
    });
    assert_eq!(simplified.expect("it simplifies").term, term);
    assert!(
        diagnostics.iter().any(|diagnostic| matches!(
            diagnostic,
            k_rust_backend::diagnostic::BackendDiagnostic::UnsupportedHookUnevaluated {
                reason: UnsupportedHookReason::Unspecified { point: Some(at), .. },
                ..
            } if *at == point
        )),
        "{application} outside a run: {diagnostics:?}"
    );
    let floor = definition_of(&format!("partialFloor{{}}({})", float("1.5")));
    let one = format!(
        "{:?}",
        internal_term(&floor, &format!("doneF{{}}({})", float("1.0")))
    );
    for mode in MODES {
        assert_eq!(
            strict_leaves(&run(&floor, "go{}()", mode)),
            [ended_at(one.clone(), mode, &[])],
            "floor(1.5) {mode:?}"
        );
    }
    for application in [
        format!("totalExp{{}}({})", float("0.0")),
        format!("partialExp{{}}({})", float("-0.0")),
    ] {
        let exp = definition_of(&application);
        let one = format!(
            "{:?}",
            internal_term(&exp, &format!("doneF{{}}({})", float("1.0")))
        );
        for mode in MODES {
            assert_eq!(
                strict_leaves(&run(&exp, "go{}()", mode)),
                [ended_at(one.clone(), mode, &[])],
                "{application} {mode:?}"
            );
        }
    }
    for (hook, application) in [("FLOAT.log", format!("partialLog{{}}({})", float("2.0f")))] {
        let definition = definition_of(&application);
        for mode in MODES {
            let result = run(&definition, "go{}()", mode);
            assert!(!result.leaves.is_empty(), "{application} {mode:?}");
            for leaf in &result.leaves {
                assert!(leaf.readings().is_empty(), "{application} {mode:?}");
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
            }
        }
    }
}

/// An irrational real value of a `FLOAT` hook reads its rounding row: `expFloat` at a finite
/// nonzero operand row float-exp-sin-cos-atan-rounding (kk:t725-float-exp-sin-cos-atan (4)),
/// `logFloat` at a positive binary64 operand other than 1 row float-transcendental-rounding
/// (kk:t824-float-log-tan-asin-acos-operands (4); moved, cause lane FLOAT-STATED: the
/// unsupported hook, reading nothing), and
/// `atan2Float` at two positive operands row float-atan2-irrational-rounding
/// (kk:t532-float-atan2 (3a)), with atan2-argument-order where the operands differ and, at the
/// quarter turn `(1.0, 0.0)` (the positive zero token the abscissa under `ordinate-first`, the
/// angle pi/2), float-zero-literal-sign. The rows decide `nearest-even`, the datum nearest the
/// value: a default-mode run records the readings, takes the step and ends at the final holding
/// that datum (e rounded, 2.718281828459045, in binary64; pi/4, arctan(1/2) and pi/2 in
/// binary64; e and pi/2 at p20x4 as the domain's correctly rounded evaluator gives them; ln 2,
/// 0.6931471805599453, in binary64); a strict run stops at the rounding row. Moved (cause: lane
/// FLOATEVAL's evaluator, which computes the datum the reading states): the default final was
/// refused, `ValueUncomputed`, and the quarter turn was `NotImplemented` reading nothing. Moved
/// again (cause: the evaluator computes `logFloat`, `tanFloat`, `asinFloat` and `acosFloat`
/// too): `logFloat(2.0)`'s default run refused its final, `ValueUncomputed`.
#[test]
fn an_irrational_float_value_reads_its_rounding_row() {
    use k_rust_domain::float::{
        read_float_value,
        transcendental::{Transcendental, nearest_datum},
    };
    let definition_of = |application: &str| {
        definition(&format!(
            "{SCALARS}\n{DECLARATION_READINGS}\n{}",
            go("go{}()", "doneF", application)
        ))
    };
    let at_p20x4 = |function, operands: &[&str]| {
        let operands: Vec<_> = operands
            .iter()
            .map(|text| read_float_value(text).unwrap().unwrap())
            .collect();
        nearest_datum(function, &operands).unwrap().text()
    };
    let exp = OpenPoint::FLOAT_EXP_SIN_COS_ATAN_ROUNDING;
    let angle = OpenPoint::FLOAT_ATAN2_IRRATIONAL_ROUNDING;
    for (application, point, expected, datum) in [
        (
            format!("partialExp{{}}({})", float("1.0")),
            exp,
            vec![("float-exp-sin-cos-atan-rounding", "nearest-even")],
            "2.718281828459045".to_owned(),
        ),
        (
            format!("totalExp{{}}({})", float("1.0p20x4")),
            exp,
            vec![("float-exp-sin-cos-atan-rounding", "nearest-even")],
            at_p20x4(Transcendental::Exp, &["1.0p20x4"]),
        ),
        (
            format!("partialAtan2{{}}({}, {})", float("1.0"), float("1.0")),
            angle,
            vec![("float-atan2-irrational-rounding", "nearest-even")],
            "0.7853981633974483".to_owned(),
        ),
        (
            format!("partialAtan2{{}}({}, {})", float("1.0"), float("2.0")),
            angle,
            vec![
                ("atan2-argument-order", "ordinate-first"),
                ("float-atan2-irrational-rounding", "nearest-even"),
            ],
            "0.4636476090008061".to_owned(),
        ),
        (
            format!("partialAtan2{{}}({}, {})", float("1.0"), float("0.0")),
            angle,
            vec![
                ("atan2-argument-order", "ordinate-first"),
                ("float-zero-literal-sign", "written-sign"),
                ("float-atan2-irrational-rounding", "nearest-even"),
            ],
            "1.5707963267948966".to_owned(),
        ),
        (
            format!(
                "totalAtan2{{}}({}, {})",
                float("1.0p20x4"),
                float("0.0p20x4")
            ),
            angle,
            vec![
                ("atan2-argument-order", "ordinate-first"),
                ("float-zero-literal-sign", "written-sign"),
                ("float-atan2-irrational-rounding", "nearest-even"),
            ],
            at_p20x4(Transcendental::Angle, &["1.0p20x4", "0.0p20x4"]),
        ),
        (
            // ln 2 rounded, `std::f64::consts::LN_2`.
            format!("partialLog{{}}({})", float("2.0")),
            OpenPoint::FLOAT_TRANSCENDENTAL_ROUNDING,
            vec![("float-transcendental-rounding", "nearest-even")],
            "0.6931471805599453".to_owned(),
        ),
    ] {
        let definition = definition_of(&application);
        let final_term = format!(
            "{:?}",
            internal_term(&definition, &format!("doneF{{}}({})", float(&datum)))
        );
        let default = run(&definition, "go{}()", ReadingMode::Default);
        assert!(!default.leaves.is_empty(), "{application}");
        for (term, readings, stop) in leaves(&default) {
            assert_eq!(stop, None, "{application} default");
            for reading in &expected {
                assert!(
                    readings.contains(reading),
                    "{application} default: {readings:?}"
                );
            }
            assert_eq!(term, final_term, "{application} default");
        }
        let strict = strict_leaves(&run(&definition, "go{}()", ReadingMode::Strict));
        assert!(!strict.is_empty(), "{application}");
        for (_, readings, stop) in strict {
            assert_eq!(readings, [], "{application} strict");
            assert_eq!(stop, Some(point.into()), "{application} strict");
        }
    }
}

/// The definition whose one step from `go()` writes `doneF(application)`.
fn special_operand(application: &str) -> BackendDefinition {
    definition(&format!(
        "{SCALARS}\n{SPECIAL_OPERANDS}\n{}",
        go("go{}()", "doneF", application)
    ))
}

/// The points abs-zero and neg-zero of kk:t143-float-special-operands: `absFloat` of either
/// zero, and `--Float` of every zero but binary64's `0.0`, whose negation `domains.md`:1554
/// states. A default-mode run takes the parameter's default (`abs-positive-zero`,
/// `neg-flip-zero`), recording it by the reading id the entry's multi-point form gives; a strict
/// run stops at the point, the application left as written, taking no reading. `neg-flip-zero`
/// gives the other zero of the one the operand's token names, so it also reads
/// float-zero-literal-sign (kk:t290-float-literal-neg-zero), taking `written-sign`;
/// `abs-positive-zero` gives +0 whichever zero is named. A finite nonzero operand, and
/// `--Float 0.0`, read nothing.
#[test]
fn absolute_value_and_negation_of_a_float_zero_read_their_points() {
    let id = |parameter: &str, reading: &str| {
        k_rust_backend::open_point::PARAMETERS
            .iter()
            .find(|entry| entry.name == parameter)
            .expect("a registry parameter")
            .reading_id(reading)
    };
    assert_eq!(
        id("float-abs-zero", "abs-positive-zero"),
        "kk:t143-float-special-operands/abs-zero#abs-positive-zero"
    );
    assert_eq!(
        id("float-neg-zero", "neg-flip-zero"),
        "kk:t143-float-special-operands/neg-zero#neg-flip-zero"
    );
    for (hook, point, reading, operand, value) in [
        (
            "absFloat",
            OpenPoint::FLOAT_ABS_ZERO,
            "abs-positive-zero",
            "-0.0",
            "0.0",
        ),
        (
            "absFloat",
            OpenPoint::FLOAT_ABS_ZERO,
            "abs-positive-zero",
            "0.0",
            "0.0",
        ),
        (
            "absFloat",
            OpenPoint::FLOAT_ABS_ZERO,
            "abs-positive-zero",
            "-0.0f",
            "0.0f",
        ),
        (
            "absFloat",
            OpenPoint::FLOAT_ABS_ZERO,
            "abs-positive-zero",
            "0.0f",
            "0.0f",
        ),
        (
            "negFloat",
            OpenPoint::FLOAT_NEG_ZERO,
            "neg-flip-zero",
            "-0.0",
            "0.0",
        ),
        (
            "negFloat",
            OpenPoint::FLOAT_NEG_ZERO,
            "neg-flip-zero",
            "0.0f",
            "-0.0f",
        ),
        (
            "negFloat",
            OpenPoint::FLOAT_NEG_ZERO,
            "neg-flip-zero",
            "-0.0f",
            "0.0f",
        ),
    ] {
        let application = format!("{hook}{{}}({})", float(operand));
        let definition = special_operand(&application);
        let result = run(&definition, "go{}()", ReadingMode::Strict);
        let [leaf] = result.leaves.as_slice() else {
            panic!("{application}: strict: {:#?}", result.leaves);
        };
        assert_eq!(
            leaf.pattern.term,
            internal_term(&definition, &format!("doneF{{}}({application})")),
            "{application}: strict"
        );
        assert!(
            matches!(
                &leaf.halt_reason,
                HaltReason::Simplification(SimplificationError::OpenPoint { points: stopped, .. })
                    if *stopped == point
            ),
            "{application}: strict: {:#?}",
            leaf.halt_reason
        );
        assert!(leaf.readings().is_empty(), "{application}: strict");
        let mut readings = vec![(point.parameter_name(), reading)];
        if reading == "neg-flip-zero" {
            readings.push(("float-zero-literal-sign", "written-sign"));
        }
        // The end `go` wrote also records its count (re-pinned, ruling a8).
        assert_eq!(
            leaves(&run(&definition, "go{}()", ReadingMode::Default)),
            [ended_at(
                format!(
                    "{:?}",
                    internal_term(&definition, &format!("doneF{{}}({})", float(value)))
                ),
                ReadingMode::Default,
                &readings
            )],
            "{application}: default"
        );
    }
    for (hook, operand, value) in [
        ("absFloat", "-1.5", "1.5"),
        ("absFloat", "1.5f", "1.5f"),
        ("negFloat", "1.5", "-1.5"),
        ("negFloat", "0.0", "-0.0"),
    ] {
        let application = format!("{hook}{{}}({})", float(operand));
        let definition = special_operand(&application);
        let done = format!(
            "{:?}",
            internal_term(&definition, &format!("doneF{{}}({})", float(value)))
        );
        // The end `go` wrote asks only its count (re-pinned, ruling a8).
        for mode in MODES {
            assert_eq!(
                leaves(&run(&definition, "go{}()", mode)),
                [ended_at(done.clone(), mode, &[])],
                "{application}: {mode:?}"
            );
        }
    }
}

fn float_unary(hook: &str, operand: &str) -> String {
    format!("{hook}{{}}({})", float(operand))
}

fn float_binary(hook: &str, left: &str, right: &str) -> String {
    format!("{hook}{{}}({}, {})", float(left), float(right))
}

/// The rows an execution of `application`'s definition marks on its one leaf, by
/// `registry_rows::chosen_row`, and the readings the leaf records.
fn float_marks_and_readings(
    application: &str,
) -> (Vec<&'static str>, Vec<(&'static str, &'static str)>) {
    use k_rust_backend::diagnostic::BackendDiagnostic;
    let definition = special_operand(application);
    let result = execution(&definition, "go{}()", ReadingMode::Default);
    let [leaf] = result.leaves.as_slice() else {
        panic!("{application}: {:#?}", result.leaves);
    };
    let marks = leaf
        .diagnostics
        .iter()
        .filter_map(|diagnostic| match diagnostic {
            BackendDiagnostic::ImplementationChosenValue { hook, class } => {
                k_rust_backend::registry_rows::chosen_row(hook, *class)
            }
            _ => None,
        })
        .collect();
    let readings = leaf
        .readings()
        .iter()
        .map(|reading| (reading.parameter, reading.reading))
        .collect();
    (marks, readings)
}

/// The points abs-infinity, abs-nan, neg-infinity, neg-nan and floor-infinity of
/// kk:t143-float-special-operands, at `total` symbols: a default-mode run takes the parameter's
/// default and records it (`abs-infinity`: the positive infinity of the operand's format;
/// `neg-infinity`: the infinity of the other sign; `abs-nan`, `neg-nan`: a NaN of the format
/// whose datum neither names, the application left unevaluated;
/// `signed-limits`: the infinity itself), and an execution records it too, marking no
/// implementation-chosen value; a strict run stops at the point, the application left as written,
/// taking no reading. A finite operand of each hook reads nothing, in either mode.
#[test]
fn float_infinities_and_nans_at_unary_hooks_read_their_points() {
    for (hook, point, reading, operand, value) in [
        (
            "absFloat",
            OpenPoint::FLOAT_ABS_INFINITY,
            "abs-infinity",
            "-Infinity",
            "Infinity",
        ),
        (
            "absFloat",
            OpenPoint::FLOAT_ABS_INFINITY,
            "abs-infinity",
            "Infinityf",
            "Infinityf",
        ),
        (
            "absFloat",
            OpenPoint::FLOAT_ABS_NAN,
            "abs-nan",
            "NaN",
            "NaN",
        ),
        (
            "negFloat",
            OpenPoint::FLOAT_NEG_INFINITY,
            "neg-infinity",
            "Infinity",
            "-Infinity",
        ),
        (
            "negFloat",
            OpenPoint::FLOAT_NEG_INFINITY,
            "neg-infinity",
            "-Infinityf",
            "Infinityf",
        ),
        (
            "negFloat",
            OpenPoint::FLOAT_NEG_NAN,
            "neg-nan",
            "NaNf",
            "NaNf",
        ),
        (
            "floorFloat",
            OpenPoint::FLOAT_FLOOR_INFINITY,
            "signed-limits",
            "-Infinity",
            "-Infinity",
        ),
        (
            "floorFloat",
            OpenPoint::FLOAT_FLOOR_INFINITY,
            "signed-limits",
            "Infinityf",
            "Infinityf",
        ),
    ] {
        let application = float_unary(hook, operand);
        let definition = special_operand(&application);
        let result = run(&definition, "go{}()", ReadingMode::Strict);
        let [leaf] = result.leaves.as_slice() else {
            panic!("{application}: strict: {:#?}", result.leaves);
        };
        assert_eq!(
            leaf.pattern.term,
            internal_term(&definition, &format!("doneF{{}}({application})")),
            "{application}: strict"
        );
        assert!(
            matches!(
                &leaf.halt_reason,
                HaltReason::Simplification(SimplificationError::OpenPoint { points: stopped, .. })
                    if *stopped == point
            ),
            "{application}: strict: {:#?}",
            leaf.halt_reason
        );
        assert!(leaf.readings().is_empty(), "{application}: strict");
        // `--Float` of a NaN also reads which NaN it gives, the rest row
        // float-nan-sign-after-negation, its one reading `rest`.
        let mut readings = vec![(point.parameter_name(), reading)];
        if point == OpenPoint::FLOAT_NEG_NAN {
            readings.insert(0, ("float-nan-sign-after-negation", "rest"));
        }
        // The end `go` wrote also records its count (re-pinned, ruling a8).
        readings.insert(0, END_COUNT);
        // abs-nan and neg-nan give a NaN of the operand's format whose datum they do not say:
        // the application stays, defined. Moved: it was the format's NaN literal's element.
        let unnamed = [OpenPoint::FLOAT_ABS_NAN, OpenPoint::FLOAT_NEG_NAN].contains(&point);
        let successor = if unnamed {
            application.clone()
        } else {
            float(value)
        };
        assert_eq!(
            leaves(&run(&definition, "go{}()", ReadingMode::Default)),
            [(
                format!(
                    "{:?}",
                    internal_term(&definition, &format!("doneF{{}}({successor})"))
                ),
                readings.clone(),
                None
            )],
            "{application}: default"
        );
        assert_eq!(
            float_marks_and_readings(&application),
            (vec![], readings),
            "{application}: execution"
        );
    }
    for (hook, operand, value) in [
        ("absFloat", "-1.5", "1.5"),
        ("negFloat", "1.5f", "-1.5f"),
        ("floorFloat", "2.5", "2.0"),
        ("floorFloat", "-0.5f", "-1.0f"),
    ] {
        let application = float_unary(hook, operand);
        let definition = special_operand(&application);
        let done = format!(
            "{:?}",
            internal_term(&definition, &format!("doneF{{}}({})", float(value)))
        );
        // The end `go` wrote asks only its count (re-pinned, ruling a8).
        for mode in MODES {
            assert_eq!(
                leaves(&run(&definition, "go{}()", mode)),
                [ended_at(done.clone(), mode, &[])],
                "{application}: {mode:?}"
            );
        }
    }
}

/// The value [`float_zero_divisors_and_zero_results_read_the_per_case_pick`] pins where the
/// reading gives a NaN and names no datum (`nan-and-negative-zero` at a zero or NaN dividend,
/// "a zero divisor ... give[s] NaN"): the quotient stays, a NaN of the operands' format, not the
/// token `NaN`, whose datum and sign are the literal's (KCore's ruling 2026-12-04). Moved: these
/// quotients were the token `NaN` (`NaNf`).
const UNNAMED_NAN: &str = "the application";

/// The points zero-divisor and zero-result-sign of kk:t143-float-special-operands, at the
/// partial `/Float`, `-Float` and `+Float`, whose policy `per-case` picks per instance. A strict
/// run stops at the point before the step; a default-mode run takes the case's pick and records
/// it, and an execution records it too, marking no implementation-chosen value. At a zero divisor
/// a finite nonzero or infinite dividend picks `signed-limits`, the infinity of the quotient's
/// sign, and a zero or NaN dividend `nan-and-negative-zero`, NaN. A zero result of two finite
/// operands that cancel picks `nan-and-negative-zero`, `-0.0`, at a sum of two negative zeros
/// (`-0.0 +Float -0.0`, `-0.0 -Float 0.0`) and `signed-limits`, `+0.0`, elsewhere.
#[test]
fn float_zero_divisors_and_zero_results_read_the_per_case_pick() {
    let declarations = format!("{SCALARS}\n{SPECIAL_OPERANDS}");
    for (application, point, reading, value) in [
        (
            float_binary("divFloat", "1.0", "0.0"),
            OpenPoint::FLOAT_ZERO_DIVISOR,
            "signed-limits",
            "Infinity",
        ),
        (
            float_binary("divFloat", "-1.0", "0.0"),
            OpenPoint::FLOAT_ZERO_DIVISOR,
            "signed-limits",
            "-Infinity",
        ),
        (
            float_binary("divFloat", "1.0", "-0.0"),
            OpenPoint::FLOAT_ZERO_DIVISOR,
            "signed-limits",
            "-Infinity",
        ),
        (
            float_binary("divFloat", "-1.0f", "-0.0f"),
            OpenPoint::FLOAT_ZERO_DIVISOR,
            "signed-limits",
            "Infinityf",
        ),
        (
            float_binary("divFloat", "-Infinity", "0.0"),
            OpenPoint::FLOAT_ZERO_DIVISOR,
            "signed-limits",
            "-Infinity",
        ),
        // A NaN no datum of which the reading names ([`UNNAMED_NAN`]).
        (
            float_binary("divFloat", "0.0", "0.0"),
            OpenPoint::FLOAT_ZERO_DIVISOR,
            "nan-and-negative-zero",
            UNNAMED_NAN,
        ),
        (
            float_binary("divFloat", "0.0f", "-0.0f"),
            OpenPoint::FLOAT_ZERO_DIVISOR,
            "nan-and-negative-zero",
            UNNAMED_NAN,
        ),
        (
            float_binary("divFloat", "NaN", "-0.0"),
            OpenPoint::FLOAT_ZERO_DIVISOR,
            "nan-and-negative-zero",
            UNNAMED_NAN,
        ),
        (
            float_binary("subFloat", "1.0", "1.0"),
            OpenPoint::FLOAT_ZERO_RESULT_SIGN,
            "signed-limits",
            "0.0",
        ),
        (
            float_binary("subFloat", "-0.0", "-0.0"),
            OpenPoint::FLOAT_ZERO_RESULT_SIGN,
            "signed-limits",
            "0.0",
        ),
        (
            float_binary("subFloat", "0.0f", "0.0f"),
            OpenPoint::FLOAT_ZERO_RESULT_SIGN,
            "signed-limits",
            "0.0f",
        ),
        (
            float_binary("subFloat", "-0.0", "0.0"),
            OpenPoint::FLOAT_ZERO_RESULT_SIGN,
            "nan-and-negative-zero",
            "-0.0",
        ),
        (
            float_binary("addFloat", "1.0", "-1.0"),
            OpenPoint::FLOAT_ZERO_RESULT_SIGN,
            "signed-limits",
            "0.0",
        ),
        (
            float_binary("addFloat", "-0.0f", "0.0f"),
            OpenPoint::FLOAT_ZERO_RESULT_SIGN,
            "signed-limits",
            "0.0f",
        ),
        (
            float_binary("addFloat", "-0.0", "-0.0"),
            OpenPoint::FLOAT_ZERO_RESULT_SIGN,
            "nan-and-negative-zero",
            "-0.0",
        ),
    ] {
        // Where the value rests on which zero a zero token names, the run also reads
        // float-zero-literal-sign (kk:t290-float-literal-neg-zero), taking `written-sign`:
        // `1.0 /Float 0.0` is +inf at +0 and -inf at -0, and `-0.0 -Float 0.0` is -0 at +0 and
        // +0 at -0. `0.0 /Float 0.0` and `-0.0 -Float -0.0` read one token, whose two zeros
        // give the same value, and a NaN quotient is NaN at either zero.
        let reads_the_sign = [
            float_binary("divFloat", "1.0", "0.0"),
            float_binary("divFloat", "-1.0", "0.0"),
            float_binary("divFloat", "1.0", "-0.0"),
            float_binary("divFloat", "-1.0f", "-0.0f"),
            float_binary("divFloat", "-Infinity", "0.0"),
            float_binary("subFloat", "-0.0", "0.0"),
            float_binary("addFloat", "-0.0f", "0.0f"),
            float_binary("addFloat", "-0.0", "-0.0"),
        ]
        .contains(&application);
        let mut readings = vec![(point.parameter_name(), reading)];
        if reads_the_sign {
            readings.push(("float-zero-literal-sign", "written-sign"));
        }
        // A leaf lists its readings by parameter.
        readings.sort_unstable();
        assert_reads_with_beside(
            &declarations,
            "doneF",
            &application,
            point,
            readings.clone(),
            Pick::Value(if value == UNNAMED_NAN {
                application.clone()
            } else {
                float(value)
            }),
        );
        // The execution's end, which `go` wrote, also records its count (re-pinned, ruling a8).
        readings.insert(0, END_COUNT);
        assert_eq!(
            float_marks_and_readings(&application),
            (vec![], readings),
            "{application}: execution"
        );
    }
    // Off the points: a nonzero divisor, a nonzero result, and binary64's `0.0 -Float 0.0`, which
    // `domains.md`:1553 states positive zero. (Moved, FLOATINF: `Infinity +Float 1.0` was here,
    // read nowhere; it is kk:t849-float-arith-infinite-operand's point infinite-operand now,
    // pinned in `builtin::float`'s tests.)
    for (application, value) in [
        (float_binary("divFloat", "1.0", "2.0"), "0.5"),
        (float_binary("subFloat", "2.0", "1.0"), "1.0"),
        (float_binary("subFloat", "0.0", "0.0"), "0.0"),
        (float_binary("addFloat", "1.0f", "2.0f"), "3.0f"),
    ] {
        let definition = definition(&format!(
            "{declarations}\n{}",
            go("go{}()", "doneF", &application)
        ));
        let done = format!(
            "{:?}",
            internal_term(&definition, &format!("doneF{{}}({})", float(value)))
        );
        // The end `go` wrote asks only its count (re-pinned, ruling a8).
        for mode in MODES {
            assert_eq!(
                leaves(&run(&definition, "go{}()", mode)),
                [ended_at(done.clone(), mode, &[])],
                "{application}: {mode:?}"
            );
        }
    }
}

/// kk:t445-bytes2int-empty's instances: `Bytes2Int(.Bytes, BE, Unsigned)` and
/// `Bytes2Int(.Bytes, LE, Signed)`, each the open point bytes-to-int-empty, whose default `zero`
/// a default-mode run takes, recording it, giving 0. `Bytes2Int` is `total`, so the step's
/// result is defined under every reading and the step applies; a strict run then stops at the
/// point when it simplifies that result, the application left as written, taking no reading.
#[test]
fn bytes_to_int_of_no_byte_is_the_point_bytes_to_int_empty() {
    let point = OpenPoint::BYTES_TO_INT_EMPTY;
    for (order, signedness) in [
        ("LblbigEndianBytes", "LblunsignedBytes"),
        ("LbllittleEndianBytes", "LblsignedBytes"),
    ] {
        let application = format!(
            r#"bytes2Int{{}}(\dv{{SortBytes{{}}}}(""), {order}{{}}(), {signedness}{{}}())"#
        );
        let definition = definition(&format!(
            "{SCALARS}\n{}",
            go("go{}()", "doneI", &application)
        ));
        let result = run(&definition, "go{}()", ReadingMode::Strict);
        let [leaf] = result.leaves.as_slice() else {
            panic!("{application}: strict: {:#?}", result.leaves);
        };
        assert_eq!(
            leaf.pattern.term,
            internal_term(&definition, &format!("doneI{{}}({application})")),
            "{application}: strict"
        );
        assert!(
            matches!(
                &leaf.halt_reason,
                HaltReason::Simplification(SimplificationError::OpenPoint { points: stopped, .. })
                    if *stopped == point
            ),
            "{application}: strict: {:#?}",
            leaf.halt_reason
        );
        assert!(leaf.readings().is_empty(), "{application}: strict");
        // The end `go` wrote also records its count (re-pinned, ruling a8).
        assert_eq!(
            leaves(&run(&definition, "go{}()", ReadingMode::Default)),
            [ended_at(
                format!(
                    "{:?}",
                    internal_term(&definition, &format!("doneI{{}}({})", int(0)))
                ),
                ReadingMode::Default,
                &[(point.parameter_name(), "zero")]
            )],
            "{application}: default"
        );
    }
}

/// The `replaceAtBytes` hooks over `Bytes`: `BYTES.replaceAt`, and `BYTES.replaceAtMInt`, its
/// operation at the integer an 8-bit index stands for.
const REPLACE_AT: &str = r#"
  hooked-symbol replaceAtBytes{}(SortBytes{}, SortInt{}, SortBytes{}) : SortBytes{}
    [function{}(), hook{}("BYTES.replaceAt")]
  hooked-symbol replaceAtBytesMInt{}(SortBytes{}, SortMInt{Sort8{}}, SortBytes{}) : SortBytes{}
    [function{}(), hook{}("BYTES.replaceAtMInt")]
"#;

fn bytes(text: &str) -> String {
    format!(r#"\dv{{SortBytes{{}}}}("{text}")"#)
}

fn replace_at(index: i64, source: &str) -> String {
    format!(
        "replaceAtBytes{{}}({}, {}, {})",
        bytes("abc"),
        int(index),
        bytes(source)
    )
}

/// kk:t178-replaceat-end-bound's instances: `replaceAtBytes(abc, INDEX, SRC)` at `0 <= INDEX`
/// with `INDEX + N` the length 3, `N = 0` at `INDEX = 3` included, each the open point
/// replaceat-end-bound, whose default `description` a default-mode run takes, recording it, giving
/// the replacement; a strict run stops there. Short of the end the replacement is determined, in
/// both modes.
#[test]
fn a_replacement_up_to_the_end_is_the_point_replaceat_end_bound() {
    let declarations = format!("{SCALARS}\n{REPLACE_AT}");
    for (index, source, replaced) in [(1, "xy", "axy"), (0, "xyz", "xyz"), (3, "", "abc")] {
        assert_reads_beside(
            &declarations,
            "doneB",
            &replace_at(index, source),
            OpenPoint::REPLACEAT_END_BOUND,
            "description",
            Pick::Value(bytes(replaced)),
        );
    }
    let definition = definition(&format!(
        "{declarations}\n{}",
        go("go{}()", "doneB", &replace_at(0, "xy"))
    ));
    // The end `go` wrote asks only its count (re-pinned, ruling a8).
    for mode in MODES {
        assert_eq!(
            leaves(&run(&definition, "go{}()", mode)),
            [ended_at(
                format!(
                    "{:?}",
                    internal_term(&definition, &format!("doneB{{}}({})", bytes("xyc")))
                ),
                mode,
                &[]
            )],
            "{mode:?}"
        );
    }
}

/// Hooked symbols declared `total` at the hooks' points, beside [`PRELUDE`]'s and [`SCALARS`]'
/// partial ones.
const TOTALS: &str = r#"
  hooked-symbol totalGet{}(SortList{}, SortInt{}) : SortKItem{}
    [function{}(), total{}(), hook{}("LIST.get")]
  hooked-symbol totalSdivMInt{}(SortMInt{Sort8{}}, SortMInt{Sort8{}}) : SortMInt{Sort8{}}
    [function{}(), total{}(), hook{}("MINT.sdiv")]
  hooked-symbol totalPow{}(SortInt{}, SortInt{}) : SortInt{}
    [function{}(), total{}(), hook{}("INT.pow")]
  hooked-symbol totalPowmod{}(SortInt{}, SortInt{}, SortInt{}) : SortInt{}
    [function{}(), total{}(), hook{}("INT.powmod")]
  hooked-symbol totalRoundFloat{}(SortFloat{}, SortInt{}, SortInt{}) : SortFloat{}
    [function{}(), total{}(), hook{}("FLOAT.round")]
  hooked-symbol totalSetChoice{}(SortSet{}) : SortKItem{}
    [function{}(), total{}(), hook{}("SET.choice")]
  hooked-symbol totalMapChoice{}(SortMap{}) : SortKItem{}
    [function{}(), total{}(), hook{}("MAP.choice")]
  hooked-symbol totalChrChar{}(SortInt{}) : SortString{}
    [function{}(), total{}(), hook{}("STRING.chr")]
  hooked-symbol totalOrdChar{}(SortString{}) : SortInt{}
    [function{}(), total{}(), hook{}("STRING.ord")]
  hooked-symbol totalReplaceAtBytes{}(SortBytes{}, SortInt{}, SortBytes{}) : SortBytes{}
    [function{}(), total{}(), hook{}("BYTES.replaceAt")]
"#;

/// The definition of [`PRELUDE`], [`SCALARS`], [`TOTALS`] and `go() => wrap(application)`.
fn totals_definition(wrap: &str, application: &str) -> BackendDefinition {
    definition(&format!(
        "{SCALARS}\n{TOTALS}\n{}",
        go("go{}()", wrap, application)
    ))
}

/// The run of `definition` from `go()` in reading mode `mode` and evaluation mode `evaluation`.
fn run_in(
    definition: &BackendDefinition,
    mode: ReadingMode,
    evaluation: EvaluationMode,
) -> k_rust_backend::rewrite::ExecutionResult {
    execute(
        definition,
        Pattern {
            term: internal_term(definition, "go{}()"),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            evaluation,
            ..ExecutionOptions::default()
        },
    )
}

/// The `\ceil` of `source` simplified in evaluation mode `evaluation`, outside any reading scope.
fn definedness(
    definition: &BackendDefinition,
    source: &str,
    evaluation: EvaluationMode,
) -> Predicate {
    let predicate = Predicate::Ceil(internal_term(definition, source));
    k_rust_backend::evaluation::with_evaluation(evaluation, || {
        crate::support::unstopped::simplify_predicate_with_solver(
            definition,
            &predicate,
            &[],
            k_rust_backend::simplify::SimplificationOptions::default(),
            &k_rust_backend::smt::NoSolver,
        )
        .expect("the definedness simplifies")
    })
}

/// `application`, at a hook's open point whose parameter's decided reading `reading` gives it no
/// value, of a symbol declared `total` (ruling REACH, KCore via a8, 2026-12-05): the
/// declaration's one value meets the decided no value. In both evaluation modes a strict run
/// stops at the point, recording nothing; a default-mode run takes `reading`, records it, and
/// its hook's `\bottom` is a ground contradiction of the declaration, so the step from `go()`
/// has no successor (no model). Outside every reading scope the application's `\ceil` is `\top`,
/// as the declaration states.
fn assert_contradicted_at_total(wrap: &str, application: &str, point: OpenPoint, reading: &str) {
    assert!(
        !point.parameter().krust_pick(reading),
        "{application}: {reading} is the row's decided reading, not krust's pick"
    );
    let definition = totals_definition(wrap, application);
    let start = format!("{:?}", internal_term(&definition, "go{}()"));
    for evaluation in [EvaluationMode::Proof, EvaluationMode::Execution] {
        let strict = strict_leaves(&run_in(&definition, ReadingMode::Strict, evaluation));
        assert!(
            !strict.is_empty()
                && strict
                    .iter()
                    .all(|(_, readings, stop)| readings.is_empty() && *stop == Some(point.into())),
            "{application} strict {evaluation:?}: {strict:#?}"
        );
        let default = run_in(&definition, ReadingMode::Default, evaluation);
        assert_eq!(
            hook_contradictions(&default),
            [(internal_term(&definition, application), true)],
            "{application} default {evaluation:?}: {:#?}",
            default.contradicted_claims
        );
        let recorded = leaves(&default)
            .into_iter()
            .map(|(term, readings, stop)| {
                let readings = readings
                    .into_iter()
                    .map(|(parameter, reading)| (parameter.to_owned(), reading.to_owned()))
                    .collect::<Vec<_>>();
                (term, readings, stop)
            })
            .collect::<Vec<_>>();
        assert_eq!(
            recorded,
            [(
                start.clone(),
                vec![(point.parameter_name().to_owned(), reading.to_owned())],
                None
            )],
            "{application} default {evaluation:?}"
        );
        assert_eq!(
            definedness(&definition, application, evaluation),
            Predicate::True,
            "{application} {evaluation:?}"
        );
    }
}

/// At every hook's open point whose parameter's decided reading gives the application no value,
/// a symbol declared `total` states a value the reading denies ([`assert_contradicted_at_total`]):
/// a strict run stops at the point, a default-mode run takes and records the reading and has no
/// model, the same in `Proof` and `Execution`. The same applications at the partial symbols are
/// the points as before: a strict run stops before the step, a default-mode run takes the
/// choice's reading and records it. Moved by ruling REACH (KCore via a8, 2026-12-05): the
/// declaration was read as excluding the reading, the application a defined value left
/// unevaluated, with no stop and no reading (the test was
/// `a_total_declaration_excludes_a_chosen_reading_that_gives_no_value`).
#[test]
fn a_total_declaration_contradicts_a_decided_reading_that_gives_no_value() {
    let pair = list(&[1, 2]);
    let one = r#"\dv{SortFloat{}}("1.0")"#;
    let quotient = format!("{}, {}", mint("7p8"), mint("0p8"));
    // (wrap, the application at the total symbol, at the partial one, the point, the reading
    // the partial symbol's run records)
    let cases: [(&str, String, String, OpenPoint, &str); 8] = [
        (
            "doneK",
            format!("totalGet{{}}({pair}, {})", int(2)),
            format!("get{{}}({pair}, {})", int(2)),
            OpenPoint::LIST_OFF_RANGE,
            "no-value",
        ),
        (
            "doneM",
            format!("totalSdivMInt{{}}({quotient})"),
            format!("sdivMInt{{}}({quotient})"),
            OpenPoint::MINT_DIVISION_BY_ZERO,
            "no-value",
        ),
        // No reading states a value of `2 ^Int -1`: the policy takes `no-value`.
        (
            "doneI",
            format!("totalPow{{}}({}, {})", int(2), int(-1)),
            pow(2, -1),
            OpenPoint::INT_POW_NEGATIVE,
            "no-value",
        ),
        (
            "doneI",
            format!("totalPowmod{{}}({}, {}, {})", int(2), int(-1), int(5)),
            powmod(2, -1, 5),
            OpenPoint::INT_POWMOD_NEGATIVE,
            "no-value",
        ),
        (
            "doneF",
            format!("totalRoundFloat{{}}({one}, {}, {})", int(0), int(11)),
            format!("roundFloat{{}}({one}, {}, {})", int(0), int(11)),
            OpenPoint::FLOAT_FORMAT_NONPOSITIVE_FIELD,
            "no-value",
        ),
        (
            "doneK",
            format!("totalSetChoice{{}}({})", set_of(&[])),
            format!("setChoice{{}}({})", set_of(&[])),
            OpenPoint::COLLECTION_ORDER_AND_CHOICE,
            "empty-no-value",
        ),
        (
            "doneK",
            format!("totalMapChoice{{}}({})", map_of(&[])),
            format!("mapChoice{{}}({})", map_of(&[])),
            OpenPoint::COLLECTION_ORDER_AND_CHOICE,
            "empty-no-value",
        ),
        // Moved: `chrChar(-1)` and `ordChar("ab")` were sites, kk:t174's registry row giving
        // `no-value`; settled, they read nothing and have no value at the `total` symbols too
        // (`a_conversion_off_the_code_points_has_no_value_and_reads_nothing`; cause: CHRROWS).
        (
            "doneS",
            format!("totalChrChar{{}}({})", int(0xd800)),
            format!("chrChar{{}}({})", int(0xd800)),
            OpenPoint::STRING_SURROGATE_CODE_POINTS,
            "scalar-values-only",
        ),
    ];
    let declarations = format!("{SCALARS}\n{TOTALS}");
    for (wrap, total, partial, point, reading) in cases {
        assert_contradicted_at_total(wrap, &total, point, reading);
        assert_reads_beside(&declarations, wrap, &partial, point, reading, Pick::NoValue);
    }
}

/// At a symbol declared `total` where the reading the parameter's choice takes gives the
/// application a value, the declaration excludes no reading that is read, and the point is
/// answered as at a partial symbol, except that the step applies first, its result defined
/// under every reading: a strict run stops at the point when it simplifies the step's result,
/// the application left as written, taking no reading; a default-mode run takes the reading,
/// records it, and gives its value. So `1 ^Int -3` (`integer-power`) and
/// `replaceAtBytes(abc, 1, xy)` (`description`) at total symbols, as
/// `Bytes2Int(.Bytes, E, S)` (`zero`) at the library's total `Bytes2Int`
/// (`bytes_to_int_of_no_byte_is_the_point_bytes_to_int_empty`).
#[test]
fn a_total_declaration_leaves_a_chosen_reading_that_gives_a_value() {
    for (wrap, application, point, reading, value) in [
        (
            "doneI",
            format!("totalPow{{}}({}, {})", int(1), int(-3)),
            OpenPoint::INT_POW_NEGATIVE,
            "integer-power",
            int(1),
        ),
        (
            "doneB",
            format!(
                "totalReplaceAtBytes{{}}({}, {}, {})",
                bytes("abc"),
                int(1),
                bytes("xy")
            ),
            OpenPoint::REPLACEAT_END_BOUND,
            "description",
            bytes("axy"),
        ),
    ] {
        let definition = totals_definition(wrap, &application);
        let result = run(&definition, "go{}()", ReadingMode::Strict);
        assert_eq!(
            strict_leaves(&result),
            [(
                format!(
                    "{:?}",
                    internal_term(&definition, &format!("{wrap}{{}}({application})"))
                ),
                vec![],
                Some(OpenPoints::from(point))
            )],
            "{application}: strict"
        );
        // The end `go` wrote also records its count (re-pinned, ruling a8).
        assert_eq!(
            leaves(&run(&definition, "go{}()", ReadingMode::Default)),
            [ended_at(
                format!(
                    "{:?}",
                    internal_term(&definition, &format!("{wrap}{{}}({value})"))
                ),
                ReadingMode::Default,
                &[(point.parameter_name(), reading)]
            )],
            "{application}: default"
        );
    }
}

/// `replaceAtBytes(dest, index, src)` over the `Bytes` texts `dest` and `src`.
fn replace_at_of(dest: &str, index: i64, source: &str) -> String {
    format!(
        "replaceAtBytes{{}}({}, {}, {})",
        bytes(dest),
        int(index),
        bytes(source)
    )
}

/// `lengthBytes`, beside [`REPLACE_AT`]: an `Int` that holds a `replaceAtBytes` application.
const LENGTH_BYTES: &str = r#"
  hooked-symbol lengthBytes{}(SortBytes{}) : SortInt{}
    [function{}(), total{}(), hook{}("BYTES.length")]
"#;

/// The applications of `replaceAtBytes` at the points KCore's DECIDE4 decided, each with its
/// point: a nonempty `src` at a negative index whose end is an index
/// (kk:t447-replaceat-memset-negative-start, default `no-value`, `replaceAtBytes(abcde, -1,
/// XY)`), and an empty `src` past the length or below 0 (kk:t448-replaceat-empty-off-range,
/// default `description`, `replaceAtBytes(abcd, 5, "")`, `replaceAtBytes(abcd, -1, "")`). Each
/// comes with its value under the point's default ([`default_reading`]): none at
/// bytes-negative-start, `dest` (`abcd`) at replaceat-empty-off-range.
fn open_replacements() -> [(String, OpenPoint, Option<String>); 3] {
    [
        (
            replace_at_of("abcde", -1, "XY"),
            OpenPoint::BYTES_NEGATIVE_START,
            None,
        ),
        (
            replace_at_of("abcd", 5, ""),
            OpenPoint::REPLACEAT_EMPTY_OFF_RANGE,
            Some(bytes("abcd")),
        ),
        (
            replace_at_of("abcd", -1, ""),
            OpenPoint::REPLACEAT_EMPTY_OFF_RANGE,
            Some(bytes("abcd")),
        ),
    ]
}

/// The default of the point of an [`open_replacements`] application, which a default-mode run
/// takes and records: `no-value` at bytes-negative-start, `description` at
/// replaceat-empty-off-range.
fn default_reading(point: OpenPoint) -> &'static str {
    if point == OpenPoint::BYTES_NEGATIVE_START {
        "no-value"
    } else {
        "description"
    }
}

/// A step whose result holds the application depends on the point's parameter, so a strict run
/// stops before it at `open(<parameter>)`. At bytes-negative-start a default-mode run takes
/// `no-value` (`kk:t447-replaceat-memset-negative-start#no-value`), records it, and the step has
/// no successor. At replaceat-empty-off-range, decided `description`, a default-mode run takes
/// it (`kk:t448-replaceat-empty-off-range#description`), records it, and steps to `dest`: an
/// empty `src` replaces no position, so none lies outside `dest`. (These regions were refused
/// as unsupported, `ArgumentOutOfRange`, while their entries had no registry row, and stopped in
/// both modes while their parameters were undecided; moved again: replaceat-empty-off-range's
/// default-mode run stopped, recording nothing, when DECIDE4 first landed, then took and
/// recorded `rest`, splitting on the unknown definedness, then took krust's pick `letter` and
/// had no successor while the row was decided `rest`.) Moved: the default-mode run took the
/// pick `letter` and had no successor; it takes `description` and steps to `dest` (cause:
/// KCore's rel44a, a8's value change of 2026-11-29, rest → description). The contrast, the
/// regions beside them, is [`the_regions_beside_the_open_replacements_keep_their_answers`].
#[test]
fn a_replacement_at_a_negative_start_reads_no_value_and_an_empty_one_off_range_dest() {
    for (application, point, value) in open_replacements() {
        let reading = default_reading(point);
        let id = if point == OpenPoint::BYTES_NEGATIVE_START {
            "kk:t447-replaceat-memset-negative-start#no-value"
        } else {
            "kk:t448-replaceat-empty-off-range#description"
        };
        assert_eq!(point.parameter().reading_id(reading), id);
        assert!(!point.parameter().krust_pick(reading), "{application}");
        assert_reads_beside(
            &format!("{SCALARS}\n{REPLACE_AT}"),
            "doneB",
            &application,
            point,
            reading,
            value.map_or(Pick::NoValue, Pick::Value),
        );
    }
}

/// Outside a run's reading scope (a `Proof` evaluation, a probe), work takes no reading and does
/// not stop: the application simplifies, with no error, to itself, left unevaluated, and its
/// `\ceil` is neither `\top` nor `\bottom`, in both evaluation modes.
#[test]
fn a_replacement_at_an_open_point_is_unevaluated_outside_a_run() {
    let definition = definition(&format!("{SCALARS}\n{REPLACE_AT}"));
    for (application, _, _) in open_replacements() {
        let term = internal_term(&definition, &application);
        for evaluation in [EvaluationMode::Proof, EvaluationMode::Execution] {
            let simplified = k_rust_backend::evaluation::with_evaluation(evaluation, || {
                crate::support::unstopped::simplify(
                    &definition,
                    &term,
                    k_rust_backend::simplify::SimplificationOptions::default(),
                )
            })
            .unwrap_or_else(|error| panic!("{application} {evaluation:?}: {error:?}"));
            assert_eq!(simplified.term, term, "{application} {evaluation:?}");
            let defined = definedness(&definition, &application, evaluation);
            assert!(
                !matches!(defined, Predicate::True | Predicate::False),
                "{application} {evaluation:?}: {defined:?}"
            );
        }
    }
}

/// The constant fold of kompile evaluates a hooked application over the definition's
/// declarations alone (`evaluate_declared`), outside any reading scope, and folds only a value:
/// here the evaluation gives none, and no error, so the application stays as written.
#[test]
fn a_replacement_at_an_open_point_is_not_folded() {
    use k_rust_backend::builtin::{BuiltinResult, evaluate_declared};
    use k_rust_backend::term::TermKind;
    let definition = definition(&format!("{SCALARS}\n{REPLACE_AT}"));
    for (application, _, _) in open_replacements() {
        let term = internal_term(&definition, &application);
        let TermKind::Application { arguments, .. } = term.kind() else {
            panic!("{application} is no application");
        };
        for evaluation in [EvaluationMode::Proof, EvaluationMode::Execution] {
            let folded = evaluate_declared(
                "BYTES.replaceAt",
                arguments,
                &term.sort(),
                false,
                &definition,
                evaluation,
                None,
            );
            assert!(
                matches!(
                    folded,
                    Ok(Ok(BuiltinResult::Unsupported(
                        UnsupportedHookReason::Unspecified { defined: false, .. }
                    )))
                ),
                "{application} {evaluation:?}: {folded:?}"
            );
        }
    }
}

/// An operand a decided `#if` discards is still an argument of a hooked application, which is
/// strict in it (`σ(…⊥…) = ⊥`), so whether the conditional has a value depends on the
/// operand's definedness, on which the parameter's readings differ: bytes-negative-start's
/// `no-value` and replaceat-empty-off-range's `letter` give the application no value, `rest`
/// leaves it to the interpretation, and replaceat-empty-off-range's `description` gives `dest`.
/// A run reads that definedness, as at a dependent step: a strict run stops there. A
/// default-mode run takes `no-value` at bytes-negative-start, records it, and the conditional,
/// strict in the operand, has no value, so the step has no successor; at
/// replaceat-empty-off-range it takes the default `description`, records it, and the operand,
/// `dest`, has a value, so the conditional is the taken branch, 7. Moved: at
/// replaceat-empty-off-range the default-mode run took `rest` and split on the operand's unknown
/// definedness, the successor the taken branch, then took krust's pick `letter` while the row
/// was decided `rest`, and had no successor; it takes `description` and steps to `doneI(7)`
/// (cause: KCore's rel44a, a8's value change of 2026-11-29). Outside a run the definedness is
/// read without a stop and stays unknown
/// ([`a_replacement_at_an_open_point_is_unevaluated_outside_a_run`]).
#[test]
fn a_discarded_replacement_at_an_open_point_is_read_as_at_a_dependent_step() {
    for (application, point, value) in open_replacements() {
        let conditional = format!(
            r#"ite{{}}(\dv{{SortBool{{}}}}("true"), {}, lengthBytes{{}}({application}))"#,
            int(7)
        );
        assert_reads_beside(
            &format!("{SCALARS}\n{REPLACE_AT}\n{LENGTH_BYTES}"),
            "doneI",
            &conditional,
            point,
            default_reading(point),
            value.map_or(Pick::NoValue, |_| Pick::Value(int(7))),
        );
    }
}

/// At a symbol declared `total`, at replaceat-empty-off-range, decided `description`: the step
/// applies, the declaration giving its definedness, and when the run simplifies the step's
/// result, a strict run stops at the point, the application kept as written, while a
/// default-mode run takes `description`, records it, and gives `dest`, `abcde`, a value the
/// declaration agrees with. Moved: while the row was decided `rest` the default-mode run took
/// krust's pick `letter`, which the declaration excluded (the `total` rule), and left the
/// application unevaluated, recording the pick `unspecified`; before that it recorded `rest`
/// there, and stopped too, recording nothing, when DECIDE4 first landed (cause of the last move:
/// KCore's rel44a, a8's value change of 2026-11-29). At bytes-negative-start the default
/// `no-value` meets the declaration's one value, which excludes no reading (ruling REACH, KCore
/// via a8, 2026-12-05): a strict run stops at the point, and a default-mode run takes `no-value`,
/// and the hook's `\bottom` contradicts the declaration, a ground record that leaves the text no
/// model ([`total_negative_start_contradicts_its_declaration`]). Moved: the application was
/// withheld in every mode under ticket KK-KRUST-L3-NO-VALUE-BESIDE-STATED-ONE-VALUE (a8's interim
/// ruling, which REACH replaces); before LP7FIX the declaration was read as excluding `no-value`,
/// the application left defined. Discarded by a decided `#if`, only the operand's definedness
/// is read, and a discarded operand records a reading exactly where some reading the instance
/// admits gives it no value; the declaration excludes none, so at replaceat-empty-off-range,
/// where `letter` gives none, the discarded operand is read as the value is: a strict run stops
/// and a default-mode run records `description` (moved at LP7FIX: no run stopped or recorded
/// there; before that the default-mode run recorded `rest`). The contrasts are
/// the same operands at the partial `replaceAtBytes`, where `letter` and `no-value` give none
/// and the discarded operand is read
/// (`a_discarded_replacement_at_an_open_point_is_read_as_at_a_dependent_step`), and a discarded
/// operand at collection-member-order, every reading of which gives a value
/// (`a_discarded_listing_is_no_step_at_collection_member_order`).
#[test]
fn a_total_replacement_at_an_open_point_stops_only_where_its_value_is_read() {
    let point = OpenPoint::REPLACEAT_EMPTY_OFF_RANGE;
    total_replacement_at(
        6,
        "",
        Some(point.into()),
        &[("replaceat-empty-off-range", "description")],
        Some(bytes("abcde")),
    );
    total_negative_start_contradicts_its_declaration();
}

/// `totalReplaceAtBytes(abcde, -1, XY)`, read for its value: a strict run stops at
/// bytes-negative-start, recording nothing, and a default-mode run's hook states the application
/// undefined under `no-value`, a ground contradiction of its `total` declaration.
fn total_negative_start_contradicts_its_declaration() {
    let application = format!(
        "totalReplaceAtBytes{{}}({}, {}, {})",
        bytes("abcde"),
        int(-1),
        bytes("XY")
    );
    let read = definition(&format!(
        "{SCALARS}\n{TOTALS}\n{}",
        go("go{}()", "doneB", &application)
    ));
    let strict = run(&read, "go{}()", ReadingMode::Strict);
    assert!(
        strict_leaves(&strict)
            .iter()
            .all(|(_, readings, point)| readings.is_empty()
                && *point == Some(OpenPoint::BYTES_NEGATIVE_START.into())),
        "strict: {:#?}",
        strict_leaves(&strict)
    );
    let default = run(&read, "go{}()", ReadingMode::Default);
    assert_eq!(
        hook_contradictions(&default),
        [(internal_term(&read, &application), true)],
        "default: {:#?}",
        default.contradicted_claims
    );
}

/// [`a_total_replacement_at_an_open_point_stops_only_where_its_value_is_read`] at
/// `totalReplaceAtBytes(abcde, index, source)`, where a strict run that reads the value stops at
/// `stop` and a default-mode one records `readings` and gives `value` (the application left as
/// written where `None`); discarded, the same stop and readings, at the conditional's taken
/// branch.
fn total_replacement_at(
    index: i64,
    source: &str,
    stop: Option<OpenPoints>,
    readings: &[(&'static str, &'static str)],
    value: Option<String>,
) {
    let application = format!(
        "totalReplaceAtBytes{{}}({}, {}, {})",
        bytes("abcde"),
        int(index),
        bytes(source)
    );
    let conditional = format!(
        r#"ite{{}}(\dv{{SortBool{{}}}}("true"), {}, lengthBytes{{}}({application}))"#,
        int(7)
    );
    let read = definition(&format!(
        "{SCALARS}\n{TOTALS}\n{}",
        go("go{}()", "doneB", &application)
    ));
    let discarded = definition(&format!(
        "{SCALARS}\n{TOTALS}\n{LENGTH_BYTES}\n{}",
        go("go{}()", "doneI", &conditional)
    ));
    // The end `go` wrote also asks its count: recorded in default mode, and a strict run's stop
    // at the end where the hook's point does not stop it first (re-pinned, ruling a8).
    for mode in MODES {
        let result = if mode == ReadingMode::Strict {
            &application
        } else {
            value.as_ref().unwrap_or(&application)
        };
        let end = format!(
            "{:?}",
            internal_term(&read, &format!("doneB{{}}({result})"))
        );
        let expected = match (mode, stop) {
            (ReadingMode::Strict, Some(stop)) => (end, vec![], Some(stop)),
            _ => ended_at(end, mode, readings),
        };
        assert_eq!(
            strict_leaves(&run(&read, "go{}()", mode)),
            [expected],
            "{application} {mode:?}"
        );
        // Discarded, only the operand's definedness is read, which differs between the readings
        // wherever one of them gives no value: the declaration excludes none (LP7FIX), so the
        // operand is read as the value is.
        let end = format!(
            "{:?}",
            internal_term(&discarded, &format!("doneI{{}}({})", int(7)))
        );
        let expected = match (mode, stop) {
            (ReadingMode::Strict, Some(stop)) => (end, vec![], Some(stop)),
            _ => ended_at(end, mode, readings),
        };
        assert_eq!(
            strict_leaves(&run(&discarded, "go{}()", mode)),
            [expected],
            "{conditional} {mode:?}"
        );
    }
}

/// A partial `absFloat` (kk:t143-float-special-operands, point abs-zero) and a conditional over
/// `Float`, beside [`SCALARS`]: no `total` declaration speaks for the operand's definedness.
const PARTIAL_ABS: &str = r#"
  hooked-symbol partialAbsFloat{}(SortFloat{}) : SortFloat{} [function{}(), hook{}("FLOAT.abs")]
  hooked-symbol iteFloat{}(SortBool{}, SortFloat{}, SortFloat{}) : SortFloat{}
    [function{}(), total{}(), hook{}("KEQUAL.ite")]
"#;

/// The one rule of every discarded operand: a run reads only its definedness, so it takes a
/// reading (or stops) exactly where some reading of the point leaves the operand with no value.
/// Application is pointwise, so an operand that denotes nothing makes the strict conditional
/// denote nothing, and the conditional's definedness rests on whether the operand has a value
/// at all, never on which. At abs-zero every reading gives `absFloat` of `-0.0` a value (a zero,
/// or under `rest` "some value"), so the discarded operand of a partial `absFloat` neither stops
/// a strict run nor records a reading in default mode (moved: both runs read the point there,
/// as at a step that reads the value), while the same application read for its value is read
/// (strict stops, default records `abs-positive-zero`). The contrast, where some reading gives
/// none, is the discarded `replaceAtBytes` at replaceat-empty-off-range (`letter`: none, `rest`:
/// a value or none) and at bytes-negative-start (`no-value`), which a default-mode run reads and
/// a strict run stops at. The default-mode run records the default: `no-value`, beside
/// `applied-blocks` for the rule that applies with no value; or `description`, under which the
/// operand is `dest` and the conditional the taken branch. Moved: the default-mode run recorded
/// `rest` at replaceat-empty-off-range, then krust's pick `letter` (beside `applied-blocks`)
/// while the row was decided `rest`; it records `description` and steps to the taken branch
/// (cause: KCore's rel44a, a8's value change of 2026-11-29).
#[test]
fn a_discarded_operand_records_a_reading_exactly_where_some_reading_gives_it_no_value() {
    let point = OpenPoint::FLOAT_ABS_ZERO;
    let application = format!("partialAbsFloat{{}}({})", float("-0.0"));
    let conditional = format!(
        r#"iteFloat{{}}(\dv{{SortBool{{}}}}("true"), {}, {application})"#,
        float("1.0")
    );
    let discarded = definition(&format!(
        "{SCALARS}\n{PARTIAL_ABS}\n{}",
        go("go{}()", "doneF", &conditional)
    ));
    let printed = |source: &str| format!("{:?}", internal_term(&discarded, source));
    // Each end `go` wrote also asks its count (re-pinned, ruling a8).
    for mode in MODES {
        assert_eq!(
            strict_leaves(&run(&discarded, "go{}()", mode)),
            [ended_at(
                printed(&format!("doneF{{}}({})", float("1.0"))),
                mode,
                &[]
            )],
            "{conditional} {mode:?}"
        );
    }
    let read = definition(&format!(
        "{SCALARS}\n{PARTIAL_ABS}\n{}",
        go("go{}()", "doneF", &application)
    ));
    let start = format!("{:?}", internal_term(&read, "go{}()"));
    assert_eq!(
        strict_leaves(&run(&read, "go{}()", ReadingMode::Strict)),
        [(start, vec![], Some(OpenPoints::from(point)))],
        "{application} strict"
    );
    assert_eq!(
        strict_leaves(&run(&read, "go{}()", ReadingMode::Default)),
        [ended_at(
            format!(
                "{:?}",
                internal_term(&read, &format!("doneF{{}}({})", float("0.0")))
            ),
            ReadingMode::Default,
            &[(point.parameter_name(), "abs-positive-zero")]
        )],
        "{application} default"
    );
    for (application, point, value) in open_replacements() {
        let reading = default_reading(point);
        let conditional = format!(
            r#"ite{{}}(\dv{{SortBool{{}}}}("true"), {}, lengthBytes{{}}({application}))"#,
            int(7)
        );
        let definition = definition(&format!(
            "{SCALARS}\n{REPLACE_AT}\n{LENGTH_BYTES}\n{}",
            go("go{}()", "doneI", &conditional)
        ));
        let start = format!("{:?}", internal_term(&definition, "go{}()"));
        assert_eq!(
            leaves(&run(&definition, "go{}()", ReadingMode::Strict)),
            [(start, vec![], Some(OpenPoints::from(point)))],
            "{conditional} strict"
        );
        let default = leaves(&run(&definition, "go{}()", ReadingMode::Default));
        if value.is_some() {
            // The reading gives the operand a value, so the conditional is the taken branch.
            let taken = format!(
                "{:?}",
                internal_term(&definition, &format!("doneI{{}}({})", int(7)))
            );
            assert_eq!(
                default,
                [ended_at(
                    taken,
                    ReadingMode::Default,
                    &[(point.parameter_name(), reading)]
                )],
                "{conditional} default"
            );
            continue;
        }
        // The reading gives the operand, and so the conditional, no value: the rule applies at
        // `go()` with a right-hand side that has none, so the step also records `applied-blocks`.
        assert!(
            !default.is_empty()
                && default.iter().all(|leaf| leaf.1
                    == [(point.parameter_name(), reading), APPLIED_BLOCKS]
                    && leaf.2.is_none()),
            "{conditional} default: {default:?}"
        );
    }
}

/// A default-mode run reads each decided default and records it, wherever the default is a
/// reading the run computes: at bytes-negative-start, where `no-value` gives the application
/// none, an answer, `\bottom`; and at replaceat-end-bound, an ordinary default that names a value
/// (`description`); and at replaceat-empty-off-range, whose default `description` gives `dest`.
/// Moved: while replaceat-empty-off-range was decided `rest` the default-mode run took krust's
/// own pick `letter` there, recorded it beside `applied-blocks` and gave no value, and before
/// that took `rest` and split on the unknown definedness; it takes `description` (cause: KCore's
/// rel44a, a8's value change of 2026-11-29; the test was
/// `default_mode_reads_each_decided_default_and_krusts_pick_at_a_rest_row`). At symbols
/// declared `total`: list-off-range's `no-value` at `totalGet(L, 2)` is recorded, and the
/// declaration's one value meets it, so the run has no model (ruling REACH, KCore via a8,
/// 2026-12-05; moved: the declaration was read as excluding it, the application left unevaluated
/// recording only the end's count), and replaceat-end-bound's `description` at
/// `totalReplaceAtBytes`, which gives a value, records it.
#[test]
fn default_mode_reads_each_decided_default() {
    let declarations = format!("{SCALARS}\n{REPLACE_AT}");
    // Where the reading gives the application no value the rule applies at `go()` with a
    // right-hand side that has no value, so the step also records `applied-blocks`. Where it
    // gives a value, the end `go` wrote also records its count (re-pinned, ruling a8).
    let cases = [
        (
            replace_at_of("abcde", -1, "XY"),
            vec![
                (OpenPoint::BYTES_NEGATIVE_START.parameter_name(), "no-value"),
                APPLIED_BLOCKS,
            ],
        ),
        (
            replace_at(1, "xy"),
            vec![
                END_COUNT,
                (
                    OpenPoint::REPLACEAT_END_BOUND.parameter_name(),
                    "description",
                ),
            ],
        ),
    ];
    for (application, readings) in cases {
        let definition = definition(&format!(
            "{declarations}\n{}",
            go("go{}()", "doneB", &application)
        ));
        let default_leaves = leaves(&run(&definition, "go{}()", ReadingMode::Default));
        assert!(
            !default_leaves.is_empty()
                && default_leaves
                    .iter()
                    .all(|leaf| leaf.1 == readings && leaf.2.is_none()),
            "{application} default: {default_leaves:?}"
        );
    }
    {
        let point = OpenPoint::REPLACEAT_EMPTY_OFF_RANGE;
        let application = replace_at_of("abcd", 5, "");
        let definition = definition(&format!(
            "{declarations}\n{}",
            go("go{}()", "doneB", &application)
        ));
        let dest = format!(
            "{:?}",
            internal_term(&definition, &format!("doneB{{}}({})", bytes("abcd")))
        );
        assert_eq!(
            leaves(&run(&definition, "go{}()", ReadingMode::Default)),
            vec![ended_at(
                dest,
                ReadingMode::Default,
                &[(point.parameter_name(), "description")]
            )],
            "{application} default"
        );
    }
    let pair = list(&[1, 2]);
    // The wrapping constructor, the application, and the readings a run records: each end `go`
    // wrote records its count too (re-pinned, ruling a8).
    type TotalCase = (&'static str, String, Vec<(&'static str, &'static str)>);
    let totals: [TotalCase; 2] = [
        (
            "doneK",
            format!("totalGet{{}}({pair}, {})", int(2)),
            vec![(OpenPoint::LIST_OFF_RANGE.parameter_name(), "no-value")],
        ),
        (
            "doneB",
            format!(
                "totalReplaceAtBytes{{}}({}, {}, {})",
                bytes("abc"),
                int(1),
                bytes("xy")
            ),
            vec![
                END_COUNT,
                (
                    OpenPoint::REPLACEAT_END_BOUND.parameter_name(),
                    "description",
                ),
            ],
        ),
    ];
    for (wrap, application, recorded) in totals {
        let definition = totals_definition(wrap, &application);
        let default_leaves = leaves(&run(&definition, "go{}()", ReadingMode::Default));
        assert!(
            !default_leaves.is_empty()
                && default_leaves
                    .iter()
                    .all(|leaf| leaf.1 == recorded && leaf.2.is_none()),
            "{application} default: {default_leaves:?}"
        );
    }
}

/// The regions beside the open points keep their answers: short of the end from a
/// nonnegative index the replaced bytes, in both modes; up to the end from a nonnegative index
/// the point replaceat-end-bound (a strict run stops, a default-mode run takes `description`);
/// at `N >= 1` an end past the length, an end below 0, or a negative index whose end is the
/// length, no value, reading no point of the hook, so the rule applies at `go()` with a
/// right-hand side that has no value, which rule-blocks-with-undefined-result decides: a
/// default-mode run records `applied-blocks` and has no successor, a strict run stops before
/// the step. `BYTES.replaceAtMInt` at the low-bit index `1p8` is the replacement at 1, in both
/// modes, taking no reading (moved: it was refused as an unsupported hook). At `200p8` with
/// `SRC = x` the end is past the length under `unsigned` (201) and below 0 under `signed`
/// (-55): no value under both, so no reading of the signedness, and the same end as the other
/// cases with no value. At `255p8` with `SRC = xy`,
/// `unsigned` gives an end past the length (257), no value, while `signed` gives the start -1
/// with the end 1 in range, the point bytes-negative-start: the answer rests on the
/// signedness, so a strict run stops at bytes-mint-argument-signedness, and a default-mode run
/// takes `unsigned`, records it, and has no successor.
#[test]
fn the_regions_beside_the_open_replacements_keep_their_answers() {
    let declarations = format!("{SCALARS}\n{REPLACE_AT}");
    let within = definition(&format!(
        "{declarations}\n{}",
        go("go{}()", "doneB", &replace_at_of("abcde", 1, "XY"))
    ));
    // Each end `go` wrote asks its count (re-pinned, ruling a8).
    for mode in MODES {
        assert_eq!(
            leaves(&run(&within, "go{}()", mode)),
            [ended_at(
                format!(
                    "{:?}",
                    internal_term(&within, &format!("doneB{{}}({})", bytes("aXYde")))
                ),
                mode,
                &[]
            )],
            "{mode:?}"
        );
    }
    assert_reads_beside(
        &declarations,
        "doneB",
        &replace_at_of("abcd", 2, "XY"),
        OpenPoint::REPLACEAT_END_BOUND,
        "description",
        Pick::Value(bytes("abXY")),
    );
    for application in [
        replace_at(2, "xy"),
        replace_at_of("abcd", 3, "XY"),
        replace_at_of("abcd", -4, "XY"),
        replace_at_of("abcd", -1, "XXXXX"),
        format!(
            "replaceAtBytesMInt{{}}({}, {}, {})",
            bytes("abc"),
            mint("200p8"),
            bytes("x")
        ),
    ] {
        let definition = definition(&format!(
            "{declarations}\n{}",
            go("go{}()", "doneB", &application)
        ));
        assert_eq!(
            leaves(&run(&definition, "go{}()", ReadingMode::Default)),
            [(
                format!("{:?}", internal_term(&definition, "go{}()")),
                vec![APPLIED_BLOCKS],
                None
            )],
            "{application} default"
        );
        assert_stops_at_blocking(&definition, "go{}()");
    }
    let mint_replacement = format!(
        "replaceAtBytesMInt{{}}({}, {}, {})",
        bytes("abc"),
        mint("1p8"),
        bytes("x")
    );
    let definition = definition(&format!(
        "{declarations}\n{}",
        go("go{}()", "doneB", &mint_replacement)
    ));
    for mode in MODES {
        assert_eq!(
            leaves(&run(&definition, "go{}()", mode)),
            [ended_at(
                format!(
                    "{:?}",
                    internal_term(&definition, &format!("doneB{{}}({})", bytes("axc")))
                ),
                mode,
                &[]
            )],
            "{mode:?}"
        );
    }
    assert_reads_beside(
        &declarations,
        "doneB",
        &format!(
            "replaceAtBytesMInt{{}}({}, {}, {})",
            bytes("abc"),
            mint("255p8"),
            bytes("xy")
        ),
        OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS,
        "unsigned",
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
/// successor. A strict run takes no reading of int-pow-negative: the step's definedness is what
/// every reading gives (`V >= 0`, or the opaque atom), and under its negation, which nothing
/// refutes, the rule applies with a right-hand side that has no value, so the run stops before
/// the step at rule-blocks-with-undefined-result (moved: it split, a successor beside a trivial
/// leaf, which took no reading of that parameter though the leaf is final under
/// `undefined-rhs-does-not-block` and not under `applied-blocks`).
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
    // The end `go` wrote also records its count (re-pinned, ruling a8).
    assert_eq!(
        leaves(&run(&definition, start, ReadingMode::Default)),
        [ended_at(
            successor,
            ReadingMode::Default,
            &[("int-pow-negative", "integer-power")]
        )]
    );
    assert_stops_at_blocking(&definition, start);
}

/// [`a_symbolic_power_domain_is_read_only_in_default_mode`] at `SortN`, a sort hooked `INT.Int`
/// under another name (kk:t405-hook-attribute D), with `SortBool` under its own: `INT.pow`
/// computes there, so `1 ^ V` at a negative `V` rests on int-pow-negative as at `SortInt`, and
/// k-rust's ceil equation stating the policy's reading is read only by a default-mode run, which
/// records it. A strict run takes no reading: under the negation of what every reading gives,
/// which nothing refutes, the rule applies with a right-hand side that has no value, and the run
/// stops before the step. Were the point not found at `SortN`, the strict run would read the
/// equation and take the successor resting on the reading, unmarked.
#[test]
fn a_symbolic_power_at_a_sort_hooked_int_under_another_name_is_read_only_in_default_mode() {
    let n = |value: i64| format!(r#"\dv{{SortN{{}}}}("{value}")"#);
    let source = format!(
        r#"[]
module MAIN
  hooked-sort SortN{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  hooked-symbol powN{{}}(SortN{{}}, SortN{{}}) : SortN{{}} [function{{}}(), hook{{}}("INT.pow")]
  hooked-symbol geN{{}}(SortN{{}}, SortN{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.ge"), smt-hook{{}}(">=")]
  hooked-symbol eqN{{}}(SortN{{}}, SortN{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.eq")]
  hooked-symbol orBool{{}}(SortBool{{}}, SortBool{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("BOOL.or")]
  sort SortC{{}} []
  symbol goN{{}}(SortN{{}}) : SortC{{}} [constructor{{}}()]
  symbol doneN{{}}(SortN{{}}) : SortC{{}} [constructor{{}}()]
  axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{R, R}}(
      \ceil{{SortN{{}}, R}}(powN{{}}(I1:SortN{{}}, I2:SortN{{}})),
      \equals{{SortBool{{}}, R}}(
        orBool{{}}(geN{{}}(I2:SortN{{}}, {zero}),
          orBool{{}}(eqN{{}}(I1:SortN{{}}, {one}), eqN{{}}(I1:SortN{{}}, {minus}))),
        \dv{{SortBool{{}}}}("true"))
  )) [simplification{{}}(), {attributes}]
  {rule}
endmodule []
"#,
        zero = n(0),
        one = n(1),
        minus = n(-1),
        attributes = embedded_domains(3082),
        rule = go(
            "goN{}(X:SortN{})",
            "doneN",
            &format!("powN{{}}({}, X:SortN{{}})", n(1))
        ),
    );
    let definition = BackendDefinition::internalize(
        &parse_definition(&source).expect("the definition parses"),
        "MAIN",
    )
    .expect("the definition loads");
    let start = "goN{}(V:SortN{})";
    let successor = format!(
        "{:?}",
        internal_term(
            &definition,
            &format!("doneN{{}}(powN{{}}({}, V:SortN{{}}))", n(1))
        )
    );
    // The end `go` wrote also records its count (re-pinned, ruling a8).
    assert_eq!(
        leaves(&run(&definition, start, ReadingMode::Default)),
        [ended_at(
            successor,
            ReadingMode::Default,
            &[("int-pow-negative", "integer-power")]
        )]
    );
    assert_stops_at_blocking(&definition, start);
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

/// The run from `start` under `constraint` has one leaf, `successor`, reading nothing of the
/// hook, in both modes: the step decided the definedness exactly, splitting on nothing. The end
/// the step wrote asks only its count ([`END_COUNT`]): a default-mode run is stuck there
/// recording it, a strict one stops there (re-recorded, ruling a8; it was stuck with no reading).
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
        let (halted, readings) = match mode {
            ReadingMode::Strict => (
                matches!(
                    leaf.halt_reason,
                    HaltReason::Indeterminate(IndeterminateReason::OpenPoint { points, .. })
                        if points == OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT
                ),
                vec![],
            ),
            _ => (
                matches!(leaf.halt_reason, HaltReason::Stuck),
                vec![END_COUNT],
            ),
        };
        assert!(halted, "{mode:?}: {:#?}", summary(&result));
        assert_eq!(
            leaf.readings()
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>(),
            readings,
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
/// strict one, taking no reading of list-off-range, stops before the step at
/// rule-blocks-with-undefined-result: past the end of `V`, which nothing refutes, the rule may
/// apply with a right-hand side that has no value (moved: it split on the definedness).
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
    assert_eq!(
        leaves(&free(ReadingMode::Strict)),
        [(
            format!("{:?}", internal_term(&definition, "goL{}(V:SortList{})")),
            vec![],
            Some(OpenPoints::from(
                OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT
            ))
        )],
        "strict"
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
/// default mode: a strict run leaves the definedness opaque, and under its negation, which
/// nothing refutes, the rule applies with a right-hand side that has no value, so it stops
/// before the step at rule-blocks-with-undefined-result (moved: it split on the definedness).
/// The definition's own equation is an axiom only without `simplification`: carrying it, it is
/// a claim (kk:t217) at a hooked head that no row of `HOST_HOOK_DOMAINS` decides (`INT.pow` has
/// none), withheld at every site (a8 Q51), so a strict run stops as with no equation read.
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
    let claim = ceil_equation_of_pow(&condition, r#"label{}("user-pow")"#);
    let own = definition(&format!(
        "{}\n{rule}",
        claim.replace("simplification{}(), ", "")
    ));
    // No reading of int-pow-negative; the end `go` wrote asks only its count (re-pinned, ruling
    // a8), while the built-in equation still stops the strict step before it, at the start.
    for mode in MODES {
        assert_eq!(
            leaves(&run(&own, "goI{}(V:SortInt{})", mode)),
            [ended_at(successor.clone(), mode, &[])],
            "{mode:?}"
        );
    }
    let builtin = definition(&format!(
        "{}\n{rule}",
        ceil_equation_of_pow(&condition, &embedded_domains(3082))
    ));
    assert_stops_at_blocking(&builtin, "goI{}(V:SortInt{})");
    let own_claim = definition(&format!("{claim}\n{rule}"));
    assert_stops_at_blocking(&own_claim, "goI{}(V:SortInt{})");
}

/// kk:t208-int-powmod-negative: `^%Int`'s point is answered by int-pow-negative's policy at the
/// same base and exponent, and recorded under its own parameter: a default-mode run applying
/// `1 ^Int -3` and `1 ^%Int -3 5` (and `-1 ^Int -3`, `-1 ^%Int -3 5`) records both parameters at
/// one pick, `integer-power`.
#[test]
fn a_power_and_its_remainder_at_one_base_and_exponent_take_one_pick() {
    for (base, power, remainder) in [(1, 1, 1), (-1, -1, -1)] {
        let definition = definition(&go(
            "go{}()",
            "doneII",
            &format!("{}, {}", pow(base, -3), powmod(base, -3, 5)),
        ));
        // The end `go` wrote also records its count (re-pinned, ruling a8).
        assert_eq!(
            leaves(&run(&definition, "go{}()", ReadingMode::Default)),
            [ended_at(
                format!(
                    "{:?}",
                    internal_term(
                        &definition,
                        &format!("doneII{{}}({}, {})", int(power), int(remainder))
                    )
                ),
                ReadingMode::Default,
                &[
                    ("int-pow-negative", "integer-power"),
                    ("int-powmod-negative", "integer-power")
                ]
            )],
            "{base}"
        );
    }
}

/// A strict run's split at a symbolic power whose open region is feasible: the successor's side,
/// run to its end, keeps the opaque definedness in its path condition, so its end is no decided
/// one (k-rust-fuzz's decided end has no constraint and no variable, `exec::run`). From `goI(V)`,
/// `goI(X) => doneI(0) ensures ⌈1 ^Int X⌉`: the `ensures` is the opaque atom (the ceil equation
/// is read only in default mode), the step's result `doneI(0)` holds no power, and its leaf
/// carries the atom. Where the `ensures` fails the result is emptied by it alone, its right
/// side defined, which blocks under both readings of rule-blocks-with-undefined-result, so the
/// strict step does not stop there. (A right-hand side whose own definedness is the atom, as
/// `doneI(#if true #then 0 #else 1 ^Int X #fi)` is, stops the strict step at that point
/// before the split: [`a_definitions_own_ceil_equation_of_a_power_is_read_in_strict_mode`].)
#[test]
fn a_split_end_keeps_its_opaque_definedness_and_is_no_decided_end() {
    let rule = format!(
        r#"axiom{{}} \rewrites{{SortC{{}}}}(
            \and{{SortC{{}}}}(goI{{}}(X:SortInt{{}}), \top{{SortC{{}}}}()),
            \and{{SortC{{}}}}(doneI{{}}({}), \ceil{{SortInt{{}}, SortC{{}}}}(pow{{}}({}, X:SortInt{{}})))
        ) [label{{}}("go")]"#,
        int(0),
        int(1)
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
    // The end `go` wrote, `doneI(0)`, asks its count, at which the strict run stops there, the
    // end and its path condition kept (re-pinned, ruling a8; it was stuck).
    assert!(
        stopped_at_count(&successor.halt_reason),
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
        read_request(mode, &definition, &[], || {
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
        RequestAnswer::Open(OpenPoint::INT_POW_NEGATIVE.into())
    );
    assert_eq!(request(ReadingMode::Default), read);
}

/// A rule whose right side joins two instances of a cell collection of `type="Set"`, at the open
/// point hook-at-declared-sort. A cell collection's sort is hooked `SET.Set` and so carries the
/// hook's concatenation, under which (the registry's default, `hook-carries`) two sets sharing an
/// element have no union that is a set of them: the join of `<x> 1 </x>` with itself has no value,
/// and the rule that builds it gives no successor there. That is a step with no successor, not a
/// stop: a default-mode run takes the reading and records it; a strict run stops at the step,
/// naming the point; two different instances join in every mode, taking no reading.
mod cell_set_overlap {
    use k_rust_backend::definition::BackendDefinition;
    use k_rust_backend::open_point::{OpenPoint, ReadingMode};
    use k_rust_backend::rewrite::{
        ExecutionOptions, HaltReason, IndeterminateReason, Pattern, execute,
    };
    use k_rust_kore::kore::parser::parse_definition;

    use crate::support::{internal_term, with_constructor_axioms};

    /// A top cell `<t>` holding a command and the cell `<xs>`, whose content is the collection
    /// of `<x>` instances (each holding an `Int`), hooked `SET.Set` as K's compiler writes a
    /// `multiplicity="*" type="Set"` cell; and the rule `join`, at priority 50, which rewrites
    /// `two(I, J)` with an empty collection to `joined` with `<x> I </x> <x> J </x>`.
    const CELLS: &str = r#"
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortCmd{} []
  sort SortXCell{} []
  sort SortXsCell{} []
  sort SortTCell{} []
  hooked-sort SortXCellSet{}
    [hook{}("SET.Set"), unit{}(Lbl'Stop'XCellSet{}()), element{}(LblXCellSetItem{}()),
     concat{}(Lbl'Unds'XCellSet'Unds'{}())]
  hooked-symbol LblXCellSetItem{}(SortXCell{}) : SortXCellSet{}
    [function{}(), hook{}("SET.element")]
  hooked-symbol Lbl'Stop'XCellSet{}() : SortXCellSet{} [function{}(), hook{}("SET.unit")]
  hooked-symbol Lbl'Unds'XCellSet'Unds'{}(SortXCellSet{}, SortXCellSet{}) : SortXCellSet{}
    [element{}(LblXCellSetItem{}()), function{}(), hook{}("SET.concat"), idem{}(),
     unit{}(Lbl'Stop'XCellSet{}())]
  symbol Lbl'-LT-'x'-GT-'{}(SortInt{}) : SortXCell{}
    [cell{}(), constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R}(Val:SortXCell{}, \equals{SortXCell{}, R}(Val:SortXCell{}, Lbl'-LT-'x'-GT-'{}(K0:SortInt{}))) []
  symbol Lbl'-LT-'xs'-GT-'{}(SortXCellSet{}) : SortXsCell{}
    [cell{}(), constructor{}(), functional{}(), injective{}()]
  symbol Lbl'-LT-'t'-GT-'{}(SortCmd{}, SortXsCell{}) : SortTCell{}
    [cell{}(), constructor{}(), functional{}(), injective{}()]
  symbol two{}(SortInt{}, SortInt{}) : SortCmd{} [constructor{}(), functional{}()]
  symbol joined{}() : SortCmd{} [constructor{}(), functional{}()]
  symbol done{}() : SortCmd{} [constructor{}(), functional{}()]
  axiom{} \rewrites{SortTCell{}}(
    \and{SortTCell{}}(\top{SortTCell{}}(),
      Lbl'-LT-'t'-GT-'{}(two{}(I:SortInt{}, J:SortInt{}),
        Lbl'-LT-'xs'-GT-'{}(Lbl'Stop'XCellSet{}()))),
    \and{SortTCell{}}(\top{SortTCell{}}(),
      Lbl'-LT-'t'-GT-'{}(joined{}(),
        Lbl'-LT-'xs'-GT-'{}(Lbl'Unds'XCellSet'Unds'{}(
          LblXCellSetItem{}(Lbl'-LT-'x'-GT-'{}(I:SortInt{})),
          LblXCellSetItem{}(Lbl'-LT-'x'-GT-'{}(J:SortInt{}))))))
  ) [priority{}("50"), label{}("join")]
"#;

    /// The definition of [`CELLS`] beside the rule `fallback`, at priority `priority`, which
    /// rewrites `two(_, _)` to `done` whatever the collection.
    fn definition(priority: u32) -> BackendDefinition {
        let fallback = format!(
            r#"axiom{{}} \rewrites{{SortTCell{{}}}}(
    \and{{SortTCell{{}}}}(\top{{SortTCell{{}}}}(),
      Lbl'-LT-'t'-GT-'{{}}(two{{}}(I:SortInt{{}}, J:SortInt{{}}), XS:SortXsCell{{}})),
    \and{{SortTCell{{}}}}(\top{{SortTCell{{}}}}(),
      Lbl'-LT-'t'-GT-'{{}}(done{{}}(), XS:SortXsCell{{}}))
  ) [priority{{}}("{priority}"), label{{}}("fallback")]"#
        );
        let source = format!("[]\nmodule CELLS\n{CELLS}\n  {fallback}\nendmodule []\n");
        let syntax =
            with_constructor_axioms(parse_definition(&source).expect("the definition parses"));
        BackendDefinition::internalize(&syntax, "CELLS").expect("the definition loads")
    }

    fn int(value: i64) -> String {
        format!(r#"\dv{{SortInt{{}}}}("{value}")"#)
    }

    /// `<t> command </t>` with the collection holding an `<x>` for each of `values`.
    fn top(command: &str, values: &[i64]) -> String {
        let collection = values
            .iter()
            .map(|value| format!("LblXCellSetItem{{}}(Lbl'-LT-'x'-GT-'{{}}({}))", int(*value)))
            .reduce(|left, right| format!("Lbl'Unds'XCellSet'Unds'{{}}({left}, {right})"))
            .unwrap_or_else(|| "Lbl'Stop'XCellSet{}()".into());
        format!("Lbl'-LT-'t'-GT-'{{}}({command}, Lbl'-LT-'xs'-GT-'{{}}({collection}))")
    }

    fn two(left: i64, right: i64) -> String {
        top(&format!("two{{}}({}, {})", int(left), int(right)), &[])
    }

    /// How a leaf halted, as far as these tests tell them apart.
    #[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
    enum Halt {
        /// A step with no successor (`HaltReason::Trivial`), naming its rule.
        Undefined(Option<String>),
        /// The open points of parameters, taking no reading of them.
        Open(k_rust_backend::open_point::OpenPoints),
        /// Any other halt (no rule applies).
        Other,
    }

    /// A leaf: its term as the internal term prints, its readings as (parameter, reading), and
    /// how it halted.
    type Leaf = (String, Vec<(&'static str, &'static str)>, Halt);

    /// The leaves of the run from `initial` in `mode`, sorted.
    fn run(definition: &BackendDefinition, initial: &str, mode: ReadingMode) -> Vec<Leaf> {
        let result = execute(
            definition,
            Pattern {
                term: internal_term(definition, initial),
                constraints: Vec::new(),
            },
            ExecutionOptions {
                reading_mode: mode,
                ..ExecutionOptions::default()
            },
        );
        let mut leaves: Vec<Leaf> = result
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
                        HaltReason::Trivial { rule_id, .. } => Halt::Undefined(rule_id.clone()),
                        HaltReason::Indeterminate(IndeterminateReason::OpenPoint {
                            points,
                            ..
                        }) => Halt::Open(*points),
                        _ => Halt::Other,
                    },
                )
            })
            .collect();
        leaves.sort();
        leaves
    }

    fn printed(definition: &BackendDefinition, source: &str) -> String {
        format!("{:?}", internal_term(definition, source))
    }

    const HOOK_CARRIES: (&str, &str) = ("hook-at-declared-sort", "hook-carries");
    const APPLIED_BLOCKS: (&str, &str) = ("rule-blocks-with-undefined-result", "applied-blocks");
    /// kk:t400-ctor-functional's `one-value`. The join of `<x> 1 </x>` with itself has no value
    /// under `hook-carries` only because its two occurrences are read as one element: that
    /// identity between occurrences holds where `<x> 1 </x>` denotes at most one element, and
    /// `<x>` is a constructor the reader's test selects, its one-value sentence (form F1) written,
    /// so the concatenation's check of equal instances rests on t400's `one-value` (ruling a8:
    /// a site asks the count where its answer turns on identity between occurrences). At
    /// `two(1, 2)` the instances differ by their values, which reads no count.
    const ONE_VALUE: (&str, &str) = ("constructor-term-value-count", "one-value");
    /// kk:t397's `functional-axiom`, asked beside [`ONE_VALUE`]: `<x>` is written
    /// `functional{}()`, so its at most one element holds under either reading, and a default-mode
    /// run that rests on it records the pair (ruling a8, 2026-12-02: the pair comes from the
    /// symbol). So does an end at `done` or `joined`, constructors written `functional{}()`.
    const FUNCTIONAL_AXIOM: (&str, &str) = ("functional-attribute-meaning", "functional-axiom");

    /// `fallback` at `join`'s priority. At `two(1, 1)` the join of `<x> 1 </x>` with itself has
    /// no value under `hook-carries`, so `join` gives no successor, and `fallback`, which
    /// applies beside it, gives `done`: a default-mode run ends at `done` with the collection
    /// empty, recording the reading beside [`ONE_VALUE`]; a strict run stops at the step, at
    /// `two(1, 1)`, naming the
    /// point (kk:t207-hook-result-sort (5), the one point of a cell Set the text leaves open).
    /// At `two(1, 2)` the instances differ and `join` steps in both modes beside `fallback`,
    /// taking no reading of hook-at-declared-sort.
    #[test]
    fn a_join_of_equal_cell_set_instances_has_no_successor_beside_a_rule_that_steps() {
        let definition = definition(50);
        let done = printed(&definition, &top("done{}()", &[]));
        assert_eq!(
            run(&definition, &two(1, 1), ReadingMode::Default),
            [(
                done.clone(),
                vec![ONE_VALUE, FUNCTIONAL_AXIOM, HOOK_CARRIES],
                Halt::Other
            )]
        );
        assert_eq!(
            run(&definition, &two(1, 1), ReadingMode::Strict),
            [(
                printed(&definition, &two(1, 1)),
                vec![],
                Halt::Open(OpenPoint::HOOK_AT_DECLARED_SORT.into())
            )]
        );
        // Each end a rule wrote (`joined` by `join`, `done` by `fallback`) asks its count:
        // recorded in default mode, a strict run's stop at the end (re-pinned, ruling a8). The
        // cell set `join` writes, `<x> 1 </x> <x> 2 </x>`, rests on no reading: at a cell
        // collection's sort K's text states the element and the concatenation of collections
        // with no instance in common (kk:t405-hook-attribute [ruling] A, [ruling.kore] (2),
        // (5); re-recorded, a8 Q74, back from the hook-carries record and strict stop of Q50).
        let ends = [printed(&definition, &top("joined{}()", &[1, 2])), done];
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let mut both = ends
                .iter()
                .map(|end| ended(end.clone(), mode))
                .collect::<Vec<_>>();
            both.sort();
            assert_eq!(run(&definition, &two(1, 2), mode), both, "{mode:?}");
        }
    }

    /// The leaf at `end`, a state a rule wrote, of a run in `mode` that reads nothing before it:
    /// the pair [`ONE_VALUE`] and [`FUNCTIONAL_AXIOM`] recorded in default mode; a strict run's
    /// stop at the end, open at both points of the pair together, either reading sufficing
    /// (kk:t397's and kk:t400's ends: open on both).
    fn ended(end: String, mode: ReadingMode) -> Leaf {
        match mode {
            ReadingMode::Default => (end, vec![ONE_VALUE, FUNCTIONAL_AXIOM], Halt::Other),
            ReadingMode::Strict => (
                end,
                vec![],
                Halt::Open(
                    k_rust_backend::open_point::OpenPoints::of([
                        OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING,
                        OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT,
                    ])
                    .expect("two points"),
                ),
            ),
        }
    }

    /// `fallback` at a priority after `join`'s. At `two(1, 1)` `join`'s left side matches and
    /// its right side has no value under `hook-carries`; under `applied-blocks`, the registry's
    /// default for rule-blocks-with-undefined-result, the applied `join` still blocks
    /// `fallback`, so the configuration has no successor: a default-mode run ends there, at
    /// `join`'s step with no successor, recording both readings beside [`ONE_VALUE`]; a strict
    /// run stops at the step,
    /// naming hook-at-declared-sort. At `two(1, 2)` `join` steps and blocks `fallback` in both
    /// modes, taking no reading.
    #[test]
    fn a_join_of_equal_cell_set_instances_blocks_a_later_rule() {
        let definition = definition(60);
        let start = printed(&definition, &two(1, 1));
        assert_eq!(
            run(&definition, &two(1, 1), ReadingMode::Default),
            [(
                start.clone(),
                vec![ONE_VALUE, FUNCTIONAL_AXIOM, HOOK_CARRIES, APPLIED_BLOCKS],
                Halt::Undefined(Some("join".to_owned()))
            )]
        );
        assert_eq!(
            run(&definition, &two(1, 1), ReadingMode::Strict),
            [(
                start,
                vec![],
                Halt::Open(OpenPoint::HOOK_AT_DECLARED_SORT.into())
            )]
        );
        // The end `join` wrote asks its count (re-pinned, ruling a8). The cell set it writes at
        // distinct instances rests on no reading (kk:t405-hook-attribute [ruling] A,
        // [ruling.kore] (2), (5); re-recorded, a8 Q74, back from Q50's hook-carries record and
        // Q61's strict stop naming hook-at-declared-sort beside
        // rule-blocks-with-undefined-result).
        let joined = printed(&definition, &top("joined{}()", &[1, 2]));
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                run(&definition, &two(1, 2), mode),
                [ended(joined.clone(), mode)],
                "{mode:?}"
            );
        }
    }
}

/// The two places where a set's elements are read as distinct by the Set sort's nilpotence: a
/// set's definedness, which states its elements pairwise different, and a match of a set
/// pattern whose elements the substitution so far makes equal, which fails. At the library's Set
/// sort (`SortSet`, its element declared at `KItem`) the concatenation of sets with an element in
/// common has no value (kk:t35-set-concat-overlap), so both are K's text and take no reading of
/// hook-at-declared-sort. At `SortISet`, whose element is declared at `Int`, that is the reading
/// `hook-carries` of hook-at-declared-sort (kk:t207-hook-result-sort (7)): under `dedup` such a
/// set holds the element once. Where a rule's right-hand side is such a set with no value, the
/// step also reads rule-blocks-with-undefined-result (kk:t03-applied-rule-blocks).
mod set_overlap_readings {
    use std::sync::Arc;

    use k_rust_backend::definition::BackendDefinition;
    use k_rust_backend::open_point::{OpenPoint, ReadingMode};
    use k_rust_backend::rewrite::{ExecutionOptions, Pattern};
    use k_rust_backend::rule::Predicate;
    use k_rust_kore::kore::parser::parse_definition;

    use crate::support::{internal_term, with_constructor_axioms};

    const SETS: &str = r#"
  sort SortKItem{} []
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{})))
      [subsort{SortInt{}, SortKItem{}}()]
  hooked-sort SortSet{}
    [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
  hooked-symbol setUnit{}() : SortSet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol setItem{}(SortKItem{}) : SortSet{} [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{}
    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
  hooked-sort SortISet{}
    [hook{}("SET.Set"), unit{}(isetUnit{}()), element{}(isetItem{}()), concat{}(isetConcat{}())]
  hooked-symbol isetUnit{}() : SortISet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol isetItem{}(SortInt{}) : SortISet{} [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol isetConcat{}(SortISet{}, SortISet{}) : SortISet{}
    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
  sort SortC{} []
  symbol done{}() : SortC{} [constructor{}()]
  symbol pickK{}(SortInt{}, SortSet{}) : SortC{} [constructor{}()]
  symbol pickI{}(SortInt{}, SortISet{}) : SortC{} [constructor{}()]
  symbol mkK{}(SortInt{}, SortInt{}) : SortC{} [constructor{}()]
  symbol mkI{}(SortInt{}, SortInt{}) : SortC{} [constructor{}()]
  symbol builtK{}(SortSet{}) : SortC{} [constructor{}()]
  symbol builtI{}(SortISet{}) : SortC{} [constructor{}()]
  symbol dropK{}(SortSet{}) : SortC{} [constructor{}()]
  symbol dropI{}(SortISet{}) : SortC{} [constructor{}()]
  symbol oneI{}(SortISet{}) : SortC{} [constructor{}()]
  symbol got{}(SortInt{}) : SortC{} [constructor{}()]
  sort SortT{} []
  symbol tag{}(SortInt{}, SortInt{}) : SortT{} [constructor{}()]
  hooked-sort SortTSet{}
    [hook{}("SET.Set"), unit{}(tsetUnit{}()), element{}(tsetItem{}()), concat{}(tsetConcat{}())]
  hooked-symbol tsetUnit{}() : SortTSet{} [function{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol tsetItem{}(SortT{}) : SortTSet{} [function{}(), total{}(), hook{}("SET.element")]
  hooked-symbol tsetConcat{}(SortTSet{}, SortTSet{}) : SortTSet{}
    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
  symbol dropT{}(SortTSet{}) : SortC{} [constructor{}()]
  symbol builtT{}(SortTSet{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(dropT{}(tsetConcat{}(tsetItem{}(tag{}(\dv{SortInt{}}("1"), X:SortInt{})),
      R:SortTSet{})), \top{SortC{}}()),
    builtT{}(R:SortTSet{})) [label{}("drop-t")]
  symbol pairT{}(SortTSet{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(pairT{}(tsetConcat{}(tsetItem{}(tag{}(\dv{SortInt{}}("1"), X:SortInt{})),
      tsetItem{}(tag{}(\dv{SortInt{}}("2"), Y:SortInt{})))), \top{SortC{}}()),
    done{}()) [label{}("pair-t")]
  symbol meetT{}(SortTSet{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(meetT{}(tsetConcat{}(tsetItem{}(tag{}(\dv{SortInt{}}("1"), X:SortInt{})),
      tsetItem{}(tag{}(Y:SortInt{}, \dv{SortInt{}}("2"))))), \top{SortC{}}()),
    done{}()) [label{}("meet-t")]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(dropK{}(setConcat{}(setItem{}(inj{SortInt{}, SortKItem{}}(X:SortInt{})),
      R:SortSet{})), \top{SortC{}}()),
    builtK{}(R:SortSet{})) [label{}("drop-k")]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(dropI{}(isetConcat{}(isetItem{}(X:SortInt{}), R:SortISet{})), \top{SortC{}}()),
    builtI{}(R:SortISet{})) [label{}("drop-i")]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(oneI{}(isetItem{}(X:SortInt{})), \top{SortC{}}()),
    got{}(X:SortInt{})) [label{}("one-i")]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(pickK{}(X:SortInt{}, setConcat{}(setItem{}(inj{SortInt{}, SortKItem{}}(X:SortInt{})),
      setItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))))), \top{SortC{}}()),
    done{}()) [label{}("pick-k")]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(pickI{}(X:SortInt{}, isetConcat{}(isetItem{}(X:SortInt{}),
      isetItem{}(\dv{SortInt{}}("1")))), \top{SortC{}}()),
    done{}()) [label{}("pick-i")]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(mkK{}(X:SortInt{}, Y:SortInt{}), \top{SortC{}}()),
    builtK{}(setConcat{}(setItem{}(inj{SortInt{}, SortKItem{}}(X:SortInt{})),
      setItem{}(inj{SortInt{}, SortKItem{}}(Y:SortInt{}))))) [label{}("mk-k")]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(mkI{}(X:SortInt{}, Y:SortInt{}), \top{SortC{}}()),
    builtI{}(isetConcat{}(isetItem{}(X:SortInt{}), isetItem{}(Y:SortInt{})))) [label{}("mk-i")]
  symbol sameI{}(SortISet{}, SortISet{}) : SortC{} [constructor{}()]
  symbol sameK{}(SortSet{}, SortSet{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(sameI{}(S:SortISet{}, S:SortISet{}), \top{SortC{}}()),
    done{}()) [label{}("same-i")]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(sameK{}(S:SortSet{}, S:SortSet{}), \top{SortC{}}()),
    done{}()) [label{}("same-k")]
"#;

    fn definition() -> BackendDefinition {
        let source = format!("[]\nmodule MAIN\n{SETS}\nendmodule []\n");
        let syntax =
            with_constructor_axioms(parse_definition(&source).expect("the definition parses"));
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
    }

    /// A leaf: its term and constraints, printed, its readings, and the rule and point it stopped
    /// at.
    type Leaf = (
        String,
        Vec<String>,
        Vec<(&'static str, &'static str)>,
        Option<(String, k_rust_backend::open_point::OpenPoints)>,
    );

    fn leaves(result: &k_rust_backend::rewrite::ExecutionResult) -> Vec<Leaf> {
        let mut leaves = result
            .leaves
            .iter()
            .map(|leaf| {
                (
                    format!("{:?}", leaf.pattern.term),
                    leaf.pattern
                        .constraints
                        .iter()
                        .map(|constraint| format!("{constraint:?}"))
                        .collect(),
                    leaf.readings()
                        .iter()
                        .map(|reading| (reading.parameter, reading.reading))
                        .collect(),
                    match &leaf.halt_reason {
                        k_rust_backend::rewrite::HaltReason::Indeterminate(
                            k_rust_backend::rewrite::IndeterminateReason::OpenPoint {
                                rule_id,
                                points,
                                ..
                            },
                        ) => Some((rule_id.to_string(), *points)),
                        _ => None,
                    },
                )
            })
            .collect::<Vec<_>>();
        leaves.sort();
        leaves
    }

    fn run(definition: &BackendDefinition, initial: &str, mode: ReadingMode) -> Vec<Leaf> {
        leaves(&executed(definition, initial, mode))
    }

    fn executed(
        definition: &BackendDefinition,
        initial: &str,
        mode: ReadingMode,
    ) -> k_rust_backend::rewrite::ExecutionResult {
        k_rust_backend::rewrite::execute_with_solver(
            definition,
            Pattern {
                term: internal_term(definition, initial),
                constraints: Vec::new(),
            },
            ExecutionOptions {
                reading_mode: mode,
                ..ExecutionOptions::default()
            },
            &k_rust_backend::smt::NoSolver,
        )
    }

    fn int(value: i64) -> String {
        format!(r#"\dv{{SortInt{{}}}}("{value}")"#)
    }

    const POINT: OpenPoint = OpenPoint::HOOK_AT_DECLARED_SORT;
    const CARRIES: (&str, &str) = ("hook-at-declared-sort", "hook-carries");
    /// The reading a default-mode step takes where its rule applies with a right-hand side that
    /// has no value (kk:t03-applied-rule-blocks).
    const APPLIED_BLOCKS: (&str, &str) = ("rule-blocks-with-undefined-result", "applied-blocks");

    /// A strict stop before the step of `rule` at rule-blocks-with-undefined-result.
    fn blocked(rule: &str) -> Option<(String, k_rust_backend::open_point::OpenPoints)> {
        Some((
            rule.to_owned(),
            OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT.into(),
        ))
    }

    fn printed(definition: &BackendDefinition, source: &str) -> String {
        format!("{:?}", internal_term(definition, source))
    }

    /// The constraints of a strict leaf whose start the run did not show defined: the start's
    /// opaque `\ceil` of the collection `set`, its definedness left open with no reading taken
    /// (a8 Q-C3: no end is shown without the condition it carries).
    fn carried_ceil(definition: &BackendDefinition, set: &str) -> Vec<String> {
        vec![format!(
            "{:?}",
            Predicate::Ceil(internal_term(definition, set))
        )]
    }

    fn sorted(mut leaves: Vec<Leaf>) -> Vec<Leaf> {
        leaves.sort();
        leaves
    }

    /// `pick-i`'s pattern `pickI(X, {X, 1})` against `pickI(1, {1})`: the substitution so far
    /// makes the pattern's set hold `1` twice. Under `hook-carries` that set is `\bottom`, so the
    /// rule does not apply and the run ends at the start, a default-mode run recording the
    /// reading; under `dedup` it is `{1}`, which the subject is. A strict run stops at the step,
    /// naming the point. The contrast: `pick-k`,
    /// the same rule at the library's Set, does not apply in every mode, taking no reading
    /// (kk:t35-set-concat-overlap).
    #[test]
    fn a_set_pattern_the_substitution_makes_repeat_an_element_is_the_point() {
        let definition = definition();
        let initial = format!("pickI{{}}({}, isetItem{{}}({}))", int(1), int(1));
        let start = printed(&definition, &initial);
        let stopped = || Some(("pick-i".to_owned(), POINT.into()));
        assert_eq!(
            run(&definition, &initial, ReadingMode::Strict),
            [(start.clone(), vec![], vec![], stopped())]
        );
        assert_eq!(
            run(&definition, &initial, ReadingMode::Default),
            [(start, vec![], vec![CARRIES], None)]
        );

        let library = format!(
            "pickK{{}}({}, setItem{{}}(inj{{SortInt{{}}, SortKItem{{}}}}({})))",
            int(1),
            int(1)
        );
        let start = printed(&definition, &library);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                run(&definition, &library, mode),
                [(start.clone(), vec![], vec![], None)],
                "{mode:?}"
            );
        }
    }

    /// `same-i`'s nonlinear pattern `sameI(S, S)` against `sameI({1}, {2})` binds `S` to two
    /// written sets of `isetItem`, whose element symbol no sentence gives one value. Refuting the
    /// match decomposes nothing: it claims that the two bindings denote different values
    /// (`TermAttributes::constructor_claimed`), which holds under `hook-carries` of
    /// hook-at-declared-sort and may fail under another reading, where both may denote one
    /// element the interpretation chooses (kk:t207-hook-result-sort; a8 Q50, Q54). So the
    /// refutation is a step that depends on the point: a default-mode run takes and records the
    /// reading and the rule does not apply; a strict run stops at the step, naming the point and
    /// the rule (before the claim was asked, it refuted the match silently and the run ended at
    /// the start). The contrast, the same rule at the library's Set (`same-k`), is refuted in
    /// every mode, taking no reading of the point (kk:t35-set-concat-overlap).
    #[test]
    fn a_nonlinear_pattern_refuted_by_two_cell_sets_values_is_the_point() {
        let definition = definition();
        let initial = format!(
            "sameI{{}}(isetItem{{}}({}), isetItem{{}}({}))",
            int(1),
            int(2)
        );
        let start = printed(&definition, &initial);
        let strict = run(&definition, &initial, ReadingMode::Strict);
        assert_eq!(strict.len(), 1, "{strict:?}");
        assert_eq!(strict[0].0, start);
        assert_eq!(strict[0].1, Vec::<String>::new());
        assert_eq!(strict[0].2, Vec::<(&str, &str)>::new());
        assert_eq!(strict[0].3, Some(("same-i".to_owned(), POINT.into())));
        assert_eq!(
            run(&definition, &initial, ReadingMode::Default),
            [(start, vec![], vec![CARRIES], None)]
        );

        let item = |value| {
            format!(
                "setItem{{}}(inj{{SortInt{{}}, SortKItem{{}}}}({}))",
                int(value)
            )
        };
        let library = format!("sameK{{}}({}, {})", item(1), item(2));
        let start = printed(&definition, &library);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                run(&definition, &library, mode),
                [(start.clone(), vec![], vec![], None)],
                "{mode:?}"
            );
        }
    }

    /// `mk-i` builds `{A, B}` at `SortISet` from `mkI(A, B)`. Under `hook-carries` that set is
    /// defined where `A` and `B` differ, so a default-mode run splits on `A = B`, recording the
    /// reading; under `dedup` it is defined at `A = B` too. A strict run takes no reading of
    /// hook-at-declared-sort: the set's definedness is one opaque `\ceil`. The contrast: `mk-k`
    /// builds the set at the library's Set, where the split on `A = B` is K's text in every
    /// mode, with no reading of that parameter (kk:t35-set-concat-overlap).
    ///
    /// Where the set has no value (`A = B` read, or the opaque `\ceil`'s negation, which nothing
    /// refutes) the rule applies with a right-hand side that has none, which
    /// rule-blocks-with-undefined-result decides: a default-mode run records `applied-blocks` on
    /// both parts, and a strict run stops before the step, naming the rule, and at `SortISet`
    /// hook-at-declared-sort beside it (moved: the strict runs split, and no run recorded
    /// `applied-blocks`). The successor part, `builtI(..)` or
    /// `builtK(..)`, is an end the step wrote, a constructor no sentence gives one value, so a
    /// default-mode run also records its count there ([`END_COUNT`](super::END_COUNT); T400-END,
    /// re-recorded), and the part that stays at the start, which claims no end the step wrote,
    /// records none.
    #[test]
    fn a_set_of_elements_not_shown_distinct_is_defined_under_hook_carries_only() {
        let definition = definition();
        let (a, b) = (
            internal_term(&definition, "A:SortInt{}"),
            internal_term(&definition, "B:SortInt{}"),
        );
        let equal = Predicate::Equals(a, b);
        let distinct = format!("{:?}", Predicate::Not(Arc::new(equal.clone())));
        let equal = format!("{equal:?}");
        let initial = "mkI{}(A:SortInt{}, B:SortInt{})";
        let set = "isetConcat{}(isetItem{}(A:SortInt{}), isetItem{}(B:SortInt{}))";
        let (start, built) = (
            printed(&definition, initial),
            printed(&definition, &format!("builtI{{}}({set})")),
        );
        let read = sorted(vec![
            (
                built,
                vec![distinct.clone()],
                vec![super::END_COUNT, CARRIES, APPLIED_BLOCKS],
                None,
            ),
            (
                start.clone(),
                vec![equal.clone()],
                vec![CARRIES, APPLIED_BLOCKS],
                None,
            ),
        ]);
        assert_eq!(run(&definition, initial, ReadingMode::Default), read);
        // The strict stop names hook-at-declared-sort beside rule-blocks-with-undefined-result:
        // the set's withheld `\ceil` is no condition the start carries, and whether `mk-i`'s
        // right-hand side has a value at `A = B` differs between that point's readings
        // (re-recorded, a8 Q61; was rule-blocks-with-undefined-result alone). At the library's
        // Set below no reading of hook-at-declared-sort is asked.
        let strict = run(&definition, initial, ReadingMode::Strict);
        assert_eq!(
            strict,
            [(
                start,
                vec![],
                vec![],
                Some((
                    "mk-i".to_owned(),
                    // Joint, and so conditional (re-recorded from alternatives, a8 2026-12-04).
                    k_rust_backend::open_point::OpenPoints::joint([
                        POINT,
                        OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT,
                    ])
                    .expect("two points")
                ))
            )]
        );
        // The stop is conditional (a8 2026-12-04, Q61): the step needs hook-at-declared-sort
        // outright, listed first, and rule-blocks-with-undefined-result only where
        // hook-at-declared-sort takes another reading than `hook-carries`, under which the set,
        // and so `mk-i`'s right-hand side, is defined. Neither alternatives (a reading of
        // rule-blocks-with-undefined-result alone does not decide the step) nor plain joint.
        let (_, points) = strict[0].3.as_ref().expect("the strict run stops at mk-i");
        assert_eq!(
            points.kind(),
            Some(k_rust_backend::open_point::OpenPointsKind::Conditional)
        );
        assert_eq!(
            points.conditions().collect::<Vec<_>>(),
            [(
                OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT,
                POINT,
                "hook-carries"
            )]
        );
        assert_eq!(points.needed_outright().collect::<Vec<_>>(), [POINT]);
        assert_eq!(
            points.iter().collect::<Vec<_>>(),
            [POINT, OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT]
        );

        let library = "mkK{}(A:SortInt{}, B:SortInt{})";
        let split = sorted(vec![
            (
                printed(
                    &definition,
                    "builtK{}(setConcat{}(setItem{}(inj{SortInt{}, SortKItem{}}(A:SortInt{})), \
                     setItem{}(inj{SortInt{}, SortKItem{}}(B:SortInt{}))))",
                ),
                vec![distinct],
                vec![super::END_COUNT, APPLIED_BLOCKS],
                None,
            ),
            (
                printed(&definition, library),
                vec![equal],
                vec![APPLIED_BLOCKS],
                None,
            ),
        ]);
        assert_eq!(run(&definition, library, ReadingMode::Default), split);
        assert_eq!(
            run(&definition, library, ReadingMode::Strict),
            [(
                printed(&definition, library),
                vec![],
                vec![],
                blocked("mk-k")
            )]
        );
    }

    /// `drop-i`'s pattern `dropI({X} R)` against `dropI({1, 2})`: under `hook-carries` `X` takes
    /// one element and `R` the other, two successors, a default-mode run recording the reading;
    /// under `dedup` `R` may also hold the element `X` took, so those two are all the solutions
    /// only under `hook-carries`. A strict run stops at the step, naming the point and the rule.
    /// The contrasts: `one-i`'s `oneI({X})` against `oneI({1})` has the one solution in every
    /// reading. Its subject `{1}` is a set of `isetItem`, whose element symbol no sentence gives
    /// one value, so the set's value rests on `hook-carries` of the same point
    /// (kk:t207-hook-result-sort; a8 Q50): a default-mode run takes and records it. A strict run
    /// leaves the set's `\ceil` opaque, but that is the start's own definedness, which the run
    /// carries (`UndefinedInitialInstances`); the step consumes a subterm of its subject, so the
    /// condition it states is implied by the carried one and adds nothing in any reading
    /// (`definedness::element_value_implied`; a8 Q62). So `one-i` applies in both modes, and
    /// what distinguishes it from `drop-i` is the cause: `drop-i`'s set of solutions differs
    /// between the point's readings, `one-i`'s does not. `drop-k`, the frame rule at the
    /// library's Set, gives the two successors in every mode, taking no reading of the point
    /// (kk:t35-set-concat-overlap).
    ///
    /// Each successor is an end the step wrote (`builtI(..)`, `got(..)`, `builtK(..)`), a
    /// constructor no sentence gives one value, so its claim rests on its count (T400-END,
    /// re-recorded): a default-mode run records [`END_COUNT`](super::END_COUNT) there, and a
    /// strict run whose step took no reading of the point (`one-i`'s, `drop-k`'s) reaches the
    /// end and stops there, at the count, naming the rule that wrote it, not at
    /// hook-at-declared-sort.
    #[test]
    fn a_set_pattern_with_a_frame_beside_an_element_is_the_point() {
        let definition = definition();
        let initial = format!(
            "dropI{{}}(isetConcat{{}}(isetItem{{}}({}), isetItem{{}}({})))",
            int(1),
            int(2)
        );
        let start = printed(&definition, &initial);
        let kept = |value| {
            printed(
                &definition,
                &format!("builtI{{}}(isetItem{{}}({}))", int(value)),
            )
        };
        let read = sorted(vec![
            (kept(1), vec![], vec![super::END_COUNT, CARRIES], None),
            (kept(2), vec![], vec![super::END_COUNT, CARRIES], None),
        ]);
        let stopped = || Some(("drop-i".to_owned(), POINT.into()));
        assert_eq!(
            run(&definition, &initial, ReadingMode::Strict),
            [(start.clone(), vec![], vec![], stopped())]
        );
        assert_eq!(run(&definition, &initial, ReadingMode::Default), read);

        let single = format!("oneI{{}}(isetItem{{}}({}))", int(1));
        // The strict leaf carries the start's opaque condition, which its path names.
        let opaque = Predicate::Ceil(internal_term(
            &definition,
            &format!("isetItem{{}}({})", int(1)),
        ));
        let strict = executed(&definition, &single, ReadingMode::Strict);
        assert!(strict.leaves.iter().all(|leaf| leaf.diagnostics.contains(
            &k_rust_backend::diagnostic::BackendDiagnostic::UndefinedInitialInstances {
                definedness: vec![opaque.clone()],
            }
        )));
        assert_eq!(
            leaves(&strict),
            [(
                printed(&definition, &format!("got{{}}({})", int(1))),
                vec![format!("{opaque:?}")],
                vec![],
                Some((
                    "one-i".to_owned(),
                    OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into()
                ))
            )]
        );
        assert_eq!(
            run(&definition, &single, ReadingMode::Default),
            [(
                printed(&definition, &format!("got{{}}({})", int(1))),
                vec![],
                vec![super::END_COUNT, CARRIES],
                None
            )]
        );

        let item = |value| {
            format!(
                "setItem{{}}(inj{{SortInt{{}}, SortKItem{{}}}}({}))",
                int(value)
            )
        };
        let library = format!("dropK{{}}(setConcat{{}}({}, {}))", item(1), item(2));
        // Each end's count: recorded by a default-mode run, a strict one's stop at the end.
        let split = |mode| {
            let (readings, stop) = match mode {
                ReadingMode::Default => (vec![super::END_COUNT], None),
                ReadingMode::Strict => (
                    vec![],
                    Some((
                        "drop-k".to_owned(),
                        k_rust_backend::open_point::OpenPoints::from(
                            OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT,
                        ),
                    )),
                ),
            };
            sorted(
                [1, 2]
                    .map(|value| {
                        (
                            printed(&definition, &format!("builtK{{}}({})", item(value))),
                            vec![],
                            readings.clone(),
                            stop.clone(),
                        )
                    })
                    .to_vec(),
            )
        };
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(run(&definition, &library, mode), split(mode), "{mode:?}");
        }
    }

    /// `matchStates` over `dropI({1, 2})` with the pattern `dropI({X} R)`, `drop-i`'s frame
    /// beside an element, at depth zero: the run takes no step, so only the match reads the
    /// point's overlap. The match is part of the run's answer and reads in the run's mode, apart
    /// from the run. A default run's match takes `hook-carries` and reaches, and the verdict lists
    /// that reading; the run's leaf lists it too (re-recorded, a8 Q47 (b), Q50): the start's set
    /// is of `isetItem`, which no sentence gives one value, so the start's value, which the run
    /// reads of its leaf, rests on the same reading. A strict run's match withholds and leaves the
    /// state undecided. In every mode every other field of the result is the field of the run
    /// without `matchStates`.
    #[test]
    fn a_state_match_of_a_frame_beside_an_element_reads_in_the_run_s_mode() {
        use k_rust_backend::rewrite::{StateMatchOptions, StateMatches, UndecidedMatchReason};

        let definition = definition();
        let pattern = |source: &str| Pattern {
            term: internal_term(&definition, source),
            constraints: Vec::new(),
        };
        let initial = format!(
            "dropI{{}}(isetConcat{{}}(isetItem{{}}({}), isetItem{{}}({})))",
            int(1),
            int(2)
        );
        let start = pattern(&initial);
        let target = pattern("dropI{}(isetConcat{}(isetItem{}(X:SortInt{}), R:SortISet{}))");
        let options = |matching: bool, mode: ReadingMode, proof_agreement: bool| ExecutionOptions {
            max_depth: 0,
            reading_mode: mode,
            match_states: matching.then(|| StateMatchOptions {
                target: target.clone(),
                proof_agreement,
                chain: None,
            }),
            ..ExecutionOptions::default()
        };
        // The run's one leaf, as the run without `matchStates` gives it: the start's value's
        // reading in default mode, where it shows the start defined; a strict run cuts the start
        // at the bound with its definedness open, so the leaf carries the start's `\ceil` of
        // the set (re-recorded, a8 Q-C3: was bare, which claims the start denotes).
        let set = format!(
            "isetConcat{{}}(isetItem{{}}({}), isetItem{{}}({}))",
            int(1),
            int(2)
        );
        let unread = |mode: ReadingMode| {
            let (constraints, readings) = match mode {
                ReadingMode::Default => (vec![], vec![CARRIES]),
                ReadingMode::Strict => (carried_ceil(&definition, &set), vec![]),
            };
            vec![(printed(&definition, &initial), constraints, readings, None)]
        };
        // The matches of a run in `mode`, after checking that the rest of its result is the
        // result without `matchStates`.
        let matched = |mode: ReadingMode, proof_agreement: bool| -> StateMatches {
            let run = |matching| {
                k_rust_backend::rewrite::execute_with_solver(
                    &definition,
                    start.clone(),
                    options(matching, mode, proof_agreement),
                    &k_rust_backend::smt::NoSolver,
                )
            };
            let plain = run(false);
            let mut with = run(true);
            let found = with.state_matches.take().expect("the run matched states");
            assert_eq!(with, plain, "{mode:?}");
            assert_eq!(leaves(&plain), unread(mode), "{mode:?}");
            if mode == ReadingMode::Strict {
                super::assert_names_undefined_start(&definition, &plain, &set);
            }
            found
        };
        let reach_readings = |found: &StateMatches| {
            assert_eq!(found.matched, 1, "{found:?}");
            let reach = found.first_clean_reach.as_ref().expect("a clean reach");
            assert!(found.undecided.is_empty(), "{found:?}");
            reach
                .readings
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>()
        };
        let undecided = |found: &StateMatches| {
            assert_eq!(found.matched, 1, "{found:?}");
            assert!(found.first_clean_reach.is_none() && found.first_dirty_reach.is_none());
            let [entry] = found.undecided.as_slice() else {
                panic!("one undecided state: {found:?}");
            };
            assert_eq!(entry.first.readings, []);
            entry.reason
        };

        // With proof agreement the proof-mode match reads the point in the run's mode too.
        for proof_agreement in [false, true] {
            assert_eq!(
                reach_readings(&matched(ReadingMode::Default, proof_agreement)),
                [CARRIES]
            );
            assert_eq!(
                undecided(&matched(ReadingMode::Strict, proof_agreement)),
                UndecidedMatchReason::UndecidedMatch
            );
        }
    }

    /// `matchStates` over `dropT({tag(2, 5), tag(3, 6)})` at depth zero, where only the match
    /// reads. With the pattern `dropT({tag(1, X)} R)`, `drop-t`'s element beside a frame, the
    /// refutation rests on `hook-carries`: an instance whose `R` holds `tag(1, X)` concatenates
    /// two sets with an element in common, whose value the reading `rest` leaves to the
    /// interpretation, possibly the subject's set
    /// (`a_set_pattern_element_beside_a_frame_no_subject_element_matches_reads_the_point`). So a
    /// default run's match refutes the state and lists the reading among the refutations'
    /// readings, and a strict run's match, which takes no reading, leaves the state
    /// `undecided-match` and refutes nothing, with proof agreement or without. The contrast: the
    /// pattern `builtT(R)` clashes with the state's constructor, which no reading changes, so it
    /// refutes the state in every mode and lists no reading. In every case every other field of
    /// the result is the field of the run without `matchStates`.
    #[test]
    fn a_state_match_refutation_lists_the_readings_it_rests_on() {
        use k_rust_backend::rewrite::{StateMatchOptions, StateMatches, UndecidedMatchReason};

        let definition = definition();
        let pattern = |source: &str| Pattern {
            term: internal_term(&definition, source),
            constraints: Vec::new(),
        };
        let tag =
            |key: i64, value: i64| format!("tsetItem{{}}(tag{{}}({}, {}))", int(key), int(value));
        let initial = format!("dropT{{}}(tsetConcat{{}}({}, {}))", tag(2, 5), tag(3, 6));
        let start = pattern(&initial);
        // The run's leaf: in default mode it records `hook-carries`, on which the value of the
        // start's set of `tsetItem`, whose element no sentence gives one value, rests (a8 Q47 (b),
        // Q50; re-recorded). A strict run takes no reading, so the start's definedness stays
        // open and the leaf the bound cuts carries its `\ceil` of the set (re-recorded, a8 Q-C3:
        // was bare, which claims the start denotes).
        let set = format!("tsetConcat{{}}({}, {})", tag(2, 5), tag(3, 6));
        let unread = |mode: ReadingMode| {
            let (constraints, readings) = match mode {
                ReadingMode::Default => (vec![], vec![CARRIES]),
                ReadingMode::Strict => (carried_ceil(&definition, &set), vec![]),
            };
            vec![(printed(&definition, &initial), constraints, readings, None)]
        };
        let options = |target: &str, matching: bool, mode: ReadingMode, proof_agreement: bool| {
            ExecutionOptions {
                max_depth: 0,
                reading_mode: mode,
                match_states: matching.then(|| StateMatchOptions {
                    target: pattern(target),
                    proof_agreement,
                    chain: None,
                }),
                ..ExecutionOptions::default()
            }
        };
        let matched = |target: &str, mode: ReadingMode, proof_agreement: bool| -> StateMatches {
            let run = |matching: bool| {
                k_rust_backend::rewrite::execute_with_solver(
                    &definition,
                    start.clone(),
                    options(target, matching, mode, proof_agreement),
                    &k_rust_backend::smt::NoSolver,
                )
            };
            let plain = run(false);
            let mut with = run(true);
            let found = with.state_matches.take().expect("the run matched states");
            assert_eq!(with, plain, "{target} {mode:?}");
            assert_eq!(leaves(&plain), unread(mode), "{target} {mode:?}");
            if mode == ReadingMode::Strict {
                super::assert_names_undefined_start(&definition, &plain, &set);
            }
            found
        };
        let refuted = |found: &StateMatches| {
            assert_eq!((found.matched, found.refuted), (1, 1), "{found:?}");
            assert!(found.undecided.is_empty(), "{found:?}");
            assert_eq!(found.count_readings.dirty_reaches, []);
            assert_eq!(found.count_readings.matched, found.count_readings.refuted);
            found
                .count_readings
                .refuted
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>()
        };

        let undecided = |found: &StateMatches| {
            assert_eq!((found.matched, found.refuted), (1, 0), "{found:?}");
            assert!(found.count_readings.is_empty(), "{found:?}");
            let [entry] = found.undecided.as_slice() else {
                panic!("one undecided state: {found:?}");
            };
            assert_eq!(entry.first.readings, []);
            (entry.reason, entry.count)
        };

        let frame = format!(
            "dropT{{}}(tsetConcat{{}}(tsetItem{{}}(tag{{}}({}, X:SortInt{{}})), R:SortTSet{{}}))",
            int(1)
        );
        for proof_agreement in [false, true] {
            assert_eq!(
                refuted(&matched(&frame, ReadingMode::Default, proof_agreement)),
                [CARRIES]
            );
            assert_eq!(
                undecided(&matched(&frame, ReadingMode::Strict, proof_agreement)),
                (UndecidedMatchReason::UndecidedMatch, 1)
            );
        }

        let clash = "builtT{}(R:SortTSet{})";
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(refuted(&matched(clash, mode, false)), [], "{mode:?}");
        }
    }

    /// `mk-i` from `mkI(1, 2)` writes `builtI({1, 2})`, a set at `SortISet` whose element
    /// symbol has no one-value sentence (F1), so its value rests on `hook-carries`: a strict run
    /// withholds it, the right-hand side may have no value, and the step stops at `mk-i` naming
    /// hook-at-declared-sort and rule-blocks-with-undefined-result (a8 Q61). Where the start's
    /// constraints carry `\ceil(builtI({1, 2}))` as a conjunct of its own, the right-hand side's
    /// definedness is that carried condition, which adds nothing in any reading, and the step
    /// does not stop at either point (a8 Q62). The contrast differs only in that `\ceil`
    /// sitting under a predicate `\or` beside another set's: `\or(\ceil(a), \ceil(b))` holds
    /// where `b` is defined and `a` is not, so it carries no `\ceil` of `a`, and the step
    /// stops as with nothing carried (a8 Q69). The walk's term-`\and` guard is pinned where the
    /// shape can be built (`a_set_ceil_is_implied_along_application_arguments_and_not_through_a_term_and`,
    /// the crate's unit tests): carried here, `\ceil(\and(builtI({1, 2}), Z))` was normalized to
    /// `Z = builtI({1, 2})` before the step, and the run reached the end.
    #[test]
    fn a_withheld_set_ceil_is_implied_only_by_a_carried_conjunct() {
        let definition = definition();
        let initial = format!("mkI{{}}({}, {})", int(1), int(2));
        let set = |left: i64, right: i64| {
            format!(
                "builtI{{}}(isetConcat{{}}(isetItem{{}}({}), isetItem{{}}({})))",
                int(left),
                int(right)
            )
        };
        let ceil = |term: &str| format!("\\ceil{{SortC{{}}, SortC{{}}}}({term})");
        let predicate = |source: &str| {
            definition
                .admit_unverified(
                    &k_rust_kore::kore::parser::parse_pattern(source).expect("parses"),
                    &[],
                )
                .internalize_predicate()
                .expect("internalizes")
                .0
        };
        let strict_from = |constraints: Vec<Predicate>| {
            leaves(&k_rust_backend::rewrite::execute_with_solver(
                &definition,
                Pattern {
                    term: internal_term(&definition, &initial),
                    constraints,
                },
                ExecutionOptions {
                    reading_mode: ReadingMode::Strict,
                    ..ExecutionOptions::default()
                },
                &k_rust_backend::smt::NoSolver,
            ))
        };
        // Joint, and so conditional (re-recorded from alternatives, a8 2026-12-04).
        let both = k_rust_backend::open_point::OpenPoints::joint([
            POINT,
            OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT,
        ])
        .expect("two points");
        let stopped_at_mk = |leaves: &[Leaf]| {
            leaves
                .iter()
                .any(|(_, _, _, stop)| *stop == Some(("mk-i".to_owned(), both)))
        };
        let bare = strict_from(Vec::new());
        assert!(stopped_at_mk(&bare), "{bare:#?}");
        // The step reaches the end it wrote, which stops at its own count
        // (constructor-term-value-count, naming `mk-i`), at neither point of the step.
        let carried = strict_from(vec![predicate(&ceil(&set(1, 2)))]);
        let end = printed(&definition, &set(1, 2));
        assert_eq!(
            carried
                .iter()
                .map(|(term, _, _, stop)| (term.clone(), stop.clone()))
                .collect::<Vec<_>>(),
            [(
                end,
                Some((
                    "mk-i".to_owned(),
                    OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into()
                ))
            )],
            "{carried:#?}"
        );
        let disjoined = strict_from(vec![predicate(&format!(
            "\\or{{SortC{{}}}}({}, {})",
            ceil(&set(1, 2)),
            ceil(&set(3, 4))
        ))]);
        assert!(stopped_at_mk(&disjoined), "{disjoined:#?}");
    }

    /// A proof whose start holds a set whose value rests on `hook-carries` (a8 Q69, part 1).
    /// `keep-i` takes `keepI({1, 2})` to `done()`, binding the set whole, so the step owes
    /// nothing the start does not carry. The start's left-hand side denotes its defined instances
    /// only: a strict proof, which withholds the reading, leaves the start's definedness the
    /// opaque `\ceil` of the set, and proves `keepI({1, 2}) => done()` where that holds, reported
    /// with the condition (`start_defined_where`); a default proof takes the reading, records it,
    /// and has no condition left. A refutation exists only where the start is defined:
    /// `keepI({1, 2}) => got(0)` ends stuck at `done()`, which a default proof reports (recording
    /// `hook-carries`), and a strict proof leaves `open(hook-at-declared-sort)`, taking no reading.
    /// The contrast differs only in the set's sort: at the library's `Set`, whose value rests on
    /// no reading, the strict refutation stands and no condition is left.
    #[test]
    fn a_proof_holds_where_its_start_is_defined_and_a_refutation_asks_the_withheld_reading() {
        use k_rust_backend::proof::{ProofLeafOutcome, ProofOptions, ProofStatus, prove_claim};
        let claims = r#"
  alias weakAlwaysFinally{S}(S) : S where weakAlwaysFinally{S}(@X:S) := @X:S []
  symbol keepI{}(SortISet{}) : SortC{} [constructor{}()]
  symbol keepK{}(SortSet{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(keepI{}(S:SortISet{}), \top{SortC{}}()), done{}()) [label{}("keep-i")]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(keepK{}(S:SortSet{}), \top{SortC{}}()), done{}()) [label{}("keep-k")]
  claim{} \implies{SortC{}}(
    \and{SortC{}}(keepI{}(isetConcat{}(isetItem{}(\dv{SortInt{}}("1")),
      isetItem{}(\dv{SortInt{}}("2")))), \top{SortC{}}()),
    weakAlwaysFinally{SortC{}}(done{}())) [label{}("keep-i-done")]
  claim{} \implies{SortC{}}(
    \and{SortC{}}(keepI{}(isetConcat{}(isetItem{}(\dv{SortInt{}}("1")),
      isetItem{}(\dv{SortInt{}}("2")))), \top{SortC{}}()),
    weakAlwaysFinally{SortC{}}(got{}(\dv{SortInt{}}("0")))) [label{}("keep-i-got")]
  claim{} \implies{SortC{}}(
    \and{SortC{}}(keepK{}(setConcat{}(setItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))),
      setItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2"))))), \top{SortC{}}()),
    weakAlwaysFinally{SortC{}}(got{}(\dv{SortInt{}}("0")))) [label{}("keep-k-got")]
"#;
        let source = format!("[]\nmodule MAIN\n{SETS}\n{claims}\nendmodule []\n");
        let syntax =
            with_constructor_axioms(parse_definition(&source).expect("the definition parses"));
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
        let prove = |label: &str, mode: ReadingMode| {
            let claim = definition
                .reachability_claims()
                .iter()
                .find(|claim| claim.attributes.label.as_deref() == Some(label))
                .expect("the claim exists");
            prove_claim(
                &definition,
                claim,
                &[],
                ProofOptions {
                    reading_mode: mode,
                    ..ProofOptions::default()
                },
                &k_rust_backend::smt::NoSolver,
            )
            .expect("the proof runs")
        };
        let readings = |result: &k_rust_backend::proof::ProofResult| {
            result
                .readings
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>()
        };
        let carries = CARRIES;

        let strict = prove("keep-i-done", ReadingMode::Strict);
        assert_eq!(strict.status, ProofStatus::Proven, "{strict:#?}");
        assert_eq!(readings(&strict), [], "{strict:#?}");
        assert!(
            matches!(strict.start_defined_where.as_slice(), [Predicate::Ceil(_)]),
            "{strict:#?}"
        );
        let default = prove("keep-i-done", ReadingMode::Default);
        assert_eq!(default.status, ProofStatus::Proven, "{default:#?}");
        assert_eq!(readings(&default), [carries], "{default:#?}");
        assert_eq!(default.start_defined_where, [], "{default:#?}");

        let refuted = |result: &k_rust_backend::proof::ProofResult| {
            result
                .leaves
                .iter()
                .any(|leaf| matches!(leaf.outcome, ProofLeafOutcome::Stuck))
        };
        let default = prove("keep-i-got", ReadingMode::Default);
        assert!(
            matches!(default.status, ProofStatus::Failed | ProofStatus::Disproved),
            "{default:#?}"
        );
        assert!(refuted(&default), "{default:#?}");
        assert_eq!(readings(&default), [carries], "{default:#?}");
        let strict = prove("keep-i-got", ReadingMode::Strict);
        assert_eq!(strict.status, ProofStatus::Indeterminate, "{strict:#?}");
        assert!(!refuted(&strict), "{strict:#?}");
        // Without a solver the strict `done()` state, carrying the start's opaque `\ceil`, is
        // not shown to have an instance (`Emptiness`), so no stuck leaf is graded and the
        // refutation's own ask (`answer_start_definedness`) is not reached here; either way
        // the strict proof refutes nothing that rests on the withheld reading.
        assert!(
            strict.leaves.iter().any(|leaf| matches!(
                &leaf.outcome,
                ProofLeafOutcome::Indeterminate(
                    k_rust_backend::proof::ProofIndeterminateReason::Simplification(
                        k_rust_backend::simplify::SimplificationError::OpenPoint { points, .. }
                    )
                ) if *points == k_rust_backend::open_point::OpenPoints::from(POINT)
            ) || matches!(
                &leaf.outcome,
                ProofLeafOutcome::Indeterminate(
                    k_rust_backend::proof::ProofIndeterminateReason::Emptiness(..)
                )
            )),
            "{strict:#?}"
        );
        assert!(!strict.start_defined_where.is_empty(), "{strict:#?}");

        let library = prove("keep-k-got", ReadingMode::Strict);
        assert!(
            matches!(library.status, ProofStatus::Failed | ProofStatus::Disproved),
            "{library:#?}"
        );
        assert!(refuted(&library), "{library:#?}");
        assert_eq!(library.start_defined_where, [], "{library:#?}");
    }

    /// [`SETS`] and a path into `drop-i` whose first step reads a parameter: `start` takes
    /// `startI(S)` to `holdI(S, [1, 2][-1 <- 9])`, a `LIST.update` from a negative index, in
    /// kk:t356-list-off-range's from-end band (4), the open point list-off-range; and `hold`
    /// takes `holdI(S, L)` to `dropI(S)`.
    const FROM_END: &str = r#"
  hooked-sort SortList{}
    [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
  hooked-symbol listUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
  hooked-symbol listItem{}(SortKItem{}) : SortList{} [function{}(), total{}(), hook{}("LIST.element")]
  hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{}
    [function{}(), total{}(), hook{}("LIST.concat"), assoc{}()]
  hooked-symbol listUpdate{}(SortList{}, SortInt{}, SortKItem{}) : SortList{}
    [function{}(), hook{}("LIST.update")]
  symbol startI{}(SortISet{}) : SortC{} [constructor{}()]
  symbol holdI{}(SortISet{}, SortList{}) : SortC{} [constructor{}()]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(startI{}(S:SortISet{}), \top{SortC{}}()),
    holdI{}(S:SortISet{}, listUpdate{}(listConcat{}(
      listItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))),
      listItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2")))),
      \dv{SortInt{}}("-1"), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("9"))))) [label{}("start")]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(holdI{}(S:SortISet{}, L:SortList{}), \top{SortC{}}()),
    dropI{}(S:SortISet{})) [label{}("hold")]
"#;

    /// Under list-off-range's default `no-value`, `start` has no successor from
    /// `startI({1, 2, 3})` (`[1, 2][-1 <- 9]` has no value): a default run stays there, recording
    /// it beside `applied-blocks` (`start` applies there with no value). Each count lists the readings of the states it counts that have no entry of their own.
    /// A default run of `dropI({1, 2, 3})`, whose one step, `drop-i`, takes `hook-carries`, the
    /// registry's decided default, gives three states at depth one, `builtI` of each pair, on a
    /// prefix that is clean. `drop-i` wrote each `builtI(..)`, a constructor no sentence gives one
    /// value, so each end records [`END_COUNT`](super::END_COUNT) beside `hook-carries`, and a
    /// match that counts one of them as one reached state rests on that count too, the start,
    /// which no step wrote, owing nothing. With `builtI({X} R)` the first is `firstCleanReach`,
    /// listing `hook-carries` and the count on its entry, matching stops there (two states
    /// matched, the refutation at depth zero taking no reading), no reach is dirty and no count
    /// lists a reading. (Moved: these were the test's dirty reaches, from when every reading, a
    /// decided one too, left a prefix unclean.) With the pattern `builtI({7} R)` each state at
    /// depth one is refuted under `hook-carries` (an instance whose `R` holds `7` concatenates
    /// two sets with an element in common) and the count, so `refuted` and `matched` list both,
    /// once, over four refutations, and with no dirty reach `dirtyReaches` lists nothing. In
    /// every case every other field of the result is the field of the run without
    /// `matchStates`.
    #[test]
    fn a_state_match_count_lists_the_readings_of_the_states_it_counts_without_an_entry() {
        use k_rust_backend::rewrite::{CountReadings, StateMatchOptions, StateMatches};

        let definition = {
            let source = format!("[]\nmodule MAIN\n{SETS}\n{FROM_END}\nendmodule []\n");
            let syntax =
                with_constructor_axioms(parse_definition(&source).expect("the definition parses"));
            BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
        };
        let pattern = |source: &str| Pattern {
            term: internal_term(&definition, source),
            constraints: Vec::new(),
        };
        let set = |values: &[i64]| {
            let items = values
                .iter()
                .map(|value| format!("isetItem{{}}({})", int(*value)))
                .collect::<Vec<_>>();
            items[1..].iter().fold(items[0].clone(), |set, item| {
                format!("isetConcat{{}}({set}, {item})")
            })
        };
        let options = |target: &str, matching: bool, proof_agreement: bool| ExecutionOptions {
            match_states: matching.then(|| StateMatchOptions {
                target: pattern(target),
                proof_agreement,
                chain: None,
            }),
            ..ExecutionOptions::default()
        };
        // The matches of a default run from `dropI(values)`, after checking that the rest of its
        // result is the result without `matchStates` and that every leaf took `hook-carries`.
        let matched = |values: &[i64], target: &str, proof_agreement: bool| -> StateMatches {
            let start = pattern(&format!("dropI{{}}({})", set(values)));
            let run = |matching: bool| {
                k_rust_backend::rewrite::execute_with_solver(
                    &definition,
                    start.clone(),
                    options(target, matching, proof_agreement),
                    &k_rust_backend::smt::NoSolver,
                )
            };
            let plain = run(false);
            let mut with = run(true);
            let found = with.state_matches.take().expect("the run matched states");
            assert_eq!(with, plain, "{target}");
            assert!(
                leaves(&plain)
                    .iter()
                    .all(|leaf| leaf.2 == [super::END_COUNT, CARRIES] && leaf.3.is_none()),
                "{target}: {:?}",
                leaves(&plain)
            );
            found
        };
        let listed = |readings: &[k_rust_backend::open_point::ParameterReading]| {
            readings
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>()
        };
        let frame = "builtI{}(isetConcat{}(isetItem{}(X:SortInt{}), R:SortISet{}))";
        let apart = format!(
            "builtI{{}}(isetConcat{{}}(isetItem{{}}({}), R:SortISet{{}}))",
            int(7)
        );

        // Under the registry's default `no-value`, `start` has no successor: a default run
        // stays at `startI({1, 2, 3})`, recording it, and `applied-blocks`, since `start` then
        // applies there with a right-hand side that has no value. Before them it records
        // `hook-carries`, on which the value of the set of `isetItem` the step reads rests
        // (a8 Q47 (b), Q50; re-recorded).
        let start = format!("startI{{}}({})", set(&[1, 2, 3]));
        assert_eq!(
            leaves(&k_rust_backend::rewrite::execute_with_solver(
                &definition,
                pattern(&start),
                ExecutionOptions::default(),
                &k_rust_backend::smt::NoSolver,
            )),
            [(
                printed(&definition, &start),
                vec![],
                vec![CARRIES, ("list-off-range", "no-value"), APPLIED_BLOCKS],
                None
            )]
        );

        for proof_agreement in [false, true] {
            let found = matched(&[1, 2, 3], frame, proof_agreement);
            assert_eq!(
                (found.matched, found.refuted, found.dirty_reaches),
                (2, 1, 0),
                "{found:?}"
            );
            assert!(found.first_dirty_reach.is_none() && found.undecided.is_empty());
            let first = found.first_clean_reach.as_ref().expect("a clean reach");
            assert_eq!(
                (first.depth, listed(&first.readings)),
                (1, vec![super::END_COUNT, CARRIES])
            );
            assert_eq!(found.count_readings, CountReadings::default());

            let found = matched(&[1, 2, 3], &apart, proof_agreement);
            assert_eq!(
                (found.matched, found.refuted, found.dirty_reaches),
                (4, 4, 0),
                "{found:?}"
            );
            assert!(found.first_dirty_reach.is_none() && found.undecided.is_empty());
            assert_eq!(
                listed(&found.count_readings.refuted),
                [super::END_COUNT, CARRIES]
            );
            assert_eq!(
                listed(&found.count_readings.matched),
                [super::END_COUNT, CARRIES]
            );
            assert_eq!(found.count_readings.dirty_reaches, []);
        }
    }

    /// [`FROM_END`]'s `hold` takes `holdI({1, 2, 3}, .List)` to `dropI({1, 2, 3})`, writing
    /// `dropI(..)`, a constructor no sentence gives one value, and reading nothing else. Matched
    /// against `dropI(S)` with the depth bounded at one, the run's start is refuted, reading
    /// nothing, and the state at depth one, the bound's end, matches. Counting it as one reached
    /// state rests on how many elements `dropI({1, 2, 3})` denotes, which the path's step wrote
    /// (kk:t400-ctor-functional): a default run's end records [`END_COUNT`](super::END_COUNT), and
    /// its match lists it on `firstCleanReach`; a strict run's end carries the open point on its
    /// bound, and its match, which takes no reading, leaves the state `undecided-match`. The
    /// contrast differs only in that cause: from `dropI({1, 2, 3})` itself, at depth zero, the
    /// state no step wrote owes nothing, and it reaches the target in both modes, listing no
    /// reading. In every case every other field of the result is the field of the run without
    /// `matchStates`.
    #[test]
    fn a_state_match_reaches_a_written_state_under_its_count_and_a_started_one_under_none() {
        use k_rust_backend::rewrite::{
            CountReadings, HaltReason, IndeterminateReason, StateMatchOptions, StateMatches,
            UndecidedMatchReason,
        };

        let definition = {
            let source = format!("[]\nmodule MAIN\n{SETS}\n{FROM_END}\nendmodule []\n");
            let syntax =
                with_constructor_axioms(parse_definition(&source).expect("the definition parses"));
            BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
        };
        let pattern = |source: &str| Pattern {
            term: internal_term(&definition, source),
            constraints: Vec::new(),
        };
        let set = format!(
            "isetConcat{{}}(isetConcat{{}}(isetItem{{}}({}), isetItem{{}}({})), isetItem{{}}({}))",
            int(1),
            int(2),
            int(3)
        );
        let held = format!("holdI{{}}({set}, listUnit{{}}())");
        let dropped = format!("dropI{{}}({set})");
        let target = "dropI{}(S:SortISet{})";
        // The run from `start` to `depth` in `mode`, and its matches against `target`, after
        // checking that the rest of its result is the result without `matchStates`.
        let run = |start: &str, depth: u64, mode: ReadingMode| {
            let options = |matching: bool| ExecutionOptions {
                max_depth: depth,
                reading_mode: mode,
                match_states: matching.then(|| StateMatchOptions {
                    target: pattern(target),
                    proof_agreement: false,
                    chain: None,
                }),
                ..ExecutionOptions::default()
            };
            let run = |matching: bool| {
                k_rust_backend::rewrite::execute_with_solver(
                    &definition,
                    pattern(start),
                    options(matching),
                    &k_rust_backend::smt::NoSolver,
                )
            };
            let plain = run(false);
            let mut with = run(true);
            let found: StateMatches = with.state_matches.take().expect("the run matched states");
            assert_eq!(with, plain, "{mode:?}");
            (plain, found)
        };
        let listed = |readings: &[k_rust_backend::open_point::ParameterReading]| {
            readings
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>()
        };
        let reach_readings = |found: &StateMatches| {
            assert!(found.undecided.is_empty() && found.first_dirty_reach.is_none());
            assert_eq!(found.count_readings, CountReadings::default());
            let reach = found.first_clean_reach.as_ref().expect("a clean reach");
            listed(&reach.readings)
        };

        // Default: the end records the count, and the reach lists it. Both also take
        // `hook-carries`, on which the value of the set of `isetItem` rests (a8 Q47 (b), Q50;
        // re-recorded).
        let (result, found) = run(&held, 1, ReadingMode::Default);
        assert_eq!(
            leaves(&result),
            [(
                printed(&definition, &dropped),
                vec![],
                vec![super::END_COUNT, CARRIES],
                None
            )]
        );
        assert_eq!((found.matched, found.refuted), (2, 1));
        assert_eq!(reach_readings(&found), [super::END_COUNT, CARRIES]);

        // Strict: the bound carries the open point, and the match is left undecided. The end
        // came by a step from a start whose definedness the run left open, so it is cut there
        // with the start's `\ceil` of the set, which that step's successor carries.
        let (result, found) = run(&held, 1, ReadingMode::Strict);
        let [leaf] = result.leaves.as_slice() else {
            panic!("one leaf");
        };
        assert_eq!(
            leaf.pattern
                .constraints
                .iter()
                .map(|constraint| format!("{constraint:?}"))
                .collect::<Vec<_>>(),
            carried_ceil(&definition, &set)
        );
        assert!(
            matches!(
                leaf.halt_reason,
                HaltReason::DepthBound {
                    open: Some(IndeterminateReason::OpenPoint { points, .. })
                } if points == OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT
            ),
            "{:?}",
            leaf.halt_reason
        );
        assert_eq!((found.matched, found.refuted), (2, 1));
        assert!(found.first_clean_reach.is_none());
        assert!(found.count_readings.is_empty());
        let [entry] = found.undecided.as_slice() else {
            panic!("one undecided state");
        };
        // The state's existence rests on `hook-carries` before its count (a8 Q60): a strict
        // match takes no reading of it, so the state is not shown to exist (re-recorded; was
        // `undecided-match` while the set's value claim leaked into strict work).
        assert_eq!(
            (entry.reason, entry.count, entry.first.depth),
            (UndecidedMatchReason::NotCeilFree, 1, 1)
        );
        assert_eq!(entry.first.readings, []);

        // The contrast: the start owes no count. A default run reaches it under `hook-carries`
        // alone, without the count, which shows the start defined, so its leaf carries no
        // condition; a strict run's leaf carries no stop, but the start's definedness, which
        // it takes no reading to show, stays open: the bound cuts the start with its `\ceil` of
        // the set as a stuck start keeps it (re-recorded, a8 Q-C3: was bare, which claims the
        // start denotes). Its match is left `not-ceil-free` by the set alone.
        let (result, found) = run(&dropped, 0, ReadingMode::Default);
        assert_eq!(
            leaves(&result),
            [(printed(&definition, &dropped), vec![], vec![CARRIES], None)]
        );
        assert_eq!((found.matched, found.refuted), (1, 0));
        assert_eq!(reach_readings(&found), [CARRIES]);
        let (result, found) = run(&dropped, 0, ReadingMode::Strict);
        assert_eq!(
            leaves(&result),
            [(
                printed(&definition, &dropped),
                carried_ceil(&definition, &set),
                vec![],
                None
            )]
        );
        assert_eq!((found.matched, found.refuted), (1, 0));
        let [entry] = found.undecided.as_slice() else {
            panic!("one undecided state");
        };
        assert_eq!(
            (entry.reason, entry.count, entry.first.depth),
            (UndecidedMatchReason::NotCeilFree, 1, 0)
        );
    }

    /// [`FROM_END`]'s path from `holdI({1, 2, 3}, .List)` through `hold` to `dropI({1, 2, 3})`,
    /// with the depth bounded at one, matched against the chain `holdI(S, L)` then `dropI(S)`,
    /// `S` shared. The chain completes at the state at depth one, which its completion reports
    /// as reached and matched by the last step, so it counts that state as one reached state and
    /// rests on how many elements `dropI({1, 2, 3})` denotes, which the path's step wrote
    /// (kk:t400-ctor-functional), as a state match does: a default run's completion lists
    /// [`END_COUNT`](super::END_COUNT), the reading the end records; a strict run's takes none,
    /// its end carrying the open point on its bound, and the completion is undecided
    /// (`undecided-match`) at the last step, with the shared value. The first step matched the
    /// start, which reports nothing as reached and asks nothing. The contrast differs only in
    /// that cause: from `dropI({1, 2, 3})` itself, at depth zero, with the chain `dropI(S)` then
    /// `dropI(S)`, both steps match the start, which no step wrote, so it owes nothing (T400-BOUND),
    /// and the chain completes there in both modes, listing no reading. In every case every
    /// other field of the result is the field of the run without `matchStates`.
    #[test]
    fn a_chain_completes_at_a_written_state_under_its_count_and_at_a_started_one_under_none() {
        chain_through_a_written_end(
            "I",
            &[super::END_COUNT, CARRIES],
            OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into(),
        );
    }

    /// A path to a functional end: `holdF(S, L)` steps through `hold-f` to `dropF(S)`, a constructor
    /// written `functional{}()`.
    const FUNCTIONAL_END: &str = r#"
  symbol holdF{}(SortISet{}, SortList{}) : SortC{} [constructor{}()]
  symbol dropF{}(SortISet{}) : SortC{} [constructor{}(), functional{}()]
  axiom{} \rewrites{SortC{}}(
    \and{SortC{}}(holdF{}(S:SortISet{}, L:SortList{}), \top{SortC{}}()),
    dropF{}(S:SortISet{})) [label{}("hold-f")]
"#;

    /// [`a_chain_completes_at_a_written_state_under_its_count_and_at_a_started_one_under_none`]
    /// at [`FUNCTIONAL_END`]'s path from `holdF({1, 2, 3}, .List)` to `dropF({1, 2, 3})`, with
    /// the chain `holdF(S, L)` then `dropF(S)`. `dropF` is written `functional{}()`, so how many
    /// elements `dropF({1, 2, 3})` denotes rests on the pair, kk:t400-ctor-functional's
    /// `one-value` or kk:t397's `functional-axiom`, either sufficing (ruling a8, 2026-12-02: the
    /// pair comes from the symbol): a default run's completion lists both readings, as the end
    /// records them; a strict run's takes neither, its end carrying both points together on its
    /// bound, and the completion is undecided at the last step. The contrast at the unwritten
    /// start `dropF({1, 2, 3})` completes under no reading in both modes (T400-BOUND).
    #[test]
    fn a_chain_completing_at_a_written_functional_constructor_rests_on_the_pair() {
        chain_through_a_written_end(
            "F",
            &[
                super::END_COUNT,
                ("functional-attribute-meaning", "functional-axiom"),
                CARRIES,
            ],
            k_rust_backend::open_point::OpenPoints::of([
                OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING,
                OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT,
            ])
            .expect("two points"),
        );
    }

    /// The chain pins above, at the path from `hold<suffix>({1, 2, 3}, .List)` to
    /// `drop<suffix>({1, 2, 3})`, whose end's count a default run records as `counted` and a
    /// strict run's bound leaves open at `open`. `counted` ends with `hook-carries`, on which the
    /// value of the set of `isetItem`, whose element no sentence gives one value, rests (a8
    /// Q47 (b), Q50; re-recorded).
    fn chain_through_a_written_end(
        suffix: &str,
        counted: &[(&'static str, &'static str)],
        open: k_rust_backend::open_point::OpenPoints,
    ) {
        use k_rust_backend::rewrite::{
            ChainMatches, ChainOptions, ChainPart, ChainStep, HaltReason, IndeterminateReason,
            StateMatchOptions, UndecidedMatchReason,
        };
        use k_rust_backend::term::{Sort, Variable};

        let definition = {
            let source =
                format!("[]\nmodule MAIN\n{SETS}\n{FROM_END}\n{FUNCTIONAL_END}\nendmodule []\n");
            let syntax =
                with_constructor_axioms(parse_definition(&source).expect("the definition parses"));
            BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
        };
        let pattern = |source: &str| Pattern {
            term: internal_term(&definition, source),
            constraints: Vec::new(),
        };
        let set = format!(
            "isetConcat{{}}(isetConcat{{}}(isetItem{{}}({}), isetItem{{}}({})), isetItem{{}}({}))",
            int(1),
            int(2),
            int(3)
        );
        let held = format!("hold{suffix}{{}}({set}, listUnit{{}}())");
        let dropped = format!("drop{suffix}{{}}({set})");
        let shared = Variable::new("S", Sort::simple("SortISet"));
        let step = |target: &str, imports: bool| ChainStep {
            target: pattern(target),
            imports: if imports {
                vec![shared.clone()]
            } else {
                vec![]
            },
            exports: if imports {
                vec![]
            } else {
                vec![shared.clone()]
            },
            unless: None,
        };
        let dropping = &format!("drop{suffix}{{}}(S:SortISet{{}})");
        // The run from `start` to `depth` in `mode`, and its chain matches against `first` then
        // `dropI(S)`, after checking that the rest of its result is the result without
        // `matchStates`.
        let run = |start: &str, first: &str, depth: u64, mode: ReadingMode| {
            let options = |matching: bool| ExecutionOptions {
                max_depth: depth,
                reading_mode: mode,
                match_states: matching.then(|| StateMatchOptions {
                    target: pattern(dropping),
                    proof_agreement: false,
                    chain: Some(
                        ChainOptions {
                            steps: vec![step(first, false), step(dropping, true)],
                            partial_cap: 16,
                        }
                        .checked()
                        .expect("the chain is well formed"),
                    ),
                }),
                ..ExecutionOptions::default()
            };
            let run = |matching: bool| {
                k_rust_backend::rewrite::execute_with_solver(
                    &definition,
                    pattern(start),
                    options(matching),
                    &k_rust_backend::smt::NoSolver,
                )
            };
            let plain = run(false);
            let mut with = run(true);
            let found: ChainMatches = with
                .state_matches
                .take()
                .expect("the run matched states")
                .chain
                .expect("the run matched a chain");
            assert_eq!(with, plain, "{mode:?}");
            (plain, found)
        };
        let listed = |readings: &[k_rust_backend::open_point::ParameterReading]| {
            readings
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>()
        };
        // The witness's step depths and readings, the only completion.
        let witness = |found: &ChainMatches| {
            assert!(found.undecided.is_empty(), "{found:?}");
            assert!(found.first_dirty_completion.is_none() && found.dirty_completions == 0);
            let completion = found
                .first_clean_completion
                .as_ref()
                .expect("a clean completion");
            (
                completion
                    .steps
                    .iter()
                    .map(|hit| hit.depth)
                    .collect::<Vec<_>>(),
                listed(&completion.readings),
            )
        };
        let holding = &format!("hold{suffix}{{}}(S:SortISet{{}}, L:SortList{{}})");

        // Default: the end records the count, and the completion lists it.
        let (result, found) = run(&held, holding, 1, ReadingMode::Default);
        assert_eq!(
            leaves(&result),
            [(
                printed(&definition, &dropped),
                vec![],
                counted.to_vec(),
                None
            )]
        );
        assert_eq!(witness(&found), (vec![0, 1], counted.to_vec()));

        // Strict: the bound carries the open point, and the completion is undecided at the last
        // step, with the shared value.
        let (result, found) = run(&held, holding, 1, ReadingMode::Strict);
        let [leaf] = result.leaves.as_slice() else {
            panic!("one leaf");
        };
        assert!(matches!(
            leaf.halt_reason,
            HaltReason::DepthBound {
                open: Some(IndeterminateReason::OpenPoint { points, .. })
            } if points == open
        ));
        // The start's existence rests on `hook-carries` (a8 Q60): a strict run's chain takes no
        // reading of it, so the first step is left `not-ceil-free` at the start and no partial
        // reaches the end (re-recorded; was `undecided-match` at the last step while the set's
        // value claim leaked into strict work).
        assert!(found.first_clean_completion.is_none() && found.first_dirty_completion.is_none());
        let [entry] = found.undecided.as_slice() else {
            panic!("one undecided part: {found:?}");
        };
        assert_eq!(
            (entry.part, entry.reason, entry.count, entry.first.depth),
            (ChainPart::Step(0), UndecidedMatchReason::NotCeilFree, 1, 0)
        );
        assert_eq!(entry.first.readings, []);
        assert_eq!(entry.bindings, []);

        // The contrast: the start owes no count. A default run's chain completes there under
        // `hook-carries` alone, which its states' existence took; a strict run's leaf carries no
        // stop, and its first step is left `not-ceil-free` by the set alone.
        let (result, found) = run(&dropped, dropping, 0, ReadingMode::Default);
        assert_eq!(
            leaves(&result),
            [(printed(&definition, &dropped), vec![], vec![CARRIES], None)]
        );
        assert_eq!(witness(&found), (vec![0, 0], vec![CARRIES]));
        // Its leaf carries the start's `\ceil` of the set, which a strict run leaves open, as
        // the bound cuts the start (re-recorded, a8 Q-C3: was bare).
        let (result, found) = run(&dropped, dropping, 0, ReadingMode::Strict);
        assert_eq!(
            leaves(&result),
            [(
                printed(&definition, &dropped),
                carried_ceil(&definition, &set),
                vec![],
                None
            )]
        );
        let [entry] = found.undecided.as_slice() else {
            panic!("one undecided part: {found:?}");
        };
        assert_eq!(
            (entry.part, entry.reason, entry.count, entry.first.depth),
            (ChainPart::Step(0), UndecidedMatchReason::NotCeilFree, 1, 0)
        );
    }

    /// A start cut by the depth bound before its step is an end the run shows on its defined
    /// instances only (a8 Q-C3: no end is shown without the condition it carries). A strict run
    /// from `dropI({1, 2, 3})`, a set of `ISet`, a `SET.Set` sort of the text's own whose value
    /// rests on `hook-carries` (kk:t207-hook-result-sort (7)), takes no reading to show the start
    /// defined, so its leaf carries the start's opaque `\ceil` of the set, the form a stuck start
    /// keeps. The contrasts differ only in that cause, and end bare: the same start in a default
    /// run, which shows it defined under `hook-carries` and records that reading; and a strict
    /// run from `dropK({1, 2})`, a set of the library's `Set` of two different domain values,
    /// which K's text states (kk:t405-hook-attribute), so the run discharges its definedness
    /// without a reading.
    #[test]
    fn a_start_cut_at_its_depth_bound_carries_the_definedness_its_run_left_open() {
        use k_rust_backend::rewrite::HaltReason;

        let definition = definition();
        let set = format!(
            "isetConcat{{}}(isetConcat{{}}(isetItem{{}}({}), isetItem{{}}({})), isetItem{{}}({}))",
            int(1),
            int(2),
            int(3)
        );
        let own = format!("dropI{{}}({set})");
        let item = |value| {
            format!(
                "setItem{{}}(inj{{SortInt{{}}, SortKItem{{}}}}({}))",
                int(value)
            )
        };
        let library = format!("dropK{{}}(setConcat{{}}({}, {}))", item(1), item(2));
        let cut = |start: &str, mode: ReadingMode| {
            let result = k_rust_backend::rewrite::execute_with_solver(
                &definition,
                Pattern {
                    term: internal_term(&definition, start),
                    constraints: Vec::new(),
                },
                ExecutionOptions {
                    max_depth: 0,
                    reading_mode: mode,
                    ..ExecutionOptions::default()
                },
                &k_rust_backend::smt::NoSolver,
            );
            assert!(
                result
                    .leaves
                    .iter()
                    .all(|leaf| leaf.halt_reason == HaltReason::DepthBound { open: None }),
                "{start} {mode:?}: {:?}",
                result.leaves
            );
            leaves(&result)
        };

        assert_eq!(
            cut(&own, ReadingMode::Strict),
            [(
                printed(&definition, &own),
                carried_ceil(&definition, &set),
                vec![],
                None
            )]
        );
        assert_eq!(
            cut(&own, ReadingMode::Default),
            [(printed(&definition, &own), vec![], vec![CARRIES], None)]
        );
        assert_eq!(
            cut(&library, ReadingMode::Strict),
            [(printed(&definition, &library), vec![], vec![], None)]
        );
    }

    /// A search's start cut by the depth bound before its step is an end too, shown on its
    /// defined instances only (a8 Q-C3 covers every end): a `=>!` search of depth 0 reports the
    /// start both as the result the bound selects and as its depth-bound entry, in the
    /// configuration search (`search_graph`) and the path search (`search_paths`) alike. From
    /// `dropI({1, 2, 3})`, a set of `ISet` whose value rests on `hook-carries`
    /// (kk:t207-hook-result-sort (7)), a strict search takes no reading to show the start
    /// defined, so both carry the start's opaque `\ceil` of the set, as the execution's cut does
    /// ([`a_start_cut_at_its_depth_bound_carries_the_definedness_its_run_left_open`]). The
    /// contrasts differ only in that cause and are bare: the same start in a default search,
    /// which shows it defined under `hook-carries` and records that reading; and a strict search
    /// from `dropK({1, 2})`, a set of the library's `Set` of two different domain values, whose
    /// definedness K's text states (kk:t405-hook-attribute), so the search discharges it without
    /// a reading. (Re-recorded, a8 Q-C3: the search's cut start was bare in every mode.)
    #[test]
    fn a_search_start_cut_at_its_depth_bound_carries_the_definedness_its_search_left_open() {
        use k_rust_backend::search::{
            IncompleteSearch, SearchOptions, SearchType, search_graph, search_paths,
        };

        let definition = definition();
        let set = format!(
            "isetConcat{{}}(isetConcat{{}}(isetItem{{}}({}), isetItem{{}}({})), isetItem{{}}({}))",
            int(1),
            int(2),
            int(3)
        );
        let own = format!("dropI{{}}({set})");
        let item = |value| {
            format!(
                "setItem{{}}(inj{{SortInt{{}}, SortKItem{{}}}}({}))",
                int(value)
            )
        };
        let library = format!("dropK{{}}(setConcat{{}}({}, {}))", item(1), item(2));
        type Shown = (String, Vec<String>, Vec<(&'static str, &'static str)>);
        let shown =
            |pattern: &Pattern, readings: Vec<k_rust_backend::open_point::ParameterReading>| {
                (
                    format!("{:?}", pattern.term),
                    pattern
                        .constraints
                        .iter()
                        .map(|constraint| format!("{constraint:?}"))
                        .collect::<Vec<_>>(),
                    readings
                        .iter()
                        .map(|reading| (reading.parameter, reading.reading))
                        .collect::<Vec<_>>(),
                )
            };
        // The results and the depth-bound entries of the search from `start` of depth 0; every
        // entry is a depth-bound one carrying no open point.
        let cut = |start: &str, mode: ReadingMode, paths: bool| -> (Vec<Shown>, Vec<Shown>) {
            let options = SearchOptions {
                search_type: SearchType::Final,
                max_depth: 0,
                reading_mode: mode,
                ..SearchOptions::default()
            };
            let start_pattern = Pattern {
                term: internal_term(&definition, start),
                constraints: Vec::new(),
            };
            let (results, incomplete) = if paths {
                let result = search_paths(&definition, start_pattern, options);
                let results = result
                    .witnesses
                    .iter()
                    .map(|witness| {
                        shown(
                            &witness.pattern,
                            k_rust_backend::diagnostic::parameter_readings(&witness.diagnostics),
                        )
                    })
                    .collect();
                (results, result.incomplete)
            } else {
                let result = search_graph(&definition, start_pattern, options);
                let results = result
                    .states
                    .iter()
                    .map(|state| shown(&state.pattern, state.readings()))
                    .collect();
                (results, result.incomplete)
            };
            let entries = incomplete
                .iter()
                .map(|entry| match entry {
                    IncompleteSearch::DepthBound { state, open: None } => {
                        shown(&state.pattern, state.readings())
                    }
                    other => panic!("{start} {mode:?} paths {paths}: {other:?}"),
                })
                .collect();
            (results, entries)
        };

        for paths in [false, true] {
            let both = |end: Shown| (vec![end.clone()], vec![end]);
            assert_eq!(
                cut(&own, ReadingMode::Strict, paths),
                both((
                    printed(&definition, &own),
                    carried_ceil(&definition, &set),
                    vec![]
                )),
                "paths {paths}"
            );
            assert_eq!(
                cut(&own, ReadingMode::Default, paths),
                both((printed(&definition, &own), vec![], vec![CARRIES])),
                "paths {paths}"
            );
            assert_eq!(
                cut(&library, ReadingMode::Strict, paths),
                both((printed(&definition, &library), vec![], vec![])),
                "paths {paths}"
            );
        }
    }

    /// The one leaf of an execution, stuck: no rule applies to it.
    fn stuck(result: &k_rust_backend::rewrite::ExecutionResult) -> bool {
        result.leaves.len() == 1
            && matches!(
                result.leaves[0].halt_reason,
                k_rust_backend::rewrite::HaltReason::Stuck
            )
    }

    /// `pair-t`'s pattern `pairT({tag(1, X), tag(2, Y)})` against `pairT({tag(3, 5), tag(4, 6)})`:
    /// the pattern's set has no rest and its elements are apart (their first arguments are two
    /// different domain values), and the subject's, of two different constructor terms and no
    /// rest, holds no element twice either. So no instance of either side concatenates two sets
    /// with an element in common, every reading of hook-at-declared-sort gives each the set of its
    /// elements' values, and `tag(1, X)`, an instance of neither subject element, refutes the rule
    /// without reading the point: the run is stuck at the start in strict and default mode,
    /// recording no reading. The contrast:
    /// `meet-t`'s `meetT({tag(1, X), tag(Y, 2)})`, whose two elements are both `tag(1, 2)` where
    /// `X = 2` and `Y = 1`, has an instance that concatenates `{tag(1, 2)}` with itself, whose
    /// value the reading `rest` leaves to the interpretation; so against the same subject a
    /// strict run stops at `meet-t`, naming the point, and a default run is stuck, recording
    /// `hook-carries`.
    #[test]
    fn a_closed_set_pattern_of_apart_elements_no_subject_element_matches_refutes_in_every_reading()
    {
        let definition = definition();
        let tag =
            |key: i64, value: i64| format!("tsetItem{{}}(tag{{}}({}, {}))", int(key), int(value));
        let subject =
            |head: &str| format!("{head}{{}}(tsetConcat{{}}({}, {}))", tag(3, 5), tag(4, 6));
        let refuted = subject("pairT");
        let start = printed(&definition, &refuted);
        let pattern = || Pattern {
            term: internal_term(&definition, &refuted),
            constraints: Vec::new(),
        };
        for mode in [ReadingMode::Strict, ReadingMode::Default] {
            let result = k_rust_backend::rewrite::execute_with_solver(
                &definition,
                pattern(),
                ExecutionOptions {
                    reading_mode: mode,
                    ..ExecutionOptions::default()
                },
                &k_rust_backend::smt::NoSolver,
            );
            // The refutation reads no reading; the start's own value, a set of `tsetItem`, whose
            // element no sentence gives one value, rests on `hook-carries`, which a default run
            // takes and records (a8 Q47 (b), Q50; re-recorded), and a strict run leaves to the
            // start's opaque `\ceil`, which its stuck leaf states as its one constraint (a8 Q-C3;
            // re-recorded): the leaf is stuck where the start is defined.
            let (constraints, readings) = match mode {
                ReadingMode::Default => (vec![], vec![CARRIES]),
                ReadingMode::Strict => (
                    vec![format!(
                        "{:?}",
                        Predicate::Ceil(internal_term(
                            &definition,
                            &format!("tsetConcat{{}}({}, {})", tag(3, 5), tag(4, 6)),
                        ))
                    )],
                    vec![],
                ),
            };
            assert_eq!(
                leaves(&result),
                [(start.clone(), constraints, readings, None)],
                "{mode:?}"
            );
            assert!(
                stuck(&result),
                "{mode:?}: {:?}",
                result.leaves[0].halt_reason
            );
            if mode == ReadingMode::Strict {
                super::assert_names_undefined_start(
                    &definition,
                    &result,
                    &format!("tsetConcat{{}}({}, {})", tag(3, 5), tag(4, 6)),
                );
            }
        }

        let coinciding = subject("meetT");
        let start = printed(&definition, &coinciding);
        assert_eq!(
            run(&definition, &coinciding, ReadingMode::Strict),
            [(
                start.clone(),
                vec![],
                vec![],
                Some(("meet-t".to_owned(), POINT.into()))
            )]
        );
        let result = executed(&definition, &coinciding, ReadingMode::Default);
        assert_eq!(leaves(&result), [(start, vec![], vec![CARRIES], None)]);
        assert!(stuck(&result), "{:?}", result.leaves[0].halt_reason);
    }

    /// `drop-t`'s pattern `dropT({tag(1, X)} R)` against `dropT({tag(2, 5), tag(3, 6)})`: the
    /// element `tag(1, X)` is an instance of neither subject element, but an instance of the
    /// pattern's set whose `R` holds `tag(1, X)` concatenates two sets with an element in common,
    /// whose value the reading `rest` of hook-at-declared-sort leaves to the interpretation,
    /// possibly the subject's set. So the refutation reads the point: a strict run stops at
    /// `drop-t`, naming the point; a default run is stuck, recording `hook-carries`. The
    /// contrasts: `pair-t`'s closed pattern of apart elements is refuted in every
    /// reading (`a_closed_set_pattern_of_apart_elements_no_subject_element_matches_refutes_in_every_reading`);
    /// against `dropT({tag(1, 5), tag(3, 6)})` the element takes `tag(1, 5)` and `R` the other
    /// element only under `hook-carries` (under `dedup` `R` may hold `tag(1, 5)` again), so a
    /// strict run stops at `drop-t` and a default run steps, recording the reading, and at its end
    /// `builtT(..)`, which the step wrote, a constructor no sentence gives one value, the count
    /// ([`END_COUNT`](super::END_COUNT); T400-END, re-recorded). The stuck start, which no step
    /// wrote, records none.
    #[test]
    fn a_set_pattern_element_beside_a_frame_no_subject_element_matches_reads_the_point() {
        let definition = definition();
        let tag =
            |key: i64, value: i64| format!("tsetItem{{}}(tag{{}}({}, {}))", int(key), int(value));
        let subject = |first: i64| {
            format!(
                "dropT{{}}(tsetConcat{{}}({}, {}))",
                tag(first, 5),
                tag(3, 6)
            )
        };
        let refuted = subject(2);
        let start = printed(&definition, &refuted);
        let stopped = || Some(("drop-t".to_owned(), POINT.into()));
        assert_eq!(
            run(&definition, &refuted, ReadingMode::Strict),
            [(start.clone(), vec![], vec![], stopped())]
        );
        let result = executed(&definition, &refuted, ReadingMode::Default);
        assert_eq!(
            leaves(&result),
            [(start.clone(), vec![], vec![CARRIES], None)]
        );
        assert!(stuck(&result), "{:?}", result.leaves[0].halt_reason);

        let matching = subject(1);
        assert_eq!(
            run(&definition, &matching, ReadingMode::Strict),
            [(
                printed(&definition, &matching),
                vec![],
                vec![],
                Some(("drop-t".to_owned(), POINT.into()))
            )]
        );
        assert_eq!(
            run(&definition, &matching, ReadingMode::Default),
            [(
                printed(&definition, &format!("builtT{{}}({})", tag(3, 6))),
                vec![],
                vec![super::END_COUNT, CARRIES],
                None
            )]
        );
    }
}
