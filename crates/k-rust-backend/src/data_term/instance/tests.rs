//! The ground-instance search's readings of stuck applications (S2B-T3), on FUN's overloaded
//! list fixture (`tests/fixtures/overloaded-list-owise.kore`, as `tests/backend/data_terms.rs`
//! reads it): which side holds what, and the defect switch `stuck_partial_is_value`. Also the
//! search's decline on an equation holding an open literal (GAP K3), on small definitions over
//! the hooked `Int` and `Float`.

use k_rust_kore::kore::parser::parse_definition;

use super::Stuck;
use crate::{
    confluence::switches::{self, Switches},
    data_term::Finding,
    definition::BackendDefinition,
};

const FIXTURE: &str = include_str!("../../../tests/fixtures/overloaded-list-owise.kore");

/// The fixture with `extra` sentences added to its module.
fn with_sentences(extra: &str) -> BackendDefinition {
    let (head, tail) = FIXTURE
        .rsplit_once("endmodule")
        .expect("the fixture has one module");
    let syntax = parse_definition(&format!("{head}\n{extra}\nendmodule{tail}"))
        .expect("fixture should parse");
    BackendDefinition::internalize(&syntax, "OVERLOADED-LIST-OWISE")
        .expect("fixture should internalize")
}

/// `HEAD(X0) = RHS` over `X0:SortVal` bound to `V`, of sort `SORT`.
fn equation(head: &str, sort: &str, rhs: &str, label: &str) -> String {
    format!(
        r#"
    axiom{{R}} \implies{{R}}(
        \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortVal{{}}, R}}(X0:SortVal{{}}, V:SortVal{{}}), \top{{R}}())),
        \equals{{{sort}, R}}({head}{{}}(X0:SortVal{{}}), \and{{{sort}}}({rhs}, \top{{{sort}}}())))
        [label{{}}("{label}")]
"#
    )
}

/// The one pair finding of `definition` whose description names `label`.
fn pair_finding(definition: &BackendDefinition, label: &str) -> Finding {
    let heads = definition.data_heads();
    let found = heads
        .findings()
        .iter()
        .filter(|finding| finding.pair().is_some() && finding.to_string().contains(label))
        .cloned()
        .collect::<Vec<_>>();
    let [finding] = &found[..] else {
        panic!("one pair finding naming {label}: {:?}", heads.findings());
    };
    finding.clone()
}

/// Which sides hold a stuck application, sorted (the order of the sides is the pair's).
fn stuck_sides(finding: &Finding) -> Vec<Option<Stuck>> {
    let instance = finding.instance().expect("a genuine finding");
    let mut sides = vec![instance.stuck.0, instance.stuck.1];
    sides.sort();
    sides
}

/// `p(V) = failed` beside `p(V) = bound(cap(V))`, `cap` total without an equation: one side is
/// data, the other holds a stuck total application. `cap(one)` has one value the text does not
/// name (kk:t14-total-no-equation), but whatever it is, `bound(_)` is apart from `failed`.
///
/// Moved: the pin was `p(V) = one` beside `p(V) = cap(V)`, genuine at `p(one)` on reading the
/// stuck `cap(one)` as apart from `one`, which no sentence states (ruling a8, case (c)). That
/// shape is the contrast below: no instance.
#[test]
fn a_stuck_total_side_is_marked_total() {
    let cap = "    symbol cap{}(SortVal{}) : SortVal{} [function{}(), total{}()]";
    let definition = with_sentences(&format!(
        "{cap}
    symbol p{{}}(SortVal{{}}) : SortState{{}} [function{{}}(), total{{}}()]\n{}{}",
        equation("p", "SortState{}", "failed{}()", "p-failed"),
        equation("p", "SortState{}", "bound{}(cap{}(V:SortVal{}))", "p-cap"),
    ));
    let finding = pair_finding(&definition, "p-failed");
    assert_eq!(stuck_sides(&finding), [None, Some(Stuck::Total)]);
    // The contrast: the stuck application at the root, against a constructor.
    let definition = with_sentences(&format!(
        "{cap}
    symbol p{{}}(SortVal{{}}) : SortVal{{}} [function{{}}(), total{{}}()]\n{}{}",
        equation("p", "SortVal{}", "one{}()", "p-one"),
        equation("p", "SortVal{}", "cap{}(V:SortVal{})", "p-cap"),
    ));
    let finding = pair_finding(&definition, "p-one");
    assert!(!finding.is_genuine(), "kk:t14: {:?}", finding.instance());
}

/// `s(V) = failed` beside `s(V) = bound(nb(V))`, `nb` partial without an equation: one side is
/// data, the other undefined.
#[test]
fn a_stuck_partial_side_is_marked_partial() {
    let definition = with_sentences(&format!(
        "    symbol nb{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]
    symbol s{{}}(SortVal{{}}) : SortState{{}} [function{{}}(), total{{}}()]\n{}{}",
        equation("s", "SortState{}", "failed{}()", "s-failed"),
        equation("s", "SortState{}", "bound{}(nb{}(V:SortVal{}))", "s-nb"),
    ));
    let finding = pair_finding(&definition, "s-failed");
    assert_eq!(stuck_sides(&finding), [None, Some(Stuck::Partial)]);
}

/// V7: `f(V) = bound(g(V))` beside `f(V) = state(matchResult(h(V)))`, with `g` and `h` partial,
/// stays undecided: at `f(one)` both reducts are undefined, and with no value each is `\bottom`
/// (kk:t13-fn-no-equation). Reading a stuck partial application as a value,
/// `stuck_partial_is_value` labels the pair genuine there (`bound(_)` apart from `state(_)`
/// whatever the values are), which this test sees. `g` and `h` each have an equation at `two`,
/// conditioned on `und`, a partial function without an equation, so that the join does not read
/// them as `\bottom` everywhere and the search finds no value at `two`; `g(one)` and `h(one)`
/// are stuck by the clash of the free constructors `one` and `two` (kk:t396 (4)).
///
/// Moved: the pair was `f(V) = g(V)` beside `f(V) = h(V)`, the equations at `two` unconditioned
/// and agreeing. Under the switch both stuck applications are stuck total values, each one
/// value the text does not name (kk:t14-total-no-equation), which may coincide, so that shape
/// shows the switch nothing: the two values must differ at a position no stuck application is
/// under (ruling a8, case (c)).
#[test]
fn reading_a_stuck_partial_application_as_a_value_is_caught() {
    let definition = || {
        with_sentences(&format!(
            r#"
    symbol two{{}}() : SortVal{{}} [constructor{{}}()]
    symbol und{{}}(SortVal{{}}) : SortBool{{}} [function{{}}()]
    symbol g{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]
    symbol h{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]
    symbol f{{}}(SortVal{{}}) : SortState{{}} [function{{}}(), total{{}}()]
    axiom{{R}} \implies{{R}}(
        \and{{R}}(\equals{{SortBool{{}}, R}}(und{{}}(X0:SortVal{{}}), \dv{{SortBool{{}}}}("true")), \and{{R}}(\in{{SortVal{{}}, R}}(X0:SortVal{{}}, two{{}}()), \top{{R}}())),
        \equals{{SortVal{{}}, R}}(g{{}}(X0:SortVal{{}}), \and{{SortVal{{}}}}(one{{}}(), \top{{SortVal{{}}}}())))
        [label{{}}("g-two")]
    axiom{{R}} \implies{{R}}(
        \and{{R}}(\equals{{SortBool{{}}, R}}(und{{}}(X0:SortVal{{}}), \dv{{SortBool{{}}}}("true")), \and{{R}}(\in{{SortVal{{}}, R}}(X0:SortVal{{}}, two{{}}()), \top{{R}}())),
        \equals{{SortVal{{}}, R}}(h{{}}(X0:SortVal{{}}), \and{{SortVal{{}}}}(one{{}}(), \top{{SortVal{{}}}}())))
        [label{{}}("h-two")]
{}{}"#,
            equation("f", "SortState{}", "bound{}(g{}(V:SortVal{}))", "f-g"),
            equation(
                "f",
                "SortState{}",
                "state{}(matchResult{}(h{}(V:SortVal{})))",
                "f-h"
            ),
        ))
    };
    assert!(!pair_finding(&definition(), "f-g").is_genuine());
    let switched = switches::with(
        Switches {
            stuck_partial_is_value: true,
            ..Switches::default()
        },
        || pair_finding(&definition(), "f-g"),
    );
    assert_eq!(
        stuck_sides(&switched),
        [Some(Stuck::Total), Some(Stuck::Total)]
    );
}

/// A definition over the hooked `Bool`, `Int`, `Float` and `MInt{8}` with `_==Int_`, `_==Float_`
/// and `_==MInt_`, of `symbols` and `axioms` (written as KORE, without escaping).
fn with_builtins(symbols: &str, axioms: &str) -> BackendDefinition {
    let source = format!(
        r#"[] module MAIN
    hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
    hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
    hooked-sort SortFloat{{}} [hook{{}}("FLOAT.Float"), hasDomainValues{{}}()]
    hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}} [function{{}}(), total{{}}(), hook{{}}("INT.eq")]
    hooked-symbol eqFloat{{}}(SortFloat{{}}, SortFloat{{}}) : SortBool{{}} [function{{}}(), hook{{}}("FLOAT.eq")]
    hooked-sort SortMInt{{S}} [hook{{}}("MINT.MInt"), hasDomainValues{{}}()]
    sort Sort8{{}} []
    hooked-symbol eqMInt{{}}(SortMInt{{Sort8{{}}}}, SortMInt{{Sort8{{}}}}) : SortBool{{}} [function{{}}(), total{{}}(), hook{{}}("MINT.eq")]
{symbols}
{axioms}
endmodule []"#
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// `HEAD(X0) = RHS` over `X0:SortInt` bound to `_`, guarded by `requires` (a `\top{R}()` or an
/// `\equals` predicate), with the attributes `attributes`.
fn int_equation(head: &str, requires: &str, rhs: &str, attributes: &str) -> String {
    format!(
        r#"    axiom{{R}} \implies{{R}}(
        \and{{R}}({requires}, \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, Any:SortInt{{}}), \top{{R}}())),
        \equals{{SortInt{{}}, R}}({head}{{}}(X0:SortInt{{}}), \and{{SortInt{{}}}}({rhs}, \top{{SortInt{{}}}}())))
        [{attributes}]
"#
    )
}

/// `\dv{SortInt{}}(value)`.
fn int(value: &str) -> String {
    format!(r#"\dv{{SortInt{{}}}}("{value}")"#)
}

/// The 8-bit machine integer `255p8`, the element `256p8` names in one model of the literal rules
/// (k-rust's is the residue, `0p8`).
const NEAR: &str = "255p8";

/// The largest finite double. `1.0e400` lies above binary64's range, so it names no value
/// (float-literal-above-range, decided `rest`): it is kept as its own term, and an answer that
/// compares it with another value rests on that row.
const MAX: &str = "1.7976931348623157e308";

/// `\dv{SORT}(value)` for the sort of `NEAR` (`SortMInt{Sort8{}}`) or of `MAX` (`SortFloat{}`).
fn literal(sort: &str, value: &str) -> String {
    format!(r#"\dv{{{sort}}}("{value}")"#)
}

const MINT: &str = "SortMInt{Sort8{}}";
const FLOAT: &str = "SortFloat{}";
/// d0/d1 (GAP K3 fix round 2): `f(_) = 2 requires GUARD [priority(10)]` above `f(_) = 0` and
/// `f(_) = 1`, `f` total. The search reads the lower pair as genuine only where the higher
/// equation is decided not to apply at the witness.
fn guarded(guard: &str) -> BackendDefinition {
    let requires = format!(r#"\equals{{SortBool{{}}, R}}({guard}, \dv{{SortBool{{}}}}("true"))"#);
    with_builtins(
        r#"    symbol f{}(SortInt{}) : SortInt{} [function{}(), total{}()]"#,
        &[
            int_equation(
                "f",
                &requires,
                &int("2"),
                r#"label{}("f-two"), priority{}("10")"#,
            ),
            int_equation("f", r"\top{R}()", &int("0"), r#"label{}("f-zero")"#),
            int_equation("f", r"\top{R}()", &int("1"), r#"label{}("f-one")"#),
        ]
        .concat(),
    )
}

/// d0: with the determined guard `1 ==Int 2`, false in every model, the priority-10 equation
/// never applies, and `f(0)` reduces to `0` and to `1`: the pair is genuine.
#[test]
fn a_determined_false_guard_leaves_the_lower_pair_genuine() {
    let definition = guarded(&format!("eqInt{{}}({}, {})", int("1"), int("2")));
    assert!(pair_finding(&definition, "f-zero").is_genuine());
}

/// d1: with the guard `256p8 ==MInt 255p8`, true in the model where the literal's element is
/// `255p8`, the priority-10 equation then always applies and the pair never fires. The search
/// does not decide the guard on k-rust's element (`0p8`), so the pair is undecided, not genuine.
/// A Float literal in range is determined (AM-8), so with `1.0 ==Float MAX` the guard is false in
/// every model, as d0's is. `1.0e400` lies above binary64's range and names no value
/// the text states (float-literal-above-range, decided `rest`), so `1.0e400 ==Float MAX` has
/// none in every reading: only a default-mode run computes it, under krust's pick, and the
/// search, in no scope, leaves `==Float` unevaluated and the pair undecided.
#[test]
fn a_guard_holding_an_open_literal_leaves_the_lower_pair_undecided() {
    let definition = guarded(&format!(
        "eqMInt{{}}({}, {})",
        literal(MINT, "256p8"),
        literal(MINT, NEAR)
    ));
    let finding = pair_finding(&definition, "f-zero");
    assert!(!finding.is_genuine(), "{finding}");
    let float_guard = |value: &str| {
        guarded(&format!(
            "eqFloat{{}}({}, {})",
            literal(FLOAT, value),
            literal(FLOAT, MAX)
        ))
    };
    let finding = pair_finding(&float_guard("1.0"), "f-zero");
    assert!(finding.is_genuine(), "{finding}");
    let finding = pair_finding(&float_guard("1.0e400"), "f-zero");
    assert!(!finding.is_genuine(), "{finding}");
}

/// d2: `g(LITERAL) = 5` is the only equation of the partial `g` over `sort`, beside
/// `k(_) = g(near)` and `k(_) = 5`, `k` total. Where `g(near)` is stuck, kk:t13's `rest` gives
/// it no value or one value, which may be `5`, so the pair is never genuine through it.
fn partial_at(sort: &str, value: &str, near: &str) -> BackendDefinition {
    with_builtins(
        &format!(
            r#"    symbol g{{}}({sort}) : SortInt{{}} [function{{}}()]
    symbol k{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]"#
        ),
        &[
            format!(
                r#"    axiom{{R}} \implies{{R}}(
        \and{{R}}(\top{{R}}(), \and{{R}}(\in{{{sort}, R}}(X0:{sort}, {}), \top{{R}}())),
        \equals{{SortInt{{}}, R}}(g{{}}(X0:{sort}), \and{{SortInt{{}}}}({}, \top{{SortInt{{}}}}())))
        [label{{}}("g-lit")]
"#,
                literal(sort, value),
                int("5")
            ),
            int_equation(
                "k",
                r"\top{R}()",
                &format!("g{{}}({})", literal(sort, near)),
                r#"label{}("k-g")"#,
            ),
            int_equation("k", r"\top{R}()", &int("5"), r#"label{}("k-five")"#),
        ]
        .concat(),
    )
}

/// d2 with `1p8`, apart from `255p8` in every model: `g(255p8)` is stuck at a partial symbol in
/// every model, so `k(0)` reduces to `g(255p8)` and to `5`. Re-pinned under ruling a8, case (c):
/// `g` is a function not declared total where no equation applies, governed by
/// kk:t13-fn-no-equation (row `function-application-without-equation`, default `rest`): no value
/// or one value, which may be `5`, so the two results may coincide and the pair stays undecided
/// (it was genuine, reading `g(255p8)` as `\bottom`; renamed from
/// `a_partial_application_stuck_in_every_model_leaves_the_pair_genuine`). The Float case,
/// `1.0e400` beside MAX, is undecided already on its literal: whether the above-range term is
/// apart from MAX rests on float-literal-above-range, whose `rest` lets an interpretation give
/// the literal MAX's value. Only krust's pick `overflow-to-infinity`, taken in a default-mode run
/// alone, separates them (`term::head::ReadingPair::FloatAboveRange`); the search, in no scope,
/// takes none and leaves the pair undecided, which holds in every reading.
#[test]
fn a_partial_application_stuck_in_every_model_leaves_the_pair_undecided() {
    let finding = pair_finding(&partial_at(MINT, "1p8", NEAR), "k-g");
    assert!(!finding.is_genuine(), "kk:t13 rest: {finding}");
    let above_range = pair_finding(&partial_at(FLOAT, "1.0e400", MAX), "k-g");
    assert!(!above_range.is_genuine(), "{above_range}");
}

/// d2 with `256p8`: in the model where its element is `255p8`, `g(255p8)` is `5` and the pair
/// joins. The search does not read `g(255p8)` as stuck on k-rust's element (`0p8`, apart from
/// `255p8`), so the pair is undecided, not genuine.
#[test]
fn a_partial_application_an_open_literal_may_define_leaves_the_pair_undecided() {
    let finding = pair_finding(&partial_at(MINT, "256p8", NEAR), "k-g");
    assert!(!finding.is_genuine(), "{finding}");
}
