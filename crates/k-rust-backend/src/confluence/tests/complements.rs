//! Two equations of one function guarded by a condition `C` and by `notBool C`, the shape of a
//! function split on a guard and its negation:
//!
//! ```k
//! rule apartWhy(Di, F, G) => noWhy                requires dpair(F, G) in Di orBool ctorApart(F, G)
//! rule apartWhy(Di, F, G) => why(unstated)        requires notBool (dpair(F, G) in Di orBool ctorApart(F, G))
//! ```
//!
//! where `ctorApart`'s equation unfolds into more Boolean structure: both symbols carry an
//! attribute, and then each has no unit, an other unit or an undeclared one (`==K` against three
//! constructors). Each guard holds only where `C` is defined, one where it is `true` and the other
//! where it is `false`, so their conjunction holds on no instance whatever `ctorApart` unfolds to.

use k_rust_kore::kore::parser::parse_definition;

use crate::{
    confluence::{CheckScope, UnjoinedPair, UnjoinedReason, switches},
    definition::BackendDefinition,
};

const PRELUDE: &str = r#"
    hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
    hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
    sort SortK{} []
    sort SortKItem{} []
    sort SortPair{} []
    sort SortUnit{} []
    sort SortWhy{} []
    symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
    axiom{R} \exists{R}(V:SortKItem{}, \equals{SortKItem{}, R}(V:SortKItem{}, inj{SortPair{}, SortKItem{}}(F:SortPair{}))) [subsort{SortPair{}, SortKItem{}}()]
    axiom{R} \exists{R}(V:SortKItem{}, \equals{SortKItem{}, R}(V:SortKItem{}, inj{SortUnit{}, SortKItem{}}(F:SortUnit{}))) [subsort{SortUnit{}, SortKItem{}}()]
    axiom{R} \exists{R}(V:SortKItem{}, \equals{SortKItem{}, R}(V:SortKItem{}, inj{SortInt{}, SortKItem{}}(F:SortInt{}))) [subsort{SortInt{}, SortKItem{}}()]
    symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), functional{}(), injective{}()]
    symbol dotk{}() : SortK{} [constructor{}(), functional{}(), injective{}()]
    hooked-symbol orBool{}(SortBool{}, SortBool{}) : SortBool{}
        [function{}(), total{}(), hook{}("BOOL.or"), smt-hook{}("or")]
    hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
        [function{}(), total{}(), hook{}("BOOL.and"), smt-hook{}("and")]
    hooked-symbol notBool{}(SortBool{}) : SortBool{}
        [function{}(), total{}(), hook{}("BOOL.not"), smt-hook{}("not")]
    hooked-symbol eqK{}(SortK{}, SortK{}) : SortBool{}
        [function{}(), total{}(), hook{}("KEQUAL.eq"), smt-hook{}("=")]
    hooked-sort SortSet{} [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
    hooked-symbol setUnit{}() : SortSet{} [function{}(), total{}(), hook{}("SET.unit")]
    hooked-symbol setItem{}(SortKItem{}) : SortSet{} [function{}(), total{}(), hook{}("SET.element")]
    hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{} [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
    hooked-symbol inSet{}(SortKItem{}, SortSet{}) : SortBool{} [function{}(), total{}(), hook{}("SET.in")]
    symbol dpair{}(SortInt{}, SortInt{}) : SortPair{} [constructor{}(), functional{}(), injective{}()]
    symbol noUnit{}() : SortUnit{} [constructor{}(), functional{}(), injective{}()]
    symbol unitOther{}() : SortUnit{} [constructor{}(), functional{}(), injective{}()]
    symbol unitUndeclared{}() : SortUnit{} [constructor{}(), functional{}(), injective{}()]
    symbol unitIs{}(SortInt{}) : SortUnit{} [constructor{}(), functional{}(), injective{}()]
    symbol noWhy{}() : SortWhy{} [constructor{}(), functional{}(), injective{}()]
    symbol unstated{}() : SortWhy{} [constructor{}(), functional{}(), injective{}()]
    symbol symHas{}(SortInt{}) : SortBool{} [function{}(), functional{}(), total{}()]
    symbol unitOf{}(SortInt{}) : SortUnit{} [function{}(), functional{}(), total{}()]
    symbol unitCode{}(SortInt{}) : SortInt{} [function{}(), functional{}(), total{}()]
    symbol otherApart{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), functional{}(), total{}()]
    symbol ctorApart{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), functional{}(), total{}()]
    symbol apartWhy{}(SortSet{}, SortInt{}, SortInt{}) : SortWhy{} [function{}(), functional{}(), total{}()]
"#;

const F: &str = "F:SortInt{}";
const G: &str = "G:SortInt{}";
const DI: &str = "Di:SortSet{}";

fn app(symbol: &str, operands: &[&str]) -> String {
    format!("{symbol}{{}}({})", operands.join(", "))
}

/// `left andBool right` folded to the right over `operands`.
fn all(operands: &[String]) -> String {
    let (last, init) = operands.split_last().expect("one operand at least");
    init.iter().rev().fold(last.clone(), |acc, operand| {
        app("andBool", &[operand, &acc])
    })
}

/// `left orBool right` folded to the right over `operands`.
fn any(operands: &[String]) -> String {
    let (last, init) = operands.split_last().expect("one operand at least");
    init.iter()
        .rev()
        .fold(last.clone(), |acc, operand| app("orBool", &[operand, &acc]))
}

/// `item`, a term of `sort`, as a one-item K sequence.
fn k(sort: &str, item: &str) -> String {
    format!("kseq{{}}(inj{{{sort}, SortKItem{{}}}}({item}), dotk{{}}())")
}

/// `unitOf(X) ==K noUnit orBool unitOf(X) ==K unitOther orBool unitOf(X) ==K unitUndeclared`.
fn unit_test(symbol: &str, constants: &[&str]) -> String {
    let unit = k("SortUnit{}", &app("unitOf", &[symbol]));
    any(&constants
        .iter()
        .map(|constant| app("eqK", &[&unit, &k("SortUnit{}", &app(constant, &[]))]))
        .collect::<Vec<_>>())
}

const THREE_UNITS: [&str; 3] = ["noUnit", "unitOther", "unitUndeclared"];
const TWO_UNITS: [&str; 2] = ["noUnit", "unitOther"];

/// `ctorApart(F, G) = symHas(F) andBool symHas(G)`.
fn apart_plain() -> String {
    all(&[app("symHas", &[F]), app("symHas", &[G])])
}

/// `ctorApart(F, G) = symHas(F) andBool symHas(G) andBool (unitOf(F) ==K noUnit orBool ...)
/// andBool (unitOf(G) ==K noUnit orBool ...)`: the unit-law test folded in, over `constants`.
fn apart_unit_tests_over(constants: &[&str]) -> String {
    all(&[
        app("symHas", &[F]),
        app("symHas", &[G]),
        unit_test(F, constants),
        unit_test(G, constants),
    ])
}

/// [`apart_unit_tests_over`] the three units the mutant tests.
fn apart_unit_tests() -> String {
    apart_unit_tests_over(&THREE_UNITS)
}

/// `unitCode(X) ==K 0 orBool unitCode(X) ==K 1 ...` over the `Int` literals `codes`.
fn code_test(symbol: &str, codes: &[&str]) -> String {
    let code = k("SortInt{}", &app("unitCode", &[symbol]));
    any(&codes
        .iter()
        .map(|literal| {
            let literal = format!(r#"\dv{{SortInt{{}}}}("{literal}")"#);
            app("eqK", &[&code, &k("SortInt{}", &literal)])
        })
        .collect::<Vec<_>>())
}

const THREE_CODES: [&str; 3] = ["0", "1", "2"];
const TWO_CODES: [&str; 2] = ["0", "1"];

/// [`apart_unit_tests_over`] with `Int` codes in place of the units: `ctorApart(F, G) = symHas(F)
/// andBool symHas(G) andBool (unitCode(F) ==K 0 orBool ...) andBool (unitCode(G) ==K 0 orBool
/// ...)`.
fn apart_code_tests_over(codes: &[&str]) -> String {
    all(&[
        app("symHas", &[F]),
        app("symHas", &[G]),
        code_test(F, codes),
        code_test(G, codes),
    ])
}

/// `\in(X<i>, variable)` for each argument, nested in `\and` with `requires`.
fn left(requires: &str, arguments: &[&str]) -> String {
    let matches = arguments.iter().enumerate().rev().fold(
        r"\top{R}()".to_owned(),
        |acc, (index, argument)| {
            let sort = argument.split_once(':').expect("a variable").1;
            format!(r"\and{{R}}(\in{{{sort}, R}}(X{index}:{sort}, {argument}), {acc})")
        },
    );
    format!(r"\and{{R}}({requires}, {matches})")
}

/// `head(X0, ...) = right requires condition`, labelled `id`.
fn equation(
    head: &str,
    arguments: &[&str],
    result: &str,
    condition: Option<&str>,
    right: &str,
    id: &str,
) -> String {
    let requires = condition.map_or_else(
        || r"\top{R}()".to_owned(),
        |condition| {
            format!(r#"\equals{{SortBool{{}}, R}}({condition}, \dv{{SortBool{{}}}}("true"))"#)
        },
    );
    let parameters = arguments
        .iter()
        .enumerate()
        .map(|(index, argument)| {
            format!(
                "X{index}:{}",
                argument.split_once(':').expect("a variable").1
            )
        })
        .collect::<Vec<_>>();
    format!(
        r#"axiom{{R}} \implies{{R}}(
            {},
            \equals{{{result}, R}}({}, \and{{{result}}}({right}, \top{{{result}}}()))
        ) [UNIQUE'Unds'ID{{}}("{id}")]"#,
        left(&requires, arguments),
        app(
            head,
            &parameters.iter().map(String::as_str).collect::<Vec<_>>()
        ),
    )
}

/// `dpair(F, G) in Di orBool apart(F, G)`.
fn guard(apart: &str) -> String {
    let pair = format!(
        "inj{{SortPair{{}}, SortKItem{{}}}}({})",
        app("dpair", &[F, G])
    );
    any(&[app("inSet", &[&pair, DI]), app(apart, &[F, G])])
}

/// The definition with `ctorApart(F, G) = apart_right` and `apartWhy(Di, F, G) = noWhy requires
/// first`, `apartWhy(Di, F, G) = unstated requires second`.
fn definition(apart_right: &str, first: &str, second: &str) -> BackendDefinition {
    let axioms = [
        equation(
            "ctorApart",
            &[F, G],
            "SortBool{}",
            None,
            apart_right,
            "ctor-apart",
        ),
        equation(
            "apartWhy",
            &[DI, F, G],
            "SortWhy{}",
            Some(first),
            "noWhy{}()",
            "why-none",
        ),
        equation(
            "apartWhy",
            &[DI, F, G],
            "SortWhy{}",
            Some(second),
            "unstated{}()",
            "why-unstated",
        ),
    ];
    let source = format!(
        "[] module MAIN {PRELUDE} {} endmodule []",
        axioms.join("\n")
    );
    let syntax = parse_definition(&source).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
}

/// The non-joined pairs of the two `apartWhy` equations, in scope `All`.
fn why_pairs(definition: &BackendDefinition) -> Vec<UnjoinedPair> {
    definition
        .value_claims_in_scope(CheckScope::All)
        .unjoined()
        .iter()
        .filter(|pair| !pair.reason.describes_one_equation())
        .filter(|pair| {
            [&pair.first, &pair.second]
                .iter()
                .all(|rule| rule.attributes.unique_id.starts_with("why-"))
        })
        .cloned()
        .collect()
}

/// Refuted whichever `ctorApart` stands. The simplifier dissolves `C` and `notBool C` once
/// `ctorApart` unfolds: with the unit tests folded in, the conjunction it leaves holds three
/// disjunctive conjuncts (the three units of `F`, the three of `G`, and the two ways the negation
/// fails), 18 cases, more than the reader splits; so the simplified reading leaves the pair open,
/// and the guards as written refute it. Without the unit tests the simplified reading refutes it
/// alone. The case count is shown with `Int` codes in place of the units, whose comparisons
/// rest on no reading.
#[test]
fn a_guard_and_its_negation_are_refuted_whatever_the_guard_unfolds_to() {
    let guard = guard("ctorApart");
    let negated = app("notBool", &[&guard]);
    for apart_right in [apart_plain(), apart_unit_tests()] {
        let definition = definition(&apart_right, &guard, &negated);
        let pairs = why_pairs(&definition);
        assert!(pairs.is_empty(), "ctorApart = {apart_right}: {pairs:#?}");
    }
    let without_written = switches::Switches {
        drop_guards_as_written: true,
        ..Default::default()
    };
    let open = |apart_right: &str| {
        switches::with(without_written, || {
            why_pairs(&definition(apart_right, &guard, &negated))
                .iter()
                .map(|pair| pair.reason.clone())
                .collect::<Vec<_>>()
        })
    };
    // The cause is the number of cases: with two codes each, 2 · 2 · 2 = 8 cases, the simplified
    // reading splits them and refutes every one; with three, 18 cases, it splits none. The codes
    // are `Int` literals, each one element by the sort's hook, so `unitCode(F) ==K 0` is the
    // equation `unitCode(F) = 0` reading nothing.
    assert_eq!(open(&apart_plain()), []);
    assert_eq!(open(&apart_code_tests_over(&TWO_CODES)), []);
    assert_eq!(
        open(&apart_code_tests_over(&THREE_CODES)),
        [UnjoinedReason::ConditionOpen]
    );
    // Against the selected constructors `noUnit`, ... the comparison is not that equation:
    // `==K` is pointwise (kk:t32-keq-ite), so `unitOf(F) ==K noUnit` stated `true` is the
    // equation of its operands only where one of them denotes one element, which at `noUnit`
    // rests on kk:t400-ctor-functional's reading (a8 2026-12-02 KEQUAL). The check takes no
    // reading, so the comparisons stay as written and even two units each are left open.
    assert_eq!(
        open(&apart_unit_tests_over(&TWO_UNITS)),
        [UnjoinedReason::ConditionOpen]
    );
}

/// `C` beside `notBool D`, with `D` another guard (`otherApart` for `ctorApart`): both hold where
/// `C` is true and `D` false, so the pair is not refuted, and it stays open on its condition.
#[test]
fn a_guard_beside_the_negation_of_another_stays_open() {
    let negated = app("notBool", &[&guard("otherApart")]);
    let definition = definition(&apart_unit_tests(), &guard("ctorApart"), &negated);
    let pairs = why_pairs(&definition);
    assert_eq!(pairs.len(), 1, "{pairs:#?}");
    assert_eq!(
        pairs[0].reason,
        UnjoinedReason::ConditionOpen,
        "{:#?}",
        pairs[0]
    );
}

/// `(notBool C andBool symHas(F)) andBool symHas(G)`, the left-nested conjunction K writes for
/// `notBool C andBool symHas(F) andBool symHas(G)`: the negated guard is two operands
/// deep, and the conjunction holds only where it does, so beside `C` the pair is refuted by the
/// guards as written (the simplified reading leaves it open, as above). With `notBool D` nested in
/// its place, nothing contradicts `C` and the pair stays open on its condition.
#[test]
fn a_guard_beside_its_negation_nested_in_a_conjunction_is_refuted() {
    let nested = |guard: &str| {
        app(
            "andBool",
            &[
                &app(
                    "andBool",
                    &[&app("notBool", &[guard]), &app("symHas", &[F])],
                ),
                &app("symHas", &[G]),
            ],
        )
    };
    let first = guard("ctorApart");
    let pairs = why_pairs(&definition(&apart_unit_tests(), &first, &nested(&first)));
    assert!(pairs.is_empty(), "{pairs:#?}");
    let without_written = switches::Switches {
        drop_guards_as_written: true,
        ..Default::default()
    };
    let open = switches::with(without_written, || {
        why_pairs(&definition(&apart_unit_tests(), &first, &nested(&first)))
            .iter()
            .map(|pair| pair.reason.clone())
            .collect::<Vec<_>>()
    });
    assert_eq!(open, [UnjoinedReason::ConditionOpen]);
    let other = definition(&apart_unit_tests(), &first, &nested(&guard("otherApart")));
    let pairs = why_pairs(&other);
    assert_eq!(pairs.len(), 1, "{pairs:#?}");
    assert_eq!(
        pairs[0].reason,
        UnjoinedReason::ConditionOpen,
        "{:#?}",
        pairs[0]
    );
}
