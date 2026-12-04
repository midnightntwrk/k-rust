//! The parametric premise, checked (PJ-34, U34f; kink `trust.md`, "What a kill trusts"): claim
//! removal keeps the prelude's hooked and `concrete` equations when a patch inserts a fresh
//! constructor, on the premise that a prelude equation that names no symbol of the importing
//! definition stays true for any constructor the definition adds. That is a fact about k-rust's
//! hooks as well as about the prelude's text, so it is not taken on trust alone for the seven
//! equations whose eight claims (`|Set`'s is both hooked and `concrete`) U34f's probe found
//! unsupported under the rule without it: K-EQUAL's `=/=K` equation and its two `#if` equations,
//! LIST's `pushList`, SET's `|Set`, and STRING's two `findChar` equations.
//!
//! Over `testdata/k/insertion/premise.k` with a fresh constructor `fresh(Int)` inserted at the
//! user sort Val, each equation's left-hand side and its right-hand side on the same terms (its
//! `requires` holding) are simplified by k-rust's backend and must give the expected value. For
//! the hooks with a builtin (`KEQUAL.ne`, `KEQUAL.ite`, `SET.union`) the builtin itself is also
//! applied to the normalized arguments and must give the equation's value, so the agreement is
//! the builtin's and does not rest on the order in which the simplifier tries a builtin and its
//! symbol's equations (that order is not pinned here); `KEQUAL.ne` alone may give none instead,
//! at a pair of items injected from two sorts (below). `pushList` and `findChar` have no builtin
//! (k-rust-backend `builtin/evaluated.rs` `NOT_EVALUATED`): their equations are their meaning,
//! and the check is that they evaluate; the LIST and STRING dispatch pins fail the day a builtin
//! is added. `findChar` takes only strings, so no fresh value reaches it: it is in the list
//! because its equation reaches `#if`, which is checked on fresh values. `==K`'s and `=/=K`'s
//! builtin (`KEQUAL.eq`, `KEQUAL.ne`) is probed rather than pinned: both decide, as negations,
//! the K pairs a fresh value of a user sort reaches, in a default-mode request as kink's runs read
//! them, in the definition; out of it (no sort graph) they may decline together a pair of items
//! injected from two sorts ([`assert_kequal_agrees`]; with no sort graph they cannot tell whether
//! the two sorts share elements, so declining is the sound answer there).
//! Since k-rust's KEQUAL (e1 2026-12-03) a fresh constructor term compared with itself is
//! equal only under t400's `one-value`, which such a request takes and records beside t397's
//! `functional-axiom`, and which a request of no scope does not take. Where `==K` withholds (a fresh
//! constructor at a Map cell collection's instance sort, `insertion/premise-cells.k`, against its
//! collection) `=/=K`'s equation still agrees with the hook. The prelude's equations and the
//! other hook code they are checked against are pinned (`PREMISE_PASSAGES`): a change of either
//! fails here and must be read again.

#[path = "../../../testdata/k/support.rs"]
mod support;

#[path = "../../../testdata/k/passage.rs"]
mod passage;

use k_rust::backend::{Backend, BackendOptions};
use k_rust::definition::{AttributeKey, Attributes, ProductionItem, Sentence};
use k_rust::k_rust_backend::builtin::{BuiltinResult, evaluate_hook};
use k_rust::k_rust_backend::definition::Admission;
use k_rust::k_rust_backend::open_point::{ParameterReading, ReadingMode, read_request};
use k_rust::kast::identifier::{encode, encode_label};
use k_rust::kast::{Label, Sort};
use k_rust::kompile::initial_configuration::{kore_application, kore_sort};
use k_rust::kore::ast::Pattern;
use kink_patch::{Baseline, ClaimSupport, Edit, InsertPosition, Patch, apply};

const MAIN: &str = "PREMISE";

fn baseline() -> Baseline {
    support::load_path(&support::dir().join("insertion/premise.k"), MAIN)
}

/// The patch that inserts the fresh constructor `fresh(Int)` of sort Val.
fn fresh_constructor() -> Patch {
    fresh_constructor_at(MAIN, "Val")
}

/// The patch that inserts the fresh constructor `fresh(Int)` of sort `sort` at the end of
/// `module`.
fn fresh_constructor_at(module: &str, sort: &str) -> Patch {
    Patch::new(vec![Edit::InsertSentence {
        position: InsertPosition::ModuleEnd(module.to_owned()),
        ordinal: 0,
        sentence: Sentence::Production {
            label: Some(Label::new("fresh")),
            parameters: Vec::new(),
            sort: Sort::new(sort),
            items: vec![
                ProductionItem::Terminal("fresh".to_owned()),
                ProductionItem::Terminal("(".to_owned()),
                ProductionItem::NonTerminal {
                    sort: Sort::new("Int"),
                    name: None,
                },
                ProductionItem::Terminal(")".to_owned()),
            ],
            attributes: Attributes::default(),
        },
    }])
    .expect("patch")
}

/// KORE terms over the mutant: symbols are found by their hook, so that the check names the
/// prelude's symbols as the backend dispatches them.
struct Terms<'b> {
    baseline: &'b Baseline,
}

impl Terms<'_> {
    /// The KORE symbol of the one production hooked `hook`.
    fn hooked(&self, hook: &str) -> String {
        let mut labels = self
            .baseline
            .definition()
            .modules
            .iter()
            .flat_map(|module| &module.local_sentences)
            .filter_map(|sentence| match &**sentence {
                Sentence::Production {
                    label: Some(label),
                    attributes,
                    ..
                } if attributes.string(AttributeKey::Hook) == Some(hook) => {
                    Some(label.name.clone())
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        labels.dedup();
        let [label] = labels.as_slice() else {
            panic!("one production hooked {hook}: {labels:?}");
        };
        encode_label(label)
    }

    fn hook(&self, hook: &str, arguments: Vec<Pattern>) -> Pattern {
        kore_application(&self.hooked(hook), Vec::new(), arguments)
    }

    fn ite(sort: &str, condition: Pattern, then: Pattern, otherwise: Pattern) -> Pattern {
        kore_application(
            &encode_label("ite"),
            vec![kore_sort(sort)],
            vec![condition, then, otherwise],
        )
    }

    fn fresh(value: i64) -> Pattern {
        kore_application(
            &encode_label("fresh"),
            Vec::new(),
            vec![support::int(value)],
        )
    }

    fn z() -> Pattern {
        kore_application(&encode_label("z"), Vec::new(), Vec::new())
    }

    fn item(value: Pattern) -> Pattern {
        Self::injection("SortVal", "SortKItem", value)
    }

    fn injection(from: &str, to: &str, value: Pattern) -> Pattern {
        kore_application("inj", vec![kore_sort(from), kore_sort(to)], vec![value])
    }

    /// The one-item K sequence of a Val.
    fn k(value: Pattern) -> Pattern {
        Self::k_of("SortVal", value)
    }

    /// The one-item K sequence of `value`, of sort `sort`.
    fn k_of(sort: &str, value: Pattern) -> Pattern {
        kore_application(
            "kseq",
            Vec::new(),
            vec![Self::injection(sort, "SortKItem", value), Self::dotk()],
        )
    }

    fn dotk() -> Pattern {
        kore_application("dotk", Vec::new(), Vec::new())
    }

    fn boolean(value: bool) -> Pattern {
        Pattern::DomainValue {
            sort: kore_sort("SortBool"),
            value: value.to_string().into(),
        }
    }

    fn string(value: &str) -> Pattern {
        Pattern::DomainValue {
            sort: kore_sort("SortString"),
            value: value.into(),
        }
    }

    fn list(&self, values: &[i64]) -> Pattern {
        self.collection("LIST", values)
    }

    fn set(&self, values: &[i64]) -> Pattern {
        self.collection("SET", values)
    }

    /// The collection of the fresh values, as concatenated elements.
    fn collection(&self, namespace: &str, values: &[i64]) -> Pattern {
        let elements = values
            .iter()
            .map(|value| {
                self.hook(
                    &format!("{namespace}.element"),
                    vec![Self::item(Self::fresh(*value))],
                )
            })
            .collect::<Vec<_>>();
        elements
            .into_iter()
            .reduce(|left, right| self.hook(&format!("{namespace}.concat"), vec![left, right]))
            .expect("a nonempty collection")
    }

    /// `findChar(S1, S2, I)`'s right-hand side in domains.md, `S2 =/=String ""`.
    fn find_char_rhs(&self, s1: &str, s2: &str, i: i64) -> Pattern {
        let substr = |from: Pattern, to: Pattern| {
            self.hook("STRING.substr", vec![Self::string(s2), from, to])
        };
        let length = self.hook("STRING.length", vec![Self::string(s2)]);
        let find_string = || {
            self.hook(
                "STRING.find",
                vec![
                    Self::string(s1),
                    substr(support::int(0), support::int(1)),
                    support::int(i),
                ],
            )
        };
        let find_char = || {
            self.hook(
                "STRING.findChar",
                vec![
                    Self::string(s1),
                    substr(support::int(1), length.clone()),
                    support::int(i),
                ],
            )
        };
        let missing = |found: Pattern| self.hook("INT.eq", vec![found, support::int(-1)]);
        Self::ite(
            "SortInt",
            missing(find_string()),
            find_char(),
            Self::ite(
                "SortInt",
                missing(find_char()),
                find_string(),
                self.hook("INT.min", vec![find_string(), find_char()]),
            ),
        )
    }
}

/// `pattern` simplified as a request of kink's reading mode, default (KEQUAL, e1 2026-12-03): a
/// value resting only on decided readings, as every kill kink reports does. Since KEQUAL a
/// comparison resting on a t400-selected constructor's one value takes t400's reading, which no
/// scope-less simplification takes (it withholds), so the premise is checked where kink's runs
/// meet it.
fn simplify(backend: &mut Backend, pattern: &Pattern) -> Pattern {
    simplify_reading(backend, pattern).0
}

/// [`simplify`], with the decided readings the value rests on (the definition's load readings
/// among them).
fn simplify_reading(backend: &mut Backend, pattern: &Pattern) -> (Pattern, Vec<ParameterReading>) {
    backend
        .simplify_kore_reading(None, pattern, Admission::Unverified, ReadingMode::Default)
        .unwrap_or_else(|error| panic!("{pattern:?} simplifies: {error:?}"))
        .decided()
        .unwrap_or_else(|| panic!("{pattern:?}: an open point or an undecided reading"))
}

/// The end-count pair a comparison of a fresh constructor term with itself rests on (T400-END's
/// pair at a constructor declared `functional{}()`, which kompile gives every constructor): its
/// at most one value is t400's `one-value`, beside t397's `functional-axiom`.
const ONE_VALUE_PAIR: [(&str, &str); 2] = [
    ("constructor-term-value-count", "one-value"),
    ("functional-attribute-meaning", "functional-axiom"),
];

/// Whether `readings` hold [`ONE_VALUE_PAIR`].
fn rests_on_one_value(readings: &[ParameterReading]) -> bool {
    ONE_VALUE_PAIR.iter().all(|(parameter, reading)| {
        readings
            .iter()
            .any(|taken| taken.parameter == *parameter && taken.reading == *reading)
    })
}

/// The backend of the mutant `patch` makes of `baseline`, whose main module is `main`, after
/// checking that claim removal keeps the prelude's claims for it (the premise applies to it).
fn mutant_backend(baseline: &Baseline, patch: &Patch, main: &str) -> Backend {
    let withdrawal = ClaimSupport::new(baseline)
        .withdraw(baseline, patch)
        .expect("the patch applies");
    assert!(withdrawal.trusted(), "{:?}", withdrawal.unsupported);
    let mutant = apply(baseline, patch).expect("the patch applies");
    let compiled = support::compile(&mutant.to_loaded(baseline).expect("the mutant relinks"))
        .expect("the mutant compiles");
    Backend::new(
        &compiled.definition_kore,
        encode(main),
        BackendOptions::DEFAULT,
    )
    .expect("backend")
}

/// On terms built with the fresh constructor, each blocking prelude equation's left-hand side,
/// which the backend evaluates by its hook where it has a builtin, is the value the equation's
/// right-hand side gives, and that value is the one expected.
#[test]
fn the_prelude_equations_agree_with_the_hooks_on_a_fresh_constructor() {
    let baseline = baseline();
    let mut backend = mutant_backend(&baseline, &fresh_constructor(), MAIN);
    let terms = Terms {
        baseline: &baseline,
    };
    for (name, left, right, expected) in cases(&terms) {
        let by_hook = simplify(&mut backend, &left);
        let by_equation = simplify(&mut backend, &right);
        let expected = simplify(&mut backend, &expected);
        assert_eq!(
            by_hook, by_equation,
            "{name}: the hook and the equation disagree on {left:?}"
        );
        assert_eq!(by_hook, expected, "{name}: {left:?}");
        match builtin_of(name) {
            // Out of the definition `KEQUAL.ne` declines a fresh item against an Int item (two
            // sorts, which with no sort graph may share elements); a builtin that gives no value
            // contradicts no equation, and the in-definition value of both hooks at such a pair
            // is checked by `kequal_decides_the_pairs_a_fresh_value_reaches_and_its_negation_agrees`.
            Some(hook @ "KEQUAL.ne") => {
                builtin_gives(&mut backend, name, hook, &left, &by_equation);
            }
            Some(hook) => {
                assert_builtin_gives(&mut backend, name, hook, &left, &by_equation);
            }
            None => {}
        }
    }
}

/// The hook whose builtin a case's left-hand side applies, for the cases whose hook has one
/// (`=/=K`'s `KEQUAL.ne`, `#if`'s `KEQUAL.ite`, `|Set`'s `SET.union`); `pushList` and `findChar`
/// have none.
fn builtin_of(name: &str) -> Option<&'static str> {
    match name {
        "=/=K" => Some("KEQUAL.ne"),
        "#if (K)" | "#if (Val)" => Some("KEQUAL.ite"),
        "|Set" => Some("SET.union"),
        _ => None,
    }
}

/// The builtin of `hook` itself gives the equation's value on `left`'s arguments (each
/// simplified to its normal form first): the agreement above is the builtin's, whatever order
/// the simplifier tries a hook's builtin and its symbol's equations in. Without this, a
/// builtin that gave no value would leave the simplifier to the equation, and the two sides
/// would agree by construction. The builtin is applied inside a default-mode request
/// (`read_request`), as kink's runs apply it, and its value must rest on decided readings only;
/// they are returned.
fn assert_builtin_gives(
    backend: &mut Backend,
    name: &str,
    hook: &str,
    left: &Pattern,
    value: &Pattern,
) -> Vec<ParameterReading> {
    builtin_gives(backend, name, hook, left, value)
        .unwrap_or_else(|| panic!("{name}: {hook}'s builtin gives no value on {left:?}"))
}

/// [`assert_builtin_gives`], where the builtin may give no value (`NotApplicable`): `None`
/// there, and otherwise the readings its value, which must be `value`, rests on. An error, a
/// refusal or an answer resting on an open point fails as there.
///
/// The builtin is applied as `evaluate_hook` applies it, out of the definition: with no sort
/// graph. k-rust's evaluation of a loaded definition's hooked application
/// (`builtin::evaluate_in_definition`, with the definition's sort graph) is crate-private, so a
/// pair the builtin declines out of the definition (two items injected from different sorts) is
/// probed in the definition only through the simplifier.
fn builtin_gives(
    backend: &mut Backend,
    name: &str,
    hook: &str,
    left: &Pattern,
    value: &Pattern,
) -> Option<Vec<ParameterReading>> {
    let Pattern::Application { arguments, .. } = left else {
        panic!("{name}: a hooked application");
    };
    let arguments = arguments
        .iter()
        .map(|argument| simplify(backend, argument))
        .collect::<Vec<_>>();
    let (result, value) = backend
        .with_solver(None, |definition, _| {
            let internal = |pattern: &Pattern| {
                definition
                    .admit_unverified(pattern, &[])
                    .internalize_term()
                    .unwrap_or_else(|error| panic!("{name}: {pattern:?}: {error:?}"))
            };
            let arguments = arguments.iter().map(internal).collect::<Vec<_>>();
            let answer = read_request(ReadingMode::Default, definition, &[], || {
                evaluate_hook(hook, &arguments)
            });
            Ok::<_, k_rust::backend::BackendError>((answer.decided(), internal(value)))
        })
        .expect("the definition loads");
    match result {
        Some((Ok(Ok(BuiltinResult::Value(given))), readings)) => {
            assert_eq!(
                given, value,
                "{name}: {hook}'s builtin and the equation disagree"
            );
            Some(readings)
        }
        Some((Ok(Ok(BuiltinResult::NotApplicable)), readings)) => {
            assert!(
                readings.is_empty(),
                "{name}: {hook}'s builtin gives no value yet takes {readings:?}"
            );
            None
        }
        Some((other, readings)) => {
            panic!("{name}: {hook}'s builtin gives no value: {other:?} under {readings:?}")
        }
        None => panic!("{name}: {hook}'s builtin rests on an open point or an undecided reading"),
    }
}

/// The ground pairs of K operands `=/=K`'s equation is checked on, with whether they differ: the
/// kinds of pair a fresh value of a user sort reaches. Two applications of the fresh constructor
/// at different and at equal arguments, the fresh constructor against another constructor of its
/// sort, a fresh item against an item of another sort (Int), and the empty sequence against a
/// one-item sequence.
fn kequal_pairs() -> Vec<(Pattern, Pattern, bool)> {
    kequal_pairs_across()
        .into_iter()
        .map(|(left, right, differ, _)| (left, right, differ))
        .collect()
}

/// [`kequal_pairs`], each with whether its operands are items injected from two different sorts
/// (`across`): only there may the builtins decline out of the definition, which `evaluate_hook`
/// does at k-rust main a9235d61b1 for the fresh item against the Int item (soundly, with no sort
/// graph: see [`kequal_decides_the_pairs_a_fresh_value_reaches_and_its_negation_agrees`]).
fn kequal_pairs_across() -> Vec<(Pattern, Pattern, bool, bool)> {
    let (f1, f2) = (Terms::fresh(1), Terms::fresh(2));
    vec![
        (Terms::k(f1.clone()), Terms::k(f2), true, false),
        (Terms::k(f1.clone()), Terms::k(f1.clone()), false, false),
        (Terms::k(f1.clone()), Terms::k(Terms::z()), true, false),
        (
            Terms::k(f1.clone()),
            Terms::k_of("SortInt", support::int(1)),
            true,
            true,
        ),
        (Terms::dotk(), Terms::k(f1), true, false),
    ]
}

/// The two `KEQUAL` builtins on `operands` agree with a pair that differs (`differ`) or not, as
/// kink's runs meet them. Out of the definition ([`builtin_gives`]) both give their value, as
/// negations, or both decline, and they may decline only `across` sorts; where they give one, it
/// rests on t400's one value exactly where the pair is
/// one term compared with itself (`same`). In the definition (the simplifier, the definition's
/// sort graph at hand) `==K`, no equation of which applies to a pair of K items, gives
/// `!differ`, and `=/=K` gives `differ`, resting on the one value exactly where `same`.
fn assert_kequal_agrees(
    backend: &mut Backend,
    terms: &Terms,
    name: &str,
    operands: Vec<Pattern>,
    differ: bool,
    across: bool,
) {
    let same = !differ;
    let equal = builtin_gives(
        backend,
        name,
        "KEQUAL.eq",
        &terms.hook("KEQUAL.eq", operands.clone()),
        &Terms::boolean(!differ),
    );
    let unequal = builtin_gives(
        backend,
        name,
        "KEQUAL.ne",
        &terms.hook("KEQUAL.ne", operands.clone()),
        &Terms::boolean(differ),
    );
    match (equal, unequal) {
        (Some(equal), Some(unequal)) => {
            for readings in [&equal, &unequal] {
                assert_eq!(rests_on_one_value(readings), same, "{name}: {readings:?}");
            }
        }
        (None, None) => assert!(
            across,
            "{name}: KEQUAL declines out of the definition on {operands:?}, items of one sort"
        ),
        (equal, unequal) => panic!(
            "{name}: KEQUAL.eq ({equal:?}) and KEQUAL.ne ({unequal:?}) neither decide nor decline together on {operands:?}"
        ),
    }
    for (hook, value) in [("KEQUAL.eq", !differ), ("KEQUAL.ne", differ)] {
        let (given, readings) = simplify_reading(backend, &terms.hook(hook, operands.clone()));
        let expected = simplify(backend, &Terms::boolean(value));
        assert_eq!(
            given, expected,
            "{name}: {hook} in the definition on {operands:?}"
        );
        assert_eq!(
            rests_on_one_value(&readings),
            same,
            "{name}: {hook}: {readings:?}"
        );
    }
}

/// `==K`'s builtin itself (`KEQUAL.eq`, applied to the normalized operands) decides each pair of
/// [`kequal_pairs`], and `=/=K`'s (`KEQUAL.ne`) gives the negation: so the right-hand side
/// `notBool (K1 ==K K2)` of `=/=K`'s equation is the builtin's value too, not a value the
/// simplifier found some other way. This replaces the digest pin of `builtin.rs` `fn kequal(`
/// (see [`the_premise_passages_are_pinned`]).
///
/// Re-derived (2026-12-03, k-rust T396UNIFY at main a9235d61b1): out of the definition, with no
/// sort graph (`evaluate_hook`), both builtins now decline the fresh item against an Int item,
/// `inj{Val,KItem}(fresh(1))` against `inj{Int,KItem}(1)`, where they gave `false` and `true`.
/// They decline together, so the premise is not contradicted. Out of the definition a probe at a9235d61b1
/// found an injected constructor application against an injected domain value of another sort
/// declined (`fresh(1)` or `z` against an Int item, `fresh(1)` against a String item) and two
/// injected domain values of two sorts decided (an Int item against a String item), so the
/// decline follows the constructor-against-domain-value shape rather than the missing subsort
/// order alone. With Val and Int unrelated, or under `Int < Val` (kk:t401-inj-ctor-distinct
/// (1)), the pair is apart; under `Val < Int` the two injections share elements by coherence and
/// kk:t401 (3) says nothing. Out of the definition there is no sort graph, so nothing rules out
/// `Val < Int`, and the pair is not decided there: the decline is sound (kink, 2026-12-03, by
/// meaning; no k-rust ruling is asked, since kink's runs never apply a hook out of the
/// definition). In the definition, where `premise.k`
/// relates Val to no builtin sort, `==K` simplifies to `false` and `=/=K` to `true` reading
/// nothing: the pair is decided as kink's runs meet it. What is no longer shown at that pair is that the in-definition
/// value is `KEQUAL.ne`'s builtin's rather than `=/=K`'s equation's (`==K` has no equation at two
/// K items, so its value is the builtin's): k-rust's in-definition hook application is
/// crate-private ([`builtin_gives`]). A builtin that gives no value contradicts no equation, so
/// the premise does not rest on it.
#[test]
fn kequal_decides_the_pairs_a_fresh_value_reaches_and_its_negation_agrees() {
    let baseline = baseline();
    let mut backend = mutant_backend(&baseline, &fresh_constructor(), MAIN);
    let terms = Terms {
        baseline: &baseline,
    };
    for (left, right, differ, across) in kequal_pairs_across() {
        // `fresh(1)` against itself is equal only where `fresh(1)` denotes one element: in a
        // default-mode request both hooks take the end-count pair and record it (KEQUAL, a8's
        // reading); the pairs that differ are apart in every reading and take nothing of t400.
        assert_eq!(left == right, !differ);
        assert_kequal_agrees(
            &mut backend,
            &terms,
            "KEQUAL",
            vec![left, right],
            differ,
            across,
        );
    }
}

const CELLS: &str = "PREMISE-CELLS";

/// The one place `==K` withholds in the definition on a pair a fresh value reaches (k-rust
/// `cell-below-its-collection`, `docs/compatibility.md`):
/// an injected instance of a cell collection whose one-instance collection krust does not build
/// against an injected collection of that cell sort. A fresh constructor reaches it when it is
/// inserted at a Map cell collection's instance sort (`premise-cells.k`'s AcctCell): `fresh(1)`
/// is no application of the cell the key equation projects, so no key is computed and its
/// injection is kept. Claim removal keeps the prelude's claims for that insertion (checked in
/// [`mutant_backend`]), so the premise meets the pair.
///
/// What the premise needs there is that `=/=K`'s equation is not contradicted by the hook. A
/// hook that gives no value contradicts no equation, so it is enough that `KEQUAL.eq` and
/// `KEQUAL.ne` decline together rather than one of them deciding: the assertions that neither
/// simplified `==K` nor simplified `=/=K` is a Bool value show that. Once `KEQUAL.ne` declines,
/// the simplifier is left to the equation, so the simplified `K1 =/=K K2` equalling the
/// simplified `notBool (K1 ==K K2)` holds by construction; it is asserted only as a check of
/// that. No claim kink-patch keeps is contradicted, and kink-patch reads no `==K` value itself
/// (its `src/` names `==K` only in the catalogue's operator table). In contrast, `fresh(1)` against
/// `fresh(2)` (both kept, one source) is decided by the builtin, and against an Int item (sorts
/// the definition relates by no subsort) in the definition, out of which the builtins decline it
/// together, as at [`kequal_pairs`]'s Int item ([`assert_kequal_agrees`]).
#[test]
fn kequal_withholds_together_at_a_fresh_cell_and_its_collection_and_the_equation_agrees() {
    let baseline = support::load_path(&support::dir().join("insertion/premise-cells.k"), CELLS);
    let mut backend = mutant_backend(&baseline, &fresh_constructor_at(CELLS, "AcctCell"), CELLS);
    let terms = Terms {
        baseline: &baseline,
    };
    let cell = |label: &str, argument: Pattern| {
        kore_application(&encode_label(label), Vec::new(), vec![argument])
    };
    let account = kore_application(
        &encode_label("<acct>"),
        Vec::new(),
        vec![
            cell("<id>", support::int(1)),
            cell("<bal>", support::int(0)),
        ],
    );
    let kept = Terms::k_of("SortAcctCell", Terms::fresh(1));
    // The collection of the one account, as krust builds it from the account's injection.
    let collection = Terms::k_of(
        "SortAcctCellMap",
        Terms::injection("SortAcctCell", "SortAcctCellMap", account),
    );
    let bool_sort = kore_sort("SortBool");
    let is_bool = |pattern: &Pattern| match pattern {
        Pattern::DomainValue { sort, .. } => *sort == bool_sort,
        _ => false,
    };
    for (left, right) in [
        (kept.clone(), collection.clone()),
        (collection, kept.clone()),
    ] {
        let operands = vec![left, right];
        let by_hook = simplify(&mut backend, &terms.hook("KEQUAL.ne", operands.clone()));
        let equal = simplify(&mut backend, &terms.hook("KEQUAL.eq", operands.clone()));
        let by_equation = simplify(
            &mut backend,
            &terms.hook("BOOL.not", vec![terms.hook("KEQUAL.eq", operands)]),
        );
        assert_eq!(
            by_hook, by_equation,
            "=/=K: the hook and the equation disagree at a cell and its collection"
        );
        // The fixture reaches the withholding: neither `==K` nor `=/=K` is decided.
        assert!(!is_bool(&by_hook), "=/=K decided: {by_hook:?}");
        assert!(!is_bool(&equal), "==K decided: {equal:?}");
    }
    for (other, differ, across) in [
        (Terms::k_of("SortAcctCell", Terms::fresh(2)), true, false),
        (kept.clone(), false, false),
        (Terms::k_of("SortInt", support::int(1)), true, true),
    ] {
        let operands = vec![kept.clone(), other];
        // Only `fresh(1)` against itself rests on its one value (KEQUAL).
        assert_kequal_agrees(
            &mut backend,
            &terms,
            "KEQUAL (cells)",
            operands.clone(),
            differ,
            across,
        );
        let by_hook = simplify(&mut backend, &terms.hook("KEQUAL.ne", operands.clone()));
        let by_equation = simplify(
            &mut backend,
            &terms.hook("BOOL.not", vec![terms.hook("KEQUAL.eq", operands)]),
        );
        assert_eq!(by_hook, by_equation, "=/=K (cells)");
        let differ = simplify(&mut backend, &Terms::boolean(differ));
        assert_eq!(by_hook, differ, "=/=K (cells)");
    }
}

/// Each checked equation's instances: its name, its left-hand side, its right-hand side on the
/// same terms, and the value expected of both.
fn cases(terms: &Terms) -> Vec<(&'static str, Pattern, Pattern, Pattern)> {
    let (f1, f2) = (Terms::fresh(1), Terms::fresh(2));
    let mut cases = Vec::new();

    // rule K1:K =/=K K2:K => notBool (K1 ==K K2)
    for (left, right, differ) in kequal_pairs() {
        cases.push((
            "=/=K",
            terms.hook("KEQUAL.ne", vec![left.clone(), right.clone()]),
            terms.hook("BOOL.not", vec![terms.hook("KEQUAL.eq", vec![left, right])]),
            Terms::boolean(differ),
        ));
    }
    // rule #if C:Bool #then B1::K #else _ #fi => B1 requires C, and its `notBool C` twin, at K
    // and at the user sort.
    for condition in [true, false] {
        let chosen = if condition { &f1 } else { &f2 };
        cases.push((
            "#if (K)",
            Terms::ite(
                "SortK",
                Terms::boolean(condition),
                Terms::k(f1.clone()),
                Terms::k(f2.clone()),
            ),
            Terms::k(chosen.clone()),
            Terms::k(chosen.clone()),
        ));
        cases.push((
            "#if (Val)",
            Terms::ite("SortVal", Terms::boolean(condition), f1.clone(), f2.clone()),
            chosen.clone(),
            chosen.clone(),
        ));
    }
    // rule pushList(K::KItem, L1::List) => ListItem(K) L1
    cases.push((
        "pushList",
        terms.hook(
            "LIST.push",
            vec![Terms::item(f1.clone()), terms.list(&[2, 3])],
        ),
        terms.hook(
            "LIST.concat",
            vec![
                terms.hook("LIST.element", vec![Terms::item(f1.clone())]),
                terms.list(&[2, 3]),
            ],
        ),
        terms.list(&[1, 2, 3]),
    ));
    // rule S1:Set |Set S2:Set => S1 (S2 -Set S1) [concrete]: both operands are ground.
    let (s1, s2) = (terms.set(&[1, 2]), terms.set(&[2, 3]));
    cases.push((
        "|Set",
        terms.hook("SET.union", vec![s1.clone(), s2.clone()]),
        terms.hook(
            "SET.concat",
            vec![s1.clone(), terms.hook("SET.difference", vec![s2, s1])],
        ),
        terms.set(&[1, 2, 3]),
    ));
    // rule findChar(S1:String, S2:String, I:Int) => #if ... #fi requires S2 =/=String "", and
    // rule findChar(_, "", _) => -1. Their arguments are strings, so no fresh value reaches them;
    // they rest on `#if`, checked above.
    cases.push((
        "findChar",
        terms.hook(
            "STRING.findChar",
            vec![Terms::string("abcb"), Terms::string("cb"), support::int(0)],
        ),
        terms.find_char_rhs("abcb", "cb", 0),
        support::int(1),
    ));
    cases.push((
        "findChar (empty)",
        terms.hook(
            "STRING.findChar",
            vec![Terms::string("abc"), Terms::string(""), support::int(0)],
        ),
        support::int(-1),
        support::int(-1),
    ));
    cases
}

/// The k-rust passages the check rests on: the prelude's equations as written, and the backend's
/// builtins of `#if` and `|Set` and the KEQUAL and SET dispatches,
/// and the LIST and STRING dispatches, where `LIST.push` and `STRING.findChar` have no builtin.
///
/// Converted (pins are no evidence, owner, 2026-11-28: a digest of k-rust text is a change
/// trigger, not evidence, and a function-body digest is dropped in favour of a probe of what kink
/// derives from the function): the digest of `builtin.rs` `fn kequal(`, the builtin of both `==K`
/// and `=/=K`, is dropped. It turned red at k-rust's `cell-below-its-collection` change (branch
/// `krust-blocked-cell-collection`, `09870c3330`), which added the arm
/// `InjectionEquality::Withheld => return Ok(None)`: `==K` now leaves unevaluated a pair of
/// injections that meet at a cell collection where krust does not build the instance's
/// one-instance collection. The premise needs only that `=/=K`'s equation agrees with the hook;
/// the arm returns before `negate` is read, so `KEQUAL.eq` and `KEQUAL.ne` decline together and
/// no kept claim is contradicted. What kink relies on is now probed instead:
/// [`kequal_decides_the_pairs_a_fresh_value_reaches_and_its_negation_agrees`] (both builtins
/// decide, as negations, the pairs a fresh value of a user sort reaches) and
/// [`kequal_withholds_together_at_a_fresh_cell_and_its_collection_and_the_equation_agrees`] (the
/// equation still agrees where the new arm withholds, which a fresh constructor at a cell
/// collection's instance sort reaches). The digest of `fn evaluate_equality(`'s head is dropped
/// on the same ground. It turned red at k-rust `b5f7dc7fec` (branch
/// `krust-ctor-value-count-recorded`), where `true` now asks `constructor-term-value-count` of an
/// operand resting on `one-value` and leaves the application unevaluated where it is not read.
/// `kequal` maps that one answer into both builtins (`equal != negate`), so `KEQUAL.eq` and
/// `KEQUAL.ne` still decide or decline together, which the two probes above test. The other
/// entries are unchanged.
#[test]
fn the_premise_passages_are_pinned() {
    passage::assert_pinned(&k_rust_tree(), &PREMISE_PASSAGES);
}

fn k_rust_tree() -> std::path::PathBuf {
    kink_patch::repo::repo_root().to_path_buf()
}

const DOMAINS: &str = "crates/k-rust/builtin/domains.md";
const BUILTIN: &str = "crates/k-rust-backend/src/builtin.rs";

const PREMISE_PASSAGES: [passage::Passage; 11] = [
    passage::Passage {
        file: DOMAINS,
        anchor: "### Implementation of Bytes",
        opening: "rule K1:K =/=K K2:K => notBool (K1 ==K K2)",
        lines: 1,
        digest: "59d5c1ca6c88b123bcc5a5751629855b0a6922794af5efb7aeb8c2a6b6e77d09",
    },
    passage::Passage {
        file: DOMAINS,
        anchor: "### Implementation of Bytes",
        opening: "rule #if C:Bool #then B1::K #else _ #fi => B1 requires C",
        lines: 2,
        digest: "ec040bdb655c8b62b4dc4b4b2f4a249dcea243855b98be563d18b5e0c1054bd5",
    },
    passage::Passage {
        file: DOMAINS,
        anchor: "### List prepend",
        opening: "rule pushList(K::KItem, L1::List) => ListItem(K) L1",
        lines: 1,
        digest: "5cf7feab3819cdf1e4081559808b315197ec4fb179535e177aee5e54469ae404",
    },
    passage::Passage {
        file: DOMAINS,
        anchor: "### Set union",
        opening: "rule S1:Set |Set S2:Set => S1 (S2 -Set S1) [concrete]",
        lines: 1,
        digest: "fb8ec919085d7d96d3354a768ebffc486ae5815ce22bec9311d4df5e5859af5e",
    },
    passage::Passage {
        file: DOMAINS,
        anchor: "### Implementation of Strings",
        opening: "rule findChar(S1:String, S2:String, I:Int)",
        lines: 2,
        digest: "e6b7a14f33486516d62c8c3f975f8301462087a0b1577a8556c3b3a45b6a1a3a",
    },
    passage::Passage {
        file: BUILTIN,
        anchor: "fn evaluate_hook_with_context(",
        opening: "\"KEQUAL.ite\" => kequal_ite(arguments),",
        lines: 3,
        digest: "a9e9078660f2e9b72771ea120bf09d678724c04f62440c79f9c1f24d81605950",
    },
    // Re-pin (2026-12-02; k-rust INTEG8, hooksort4 `7c2d0ec0c2`, "hook-table readers and result
    // placement go by the sort's hook"; 8a320e49 -> 39b749dd, 19 -> 29 lines): `#if`'s builtin
    // now takes its condition at every sort hooked `BOOL.Bool`, whatever the sort's name
    // (kk:t405-hook-attribute D), where it took `Bool` alone. Its choice is unchanged: `true` gives
    // the then-branch, `false` the else-branch, an undecided condition leaves it unevaluated.
    // The premise needs only that the builtin agrees with `#if`'s two equations wherever an
    // equation reads the condition, a `Bool`, which it still does; a condition at another sort
    // hooked `BOOL.Bool` is one no equation of `#if` reads. So the check stands on the same ground.
    passage::Passage {
        file: BUILTIN,
        anchor: "fn kequal_ite(",
        opening: "fn kequal_ite(arguments",
        lines: 29,
        digest: "39b749ddf23b2fd01ecbfcebde054ea80d2c7308fdd90ef3c5bd8b1a3c613c07",
    },
    // Re-anchored (k-rust OTHERHOOKS `051f14eb36`): the dispatch moved, unchanged, from `evaluate`
    // into `evaluate_hook`, which `evaluate` now calls past its repeated-element test; `evaluate`
    // routes a decided answer through hook-at-declared-sort only where a collection sort is of kind
    // `Other` (neither the library's nor a cell collection's). The library `Set` sort the prelude's
    // `|Set` equation is at is no such sort, so `SET.union` is still `union`, as before.
    passage::Passage {
        file: "crates/k-rust-backend/src/builtin/set.rs",
        anchor: "fn evaluate_hook(",
        opening: "\"SET.union\" => union(arguments, result),",
        lines: 1,
        digest: "545fa1f8f01ccaa5e8f99114e264e626356f1039aca7c923799669f551cd8f78",
    },
    // Re-pin (2026-11-30; k-rust `7d656825ad`, `95cea2d3ff`, `30abb11781`, the collection hooks
    // that decide by term identity read the readings that identity rests on; 738932b1 ->
    // f18d9bd5, 32 -> 38 lines): an element both operands hold, which the union keeps once, is now
    // kept once only where it denotes at most one element (`Term::at_most_one_element_read`:
    // kk:t400-ctor-functional's `one-value` at a constructor no written sentence states one value
    // of, kk:t440's sentence (b) at a hookless literal), asked once the union is built
    // (`answer_reading_one_values`); where the reading is not taken the builtin gives no value.
    // Where it gives one, it is the same union of the same element trees as before. A builtin that
    // gives no value contradicts no equation, as at `==K`'s withheld arm (the `fn kequal(`
    // paragraph on `the_premise_passages_are_pinned`): `|Set`'s
    // `[concrete]` equation is left to the simplifier on the same ground operands, and the
    // premise, that the equation stays true for an added constructor, is a fact of the prelude's
    // text, which is unchanged. On the fresh sets checked here the shared `fresh(2)` asks no
    // reading: its arguments are Int literals, no hookless literal, and `fresh` is a constructor
    // the mutant's compiled text writes the one-value sentence (form F1) of (k-rust `kompile`'s
    // `functional_axiom`; `SymbolAttributes::one_value_rests_on_constructor_reading` holds only
    // where none is written, which in a kompiled text its documentation gives as only `kseq` and
    // `dotk`), so the union answers as before without resting on a registry reading. That is read
    // from k-rust's text, not probed: the backend here runs in the default mode, which would also
    // take the reading where asked. What kink needs of the builtin,
    // that it gives the equation's value
    // on ground sets of a fresh constructor sharing an element, is what
    // [`the_prelude_equations_agree_with_the_hooks_on_a_fresh_constructor`] asserts of the builtin
    // itself (`assert_builtin_gives`), so a union that withheld there would fail that test, not
    // only this pin.
    //
    // Re-pin (2026-12-03; k-rust T396UNIFY-17 `4f97081e77` and -18 `82413187b9`, at main
    // a9235d61b1; f18d9bd5 -> 559884be, 38 -> 60 lines, the whole function): one gate was added
    // before the union is built. Where a missing element, one of the smaller operand's the larger
    // lacks by term identity, is not separated by its text from each of the larger's elements
    // (`items::TextSeparation`: some position meets a free constructor's application against a
    // domain value, or a constructor whose clash is not one every reading states), or where it
    // holds a Float zero token against a larger operand holding one (`0.0` against `-0.0`, two
    // elements only under `written-sign`), the builtin gives no value. Re-derived: a builtin that
    // gives no value contradicts no equation, as at the withheld arm above, whether or not the
    // gate withholds more than it must (it treats a constructor against a domain value as
    // unseparated at every position, as the out-of-definition `==K` does at a fresh item against an
    // Int item, [`kequal_decides_the_pairs_a_fresh_value_reaches_and_its_negation_agrees`]); where
    // the builtin gives a value it is
    // the same union of the same element trees as before, kept once where shared as before. So
    // the premise, a fact of the prelude's text, which is unchanged, is checked on the same
    // ground. On the fresh sets checked here (`{fresh(1), fresh(2)}` and `{fresh(2), fresh(3)}`,
    // of one size) the missing element, `fresh(1)` or `fresh(3)` as `smaller_first` picks the
    // side, is an application of a free constructor kompile declares `constructor{}()` over an Int
    // literal, separated by its text from the other side's elements (one root symbol, the
    // literals the only difference), so the
    // gate does not fire: [`the_prelude_equations_agree_with_the_hooks_on_a_fresh_constructor`]
    // asserts of the builtin itself that it gives the equation's value there, and it does at
    // a9235d61b1 in both profiles.
    passage::Passage {
        file: "crates/k-rust-backend/src/builtin/set.rs",
        anchor: "fn union(",
        opening: "fn union(arguments",
        lines: 60,
        digest: "559884be2fb4381409686697ef65d47fae6f3b84e1b129a9d160e274f884573e",
    },
    // Re-pin (2026-11-30; k-rust `194dc5aa1c`, LIST.getMInt, updateMInt and sizeMInt evaluated;
    // 6472d9e7 -> a71ab63f, 15 -> 18 lines, the passage still running through the fallback arm):
    // three arms were added, for `LIST.getMInt`, `LIST.updateMInt` and `LIST.sizeMInt`, and the
    // other arms are unchanged. None names `LIST.push`, which still falls to
    // `Unsupported(NotImplemented)` and is still in `builtin/evaluated.rs` `NOT_EVALUATED`, so
    // `pushList` still has no builtin and its equation is still its meaning here.
    //
    // Re-anchored (k-rust OTHERHOOKS `051f14eb36`): the dispatch moved, unchanged, from `evaluate`
    // into `evaluate_hook`; `evaluate` routes a decided answer through hook-at-declared-sort only at
    // a List sort of kind `Other`, and `LIST.push` still falls to the fallback arm.
    passage::Passage {
        file: "crates/k-rust-backend/src/builtin/list.rs",
        anchor: "fn evaluate_hook(",
        opening: "\"LIST.concat\" => concat(arguments, result),",
        lines: 18,
        digest: "a71ab63f3e791f90769607ca7cecf363f21299b36e16e3e85d2f2eec488f5662",
    },
    // Re-pin (k-rust `959040f550`, one total guard at every hook open point; 11106c35 ->
    // aa27c27c): only the `chr` and `ord` arms changed, neither passing the declaration's `total`
    // any more, since the guard now reads it at the open point itself. The arms are the same hooks
    // as before and none names `STRING.findChar`, which still has no builtin; the guard acts only
    // at an open point, which a hook without a builtin never reaches, so its equations are still
    // its meaning here.
    //
    // Re-pin (2026-11-30; k-rust `9784ab64a8`, Float conversions at every format; aa27c27c ->
    // 3fd7f90c, 24 -> 26 lines, the passage still running through the fallback arm): one arm
    // and its comment were added, sending `STRING.string2float` and `STRING.float2string` to
    // `builtin::float`; the other arms are unchanged. Neither hook is `STRING.findChar`, which
    // still falls to `Unsupported(NotImplemented)` and is still in `builtin/evaluated.rs`
    // `NOT_EVALUATED`, so its equations are still its meaning here.
    //
    // Re-pin (k-rust BUILTINWV W4 `1cc8caaa91`; 3fd7f90c -> 5b32f6f8, 26 lines): only the
    // `STRING.token2string` arm changed, now passing the declaration (`token_to_string(arguments,
    // declaration)`: a value only at a token of a sort with no hook, withheld at a hooked sort).
    // No arm names `STRING.findChar`, which still falls to `Unsupported(NotImplemented)`, so its
    // equations are still its meaning here.
    passage::Passage {
        file: "crates/k-rust-backend/src/builtin/string.rs",
        anchor: "pub(super) fn evaluate(",
        opening: "\"STRING.eq\" =>",
        lines: 26,
        digest: "5b32f6f8379fafc51791abf2e1eaba081846bf1dc470b4251447c81fd41de21e",
    },
];
