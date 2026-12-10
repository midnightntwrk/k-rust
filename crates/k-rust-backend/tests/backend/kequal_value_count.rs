//! `KEQUAL`'s `true` on two copies of a ground constructor term under the plain simplification
//! (`simplify::simplify`), which opens no reading scope.
//!
//! `==K` compares the elements its operands denote (kk:t32-keq-ite), so `c ==K c` is `true`
//! exactly where `c` denotes one element. Definedness gives `c` at least one; groundness adds
//! nothing. Where `c` applies a symbol kk:t400-ctor-functional's reader's test selects (a symbol
//! sentence at a sort other than `SortK`, here `undNone` at `SortUndClass`), its at most one
//! element is the reading `one-value`'s, or kk:t397's `functional-axiom` beside it where
//! `functional{}()` is written (`open_point::value_count_reading`): under the other readings
//! `c` may denote two elements, and `c ==K c` then denotes both Booleans. So the `true` rests on
//! a reading, whether or not the symbol's one-value sentence (F1) is written (a written one
//! states only its at-least part under `at-least-one`, kk:t400 [ruling.kore] (1), (4)).
//!
//! A run's scope answers it (a default-mode run takes the reading and records it, a strict run
//! stops at its point); the plain simplification is work in no scope, which withholds a decision
//! resting on a reading it does not give beside its answer (ruling a8 (3'), which sites ask
//! t400; ruling (b) of 2026-12-04: withholding is never a wrong value). This is kore.k's `undescribedHook(H)`, which is
//! `notBool(undClass(H) ==K undNone)`, evaluated by `undescribed.ts` through the binding's
//! `simplify`. A pair that rests on no reading, the `Bool` literal `true` against itself or the
//! sequence `dotk` (`SortK`, which the test does not select, its F1 written), is decided there.

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::open_point::{ReadingMode, ReadingScope};
use k_rust_backend::simplify::{SimplificationError, SimplificationOptions};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{internal_term, unstopped::simplify};

const ONE_VALUE: (&str, &str) = ("constructor-term-value-count", "one-value");

/// kore.k's shape: `undNone` a constructor of `SortUndClass` written `constructor{}()`,
/// `functional{}()` and `injective{}()` as kcompile writes a K production's symbol, injected into
/// `KItem` and compared with `KEQUAL.eq` in a one-item `K` sequence. `kseq` and `dotk` carry
/// their F1 sentences, as kompile writes them for every functional symbol; `undNone`'s is
/// written where `written` holds.
fn definition(written: bool) -> BackendDefinition {
    let und_none_f1 = if written {
        r#"axiom{R} \exists{R}(Val:SortUndClass{},
            \equals{SortUndClass{}, R}(Val:SortUndClass{}, undNone{}())) [functional{}()]"#
    } else {
        ""
    };
    let text = format!(
        r#"[]
module MAIN
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  sort SortKItem{{}} []
  sort SortK{{}} []
  sort SortUndClass{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  symbol dotk{{}}() : SortK{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol kseq{{}}(SortKItem{{}}, SortK{{}}) : SortK{{}}
    [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol undNone{{}}() : SortUndClass{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  hooked-symbol notBool{{}}(SortBool{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("BOOL.not")]
  hooked-symbol eqK{{}}(SortK{{}}, SortK{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("KEQUAL.eq")]
  axiom{{R}} \exists{{R}}(Val:SortK{{}}, \equals{{SortK{{}}, R}}(Val:SortK{{}}, dotk{{}}()))
    [functional{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortK{{}},
      \equals{{SortK{{}}, R}}(Val:SortK{{}}, kseq{{}}(K0:SortKItem{{}}, K1:SortK{{}})))
    [functional{{}}()]
  {und_none_f1}
  axiom{{R}} \exists{{R}}(Val:SortKItem{{}},
      \equals{{SortKItem{{}}, R}}(Val:SortKItem{{}}, inj{{SortUndClass{{}}, SortKItem{{}}}}(From:SortUndClass{{}})))
    [subsort{{SortUndClass{{}}, SortKItem{{}}}}()]
  axiom{{R}} \exists{{R}}(Val:SortKItem{{}},
      \equals{{SortKItem{{}}, R}}(Val:SortKItem{{}}, inj{{SortBool{{}}, SortKItem{{}}}}(From:SortBool{{}})))
    [subsort{{SortBool{{}}, SortKItem{{}}}}()]
endmodule []"#
    );
    let syntax = parse_definition(&text).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
}

const UND_NONE_ITEM: &str = r#"kseq{}(inj{SortUndClass{}, SortKItem{}}(undNone{}()), dotk{}())"#;
const TRUE_ITEM: &str =
    r#"kseq{}(inj{SortBool{}, SortKItem{}}(\dv{SortBool{}}("true")), dotk{}())"#;

/// `undNone ==K undNone`, its negation as kore.k's `undescribedHook` writes it, and the
/// contrasts that rest on no reading.
#[test]
fn a_self_comparison_of_a_selected_constructor_is_withheld_outside_a_run() {
    for written in [false, true] {
        let definition = definition(written);
        let eq = |item: &str| internal_term(&definition, &format!("eqK{{}}({item}, {item})"));
        let true_value = internal_term(&definition, r#"\dv{SortBool{}}("true")"#);
        let false_value = internal_term(&definition, r#"\dv{SortBool{}}("false")"#);
        let negated = internal_term(
            &definition,
            &format!("notBool{{}}(eqK{{}}({UND_NONE_ITEM}, {UND_NONE_ITEM}))"),
        );

        // No scope: the `true` rests on t400's count, and is withheld, nothing given beside it.
        for term in [eq(UND_NONE_ITEM), negated.clone()] {
            let plain = simplify(&definition, &term, SimplificationOptions::default())
                .expect("it simplifies");
            assert_eq!(plain.term, term, "written: {written}");
            assert_eq!(plain.readings(), [], "written: {written}");
        }
        // Pairs resting on no reading are decided in no scope.
        for item in [TRUE_ITEM, "dotk{}()"] {
            let plain = simplify(&definition, &eq(item), SimplificationOptions::default())
                .expect("it simplifies");
            assert_eq!(plain.term, true_value, "{item}, written: {written}");
            assert_eq!(plain.readings(), [], "{item}, written: {written}");
        }

        // A default-mode scope takes the count's reading and records it.
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            let run = simplify(&definition, &negated, SimplificationOptions::default())
                .expect("it simplifies");
            assert_eq!(run.term, false_value, "written: {written}");
            let readings = scope
                .readings()
                .into_iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>();
            assert!(
                readings.contains(&ONE_VALUE),
                "written: {written}: {readings:?}"
            );
        }
        // A strict scope takes none: it stops at the count's point (here both of the pair,
        // t400's `one-value` and t397's `functional-axiom`, together).
        {
            let _scope = ReadingScope::enter(ReadingMode::Strict);
            match simplify(&definition, &negated, SimplificationOptions::default()) {
                Err(SimplificationError::OpenPoint { points, .. }) => assert!(
                    points.to_string().contains("constructor-term-value-count"),
                    "written: {written}: {points}"
                ),
                other => panic!("written: {written}: a strict stop, not {other:?}"),
            }
        }
        // The default scope's answer serves no later work in no scope.
        let plain = simplify(&definition, &negated, SimplificationOptions::default())
            .expect("it simplifies");
        assert_eq!(plain.term, negated, "written: {written}");
    }
}
