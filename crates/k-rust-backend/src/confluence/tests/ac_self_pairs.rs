//! Soundness probes and V7 defect-switch tests for single-entry AC commutative homomorphisms,
//! complementary AC cross-pairs, and asymmetric universal guard contradictions (`ac_self_pairs.rs`).

use k_rust_kore::kore::parser::parse_definition;

use crate::{
    confluence::{
        CheckScope, UnjoinedReason, UnresolvedShape,
        switches::{self, Switches},
    },
    definition::BackendDefinition,
};

const PRELUDE: &str = r#"
    hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
    hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
    hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
    sort SortKey{} []
    sort SortKItem{} []
    symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
    axiom{R} \exists{R}(V:SortKItem{}, \equals{SortKItem{}, R}(V:SortKItem{}, inj{SortInt{}, SortKItem{}}(F:SortInt{}))) [subsort{SortInt{}, SortKItem{}}()]
    axiom{R} \exists{R}(V:SortKItem{}, \equals{SortKItem{}, R}(V:SortKItem{}, inj{SortString{}, SortKItem{}}(F:SortString{}))) [subsort{SortString{}, SortKItem{}}()]
    axiom{R} \exists{R}(V:SortKItem{}, \equals{SortKItem{}, R}(V:SortKItem{}, inj{SortKey{}, SortKItem{}}(F:SortKey{}))) [subsort{SortKey{}, SortKItem{}}()]
    symbol k0{}() : SortKey{} [constructor{}(), functional{}(), injective{}()]
    symbol k1{}(SortInt{}) : SortKey{} [constructor{}(), functional{}(), injective{}()]
    symbol hashKey{}(SortKey{}) : SortKey{} [function{}(), total{}()]
    symbol predKey{}(SortKey{}) : SortBool{} [function{}(), total{}()]
    symbol transformVal{}(SortInt{}) : SortInt{} [function{}(), total{}()]

    hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.add")]
    hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.lt")]
    hooked-symbol leInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.le")]
    hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.gt")]
    hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.eq")]
    hooked-symbol ltStr{}(SortString{}, SortString{}) : SortBool{} [function{}(), total{}(), hook{}("STRING.lt")]
    hooked-symbol leStr{}(SortString{}, SortString{}) : SortBool{} [function{}(), total{}(), hook{}("STRING.le")]
    hooked-symbol notBool{}(SortBool{}) : SortBool{} [function{}(), total{}(), hook{}("BOOL.not")]
    hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), total{}(), hook{}("BOOL.and")]
    hooked-symbol ite{S}(SortBool{}, S, S) : S [function{}(), total{}(), hook{}("KEQUAL.ite")]

    hooked-sort SortMap{} [hook{}("MAP.Map"), unit{}(mUnit{}()), element{}(mItem{}()), concat{}(mConcat{}())]
    hooked-symbol mUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
    hooked-symbol mItem{}(SortKItem{}, SortKItem{}) : SortMap{} [function{}(), total{}(), hook{}("MAP.element")]
    hooked-symbol mConcat{}(SortMap{}, SortMap{}) : SortMap{} [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}(), unit{}(mUnit{}())]
    hooked-symbol mUpdate{}(SortMap{}, SortKItem{}, SortKItem{}) : SortMap{} [function{}(), total{}(), hook{}("MAP.update")]
    hooked-symbol mSize{}(SortMap{}) : SortInt{} [function{}(), total{}(), hook{}("MAP.size")]
    hooked-symbol mKeys{}(SortMap{}) : SortSet{} [function{}(), total{}(), hook{}("MAP.keys")]

    hooked-sort SortSet{} [hook{}("SET.Set"), unit{}(sUnit{}()), element{}(sItem{}()), concat{}(sConcat{}())]
    hooked-symbol sUnit{}() : SortSet{} [function{}(), total{}(), hook{}("SET.unit")]
    hooked-symbol sItem{}(SortKItem{}) : SortSet{} [function{}(), total{}(), hook{}("SET.element")]
    hooked-symbol sConcat{}(SortSet{}, SortSet{}) : SortSet{} [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}(), unit{}(sUnit{}())]
    hooked-symbol sUnion{}(SortSet{}, SortSet{}) : SortSet{} [function{}(), total{}(), hook{}("SET.union")]

    hooked-sort SortList{} [hook{}("LIST.List"), unit{}(lUnit{}()), element{}(lItem{}()), concat{}(lConcat{}())]
    hooked-symbol lUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
    hooked-symbol lItem{}(SortKItem{}) : SortList{} [function{}(), total{}(), hook{}("LIST.element")]
    hooked-symbol lConcat{}(SortList{}, SortList{}) : SortList{} [function{}(), total{}(), hook{}("LIST.concat"), assoc{}(), unit{}(lUnit{}())]
"#;

fn load(declarations: &str, axioms: &[&str]) -> BackendDefinition {
    let source = format!(
        "[] module MAIN {PRELUDE} {declarations} {} endmodule []",
        axioms.join("\n")
    );
    let syntax = parse_definition(&source).expect("probe parses");
    super::internalized(&syntax)
}

fn eq_axiom(
    head: &str,
    sorts: &[&str],
    result: &str,
    args: &[&str],
    rhs: &str,
    requires: &str,
    attrs: &str,
) -> String {
    let params = sorts
        .iter()
        .enumerate()
        .map(|(i, s)| format!("X{i}:{s}"))
        .collect::<Vec<_>>()
        .join(", ");
    let memberships = sorts.iter().zip(args).enumerate().rev().fold(
        r"\top{R}()".to_owned(),
        |rest, (i, (sort, arg))| format!(r"\and{{R}}(\in{{{sort}, R}}(X{i}:{sort}, {arg}), {rest})"),
    );
    format!(
        r"axiom{{R}} \implies{{R}}(\and{{R}}({requires}, {memberships}), \equals{{{result}, R}}({head}{{}}({params}), \and{{{result}}}({rhs}, \top{{{result}}}()))) [{attrs}]"
    )
}

fn without<R>(flip: impl FnOnce(&mut Switches), run: impl FnOnce() -> R) -> R {
    let mut active = Switches::default();
    flip(&mut active);
    switches::with(active, run)
}

#[test]
fn commutative_ac_homomorphisms_and_complementary_cross_pairs_join() {
    let decls = r#"
        symbol mapFilter{}(SortMap{}) : SortMap{} [function{}()]
        symbol mapValuesAcc{}(SortMap{}, SortMap{}) : SortMap{} [function{}()]
        symbol mapToSet{}(SortMap{}) : SortSet{} [function{}()]
        symbol sumMap{}(SortMap{}) : SortInt{} [function{}()]
        symbol mapConcatReindex{}(SortMap{}) : SortMap{} [function{}()]
        symbol splitFilter{}(SortMap{}) : SortMap{} [function{}()]
    "#;
    let b_true = r#"\dv{SortBool{}}("true")"#;
    let zero = r#"\dv{SortInt{}}("0")"#;
    let a1 = eq_axiom(
        "mapFilter",
        &["SortMap{}"],
        "SortMap{}",
        &["mUnit{}()"],
        "mUnit{}()",
        r"\top{R}()",
        "",
    );
    let a2 = eq_axiom(
        "mapFilter",
        &["SortMap{}"],
        "SortMap{}",
        &["mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
        "ite{SortMap{}}(predKey{}(K:SortKey{}), mUpdate{}(mapFilter{}(M:SortMap{}), inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(transformVal{}(V:SortInt{}))), mapFilter{}(M:SortMap{}))",
        r"\top{R}()",
        "",
    );
    let a3 = eq_axiom(
        "mapValuesAcc",
        &["SortMap{}", "SortMap{}"],
        "SortMap{}",
        &["mUnit{}()", "Acc:SortMap{}"],
        "Acc:SortMap{}",
        r"\top{R}()",
        "",
    );
    let a4 = eq_axiom(
        "mapValuesAcc",
        &["SortMap{}", "SortMap{}"],
        "SortMap{}",
        &["mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})", "Acc:SortMap{}"],
        "mapValuesAcc{}(M:SortMap{}, mUpdate{}(Acc:SortMap{}, inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(transformVal{}(V:SortInt{}))))",
        r"\top{R}()",
        "",
    );
    let a5 = eq_axiom(
        "mapToSet",
        &["SortMap{}"],
        "SortSet{}",
        &["mUnit{}()"],
        "sUnit{}()",
        r"\top{R}()",
        "",
    );
    let a6 = eq_axiom(
        "mapToSet",
        &["SortMap{}"],
        "SortSet{}",
        &["mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
        "sUnion{}(sItem{}(inj{SortInt{}, SortKItem{}}(V:SortInt{})), mapToSet{}(M:SortMap{}))",
        r"\top{R}()",
        "",
    );
    let a7 = eq_axiom(
        "sumMap",
        &["SortMap{}"],
        "SortInt{}",
        &["mUnit{}()"],
        zero,
        r"\top{R}()",
        "",
    );
    let a8 = eq_axiom(
        "sumMap",
        &["SortMap{}"],
        "SortInt{}",
        &["mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
        "addInt{}(V:SortInt{}, sumMap{}(M:SortMap{}))",
        r"\top{R}()",
        "",
    );
    let a9 = eq_axiom(
        "mapConcatReindex",
        &["SortMap{}"],
        "SortMap{}",
        &["mUnit{}()"],
        "mUnit{}()",
        r"\top{R}()",
        "",
    );
    let a10 = eq_axiom(
        "mapConcatReindex",
        &["SortMap{}"],
        "SortMap{}",
        &["mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
        "mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(hashKey{}(K:SortKey{})), inj{SortInt{}, SortKItem{}}(V:SortInt{})), mapConcatReindex{}(M:SortMap{}))",
        r"\top{R}()",
        "",
    );
    // Complementary two-equation filter (what KRS shorthand `match` + `if/else` lowers to!).
    let a11 = eq_axiom(
        "splitFilter",
        &["SortMap{}"],
        "SortMap{}",
        &["mUnit{}()"],
        "mUnit{}()",
        r"\top{R}()",
        "",
    );
    let a12 = eq_axiom(
        "splitFilter",
        &["SortMap{}"],
        "SortMap{}",
        &["mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
        "mUpdate{}(splitFilter{}(M:SortMap{}), inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{}))",
        &format!(r"\equals{{SortBool{{}}, R}}(predKey{{}}(K:SortKey{{}}), {b_true})"),
        "",
    );
    let a13 = eq_axiom(
        "splitFilter",
        &["SortMap{}"],
        "SortMap{}",
        &["mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
        "splitFilter{}(M:SortMap{})",
        &format!(r"\equals{{SortBool{{}}, R}}(notBool{{}}(predKey{{}}(K:SortKey{{}})), {b_true})"),
        "",
    );
    let def = load(
        decls,
        &[
            &a1, &a2, &a3, &a4, &a5, &a6, &a7, &a8, &a9, &a10, &a11, &a12, &a13,
        ],
    );
    let claims = def.value_claims_in_scope(CheckScope::All);
    assert!(
        claims.unjoined().is_empty(),
        "all commutative AC homomorphisms & complementary cross-pairs must join: {:?}",
        claims.unjoined()
    );
}

#[test]
fn unsound_ac_self_pairs_stay_unjoined_and_respect_defect_switches() {
    // 1. Non-key-preserving MAP.update (`hashKey(K)` can collide -> last-writer-wins!).
    let decls = r#"symbol badUpdate{}(SortMap{}) : SortMap{} [function{}()]"#;
    let u1 = eq_axiom("badUpdate", &["SortMap{}"], "SortMap{}", &["mUnit{}()"], "mUnit{}()", r"\top{R}()", "");
    let u2 = eq_axiom(
        "badUpdate",
        &["SortMap{}"],
        "SortMap{}",
        &["mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
        "mUpdate{}(badUpdate{}(M:SortMap{}), inj{SortKey{}, SortKItem{}}(hashKey{}(K:SortKey{})), inj{SortInt{}, SortKItem{}}(V:SortInt{}))",
        r"\top{R}()",
        "",
    );
    let def = load(decls, &[&u1, &u2]);
    let unjoined = def.value_claims_in_scope(CheckScope::All).unjoined().to_vec();
    assert_eq!(unjoined.len(), 1);
    assert_eq!(unjoined[0].reason, UnjoinedReason::Unresolved(UnresolvedShape::SeveralMatches));
    assert!(
        without(
            |s| s.ac_self_pair_ignores_key_preservation = true,
            || load(decls, &[&u1, &u2]).value_claims_in_scope(CheckScope::All).unjoined().is_empty()
        ),
        "defect switch should show test exercises key-preservation check"
    );

    // 2. Rest variable leak into payload (`mSize(M)` depends on remaining map size!).
    let decls = r#"symbol badLeak{}(SortMap{}) : SortMap{} [function{}()]"#;
    let l1 = eq_axiom("badLeak", &["SortMap{}"], "SortMap{}", &["mUnit{}()"], "mUnit{}()", r"\top{R}()", "");
    let l2 = eq_axiom(
        "badLeak",
        &["SortMap{}"],
        "SortMap{}",
        &["mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
        "mUpdate{}(badLeak{}(M:SortMap{}), inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(mSize{}(M:SortMap{})))",
        r"\top{R}()",
        "",
    );
    let def = load(decls, &[&l1, &l2]);
    assert_eq!(def.value_claims_in_scope(CheckScope::All).unjoined().len(), 1);
    assert!(
        without(
            |s| s.ac_self_pair_ignores_rest_leak = true,
            || load(decls, &[&l1, &l2]).value_claims_in_scope(CheckScope::All).unjoined().is_empty()
        ),
        "defect switch should show test exercises rest-leak check"
    );

    // 3. Lower-priority `[owise]` interception (`pick(K |-> V) => V` + `pick((_ |-> _) M) => pick(M) [owise]`).
    let decls = r#"symbol pick{}(SortMap{}) : SortInt{} [function{}()]"#;
    let p1 = eq_axiom(
        "pick",
        &["SortMap{}"],
        "SortInt{}",
        &["mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{}))"],
        "V:SortInt{}",
        r"\top{R}()",
        "",
    );
    let p2 = eq_axiom(
        "pick",
        &["SortMap{}"],
        "SortInt{}",
        &["mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
        "pick{}(M:SortMap{})",
        r"\top{R}()",
        r#"owise{}(), priority{}("200")"#,
    );
    let def = load(decls, &[&p1, &p2]);
    assert_eq!(def.value_claims_in_scope(CheckScope::All).unjoined().len(), 1);
    assert!(
        without(
            |s| s.ac_self_pair_ignores_priority_rank = true,
            || load(decls, &[&p1, &p2]).value_claims_in_scope(CheckScope::All).unjoined().is_empty()
        ),
        "defect switch should show test exercises minimum-rank check"
    );

    // 4. BOOL.and recursive walk (short-circuit open point) and List projection (non-commutative)
    //    must stay unjoined!
    let decls = r#"
        symbol boolWalk{}(SortMap{}) : SortBool{} [function{}()]
        symbol listWalk{}(SortMap{}) : SortList{} [function{}()]
    "#;
    let b1 = eq_axiom("boolWalk", &["SortMap{}"], "SortBool{}", &["mUnit{}()"], r#"\dv{SortBool{}}("true")"#, r"\top{R}()", "");
    let b2 = eq_axiom(
        "boolWalk",
        &["SortMap{}"],
        "SortBool{}",
        &["mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
        "andBool{}(predKey{}(K:SortKey{}), boolWalk{}(M:SortMap{}))",
        r"\top{R}()",
        "",
    );
    let lw1 = eq_axiom("listWalk", &["SortMap{}"], "SortList{}", &["mUnit{}()"], "lUnit{}()", r"\top{R}()", "");
    let lw2 = eq_axiom(
        "listWalk",
        &["SortMap{}"],
        "SortList{}",
        &["mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
        "lConcat{}(lItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{})), listWalk{}(M:SortMap{}))",
        r"\top{R}()",
        "",
    );
    let def = load(decls, &[&b1, &b2, &lw1, &lw2]);
    assert_eq!(def.value_claims_in_scope(CheckScope::All).unjoined().len(), 2);
}

#[test]
fn asymmetric_universal_guard_extract_min_joins_for_int_and_string_and_rejects_broken_orders() {
    let b_true = r#"\dv{SortBool{}}("true")"#;
    let b_false = r#"\dv{SortBool{}}("false")"#;
    let decls = r#"
        symbol allGtInt{}(SortSet{}, SortInt{}) : SortBool{} [function{}()]
        symbol sortIntSet{}(SortSet{}) : SortList{} [function{}()]
        symbol sortIntMapKeys{}(SortMap{}) : SortList{} [function{}()]
        symbol allGtStr{}(SortSet{}, SortString{}) : SortBool{} [function{}()]
        symbol sortStrSet{}(SortSet{}) : SortList{} [function{}()]
        symbol anyLeStr{}(SortSet{}, SortString{}) : SortBool{} [function{}()]
        symbol sortStrNeg{}(SortSet{}) : SortList{} [function{}()]
    "#;
    // Shape A: `allGtInt(SetItem(Y) _, X) => false requires Y <=Int X` + `owise => true`
    let g1 = eq_axiom(
        "allGtInt",
        &["SortSet{}", "SortInt{}"],
        "SortBool{}",
        &["sConcat{}(sItem{}(inj{SortInt{}, SortKItem{}}(Y:SortInt{})), S:SortSet{})", "X:SortInt{}"],
        b_false,
        &format!(r"\equals{{SortBool{{}}, R}}(leInt{{}}(Y:SortInt{{}}, X:SortInt{{}}), {b_true})"),
        "",
    );
    let g2 = eq_axiom(
        "allGtInt",
        &["SortSet{}", "SortInt{}"],
        "SortBool{}",
        &["S:SortSet{}", "X:SortInt{}"],
        b_true,
        r"\top{R}()",
        r#"owise{}(), priority{}("200")"#,
    );
    let si1 = eq_axiom("sortIntSet", &["SortSet{}"], "SortList{}", &["sUnit{}()"], "lUnit{}()", r"\top{R}()", "");
    let si2 = eq_axiom(
        "sortIntSet",
        &["SortSet{}"],
        "SortList{}",
        &["sConcat{}(sItem{}(inj{SortInt{}, SortKItem{}}(X:SortInt{})), S:SortSet{})"],
        "lConcat{}(lItem{}(inj{SortInt{}, SortKItem{}}(X:SortInt{})), sortIntSet{}(S:SortSet{}))",
        &format!(r"\equals{{SortBool{{}}, R}}(allGtInt{{}}(S:SortSet{{}}, X:SortInt{{}}), {b_true})"),
        "",
    );
    // Map extractMin using `allGtInt(mKeys(R), K)`!
    let sm1 = eq_axiom("sortIntMapKeys", &["SortMap{}"], "SortList{}", &["mUnit{}()"], "lUnit{}()", r"\top{R}()", "");
    let sm2 = eq_axiom(
        "sortIntMapKeys",
        &["SortMap{}"],
        "SortList{}",
        &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), R:SortMap{})"],
        "lConcat{}(lItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{})), sortIntMapKeys{}(R:SortMap{}))",
        &format!(r"\equals{{SortBool{{}}, R}}(allGtInt{{}}(mKeys{{}}(R:SortMap{{}}), K:SortInt{{}}), {b_true})"),
        "",
    );
    // String extractMin with `allGtStr`
    let gs1 = eq_axiom(
        "allGtStr",
        &["SortSet{}", "SortString{}"],
        "SortBool{}",
        &["sConcat{}(sItem{}(inj{SortString{}, SortKItem{}}(Y:SortString{})), S:SortSet{})", "X:SortString{}"],
        b_false,
        &format!(r"\equals{{SortBool{{}}, R}}(leStr{{}}(Y:SortString{{}}, X:SortString{{}}), {b_true})"),
        "",
    );
    let gs2 = eq_axiom(
        "allGtStr",
        &["SortSet{}", "SortString{}"],
        "SortBool{}",
        &["S:SortSet{}", "X:SortString{}"],
        b_true,
        r"\top{R}()",
        r#"owise{}(), priority{}("200")"#,
    );
    let ss1 = eq_axiom("sortStrSet", &["SortSet{}"], "SortList{}", &["sUnit{}()"], "lUnit{}()", r"\top{R}()", "");
    let ss2 = eq_axiom(
        "sortStrSet",
        &["SortSet{}"],
        "SortList{}",
        &["sConcat{}(sItem{}(inj{SortString{}, SortKItem{}}(X:SortString{})), S:SortSet{})"],
        "lConcat{}(lItem{}(inj{SortString{}, SortKItem{}}(X:SortString{})), sortStrSet{}(S:SortSet{}))",
        &format!(r"\equals{{SortBool{{}}, R}}(allGtStr{{}}(S:SortSet{{}}, X:SortString{{}}), {b_true})"),
        "",
    );
    // Negated dual: `requires notBool anyLeStr(S, X)`
    let al1 = eq_axiom(
        "anyLeStr",
        &["SortSet{}", "SortString{}"],
        "SortBool{}",
        &["sConcat{}(sItem{}(inj{SortString{}, SortKItem{}}(Y:SortString{})), S:SortSet{})", "X:SortString{}"],
        b_true,
        &format!(r"\equals{{SortBool{{}}, R}}(leStr{{}}(Y:SortString{{}}, X:SortString{{}}), {b_true})"),
        "",
    );
    let al2 = eq_axiom(
        "anyLeStr",
        &["SortSet{}", "SortString{}"],
        "SortBool{}",
        &["S:SortSet{}", "X:SortString{}"],
        b_false,
        r"\top{R}()",
        r#"owise{}(), priority{}("200")"#,
    );
    let sn1 = eq_axiom("sortStrNeg", &["SortSet{}"], "SortList{}", &["sUnit{}()"], "lUnit{}()", r"\top{R}()", "");
    let sn2 = eq_axiom(
        "sortStrNeg",
        &["SortSet{}"],
        "SortList{}",
        &["sConcat{}(sItem{}(inj{SortString{}, SortKItem{}}(X:SortString{})), S:SortSet{})"],
        "lConcat{}(lItem{}(inj{SortString{}, SortKItem{}}(X:SortString{})), sortStrNeg{}(S:SortSet{}))",
        &format!(r"\equals{{SortBool{{}}, R}}(notBool{{}}(anyLeStr{{}}(S:SortSet{{}}, X:SortString{{}})), {b_true})"),
        "",
    );

    let def = load(
        decls,
        &[
            &g1, &g2, &si1, &si2, &sm1, &sm2, &gs1, &gs2, &ss1, &ss2, &al1, &al2, &sn1, &sn2,
        ],
    );
    let claims = def.value_claims_in_scope(CheckScope::All);
    assert!(
        claims.unjoined().is_empty(),
        "extractMin over Int/String Set and Map should join cleanly: {:?}",
        claims.unjoined()
    );

    // Negative: non-asymmetric comparator (`Y ==Int X`, so `notBool (Y ==Int X)` is symmetric!).
    let bad_decls = r#"
        symbol allNeInt{}(SortSet{}, SortInt{}) : SortBool{} [function{}()]
        symbol badSort{}(SortSet{}) : SortList{} [function{}()]
    "#;
    let bn1 = eq_axiom(
        "allNeInt",
        &["SortSet{}", "SortInt{}"],
        "SortBool{}",
        &["sConcat{}(sItem{}(inj{SortInt{}, SortKItem{}}(Y:SortInt{})), S:SortSet{})", "X:SortInt{}"],
        b_false,
        &format!(r"\equals{{SortBool{{}}, R}}(eqInt{{}}(Y:SortInt{{}}, X:SortInt{{}}), {b_true})"),
        "",
    );
    let bn2 = eq_axiom(
        "allNeInt",
        &["SortSet{}", "SortInt{}"],
        "SortBool{}",
        &["S:SortSet{}", "X:SortInt{}"],
        b_true,
        r"\top{R}()",
        r#"owise{}(), priority{}("200")"#,
    );
    let bs1 = eq_axiom("badSort", &["SortSet{}"], "SortList{}", &["sUnit{}()"], "lUnit{}()", r"\top{R}()", "");
    let bs2 = eq_axiom(
        "badSort",
        &["SortSet{}"],
        "SortList{}",
        &["sConcat{}(sItem{}(inj{SortInt{}, SortKItem{}}(X:SortInt{})), S:SortSet{})"],
        "lConcat{}(lItem{}(inj{SortInt{}, SortKItem{}}(X:SortInt{})), badSort{}(S:SortSet{}))",
        &format!(r"\equals{{SortBool{{}}, R}}(allNeInt{{}}(S:SortSet{{}}, X:SortInt{{}}), {b_true})"),
        "",
    );
    let def = load(bad_decls, &[&bn1, &bn2, &bs1, &bs2]);
    let unjoined = def.value_claims_in_scope(CheckScope::All).unjoined().to_vec();
    assert_eq!(unjoined.len(), 1);
    assert_eq!(
        unjoined[0].reason,
        UnjoinedReason::Unresolved(UnresolvedShape::SeveralMatches)
    );
}

#[test]
fn commutative_ac_fast_path_flags_unconditional_homomorphisms_and_evaluates_large_maps() {
    use crate::{
        rule::TermIndex,
        simplify::{SimplificationOptions, simplify},
        term::{Name, Sort, Term, TermKind},
    };

    let decls = r#"
        symbol sumMap{}(SortMap{}) : SortInt{} [function{}()]
        symbol badUpdate{}(SortMap{}) : SortMap{} [function{}()]
    "#;
    let zero = r#"\dv{SortInt{}}("0")"#;
    let s1 = eq_axiom(
        "sumMap",
        &["SortMap{}"],
        "SortInt{}",
        &["mUnit{}()"],
        zero,
        r"\top{R}()",
        "",
    );
    let s2 = eq_axiom(
        "sumMap",
        &["SortMap{}"],
        "SortInt{}",
        &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
        "addInt{}(V:SortInt{}, sumMap{}(M:SortMap{}))",
        r"\top{R}()",
        "",
    );
    let b1 = eq_axiom("badUpdate", &["SortMap{}"], "SortMap{}", &["mUnit{}()"], "mUnit{}()", r"\top{R}()", "");
    let b2 = eq_axiom(
        "badUpdate",
        &["SortMap{}"],
        "SortMap{}",
        &["mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
        "mUpdate{}(badUpdate{}(M:SortMap{}), inj{SortKey{}, SortKItem{}}(hashKey{}(K:SortKey{})), inj{SortInt{}, SortKItem{}}(V:SortInt{}))",
        r"\top{R}()",
        "",
    );
    let def = load(decls, &[&s1, &s2, &b1, &b2]);

    let sum_rules: Vec<_> = def
        .function_theory()
        .get(&TermIndex::Symbol(Name::from("sumMap")))
        .expect("sumMap rules present")
        .values()
        .flatten()
        .collect();
    let fast_rule = sum_rules
        .iter()
        .find(|r| r.computed_attributes.commutative_ac_fast_path)
        .expect("unconditional commutative AC homomorphism must enable commutative_ac_fast_path");
    let bad_rules: Vec<_> = def
        .function_theory()
        .get(&TermIndex::Symbol(Name::from("badUpdate")))
        .expect("badUpdate rules present")
        .values()
        .flatten()
        .collect();
    assert!(
        bad_rules
            .iter()
            .all(|r| !r.computed_attributes.commutative_ac_fast_path),
        "non-key-preserving MAP.update must NOT enable commutative_ac_fast_path"
    );

    // Extract the internalized `MapDefinition` from `fast_rule`'s LHS.
    let map_def = match fast_rule.lhs.kind() {
        TermKind::Application { arguments, .. } => match arguments[0].kind() {
            TermKind::Map { definition, .. } => definition.clone(),
            other => panic!("expected map arg, got {other:?}"),
        },
        other => panic!("expected application lhs, got {other:?}"),
    };

    // Evaluate `sumMap` over a 100-entry concrete Map<Int, Int>: sum(1..=100) = 5050.
    let sort_int = Sort::simple("SortInt");
    let sort_kitem = Sort::simple("SortKItem");
    let entries: Vec<(Term, Term)> = (1..=100_i64)
        .map(|i| {
            let dv = Term::domain_value_in(&def, sort_int, i.to_string()).expect("valid int dv");
            let k = Term::injection(sort_int, sort_kitem, dv.clone());
            let v = Term::injection(sort_int, sort_kitem, dv);
            (k, v)
        })
        .collect();
    let map_term = Term::map(map_def, entries, None);
    let sum_sym = def
        .symbols()
        .get(&Name::from("sumMap"))
        .expect("sumMap symbol")
        .clone();
    let call = Term::application(sum_sym, Vec::<Sort>::new(), vec![map_term]);
    let simplified = simplify(&def, &call, SimplificationOptions::default())
        .expect("no stop")
        .expect("simplification succeeds");
    assert_eq!(
        &simplified.term,
        &Term::domain_value_in(&def, sort_int, "5050").expect("valid int dv")
    );
    assert!(
        simplified.readings().is_empty(),
        "concrete commutative AC evaluation must record zero open-point readings: {:?}",
        simplified.readings()
    );
}

#[test]
fn pass1_counterexamples_stay_unjoined_and_fast_path_never_breaks_symbolic_owise() {
    use crate::rule::TermIndex;
    use crate::term::Name;

    let b_true = r#"\dv{SortBool{}}("true")"#;
    let b_false = r#"\dv{SortBool{}}("false")"#;
    let zero = r#"\dv{SortInt{}}("0")"#;

    // C1: Nested open Set inside Map value must NEVER join (self-pair, cross-pair, extractMin)
    // and must NEVER enable `commutative_ac_fast_path`.
    let c1_decls = r#"
        symbol nestedSelf{}(SortMap{}) : SortInt{} [function{}()]
        symbol nestedCross{}(SortMap{}) : SortInt{} [function{}()]
        symbol allGtInt{}(SortSet{}, SortInt{}) : SortBool{} [function{}()]
        symbol nestedSort{}(SortMap{}) : SortList{} [function{}()]
    "#;
    let c1_rules = [
        eq_axiom("nestedSelf", &["SortMap{}"], "SortInt{}", &["mUnit{}()"], zero, r"\top{R}()", ""),
        eq_axiom(
            "nestedSelf",
            &["SortMap{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortSet{}, SortKItem{}}(sConcat{}(sItem{}(inj{SortInt{}, SortKItem{}}(X:SortInt{})), S:SortSet{}))), M:SortMap{})"],
            "addInt{}(X:SortInt{}, nestedSelf{}(M:SortMap{}))",
            r"\top{R}()",
            "",
        ),
        eq_axiom("nestedCross", &["SortMap{}"], "SortInt{}", &["mUnit{}()"], zero, r"\top{R}()", ""),
        eq_axiom(
            "nestedCross",
            &["SortMap{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortSet{}, SortKItem{}}(sConcat{}(sItem{}(inj{SortInt{}, SortKItem{}}(X:SortInt{})), S:SortSet{}))), M:SortMap{})"],
            "addInt{}(X:SortInt{}, nestedCross{}(M:SortMap{}))",
            &format!(r"\equals{{SortBool{{}}, R}}(gtInt{{}}(X:SortInt{{}}, {zero}), {b_true})"),
            "",
        ),
        eq_axiom(
            "nestedCross",
            &["SortMap{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortSet{}, SortKItem{}}(sConcat{}(sItem{}(inj{SortInt{}, SortKItem{}}(X:SortInt{})), S:SortSet{}))), M:SortMap{})"],
            "nestedCross{}(M:SortMap{})",
            &format!(r"\equals{{SortBool{{}}, R}}(leInt{{}}(X:SortInt{{}}, {zero}), {b_true})"),
            "",
        ),
        eq_axiom(
            "allGtInt",
            &["SortSet{}", "SortInt{}"],
            "SortBool{}",
            &["sConcat{}(sItem{}(inj{SortInt{}, SortKItem{}}(Y:SortInt{})), S:SortSet{})", "X:SortInt{}"],
            b_false,
            &format!(r"\equals{{SortBool{{}}, R}}(leInt{{}}(Y:SortInt{{}}, X:SortInt{{}}), {b_true})"),
            "",
        ),
        eq_axiom(
            "allGtInt",
            &["SortSet{}", "SortInt{}"],
            "SortBool{}",
            &["S:SortSet{}", "X:SortInt{}"],
            b_true,
            r"\top{R}()",
            r#"owise{}(), priority{}("200")"#,
        ),
        eq_axiom("nestedSort", &["SortMap{}"], "SortList{}", &["mUnit{}()"], "lUnit{}()", r"\top{R}()", ""),
        eq_axiom(
            "nestedSort",
            &["SortMap{}"],
            "SortList{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortSet{}, SortKItem{}}(sConcat{}(sItem{}(inj{SortInt{}, SortKItem{}}(Y:SortInt{})), S:SortSet{}))), R:SortMap{})"],
            "lConcat{}(lItem{}(inj{SortInt{}, SortKItem{}}(Y:SortInt{})), nestedSort{}(R:SortMap{}))",
            &format!(r"\equals{{SortBool{{}}, R}}(allGtInt{{}}(mKeys{{}}(R:SortMap{{}}), K:SortInt{{}}), {b_true})"),
            "",
        ),
    ];
    let c1_refs: Vec<&str> = c1_rules.iter().map(String::as_str).collect();
    let def = load(
        &format!(
            "axiom{{R}} \\exists{{R}}(V:SortKItem{{}}, \\equals{{SortKItem{{}}, R}}(V:SortKItem{{}}, inj{{SortSet{{}}, SortKItem{{}}}}(F:SortSet{{}}))) [subsort{{SortSet{{}}, SortKItem{{}}}}()] {c1_decls}"
        ),
        &c1_refs,
    );
    let claims = def.value_claims_in_scope(CheckScope::All);
    assert!(
        claims.unjoined().len() >= 4,
        "all nested open collection counterexamples must stay unjoined, got: {:?}",
        claims.unjoined()
    );
    let nested_rules: Vec<_> = def
        .function_theory()
        .get(&TermIndex::Symbol(Name::from("nestedSelf")))
        .unwrap()
        .values()
        .flatten()
        .collect();
    assert!(
        nested_rules
            .iter()
            .all(|r| !r.computed_attributes.commutative_ac_fast_path),
        "nested open collection must NOT enable commutative_ac_fast_path"
    );

    // C2: Shape B missing recursion (`anyGtInt`) must stay unjoined!
    let c2_decls = r#"
        symbol anyGtInt{}(SortSet{}, SortInt{}) : SortBool{} [function{}()]
        symbol badSortC2{}(SortSet{}) : SortList{} [function{}()]
    "#;
    let c2_rules = [
        eq_axiom("anyGtInt", &["SortSet{}", "SortInt{}"], "SortBool{}", &["sUnit{}()", "X:SortInt{}"], b_true, r"\top{R}()", ""),
        eq_axiom(
            "anyGtInt",
            &["SortSet{}", "SortInt{}"],
            "SortBool{}",
            &["sConcat{}(sItem{}(inj{SortInt{}, SortKItem{}}(Y:SortInt{})), S:SortSet{})", "X:SortInt{}"],
            "ltInt{}(X:SortInt{}, Y:SortInt{})",
            r"\top{R}()",
            "",
        ),
        eq_axiom("badSortC2", &["SortSet{}"], "SortList{}", &["sUnit{}()"], "lUnit{}()", r"\top{R}()", ""),
        eq_axiom(
            "badSortC2",
            &["SortSet{}"],
            "SortList{}",
            &["sConcat{}(sItem{}(inj{SortInt{}, SortKItem{}}(X:SortInt{})), S:SortSet{})"],
            "lConcat{}(lItem{}(inj{SortInt{}, SortKItem{}}(X:SortInt{})), badSortC2{}(S:SortSet{}))",
            &format!(r"\equals{{SortBool{{}}, R}}(anyGtInt{{}}(S:SortSet{{}}, X:SortInt{{}}), {b_true})"),
            "",
        ),
    ];
    let c2_refs: Vec<&str> = c2_rules.iter().map(String::as_str).collect();
    let def = load(c2_decls, &c2_refs);
    assert!(
        !def.value_claims_in_scope(CheckScope::All).unjoined().is_empty(),
        "Shape B helper without recursive call must stay unjoined"
    );

    // C3: Map helper with non-linear `Y |-> Y` or sort-restricted `V:SortString` must stay unjoined!
    let c3_decls = r#"
        symbol badMapNonLin{}(SortMap{}, SortInt{}) : SortBool{} [function{}()]
        symbol sortMapNonLin{}(SortMap{}) : SortList{} [function{}()]
        symbol badMapTypedVal{}(SortMap{}, SortInt{}) : SortBool{} [function{}()]
        symbol sortMapTypedVal{}(SortMap{}) : SortList{} [function{}()]
    "#;
    let c3_rules = [
        eq_axiom(
            "badMapNonLin",
            &["SortMap{}", "SortInt{}"],
            "SortBool{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(Y:SortInt{}), inj{SortInt{}, SortKItem{}}(Y:SortInt{})), R:SortMap{})", "X:SortInt{}"],
            b_false,
            &format!(r"\equals{{SortBool{{}}, R}}(leInt{{}}(Y:SortInt{{}}, X:SortInt{{}}), {b_true})"),
            "",
        ),
        eq_axiom("badMapNonLin", &["SortMap{}", "SortInt{}"], "SortBool{}", &["R:SortMap{}", "X:SortInt{}"], b_true, r"\top{R}()", r#"owise{}(), priority{}("200")"#),
        eq_axiom("sortMapNonLin", &["SortMap{}"], "SortList{}", &["mUnit{}()"], "lUnit{}()", r"\top{R}()", ""),
        eq_axiom(
            "sortMapNonLin",
            &["SortMap{}"],
            "SortList{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), V:SortKItem{}), R:SortMap{})"],
            "lConcat{}(lItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{})), sortMapNonLin{}(R:SortMap{}))",
            &format!(r"\equals{{SortBool{{}}, R}}(badMapNonLin{{}}(R:SortMap{{}}, K:SortInt{{}}), {b_true})"),
            "",
        ),
        eq_axiom(
            "badMapTypedVal",
            &["SortMap{}", "SortInt{}"],
            "SortBool{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(Y:SortInt{}), inj{SortString{}, SortKItem{}}(V:SortString{})), R:SortMap{})", "X:SortInt{}"],
            b_false,
            &format!(r"\equals{{SortBool{{}}, R}}(leInt{{}}(Y:SortInt{{}}, X:SortInt{{}}), {b_true})"),
            "",
        ),
        eq_axiom("badMapTypedVal", &["SortMap{}", "SortInt{}"], "SortBool{}", &["R:SortMap{}", "X:SortInt{}"], b_true, r"\top{R}()", r#"owise{}(), priority{}("200")"#),
        eq_axiom("sortMapTypedVal", &["SortMap{}"], "SortList{}", &["mUnit{}()"], "lUnit{}()", r"\top{R}()", ""),
        eq_axiom(
            "sortMapTypedVal",
            &["SortMap{}"],
            "SortList{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), V:SortKItem{}), R:SortMap{})"],
            "lConcat{}(lItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{})), sortMapTypedVal{}(R:SortMap{}))",
            &format!(r"\equals{{SortBool{{}}, R}}(badMapTypedVal{{}}(R:SortMap{{}}, K:SortInt{{}}), {b_true})"),
            "",
        ),
    ];
    let c3_refs: Vec<&str> = c3_rules.iter().map(String::as_str).collect();
    let def = load(c3_decls, &c3_refs);
    assert_eq!(
        def.value_claims_in_scope(CheckScope::All).unjoined().len(),
        2,
        "both non-linear and sort-restricted Map helper counterexamples must stay unjoined"
    );

    // C4/C5: Non-linear LHS (`f((K |-> V) M, V)`) must NOT enable `commutative_ac_fast_path`.
    let c4_decls = r#"symbol nonLinFast{}(SortMap{}, SortInt{}) : SortInt{} [function{}()]"#;
    let c4_rules = [
        eq_axiom(
            "nonLinFast",
            &["SortMap{}", "SortInt{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})", "V:SortInt{}"],
            "addInt{}(V:SortInt{}, nonLinFast{}(M:SortMap{}, V:SortInt{}))",
            r"\top{R}()",
            "",
        ),
        eq_axiom("nonLinFast", &["SortMap{}", "SortInt{}"], "SortInt{}", &["M:SortMap{}", "X:SortInt{}"], zero, r"\top{R}()", r#"owise{}(), priority{}("200")"#),
    ];
    let c4_refs: Vec<&str> = c4_rules.iter().map(String::as_str).collect();
    let def = load(c4_decls, &c4_refs);
    let nl_rules: Vec<_> = def
        .function_theory()
        .get(&TermIndex::Symbol(Name::from("nonLinFast")))
        .unwrap()
        .values()
        .flatten()
        .collect();
    assert!(
        nl_rules
            .iter()
            .all(|r| !r.computed_attributes.commutative_ac_fast_path),
        "non-linear LHS must NOT enable commutative_ac_fast_path"
    );
}

#[test]
fn pass2_counterexamples_stay_unjoined_and_fast_path_rejects_unbound_or_multiple_ac() {
    use crate::rule::TermIndex;
    use crate::term::Name;

    let b_true = r#"\dv{SortBool{}}("true")"#;
    let b_false = r#"\dv{SortBool{}}("false")"#;
    let zero = r#"\dv{SortInt{}}("0")"#;
    let five = r#"\dv{SortInt{}}("5")"#;

    // C1a: Direct + Tail cross-pair must stay unjoined.
    // C1b: Tail(1) + Tail(2) cross-pair must stay unjoined.
    // C1c: Direct identity guarding on Acc + Tail(1) must stay unjoined.
    let c1_decls = r#"
        symbol mixDirectTail{}(SortMap{}, SortInt{}) : SortInt{} [function{}()]
        symbol mixTwoTails{}(SortMap{}, SortInt{}, SortInt{}) : SortInt{} [function{}()]
        symbol mixIdTail{}(SortMap{}, SortInt{}) : SortInt{} [function{}()]
    "#;
    let c1_rules = [
        eq_axiom("mixDirectTail", &["SortMap{}", "SortInt{}"], "SortInt{}", &["mUnit{}()", "Acc:SortInt{}"], zero, r"\top{R}()", ""),
        eq_axiom(
            "mixDirectTail",
            &["SortMap{}", "SortInt{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), R:SortMap{})", "Acc:SortInt{}"],
            "addInt{}(Acc:SortInt{}, mixDirectTail{}(R:SortMap{}, Acc:SortInt{}))",
            &format!(r"\equals{{SortBool{{}}, R}}(gtInt{{}}(K:SortInt{{}}, {zero}), {b_true})"),
            "",
        ),
        eq_axiom(
            "mixDirectTail",
            &["SortMap{}", "SortInt{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), R:SortMap{})", "Acc:SortInt{}"],
            "mixDirectTail{}(R:SortMap{}, addInt{}(V:SortInt{}, Acc:SortInt{}))",
            &format!(r"\equals{{SortBool{{}}, R}}(leInt{{}}(K:SortInt{{}}, {zero}), {b_true})"),
            "",
        ),
        eq_axiom("mixTwoTails", &["SortMap{}", "SortInt{}", "SortInt{}"], "SortInt{}", &["mUnit{}()", "A:SortInt{}", "B:SortInt{}"], "addInt{}(A:SortInt{}, B:SortInt{})", r"\top{R}()", ""),
        eq_axiom(
            "mixTwoTails",
            &["SortMap{}", "SortInt{}", "SortInt{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), R:SortMap{})", "A:SortInt{}", "B:SortInt{}"],
            "mixTwoTails{}(R:SortMap{}, addInt{}(B:SortInt{}, A:SortInt{}), B:SortInt{})",
            &format!(r"\equals{{SortBool{{}}, R}}(gtInt{{}}(K:SortInt{{}}, {zero}), {b_true})"),
            "",
        ),
        eq_axiom(
            "mixTwoTails",
            &["SortMap{}", "SortInt{}", "SortInt{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), R:SortMap{})", "A:SortInt{}", "B:SortInt{}"],
            "mixTwoTails{}(R:SortMap{}, A:SortInt{}, addInt{}(A:SortInt{}, B:SortInt{}))",
            &format!(r"\equals{{SortBool{{}}, R}}(leInt{{}}(K:SortInt{{}}, {zero}), {b_true})"),
            "",
        ),
        eq_axiom("mixIdTail", &["SortMap{}", "SortInt{}"], "SortInt{}", &["mUnit{}()", "Acc:SortInt{}"], "Acc:SortInt{}", r"\top{R}()", ""),
        eq_axiom(
            "mixIdTail",
            &["SortMap{}", "SortInt{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), R:SortMap{})", "Acc:SortInt{}"],
            "mixIdTail{}(R:SortMap{}, Acc:SortInt{})",
            &format!(r"\and{{R}}(\equals{{SortBool{{}}, R}}(gtInt{{}}(K:SortInt{{}}, {zero}), {b_true}), \equals{{SortBool{{}}, R}}(eqInt{{}}(Acc:SortInt{{}}, {five}), {b_true}))"),
            "",
        ),
        eq_axiom(
            "mixIdTail",
            &["SortMap{}", "SortInt{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), R:SortMap{})", "Acc:SortInt{}"],
            "mixIdTail{}(R:SortMap{}, addInt{}(V:SortInt{}, Acc:SortInt{}))",
            &format!(r"\equals{{SortBool{{}}, R}}(leInt{{}}(K:SortInt{{}}, {zero}), {b_true})"),
            "",
        ),
    ];
    let c1_refs: Vec<&str> = c1_rules.iter().map(String::as_str).collect();
    let def = load(c1_decls, &c1_refs);
    assert_eq!(
        def.value_claims_in_scope(CheckScope::All).unjoined().len(),
        3,
        "Direct+Tail, Tail(1)+Tail(2), and Identity-guarding-Acc+Tail cross-pairs must all stay unjoined"
    );

    // C2: Polymorphic guard helper `polyAllGt{S}` whose `e_bad` binds `SortB` while called at
    // `SortA` must stay unjoined.
    let c2_decls = r#"
        sort SortA{} []
        sort SortB{} []
        symbol polyAllGt{S}(SortSet{}, SortInt{}) : SortBool{} [function{}()]
        symbol sortPoly{}(SortSet{}) : SortList{} [function{}()]
    "#;
    let p_bad = format!(
        r"axiom{{R}} \implies{{R}}(\and{{R}}(\equals{{SortBool{{}}, R}}(leInt{{}}(Y:SortInt{{}}, X:SortInt{{}}), {b_true}), \and{{R}}(\in{{SortSet{{}}, R}}(X0:SortSet{{}}, sConcat{{}}(sItem{{}}(inj{{SortInt{{}}, SortKItem{{}}}}(Y:SortInt{{}})), S:SortSet{{}})), \and{{R}}(\in{{SortInt{{}}, R}}(X1:SortInt{{}}, X:SortInt{{}}), \top{{R}}()))), \equals{{SortBool{{}}, R}}(polyAllGt{{SortB{{}}}}(X0:SortSet{{}}, X1:SortInt{{}}), \and{{SortBool{{}}}}({b_false}, \top{{SortBool{{}}}}()))) []"
    );
    let p_ok = format!(
        r#"axiom{{S, R}} \implies{{R}}(\and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortSet{{}}, R}}(X0:SortSet{{}}, S0:SortSet{{}}), \and{{R}}(\in{{SortInt{{}}, R}}(X1:SortInt{{}}, X:SortInt{{}}), \top{{R}}()))), \equals{{SortBool{{}}, R}}(polyAllGt{{S}}(X0:SortSet{{}}, X1:SortInt{{}}), \and{{SortBool{{}}}}({b_true}, \top{{SortBool{{}}}}()))) [owise{{}}(), priority{{}}("200")]"#
    );
    let sp1 = eq_axiom("sortPoly", &["SortSet{}"], "SortList{}", &["sUnit{}()"], "lUnit{}()", r"\top{R}()", "");
    let sp2 = eq_axiom(
        "sortPoly",
        &["SortSet{}"],
        "SortList{}",
        &["sConcat{}(sItem{}(inj{SortInt{}, SortKItem{}}(X:SortInt{})), S:SortSet{})"],
        "lConcat{}(lItem{}(inj{SortInt{}, SortKItem{}}(X:SortInt{})), sortPoly{}(S:SortSet{}))",
        &format!(r"\equals{{SortBool{{}}, R}}(polyAllGt{{SortA{{}}}}(S:SortSet{{}}, X:SortInt{{}}), {b_true})"),
        "",
    );
    let def = load(c2_decls, &[&p_bad, &p_ok, &sp1, &sp2]);
    assert!(
        !def.value_claims_in_scope(CheckScope::All).unjoined().is_empty(),
        "polymorphic guard helper with sort-argument mismatch must stay unjoined"
    );

    // M1: Non-Bool `KEQUAL.ite` condition (`fakeIte`) must stay unjoined.
    // M2: Unbound variable `Z` in RHS and incompatible multi-AC rules in min-rank must stay
    // unjoined and NEVER enable `commutative_ac_fast_path`.
    let m_decls = r#"
        hooked-symbol fakeIte{S}(SortInt{}, S, S) : S [function{}(), total{}(), hook{}("KEQUAL.ite")]
        hooked-symbol mulInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.mul")]
        symbol badIte{}(SortMap{}) : SortInt{} [function{}()]
        symbol badUnbound{}(SortMap{}) : SortInt{} [function{}()]
        symbol conflictAc{}(SortMap{}) : SortInt{} [function{}()]
    "#;
    let m_rules = [
        eq_axiom("badIte", &["SortMap{}"], "SortInt{}", &["mUnit{}()"], zero, r"\top{R}()", ""),
        eq_axiom(
            "badIte",
            &["SortMap{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
            "fakeIte{SortInt{}}(K:SortInt{}, addInt{}(V:SortInt{}, badIte{}(M:SortMap{})), badIte{}(M:SortMap{}))",
            r"\top{R}()",
            "",
        ),
        eq_axiom("badUnbound", &["SortMap{}"], "SortInt{}", &["mUnit{}()"], zero, r"\top{R}()", ""),
        eq_axiom(
            "badUnbound",
            &["SortMap{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
            "addInt{}(Z:SortInt{}, badUnbound{}(M:SortMap{}))",
            r"\top{R}()",
            "",
        ),
        eq_axiom("conflictAc", &["SortMap{}"], "SortInt{}", &["mUnit{}()"], zero, r"\top{R}()", ""),
        eq_axiom(
            "conflictAc",
            &["SortMap{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
            "addInt{}(V:SortInt{}, conflictAc{}(M:SortMap{}))",
            r"\top{R}()",
            "",
        ),
        eq_axiom(
            "conflictAc",
            &["SortMap{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortInt{}, SortKItem{}}(K:SortInt{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
            "mulInt{}(V:SortInt{}, conflictAc{}(M:SortMap{}))",
            r"\top{R}()",
            "",
        ),
    ];
    let m_refs: Vec<&str> = m_rules.iter().map(String::as_str).collect();
    let def = load(m_decls, &m_refs);
    assert!(
        def.value_claims_in_scope(CheckScope::All).unjoined().len() >= 2,
        "fakeIte and unbound-Z must stay unjoined"
    );
    for sym in ["badIte", "badUnbound", "conflictAc"] {
        let rules: Vec<_> = def
            .function_theory()
            .get(&TermIndex::Symbol(Name::from(sym)))
            .unwrap()
            .values()
            .flatten()
            .collect();
        assert!(
            rules
                .iter()
                .all(|r| !r.computed_attributes.commutative_ac_fast_path),
            "{sym} must NOT enable commutative_ac_fast_path"
        );
    }

    // Pass 3 H1: INT.add with non-Int operand (`badAdd(SortKey, SortInt) : SortInt`) and
    // KEQUAL.ite with mismatched branch sort (`weirdIte`) must stay unjoined and NEVER enable
    // `commutative_ac_fast_path`.
    let h1_decls = r#"
        hooked-sort SortMyInt{} [hook{}("INT.Int"), hasDomainValues{}()]
        hooked-symbol badAdd{}(SortKey{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.add")]
        hooked-symbol weirdAdd{}(SortInt{}, SortInt{}) : SortMyInt{} [function{}(), total{}(), hook{}("INT.add")]
        hooked-symbol weirdIte{}(SortBool{}, SortMyInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("KEQUAL.ite")]
        symbol badOperand{}(SortMap{}) : SortInt{} [function{}()]
        symbol badBranchSort{}(SortMap{}) : SortInt{} [function{}()]
    "#;
    let h1_rules = [
        eq_axiom("badOperand", &["SortMap{}"], "SortInt{}", &["mUnit{}()"], zero, r"\top{R}()", ""),
        eq_axiom(
            "badOperand",
            &["SortMap{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
            "badAdd{}(K:SortKey{}, badOperand{}(M:SortMap{}))",
            r"\top{R}()",
            "",
        ),
        eq_axiom("badBranchSort", &["SortMap{}"], "SortInt{}", &["mUnit{}()"], zero, r"\top{R}()", ""),
        eq_axiom(
            "badBranchSort",
            &["SortMap{}"],
            "SortInt{}",
            &["mConcat{}(mItem{}(inj{SortKey{}, SortKItem{}}(K:SortKey{}), inj{SortInt{}, SortKItem{}}(V:SortInt{})), M:SortMap{})"],
            "weirdIte{}(predKey{}(K:SortKey{}), weirdAdd{}(V:SortInt{}, badBranchSort{}(M:SortMap{})), badBranchSort{}(M:SortMap{}))",
            r"\top{R}()",
            "",
        ),
    ];
    let h1_refs: Vec<&str> = h1_rules.iter().map(String::as_str).collect();
    let def = load(h1_decls, &h1_refs);
    assert_eq!(
        def.value_claims_in_scope(CheckScope::All).unjoined().len(),
        2,
        "badAdd (non-Int operand) and weirdIte (mismatched branch sorts) must both stay unjoined"
    );
    for sym in ["badOperand", "badBranchSort"] {
        let rules: Vec<_> = def
            .function_theory()
            .get(&TermIndex::Symbol(Name::from(sym)))
            .unwrap()
            .values()
            .flatten()
            .collect();
        assert!(
            rules
                .iter()
                .all(|r| !r.computed_attributes.commutative_ac_fast_path),
            "{sym} must NOT enable commutative_ac_fast_path"
        );
    }
}
