//! Whole-expression native gates and adversarial guard/value controls.

#![allow(clippy::wildcard_enum_match_arm)]

use super::*;
use crate::{
    definition::BackendDefinition,
    term::{Sort, Variable},
};
#[cfg(feature = "z3")]
use crate::{smt::SmtPrelude, substitution::Substitution};
use k_rust_kore::kore::parser::parse_definition;
use std::sync::Arc;

fn definition() -> BackendDefinition {
    BackendDefinition::internalize(&parse_definition(&definition_source()).unwrap(), "MAIN")
        .unwrap()
}

fn definition_source() -> String {
    let mut source = String::from(
        r#"[] module MAIN
      hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
      hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
    "#,
    );
    // The totality and the domains `domains.md` states for these hooks (with AM-10 for
    // `bitRangeInt`): the solver reads an atom over a partial term only where its domain is
    // known (GAP K15), and these tests are about the word readings of defined terms. The
    // domains are written as claims (`simplification`) at hooked heads, applied only where a
    // row of `HOST_HOOK_DOMAINS` decides the same condition (`definedness::ceil_claim_gate`,
    // a8 Q51); the shift and bit-range rows' `N >= 0` (kk:t200) is stated over the text's own
    // `INT.ge` of smt-hook `>=`, or its `INT.le` of `<=` where it declares no `INT.ge`
    // (`definedness::int_at_least`). Without either no row can be stated, the claims are
    // withheld, and `X <<Int 1`'s domain is opaque. `ge` below is kept; the fixture without it
    // is `the_shift_rows_bound_is_stated_through_int_le_without_int_ge`.
    for (name, hook, smt, total) in [
        ("add", "INT.add", Some("+"), true),
        ("sub", "INT.sub", Some("-"), true),
        ("mul", "INT.mul", Some("*"), true),
        ("and", "INT.and", None, true),
        ("or", "INT.or", None, true),
        ("xor", "INT.xor", None, true),
        ("shl", "INT.shl", None, false),
        ("shr", "INT.shr", None, false),
        ("div", "INT.ediv", Some("div"), false),
        ("mod", "INT.emod", Some("mod"), false),
        ("tdiv", "INT.tdiv", None, false),
        ("tmod", "INT.tmod", None, false),
    ] {
        source.push_str(&format!(r#"hooked-symbol {name}{{}}(SortInt{{}},SortInt{{}}):SortInt{{}} [function{{}}(), hook{{}}("{hook}"){smt}{total}]
        "#, smt=smt.map_or(String::new(), |s|format!(r#", smt-hook{{}}("{s}")"#)), total=if total { ", total{}()" } else { "" }));
    }
    let condition =
        |test: &str| format!(r#"\equals{{SortBool{{}}, Q}}({test}, \dv{{SortBool{{}}}}("true"))"#);
    let nonzero = condition(r#"ne{}(I2:SortInt{}, \dv{SortInt{}}("0"))"#);
    let nonnegative = condition(r#"le{}(\dv{SortInt{}}("0"), I2:SortInt{})"#);
    for (name, stated) in [
        ("div", nonzero.clone()),
        ("mod", nonzero.clone()),
        ("tdiv", nonzero.clone()),
        ("tmod", nonzero),
        ("shl", nonnegative.clone()),
        ("shr", nonnegative),
    ] {
        source.push_str(&format!(
            r#"axiom{{Q}} \implies{{Q}}(\top{{Q}}(), \equals{{Q, Q}}(
              \ceil{{SortInt{{}}, Q}}({name}{{}}(I1:SortInt{{}}, I2:SortInt{{}})),
              \and{{Q}}({stated}, \top{{Q}}()))) [simplification{{}}()]
            "#
        ));
    }
    source.push_str(&format!(
        r#"axiom{{Q}} \implies{{Q}}(\top{{Q}}(), \equals{{Q, Q}}(
          \ceil{{SortInt{{}}, Q}}(bits{{}}(I:SortInt{{}}, I1:SortInt{{}}, I2:SortInt{{}})),
          \and{{Q}}({}, \and{{Q}}({}, \top{{Q}}())))) [simplification{{}}()]
        hooked-symbol ne{{}}(SortInt{{}},SortInt{{}}):SortBool{{}} [function{{}}(),total{{}}(),hook{{}}("INT.ne"),smt-hook{{}}("distinct")]
        "#,
        condition(r#"le{}(\dv{SortInt{}}("0"), I1:SortInt{})"#),
        condition(r#"le{}(\dv{SortInt{}}("0"), I2:SortInt{})"#),
    ));
    source.push_str(r#"hooked-symbol lt{}(SortInt{},SortInt{}):SortBool{} [function{}(),total{}(),hook{}("INT.lt"),smt-hook{}("<")]
      hooked-symbol le{}(SortInt{},SortInt{}):SortBool{} [function{}(),total{}(),hook{}("INT.le"),smt-hook{}("<=")]
      hooked-symbol ge{}(SortInt{},SortInt{}):SortBool{} [function{}(),total{}(),hook{}("INT.ge"),smt-hook{}(">=")]
      hooked-symbol bor{}(SortBool{},SortBool{}):SortBool{} [function{}(),total{}(),hook{}("BOOL.or"),smt-hook{}("or")]
      hooked-symbol ite{}(SortBool{},SortInt{},SortInt{}):SortInt{} [function{}(),total{}(),hook{}("KEQUAL.ite"),smt-hook{}("ite")]
      hooked-symbol bits{}(SortInt{},SortInt{},SortInt{}):SortInt{} [function{}(),hook{}("INT.bitRange")]
      endmodule []"#);
    source
}

fn int(n: impl ToString) -> Term {
    Term::raw_domain_value(Sort::simple("SortInt"), n.to_string())
}
fn var(name: &str) -> Term {
    Term::variable(Variable::new(name, Sort::simple("SortInt")))
}
fn call(d: &BackendDefinition, name: &str, args: Vec<Term>) -> Term {
    Term::application(d.symbols().get(name).unwrap().clone(), vec![], args)
}
fn binary(d: &BackendDefinition, name: &str, a: Term, b: Term) -> Term {
    call(d, name, vec![a, b])
}
fn limits(d: &BackendDefinition, variables: &[Term], lo: i64, hi: i64) -> Vec<Predicate> {
    variables
        .iter()
        .flat_map(|v| {
            [
                Predicate::Term(binary(d, "le", int(lo), v.clone())),
                Predicate::Term(binary(d, "lt", v.clone(), int(hi))),
            ]
        })
        .collect()
}

#[test]
fn intervals_and_exact_hint_endpoints_preserve_signed_value_ranges() {
    for (lo, hi, width) in [
        (-256, 255, 9),
        (-256, -1, 9),
        (-1, 0, 1),
        (0, 255, 8),
        (0, 256, 9),
        (-510, 510, 10),
    ] {
        assert_eq!(
            Interval {
                lo: lo.into(),
                hi: hi.into()
            }
            .width(),
            Some(width)
        );
    }
    let d = definition();
    let x = var("X");
    let mut remaining = WORK_LIMIT;
    let b = bounds(
        &limits(&d, std::slice::from_ref(&x), 0, 255),
        &mut remaining,
    )
    .unwrap();
    assert_eq!(
        b[&x],
        Interval {
            lo: 0.into(),
            hi: 254.into()
        }
    );
}

#[test]
fn cancellation_is_a_typed_stop_even_before_query_planning() {
    let token = crate::stop::CancellationToken::new();
    token.cancel();
    let answer = token.scope(|| prepare(&mut TranslationState::new(), &[], &[]));
    assert_eq!(
        answer.unwrap_err().into_cause(),
        crate::stop::StopCause::Cancelled
    );
}

#[cfg(feature = "z3")]
#[test]
fn bounded_partial_scalar_observations_are_guarded_inputs_and_effects_stay_out() {
    use crate::smt::{SmtSolver, Validity, Z3Solver};
    for effect in [false, true] {
        let source = definition_source().replace(
            "endmodule",
            &format!(
                "symbol observed{{}}(SortInt{{}}):SortInt{{}} [function{{}}(){}] endmodule",
                if effect { ",impure{}()" } else { "" }
            ),
        );
        let d =
            BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN").unwrap();
        let x = call(&d, "observed", vec![var("Address")]);
        let y = var("Y");
        let value = binary(&d, "and", binary(&d, "and", x.clone(), y.clone()), int(1));
        let expected = binary(
            &d,
            "mul",
            binary(&d, "mod", x.clone(), int(2)),
            binary(&d, "mod", y.clone(), int(2)),
        );
        let checked = Predicate::Equals(value, expected);
        let mut known = limits(&d, &[x.clone(), y], 0, 256);
        known.push(Predicate::Ceil(x));
        let q = query(&d, &known, std::slice::from_ref(&checked));
        assert_eq!(q.checked().to_string().contains("bvand"), !effect);
        assert!(q.model_mappings().is_none());
        let validity = Z3Solver::new(&d)
            .unwrap()
            .check_predicates(&known, &Substitution::new(), &[checked])
            .unwrap()
            .unwrap();
        assert_eq!(validity == Validity::Valid, !effect);
    }
}

#[cfg(feature = "z3")]
#[test]
fn word_meanings_compose_through_map_only_and_opaque_targets_without_assuming_equality() {
    use crate::smt::{SmtSolver, Validity, Z3Solver};
    let source = definition_source().replace(
        "endmodule",
        r#"hooked-sort SortMap{} [hook{}("MAP.Map"),unit{}(unit{}()),element{}(item{}()),concat{}(concat{}())]
        hooked-symbol unit{}() : SortMap{} [function{}(),total{}(),hook{}("MAP.unit")]
        hooked-symbol item{}(SortInt{},SortInt{}) : SortMap{} [function{}(),total{}(),hook{}("MAP.element")]
        hooked-symbol concat{}(SortMap{},SortMap{}) : SortMap{} [function{}(),hook{}("MAP.concat"),assoc{}(),comm{}()]
        hooked-symbol put{}(SortMap{},SortInt{},SortInt{}) : SortMap{} [function{}(),total{}(),hook{}("MAP.update")]
        symbol opaque{}(SortMap{}) : SortInt{} [function{}(),total{}()]
        endmodule"#,
    );
    let d = BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN").unwrap();
    let v = var("V");
    let known = limits(&d, std::slice::from_ref(&v), 0, 256);
    let actual = binary(
        &d,
        "or",
        binary(&d, "and", binary(&d, "shl", v.clone(), int(4)), int(240)),
        binary(&d, "shr", v.clone(), int(4)),
    );
    let expected = binary(
        &d,
        "add",
        binary(&d, "mul", binary(&d, "mod", v.clone(), int(16)), int(16)),
        binary(&d, "div", v, int(16)),
    );
    let m = Term::variable(Variable::new("M", Sort::simple("SortMap")));
    let update = |value| call(&d, "put", vec![m.clone(), int(0), value]);
    let solver = Z3Solver::new(&d).unwrap();
    for wrapped in [false, true] {
        for wrong in [false, true] {
            let mut left = update(actual.clone());
            let value = if wrong {
                binary(&d, "add", expected.clone(), int(1))
            } else {
                expected.clone()
            };
            // This raw definition has no primitive ceil equations. Supply the
            // defined-operand premise explicitly, as the authoring route derives it.
            let mut known = known.clone();
            known.extend([
                Predicate::Ceil(actual.clone()),
                Predicate::Ceil(value.clone()),
            ]);
            let mut right = update(value);
            if wrapped {
                left = call(&d, "opaque", vec![left]);
                right = call(&d, "opaque", vec![right]);
            }
            let checked = Predicate::Equals(left, right);
            let q = query(&d, &known, std::slice::from_ref(&checked));
            assert!(q.base().contains("bvor"));
            assert!(q.model_mappings().is_none());
            let result = solver
                .check_predicates(&known, &Substitution::new(), &[checked])
                .unwrap()
                .unwrap();
            assert_eq!(
                result == Validity::Valid,
                !wrong,
                "wrapped={wrapped}, wrong={wrong}"
            );
        }
    }
}

#[cfg(feature = "z3")]
#[test]
fn compound_boolean_word_guards_reuse_source_constructor_decisions_and_refuse_effects() {
    use crate::smt::{SmtSolver, Validity, Z3Solver};
    // `zero` and `carry` are ordinary constructors, with their one-value sentences (form F1)
    // and, where `written`, their no-confusion sentence (form F2) written as a kompiled text
    // writes them. `eq(zero, carry)` is `false` under either count of their values where they
    // are apart in every reading, so reading it owes neither count (ruling a8, which sites ask
    // t400 (b)): outside any run the guard is read. Without F2 they are still apart in every
    // reading of kk:t396-ctor-attribute-alone, since no sentence equates them (t396 (4)), and
    // the guard is read alike. The contrast is the cause: where `carry` carries `unit{}()`, the
    // default `constructors-unless-equated` does not state its distinctness (t396 (11)), so
    // the counts stay owed, are withheld outside a run, and the guard is not read.
    for (effect, written, unit) in [
        (false, true, false),
        (true, true, false),
        (false, false, false),
        (false, false, true),
    ] {
        let source = definition_source().replace(
            "endmodule",
            &format!(
                r#"sort SortCondition{{}} []
                symbol zero{{}}() : SortCondition{{}} [constructor{{}}()]
                symbol carry{{}}() : SortCondition{{}} [constructor{{}}(){unit}]
                axiom{{R}} \exists{{R}}(Val:SortCondition{{}}, \equals{{SortCondition{{}}, R}}(Val:SortCondition{{}}, zero{{}}())) []
                axiom{{R}} \exists{{R}}(Val:SortCondition{{}}, \equals{{SortCondition{{}}, R}}(Val:SortCondition{{}}, carry{{}}())) []
                {apart}
                hooked-symbol eq{{}}(SortCondition{{}},SortCondition{{}}) : SortBool{{}} [function{{}}(),total{{}}(),hook{{}}("KEQUAL.eq")]
                hooked-symbol andThen{{}}(SortBool{{}},SortBool{{}}) : SortBool{{}} [function{{}}(),total{{}}(),hook{{}}("BOOL.andThen")]
                hooked-symbol orElse{{}}(SortBool{{}},SortBool{{}}) : SortBool{{}} [function{{}}(),total{{}}(),hook{{}}("BOOL.orElse")]
                symbol observed{{}}(SortInt{{}}) : SortBool{{}} [function{{}}(),total{{}}(){effect}]
                endmodule"#,
                effect = if effect { ",impure{}()" } else { "" },
                unit = if unit { ",unit{}(zero{}())" } else { "" },
                apart = if written {
                    r"axiom{} \not{SortCondition{}}(\and{SortCondition{}}(zero{}(), carry{}())) []"
                } else {
                    ""
                },
            ),
        );
        let d =
            BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN").unwrap();
        let v = var("V");
        let mask = var("Mask");
        let mut known = limits(&d, std::slice::from_ref(&v), 128, 256);
        known.extend(limits(&d, std::slice::from_ref(&mask), 128, 129));
        let flag = binary(&d, "lt", binary(&d, "and", v.clone(), mask), int(1));
        let constructor_case = call(
            &d,
            "eq",
            vec![call(&d, "zero", vec![]), call(&d, "carry", vec![])],
        );
        let checked = Predicate::Equals(
            call(
                &d,
                "orElse",
                vec![
                    flag,
                    call(
                        &d,
                        "andThen",
                        vec![constructor_case, call(&d, "observed", vec![v])],
                    ),
                ],
            ),
            Term::bool(false),
        );
        let Predicate::Equals(value, _) = &checked else {
            unreachable!()
        };
        known.push(Predicate::Ceil(value.clone()));
        // The word flag is planned wherever the guard holds no effect; whether the constructor
        // case is read beside it is what the verdict shows.
        let read = !effect && !unit;
        let q = query(&d, &known, std::slice::from_ref(&checked));
        assert_eq!(
            q.base().contains("bvand") || q.checked().to_string().contains("bvand"),
            !effect,
            "effect={effect}, written={written}, unit={unit}"
        );
        assert!(q.model_mappings().is_none());
        let result = Z3Solver::new(&d)
            .unwrap()
            .check_predicates(&known, &Substitution::new(), &[checked])
            .unwrap()
            .unwrap();
        assert_eq!(
            result == Validity::Valid,
            read,
            "effect={effect}, written={written}, unit={unit}"
        );
    }
}

fn plan(term: &Term, known: &[Predicate]) -> Option<Plan> {
    let mut remaining = WORK_LIMIT;
    let bounds = bounds(known, &mut remaining).unwrap();
    let mut planner = Planner {
        bounds: &bounds,
        registry: None,
        opaque_boolean_inputs: true,
        remaining: &mut remaining,
        memo: FxHashMap::default(),
        decisions: FxHashMap::default(),
        plan: Plan {
            nodes: Vec::new(),
            used: BTreeMap::new(),
            root: 0,
            interesting: false,
        },
    };
    planner.plan.root = planner.term(term, 0).unwrap()?;
    Some(planner.plan)
}

#[test]
fn limits_and_unsupported_shapes_fall_back_without_making_domain_claims() {
    let d = definition();
    let x = var("X");
    let known = limits(&d, std::slice::from_ref(&x), 0, 256);
    assert!(plan(&binary(&d, "shl", x.clone(), int(WIDTH_LIMIT + 1)), &known).is_none());
    assert!(plan(&binary(&d, "div", x.clone(), int(0)), &known).is_none());
    assert!(plan(&binary(&d, "mod", x.clone(), int(3)), &known).is_none());
    assert!(plan(&binary(&d, "shl", x.clone(), int(-1)), &known).is_none());
    assert!(plan(&int("9".repeat(100_000)), &known).is_none());
    let mut deep = x.clone();
    for _ in 0..DEPTH_LIMIT {
        deep = binary(&d, "add", deep, int(1));
    }
    assert!(plan(&deep, &known).is_none());
    let mut state = TranslationState::new();
    state.congruence = super::super::CongruencePolicy::from_definition(&d).map(Arc::new);
    let missing = Predicate::Equals(binary(&d, "or", x, var("Unbounded")), int(0));
    prepare(&mut state, &known, &[missing]).unwrap().unwrap();
    assert!(state.word_predicates.is_empty());
}

#[cfg(feature = "z3")]
#[test]
fn signed_and_projected_values_agree_with_actual_native_hooks() {
    let d = definition();
    let x = var("X");
    let y = var("Y");
    let known = limits(&d, &[x.clone(), y.clone()], -512, 512);
    let mut checks = Vec::new();
    let mut cases = Vec::new();
    for (name, hook) in [
        ("add", "INT.add"),
        ("sub", "INT.sub"),
        ("mul", "INT.mul"),
        ("and", "INT.and"),
        ("or", "INT.or"),
        ("xor", "INT.xor"),
    ] {
        cases.push((
            binary(&d, name, x.clone(), y.clone()),
            hook,
            vec![None, None],
        ));
    }
    for mask in [0, 1, 15, 255, 256] {
        for (name, hook) in [("and", "INT.and"), ("or", "INT.or"), ("xor", "INT.xor")] {
            cases.push((
                binary(&d, name, x.clone(), int(mask)),
                hook,
                vec![None, Some(mask)],
            ));
        }
    }
    for amount in [0, 1, 8, 32, 256] {
        for (name, hook) in [("shl", "INT.shl"), ("shr", "INT.shr")] {
            if name == "shl" && amount == 256 {
                continue;
            }
            cases.push((
                binary(&d, name, x.clone(), int(amount)),
                hook,
                vec![None, Some(amount)],
            ));
        }
        for length in [0, 1, 8, 16] {
            cases.push((
                call(&d, "bits", vec![x.clone(), int(amount), int(length)]),
                "INT.bitRange",
                vec![None, Some(amount), Some(length)],
            ));
        }
    }
    for exponent in [0, 1, 8, 16] {
        for (name, hook) in [
            ("div", "INT.ediv"),
            ("mod", "INT.emod"),
            ("tdiv", "INT.tdiv"),
            ("tmod", "INT.tmod"),
        ] {
            cases.push((
                binary(&d, name, x.clone(), int(1 << exponent)),
                hook,
                vec![None, Some(1 << exponent)],
            ));
        }
    }
    for (symbolic, hook, args) in cases {
        for (left, right) in [
            (-512, -511),
            (-257, 255),
            (-256, -1),
            (-1, 0),
            (0, -1),
            (1, 511),
            (255, 256),
            (511, 511),
        ] {
            let operands = args
                .iter()
                .enumerate()
                .map(|(index, fixed)| int(fixed.unwrap_or(if index == 0 { left } else { right })))
                .collect::<Vec<_>>();
            let expected = match crate::builtin::evaluate_hook(hook, &operands)
                .unwrap()
                .unwrap()
            {
                crate::builtin::BuiltinResult::Value(value) => value,
                other => panic!("{hook}: {other:?}"),
            };
            // Exercise the planned comparison as well as the term's interval and projection.
            let mut remaining = WORK_LIMIT;
            let ranges = bounds(&known, &mut remaining).unwrap();
            let mut planner = Planner {
                bounds: &ranges,
                registry: None,
                opaque_boolean_inputs: true,
                remaining: &mut remaining,
                memo: FxHashMap::default(),
                decisions: FxHashMap::default(),
                plan: Plan {
                    nodes: Vec::new(),
                    used: BTreeMap::new(),
                    root: 0,
                    interesting: false,
                },
            };
            let a = planner.term(&symbolic, 0).unwrap().unwrap();
            let b = planner.term(&expected, 0).unwrap().unwrap();
            planner.plan.root = planner.comparison("eq", a, b).unwrap();
            let mut state = TranslationState::new();
            let expr = planner.plan.emit(&mut state, atom(false)).unwrap().unwrap();
            // A reading's body holds no operator the search must rewrite before it internalizes
            // it (`internalized_operators`).
            let text = expr.to_string();
            for written in [
                "bvsdiv", "bvsrem", "bvult", "bvslt", "bvugt", "bvsgt", "bvuge",
            ] {
                assert!(!text.contains(&format!("({written} ")), "{hook}: {text}");
            }
            let bindings = state
                .mappings
                .iter()
                .map(|(t, name)| format!("({name} {})", if t == &x { left } else { right }))
                .collect::<Vec<_>>()
                .join(" ");
            checks.push(format!("(let ({bindings}) (not {expr}))"));
        }
    }
    let solver = z3::Solver::new();
    solver.from_string(format!("(assert (or {}))", checks.join(" ")));
    assert_eq!(solver.check(), z3::SatResult::Unsat);
    eprintln!("signed word/native hook calibrations: {}", checks.len());
}

#[cfg(feature = "z3")]
#[test]
fn same_width_profiles_keep_exact_guards_and_shared_dags_stay_small() {
    let d = definition();
    let x = var("X");
    let y = var("Y");
    let claim = Predicate::Equals(binary(&d, "or", x.clone(), y.clone()), int(0));
    let narrow = query(
        &d,
        &limits(&d, &[x.clone(), y.clone()], 0, 255),
        std::slice::from_ref(&claim),
    );
    let wide = query(&d, &limits(&d, &[x.clone(), y.clone()], 0, 256), &[claim]);
    assert!(narrow.checked().to_string().contains("254"));
    assert!(!wide.checked().to_string().contains("254"));
    let mut diamond = binary(&d, "or", x.clone(), y.clone());
    for _ in 0..28 {
        diamond = binary(&d, "add", diamond.clone(), diamond);
    }
    let claim = Predicate::Equals(diamond.clone(), diamond);
    let built = query(&d, &limits(&d, &[x, y], 0, 256), &[claim]);
    assert!(built.checked().to_string().len() < 15_000);
    // Include the source-domain links: sharing only the checked value leaves
    // those links capable of expanding the same diamond into a huge tree.
    let bytes = built.base().len() + built.checked().to_string().len();
    assert!(bytes < 100_000, "shared query bytes: {bytes}");
}

/// GAP K15: a query over a shared DAG of partial applications stays linear in the DAG, for a
/// partial head read through its `smt-hook` (`add`) and one read through a value function
/// (`pf`), with atoms whose operands are the shared root: an equality with a literal, the
/// reflexive equality, a known equality and the root's `\ceil`. Added before K15 states the
/// operands' domains beside each atom: the domains must share the DAG as the values do.
#[cfg(feature = "z3")]
#[test]
fn a_query_over_a_shared_partial_dag_stays_linear() {
    let d = BackendDefinition::internalize(
        &parse_definition(&definition_source().replace(
            "endmodule []",
            "symbol pf{}(SortInt{},SortInt{}):SortInt{} [function{}()]\n      endmodule []",
        ))
        .unwrap(),
        "MAIN",
    )
    .unwrap();
    for head in ["add", "pf"] {
        let mut diamond = binary(&d, head, var("X"), var("Y"));
        for _ in 0..28 {
            diamond = binary(&d, head, diamond.clone(), diamond);
        }
        let known = [Predicate::Equals(diamond.clone(), int(5))];
        for checked in [
            Predicate::Equals(diamond.clone(), int(0)),
            Predicate::Equals(diamond.clone(), diamond.clone()),
            Predicate::Ceil(diamond.clone()),
        ] {
            let built = query(&d, &known, std::slice::from_ref(&checked));
            let bytes = built.base().len() + built.checked().to_string().len();
            assert!(bytes < 100_000, "{head}: shared query bytes: {bytes}");
        }
    }
}

/// GAP K15: a ceil equation's condition over a shared argument is read as stated, with its
/// atoms' domains stated by the translation, so its admission reads the argument's DAG, not its
/// tree. `\ceil(Z div d)` with `d` a 16-level diamond of `add` (2^16 paths) is `d =/=Int 0`, valid where
/// `d` is not 0; before, the definedness-explicit conversion of the condition walked `d` as a tree,
/// over the preparation budget, and the domain stayed opaque.
#[cfg(feature = "z3")]
#[test]
fn a_ceil_condition_over_a_shared_argument_is_read_on_its_dag() {
    use crate::smt::{SmtSolver, Validity, Z3Solver};
    let d = definition();
    let mut diamond = binary(&d, "add", var("X"), var("Y"));
    for _ in 0..16 {
        diamond = binary(&d, "add", diamond.clone(), diamond);
    }
    let known = [Predicate::Not(Arc::new(Predicate::Equals(
        diamond.clone(),
        int(0),
    )))];
    let checked = Predicate::Ceil(binary(&d, "div", var("Z"), diamond));
    let built = query(&d, &known, std::slice::from_ref(&checked));
    let bytes = built.base().len() + built.checked().to_string().len();
    assert!(bytes < 100_000, "shared query bytes: {bytes}");
    assert_eq!(
        Z3Solver::new(&d)
            .unwrap()
            .check_predicates(&known, &Substitution::new(), &[checked]),
        Ok(Ok(Validity::Valid))
    );
}

/// The fixture without its `ge`: shl's row `N >=Int 0` (kk:t200) is stated through the text's
/// `INT.le` as `0 <=Int N` (`definedness::int_at_least`; the same fact on the integers,
/// kk:t405-hook-attribute [ruling.kore] (2)), so the shl claim is decided and applied, and
/// `X <<Int 1 = 2 *Int X` is valid for every 8-bit `X`, as with `ge` declared (the rotate-8 case
/// of `actual_native_eight_and_sixteen_bit_mixed_expression_gate`).
#[cfg(feature = "z3")]
#[test]
fn the_shift_rows_bound_is_stated_through_int_le_without_int_ge() {
    use crate::smt::{SmtSolver, Validity, Z3Solver};
    let ge = r#"hooked-symbol ge{}(SortInt{},SortInt{}):SortBool{} [function{}(),total{}(),hook{}("INT.ge"),smt-hook{}(">=")]"#;
    let source = definition_source();
    assert!(source.contains(ge), "the fixture declares ge");
    let d =
        BackendDefinition::internalize(&parse_definition(&source.replace(ge, "")).unwrap(), "MAIN")
            .unwrap();
    assert!(d.symbols().get("ge").is_none());
    let x = var("X");
    let known = limits(&d, std::slice::from_ref(&x), 0, 256);
    let checked = Predicate::Equals(
        binary(&d, "shl", x.clone(), int(1)),
        binary(&d, "mul", int(2), x),
    );
    assert_eq!(
        Z3Solver::new(&d)
            .unwrap()
            .check_predicates(&known, &Substitution::new(), &[checked]),
        Ok(Ok(Validity::Valid))
    );
}

#[cfg(feature = "z3")]
#[test]
fn original_definedness_atoms_remain_separate_from_word_value_plans() {
    let d = definition();
    let x = var("X");
    let y = var("Y");
    let expression = binary(&d, "or", x.clone(), y.clone());
    let ceil = Predicate::Ceil(expression.clone());
    let mut known = limits(&d, &[x, y], 0, 256);
    known.push(ceil.clone());
    let mut state = TranslationState::new();
    state.congruence = super::super::CongruencePolicy::from_definition(&d).map(Arc::new);
    prepare(&mut state, &known, &[Predicate::Equals(expression, int(0))])
        .unwrap()
        .unwrap();
    assert!(!state.word_predicates.contains_key(&ceil));
    let scalar_ceil = state.translate_predicate(&ceil).unwrap();
    assert!(matches!(scalar_ceil, SExpr::Atom(_)));
    assert_eq!(state.exactness(), super::super::Exactness::Approximate);
}

#[cfg(feature = "z3")]
fn query(
    d: &BackendDefinition,
    known: &[Predicate],
    checked: &[Predicate],
) -> super::super::TranslatedQuery {
    SmtPrelude::from_definition(d)
        .unwrap()
        .query(known, &Substitution::new(), checked, false)
        .unwrap()
        .unwrap()
}

#[cfg(feature = "z3")]
#[test]
fn actual_native_eight_and_sixteen_bit_mixed_expression_gate() {
    use crate::smt::{SmtSolver, Validity, Z3Solver};
    let d = definition();
    let x = var("X");
    let y = var("Y");
    for width in [8, 16] {
        let bound = 1_i64 << width;
        let known = limits(&d, &[x.clone(), y.clone()], 0, bound);
        let or = binary(&d, "or", x.clone(), y.clone());
        let and = binary(&d, "and", x.clone(), y.clone());
        let sum = binary(&d, "add", x.clone(), y.clone());
        let zero = Predicate::Iff(
            Arc::new(Predicate::Equals(or.clone(), int(0))),
            Arc::new(Predicate::And(
                vec![
                    Predicate::Equals(x.clone(), int(0)),
                    Predicate::Equals(y.clone(), int(0)),
                ]
                .into(),
            )),
        );
        let sum_claim = Predicate::Equals(sum.clone(), binary(&d, "add", or.clone(), and.clone()));
        let xor = Predicate::Equals(
            binary(&d, "xor", x.clone(), y.clone()),
            binary(&d, "sub", sum, binary(&d, "mul", int(2), and)),
        );
        let high = binary(&d, "div", x.clone(), int(bound / 2));
        let rotate = Predicate::Equals(
            binary(
                &d,
                "or",
                binary(&d, "mod", binary(&d, "shl", x.clone(), int(1)), int(bound)),
                high.clone(),
            ),
            binary(
                &d,
                "add",
                binary(
                    &d,
                    "mul",
                    int(2),
                    binary(&d, "mod", x.clone(), int(bound / 2)),
                ),
                high,
            ),
        );
        let mut digits = int(0);
        for bit in 0..width {
            let digit =
                |v: Term| binary(&d, "mod", binary(&d, "div", v, int(1_i64 << bit)), int(2));
            let test = call(
                &d,
                "bor",
                vec![
                    binary(&d, "lt", int(0), digit(x.clone())),
                    binary(&d, "lt", int(0), digit(y.clone())),
                ],
            );
            digits = binary(
                &d,
                "add",
                digits,
                call(&d, "ite", vec![test, int(1_i64 << bit), int(0)]),
            );
        }
        for (name, claim) in [
            ("zero", zero),
            ("sum", sum_claim),
            ("xor", xor),
            ("rotate", rotate),
            ("digit-spec", Predicate::Equals(or, digits)),
        ] {
            let started = std::time::Instant::now();
            let built = query(&d, &known, std::slice::from_ref(&claim));
            let construction = started.elapsed();
            assert!(built.checked().to_string().contains("KRUST-WORD"));
            let solver = Z3Solver::new(&d).unwrap();
            let started = std::time::Instant::now();
            let counters = k_rust_kore::measure::snapshot();
            let result = solver.check_predicates(&known, &Substitution::new(), &[claim]);
            let costs = k_rust_kore::measure::snapshot().delta(&counters);
            eprintln!(
                "word-costs {name}-{width}: runs={} rlimit={}",
                costs.get(k_rust_kore::measure::Counter::SmtSolverRuns),
                costs.get(k_rust_kore::measure::Counter::SmtRlimitCount)
            );
            eprintln!(
                "word-native {name}-{width}: {result:?}; construction={construction:?}; native={:?}; bytes={}",
                started.elapsed(),
                built.base().len() + built.checked().to_string().len()
            );
            assert_eq!(result, Ok(Ok(Validity::Valid)), "{name}-{width}");
        }
    }
}

#[cfg(feature = "z3")]
#[test]
fn overflow_negative_and_outside_guard_controls_do_not_become_theorems() {
    use crate::smt::{SmtSolver, Validity, Z3Solver};
    let d = definition();
    let x = var("X");
    let y = var("Y");
    for width in [8, 16] {
        let bound = 1_i64 << width;
        let known = limits(&d, &[x.clone(), y.clone()], 0, bound);
        let sum = binary(&d, "add", x.clone(), y.clone());
        let or = binary(&d, "or", x.clone(), y.clone());
        let claims = [
            Predicate::Equals(
                binary(
                    &d,
                    "add",
                    or.clone(),
                    binary(&d, "and", x.clone(), y.clone()),
                ),
                binary(&d, "mod", sum, int(bound)),
            ),
            Predicate::Equals(or.clone(), binary(&d, "sub", or, int(bound))),
        ];
        for claim in claims {
            assert!(
                query(&d, &known, std::slice::from_ref(&claim))
                    .checked()
                    .to_string()
                    .contains("KRUST-WORD")
            );
            assert_ne!(
                Z3Solver::new(&d)
                    .unwrap()
                    .check_predicates(&known, &Substitution::new(), &[claim]),
                Ok(Ok(Validity::Valid))
            );
        }
        // A plan selected with x<bound must keep its fallback when evaluated outside that guard.
        let claim = Predicate::Equals(binary(&d, "or", x.clone(), y.clone()), int(1));
        let built = query(&d, &known, &[claim]);
        let mut state = TranslationState::new();
        state.congruence = super::super::CongruencePolicy::from_definition(&d).map(Arc::new);
        let checked = Predicate::Equals(binary(&d, "or", x.clone(), y.clone()), int(1));
        prepare(&mut state, &known, std::slice::from_ref(&checked))
            .unwrap()
            .unwrap();
        let expr = state.translate_predicate(&checked).unwrap();
        let declarations = state.mapping_declarations().unwrap().join("\n");
        let x_name = state.mappings.get(&x).unwrap();
        let y_name = state.mappings.get(&y).unwrap();
        let script = format!(
            "{declarations}\n(assert (= {x_name} {bound}))\n(assert (= {y_name} 1))\n(assert (not {expr}))"
        );
        let solver = z3::Solver::new();
        solver.from_string(script);
        assert_eq!(solver.check(), z3::SatResult::Sat);
        assert_eq!(built.exactness(), super::super::Exactness::Approximate);
        assert!(built.model_mappings().is_none());
    }
}

#[cfg(feature = "z3")]
#[test]
fn a_quantified_copy_cannot_reuse_a_free_occurrences_word_plan() {
    let d = definition();
    let x = var("X");
    let y = var("Y");
    let atom = Predicate::Equals(binary(&d, "or", x.clone(), y.clone()), int(0));
    let binder = match x.kind() {
        TermKind::Variable(v) => v.clone(),
        _ => unreachable!(),
    };
    let checked = [atom.clone(), Predicate::Forall(binder, Arc::new(atom))];
    let built = query(&d, &limits(&d, &[x, y], 0, 256), &checked);
    let text = built.checked().to_string();
    let quantified = text.split("(forall").nth(1).unwrap();
    assert!(!quantified.contains("KRUST-WORD"), "{text}");
}

#[test]
fn application_effects_and_text_limits_are_checked_independently() {
    let source =
        definition_source().replace("hook{}(\"INT.or\")", "hook{}(\"INT.or\"), impure{}()");
    let d = BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN").unwrap();
    let x = var("X");
    let y = var("Y");
    let checked = Predicate::Equals(binary(&d, "or", x.clone(), y.clone()), int(0));
    let mut state = TranslationState::new();
    state.congruence = super::super::CongruencePolicy::from_definition(&d).map(Arc::new);
    prepare(&mut state, &limits(&d, &[x, y], 0, 256), &[checked])
        .unwrap()
        .unwrap();
    assert!(state.word_predicates.is_empty());
    let expression = app("and", vec![atom(true), atom(false)]);
    let length = expression.to_string().len();
    let mut exact = length;
    assert!(fits_text(&expression, &mut exact).unwrap());
    assert_eq!(exact, 0);
    let mut short = length - 1;
    assert!(!fits_text(&expression, &mut short).unwrap());
    let d = definition();
    let x = var("X");
    let y = var("Y");
    let repeated = Predicate::Equals(binary(&d, "or", x.clone(), y.clone()), int(0));
    let mut state = TranslationState::new();
    state.congruence = super::super::CongruencePolicy::from_definition(&d).map(Arc::new);
    prepare(
        &mut state,
        &limits(&d, &[x, y], 0, 256),
        &vec![repeated; 4096],
    )
    .unwrap()
    .unwrap();
    assert!(
        state.word_predicates.is_empty(),
        "repeated occurrences must consume the text budget"
    );
}

/// A reading's body is written in operators Z3's search internalizes as written, whatever text
/// it copies, and each rewrite means what it replaces; a reading that applies a `define-fun`
/// reading is a `define-fun-rec`.
#[test]
fn a_reading_body_is_written_in_internalized_operators() {
    let parse = |text: &str| SExpr::parse(text).unwrap();
    let original = "(and (=> p q r) (distinct i j) (distinct i j k) (bvult u v) (bvugt u v) \
                    (bvuge u v) (bvslt u v) (bvsgt u v) (bvsge u v) (= (SMT-1 i) j))";
    let declarations = [
        ("p", "Bool"),
        ("q", "Bool"),
        ("r", "Bool"),
        ("i", "Int"),
        ("j", "Int"),
        ("k", "Int"),
        ("u", "(_ BitVec 8)"),
        ("v", "(_ BitVec 8)"),
    ];
    let mut state = TranslationState::new();
    let lowest = reading_definition(
        &state,
        "SMT-1".into(),
        vec![parse("(a Int)")],
        atom("Int"),
        parse("a"),
    )
    .unwrap();
    assert_eq!(
        lowest.command().to_string(),
        "(define-fun SMT-1 ((a Int)) Int a)"
    );
    install_reading(&mut state, lowest);
    let reading = reading_definition(
        &state,
        "SMT-2".into(),
        declarations
            .iter()
            .map(|(name, sort)| parse(&format!("({name} {sort})")))
            .collect(),
        atom("Bool"),
        parse(original),
    )
    .unwrap();
    let SExpr::List(command) = reading.command() else {
        panic!("{}", reading.command())
    };
    assert_eq!(command[0], atom("define-fun-rec"));
    let rewritten = command[4].to_string();
    assert_eq!(
        rewritten,
        "(and (or (not p) (not q) r) (not (= i j)) (and (not (= i j)) (not (= i k)) \
         (not (= j k))) (not (bvule v u)) (not (bvule u v)) (bvule v u) (not (bvsle v u)) \
         (not (bvsle u v)) (bvsle v u) (= (SMT-1 i) j))"
    );
    #[cfg(feature = "z3")]
    {
        let constants = declarations
            .iter()
            .map(|(name, sort)| format!("(declare-const {name} {sort})"))
            .collect::<String>();
        let solver = z3::Solver::new();
        solver.from_string(format!(
            "{constants}(declare-fun SMT-1 (Int) Int)(assert (not (= {original} {rewritten})))"
        ));
        assert_eq!(solver.check(), z3::SatResult::Unsat);
    }
}

/// The quotient and the remainder of a signed word divided by a power of two toward zero, in
/// shifts, are `bvsdiv` and `bvsrem` at every value of every width the planner admits them at.
#[cfg(feature = "z3")]
#[test]
fn signed_division_by_a_power_of_two_is_bvsdiv_and_bvsrem() {
    let mut checks = Vec::new();
    for width in 2..=12_u32 {
        for amount in 0..=width - 2 {
            let x = atom(format!("x{width}"));
            let divisor = literal(&(BigInt::one() << amount), width);
            for (remainder, operator) in [(false, "bvsdiv"), (true, "bvsrem")] {
                let shifted = signed_power_division(remainder, x.clone(), amount, width);
                assert!(!shifted.to_string().contains(operator), "{shifted}");
                checks.push(format!("(not (= {shifted} ({operator} {x} {divisor})))"));
            }
        }
    }
    let constants = (2..=12)
        .map(|width| format!("(declare-const x{width} (_ BitVec {width}))"))
        .collect::<String>();
    let solver = z3::Solver::new();
    solver.from_string(format!("{constants}(assert (or {}))", checks.join(" ")));
    assert_eq!(solver.check(), z3::SatResult::Unsat);
}
