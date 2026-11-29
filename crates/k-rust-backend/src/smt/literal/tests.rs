//! The reader's bounded admission and actual emitted value checked against the native hook.

use super::*;
use crate::term::{FunctionType, SymbolAttributes, SymbolType, Variable};
use std::sync::Arc;

fn symbol(hook: &str, sort: Sort) -> Symbol {
    let mut attributes = SymbolAttributes::constructor().with_declared_function(true);
    attributes.hook = Some(hook.into());
    attributes.set_symbol_type(SymbolType::Function(FunctionType::Total));
    Symbol {
        name: "test-bit-operation".into(),
        sort_variables: Vec::new(),
        argument_sorts: vec![sort; 2],
        result_sort: sort,
        attributes,
    }
}

fn int(value: impl ToString) -> Term {
    Term::raw_domain_value(Sort::simple("SortInt"), value.to_string())
}

#[test]
fn admission_bounds_masks_amounts_and_builtin_sorts() {
    let sort = Sort::simple("SortInt");
    let x = Term::variable(Variable::new("X", sort));
    let and = symbol("INT.and", sort);
    let one = || BigInt::from(1u8);
    // `count` one-bit runs at the even indices below 2 * count; bit 2 * count - 1 is clear.
    let sparse = |count: usize| (0..count).fold(BigInt::from(0), |m, i| m | (one() << (2 * i)));
    // The same runs and a sign run from index 2 * count on: count + 1 runs.
    let negative_sparse = |count: usize| sparse(count) | -(one() << (2 * count));
    // Each pair differs only in the one bound named: the first mask is at the bound and read,
    // the second is one past it and declined, by that bound alone.
    for (bound, (accepted, accepted_runs), declined) in [
        // The bits below the sign: a nonnegative mask with AMOUNT_LIMIT of them, or
        // AMOUNT_LIMIT + 1.
        (
            "amount",
            ((one() << AMOUNT_LIMIT) - 1, 1),
            one() << AMOUNT_LIMIT,
        ),
        // A negative mask's sign run from index AMOUNT_LIMIT, or from AMOUNT_LIMIT + 1.
        (
            "amount",
            (-(one() << AMOUNT_LIMIT), 1),
            -(one() << (AMOUNT_LIMIT + 1)),
        ),
        (
            "runs",
            (sparse(RUN_LIMIT), RUN_LIMIT),
            sparse(RUN_LIMIT + 1),
        ),
        // The sign run counts against RUN_LIMIT.
        (
            "runs",
            (negative_sparse(RUN_LIMIT - 1), RUN_LIMIT),
            negative_sparse(RUN_LIMIT),
        ),
    ] {
        assert_eq!(
            runs(&accepted).map(|runs| runs.len()),
            Some(accepted_runs),
            "{bound}"
        );
        assert!(read(&and, &sort, &[x.clone(), int(&accepted)]).is_some());
        assert!(runs(&declined).is_none(), "{bound}");
        assert!(read(&and, &sort, &[x.clone(), int(&declined)]).is_none());
        match bound {
            "amount" => {
                let end = |v: &BigInt| {
                    if v.sign() == Sign::Minus {
                        (-v - 1u8).bits()
                    } else {
                        v.bits()
                    }
                };
                assert_eq!(end(&accepted), u64::from(AMOUNT_LIMIT));
                assert_eq!(end(&declined), u64::from(AMOUNT_LIMIT) + 1);
            }
            // Dropping its lowest run (bit 0) leaves an admitted mask of RUN_LIMIT runs, so the
            // declined mask has exactly one run past the bound and its bits end well below 4096.
            _ => assert_eq!(runs(&(&declined >> 2u8)).map(|r| r.len()), Some(RUN_LIMIT)),
        }
    }
    // -1: no bit below its sign, which starts at index 0: x &Int -1 is x.
    assert_eq!(runs(&BigInt::from(-1)), Some(vec![(0, None)]));
    assert_eq!(runs(&BigInt::from(-6)), Some(vec![(1, Some(1)), (3, None)]));
    for offset in [-1, i64::from(AMOUNT_LIMIT) + 1] {
        assert!(read(&symbol("INT.shl", sort), &sort, &[x.clone(), int(offset)]).is_none());
    }
    let custom = Sort::simple("RenamedInt");
    let renamed = Term::raw_domain_value(custom, "1");
    assert!(
        read(
            &symbol("INT.and", custom),
            &custom,
            &[renamed.clone(), renamed]
        )
        .is_none()
    );
    assert!(read(&and, &custom, &[x.clone(), int(1)]).is_none());
    assert!(read(&and, &sort, &[int(1), Term::raw_domain_value(custom, "1")]).is_none());
}

#[test]
fn a_sparse_mask_shares_its_composite_operand_in_definition_free_translation() {
    let sort = Sort::simple("SortInt");
    let x = Term::variable(Variable::new("X", sort));
    let shift = Term::application(
        Arc::new(symbol("INT.shl", sort)),
        Vec::new(),
        vec![x, int(1)],
    );
    for hook in ["INT.and", "INT.or", "INT.xor"] {
        let term = Term::application(
            Arc::new(symbol(hook, sort)),
            Vec::new(),
            vec![shift.clone(), int(165)],
        );
        let mut state = TranslationState::new();
        let text = state.translate_term(&term).unwrap().to_string();
        assert_eq!(text.matches("(* SMT-1 2)").count(), 1, "{text}");
        assert!(text.starts_with("(let "), "{text}");
        assert_eq!(state.exactness(), super::super::Exactness::Exact);
    }
}

/// Each emitted reading, at literal operands, against the native hook's value; the bitwise ones
/// also at negative masks, and at the points kk:t452-int-bitwise-twos-complement rules
/// (entry.toml:17-21) against the ruled value. Both operands literal, the right one is read as
/// the mask when it is admitted, so each point is posed in both orders: one of the two reads the
/// negative operand as the mask.
#[cfg(feature = "z3")]
#[test]
fn emitted_integer_readings_agree_with_native_signed_hook_values() {
    let sort = Sort::simple("SortInt");
    let native =
        |hook: &str, arguments: &[Term]| match crate::builtin::evaluate_hook(hook, arguments)
            .unwrap()
            .unwrap()
        {
            crate::builtin::BuiltinResult::Value(value) => read_int(&value).unwrap(),
            other @ (crate::builtin::BuiltinResult::NotApplicable
            | crate::builtin::BuiltinResult::Bottom(_)
            | crate::builtin::BuiltinResult::Effect(_)
            | crate::builtin::BuiltinResult::Stands
            | crate::builtin::BuiltinResult::Unsupported(_)) => {
                panic!("{hook} {arguments:?}: {other:?}")
            }
        };
    let emitted = |hook: &str, arguments: &[Term]| {
        read(&symbol(hook, sort), &sort, arguments)
            .unwrap_or_else(|| panic!("{hook} {arguments:?} declined"))
            .translate(&mut TranslationState::new())
            .unwrap()
    };
    let mut checks = Vec::new();
    for hook in ["INT.and", "INT.or", "INT.xor", "INT.shl"] {
        for x in [-65537, -257, -6, -1, 0, 12, 127, 255, 256, 65536] {
            let amounts: &[i64] = if hook == "INT.shl" {
                &[0, 1, 8, 16]
            } else {
                &[
                    0, 6, 128, 165, 255, 61680, -1, -3, -6, -8, -129, -256, -61681,
                ]
            };
            for amount in amounts {
                let arguments = [int(x), int(amount)];
                let value = native(hook, &arguments);
                let translated = emitted(hook, &arguments);
                checks.push(format!("(distinct {translated} {value})"));
            }
        }
    }
    let two_70 = BigInt::from(1u8) << 70u8;
    let points: [(&str, BigInt, BigInt, BigInt); 10] = [
        ("INT.and", (-6).into(), 3.into(), 2.into()),
        ("INT.xor", (-6).into(), 3.into(), (-7).into()),
        ("INT.or", (-6).into(), 3.into(), (-5).into()),
        ("INT.and", (-6).into(), (-3).into(), (-8).into()),
        ("INT.xor", (-6).into(), (-3).into(), 7.into()),
        ("INT.or", (-6).into(), (-3).into(), (-1).into()),
        ("INT.and", 12.into(), (-8).into(), 8.into()),
        ("INT.xor", 12.into(), (-8).into(), (-12).into()),
        ("INT.or", 12.into(), (-8).into(), (-4).into()),
        ("INT.and", (-1).into(), two_70.clone(), two_70),
    ];
    for (hook, left, right, ruled) in points {
        for arguments in [[int(&left), int(&right)], [int(&right), int(&left)]] {
            assert_eq!(native(hook, &arguments), ruled, "{hook} {arguments:?}");
            let translated = emitted(hook, &arguments);
            checks.push(format!("(distinct {translated} {ruled})"));
        }
    }
    let solver = z3::Solver::new();
    solver.from_string(format!("(assert (or {}))", checks.join(" ")));
    assert_eq!(solver.check(), z3::SatResult::Unsat);
}

#[cfg(feature = "z3")]
fn bit_definition() -> crate::definition::BackendDefinition {
    let source = r#"[]
module MAIN
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-symbol band{}(SortInt{}, SortInt{}) : SortInt{}
    [function{}(), total{}(), hook{}("INT.and"), smtlib{}("andInt")]
  hooked-symbol le{}(SortInt{}, SortInt{}) : SortBool{}
    [function{}(), total{}(), hook{}("INT.le"), smt-hook{}("<=")]
endmodule []"#;
    crate::definition::BackendDefinition::internalize(
        &k_rust_kore::kore::parser::parse_definition(source).unwrap(),
        "MAIN",
    )
    .unwrap()
}

/// `X &Int C <=Int X` holds at every integer X for every C < 0 (t452: the and keeps no bit X
/// lacks below the index where C's sign run starts, and keeps all of X's bits from there on, so
/// the result is X minus some of X's low set bits). With C = -8 and C = -2^4096 the sign run
/// starts at index 3 and 4096, within the reading's bound, and the solver proves it; with
/// C = -2^4097 it starts at 4097, past the bound, so the and is left opaque and the query open.
#[cfg(feature = "z3")]
#[test]
fn a_negative_mask_constant_decides_an_and_query_within_the_amount_bound() {
    use crate::smt::{SmtSolver, Validity, Z3Solver};
    let definition = bit_definition();
    let check = |mask: &BigInt| {
        let claim = crate::rule::Predicate::Term(
            definition
                .internalize_term(
                    &k_rust_kore::kore::parser::parse_pattern(&format!(
                        r#"le{{}}(band{{}}(X:SortInt{{}},\dv{{SortInt{{}}}}("{mask}")),X:SortInt{{}})"#
                    ))
                    .unwrap(),
                    &[],
                )
                .unwrap(),
        );
        Z3Solver::new(&definition)
            .unwrap()
            .check_predicates(&[], &crate::substitution::Substitution::new(), &[claim])
            .unwrap()
            .unwrap()
    };
    let bound = BigInt::from(1u8) << AMOUNT_LIMIT;
    assert_eq!(check(&BigInt::from(-8)), Validity::Valid);
    assert_eq!(check(&-&bound), Validity::Valid);
    let past = check(&-(bound << 1u8));
    assert!(
        matches!(past, Validity::Contingent | Validity::Unknown(_)),
        "{past:?}"
    );
}
