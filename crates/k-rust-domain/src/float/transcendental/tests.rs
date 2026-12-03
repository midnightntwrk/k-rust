use num_bigint::BigUint;

use super::*;
use crate::float::{FloatFormat, read_float_value};

fn binary64(value: f64) -> FloatValue {
    FloatValue::of_binary64(value)
}

fn of(function: Transcendental, value: f64) -> f64 {
    correctly_rounded(function, &binary64(value))
        .and_then(|result| result.binary64())
        .unwrap_or_else(|| panic!("{function:?} at {value:e} is computed"))
}

fn literal(token: &str) -> FloatValue {
    read_float_value(token).unwrap().unwrap()
}

/// Every positive finite value of the format `(precision, exponent_bits)`.
pub(super) fn positive_values(precision: u32, exponent_bits: u32) -> Vec<FloatValue> {
    let format = FloatFormat::of(precision, exponent_bits);
    let emax = (1_i64 << (exponent_bits - 1)) - 1;
    let emin = 1 - emax;
    let mut values = Vec::new();
    // The subnormals and the normals of each binade: `m * 2^(e - N + 1)`, `m < 2^N`.
    for exponent in emin..=emax {
        let low = if exponent == emin {
            1
        } else {
            1_u64 << (precision - 1)
        };
        for significand in low..(1_u64 << precision) {
            let quantum = exponent - i64::from(precision) + 1;
            let (numerator, denominator) = if quantum >= 0 {
                (BigUint::from(significand) << quantum as u64, BigUint::one())
            } else {
                (
                    BigUint::from(significand),
                    BigUint::one() << quantum.unsigned_abs(),
                )
            };
            let Ok(Rounding::Value(value)) =
                round_to_format(false, numerator, denominator, &format)
            else {
                panic!("a datum of the format");
            };
            values.push(value);
        }
    }
    values
}

#[test]
fn exp_of_one_is_e_rounded_in_binary64() {
    assert_eq!(
        of(Transcendental::Exp, 1.0).to_bits(),
        0x4005_BF0A_8B14_5769
    );
}

#[test]
fn sin_of_1e22_reduces_by_pi_read_far_enough() {
    // 10^22 is about 2^73: the reduction reads pi to about 73 bits more than the result needs.
    assert_eq!(of(Transcendental::Sin, 1e22), -0.852_200_849_767_188_8);
}

#[test]
fn atan_of_one_and_the_quarter_turn_are_the_data_nearest_pi_over_4_and_pi_over_2() {
    let quarter = std::f64::consts::FRAC_PI_4;
    assert_eq!(of(Transcendental::Atan, 1.0), quarter);
    assert_eq!(of(Transcendental::Atan, -1.0), -quarter);
    let one = binary64(1.0);
    let angle = |ordinate: f64, abscissa: f64| {
        angle_correctly_rounded(&binary64(ordinate), &binary64(abscissa))
            .and_then(|value| value.binary64())
            .unwrap()
    };
    assert_eq!(angle(1.0, 1.0), quarter);
    assert_eq!(angle(3.0, 3.0), quarter);
    // The angle of the point (0, 1): pi/2, the value control c3937 states,
    // 1.5707963267948965579989817342720925807952880859375.
    assert_eq!(angle(1.0, 0.0), std::f64::consts::FRAC_PI_2);
    assert_eq!(angle(1.0, 0.0).to_bits(), 0x3FF9_21FB_5444_2D18);
    // arctan(1/2) and arctan(2), which add to pi/2.
    assert_eq!(angle(1.0, 2.0), 0.463_647_609_000_806_1);
    assert_eq!(angle(2.0, 1.0), 1.107_148_717_794_090_4);
    // A negative operand, a negative zero, a NaN, an infinity, the origin: not computed here.
    for (ordinate, abscissa) in [
        (1.0, -1.0),
        (-1.0, 1.0),
        (1.0, -0.0),
        (0.0, 1.0),
        (0.0, 0.0),
        (f64::NAN, 1.0),
        (1.0, f64::INFINITY),
    ] {
        assert_eq!(
            angle_correctly_rounded(&binary64(ordinate), &binary64(abscissa)),
            None,
            "({ordinate}, {abscissa})"
        );
    }
    assert!(angle_correctly_rounded(&one, &FloatValue::of_binary32(1.0)).is_none());
}

#[test]
fn atan2_of_one_and_one_at_p24x8_is_pi_over_4_rounded_to_24_bits() {
    // pi/4 = 0.78539816339744830961...; the data of binary32 beside it are 0x3F490FDA
    // (0.785398125648...) and 0x3F490FDB (0.785398185253...), and pi/4 lies 2.2e-8 below the
    // second, 3.8e-8 above the first: the second, nearest.
    let one = literal("1.0p24x8");
    let result = angle_correctly_rounded(&one, &one).unwrap();
    assert_eq!(result.format, FloatFormat::of(24, 8));
    assert_eq!(result.binary32().unwrap().to_bits(), 0x3F49_0FDB);
    assert_eq!(result.binary32().unwrap(), std::f32::consts::FRAC_PI_4);
}

#[test]
fn exp_overflows_to_the_infinity_and_underflows_to_the_zero_of_its_sign() {
    assert_eq!(of(Transcendental::Exp, 1000.0), f64::INFINITY);
    assert_eq!(of(Transcendental::Exp, 709.0), 8.218_407_461_554_972e307);
    assert_eq!(of(Transcendental::Exp, 710.0), f64::INFINITY);
    let zero = of(Transcendental::Exp, -1000.0);
    assert_eq!((zero, zero.is_sign_negative()), (0.0, false));
    // e^-745 is about 2^-1074.8, a subnormal nearest the least one, 2^-1074.
    assert_eq!(of(Transcendental::Exp, -745.0), 5e-324);
}

#[test]
fn tiny_operands_keep_their_relative_precision() {
    let least = 5e-324;
    assert_eq!(of(Transcendental::Sin, least), least);
    assert_eq!(of(Transcendental::Sin, -least), -least);
    assert_eq!(of(Transcendental::Atan, least), least);
    assert_eq!(of(Transcendental::Exp, least), 1.0);
    assert_eq!(of(Transcendental::Exp, -least), 1.0);
    assert_eq!(of(Transcendental::Cos, least), 1.0);
}

#[test]
fn sin_and_cos_follow_the_quadrant_of_the_reduction() {
    for (x, sin, cos) in [
        (1.0, 0.841_470_984_807_896_5, 0.540_302_305_868_139_8),
        (2.0, 0.909_297_426_825_681_7, -0.416_146_836_547_142_4),
        (4.0, -0.756_802_495_307_928_2, -0.653_643_620_863_611_9),
        (6.0, -0.279_415_498_198_925_87, 0.960_170_286_650_366),
        // sin 0.75 rounds to 0.6816387600233341, not its successor (the MPFR oracle's
        // `edge_values_agree_with_mpfr` reads 0.75 too).
        (0.75, 0.681_638_760_023_334_1, 0.731_688_868_873_820_9),
    ] {
        assert_eq!(of(Transcendental::Sin, x), sin, "sin {x}");
        assert_eq!(of(Transcendental::Cos, x), cos, "cos {x}");
        assert_eq!(of(Transcendental::Sin, -x), -sin, "sin -{x}");
        assert_eq!(of(Transcendental::Cos, -x), cos, "cos -{x}");
    }
}

#[test]
fn nothing_is_computed_at_a_trivial_or_special_operand_or_past_the_ceiling() {
    for value in [0.0, -0.0, f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        for function in [
            Transcendental::Exp,
            Transcendental::Sin,
            Transcendental::Cos,
            Transcendental::Atan,
        ] {
            assert_eq!(correctly_rounded(function, &binary64(value)), None);
        }
    }
    // A precision past the working ceiling, beside one within it.
    let wide = literal(&format!("1.5p{}x8", MAX_WORKING_BITS + 1));
    assert_eq!(correctly_rounded(Transcendental::Exp, &wide), None);
    let narrow = literal(&format!("1.5p{}x8", MAX_WORKING_BITS / 64));
    assert!(correctly_rounded(Transcendental::Exp, &narrow).is_some());
    // An operand whose reduction would read pi past its ceiling, beside one within it.
    let far = literal("1.5e30000p53x18");
    assert_eq!(correctly_rounded(Transcendental::Sin, &far), None);
    let near = literal("1.5e3000p53x18");
    assert!(correctly_rounded(Transcendental::Sin, &near).is_some());
}

#[test]
fn every_value_of_a_small_format_rounds_to_a_neighbour_of_its_binary64_value() {
    // At p8x5 every finite value is a binary64 value, and Rust's binary64 functions are within
    // one unit of binary64's last place, far below one of p8x5's: the correctly rounded datum is
    // the one nearest that estimate, or a neighbour where the estimate lies near a midpoint.
    let format = FloatFormat::of(8, 5);
    for value in positive_values(8, 5) {
        let x = value.ratio().map(|(_, n, d)| {
            num_traits::ToPrimitive::to_f64(&n).unwrap()
                / num_traits::ToPrimitive::to_f64(&d).unwrap()
        });
        let x = x.unwrap();
        for (function, estimate) in [
            (Transcendental::Exp, x.exp()),
            (Transcendental::Sin, x.sin()),
            (Transcendental::Cos, x.cos()),
            (Transcendental::Atan, x.atan()),
        ] {
            let result = correctly_rounded(function, &value).unwrap();
            assert_eq!(result.format, format);
            if !estimate.is_finite() {
                // e^x past binary64's range is past p8x5's too.
                assert!(result.is_infinite() && !result.negative);
                continue;
            }
            let estimate_datum =
                rounded(&dyadic_of(estimate), &format).expect("the estimate rounds");
            if result != estimate_datum {
                // Then the estimate is within 2^-40 (relative) of a midpoint.
                let low = rounded(&dyadic_of(estimate * (1.0 - 1e-12)), &format).unwrap();
                let high = rounded(&dyadic_of(estimate * (1.0 + 1e-12)), &format).unwrap();
                assert!(
                    low != high && (result == low || result == high),
                    "{function:?} at {x:e}: {result:?} against the estimate {estimate:e}"
                );
            }
        }
    }
}

/// The dyadic a finite binary64 value is.
fn dyadic_of(value: f64) -> Dyadic {
    finite_nonzero(&binary64(value)).unwrap_or_else(Dyadic::zero)
}

/// The value `numerator * 2^shift` of `format`, rounded (an infinity past its range).
#[cfg(feature = "mpfr-oracle")]
pub(super) fn value_of(numerator: i64, shift: i64, format: &FloatFormat) -> FloatValue {
    let magnitude = BigUint::from(numerator.unsigned_abs());
    let (numerator_bits, denominator) = if shift >= 0 {
        (magnitude << shift as u64, BigUint::one())
    } else {
        (magnitude, BigUint::one() << shift.unsigned_abs())
    };
    match round_to_format(numerator < 0, numerator_bits, denominator, format).unwrap() {
        Rounding::Value(value) => value,
        Rounding::Overflow { negative } => FloatValue::infinity(format.clone(), negative),
    }
}

#[test]
fn an_operand_whose_value_lies_near_a_midpoint_is_refined_until_its_side_is_decided() {
    // e^(2^-53) = 1 + 2^-53 + 2^-107 + ...: 2^-107 above the midpoint 1 + 2^-53 between 1.0 and
    // its successor 1 + 2^-52. The first enclosure, at 53 + 32 bits, holds the midpoint; the side
    // is decided once the enclosure is narrower than 2^-107, and it is the successor.
    let (result, count) =
        correctly_rounded_counting(Transcendental::Exp, &binary64(2_f64.powi(-53)));
    assert_eq!(result.unwrap().binary64().unwrap(), 1.0 + f64::EPSILON);
    assert!(count > 1, "refined {count} times");
    // e^(-2^-54) = 1 - 2^-54 + 2^-109 - ...: 2^-109 above the midpoint 1 - 2^-54 between
    // 1 - 2^-53 (1.0's predecessor) and 1.0, so 1.0.
    let (result, count) =
        correctly_rounded_counting(Transcendental::Exp, &binary64(-(2_f64.powi(-54))));
    assert_eq!(result.unwrap().binary64().unwrap(), 1.0);
    assert!(count > 1, "refined {count} times");
    // Its contrast: e^(2^-52) = 1 + 2^-52 + 2^-105 + ... is 1/2 unit from every midpoint, and the
    // first enclosure decides it, 1 + 2^-52.
    let (result, count) =
        correctly_rounded_counting(Transcendental::Exp, &binary64(2_f64.powi(-52)));
    assert_eq!(result.unwrap().binary64().unwrap(), 1.0 + f64::EPSILON);
    assert_eq!(count, 1);
}

// `std::f64::consts` are decimal literals with more digits than binary64 carries, each read as
// the datum nearest it, which is the datum nearest the constant (no datum's midpoint, a rational,
// lies between an irrational constant and a decimal of 36 digits beside it). Doubling or halving
// a datum is exact, so `2^j` times the datum nearest `y` is the datum nearest `2^j y` within the
// normal range.

#[test]
fn log_of_powers_of_two_is_a_multiple_of_ln_2_rounded() {
    use std::f64::consts::{LN_2, LN_10};
    assert_eq!(of(Transcendental::Log, 2.0), LN_2);
    assert_eq!(of(Transcendental::Log, 0.5), -LN_2);
    assert_eq!(of(Transcendental::Log, 4.0), 2.0 * LN_2);
    assert_eq!(of(Transcendental::Log, 2_f64.powi(512)), 512.0 * LN_2);
    // A subnormal operand: 2^-1024.
    assert_eq!(of(Transcendental::Log, 2_f64.powi(-1024)), -1024.0 * LN_2);
    assert_eq!(of(Transcendental::Log, 10.0), LN_10);
}

#[test]
fn log_near_one_keeps_its_relative_precision() {
    // ln(1 + 2^-52) = 2^-52 - 2^-105 + 2^-156/3 - ...: 2^-156/3 above the datum 2^-52 - 2^-105
    // (2^-52's predecessor, the data below 2^-52 being 2^-105 apart).
    let epsilon = f64::EPSILON;
    assert_eq!(
        of(Transcendental::Log, 1.0 + epsilon),
        epsilon - epsilon * epsilon / 2.0
    );
    // ln(1 - 2^-53) = -2^-53 - 2^-107 - ...: a quarter of the gap 2^-105 past -2^-53, so -2^-53.
    assert_eq!(of(Transcendental::Log, 1.0 - epsilon / 2.0), -epsilon / 2.0);
}

#[test]
fn asin_and_acos_at_the_operands_whose_angles_are_fractions_of_pi() {
    use std::f64::consts::{FRAC_PI_2, FRAC_PI_3, FRAC_PI_6, PI};
    assert_eq!(of(Transcendental::Asin, 0.5), FRAC_PI_6);
    assert_eq!(of(Transcendental::Asin, -0.5), -FRAC_PI_6);
    assert_eq!(of(Transcendental::Asin, 1.0), FRAC_PI_2);
    assert_eq!(of(Transcendental::Asin, -1.0), -FRAC_PI_2);
    assert_eq!(of(Transcendental::Acos, 0.5), FRAC_PI_3);
    assert_eq!(of(Transcendental::Acos, -0.5), 2.0 * FRAC_PI_3);
    assert_eq!(of(Transcendental::Acos, 0.0), FRAC_PI_2);
    assert_eq!(of(Transcendental::Acos, -0.0), FRAC_PI_2);
    assert_eq!(of(Transcendental::Acos, -1.0), PI);
}

#[test]
fn acos_near_one_keeps_its_relative_precision() {
    // arccos(1 - d) = sqrt(2d) (1 + d/12 + 3d^2/160 + ...): at d = 2^-53, 2^-26 times
    // 1 + 2^-56.6 or so, below half a unit (2^-53, relative) above 2^-26, so 2^-26.
    let d = f64::EPSILON / 2.0;
    assert_eq!(of(Transcendental::Acos, 1.0 - d), 2_f64.powi(-26));
}

#[test]
fn tan_and_asin_of_a_tiny_operand_are_the_operand() {
    // tan x = x + x^3/3 + ... and arcsin x = x + x^3/6 + ...: at x = 2^-30 the excess is at most
    // 2^-60/3 relative, below half a unit (2^-53), so x; at the least subnormal, the same.
    for x in [2_f64.powi(-30), 5e-324] {
        for function in [Transcendental::Tan, Transcendental::Asin] {
            assert_eq!(of(function, x), x, "{function:?} {x:e}");
            assert_eq!(of(function, -x), -x, "{function:?} -{x:e}");
        }
    }
}

#[test]
fn log_tan_asin_acos_compute_nothing_where_the_value_is_zero_or_absent() {
    let none = |function, x: f64| correctly_rounded(function, &binary64(x)).is_none();
    // The value 0 (a zero of a sign no sentence states), beside a contrast operand computed.
    assert!(none(Transcendental::Log, 1.0) && !none(Transcendental::Log, 2.0));
    assert!(none(Transcendental::Acos, 1.0) && !none(Transcendental::Acos, 0.5));
    for function in [Transcendental::Tan, Transcendental::Asin] {
        assert!(none(function, 0.0) && none(function, -0.0) && !none(function, 0.5));
    }
    // Outside the domain, beside its edge.
    assert!(none(Transcendental::Log, -2.0) && none(Transcendental::Log, -0.0));
    assert!(none(Transcendental::Log, 0.0) && !none(Transcendental::Log, 5e-324));
    for function in [Transcendental::Asin, Transcendental::Acos] {
        assert!(none(function, 1.0 + f64::EPSILON) && none(function, -2.0));
        assert!(!none(function, -1.0));
    }
    // Infinities and NaN.
    for function in [
        Transcendental::Log,
        Transcendental::Tan,
        Transcendental::Asin,
        Transcendental::Acos,
    ] {
        for x in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
            assert!(none(function, x), "{function:?} {x}");
        }
    }
}

#[test]
fn log_tan_asin_acos_of_a_small_format_round_to_a_neighbour_of_their_binary64_value() {
    // As `every_value_of_a_small_format_rounds_to_a_neighbour_of_its_binary64_value`: Rust's
    // binary64 functions are within a unit or so of binary64's last place, far below one of
    // p8x5's. Both signs, in each function's domain; outside it, nothing.
    let format = FloatFormat::of(8, 5);
    for value in positive_values(8, 5)
        .into_iter()
        .flat_map(|value| [value.negated(), value])
    {
        let dyadic = finite_nonzero(&value).unwrap();
        let (negative, n, d) = value.ratio().unwrap();
        let magnitude = num_traits::ToPrimitive::to_f64(&n).unwrap()
            / num_traits::ToPrimitive::to_f64(&d).unwrap();
        let x = if negative { -magnitude } else { magnitude };
        for (function, estimate) in [
            (Transcendental::Log, x.ln()),
            (Transcendental::Tan, x.tan()),
            (Transcendental::Asin, x.asin()),
            (Transcendental::Acos, x.acos()),
        ] {
            let result = correctly_rounded(function, &value);
            if !irrational_in_domain(function, &dyadic) {
                assert_eq!(result, None, "{function:?} at {x:e}");
                continue;
            }
            let result = result.unwrap_or_else(|| panic!("{function:?} at {x:e}"));
            assert_eq!(result.format, format);
            let estimate_datum =
                rounded(&dyadic_of(estimate), &format).expect("the estimate rounds");
            if result != estimate_datum {
                let low = rounded(&dyadic_of(estimate * (1.0 - 1e-12)), &format).unwrap();
                let high = rounded(&dyadic_of(estimate * (1.0 + 1e-12)), &format).unwrap();
                assert!(
                    low != high && (result == low || result == high),
                    "{function:?} at {x:e}: {result:?} against the estimate {estimate:e}"
                );
            }
        }
    }
}
