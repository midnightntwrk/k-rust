//! An independent oracle for the correctly rounded `expFloat`, `sinFloat`, `cosFloat`,
//! `atanFloat` and `atan2Float`: MPFR's value of each function at the operand, correctly rounded
//! to nearest at the format's precision and then into its exponent range with subnormals
//! (`clamp_exp`, `subnormalize_round`), as the literal oracle (`canonical/mpfr_oracle.rs`) reads
//! a literal. Built only with the test feature `mpfr-oracle`; no other build links MPFR. The
//! evaluator (`super`) is an implementation of its own, in exact big-integer arithmetic, so a
//! difference is a defect on one side.

use std::{cmp::Ordering, str::FromStr};

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, ToPrimitive};
use rug::{
    Float, Integer,
    float::{self, Round},
};

use super::*;
use crate::float::{FloatFormat, largest_finite, least_positive};

fn fields(format: &FloatFormat) -> (u32, u32) {
    (
        format.precision.to_u32().unwrap(),
        format.exponent_bits.to_u32().unwrap(),
    )
}

/// The finite value `value` as an MPFR number of its precision, exactly.
fn exact(value: &FloatValue) -> Float {
    let (precision, _) = fields(&value.format);
    match &value.magnitude {
        FloatMagnitude::Zero => {
            let zero = Float::with_val(precision, 0);
            if value.negative { -zero } else { zero }
        }
        FloatMagnitude::Finite {
            significand,
            quantum,
        } => {
            let integer = Integer::from_str(&significand.to_string()).unwrap();
            let mut result = Float::with_val(precision, integer);
            result <<= quantum.to_i32().unwrap();
            if value.negative { -result } else { result }
        }
        _ => panic!("a finite operand"),
    }
}

/// `value`, correctly rounded at `format`'s precision with direction `direction`, put into its
/// exponent range with subnormals, as a value of `format`.
fn into_format(mut value: Float, direction: Ordering, format: &FloatFormat) -> FloatValue {
    let (precision, exponent_bits) = fields(format);
    let maximum = 1i32 << (exponent_bits - 1);
    let normal_minimum = 1 - maximum + 2;
    let subnormal_minimum = normal_minimum - (precision as i32 - 1);
    assert!(subnormal_minimum >= float::exp_min() && maximum <= float::exp_max());
    let direction = value
        .clamp_exp(direction, Round::Nearest, subnormal_minimum, maximum)
        .unwrap();
    value.subnormalize_round(normal_minimum, direction, Round::Nearest);
    if value.is_infinite() {
        return FloatValue::infinity(format.clone(), value.is_sign_negative());
    }
    if value.is_zero() {
        return FloatValue::zero(format.clone(), value.is_sign_negative());
    }
    let (mantissa, exponent) = value.to_integer_exp().unwrap();
    let mantissa = BigInt::from_str(&mantissa.to_string()).unwrap();
    let magnitude = mantissa.magnitude().clone();
    let (numerator, denominator) = if exponent >= 0 {
        (magnitude << exponent as u64, BigUint::one())
    } else {
        (magnitude, BigUint::one() << exponent.unsigned_abs())
    };
    match round_to_format(mantissa.is_negative(), numerator, denominator, format).unwrap() {
        Rounding::Value(value) => value,
        Rounding::Overflow { .. } => panic!("a datum of the format"),
    }
}

fn mpfr(function: Transcendental, operand: &FloatValue) -> FloatValue {
    let (precision, _) = fields(&operand.format);
    let x = exact(operand);
    let (value, direction) = match function {
        Transcendental::Exp => Float::with_val_round(precision, x.exp_ref(), Round::Nearest),
        Transcendental::Sin => Float::with_val_round(precision, x.sin_ref(), Round::Nearest),
        Transcendental::Cos => Float::with_val_round(precision, x.cos_ref(), Round::Nearest),
        Transcendental::Atan => Float::with_val_round(precision, x.atan_ref(), Round::Nearest),
        Transcendental::Log => Float::with_val_round(precision, x.ln_ref(), Round::Nearest),
        Transcendental::Tan => Float::with_val_round(precision, x.tan_ref(), Round::Nearest),
        Transcendental::Asin => Float::with_val_round(precision, x.asin_ref(), Round::Nearest),
        Transcendental::Acos => Float::with_val_round(precision, x.acos_ref(), Round::Nearest),
        Transcendental::Angle => panic!("one operand"),
    };
    into_format(value, direction, &operand.format)
}

fn mpfr_angle(ordinate: &FloatValue, abscissa: &FloatValue) -> FloatValue {
    let (precision, _) = fields(&ordinate.format);
    let (y, x) = (exact(ordinate), exact(abscissa));
    let (value, direction) = Float::with_val_round(precision, y.atan2_ref(&x), Round::Nearest);
    into_format(value, direction, &ordinate.format)
}

const FUNCTIONS: [Transcendental; 4] = [
    Transcendental::Exp,
    Transcendental::Sin,
    Transcendental::Cos,
    Transcendental::Atan,
];

/// Every finite nonzero value of the format, both signs.
fn every_value(precision: u32, exponent_bits: u32) -> Vec<FloatValue> {
    let positive = super::tests::positive_values(precision, exponent_bits);
    let negative = positive.iter().map(FloatValue::negated).collect::<Vec<_>>();
    positive.into_iter().chain(negative).collect()
}

/// `count` finite nonzero values of `format` from a fixed seed: a random significand of the
/// format's precision at a random binary exponent of its range, either sign.
fn random_values(precision: u32, exponent_bits: u32, count: usize, seed: u64) -> Vec<FloatValue> {
    let format = FloatFormat::of(precision, exponent_bits);
    let emax = (1_i64 << (exponent_bits - 1)) - 1;
    let emin = 1 - emax;
    let mut state = seed;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    (0..count)
        .map(|_| {
            let mut significand = BigUint::one();
            for _ in 0..precision.div_ceil(64) {
                significand = (significand << 64_u32) + next();
            }
            let excess = significand.bits() - u64::from(precision);
            let significand = significand >> excess;
            // Most operands near the middle of the range, where the functions are least
            // saturated; some anywhere in it.
            let span = if next() % 4 == 0 {
                (emax - emin + 1) as u64
            } else {
                64
            };
            let exponent = if span == 64 {
                (next() % 64) as i64 - 32
            } else {
                emin + (next() % span) as i64
            };
            let quantum = exponent - i64::from(precision) + 1;
            let (numerator, denominator) = if quantum >= 0 {
                (significand << quantum as u64, BigUint::one())
            } else {
                (significand, BigUint::one() << quantum.unsigned_abs())
            };
            let negative = next() % 2 == 0;
            match round_to_format(negative, numerator, denominator, &format).unwrap() {
                Rounding::Value(value) => value,
                Rounding::Overflow { .. } => panic!("a datum"),
            }
        })
        .collect()
}

fn check(function: Transcendental, operand: &FloatValue) {
    let ours = correctly_rounded(function, operand)
        .unwrap_or_else(|| panic!("{function:?} at {} is computed", operand.text()));
    assert_eq!(
        ours,
        mpfr(function, operand),
        "{function:?} at {}",
        operand.text()
    );
}

/// The functions computed in a part of their domain only.
const PARTIAL_FUNCTIONS: [Transcendental; 4] = [
    Transcendental::Log,
    Transcendental::Tan,
    Transcendental::Asin,
    Transcendental::Acos,
];

/// [`check`] where `function`'s value at `operand` is irrational, and nothing computed elsewhere
/// (the value 0, or no real value).
fn check_partial(function: Transcendental, operand: &FloatValue) {
    let in_domain = match &operand.magnitude {
        FloatMagnitude::Zero => function == Transcendental::Acos,
        _ => irrational_in_domain(function, &finite_nonzero(operand).unwrap()),
    };
    if in_domain {
        check(function, operand);
    } else {
        assert_eq!(
            correctly_rounded(function, operand),
            None,
            "{function:?} at {}",
            operand.text()
        );
    }
}

#[test]
fn every_value_of_small_formats_agrees_with_mpfr() {
    for (precision, exponent_bits) in [(2, 2), (3, 3), (5, 4), (8, 5), (11, 4)] {
        let format = FloatFormat::of(precision, exponent_bits);
        for negative in [false, true] {
            check_partial(
                Transcendental::Acos,
                &FloatValue::zero(format.clone(), negative),
            );
        }
        for operand in every_value(precision, exponent_bits) {
            for function in FUNCTIONS {
                check(function, &operand);
            }
            for function in PARTIAL_FUNCTIONS {
                check_partial(function, &operand);
            }
        }
    }
}

#[test]
fn random_values_of_binary32_binary64_and_wider_formats_agree_with_mpfr() {
    for (precision, exponent_bits, count) in [
        (24, 8, 4000),
        (53, 11, 4000),
        (64, 15, 500),
        (113, 15, 300),
        (200, 12, 100),
    ] {
        for operand in random_values(precision, exponent_bits, count, 0x9E37_79B9_7F4A_7C15) {
            for function in FUNCTIONS {
                check(function, &operand);
            }
            for function in PARTIAL_FUNCTIONS {
                check_partial(function, &operand);
            }
        }
    }
}

#[test]
fn edge_values_agree_with_mpfr() {
    let format = |precision, exponent_bits| FloatFormat::of(precision, exponent_bits);
    for (precision, exponent_bits) in [(24, 8), (53, 11), (8, 5)] {
        let format = format(precision, exponent_bits);
        let least = least_positive(&format).unwrap();
        let largest = largest_finite(&format).unwrap();
        let one = super::tests::value_of(1, 0, &format);
        let mut operands = vec![least, largest, one];
        // Near the overflow and underflow thresholds of exp, and near multiples of pi/2.
        for (numerator, shift) in [
            (709, 0),
            (710, 0),
            (-745, 0),
            (-744, 0),
            (88, 0),
            (89, 0),
            (-103, 0),
            (-104, 0),
            (11, 0),
            (355, 0),
            (103_993, 0),
            (1, -53),
            (-1, -54),
            (1, -26),
            (3, -1),
            (3, -2),
            (1, 100),
            (1, 1000),
            // Beside 1, where ln, arcsin and arccos lose relative precision to a naive
            // evaluation, and beside a half.
            (9_007_199_254_740_991, -53),
            (4_503_599_627_370_497, -52),
            (16_777_215, -24),
            (1, -1),
        ] {
            let value = super::tests::value_of(numerator, shift, &format);
            if value.is_infinite() {
                continue;
            }
            operands.push(value);
        }
        for operand in operands
            .iter()
            .flat_map(|value| [value.clone(), value.negated()])
        {
            if operand.is_zero() {
                continue;
            }
            for function in FUNCTIONS {
                check(function, &operand);
            }
            for function in PARTIAL_FUNCTIONS {
                check_partial(function, &operand);
            }
        }
    }
}

#[test]
fn angles_agree_with_mpfr() {
    for (precision, exponent_bits) in [(3, 3), (5, 3)] {
        let values = super::tests::positive_values(precision, exponent_bits);
        let format = FloatFormat::of(precision, exponent_bits);
        let zero = FloatValue::zero(format, false);
        for ordinate in &values {
            for abscissa in values.iter().chain([&zero]) {
                let ours = angle_correctly_rounded(ordinate, abscissa).unwrap();
                assert_eq!(
                    ours,
                    mpfr_angle(ordinate, abscissa),
                    "({}, {})",
                    ordinate.text(),
                    abscissa.text()
                );
            }
        }
    }
    for (precision, exponent_bits) in [(24, 8), (53, 11)] {
        let ordinates = random_values(precision, exponent_bits, 1500, 0x2545_F491_4F6C_DD1D);
        let abscissas = random_values(precision, exponent_bits, 1500, 0x5851_F42D_4C95_7F2D);
        for (ordinate, abscissa) in ordinates.iter().zip(&abscissas) {
            let (ordinate, abscissa) = (ordinate.absolute(), abscissa.absolute());
            let ours = angle_correctly_rounded(&ordinate, &abscissa).unwrap();
            assert_eq!(
                ours,
                mpfr_angle(&ordinate, &abscissa),
                "({}, {})",
                ordinate.text(),
                abscissa.text()
            );
        }
    }
}
