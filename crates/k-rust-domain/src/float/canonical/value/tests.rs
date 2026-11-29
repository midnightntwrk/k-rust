use std::cmp::Ordering;

use num_bigint::{BigInt, BigUint};

use super::{
    FloatValue, Rounding, largest_finite, least_positive, read_float_value, round_to_format,
};
use crate::float::{FloatFormat, FloatTextRefusal, canonical_float_text};

/// `numerator / denominator` rounded into `format`, as its canonical text, or `overflow`.
fn rounded(negative: bool, numerator: u64, denominator: u64, format: &FloatFormat) -> String {
    match round_to_format(
        negative,
        BigUint::from(numerator),
        BigUint::from(denominator),
        format,
    )
    .expect("within the bound")
    {
        Rounding::Value(value) => value.text(),
        Rounding::Overflow { negative } => format!("overflow{}", if negative { "-" } else { "+" }),
    }
}

#[test]
fn halfway_ties_round_to_the_even_significand() {
    let format = FloatFormat::of(2, 8);
    // 5/4 is midway between 1 (significand 0b10) and 1.5 (0b11): the even one, 1.
    assert_eq!(rounded(false, 5, 4, &format), "1e0p2x8");
    // 7/4 is midway between 1.5 (0b11) and 2 (0b10 in the next binade): 2.
    assert_eq!(rounded(false, 7, 4, &format), "2e0p2x8");
    assert_eq!(rounded(true, 7, 4, &format), "-2e0p2x8");
    // Just above the tie, the larger neighbour.
    assert_eq!(rounded(false, 126, 100, &format), "15e-1p2x8");
}

#[test]
fn subnormal_boundaries_and_overflow_at_p2x2() {
    // p2x2: emax = 1, emin = 0, values 0, 0.5 (the one subnormal), 1, 1.5, 2, 3.
    let format = FloatFormat::of(2, 2);
    assert_eq!(rounded(false, 1, 2, &format), "5e-1p2x2");
    // Half the least subnormal is a tie between 0 and 0.5: the even one, 0.
    assert_eq!(rounded(false, 1, 4, &format), "0e0p2x2");
    assert_eq!(rounded(true, 1, 4, &format), "-0e0p2x2");
    assert_eq!(rounded(false, 26, 100, &format), "5e-1p2x2");
    // 0.75 is midway between 0.5 (odd at the subnormal quantum) and 1 (even): 1.
    assert_eq!(rounded(false, 3, 4, &format), "1e0p2x2");
    // MAX is 3; the overflow boundary (2^3 - 1) * 2^-1 = 3.5 is inclusive.
    assert_eq!(rounded(false, 34, 10, &format), "3e0p2x2");
    assert_eq!(rounded(false, 7, 2, &format), "overflow+");
    assert_eq!(rounded(true, 7, 2, &format), "overflow-");
    assert_eq!(largest_finite(&format).unwrap().text(), "3e0p2x2");
    assert_eq!(least_positive(&format).unwrap().text(), "5e-1p2x2");
}

#[test]
fn formats_with_a_field_of_one_are_refused() {
    for format in [
        FloatFormat::of(1, 1),
        FloatFormat::of(2, 1),
        FloatFormat::of(1, 8),
    ] {
        assert_eq!(
            round_to_format(false, BigUint::from(1_u8), BigUint::from(1_u8), &format),
            Err(FloatTextRefusal::UncomputedFormat)
        );
        assert_eq!(
            largest_finite(&format),
            Err(FloatTextRefusal::UncomputedFormat)
        );
    }
    assert_eq!(
        read_float_value("1.0p2x1"),
        Err(FloatTextRefusal::UncomputedFormat)
    );
}

#[test]
fn the_rounding_agrees_with_the_literal_reader() {
    for (token, numerator, denominator) in [
        ("1.5p20x8", 3_u64, 2_u64),
        ("0.1p20x8", 1, 10),
        ("1.0e-18p20x8", 1, 1_000_000_000_000_000_000),
        ("0.1", 1, 10),
        ("0.1f", 1, 10),
        ("3.0e-5p11x5", 3, 100_000),
    ] {
        let value = read_float_value(token).unwrap().unwrap();
        let via_ratio = match round_to_format(
            false,
            BigUint::from(numerator),
            BigUint::from(denominator),
            &value.format,
        )
        .unwrap()
        {
            Rounding::Value(value) => value.text(),
            Rounding::Overflow { .. } => "overflow".into(),
        };
        let canonical = canonical_float_text(token).unwrap();
        assert_eq!(via_ratio, canonical, "{token}");
        assert_eq!(value.text(), canonical, "{token}");
    }
    assert_eq!(
        rounded(false, 123_456_789, 1, &FloatFormat::of(11, 5)),
        "overflow+"
    );
}

#[test]
fn binary_values_are_read_and_written_exactly() {
    let max = largest_finite(&FloatFormat::of(24, 8)).unwrap();
    assert_eq!(max.binary32(), Some(f32::MAX));
    assert_eq!(FloatValue::of_binary32(f32::MAX), max);
    let least = least_positive(&FloatFormat::of(53, 11)).unwrap();
    assert_eq!(least.binary64(), Some(f64::from_bits(1)));
    assert_eq!(least.text(), canonical_float_text("4.9e-324").unwrap());
    for value in [0.1_f64, -2.5, -0.0, f64::INFINITY, f64::MIN_POSITIVE] {
        assert_eq!(FloatValue::of_binary64(value).binary64(), Some(value));
    }
    assert!(FloatValue::of_binary64(f64::NAN).is_nan());
}

#[test]
fn values_of_two_formats_compare_as_reals() {
    let generic = read_float_value("1.5p20x8").unwrap().unwrap();
    assert_eq!(
        generic.compare(&FloatValue::of_binary64(1.5)),
        Some(Ordering::Equal)
    );
    assert_eq!(
        generic.compare(&FloatValue::of_binary64(1.75)),
        Some(Ordering::Less)
    );
    let zero = read_float_value("0.0p20x8").unwrap().unwrap();
    assert_eq!(zero.negated().compare(&zero), Some(Ordering::Equal));
    assert_eq!(generic.negated().compare(&zero), Some(Ordering::Less));
    let infinity = read_float_value("-Infinityp20x8").unwrap().unwrap();
    assert_eq!(infinity.compare(&generic.negated()), Some(Ordering::Less));
    assert_eq!(FloatValue::nan(FloatFormat::of(20, 8)).compare(&zero), None);
    assert_eq!(generic.absolute(), generic);
    assert_eq!(generic.negated().absolute(), generic);
}

#[test]
fn the_nearest_integer_marks_ties() {
    let value = |token: &str| read_float_value(token).unwrap().unwrap();
    assert_eq!(
        value("2.5p20x8").nearest_integer(),
        Some((BigInt::from(2), true))
    );
    assert_eq!(
        value("-3.5p20x8").nearest_integer(),
        Some((BigInt::from(-4), true))
    );
    assert_eq!(
        value("2.75p20x8").nearest_integer(),
        Some((BigInt::from(3), false))
    );
    assert_eq!(value("Infinityp20x8").nearest_integer(), None);
}

#[test]
fn an_above_range_literal_names_no_value() {
    assert_eq!(read_float_value("1.0e400"), Ok(None));
    assert_eq!(read_float_value("4.0p2x2"), Ok(None));
}
