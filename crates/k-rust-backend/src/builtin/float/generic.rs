//! `+Float`, `-Float`, `*Float`, `/Float`, `minFloat` and `maxFloat` over two values of one
//! format, and `floorFloat`, `ceilFloat` and `truncFloat`, computed on the operands' exact values
//! ([`FloatValue`]) at any format whose fields are both at least 2.
//!
//! The sentences of these operations speak of a float or of two floats and name no format
//! (`domains.md`:1552-1559, 1570-1580), so each states its value at the data of every format
//! (kk:t141-float-thin-formats, ruling (3)), as at binary64: the exact result of two numbers,
//! rounded to the format where it is no datum of it. A format `pNxM` is represented like an IEEE
//! 754 format (`domains.md`:1478-1490), so the model is IEEE 754's operation: its exact result
//! rounded once (4.3, 5.4.1), by the one rounding of an exact rational into a format
//! ([`round_to_format`]: nearest, ties to even, subnormals, a nonzero value that underflows the
//! zero of its sign, an overflow the infinity of its sign), with IEEE 754's results at a NaN or an
//! infinite operand (6.1, 6.2, 7.2, 7.3) and its sign of an exact zero sum (6.3), which Rust's
//! binary32 and binary64 arithmetic computes too. Whether the exact result was rounded is
//! reported ([`Computed::exact`]): where it was, the caller reads
//! float-inexact-arithmetic-rounding, as at binary32 and binary64, and gives this rounded value
//! only under its reading `nearest-even`.
//!
//! Every operand is a value whose canonical text is within `MAX_FLOAT_CANONICAL_BITS`, so its
//! significand and quantum are, and the exact rationals built here are a few times that size at
//! most; [`round_to_format`] refuses a rounding whose arithmetic or result text is estimated
//! beyond the bound, and that refusal is returned, never another value.

use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, Zero};

use k_rust_domain::float::{FloatTextRefusal, FloatValue, Rounding, round_to_format};

use super::BinaryOperation;

/// The value of an operation and whether it is the exact result.
pub(super) struct Computed {
    pub(super) value: FloatValue,
    /// True where `value` is the operation's exact result: a NaN or infinite operand (no finite
    /// exact result is rounded), a zero divisor, `minFloat` and `maxFloat` (one operand), and an
    /// exact result that is a datum of the format, a zero included. False where the exact result
    /// is nonzero and no datum: rounded to another value, overflowed to an infinity, or
    /// underflowed to a zero.
    pub(super) exact: bool,
}

fn exact(value: FloatValue) -> Computed {
    Computed { value, exact: true }
}

/// `operation` over `left` and `right`, two values of one format. `Ok(None)` for `minFloat` and
/// `maxFloat` of the two zeros of the format: a zero whose sign the text does not state
/// (kk:t814-float-max-min-zero (4)), one datum of the two, which no computation names
/// (`super::min_max_one_format` reads that pair before any computation).
pub(super) fn arithmetic(
    operation: BinaryOperation,
    left: &FloatValue,
    right: &FloatValue,
) -> Result<Option<Computed>, FloatTextRefusal> {
    debug_assert_eq!(left.format, right.format, "operands of one format");
    if let BinaryOperation::Min | BinaryOperation::Max = operation {
        return Ok(extremum(operation, left, right).map(exact));
    }
    if left.is_nan() || right.is_nan() {
        return Ok(Some(exact(FloatValue::nan(left.format.clone()))));
    }
    Ok(Some(match operation {
        BinaryOperation::Add => sum(left, right)?,
        // x - y is x + (-y) (IEEE 754 5.4.1), its exact zero's sign included (6.3).
        BinaryOperation::Sub => sum(left, &right.negated())?,
        BinaryOperation::Mul => product(left, right)?,
        BinaryOperation::Div => quotient(left, right)?,
        BinaryOperation::Min | BinaryOperation::Max => unreachable!("handled above"),
    }))
}

/// The exact value of a finite `value` as a signed numerator over a positive denominator.
fn signed_ratio(value: &FloatValue) -> (BigInt, BigUint) {
    let (negative, numerator, denominator) = value.ratio().expect("a finite value");
    let sign = if negative { Sign::Minus } else { Sign::Plus };
    (BigInt::from_biguint(sign, numerator), denominator)
}

/// `left + right`, neither a NaN.
fn sum(left: &FloatValue, right: &FloatValue) -> Result<Computed, FloatTextRefusal> {
    let format = &left.format;
    match (left.is_infinite(), right.is_infinite()) {
        // inf + inf of one sign is that infinity; of two signs it is invalid, a NaN (7.2).
        (true, true) if left.negative == right.negative => return Ok(exact(left.clone())),
        (true, true) => return Ok(exact(FloatValue::nan(format.clone()))),
        (true, false) => return Ok(exact(left.clone())),
        (false, true) => return Ok(exact(right.clone())),
        (false, false) => {}
    }
    if left.is_zero() && right.is_zero() {
        // Two zeros: the negative zero where both are negative, else the positive one (6.3).
        return Ok(exact(FloatValue::zero(
            format.clone(),
            left.negative && right.negative,
        )));
    }
    let (left_numerator, left_denominator) = signed_ratio(left);
    let (right_numerator, right_denominator) = signed_ratio(right);
    let numerator = left_numerator * BigInt::from(right_denominator.clone())
        + right_numerator * BigInt::from(left_denominator.clone());
    if numerator.is_zero() {
        // An exact zero sum of two operands of opposite signs is +0 under roundTiesToEven (6.3).
        return Ok(exact(FloatValue::zero(format.clone(), false)));
    }
    rounded(format, numerator, left_denominator * right_denominator)
}

/// `left * right`, neither a NaN.
fn product(left: &FloatValue, right: &FloatValue) -> Result<Computed, FloatTextRefusal> {
    let format = &left.format;
    let negative = left.negative != right.negative;
    if left.is_infinite() || right.is_infinite() {
        // inf * 0 is invalid, a NaN (7.2); inf times a nonzero is the infinity of the sign (6.1).
        return Ok(exact(if left.is_zero() || right.is_zero() {
            FloatValue::nan(format.clone())
        } else {
            FloatValue::infinity(format.clone(), negative)
        }));
    }
    if left.is_zero() || right.is_zero() {
        return Ok(exact(FloatValue::zero(format.clone(), negative)));
    }
    let (left_numerator, left_denominator) = signed_ratio(left);
    let (right_numerator, right_denominator) = signed_ratio(right);
    rounded(
        format,
        left_numerator * right_numerator,
        left_denominator * right_denominator,
    )
}

/// `left / right`, neither a NaN.
fn quotient(left: &FloatValue, right: &FloatValue) -> Result<Computed, FloatTextRefusal> {
    let format = &left.format;
    let negative = left.negative != right.negative;
    let nan = || exact(FloatValue::nan(format.clone()));
    let infinity = || exact(FloatValue::infinity(format.clone(), negative));
    let zero = || exact(FloatValue::zero(format.clone(), negative));
    Ok(match (left.is_infinite(), right.is_infinite()) {
        // inf / inf is invalid (7.2); inf / finite the infinity, finite / inf the zero of the
        // quotient's sign (6.1).
        (true, true) => nan(),
        (true, false) => infinity(),
        (false, true) => zero(),
        // 0 / 0 is invalid (7.2); a nonzero by a zero the infinity of the sign (7.3).
        (false, false) if right.is_zero() && left.is_zero() => nan(),
        (false, false) if right.is_zero() => infinity(),
        (false, false) if left.is_zero() => zero(),
        (false, false) => {
            let (left_numerator, left_denominator) = signed_ratio(left);
            let (right_numerator, right_denominator) = signed_ratio(right);
            let (sign, divisor) = right_numerator.into_parts();
            let numerator = left_numerator * BigInt::from(right_denominator);
            let numerator = if sign == Sign::Minus {
                -numerator
            } else {
                numerator
            };
            return rounded(format, numerator, left_denominator * divisor);
        }
    })
}

/// The nonzero rational `numerator / denominator` rounded into `format`, and whether it is exact.
fn rounded(
    format: &k_rust_domain::float::FloatFormat,
    numerator: BigInt,
    denominator: BigUint,
) -> Result<Computed, FloatTextRefusal> {
    let (sign, magnitude) = numerator.into_parts();
    let negative = sign == Sign::Minus;
    let value = match round_to_format(negative, magnitude.clone(), denominator.clone(), format)? {
        Rounding::Value(value) => value,
        Rounding::Overflow { negative } => {
            return Ok(Computed {
                value: FloatValue::infinity(format.clone(), negative),
                exact: false,
            });
        }
    };
    // A zero is the rounding of a nonzero rational that underflowed: never exact.
    let exact = value
        .ratio()
        .is_some_and(|(_, value_numerator, value_denominator)| {
            value_numerator * &denominator == magnitude * value_denominator
        });
    Ok(Computed { value, exact })
}

/// `minFloat` or `maxFloat` (`operation`) of `left` and `right`: a NaN operand gives the other
/// operand, unequal values the lesser (greater), and equal ones the left operand, as at binary32
/// and binary64 (`super::minimum_f64`); `None` at the two zeros of the format.
fn extremum(
    operation: BinaryOperation,
    left: &FloatValue,
    right: &FloatValue,
) -> Option<FloatValue> {
    use std::cmp::Ordering;
    if left.is_nan() {
        return Some(right.clone());
    }
    if right.is_nan() {
        return Some(left.clone());
    }
    let order = left.compare(right).expect("neither is a NaN");
    let take_left = match (operation, order) {
        (_, Ordering::Equal) => {
            if left.is_zero() && left.negative != right.negative {
                return None;
            }
            true
        }
        (BinaryOperation::Min, order) => order == Ordering::Less,
        (_, order) => order == Ordering::Greater,
    };
    Some(if take_left { left } else { right }.clone())
}

/// The direction of an integral rounding: `floorFloat`, `ceilFloat` or `truncFloat`.
#[derive(Clone, Copy, Debug)]
pub(super) enum Integral {
    Floor,
    Ceil,
    Trunc,
}

/// What an integral rounding gives at a value of a format ([`integral`]).
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Integer {
    /// The value of the format the rounding gives.
    Value(FloatValue),
    /// The integer the sentence names lies past the format's finite range, with the sign
    /// `negative`: putting it into the format is kk:t537-rat2float-nearest's point `above-range`,
    /// which the caller reads.
    PastRange { negative: bool },
}

/// The integer `direction` gives at `value` (IEEE 754's roundToIntegral in that direction,
/// `docs/amendments.md`, AM-6), as a value of `value`'s format: a NaN, an infinity and a zero are
/// themselves, an integer is itself, and an integer result of value 0 is the zero of the
/// operand's sign.
///
/// The integer `n` the sentence names (domains.md:1583-1588) is put into the operand's format by
/// a second rounding where the format does not hold it (domains.md:1655-1658), the one
/// Rat2Float does at `n` (kk:t537-rat2float-nearest (4)). At a format whose fields are at least
/// 2 the range holds 1, and a float that is not an integer lies in a binade `[2^k, 2^(k+1))`
/// whose last place is below 1, so `k < P - 1` and every integer of magnitude at most `2^(k+1)`
/// has at most `P` bits: `n` fails to be a datum only past the range, at or above its overflow
/// threshold (t537 (4)). That is [`Integer::PastRange`] (`ceilFloat(3.5p11x2)` names 4, past
/// `p11x2`'s largest value 3.998046875), and `floorFloat` of a negative float the same with the
/// sign; `truncFloat`'s integer lies between 0 and the operand and never reaches it.
pub(super) fn integral(
    value: &FloatValue,
    direction: Integral,
) -> Result<Integer, FloatTextRefusal> {
    if value.is_nan() || value.is_infinite() || value.is_zero() {
        return Ok(Integer::Value(value.clone()));
    }
    let (negative, numerator, denominator) = value.ratio().expect("a finite value");
    if denominator.is_one() {
        return Ok(Integer::Value(value.clone()));
    }
    // The denominator is a power of two above 1 and the numerator odd: the value is no integer,
    // and its magnitude lies strictly between `whole` and `whole + 1`.
    let whole = numerator / denominator;
    let away = match direction {
        Integral::Floor => negative,
        Integral::Ceil => !negative,
        Integral::Trunc => false,
    };
    let magnitude = if away { whole + 1_u8 } else { whole };
    if magnitude.is_zero() {
        return Ok(Integer::Value(FloatValue::zero(
            value.format.clone(),
            negative,
        )));
    }
    Ok(
        match round_to_format(negative, magnitude.clone(), BigUint::one(), &value.format)? {
            Rounding::Value(result) => {
                // Within the range the integer is a datum (above), so the rounding is exact.
                debug_assert!(
                    result.ratio().is_some_and(|(_, numerator, denominator)| {
                        denominator.is_one() && numerator == magnitude
                    }),
                    "an integer within the range of {} is a datum of it",
                    value.format
                );
                Integer::Value(result)
            }
            Rounding::Overflow { negative } => Integer::PastRange { negative },
        },
    )
}
