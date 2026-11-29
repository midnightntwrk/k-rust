//! A `Float` value of any format whose fields are both at least 2, held exactly, and the one
//! rounding of an exact rational into such a format.
//!
//! A format `pNxM` is represented like an IEEE 754 format (the module documentation of
//! [`super`]): every finite value is `±significand * 2^quantum` with at most `N` significant bits
//! on the grid of its binade, subnormals below `2^emin`, two zeros, two infinities and one NaN.
//! Every finite value is a dyadic rational, so a value is held as its odd significand and its
//! quantum, and its canonical text is its exact decimal ([`FloatValue::text`]), the text the
//! literal reader writes for it. A literal is read through the reader's own plan
//! ([`read_float_value`]), and every conversion of an exact rational into a format, a literal's
//! decimal included, rounds through one function, `round_ratio` ([`round_to_format`]).

use std::cmp::Ordering;

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, ToPrimitive, Zero};

use super::{
    FloatTextRefusal, LOG2_5, Literal, MAX_FLOAT_CANONICAL_BITS, Named, Range, Rounded,
    binary_other, binary32_parts, binary64_parts, dyadic, exact_decimal, range_of, round_ratio,
    scale_ceil,
};
use crate::float::{FloatFormat, canonical_f32, canonical_f64, parse_f32, parse_f64};

/// The magnitude of a [`FloatValue`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FloatMagnitude {
    NaN,
    Infinity,
    Zero,
    /// `significand * 2^quantum`, `significand` odd.
    Finite {
        significand: BigUint,
        quantum: BigInt,
    },
}

/// A value of `format`: its sign and its magnitude. The NaN of a format is one value, held with
/// its sign clear.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FloatValue {
    pub format: FloatFormat,
    pub negative: bool,
    pub magnitude: FloatMagnitude,
}

/// The rounding of an exact rational into a format ([`round_to_format`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Rounding {
    /// The rounded value, a zero where the rational underflows.
    Value(FloatValue),
    /// The rational is above range: IEEE 754's overflow condition, its value rounded to the
    /// format's precision with an unbounded exponent exceeding the largest finite value. What
    /// that names is the caller's: a literal is the row `float-literal-above-range`'s, and a
    /// conversion IEEE 754's overflow to the infinity of the sign (`docs/amendments.md`, AM-4).
    Overflow { negative: bool },
}

fn refused() -> FloatTextRefusal {
    FloatTextRefusal::BeyondBound {
        estimate_bits: u64::MAX,
    }
}

/// The value the Float literal `token` names, in its format, whatever the format; `Ok(None)` for
/// a literal above range, which names no value (the row `float-literal-above-range`). Refused as
/// [`super::canonical_float_text`] refuses it: a text outside FLOAT-SYNTAX, a field of 0 or 1, a
/// text beyond [`MAX_FLOAT_CANONICAL_BITS`].
pub fn read_float_value(token: &str) -> Result<Option<FloatValue>, FloatTextRefusal> {
    let other = match Literal::parse(token)? {
        Literal::Binary32(body) => binary_other(body, 24, 8),
        Literal::Binary64(body) => binary_other(body, 53, 11),
        Literal::Other(other) => other,
    };
    let format = FloatFormat {
        precision: other.precision.clone(),
        exponent_bits: other.exponent_bits.clone(),
    };
    let negative = other.negative;
    let magnitude = match other.plan()?.named() {
        Named::NaN => return Ok(Some(FloatValue::nan(format))),
        Named::Infinity => FloatMagnitude::Infinity,
        Named::Zero => FloatMagnitude::Zero,
        Named::AboveRange => return Ok(None),
        Named::Decimal { digits, exponent } => {
            let (significand, quantum) = dyadic(digits.parse().expect("decimal digits"), &exponent)
                .expect("every value of a binary format is a dyadic rational");
            FloatMagnitude::Finite {
                significand,
                quantum,
            }
        }
    };
    Ok(Some(FloatValue {
        format,
        negative,
        magnitude,
    }))
}

/// The rational `±numerator / denominator` (`denominator` nonzero) rounded to nearest, ties to
/// even, in `format`, with subnormals, a nonzero value that underflows giving the zero of its
/// sign; [`Rounding::Overflow`] where it is above range. Refused at a format with a field of 1,
/// and where the exact arithmetic or the result's text is estimated beyond
/// [`MAX_FLOAT_CANONICAL_BITS`].
pub fn round_to_format(
    negative: bool,
    numerator: BigUint,
    denominator: BigUint,
    format: &FloatFormat,
) -> Result<Rounding, FloatTextRefusal> {
    if format.has_a_field_of_one() {
        return Err(FloatTextRefusal::UncomputedFormat);
    }
    if numerator.is_zero() {
        return Ok(Rounding::Value(FloatValue::zero(format.clone(), negative)));
    }
    let precision = format
        .precision
        .to_u64()
        .filter(|precision| *precision <= MAX_FLOAT_CANONICAL_BITS)
        .ok_or_else(refused)?;
    // `2^(e2_low) <= value < 2^(e2_low + 2)`.
    let e2_low = BigInt::from(numerator.bits()) - BigInt::from(denominator.bits()) - 1;
    let e2_high: BigInt = &e2_low + 2;
    let range = range_of(&format.precision, &format.exponent_bits, &e2_low, &e2_high);
    if let Range::Bounded { emax, emin } = &range {
        // Below `2^(emin - N)`, half the least subnormal: the zero of the sign.
        if e2_high <= emin - BigInt::from(precision) {
            return Ok(Rounding::Value(FloatValue::zero(format.clone(), negative)));
        }
        // At or above `2^(emax + 1)`, beyond the overflow boundary.
        if e2_low > *emax {
            return Ok(Rounding::Overflow { negative });
        }
    }
    // The quotient works on the operands shifted by at most `2N + |e2|` bits, and the result's
    // exact decimal has about `N + 2.33 * |quantum|` bits.
    let spread = BigInt::from(2 * precision) + e2_low.abs() + 2;
    let estimate = BigInt::from(numerator.bits().max(denominator.bits()))
        + &spread
        + scale_ceil(&spread, LOG2_5);
    if estimate > BigInt::from(MAX_FLOAT_CANONICAL_BITS) {
        return Err(FloatTextRefusal::BeyondBound {
            estimate_bits: estimate.to_u64().unwrap_or(u64::MAX),
        });
    }
    Ok(
        match round_ratio(numerator, denominator, precision, &range) {
            Rounded::Zero => Rounding::Value(FloatValue::zero(format.clone(), negative)),
            Rounded::AboveRange => Rounding::Overflow { negative },
            Rounded::Finite(significand, quantum) => Rounding::Value(FloatValue::finite(
                format.clone(),
                negative,
                significand,
                quantum,
            )),
        },
    )
}

/// The exponent fields of `format` as `(emax, emin)`, when `2^emax` is within the bound.
fn exponents(format: &FloatFormat) -> Result<(i64, i64), FloatTextRefusal> {
    if format.has_a_field_of_one() {
        return Err(FloatTextRefusal::UncomputedFormat);
    }
    let bits = format
        .exponent_bits
        .to_u64()
        .filter(|bits| *bits <= 21)
        .ok_or_else(refused)?;
    let emax = (1_i64 << (bits - 1)) - 1;
    Ok((emax, 1 - emax))
}

/// The largest finite value of `format`, `(2^N - 1) * 2^(emax - N + 1)`.
pub fn largest_finite(format: &FloatFormat) -> Result<FloatValue, FloatTextRefusal> {
    let (emax, _) = exponents(format)?;
    let precision = format
        .precision
        .to_i64()
        .filter(|precision| *precision as u64 <= MAX_FLOAT_CANONICAL_BITS)
        .ok_or_else(refused)?;
    let significand = (BigUint::one() << precision as u64) - 1_u8;
    Ok(FloatValue::finite(
        format.clone(),
        false,
        significand,
        BigInt::from(emax - precision + 1),
    ))
}

/// The least positive value of `format`, the least subnormal `2^(emin - N + 1)`.
pub fn least_positive(format: &FloatFormat) -> Result<FloatValue, FloatTextRefusal> {
    let (_, emin) = exponents(format)?;
    let precision = format
        .precision
        .to_i64()
        .filter(|precision| *precision as u64 <= MAX_FLOAT_CANONICAL_BITS)
        .ok_or_else(refused)?;
    let quantum = BigInt::from(emin - precision + 1);
    // Its exact decimal is `5^-quantum`.
    if scale_ceil(&-&quantum, LOG2_5) > BigInt::from(MAX_FLOAT_CANONICAL_BITS) {
        return Err(refused());
    }
    Ok(FloatValue::finite(
        format.clone(),
        false,
        BigUint::one(),
        quantum,
    ))
}

impl FloatValue {
    /// The NaN of `format`.
    pub fn nan(format: FloatFormat) -> Self {
        Self {
            format,
            negative: false,
            magnitude: FloatMagnitude::NaN,
        }
    }

    /// The zero of `format` of sign `negative`.
    pub fn zero(format: FloatFormat, negative: bool) -> Self {
        Self {
            format,
            negative,
            magnitude: FloatMagnitude::Zero,
        }
    }

    /// The infinity of `format` of sign `negative`.
    pub fn infinity(format: FloatFormat, negative: bool) -> Self {
        Self {
            format,
            negative,
            magnitude: FloatMagnitude::Infinity,
        }
    }

    /// `±significand * 2^quantum` of `format`, `significand` nonzero, normalised to an odd one.
    fn finite(format: FloatFormat, negative: bool, significand: BigUint, quantum: BigInt) -> Self {
        let zeros = significand.trailing_zeros().expect("a nonzero significand");
        Self {
            format,
            negative,
            magnitude: FloatMagnitude::Finite {
                significand: significand >> zeros,
                quantum: quantum + zeros,
            },
        }
    }

    fn of_parts(
        (nan, infinite, negative, significand, quantum): (bool, bool, bool, BigUint, i64),
        format: FloatFormat,
    ) -> Self {
        if nan {
            Self::nan(format)
        } else if infinite {
            Self::infinity(format, negative)
        } else if significand.is_zero() {
            Self::zero(format, negative)
        } else {
            Self::finite(format, negative, significand, BigInt::from(quantum))
        }
    }

    /// The binary64 value `value`, exactly.
    pub fn of_binary64(value: f64) -> Self {
        Self::of_parts(binary64_parts(value), FloatFormat::of(53, 11))
    }

    /// The binary32 value `value`, exactly.
    pub fn of_binary32(value: f32) -> Self {
        Self::of_parts(binary32_parts(value), FloatFormat::of(24, 8))
    }

    /// The exact decimal of this value without its suffix, `[-]De<Q>`, `[-]0e0`, `[-]Infinity`,
    /// `NaN`.
    fn decimal(&self) -> String {
        let sign = if self.negative { "-" } else { "" };
        match &self.magnitude {
            FloatMagnitude::NaN => "NaN".into(),
            FloatMagnitude::Infinity => format!("{sign}Infinity"),
            FloatMagnitude::Zero => format!("{sign}0e0"),
            FloatMagnitude::Finite {
                significand,
                quantum,
            } => {
                let (digits, exponent) = exact_decimal(significand.clone(), quantum.clone());
                format!("{sign}{digits}e{exponent}")
            }
        }
    }

    /// The binary64 value this is, when its format is binary64.
    pub fn binary64(&self) -> Option<f64> {
        self.format
            .is_binary64()
            .then(|| parse_f64(&self.decimal()).expect("a binary64 value's exact decimal"))
    }

    /// The binary32 value this is, when its format is binary32.
    pub fn binary32(&self) -> Option<f32> {
        self.format
            .is_binary32()
            .then(|| parse_f32(&self.decimal()).expect("a binary32 value's exact decimal"))
    }

    /// The canonical text of this value (`super::canonical_float_text`): the literal reader's
    /// text of it, which reads back as it.
    pub fn text(&self) -> String {
        if let Some(value) = self.binary32() {
            return canonical_f32(value);
        }
        if let Some(value) = self.binary64() {
            return canonical_f64(value);
        }
        format!(
            "{}p{}x{}",
            self.decimal(),
            self.format.precision,
            self.format.exponent_bits
        )
    }

    pub fn is_nan(&self) -> bool {
        self.magnitude == FloatMagnitude::NaN
    }

    pub fn is_infinite(&self) -> bool {
        self.magnitude == FloatMagnitude::Infinity
    }

    pub fn is_zero(&self) -> bool {
        self.magnitude == FloatMagnitude::Zero
    }

    /// This value with its sign flipped; the NaN of the format for a NaN.
    pub fn negated(&self) -> Self {
        Self {
            negative: !self.negative && !self.is_nan(),
            ..self.clone()
        }
    }

    /// This value with its sign clear.
    pub fn absolute(&self) -> Self {
        Self {
            negative: false,
            ..self.clone()
        }
    }

    /// The order of the magnitudes of two values that are no NaN.
    fn magnitude_cmp(&self, other: &Self) -> Ordering {
        use FloatMagnitude::{Finite, Infinity, NaN, Zero};
        let rank = |magnitude: &FloatMagnitude| match magnitude {
            Zero => 0,
            Finite { .. } => 1,
            Infinity => 2,
            NaN => unreachable!("no NaN is ordered"),
        };
        match (&self.magnitude, &other.magnitude) {
            (
                Finite {
                    significand: left,
                    quantum: left_quantum,
                },
                Finite {
                    significand: right,
                    quantum: right_quantum,
                },
            ) => {
                let top = |significand: &BigUint, quantum: &BigInt| {
                    quantum + BigInt::from(significand.bits())
                };
                match top(left, left_quantum).cmp(&top(right, right_quantum)) {
                    Ordering::Equal => {}
                    order => return order,
                }
                // One binade: the quanta differ by less than the significands' bits.
                let shift = (left_quantum - right_quantum)
                    .to_i64()
                    .expect("within one binade");
                if shift >= 0 {
                    (left << shift as u64).cmp(right)
                } else {
                    left.cmp(&(right << (-shift) as u64))
                }
            }
            (left, right) => rank(left).cmp(&rank(right)),
        }
    }

    /// The order of the values as real numbers, the infinities at the ends (IEEE 754 5.11): the
    /// two zeros are equal, and a NaN is unordered (`None`). The formats need not agree.
    pub fn compare(&self, other: &Self) -> Option<Ordering> {
        if self.is_nan() || other.is_nan() {
            return None;
        }
        if self.is_zero() && other.is_zero() {
            return Some(Ordering::Equal);
        }
        let negative = |value: &Self| value.negative && !value.is_zero();
        Some(match (negative(self), negative(other)) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => self.magnitude_cmp(other),
            (true, true) => other.magnitude_cmp(self),
        })
    }

    /// The exact value as `(negative, numerator, denominator)`, for a finite value.
    pub fn ratio(&self) -> Option<(bool, BigUint, BigUint)> {
        match &self.magnitude {
            FloatMagnitude::Zero => Some((self.negative, BigUint::zero(), BigUint::one())),
            FloatMagnitude::Finite {
                significand,
                quantum,
            } => {
                let shift = quantum.magnitude().to_u64().expect("within the bound");
                Some(if quantum.is_negative() {
                    (self.negative, significand.clone(), BigUint::one() << shift)
                } else {
                    (self.negative, significand << shift, BigUint::one())
                })
            }
            FloatMagnitude::NaN | FloatMagnitude::Infinity => None,
        }
    }

    /// The integer nearest this finite value, ties to even, and whether the value is a tie,
    /// exactly halfway between two integers; `None` for a NaN and an infinity.
    pub fn nearest_integer(&self) -> Option<(BigInt, bool)> {
        let (negative, numerator, denominator) = self.ratio()?;
        let (floor, remainder) = (&numerator / &denominator, &numerator % &denominator);
        let twice = remainder << 1_u8;
        let tie = twice == denominator;
        let up = twice > denominator || (tie && floor.bit(0));
        let magnitude = BigInt::from(floor + u8::from(up));
        Some((if negative { -magnitude } else { magnitude }, tie))
    }
}

#[cfg(test)]
mod tests;
