//! `expFloat`, `sinFloat`, `cosFloat`, `atanFloat`, `atan2Float`, `logFloat`, `tanFloat`,
//! `asinFloat` and `acosFloat` correctly rounded: the datum of a format nearest the real value,
//! ties to even, subnormals included, an overflow giving the infinity and an underflow the zero
//! of the value's sign.
//!
//! The real value at a finite nonzero operand (at `atan2Float`, at a positive ordinate; at
//! `logFloat`, `asinFloat` and `acosFloat`, in the function's domain where the value is not 0,
//! and at `acosFloat` at a zero too) is irrational (kk:t725-float-exp-sin-cos-atan,
//! kk:t824-float-log-tan-asin-acos-operands (2)), so no datum is it, and it is no midpoint
//! between two data either: the datum nearest it is decided by an enclosure narrow enough. The
//! operands where the value is 0 or where the function has none are not computed here. Each
//! function is evaluated as an
//! enclosure `[low, high]` of dyadic rationals that provably holds the real value, by argument
//! reduction and truncated series whose every truncation is bounded explicitly; both ends are
//! rounded into the format by [`round_to_format`], the one rounding every exact rational of the
//! crate goes through. Rounding to nearest is monotone, so where both ends round to one datum
//! every real of the enclosure does, the real value among them, and that datum is the result.
//! Where they differ the working precision is doubled and the enclosure recomputed (Ziv's
//! strategy), up to a ceiling ([`MAX_WORKING_BITS`], [`MAX_REDUCTION_BITS`]); past it, or where
//! the rounding refuses the result's size, no datum is given.
//!
//! The arithmetic is exact big-integer arithmetic only, with no floating-point step: every
//! value is `mantissa * 2^exponent`, every truncation is a floor or a ceiling whose direction
//! keeps the enclosure, and every series carries a bound on its truncation and tail error in
//! units of its fixed-point scale.

use std::cmp::Ordering;

use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::float::{
    FloatFormat, FloatMagnitude, FloatValue, MAX_FLOAT_CANONICAL_BITS, Rounding, round_to_format,
};

#[cfg(test)]
mod tests;

#[cfg(all(test, feature = "mpfr-oracle"))]
mod mpfr_oracle;

/// The ceiling on the working precision, in bits: an enclosure is refined at most until its
/// series are evaluated to this many bits. A correctly rounded result of precision `N` needs
/// about `2N` plus a few dozen bits at the hardest operands of the binary formats; the ceiling
/// bounds the work at a format of very large precision, where no datum is given.
pub const MAX_WORKING_BITS: u64 = 1 << 14;

/// The ceiling on the bits of pi an argument reduction of `sinFloat` and `cosFloat` reads: about
/// the working precision plus the binary exponent of the operand. Past it (an operand of a
/// format with a very wide exponent range), no datum is given.
pub const MAX_REDUCTION_BITS: u64 = 1 << 16;

/// The functions of FLOAT this module rounds correctly.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Transcendental {
    /// `expFloat`: e^x.
    Exp,
    /// `sinFloat`: sin x, x in radians.
    Sin,
    /// `cosFloat`: cos x, x in radians.
    Cos,
    /// `atanFloat`: arctan x, in `(-pi/2, pi/2)`.
    Atan,
    /// `atan2Float`'s angle of a point, of the operands `[ordinate, abscissa]` (which operand of
    /// the hook is which is the caller's, row atan2-argument-order).
    Angle,
    /// `logFloat`: ln x, at `x > 0` other than 1.
    Log,
    /// `tanFloat`: tan x, x in radians (no datum is a pole, t824 (2)).
    Tan,
    /// `asinFloat`: arcsin x, in `[-pi/2, pi/2]`, at `0 < |x| <= 1`.
    Asin,
    /// `acosFloat`: arccos x, in `(0, pi]`, at `-1 <= x < 1` (either zero included).
    Acos,
}

/// The one entry point: the datum of the operands' format nearest the real value `function`
/// names at `operands` (one operand, or `[ordinate, abscissa]` for [`Transcendental::Angle`]),
/// as [`correctly_rounded`] and [`angle_correctly_rounded`] say; `None` at another number of
/// operands, at the operands those leave out, and past the ceiling.
pub fn nearest_datum(function: Transcendental, operands: &[FloatValue]) -> Option<FloatValue> {
    match (function, operands) {
        (Transcendental::Angle, [ordinate, abscissa]) => {
            angle_correctly_rounded(ordinate, abscissa)
        }
        (Transcendental::Angle, _) => None,
        (_, [operand]) => correctly_rounded(function, operand),
        _ => None,
    }
}

/// The datum of `operand`'s format nearest `function` at `operand`, a finite nonzero value of a
/// format whose fields are at least 2 (for [`Transcendental::Acos`], a zero of such a format
/// too), in the function's domain where its value is not 0: `x > 0` other than 1 for
/// [`Transcendental::Log`], `|x| <= 1` for [`Transcendental::Asin`], `-1 <= x < 1` for
/// [`Transcendental::Acos`]. `None` at any other operand, at [`Transcendental::Angle`], and
/// where the evaluation passes its ceiling or the result's text its bound.
pub fn correctly_rounded(function: Transcendental, operand: &FloatValue) -> Option<FloatValue> {
    correctly_rounded_counting(function, operand).0
}

/// The datum of the operands' format nearest the angle of the point `(abscissa, ordinate)`:
/// `arctan(ordinate / abscissa)` at a positive abscissa and pi/2 at a zero one, at a positive
/// finite `ordinate` and a finite `abscissa` not negative, both of one format whose fields are
/// at least 2. Which operand of `atan2Float` is the ordinate is the caller's (row
/// atan2-argument-order). `None` at any other operands, and past the ceiling.
pub fn angle_correctly_rounded(ordinate: &FloatValue, abscissa: &FloatValue) -> Option<FloatValue> {
    angle_correctly_rounded_counting(ordinate, abscissa).0
}

/// [`correctly_rounded`], with the number of enclosures computed.
pub(crate) fn correctly_rounded_counting(
    function: Transcendental,
    operand: &FloatValue,
) -> (Option<FloatValue>, u32) {
    if function == Transcendental::Angle {
        return (None, 0);
    }
    let x = match finite_nonzero(operand) {
        Some(x) => x,
        // arccos 0 = pi/2, irrational; at the format's other operands as at a nonzero one.
        None if function == Transcendental::Acos
            && matches!(operand.magnitude, FloatMagnitude::Zero)
            && read_format(&operand.format) =>
        {
            Dyadic::zero()
        }
        None => return (None, 0),
    };
    if !irrational_in_domain(function, &x) {
        return (None, 0);
    }
    let format = &operand.format;
    if function == Transcendental::Exp
        && let Some(saturated) = exp_out_of_range(&x, format)
    {
        return (saturated, 0);
    }
    ziv(format, |bits| match function {
        Transcendental::Exp => exp_enclosure(&x, bits),
        Transcendental::Sin => sin_cos_enclosure(&x, bits, true),
        Transcendental::Cos => sin_cos_enclosure(&x, bits, false),
        Transcendental::Atan => {
            let magnitude = atan_enclosure(&x.abs(), bits);
            Some(if x.negative() {
                magnitude.negated()
            } else {
                magnitude
            })
        }
        Transcendental::Log => Some(log_enclosure(&x, bits)),
        Transcendental::Tan => tan_enclosure(&x, bits),
        Transcendental::Asin => Some(asin_enclosure(&x, bits)),
        Transcendental::Acos => Some(acos_enclosure(&x, bits)),
        Transcendental::Angle => None,
    })
}

/// [`angle_correctly_rounded`], with the number of enclosures computed.
pub(crate) fn angle_correctly_rounded_counting(
    ordinate: &FloatValue,
    abscissa: &FloatValue,
) -> (Option<FloatValue>, u32) {
    if ordinate.format != abscissa.format || ordinate.negative || abscissa.negative {
        return (None, 0);
    }
    let Some(y) = finite_nonzero(ordinate) else {
        return (None, 0);
    };
    let x = match &abscissa.magnitude {
        FloatMagnitude::Zero => None,
        _ => match finite_nonzero(abscissa) {
            Some(x) => Some(x),
            None => return (None, 0),
        },
    };
    ziv(&ordinate.format, |bits| {
        Some(match &x {
            None => pi_enclosure(bits + GUARD).scaled(-1),
            Some(x) => {
                let low = Dyadic::quotient(&y, x, bits + GUARD, false);
                let high = Dyadic::quotient(&y, x, bits + GUARD, true);
                Interval {
                    low: atan_enclosure(&low, bits).low,
                    high: atan_enclosure(&high, bits).high,
                }
            }
        })
    })
}

/// Bits kept beyond the working precision by every intermediate rounding of an enclosure.
const GUARD: u64 = 16;

/// Whether this evaluator reads values of `format`: both fields at least 2 and a precision
/// within [`MAX_WORKING_BITS`].
fn read_format(format: &FloatFormat) -> bool {
    !format.has_a_field_of_one() && format.precision <= BigUint::from(MAX_WORKING_BITS)
}

/// Whether `function` has a real value at `x` and that value is not 0: then it is irrational at
/// a value of every binary format (t824 (2) at binary64, whose argument holds at every rational
/// `x`). `logFloat` at `x > 0` other than 1; `asinFloat` at `|x| <= 1` (`x` is not 0 here);
/// `acosFloat` at `-1 <= x < 1`; the others everywhere.
fn irrational_in_domain(function: Transcendental, x: &Dyadic) -> bool {
    let one = Dyadic::integer(1);
    match function {
        Transcendental::Log => !x.negative() && !x.is_zero() && x.compare(&one) != Ordering::Equal,
        Transcendental::Asin => x.abs().compare(&one) != Ordering::Greater,
        Transcendental::Acos => {
            x.compare(&one) == Ordering::Less && x.compare(&one.negated()) != Ordering::Less
        }
        _ => true,
    }
}

/// The finite nonzero value of `value` as a dyadic, `None` at a zero, an infinity, a NaN, a
/// format with a field of 1, and a precision past [`MAX_WORKING_BITS`].
fn finite_nonzero(value: &FloatValue) -> Option<Dyadic> {
    if !read_format(&value.format) {
        return None;
    }
    let FloatMagnitude::Finite {
        significand,
        quantum,
    } = &value.magnitude
    else {
        return None;
    };
    let mantissa = BigInt::from_biguint(
        if value.negative {
            Sign::Minus
        } else {
            Sign::Plus
        },
        significand.clone(),
    );
    Some(Dyadic::new(mantissa, quantum.to_i64()?))
}

/// Refines `enclosure` until both its ends round to one datum of `format`: that datum, and the
/// number of enclosures computed. `None` where the enclosure is not computed, the rounding
/// refuses, or the precision passes [`MAX_WORKING_BITS`] with the ends still apart.
fn ziv(
    format: &FloatFormat,
    enclosure: impl Fn(u64) -> Option<Interval>,
) -> (Option<FloatValue>, u32) {
    let Some(precision) = format.precision.to_u64() else {
        return (None, 0);
    };
    let mut bits = precision + 32;
    let mut count = 0;
    loop {
        count += 1;
        let Some(interval) = enclosure(bits) else {
            return (None, count);
        };
        let (Some(low), Some(high)) = (
            rounded(&interval.low, format),
            rounded(&interval.high, format),
        ) else {
            return (None, count);
        };
        if low == high {
            return (Some(low), count);
        }
        if bits >= MAX_WORKING_BITS {
            return (None, count);
        }
        bits = (bits * 2).min(MAX_WORKING_BITS);
    }
}

/// `value` rounded to nearest, ties to even, in `format`, an overflow giving the infinity of its
/// sign; `None` where the rounding refuses.
fn rounded(value: &Dyadic, format: &FloatFormat) -> Option<FloatValue> {
    if value.is_zero() {
        return Some(FloatValue::zero(format.clone(), false));
    }
    let negative = value.negative();
    // Decided by the range without building the rational: below `2^(emin - N)`, half the least
    // subnormal, the zero of the sign; at or above `2^(emax + 1)`, an overflow. Elsewhere a
    // value whose binary exponent is past the text bound has a text past it too.
    let precision = format.precision.to_i64()?;
    if let Some(bits) = format.exponent_bits.to_u64().filter(|bits| *bits <= 62) {
        let emax = (1_i64 << (bits - 1)) - 1;
        let emin = 1 - emax;
        if value.top() <= emin - precision {
            return Some(FloatValue::zero(format.clone(), negative));
        }
        if value.top() - 1 > emax {
            return Some(FloatValue::infinity(format.clone(), negative));
        }
    }
    let bound = 2 * MAX_FLOAT_CANONICAL_BITS as i64 + precision;
    if value.top().abs() > bound || value.exponent.abs() > 2 * bound {
        return None;
    }
    let magnitude = value.mantissa.magnitude().clone();
    let (numerator, denominator) = if value.exponent >= 0 {
        (magnitude << value.exponent as u64, BigUint::one())
    } else {
        (magnitude, BigUint::one() << value.exponent.unsigned_abs())
    };
    Some(
        match round_to_format(negative, numerator, denominator, format).ok()? {
            Rounding::Value(value) => value,
            Rounding::Overflow { negative } => FloatValue::infinity(format.clone(), negative),
        },
    )
}

/// The result of `expFloat` at `x` where it is decided by the format's range alone: the
/// positive infinity at `x >= emax + 1`, where `e^x > 2^(emax + 1)` is past the largest finite
/// value, and the positive zero at `x <= emin - N - 2`, where `e^x < 2^(emin - N - 2)` is below
/// half the least subnormal `2^(emin - N + 1)`. `Some(None)` at a format whose exponent field is
/// past 62 bits, which this evaluator does not reduce at; `None` between the bounds.
fn exp_out_of_range(x: &Dyadic, format: &FloatFormat) -> Option<Option<FloatValue>> {
    let Some(exponent_bits) = format.exponent_bits.to_u64().filter(|bits| *bits <= 62) else {
        return Some(None);
    };
    let precision = format.precision.to_i64()?;
    let emax = (1_i64 << (exponent_bits - 1)) - 1;
    let emin = 1 - emax;
    if x.compare(&Dyadic::integer(emax + 1)) != Ordering::Less {
        return Some(Some(FloatValue::infinity(format.clone(), false)));
    }
    if x.compare(&Dyadic::integer(emin - precision - 2)) != Ordering::Greater {
        return Some(Some(FloatValue::zero(format.clone(), false)));
    }
    None
}

/// An enclosure of `e^x`, `x` between the bounds of [`exp_out_of_range`] (so `|x| < 2^63`):
/// `x = k ln 2 + r` with `k` the integer nearest `x / ln 2` and `|r| <= ln 2 / 2` (plus a
/// rounding of the estimate), `e^x = 2^k e^r`, and `e^r` by its Taylor series. `e^r` increases
/// with `r`, so the enclosure of `r` gives one of `e^r` from its two ends.
fn exp_enclosure(x: &Dyadic, bits: u64) -> Option<Interval> {
    // `|x| < 2^63`, so `|k| < 2^64`, and `k ln 2` within about `2^-(bits + GUARD)` of its value
    // needs ln 2 to the bits of `k` more.
    let top = u64::try_from(x.top().max(0)).ok()?;
    let ln2 = ln2_enclosure(bits + GUARD + top + 8);
    let k = nearest_multiple(&x.abs(), &ln2.low);
    let k = if x.negative() { -k } else { k };
    let r = Interval::point(x.clone()).subtract(&ln2.times_integer(&k), bits + GUARD);
    let low = exp_point(&r.low, bits).low;
    let high = exp_point(&r.high, bits).high;
    let shift = k.to_i64()?;
    Some(Interval { low, high }.scaled(shift))
}

/// An enclosure of `e^t` at the dyadic `t`, `|t| <= 0.4`, at the fixed-point scale `2^-bits`.
fn exp_point(t: &Dyadic, bits: u64) -> Interval {
    let scale = bits + GUARD;
    let (sum, error) = exp_series(&t.fixed(scale, false), scale);
    Interval::of_fixed(sum, error, scale)
}

/// An enclosure of `sin x` (`sine`) or `cos x` at a finite nonzero `x`. `|x|` is reduced by
/// multiples of pi/2: `|x| = k pi/2 + r`, `k` the integer nearest `2|x|/pi` and `|r| <= pi/4`
/// (plus a rounding of the estimate), pi read to `bits` plus the binary exponent of `|x|` bits,
/// so that `k pi/2` is known within about `2^-bits`. Then `sin |x|` and `cos |x|` are `sin r`,
/// `cos r`, `-sin r` or `-cos r` as `k mod 4` says; `sin` is odd and `cos` even. `None` where the
/// reduction would read more than [`MAX_REDUCTION_BITS`] bits of pi.
fn sin_cos_enclosure(x: &Dyadic, bits: u64, sine: bool) -> Option<Interval> {
    let magnitude = x.abs();
    let (quadrant, r) = if magnitude.compare(&Dyadic::new(BigInt::from(3), -2)) == Ordering::Less {
        (0_u8, Interval::point(magnitude))
    } else {
        let top = u64::try_from(magnitude.top().max(0)).ok()?;
        let pi_bits = bits + GUARD + top + 8;
        if pi_bits > MAX_REDUCTION_BITS {
            return None;
        }
        let half_pi = pi_enclosure(pi_bits).scaled(-1);
        let k = nearest_multiple(&magnitude, &half_pi.low);
        let quadrant = (&k % 4_u8).to_u8()?;
        let r = Interval::point(magnitude).subtract(&half_pi.times_integer(&k), pi_bits);
        (quadrant, r.rounded(bits + GUARD))
    };
    let sin_r = || Interval {
        low: sin_point(&r.low, bits).low,
        high: sin_point(&r.high, bits).high,
    };
    let cos_r = || {
        // cos decreases in |r| on [0, pi/2].
        let ends = [r.low.abs(), r.high.abs()];
        let largest = if ends[0].compare(&ends[1]) == Ordering::Less {
            &ends[1]
        } else {
            &ends[0]
        };
        let least = if r.low.negative() && !r.high.negative() && !r.high.is_zero() {
            Dyadic::zero()
        } else if ends[0].compare(&ends[1]) == Ordering::Less {
            ends[0].clone()
        } else {
            ends[1].clone()
        };
        Interval {
            low: cos_point(largest, bits).low,
            high: cos_point(&least, bits).high,
        }
    };
    let magnitude_value = match (sine, quadrant) {
        (true, 0) | (false, 3) => sin_r(),
        (true, 1) | (false, 0) => cos_r(),
        (true, 2) | (false, 1) => sin_r().negated(),
        _ => cos_r().negated(),
    };
    Some(if sine && x.negative() {
        magnitude_value.negated()
    } else {
        magnitude_value
    })
}

/// An enclosure of `sin t` at the dyadic `t`, `|t| <= 0.8`: `t h(t^2)`, `h(s)` the series
/// `sum (-1)^k s^k / (2k+1)!`.
fn sin_point(t: &Dyadic, bits: u64) -> Interval {
    if t.negative() {
        return sin_point(&t.abs(), bits).negated();
    }
    let scale = bits + GUARD;
    let square = t.multiply(t).fixed(scale, false);
    let (sum, error) = alternating_series(&square, scale, |k| (2 * k) * (2 * k + 1));
    Interval::of_fixed(sum, error, scale).times_nonnegative(t, scale)
}

/// An enclosure of `cos t` at the dyadic `t`, `|t| <= 0.8`: the series
/// `sum (-1)^k t^(2k) / (2k)!`.
fn cos_point(t: &Dyadic, bits: u64) -> Interval {
    let scale = bits + GUARD;
    let square = t.multiply(t).fixed(scale, false);
    let (sum, error) = alternating_series(&square, scale, |k| (2 * k - 1) * (2 * k));
    Interval::of_fixed(sum, error, scale)
}

/// An enclosure of `arctan t` at a dyadic `t >= 0`. Above 1, `pi/2 - arctan(1/t)`; in
/// `(1/2, 1]`, `arctan(1/2) + arctan(u)` with `u = (2t - 1) / (2 + t)` in `(0, 1/5]`; at most
/// 1/2, the series ([`small_atan`]). `arctan` and `t -> u` increase, so an enclosure of `1/t` or
/// of `u` gives one of the arctangent from its two ends.
fn atan_enclosure(t: &Dyadic, bits: u64) -> Interval {
    let one = Dyadic::integer(1);
    let precision = bits + GUARD;
    if t.compare(&one) == Ordering::Greater {
        let inverse_low = Dyadic::quotient(&one, t, precision, false);
        let inverse_high = Dyadic::quotient(&one, t, precision, true);
        let inverse = Interval {
            low: atan_enclosure(&inverse_low, bits).low,
            high: atan_enclosure(&inverse_high, bits).high,
        };
        return pi_enclosure(precision)
            .scaled(-1)
            .subtract(&inverse, precision);
    }
    let twice = t.scaled(1);
    if twice.compare(&one) == Ordering::Greater {
        // Exact: `t` is near 1, so neither sum aligns far.
        let numerator = twice.exact_sum(&Dyadic::integer(-1));
        let denominator = t.exact_sum(&Dyadic::integer(2));
        let u_low = Dyadic::quotient(&numerator, &denominator, precision, false);
        let u_high = Dyadic::quotient(&numerator, &denominator, precision, true);
        let half = small_atan(&Dyadic::new(BigInt::one(), -1), bits);
        let rest = Interval {
            low: small_atan(&u_low, bits).low,
            high: small_atan(&u_high, bits).high,
        };
        return half.add(&rest, precision);
    }
    small_atan(t, bits)
}

/// An enclosure of `arctan t` at a dyadic `0 <= t <= 1/2`: `t g(t^2)`, `g(s)` the series
/// `sum (-1)^k s^k / (2k+1)`, so that a small `t` keeps its relative precision.
fn small_atan(t: &Dyadic, bits: u64) -> Interval {
    let scale = bits + GUARD;
    let square = t.multiply(t).fixed(scale, false);
    let (sum, error) = odd_reciprocal_series(&square, scale);
    Interval::of_fixed(sum, error, scale).times_nonnegative(t, scale)
}

/// An enclosure of `ln x` at a dyadic `x > 0`. `x = 2^k m` exactly, `m` in `[3/4, 3/2)`, so
/// `ln x = k ln 2 + ln m` and `ln m = 2 artanh(u)`, `u = (m - 1)/(m + 1)` in `[-1/7, 1/5)`.
/// `u` increases with `m` and `artanh` with `u`, so an enclosure of `u` gives one of `ln m` from
/// its two ends. Near 1, `k` is 0 and `ln m` keeps the relative precision of `u`; elsewhere
/// `|ln x| > ln(4/3)`, and ln 2 is read to the bits of `k` more, so `k ln 2` is known within about
/// `2^-(bits + GUARD)`.
fn log_enclosure(x: &Dyadic, bits: u64) -> Interval {
    let precision = bits + GUARD;
    // `2^(top - 1) <= x < 2^top`.
    let mut k = x.top() - 1;
    let mut m = x.scaled(-k);
    if m.compare(&Dyadic::new(BigInt::from(3), -1)) != Ordering::Less {
        k += 1;
        m = m.scaled(-1);
    }
    // Exact: `m` is in `[3/4, 3/2)`, so neither sum aligns far.
    let one = Dyadic::integer(1);
    let numerator = m.exact_sum(&one.negated());
    let denominator = m.exact_sum(&one);
    let u_low = Dyadic::quotient(&numerator, &denominator, precision, false);
    let u_high = Dyadic::quotient(&numerator, &denominator, precision, true);
    let of_m = Interval {
        low: artanh_point(&u_low, bits).low,
        high: artanh_point(&u_high, bits).high,
    }
    .scaled(1);
    if k == 0 {
        return of_m;
    }
    let width = u64::from(u64::BITS - k.unsigned_abs().leading_zeros());
    ln2_enclosure(precision + width + 8)
        .times_integer(&BigInt::from(k))
        .add(&of_m, precision)
}

/// An enclosure of `artanh t` at a dyadic `|t| <= 1/4`: `t h(t^2)`, `h(s)` the series
/// `sum s^k / (2k+1)`, so that a small `t` keeps its relative precision; `artanh` is odd.
fn artanh_point(t: &Dyadic, bits: u64) -> Interval {
    if t.negative() {
        return artanh_point(&t.abs(), bits).negated();
    }
    let scale = bits + GUARD;
    let square = t.multiply(t).fixed(scale, false);
    let (sum, error) = odd_reciprocal_sum(&square, scale);
    Interval::of_fixed(sum, error, scale).times_nonnegative(t, scale)
}

/// An enclosure of `tan x` at a finite nonzero `x`: `sin x / cos x`, from the enclosures of
/// [`sin_cos_enclosure`]. No datum is a pole of the tangent (t824 (2)), so `cos x` is not 0 and
/// an enclosure of it narrow enough excludes 0; until one does, the precision of the two is
/// doubled, up to [`MAX_WORKING_BITS`], past which `None`. Then, `cos x` of one sign (taken
/// positive, negating both where it is negative), the quotient's least value has the lower end
/// of `sin x` over the upper end of `cos x` where that end is not negative and over the lower
/// end where it is, and its greatest value the converse.
fn tan_enclosure(x: &Dyadic, bits: u64) -> Option<Interval> {
    let precision = bits + GUARD;
    let mut working = bits;
    loop {
        let cosine = sin_cos_enclosure(x, working, false)?;
        if cosine.low.mantissa.is_positive() || cosine.high.negative() {
            let sine = sin_cos_enclosure(x, working, true)?;
            let (sine, cosine) = if cosine.high.negative() {
                (sine.negated(), cosine.negated())
            } else {
                (sine, cosine)
            };
            let low_divisor = if sine.low.negative() {
                &cosine.low
            } else {
                &cosine.high
            };
            let high_divisor = if sine.high.negative() {
                &cosine.high
            } else {
                &cosine.low
            };
            return Some(Interval {
                low: Dyadic::quotient(&sine.low, low_divisor, precision, false),
                high: Dyadic::quotient(&sine.high, high_divisor, precision, true),
            });
        }
        if working >= MAX_WORKING_BITS {
            return None;
        }
        working = (working * 2).min(MAX_WORKING_BITS);
    }
}

/// An enclosure of `arcsin x` at a dyadic `0 < |x| <= 1`: `±pi/2` at `±1`, and elsewhere
/// `arctan(|x| / sqrt(1 - x^2))` of the sign of `x` (the angle whose sine is `|x|` and cosine
/// `sqrt(1 - x^2)`, in `(0, pi/2)`). `arctan` increases, so the quotient's bounds below and above,
/// from the bounds of the root ([`complement_root`]) above and below, give the enclosure from
/// their two ends.
fn asin_enclosure(x: &Dyadic, bits: u64) -> Interval {
    let precision = bits + GUARD;
    let magnitude = x.abs();
    let value = if magnitude.compare(&Dyadic::integer(1)) == Ordering::Equal {
        pi_enclosure(precision).scaled(-1)
    } else {
        let root = complement_root(&magnitude, precision);
        let low = Dyadic::quotient(&magnitude, &root.high, precision, false);
        let high = Dyadic::quotient(&magnitude, &root.low, precision, true);
        Interval {
            low: atan_enclosure(&low, bits).low,
            high: atan_enclosure(&high, bits).high,
        }
    };
    if x.negative() { value.negated() } else { value }
}

/// An enclosure of `arccos x` at a dyadic `-1 <= x < 1`: pi/2 at 0; at `0 < x < 1`,
/// `arctan(sqrt(1 - x^2) / x)` (the angle whose cosine is `x` and sine `sqrt(1 - x^2)`, in
/// `(0, pi/2)`), which keeps its relative precision near 1, where it is small; at a negative `x`,
/// `pi - arccos |x|`, at least pi/2, with `arccos 1 = 0`.
fn acos_enclosure(x: &Dyadic, bits: u64) -> Interval {
    let precision = bits + GUARD;
    if x.is_zero() {
        return pi_enclosure(precision).scaled(-1);
    }
    let magnitude = x.abs();
    let of_magnitude = if magnitude.compare(&Dyadic::integer(1)) == Ordering::Equal {
        Interval::point(Dyadic::zero())
    } else {
        let root = complement_root(&magnitude, precision);
        let low = Dyadic::quotient(&root.low, &magnitude, precision, false);
        let high = Dyadic::quotient(&root.high, &magnitude, precision, true);
        Interval {
            low: atan_enclosure(&low, bits).low,
            high: atan_enclosure(&high, bits).high,
        }
    };
    if x.negative() {
        pi_enclosure(precision).subtract(&of_magnitude, precision)
    } else {
        of_magnitude
    }
}

/// An enclosure of `sqrt(1 - t^2)` at a dyadic `0 < t < 1`, of positive ends to at least `bits`
/// significant bits. At `t >= 1/2`, `1 - t^2 = (1 - t)(1 + t)` exactly (`t` is near 1, so neither
/// sum aligns far, and the cancellation near 1 is exact); below, `1 - t^2 > 3/4` bounded below
/// and above to `bits` bits without aligning a far smaller square.
fn complement_root(t: &Dyadic, bits: u64) -> Interval {
    let one = Dyadic::integer(1);
    let (low, high) = if t.compare(&Dyadic::new(BigInt::one(), -1)) == Ordering::Less {
        let square = t.multiply(t).negated();
        (
            one.add_rounded(&square, bits, false),
            one.add_rounded(&square, bits, true),
        )
    } else {
        let exact = one.exact_sum(&t.negated()).multiply(&one.exact_sum(t));
        (exact.clone(), exact)
    };
    Interval {
        low: root_bound(&low, bits, false),
        high: root_bound(&high, bits, true),
    }
}

/// A bound below (`up` false) or above `sqrt(value)`, `value` positive, to at least `bits`
/// significant bits: `value = radicand * 2^(2e)` with `radicand >= 2^(2 bits + 1)` an integer,
/// and the root is the floor of the radicand's integer root, or one more where `up` and the
/// root is inexact, times `2^e`.
fn root_bound(value: &Dyadic, bits: u64, up: bool) -> Dyadic {
    let mut shift = (2 * bits + 2).saturating_sub(value.mantissa.bits());
    if (value.exponent - shift as i64).rem_euclid(2) != 0 {
        shift += 1;
    }
    let radicand = value.mantissa.magnitude() << shift;
    let floor = radicand.sqrt();
    let root = if up && &floor * &floor != radicand {
        floor + 1_u8
    } else {
        floor
    };
    Dyadic::new(BigInt::from(root), (value.exponent - shift as i64) / 2)
}

/// An enclosure of pi, to about `bits` bits: `16 arctan(1/5) - 4 arctan(1/239)` (Machin).
fn pi_enclosure(bits: u64) -> Interval {
    let scale = bits + GUARD;
    let (fifth, fifth_error) = reciprocal_arctangent(5, scale, true);
    let (other, other_error) = reciprocal_arctangent(239, scale, true);
    let sum = BigInt::from(fifth) * 16 - BigInt::from(other) * 4;
    Interval::of_fixed(sum, 16 * fifth_error + 4 * other_error, scale)
}

/// An enclosure of ln 2, to about `bits` bits: `2 artanh(1/3)`.
fn ln2_enclosure(bits: u64) -> Interval {
    let scale = bits + GUARD;
    let (sum, error) = reciprocal_arctangent(3, scale, false);
    Interval::of_fixed(BigInt::from(sum) * 2, 2 * error, scale)
}

/// `sum_k s_k / (2k+1) q^(2k+1)` at the fixed-point scale `2^-scale`, alternating in sign
/// (`arctan(1/q)`) or not (`artanh(1/q)`), `q >= 3` (or `q = 2` alternating), with a bound on
/// its error in units of the scale. Each power is a floor of the previous one's quotient by
/// `q^2`, within 2 units of its value; each term is within 3; the tail after the first term
/// computed as zero is within 4, the terms decreasing at least 9-fold (4-fold at `q = 2`,
/// alternating).
fn reciprocal_arctangent(q: u64, scale: u64, alternating: bool) -> (BigUint, u64) {
    let square = q * q;
    let mut power = (BigUint::one() << scale) / q;
    let mut positive = power.clone();
    let mut negative = BigUint::zero();
    let mut k = 0_u64;
    loop {
        k += 1;
        power /= square;
        if power.is_zero() {
            break;
        }
        let term = &power / (2 * k + 1);
        if alternating && k % 2 == 1 {
            negative += term;
        } else {
            positive += term;
        }
    }
    (positive - negative, 4 * k + 16)
}

/// `e^t` at the fixed-point scale `2^-scale` from `t = fixed * 2^-scale` within one unit below
/// its dyadic, `|t| <= 0.4`: the Taylor series, with a bound on its error in units of the
/// scale. Each term is two floors of the previous one times `|t| / n`, within 4 units of its
/// value (the ratio being at most 0.4); the tail after the first term computed as zero is within
/// 8 units; the unit of `t` moves `e^t` by at most 2.
fn exp_series(fixed: &BigInt, scale: u64) -> (BigInt, u64) {
    let magnitude = fixed.magnitude();
    let mut term = BigUint::one() << scale;
    let mut sum = BigInt::from(term.clone());
    let mut n = 0_u64;
    loop {
        n += 1;
        term = ((term * magnitude) >> scale) / n;
        if term.is_zero() {
            break;
        }
        if fixed.is_negative() && n % 2 == 1 {
            sum -= BigInt::from(term.clone());
        } else {
            sum += BigInt::from(term.clone());
        }
    }
    (sum, 4 * n + 16)
}

/// `sum (-1)^k s^k / d_1 d_2 ... d_k` at the fixed-point scale `2^-scale`, `s = square * 2^-scale`
/// within one unit below its dyadic, `0 <= s <= 0.7`, `d_k = divisor(k) >= 2`: each term is two
/// floors of the previous one times `s / d_k`, within 4 units of its value; the tail after the
/// first term computed as zero is within 4 units (alternating, decreasing); and the unit of `s`
/// moves the sum by at most one (its derivative in `s` is at most 1/2 in magnitude).
fn alternating_series(square: &BigInt, scale: u64, divisor: impl Fn(u64) -> u64) -> (BigInt, u64) {
    let s = square.magnitude();
    let mut term = BigUint::one() << scale;
    let mut sum = BigInt::from(term.clone());
    let mut k = 0_u64;
    loop {
        k += 1;
        term = ((term * s) >> scale) / divisor(k);
        if term.is_zero() {
            break;
        }
        if k % 2 == 1 {
            sum -= BigInt::from(term.clone());
        } else {
            sum += BigInt::from(term.clone());
        }
    }
    (sum, 4 * k + 16)
}

/// `g(s) = sum (-1)^k s^k / (2k+1)` at the fixed-point scale `2^-scale`, `s = square * 2^-scale`
/// within one unit below its dyadic, `0 <= s <= 1/4`: each power is a floor of the previous one
/// times `s`, within 2 units; each term within 3; the tail within 3 (alternating, decreasing);
/// and the unit of `s` moves `g` by at most 1/3.
fn odd_reciprocal_series(square: &BigInt, scale: u64) -> (BigInt, u64) {
    let s = square.magnitude();
    let mut power = BigUint::one() << scale;
    let mut sum = BigInt::from(power.clone());
    let mut k = 0_u64;
    loop {
        k += 1;
        power = (power * s) >> scale;
        if power.is_zero() {
            break;
        }
        let term = BigInt::from(&power / (2 * k + 1));
        if k % 2 == 1 {
            sum -= term;
        } else {
            sum += term;
        }
    }
    (sum, 4 * k + 16)
}

/// `h(s) = sum s^k / (2k+1)` at the fixed-point scale `2^-scale`, `s = square * 2^-scale`
/// within one unit below its dyadic, `0 <= s <= 1/16`: each power is a floor of the previous one
/// times `s`, within 2 units of `s^k` (the floors add at most `1/(1 - s) < 1.07`, the unit of `s`
/// at most `k s^(k-1) <= 1`), so each term within 2; the tail after the first power computed as
/// zero, every term positive and at most `s` times the previous, within 2.
fn odd_reciprocal_sum(square: &BigInt, scale: u64) -> (BigInt, u64) {
    let s = square.magnitude();
    let mut power = BigUint::one() << scale;
    let mut sum = BigInt::from(power.clone());
    let mut k = 0_u64;
    loop {
        k += 1;
        power = (power * s) >> scale;
        if power.is_zero() {
            break;
        }
        sum += BigInt::from(&power / (2 * k + 1));
    }
    (sum, 4 * k + 16)
}

/// The dyadic rational `mantissa * 2^exponent`.
#[derive(Clone, Debug)]
struct Dyadic {
    mantissa: BigInt,
    exponent: i64,
}

impl Dyadic {
    fn new(mantissa: BigInt, exponent: i64) -> Self {
        Self { mantissa, exponent }
    }

    fn integer(value: i64) -> Self {
        Self::new(BigInt::from(value), 0)
    }

    fn zero() -> Self {
        Self::integer(0)
    }

    fn is_zero(&self) -> bool {
        self.mantissa.is_zero()
    }

    fn negative(&self) -> bool {
        self.mantissa.is_negative()
    }

    fn negated(&self) -> Self {
        Self::new(-&self.mantissa, self.exponent)
    }

    fn abs(&self) -> Self {
        Self::new(self.mantissa.abs(), self.exponent)
    }

    /// This value times `2^by`.
    fn scaled(&self, by: i64) -> Self {
        Self::new(self.mantissa.clone(), self.exponent + by)
    }

    /// The least `t` with `|self| < 2^t` (a zero's is far below every other).
    fn top(&self) -> i64 {
        if self.is_zero() {
            return i64::MIN / 2;
        }
        self.mantissa.bits() as i64 + self.exponent
    }

    fn multiply(&self, other: &Self) -> Self {
        Self::new(
            &self.mantissa * &other.mantissa,
            self.exponent + other.exponent,
        )
    }

    /// The order of the two values, read from their sizes before any exact subtraction.
    fn compare(&self, other: &Self) -> Ordering {
        let sign = |value: &Self| value.mantissa.sign();
        match (sign(self), sign(other)) {
            (left, right) if left != right => return sign_rank(left).cmp(&sign_rank(right)),
            (Sign::NoSign, _) => return Ordering::Equal,
            _ => {}
        }
        let by_size = self.top().cmp(&other.top());
        if by_size != Ordering::Equal {
            return if self.negative() {
                by_size.reverse()
            } else {
                by_size
            };
        }
        let exponent = self.exponent.min(other.exponent);
        let left = &self.mantissa << (self.exponent - exponent) as u64;
        let right = &other.mantissa << (other.exponent - exponent) as u64;
        left.cmp(&right)
    }

    /// This value rounded down (`up` false) or up to at most `bits` significant bits.
    fn rounded(&self, bits: u64, up: bool) -> Self {
        let length = self.mantissa.bits();
        if length <= bits {
            return self.clone();
        }
        let shift = length - bits;
        Self::new(
            shifted_right(&self.mantissa, shift, up),
            self.exponent + shift as i64,
        )
    }

    /// A bound below (`up` false) or above `self + other`, to about `bits` significant bits of
    /// the larger. Where the smaller is below the larger's last kept bit by 8 more, the sum is
    /// bounded by the larger moved by one unit of that bit, without aligning the two.
    fn add_rounded(&self, other: &Self, bits: u64, up: bool) -> Self {
        let (large, small) = if self.top() >= other.top() {
            (self, other)
        } else {
            (other, self)
        };
        if small.is_zero() {
            return large.rounded(bits, up);
        }
        let unit = large.top() - bits as i64;
        if small.top() < unit - 8 {
            let kept = large.rounded(bits, up);
            let moved = match (up, small.negative()) {
                (true, false) => 1,
                (false, true) => -1,
                _ => return kept,
            };
            let step = Self::new(BigInt::from(moved), unit);
            return kept.exact_sum(&step).rounded(bits + 1, up);
        }
        self.exact_sum(other).rounded(bits, up)
    }

    fn exact_sum(&self, other: &Self) -> Self {
        let exponent = self.exponent.min(other.exponent);
        let left = &self.mantissa << (self.exponent - exponent) as u64;
        let right = &other.mantissa << (other.exponent - exponent) as u64;
        Self::new(left + right, exponent)
    }

    /// A bound below (`up` false) or above `numerator / denominator`, `denominator` positive, to
    /// at least `bits` significant bits.
    fn quotient(numerator: &Self, denominator: &Self, bits: u64, up: bool) -> Self {
        let shift =
            bits as i64 + denominator.mantissa.bits() as i64 - numerator.mantissa.bits() as i64 + 2;
        let (dividend, divisor) = if shift >= 0 {
            (
                &numerator.mantissa << shift as u64,
                denominator.mantissa.magnitude().clone(),
            )
        } else {
            (
                numerator.mantissa.clone(),
                denominator.mantissa.magnitude() << shift.unsigned_abs(),
            )
        };
        Self::new(
            divided(&dividend, &divisor, up),
            numerator.exponent - denominator.exponent - shift,
        )
    }

    /// `floor(self * 2^scale)` (`up` false) or its ceiling.
    fn fixed(&self, scale: u64, up: bool) -> BigInt {
        let exponent = self.exponent + scale as i64;
        if exponent >= 0 {
            &self.mantissa << exponent as u64
        } else {
            shifted_right(&self.mantissa, exponent.unsigned_abs(), up)
        }
    }

    /// The greatest integer not above this value.
    fn floor(&self) -> BigInt {
        self.fixed(0, false)
    }
}

/// An integer within `1/2 + 1/64` of `value / divisor`, `divisor` positive: the floor of
/// `value / divisor + 1/2`, the quotient bounded below to 6 bits past its integer part. Any
/// integer keeps a reduction by `divisor` exact; this one keeps the remainder near
/// `divisor / 2` at most.
fn nearest_multiple(value: &Dyadic, divisor: &Dyadic) -> BigInt {
    let bits = u64::try_from(value.top() - divisor.top() + 8)
        .unwrap_or(0)
        .max(8);
    Dyadic::quotient(value, divisor, bits, false)
        .add_rounded(&Dyadic::new(BigInt::one(), -1), bits + 2, false)
        .floor()
}

fn sign_rank(sign: Sign) -> i8 {
    match sign {
        Sign::Minus => -1,
        Sign::NoSign => 0,
        Sign::Plus => 1,
    }
}

/// `value / 2^shift` rounded down (`up` false) or up.
fn shifted_right(value: &BigInt, shift: u64, up: bool) -> BigInt {
    let magnitude = value.magnitude();
    let quotient = magnitude >> shift;
    let inexact = (&quotient << shift) != *magnitude;
    signed_rounding(value.is_negative(), quotient, inexact, up)
}

/// `dividend / divisor` rounded down (`up` false) or up, `divisor` positive.
fn divided(dividend: &BigInt, divisor: &BigUint, up: bool) -> BigInt {
    let magnitude = dividend.magnitude();
    let quotient = magnitude / divisor;
    let inexact = !(magnitude % divisor).is_zero();
    signed_rounding(dividend.is_negative(), quotient, inexact, up)
}

/// The rounding, down or up, of `±(quotient + f)`, `0 <= f < 1`, `f` nonzero where `inexact`.
fn signed_rounding(negative: bool, quotient: BigUint, inexact: bool, up: bool) -> BigInt {
    let away = inexact && (up != negative);
    let magnitude = BigInt::from(quotient + u8::from(away));
    if negative { -magnitude } else { magnitude }
}

/// The reals between two dyadics, `low <= high`.
#[derive(Clone, Debug)]
struct Interval {
    low: Dyadic,
    high: Dyadic,
}

impl Interval {
    fn point(value: Dyadic) -> Self {
        Self {
            low: value.clone(),
            high: value,
        }
    }

    /// `[(value - error) 2^-scale, (value + error) 2^-scale]`.
    fn of_fixed(value: BigInt, error: u64, scale: u64) -> Self {
        let exponent = -(scale as i64);
        Self {
            low: Dyadic::new(&value - error, exponent),
            high: Dyadic::new(value + error, exponent),
        }
    }

    fn negated(&self) -> Self {
        Self {
            low: self.high.negated(),
            high: self.low.negated(),
        }
    }

    fn scaled(&self, by: i64) -> Self {
        Self {
            low: self.low.scaled(by),
            high: self.high.scaled(by),
        }
    }

    /// Widened to ends of at most `bits` significant bits.
    fn rounded(&self, bits: u64) -> Self {
        Self {
            low: self.low.rounded(bits, false),
            high: self.high.rounded(bits, true),
        }
    }

    fn add(&self, other: &Self, bits: u64) -> Self {
        Self {
            low: self.low.add_rounded(&other.low, bits, false),
            high: self.high.add_rounded(&other.high, bits, true),
        }
    }

    fn subtract(&self, other: &Self, bits: u64) -> Self {
        self.add(&other.negated(), bits)
    }

    /// `self * factor`, `factor` an integer, exactly.
    fn times_integer(&self, factor: &BigInt) -> Self {
        let factor = Dyadic::new(factor.clone(), 0);
        let (low, high) = (self.low.multiply(&factor), self.high.multiply(&factor));
        if factor.negative() {
            Self {
                low: high,
                high: low,
            }
        } else {
            Self { low, high }
        }
    }

    /// `self * factor`, `factor >= 0`, the lower end taken as at least 0 (every enclosure this
    /// is applied to is of a positive series value), widened to `bits` significant bits.
    fn times_nonnegative(&self, factor: &Dyadic, bits: u64) -> Self {
        let low = if self.low.negative() {
            Dyadic::zero()
        } else {
            self.low.clone()
        };
        Self {
            low: low.multiply(factor).rounded(bits, false),
            high: self.high.multiply(factor).rounded(bits, true),
        }
    }
}
