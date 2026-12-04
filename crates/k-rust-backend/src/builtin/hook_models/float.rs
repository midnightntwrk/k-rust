//! `FLOAT` against exact rational arithmetic rounded to binary32 and binary64.
//!
//! The model never uses the platform's floating-point operations: a value is decoded from its
//! bit pattern into `±n·2^e`, an operation is computed exactly on those integers, and the exact
//! result is rounded to nearest, ties to even, with the format's precision and exponent range
//! (`round`). Token syntax is read by a parser of the `FLOAT-SYNTAX` regular expressions that
//! computes the decimal's exact value, so the hooks' parsing and printing are checked too: every
//! result token must be in the syntax, and must denote the result.

use std::cmp::Ordering;

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, ToPrimitive, Zero};

use k_rust_domain::float::rounding_model::round_exact;
use k_rust_kore::names::BuiltinSort;

use super::{Case, Draw, Env, Spec, Val, assert_reached, run};
use crate::term::{Sort, Term};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(in crate::builtin) enum Format {
    Binary32,
    Binary64,
}

impl Format {
    fn of(precision: &BigInt, exponent_bits: &BigInt) -> Option<Self> {
        match (precision.to_u32()?, exponent_bits.to_u32()?) {
            (24, 8) => Some(Self::Binary32),
            (53, 11) => Some(Self::Binary64),
            _ => None,
        }
    }

    fn precision(self) -> i64 {
        match self {
            Self::Binary32 => 24,
            Self::Binary64 => 53,
        }
    }

    fn exponent_bits(self) -> i64 {
        match self {
            Self::Binary32 => 8,
            Self::Binary64 => 11,
        }
    }

    fn emax(self) -> i64 {
        (1 << (self.exponent_bits() - 1)) - 1
    }

    fn emin(self) -> i64 {
        1 - self.emax()
    }

    fn fraction_bits(self) -> i64 {
        self.precision() - 1
    }

    fn sign_bit(self) -> u64 {
        1 << (self.fraction_bits() + self.exponent_bits())
    }

    fn infinity(self) -> u64 {
        ((1 << self.exponent_bits()) - 1) << self.fraction_bits()
    }

    fn nan(self) -> u64 {
        self.infinity() | 1 << (self.fraction_bits() - 1)
    }
}

/// The value of a bit pattern: `Finite(negative, n, e)` is `±n·2^e`.
#[derive(Clone, Debug)]
enum Exact {
    Nan,
    Infinite(bool),
    Finite(bool, BigUint, i64),
}

fn classify(format: Format, bits: u64) -> Exact {
    let negative = bits & format.sign_bit() != 0;
    let fraction = bits & ((1 << format.fraction_bits()) - 1);
    let field = (bits >> format.fraction_bits()) & ((1 << format.exponent_bits()) - 1);
    if field == (1 << format.exponent_bits()) - 1 {
        return if fraction == 0 {
            Exact::Infinite(negative)
        } else {
            Exact::Nan
        };
    }
    if field == 0 {
        return Exact::Finite(
            negative,
            BigUint::from(fraction),
            format.emin() - format.fraction_bits(),
        );
    }
    Exact::Finite(
        negative,
        BigUint::from(fraction | 1 << format.fraction_bits()),
        field as i64 - format.emax() - format.fraction_bits(),
    )
}

/// Every NaN as the one NaN a token denotes.
fn canonical(format: Format, bits: u64) -> u64 {
    if matches!(classify(format, bits), Exact::Nan) {
        format.nan()
    } else {
        bits
    }
}

fn float(format: Format, bits: u64) -> Val {
    Val::Float(format, canonical(format, bits))
}

fn signed_zero(format: Format, negative: bool) -> u64 {
    if negative { format.sign_bit() } else { 0 }
}

fn signed_infinity(format: Format, negative: bool) -> u64 {
    signed_zero(format, negative) | format.infinity()
}

/// `±num/den` rounded to nearest, ties to even, in `format`, overflowing to infinity.
fn round(format: Format, negative: bool, num: &BigUint, den: &BigUint) -> u64 {
    let sign = signed_zero(format, negative);
    if num.is_zero() {
        return sign;
    }
    let precision = format.precision();
    let Some((mantissa, quantum)) = round_exact(precision, format.emin(), format.emax(), num, den)
    else {
        return sign | format.infinity();
    };
    let mantissa = mantissa.to_u64().expect("at most 53 bits");
    let hidden = 1_u64 << (precision - 1);
    if mantissa < hidden {
        return sign | mantissa;
    }
    let exponent = quantum + precision - 1;
    sign | ((exponent + format.emax()) as u64) << format.fraction_bits() | (mantissa - hidden)
}

/// `±n·2^e` rounded.
fn round_scaled(format: Format, negative: bool, n: &BigUint, e: i64) -> u64 {
    if e >= 0 {
        round(format, negative, &(n << e), &BigUint::one())
    } else {
        round(format, negative, n, &(BigUint::one() << -e))
    }
}

/// The signed integers `a·2^(ea - e)` and `b·2^(eb - e)` at the common exponent `e`.
fn aligned(
    (a_negative, a, ea): (bool, &BigUint, i64),
    (b_negative, b, eb): (bool, &BigUint, i64),
) -> (BigInt, BigInt, i64) {
    let e = ea.min(eb);
    let signed = |negative: bool, n: &BigUint, shift: i64| {
        let value = BigInt::from(n << shift);
        if negative { -value } else { value }
    };
    (
        signed(a_negative, a, ea - e),
        signed(b_negative, b, eb - e),
        e,
    )
}

fn add(format: Format, left: u64, right: u64) -> u64 {
    match (classify(format, left), classify(format, right)) {
        (Exact::Nan, _) | (_, Exact::Nan) => format.nan(),
        (Exact::Infinite(a), Exact::Infinite(b)) if a != b => format.nan(),
        (Exact::Infinite(negative), _) | (_, Exact::Infinite(negative)) => {
            signed_infinity(format, negative)
        }
        (Exact::Finite(a_negative, a, ea), Exact::Finite(b_negative, b, eb)) => {
            if a.is_zero() && b.is_zero() {
                return signed_zero(format, a_negative && b_negative);
            }
            let (a, b, e) = aligned((a_negative, &a, ea), (b_negative, &b, eb));
            let sum = a + b;
            // An exact zero sum of nonzero operands is +0 when rounding to nearest.
            round_scaled(format, sum.is_negative(), sum.magnitude(), e)
        }
    }
}

fn negate(format: Format, bits: u64) -> u64 {
    bits ^ format.sign_bit()
}

fn multiply(format: Format, left: u64, right: u64) -> u64 {
    let negative = (left ^ right) & format.sign_bit() != 0;
    match (classify(format, left), classify(format, right)) {
        (Exact::Nan, _) | (_, Exact::Nan) => format.nan(),
        (Exact::Infinite(_), Exact::Finite(_, n, _))
        | (Exact::Finite(_, n, _), Exact::Infinite(_))
            if n.is_zero() =>
        {
            format.nan()
        }
        (Exact::Infinite(_), _) | (_, Exact::Infinite(_)) => signed_infinity(format, negative),
        (Exact::Finite(_, a, ea), Exact::Finite(_, b, eb)) => {
            round_scaled(format, negative, &(a * b), ea + eb)
        }
    }
}

fn divide(format: Format, left: u64, right: u64) -> u64 {
    let negative = (left ^ right) & format.sign_bit() != 0;
    match (classify(format, left), classify(format, right)) {
        (Exact::Nan, _) | (_, Exact::Nan) | (Exact::Infinite(_), Exact::Infinite(_)) => {
            format.nan()
        }
        (Exact::Infinite(_), _) => signed_infinity(format, negative),
        (_, Exact::Infinite(_)) => signed_zero(format, negative),
        (Exact::Finite(_, a, _), Exact::Finite(_, b, _)) if b.is_zero() => {
            if a.is_zero() {
                format.nan()
            } else {
                signed_infinity(format, negative)
            }
        }
        (Exact::Finite(_, a, ea), Exact::Finite(_, b, eb)) => {
            let shift = ea - eb;
            if shift >= 0 {
                round(format, negative, &(a << shift), &b)
            } else {
                round(format, negative, &a, &(b << -shift))
            }
        }
    }
}

/// The order of two values, `None` when one is NaN; the zeros are equal.
fn compare(format: Format, left: u64, right: u64) -> Option<Ordering> {
    let rank = |exact: &Exact| match exact {
        Exact::Nan => None,
        Exact::Infinite(true) => Some(-1),
        Exact::Infinite(false) => Some(1),
        Exact::Finite(..) => Some(0),
    };
    let (left, right) = (classify(format, left), classify(format, right));
    match (rank(&left)?, rank(&right)?) {
        (0, 0) => {
            let (Exact::Finite(a_negative, a, ea), Exact::Finite(b_negative, b, eb)) =
                (left, right)
            else {
                unreachable!()
            };
            let (a, b, _) = aligned((a_negative, &a, ea), (b_negative, &b, eb));
            Some(a.cmp(&b))
        }
        (left, right) => Some(left.cmp(&right)),
    }
}

/// `floorFloat`, `ceilFloat` and `truncFloat`: the integer in the direction, keeping the sign of
/// a zero result.
fn integral(format: Format, bits: u64, direction: Ordering) -> u64 {
    let Exact::Finite(negative, n, e) = classify(format, bits) else {
        return canonical(format, bits);
    };
    if e >= 0 {
        return bits;
    }
    let mut magnitude = &n >> -e;
    let fractional = (&magnitude << -e) != n;
    // Away from zero: up for a positive value under ceil, down for a negative one under floor.
    let away = match direction {
        Ordering::Less => negative,
        Ordering::Greater => !negative,
        Ordering::Equal => false,
    };
    if fractional && away {
        magnitude += 1_u8;
    }
    round_scaled(format, negative, &magnitude, 0)
}

/// `rootFloat(x, 2)`: the Nth root of degree 2. At a zero, the zero itself: row
/// float-root-zero-sign's default `operand-sign` (kk:t819-float-root-off-domain (5)), so
/// `rootFloat(-0.0, 2)` is -0.0. Moved: the model gave IEEE 754 rootn's +0 there (cause:
/// FLOATROOT).
fn square_root(format: Format, bits: u64) -> u64 {
    match classify(format, bits) {
        Exact::Nan | Exact::Infinite(true) => format.nan(),
        Exact::Infinite(false) => bits,
        Exact::Finite(_, n, _) if n.is_zero() => bits,
        Exact::Finite(true, ..) => format.nan(),
        Exact::Finite(false, mut n, mut e) => {
            if e.rem_euclid(2) == 1 {
                n <<= 1;
                e -= 1;
            }
            // sqrt(n·2^e) = sqrt(n·4^k)·2^(e/2 - k); with k = p + 3 the integer square root t
            // has more than p + 2 bits, so t + 1/2 rounds as the irrational root in (t, t + 1).
            let k = format.precision() + 3;
            let scaled = n << (2 * k);
            let root = scaled.sqrt();
            let quantum = e / 2 - k;
            if &root * &root == scaled {
                round_scaled(format, false, &root, quantum)
            } else {
                round_scaled(format, false, &((root << 1) + 1_u8), quantum - 1)
            }
        }
    }
}

fn convert(from: Format, to: Format, bits: u64) -> u64 {
    match classify(from, bits) {
        Exact::Nan => to.nan(),
        Exact::Infinite(negative) => signed_infinity(to, negative),
        Exact::Finite(negative, n, e) => round_scaled(to, negative, &n, e),
    }
}

fn from_integer(format: Format, value: &BigInt) -> u64 {
    round_scaled(format, value.is_negative(), value.magnitude(), 0)
}

/// The nearest integer, ties to even, or `None` for NaN and the infinities.
fn to_integer(format: Format, bits: u64) -> Option<BigInt> {
    let Exact::Finite(negative, n, e) = classify(format, bits) else {
        return None;
    };
    let magnitude = if e >= 0 {
        n << e
    } else {
        let quotient = &n >> -e;
        let twice_remainder = (&n - (&quotient << -e)) << 1;
        let unit = BigUint::one() << -e;
        if twice_remainder > unit || (twice_remainder == unit && quotient.bit(0)) {
            quotient + 1_u8
        } else {
            quotient
        }
    };
    let value = BigInt::from(magnitude);
    Some(if negative { -value } else { value })
}

fn maximum_value(format: Format) -> u64 {
    let precision = format.precision();
    round_scaled(
        format,
        false,
        &((BigUint::one() << precision) - 1_u8),
        format.emax() - precision + 1,
    )
}

/// The smallest positive finite value of `format`: one unit in the last place of the subnormal
/// range, `1·2^(emin - precision + 1)`.
fn minimum_value(format: Format) -> u64 {
    round_scaled(
        format,
        false,
        &BigUint::one(),
        format.emin() - format.precision() + 1,
    )
}

// ---------------------------------------------------------------------------------------------
// Tokens.

/// The format and canonical bit pattern a token in `FLOAT-SYNTAX` denotes, or `None` when the
/// text is not in the syntax (or names a format the model does not cover).
pub(in crate::builtin) fn parse_token(token: &str) -> Option<(Format, u64)> {
    let digits = |text: &str| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit());
    let (body, format) = if let Some((rest, exponent_bits)) = token.rsplit_once(['x', 'X'])
        && let Some((body, precision)) = rest.rsplit_once(['p', 'P'])
    {
        if !digits(precision) || !digits(exponent_bits) {
            return None;
        }
        (
            body,
            Format::of(&precision.parse().ok()?, &exponent_bits.parse().ok()?)?,
        )
    } else if let Some(body) = token.strip_suffix(['f', 'F']) {
        (body, Format::Binary32)
    } else if let Some(body) = token.strip_suffix(['d', 'D']) {
        (body, Format::Binary64)
    } else {
        (token, Format::Binary64)
    };
    let (negative, unsigned) = match body.as_bytes().first() {
        Some(b'-') => (true, &body[1..]),
        Some(b'+') => (false, &body[1..]),
        _ => (false, body),
    };
    if body == "NaN" {
        return Some((format, format.nan()));
    }
    if unsigned == "Infinity" {
        return Some((format, signed_infinity(format, negative)));
    }
    let (mantissa, exponent) = match unsigned.split_once(['e', 'E']) {
        Some((mantissa, exponent)) => {
            let unsigned_exponent = exponent.strip_prefix(['+', '-']).unwrap_or(exponent);
            if !digits(unsigned_exponent) {
                return None;
            }
            (mantissa, exponent.parse::<i64>().ok()?)
        }
        None => (unsigned, 0),
    };
    let (integer, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let integer_ok = digits(integer) || integer.is_empty();
    let fraction_ok = digits(fraction) || fraction.is_empty();
    // `[+-]?[0-9]+(\.[0-9]*)?` or `\.[0-9]+`: a mantissa without an integer part takes no sign.
    if !integer_ok
        || !fraction_ok
        || (integer.is_empty() && (fraction.is_empty() || unsigned.len() != body.len()))
    {
        return None;
    }
    let significand: BigUint = format!("{integer}{fraction}").parse().ok()?;
    let power = exponent - fraction.len() as i64;
    let ten = BigUint::from(10_u8);
    let bits = if power >= 0 {
        round(
            format,
            negative,
            &(significand * ten.pow(power as u32)),
            &BigUint::one(),
        )
    } else {
        round(format, negative, &significand, &ten.pow((-power) as u32))
    };
    Some((format, bits))
}

fn suffix(format: Format) -> &'static str {
    match format {
        Format::Binary32 => "f",
        Format::Binary64 => "",
    }
}

fn host_value(format: Format, bits: u64) -> f64 {
    match format {
        Format::Binary32 => f64::from(f32::from_bits(bits as u32)),
        Format::Binary64 => f64::from_bits(bits),
    }
}

/// Text of a value in the shortest-digits scientific form (exact for both formats; only the
/// generator and `encode` use the host's printing).
fn scientific(format: Format, bits: u64) -> String {
    match format {
        Format::Binary32 => format!("{:e}", f32::from_bits(bits as u32)),
        Format::Binary64 => format!("{:e}", f64::from_bits(bits)),
    }
}

pub(in crate::builtin) fn token_term(format: Format, bits: u64) -> Term {
    let text = match classify(format, bits) {
        Exact::Nan => "NaN".to_owned(),
        Exact::Infinite(negative) => if negative { "-Infinity" } else { "Infinity" }.to_owned(),
        Exact::Finite(..) => scientific(format, bits),
    };
    float_term(format!("{text}{}", suffix(format)))
}

fn float_term(text: String) -> Term {
    Term::raw_domain_value(Sort::builtin(BuiltinSort::Float), text)
}

// ---------------------------------------------------------------------------------------------
// Cases.

const FLOAT_HOOKS: [&str; 26] = [
    "FLOAT.precision",
    "FLOAT.exponentBits",
    "FLOAT.sign",
    "FLOAT.isNaN",
    "FLOAT.neg",
    "FLOAT.abs",
    "FLOAT.floor",
    "FLOAT.ceil",
    "FLOAT.trunc",
    "FLOAT.root",
    "FLOAT.add",
    "FLOAT.sub",
    "FLOAT.mul",
    "FLOAT.div",
    "FLOAT.min",
    "FLOAT.max",
    "FLOAT.lt",
    "FLOAT.le",
    "FLOAT.gt",
    "FLOAT.ge",
    "FLOAT.eq",
    "FLOAT.round",
    "FLOAT.int2float",
    "FLOAT.float2int",
    "FLOAT.maxValue",
    "FLOAT.minValue",
];

/// Interesting binary64 values; binary32 cases round them first.
const SPECIAL: [f64; 26] = [
    0.0,
    -0.0,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
    1.0,
    -1.0,
    0.5,
    -0.5,
    1.5,
    2.5,
    -2.5,
    3.0,
    0.1,
    0.49999999999999994,
    f64::MAX,
    f64::MIN_POSITIVE,
    5e-324,
    -5e-324,
    9007199254740991.0,
    9007199254740992.0,
    16777217.0,
    3.4028235677973366e38,
    1.401298464324817e-45,
    1e300,
    -7.0,
];

fn value_bits(draw: &mut Draw<'_>, format: Format) -> u64 {
    let host = match draw.below(4) {
        0 => {
            let bits = draw.u64();
            return match format {
                Format::Binary32 => bits & 0xffff_ffff,
                Format::Binary64 => bits,
            };
        }
        1 => {
            // A small dyadic rational, so that sums and products are often exact.
            let mantissa = draw.below(2001) as f64 - 1000.0;
            mantissa * 2_f64.powi(draw.below(21) as i32 - 10)
        }
        _ => draw.pick(&SPECIAL),
    };
    match format {
        Format::Binary32 => u64::from((host as f32).to_bits()),
        Format::Binary64 => host.to_bits(),
    }
}

/// A token for a value of `format`: its shortest form, a shortened decimal (which denotes a
/// nearby value), or the host's positional form, with a sign, exponent and suffix spelling
/// chosen at random.
fn token(draw: &mut Draw<'_>, format: Format, bits: u64) -> Term {
    let suffix = match format {
        Format::Binary32 => draw.pick(&["f", "F", "p24x8", "P24X8"]),
        Format::Binary64 => draw.pick(&["", "d", "D", "p53x11", "P53x11"]),
    };
    let text = match classify(format, bits) {
        Exact::Nan => "NaN".to_owned(),
        Exact::Infinite(negative) => {
            let sign = if negative { "-" } else { draw.pick(&["", "+"]) };
            format!("{sign}Infinity")
        }
        Exact::Finite(..) => {
            let value = host_value(format, bits);
            let text = match draw.below(5) {
                0 => format!("{:.*e}", draw.below(20), value),
                1 if value.abs() < 1e30 => format!("{value}"),
                2 => {
                    // `.5`, `5.`, `5.e1`, `+5E-1`: the corners of the mantissa syntax.
                    let digits = draw.below(1000);
                    let exponent = draw.below(9) as i64 - 4;
                    let shape = draw.below(4);
                    let sign = draw.pick(&["", "-", "+"]);
                    match shape {
                        // A mantissa without an integer part takes no sign.
                        0 => format!(".{digits}"),
                        1 => format!("{sign}{digits}."),
                        2 => format!("{sign}{digits}.e{exponent}"),
                        _ => format!("{sign}{digits}E{exponent:+}"),
                    }
                }
                _ => scientific(format, bits),
            };
            // A shortened decimal of a value near the largest finite one may lie above range,
            // where it names no value (float-literal-above-range) and every hook withholds: the
            // model's rounding overflows there. Such a token is the shortest form instead, which
            // reads back as the value.
            let overflows = parse_token(&format!("{text}{suffix}")).is_some_and(|(_, rounded)| {
                matches!(classify(format, rounded), Exact::Infinite(_))
            });
            let text = if overflows {
                scientific(format, bits)
            } else {
                text
            };
            if draw.chance(1) && !text.starts_with(['-', '+', '.']) {
                format!("+{text}")
            } else {
                text
            }
        }
    };
    float_term(format!("{text}{suffix}"))
}

fn float_argument(draw: &mut Draw<'_>, env: &mut Env, format: Format) -> Term {
    let bits = value_bits(draw, format);
    let term = token(draw, format, bits);
    draw.scalar(term, Sort::builtin(BuiltinSort::Float), env)
}

fn format_arguments(draw: &mut Draw<'_>, env: &mut Env, format: Format) -> Vec<Term> {
    let (precision, exponent_bits) = match format {
        Format::Binary32 => (24, 8),
        Format::Binary64 => (53, 11),
    };
    vec![draw.int(precision, env), draw.int(exponent_bits, env)]
}

fn integer(draw: &mut Draw<'_>) -> BigInt {
    let one = BigInt::one;
    let magnitude = match draw.below(8) {
        0 => BigInt::from(draw.u64()),
        1 => one() << 24 | BigInt::from(draw.below(4)),
        2 => one() << 53 | BigInt::from(draw.below(4)),
        // Rounds through a tie only when the conversion keeps a sticky bit.
        3 => one() << 60 | one() << 36 | BigInt::from(draw.below(2)),
        4 => (one() << 1024) - (one() << 970) - BigInt::from(draw.below(2)),
        5 => (one() << 128) - (one() << 103) - BigInt::from(draw.below(2)),
        6 => BigInt::from(draw.u64()) << (64 + draw.below(1000)),
        _ => BigInt::from(draw.below(100)),
    };
    if draw.chance(3) {
        -magnitude
    } else {
        magnitude
    }
}

fn float_case(draw: &mut Draw<'_>) -> Case {
    let hook = draw.pick(&FLOAT_HOOKS);
    let format = draw.pick(&[Format::Binary32, Format::Binary64]);
    let mut env = Env::new();
    let env = &mut env;
    let arguments = match hook {
        "FLOAT.root" => {
            let degree = if draw.chance(1) { 3 } else { 2 };
            vec![float_argument(draw, env, format), draw.int(degree, env)]
        }
        "FLOAT.add" | "FLOAT.sub" | "FLOAT.mul" | "FLOAT.div" | "FLOAT.min" | "FLOAT.max"
        | "FLOAT.lt" | "FLOAT.le" | "FLOAT.gt" | "FLOAT.ge" | "FLOAT.eq" => {
            // One case in eight takes one operand of each format, in either order.
            let (left_format, right_format) = if draw.chance(1) {
                let other = match format {
                    Format::Binary32 => Format::Binary64,
                    Format::Binary64 => Format::Binary32,
                };
                (format, other)
            } else {
                (format, format)
            };
            let left = value_bits(draw, left_format);
            let right = match draw.below(4) {
                0 => convert(left_format, right_format, left),
                1 => negate(right_format, convert(left_format, right_format, left)),
                _ => value_bits(draw, right_format),
            };
            let left = token(draw, left_format, left);
            let right = token(draw, right_format, right);
            vec![
                draw.scalar(left, Sort::builtin(BuiltinSort::Float), env),
                draw.scalar(right, Sort::builtin(BuiltinSort::Float), env),
            ]
        }
        "FLOAT.round" => {
            let target = draw.pick(&[Format::Binary32, Format::Binary64]);
            let mut arguments = vec![float_argument(draw, env, format)];
            arguments.extend(format_arguments(draw, env, target));
            arguments
        }
        "FLOAT.int2float" => {
            let value = integer(draw);
            let mut arguments = vec![draw.int(value, env)];
            arguments.extend(format_arguments(draw, env, format));
            arguments
        }
        "FLOAT.maxValue" | "FLOAT.minValue" => format_arguments(draw, env, format),
        _ => vec![float_argument(draw, env, format)],
    };
    Case {
        hook,
        arguments,
        env: env.clone(),
    }
}

fn float_model(hook: &str, arguments: &[Val]) -> Spec {
    use Val::{Bool, Float, Int};
    // A NaN operand of a hook whose sentence names a number's image (the integral roundings,
    // roundFloat, rootFloat, maxFloat, minFloat): no sentence states a value, so the evaluator
    // gives the declaration reading, the application left unevaluated
    // (`builtin::declaration_reading`).
    let nan_operand = arguments
        .iter()
        .any(|argument| matches!(argument, Float(format, bits) if matches!(classify(*format, *bits), Exact::Nan)));
    if nan_operand
        && matches!(
            hook,
            "FLOAT.floor"
                | "FLOAT.ceil"
                | "FLOAT.trunc"
                | "FLOAT.round"
                | "FLOAT.root"
                | "FLOAT.max"
                | "FLOAT.min"
        )
    {
        return Spec::unspecified();
    }
    // `minFloat` and `maxFloat` at an infinity and two formats: no catalogue entry states min or
    // max there (kk:t523-float-max-min (5), kk:t821-float-max-min-formats (7)), so the evaluator
    // withholds, as at a NaN (a8's ruling C, 2026-12-02). At one format it is
    // kk:t846-float-max-min-special-operands's infinite-operand, whose default `order-extends`
    // gives the operand higher (lower) in the order the ends extend: `extremum` below, whose
    // comparison ranks the infinities at the ends. Moved: unspecified at one format too (cause:
    // FLOATROWS-6, t846's decided row).
    let infinite_operand = arguments.iter().any(
        |argument| matches!(argument, Float(format, bits) if matches!(classify(*format, *bits), Exact::Infinite(_))),
    );
    let two_formats = matches!(arguments, [Float(left, _), Float(right, _)] if left != right);
    if infinite_operand && two_formats && matches!(hook, "FLOAT.max" | "FLOAT.min") {
        return Spec::unspecified();
    }
    // `absFloat` and `--Float` of a NaN (kk:t143-float-special-operands, points abs-nan and
    // neg-nan): the readings state a NaN of the operand's format and name no datum, so the hook
    // leaves the application unevaluated, `Unspecified`. Other operands keep the exact model.
    if nan_operand && matches!(hook, "FLOAT.abs" | "FLOAT.neg") {
        return Spec::unspecified();
    }
    let unary = |operation: &dyn Fn(Format, u64) -> u64| match arguments {
        [Float(format, bits)] => Spec::value(float(*format, operation(*format, *bits))),
        _ => panic!("{hook} takes one Float: {arguments:?}"),
    };
    // Two operands in one format: that format. A binary32 and a binary64 operand: binary64, the
    // format that contains the other, into which the binary32 one converts exactly; an operation
    // is the exact result rounded once to it, and a comparison compares the exact values.
    let common = || match arguments {
        [Float(left_format, left), Float(right_format, right)] => {
            if left_format == right_format {
                (*left_format, *left, *right)
            } else {
                let wider = Format::Binary64;
                (
                    wider,
                    convert(*left_format, wider, *left),
                    convert(*right_format, wider, *right),
                )
            }
        }
        _ => panic!("{hook} takes two Floats: {arguments:?}"),
    };
    let binary = |operation: &dyn Fn(Format, u64, u64) -> u64| {
        // kk:t145-float-arith-two-formats: a hook its ruling names (`MIXED_FORMAT_HOOKS`) at two
        // formats has a value of a format the text does not name (some-value): the hook leaves
        // the application unevaluated, `Unspecified`.
        if let [Float(left_format, _), Float(right_format, _)] = arguments
            && left_format != right_format
            && super::super::MIXED_FORMAT_HOOKS.contains(&hook)
        {
            return Spec::unspecified();
        }
        // kk:t837-float-arith-nan-operand: a NaN operand of `+Float`, `-Float`, `*Float` or
        // `/Float` at one format, but a quotient by a zero (float-zero-divisor's point), is that
        // row's point, whose readings state a NaN of the format and name no datum
        // (`nan-propagates`) or no value: the hook leaves the application unevaluated,
        // `Unspecified`. Only there; every other operand pair keeps the exact model.
        if let [Float(format, left), Float(_, right)] = arguments {
            let nan = |bits: u64| matches!(classify(*format, bits), Exact::Nan);
            let zero_divisor = hook == "FLOAT.div" && right & !format.sign_bit() == 0;
            if (nan(*left) || nan(*right)) && !zero_divisor {
                return Spec::unspecified();
            }
        }
        let (format, left, right) = common();
        let result = operation(format, left, right);
        // A NaN result with no NaN operand: two infinities that cancel, a zero times an
        // infinity, two infinities divided (kk:t849's `indeterminate-nan`, a NaN whose datum is
        // not named; at t849's other pairs IEEE 754's values are the rows' defaults,
        // `infinity-limit` and `limit-signed-zero`), or a zero divisor under
        // `nan-and-negative-zero` (a NaN no datum of which is named, the application kept):
        // `Unspecified` either way, never the token `NaN` (KCore's ruling 2026-12-04).
        if matches!(classify(format, result), Exact::Nan) {
            return Spec::unspecified();
        }
        Spec::value(float(format, result))
    };
    let comparison = |holds: &dyn Fn(Ordering) -> bool| {
        let (format, left, right) = common();
        Spec::value(Bool(compare(format, left, right).is_some_and(holds)))
    };
    // `minFloat` and `maxFloat` of two operands, no NaN (returned above), an infinity only at one
    // format (t846's `order-extends`, ranked at the ends by `compare`). One format: the format's
    // two zeros give a zero whose sign the text does not state, which
    // the hook leaves unevaluated (kk:t814-float-max-min-zero (4)); otherwise the operand of
    // smaller (larger) value. Two formats (kk:t821-float-max-min-formats): two values that
    // differ give the operand of smaller (larger) value in its own format (3); one value (4)
    // leaves the application unevaluated.
    let extremum = |wanted: Ordering| {
        if let [Float(left_format, left), Float(right_format, right)] = arguments
            && left_format != right_format
        {
            let (format, wide_left, wide_right) = common();
            return match compare(format, wide_left, wide_right) {
                Some(Ordering::Equal) | None => Spec::unspecified(),
                Some(order) if order == wanted => Spec::value(float(*left_format, *left)),
                Some(_) => Spec::value(float(*right_format, *right)),
            };
        }
        let (format, left, right) = common();
        match compare(format, left, right) {
            None => Spec::unspecified(),
            Some(Ordering::Equal) if left != right => Spec::unspecified(),
            Some(order) if order == wanted => Spec::value(float(format, left)),
            Some(_) => Spec::value(float(format, right)),
        }
    };
    match hook {
        "FLOAT.precision" | "FLOAT.exponentBits" => {
            let [Float(format, _)] = arguments else {
                panic!("{hook} takes one Float")
            };
            Spec::value(Val::int(if hook == "FLOAT.precision" {
                format.precision()
            } else {
                format.exponent_bits()
            }))
        }
        "FLOAT.sign" => {
            let [Float(format, bits)] = arguments else {
                panic!("{hook} takes one Float")
            };
            Spec::value(Bool(bits & format.sign_bit() != 0))
        }
        "FLOAT.isNaN" => {
            let [Float(format, bits)] = arguments else {
                panic!("{hook} takes one Float")
            };
            Spec::value(Bool(matches!(classify(*format, *bits), Exact::Nan)))
        }
        "FLOAT.neg" => unary(&|format, bits| negate(format, bits)),
        "FLOAT.abs" => unary(&|format, bits| bits & !format.sign_bit()),
        // A zero result (a zero operand included) is the value 0 with neither zero named
        // (kk:t247-float-round-integral (4)): the hook leaves the application unevaluated,
        // `Unspecified`. Every other result keeps the exact model.
        "FLOAT.floor" | "FLOAT.ceil" | "FLOAT.trunc" => {
            let direction = match hook {
                "FLOAT.floor" => Ordering::Less,
                "FLOAT.ceil" => Ordering::Greater,
                _ => Ordering::Equal,
            };
            match arguments {
                [Float(format, bits)]
                    if integral(*format, *bits, direction) & !format.sign_bit() == 0 =>
                {
                    Spec::unspecified()
                }
                _ => unary(&|format, bits| integral(format, bits, direction)),
            }
        }
        "FLOAT.root" => match arguments {
            // A negative nonzero operand (-Infinity included) at an even degree, where no real
            // number is a root (kk:t819-float-root-off-domain (4), kk:t844 (6)): no sentence
            // states a value, withheld. +Infinity is row float-root-infinite-operand's
            // `infinity-limit`, the default: +Infinity, which the square root model gives.
            [Float(format, bits), Int(degree)]
                if *degree == BigInt::from(2)
                    && match classify(*format, *bits) {
                        Exact::Infinite(negative) => negative,
                        Exact::Finite(negative, n, _) => negative && !n.is_zero(),
                        Exact::Nan => false,
                    } =>
            {
                Spec::unspecified()
            }
            [Float(format, bits), Int(degree)] if *degree == BigInt::from(2) => {
                Spec::value(float(*format, square_root(*format, *bits)))
            }
            // Other degrees are not modelled; the hook may decline them.
            _ => Spec::open(),
        },
        "FLOAT.add" => binary(&add),
        "FLOAT.sub" => binary(&|format, left, right| add(format, left, negate(format, right))),
        "FLOAT.mul" => binary(&multiply),
        "FLOAT.div" => binary(&divide),
        "FLOAT.min" => extremum(Ordering::Less),
        "FLOAT.max" => extremum(Ordering::Greater),
        "FLOAT.lt" => comparison(&|order| order == Ordering::Less),
        "FLOAT.le" => comparison(&|order| order != Ordering::Greater),
        "FLOAT.gt" => comparison(&|order| order == Ordering::Greater),
        "FLOAT.ge" => comparison(&|order| order != Ordering::Less),
        "FLOAT.eq" => comparison(&|order| order == Ordering::Equal),
        "FLOAT.round" => {
            let [Float(from, bits), Int(precision), Int(exponent_bits)] = arguments else {
                panic!("{hook} takes a Float and a format")
            };
            let to = Format::of(precision, exponent_bits).expect("a generated format");
            Spec::value(float(to, convert(*from, to, *bits)))
        }
        "FLOAT.int2float" => {
            let [Int(value), Int(precision), Int(exponent_bits)] = arguments else {
                panic!("{hook} takes an Int and a format")
            };
            let format = Format::of(precision, exponent_bits).expect("a generated format");
            Spec::value(float(format, from_integer(format, value)))
        }
        // `Float2Int` is declared total, but no integer is the nearest to NaN or an infinity;
        // the documentation does not say which value those get.
        "FLOAT.float2int" => {
            let [Float(format, bits)] = arguments else {
                panic!("{hook} takes one Float")
            };
            // Total, and NaN and the infinities have no nearest integer: unspecified there.
            to_integer(*format, *bits)
                .map_or_else(Spec::unspecified, |value| Spec::value(Int(value)))
        }
        "FLOAT.maxValue" => {
            let [Int(precision), Int(exponent_bits)] = arguments else {
                panic!("{hook} takes a format")
            };
            let format = Format::of(precision, exponent_bits).expect("a generated format");
            Spec::value(float(format, maximum_value(format)))
        }
        "FLOAT.minValue" => {
            let [Int(precision), Int(exponent_bits)] = arguments else {
                panic!("{hook} takes a format")
            };
            let format = Format::of(precision, exponent_bits).expect("a generated format");
            Spec::value(float(format, minimum_value(format)))
        }
        _ => panic!("no FLOAT model for {hook}"),
    }
}

#[test]
fn float_hooks_agree_with_an_exact_rounding_model() {
    let tallies = run(4000, &float_case, &float_model);
    assert_reached(&tallies, &FLOAT_HOOKS, &[]);
}

/// The model's rounding and token parser reproduce known IEEE values, so that the model is not
/// merely consistent with itself.
#[test]
fn the_float_model_reproduces_known_ieee_values() {
    let binary64 = |text: &str| parse_token(text).map(|(_, bits)| bits);
    assert_eq!(binary64("0.1"), Some(0.1_f64.to_bits()));
    assert_eq!(binary64("-0.0"), Some((-0.0_f64).to_bits()));
    assert_eq!(binary64("1e400"), Some(f64::INFINITY.to_bits()));
    assert_eq!(
        binary64("2.4703282292062328e-324"),
        Some(5e-324_f64.to_bits())
    );
    assert_eq!(binary64("2.4703282292062327e-324"), Some(0));
    assert_eq!(
        binary64("9007199254740993"),
        Some(9007199254740992_f64.to_bits())
    );
    assert_eq!(binary64(".5"), Some(0.5_f64.to_bits()));
    assert_eq!(binary64("-.5"), None);
    assert_eq!(binary64("+.5"), None);
    assert_eq!(binary64("5."), Some(5_f64.to_bits()));
    assert_eq!(binary64("1.0 "), None);
    assert_eq!(binary64("inf"), None);
    assert_eq!(binary64("1e"), None);
    assert_eq!(binary64("."), None);
    assert_eq!(
        parse_token("16777217f"),
        Some((Format::Binary32, u64::from(16777216_f32.to_bits())))
    );
    // The midpoint between the largest binary32 value and 2^128 rounds to even, which
    // overflows; just below it, the largest value.
    assert_eq!(
        parse_token("340282356779733661637539395458142568448f"),
        Some((Format::Binary32, Format::Binary32.infinity()))
    );
    assert_eq!(
        parse_token("340282356779733661637539395458142568447f"),
        Some((Format::Binary32, u64::from(f32::MAX.to_bits())))
    );
    assert_eq!(maximum_value(Format::Binary64), f64::MAX.to_bits());
    assert_eq!(
        maximum_value(Format::Binary32),
        u64::from(f32::MAX.to_bits())
    );
    // The least subnormals, 2^-1074 and 2^-149, whose one set bit is the lowest.
    assert_eq!(minimum_value(Format::Binary64), 1);
    assert_eq!(minimum_value(Format::Binary32), 1);
    assert_eq!(binary64("4.9406564584124654e-324"), Some(1));
    assert_eq!(
        square_root(Format::Binary64, 2_f64.to_bits()),
        std::f64::consts::SQRT_2.to_bits()
    );
    assert_eq!(
        add(Format::Binary64, 0.1_f64.to_bits(), 0.2_f64.to_bits()),
        0.30000000000000004_f64.to_bits()
    );
    assert_eq!(
        from_integer(
            Format::Binary32,
            &((BigInt::one() << 60) + (BigInt::one() << 36) + 1)
        ),
        u64::from((((1_u64 << 60) + (1 << 37)) as f32).to_bits())
    );
    assert_eq!(
        to_integer(Format::Binary64, 2.5_f64.to_bits()),
        Some(BigInt::from(2))
    );
    assert_eq!(
        to_integer(Format::Binary64, (-3.5_f64).to_bits()),
        Some(BigInt::from(-4))
    );
}
