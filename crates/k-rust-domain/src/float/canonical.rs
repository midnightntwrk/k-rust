//! ```toml algorithm
//! id = "backend.float.canonical"
//! name = "exact Float literal rounding and canonical decimal encoding"
//! sites = ["canonical_float_text", "float_canonical_bits_estimate", "binary_above_range_text", "Literal::parse", "Magnitude::parse", "Other::plan", "Other::remote", "Other::range", "Plan::text", "Plan::named", "dyadic", "round", "round_ratio", "range_of", "exact_decimal", "kore_k_float_text", "kore_k_text"]
//! variable = "B = input bytes; O = output bytes; e = decimal input exponent; q = rounded binary quantum; w = largest bigint operand size in bits; A(w) = cost bound for a bigint arithmetic operation at that size; D(w) = bigint decimal parsing/formatting cost"
//! counters = []
//! no_counter = "This procedure has no dedicated counter; its callees retain their own measurements."
//! span = "none"
//! tests = ["crates/k-rust-domain/src/float/canonical/tests.rs"]
//!
//! [[cost]]
//! mode = "binary32 or binary64"
//! bound = "lexical/suffix parsing plus Rust's correctly rounded native float parser and canonical formatter; input cost depends on B, even though the result format is fixed. A literal the native parser reads as the largest finite value or an infinity is classified against the above-range boundary by the other-format plan (Other::plan, round), whose operands near that boundary are O(B + 2^M) bits"
//!
//! [[cost]]
//! mode = "other format admitted by the size estimate"
//! bound = "O(B + O) text work plus bigint parsing/formatting D(w), estimate/range arithmetic, a constant number of divisions/shifts for rounding, and powers of 5 or 10 requiring O(log(2 + |e|) + log(2 + |q|)) multiplications by exponentiation by squaring, each charged A(w). The estimate bounds the expensive exact significand arithmetic by MAX_FLOAT_CANONICAL_BITS; suffix and exponent fields still require input-sized parsing."
//!
//! [[cost]]
//! mode = "refusal or remote/special literal"
//! bound = "lexical and suffix/magnitude analysis and Other::plan before expensive exact conversion; zero format fields name no element, fields of one are uncomputed, and a plan beyond MAX_FLOAT_CANONICAL_BITS is refused. The estimator does not perform Plan::text's rounding or decimal expansion"
//!
//! [[cost]]
//! mode = "kore_k_float_text of an above-range literal"
//! bound = "the classification above, then O(O) text work writing the literal's exact rational D * 10^Q in full: O is about |D| + max(Q, 0) bytes, exponential in the exponent field's length, with no bound of its own; a huge exponent meets the run's memory or time bound"
//! ```
//!
//! The canonical text of a `Float` domain value: one text per value, in every format.
//!
//! A Float literal's mantissa and exponent name a rational number, rounded to nearest
//! (`domains.md`, "Floating-point numbers") as IEEE 754's correctly rounded decimal-to-binary
//! conversion under roundTiesToEven: ties to even, a nonzero value rounding to a zero to the zero
//! of its sign, and an `Infinity` lexeme the infinity of its sign (`docs/amendments.md`, AM-8),
//! in the format its suffix names: no suffix, `d` or `D` is binary64 (`p53x11`), `f` or `F` is
//! binary32 (`p24x8`), and `pNxM` has `N` bits of precision (the implicit bit included) and `M`
//! exponent bits, represented like an IEEE 754 format: `emax = 2^(M-1) - 1`, `emin = 1 - emax`,
//! with subnormals. The format is part of the value (`0.5f` and `0.5` are two values), the zeros
//! of the two signs are two values, and the literal syntax names one NaN per format.
//!
//! A literal is above range when its exact value, rounded to the format's precision with an
//! unbounded exponent under roundTiesToEven, exceeds the format's largest finite value `MAX` in
//! magnitude: IEEE 754's overflow condition ([`exceeds_largest_finite`]; at every format k-rust
//! computes, `|x| >= T = MAX + 1/2 ulp(MAX)`, inclusive). Which value such a literal names is
//! the registry row `float-literal-above-range` (kk:t90-float-literal-forms,
//! `out-of-range-literal`), whose decided default `overflow-to-infinity` reads it as the infinity
//! of its sign; the text names none, and a consumer reads the row where it computes with one.
//! It is classified when it is read, on its exact rational, never on a canonical decimal, and is
//! kept as a term of its own, keyed by its format and its exact rational: its above-range text
//! (below). This module never reads it as an infinity; the backend's hooks do so, recording the
//! reading. Every other literal rounds to nearest, so one between `MAX` and `T` reads as `MAX`.
//!
//! The canonical text of a value is:
//! - binary32 and binary64: the text the Float hooks write (`canonical_f32`, `canonical_f64`:
//!   `2.0000000000000000e+00p53x11`, `-0e+00p53x11`, `Infinityp53x11`, `NaNp24x8`), which
//!   round-trips; Rust's correctly rounded parse is the rounding. Each finite text reads back as
//!   its value, so it is in range, also at `MAX` (binary32's `3.40282347e+38` lies above `MAX`,
//!   below `T`, and reads back as `MAX`);
//! - every other format: the exact decimal `[-]De<Q>p<N>x<M>` of the rounded value `D * 10^Q`,
//!   with `D` a decimal integer without trailing zeros, the zeros `0e0p<N>x<M>` and
//!   `-0e0p<N>x<M>`, the specials `Infinityp<N>x<M>`, `-Infinityp<N>x<M>` and `NaNp<N>x<M>`, and
//!   `N` and `M` in canonical decimal. Every binary value has a finite decimal expansion, so the
//!   text is exact, unique, and itself a literal of the value.
//!
//! The above-range text of a literal, in every format, is `[-]D.e<Q>p<N>x<M>`: its exact rational
//! `D * 10^Q`, `D` a decimal integer without leading or trailing zeros and `Q` an integer in
//! canonical decimal (`-` for a negative one, no `+`), followed by a `.` and no fraction digit,
//! and the canonical suffix of its format. It is in FLOAT-SYNTAX and a literal of that same
//! rational, so it is its own canonical text and reads back as itself; two literals of one format
//! give one text exactly when their exact rationals are equal (`1.0e400` and `10.0e399` give
//! `1.e400p53x11`). No value's canonical text takes it: a value's text has either no `.` or a `.`
//! followed by digits, never `.e` ([`above_range_sign`] recognises it by that shape alone).
//!
//! A format whose precision or exponent-bits field is 0 names no format, so its literals name no
//! element. One whose field is 1 has no IEEE-like parameters (no trailing significand bit, or
//! `emin > emax`); k-rust does not compute it and refuses its literals as a bound of its own.
//!
//! The canonical text of a format other than binary32 and binary64 grows with the value's binary
//! exponent: a value `m * 2^e` with `e < 0` writes `D = m * 5^-e`, about `N + 2.32|e|` bits. The
//! text, and the exact arithmetic that finds it, are bounded by [`MAX_FLOAT_CANONICAL_BITS`],
//! estimated from the literal's digit count, its decimal exponent and the format before any
//! arithmetic beyond that size ([`float_canonical_bits_estimate`]); a literal beyond it is
//! refused (fail-closed), never read as another value. An above-range text holds the literal's
//! own digits, bounded the same way; one whose decimal exponent has more than
//! `REMOTE_EXPONENT_DIGITS` digits (and is not tiny) is refused too, since normalising that
//! exponent is arithmetic on a decimal of its length.

use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, Signed, ToPrimitive, Zero};

use super::{canonical_f32, canonical_f64, parse_f32, parse_f64};

/// The bound on the canonical text of a Float domain value of a format other than binary32 and
/// binary64: the bits of its decimal significand `D`, and of the exact arithmetic that rounds the
/// literal and writes `D`. 2^20 bits is 315,653 decimal digits.
pub const MAX_FLOAT_CANONICAL_BITS: u64 = 1 << 20;

/// Why a text has no canonical Float text.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FloatTextRefusal {
    /// The text is outside the lexical syntax of `Float` (FLOAT-SYNTAX): it names no element.
    NotALiteral,
    /// A precision or exponent-bits field is 0: the suffix names no format, so the text names
    /// no element.
    ZeroFormatField,
    /// A precision or exponent-bits field is 1: a format without IEEE-like parameters, which
    /// k-rust does not compute. The text names a value of that format; k-rust declines it.
    UncomputedFormat,
    /// The canonical text, or the exact arithmetic that finds it, is estimated above
    /// [`MAX_FLOAT_CANONICAL_BITS`]. The text names a value; k-rust declines to write it.
    BeyondBound {
        /// The estimate, in bits (saturating).
        estimate_bits: u64,
    },
}

impl FloatTextRefusal {
    /// True when the text names no element of any Float format; false when it names a value k-rust
    /// declines to build (a format with a field of 1, or a text beyond the bound).
    pub fn names_no_element(self) -> bool {
        matches!(self, Self::NotALiteral | Self::ZeroFormatField)
    }
}

/// The canonical text of the Float value the literal `token` names, or why it has none.
///
/// `2.0`, `2.0d`, `0.2e1`, `2.0p53x11`, `2.0p053x011` and `2.00000000000000001` all give
/// `2.0000000000000000e+00p53x11`; `1.0p11x5` and `1.0001p11x5` both give `1e0p11x5`.
pub fn canonical_float_text(token: &str) -> Result<String, FloatTextRefusal> {
    match Literal::parse(token)? {
        Literal::Binary32(body) => match parse_f32(body) {
            Some(value) => Ok(canonical_f32(value)),
            None => binary_above_range_text(body, 24, 8)?.ok_or(FloatTextRefusal::NotALiteral),
        },
        Literal::Binary64(body) => match parse_f64(body) {
            Some(value) => Ok(canonical_f64(value)),
            None => binary_above_range_text(body, 53, 11)?.ok_or(FloatTextRefusal::NotALiteral),
        },
        Literal::Other(other) => other.plan()?.text(),
    }
}

/// Why [`kore_k_float_text`] writes no text for a literal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum KoreKFloatRefusal {
    /// The literal names a NaN. No text is written: one NaN text for every NaN would erase the
    /// sign a computed NaN carries, which is an open point (the registry row
    /// `float-nan-sign-after-negation`, decided `rest`), so a final holding a NaN is left raw.
    NaN,
    /// The literal names an infinity: which value an infinity token names is open in kore.k
    /// (its writer, `floatDv`, answers a ticket there), so a final holding one is left raw.
    Infinity,
    /// The literal has no canonical text ([`canonical_float_text`]): it is outside FLOAT-SYNTAX,
    /// its suffix names no format, or k-rust declines its format or its size.
    Unreadable(FloatTextRefusal),
}

impl KoreKFloatRefusal {
    /// The refusal's kind, one word: `nan`, `infinity` or `unreadable`.
    pub fn kind(self) -> &'static str {
        match self {
            Self::NaN => "nan",
            Self::Infinity => "infinity",
            Self::Unreadable(_) => "unreadable",
        }
    }
}

impl std::fmt::Display for KoreKFloatRefusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NaN => write!(
                formatter,
                "the literal names a NaN, whose sign one text would erase (float-nan-sign-after-negation, rest)"
            ),
            Self::Infinity => write!(
                formatter,
                "the literal names an infinity, which kore.k's writer leaves open"
            ),
            Self::Unreadable(refusal) => {
                write!(
                    formatter,
                    "the literal has no canonical Float text: {refusal:?}"
                )
            }
        }
    }
}

impl std::error::Error for KoreKFloatRefusal {}

/// kore.k's spelling of the Float value the literal `token` (a `\dv`'s string, suffix included)
/// names, or why it has none.
///
/// Every finite binary value is a dyadic rational `I * 2^J`, and every dyadic rational has a
/// finite decimal expansion: for `J >= 0` it is the integer `I * 2^J`, and for `J < 0` it is
/// `I * 5^-J / 10^-J`, with exactly `-J` fractional digits when `I` is odd (the last one is 5's).
/// The spelling writes that exact expansion, so it is unique per value and reads back as the
/// value with no rounding:
/// - a nonzero value: `-` when it is negative, the integer part in decimal (`0` below one), `.`,
///   then the fractional digits, left-padded with zeros to the value's `-J` places and without
///   trailing zeros, or the single digit `0` for an integer;
/// - the zeros: `0.0` and `-0.0`, two values kept apart;
/// - then the suffix `pNxM` of the value's format, `N` and `M` in canonical decimal, in every
///   format: binary32 is `p24x8` and binary64 `p53x11`, never `f`, `d` or none.
///
/// So `1500.0`, `1.5e3` and `1.5000000000000000e+03p53x11` all give `1500.0p53x11`, and `0.1f`
/// gives `0.100000001490116119384765625p24x8`. This is the form kore.k's writer (`floatDv`)
/// writes.
///
/// An above-range literal (the module documentation) is written the same way from its own
/// rational, with no rounding: `-` when it is negative (a written `+` is dropped), then its exact
/// decimal `D * 10^Q` (`D` without leading or trailing zeros), the integer written in full and
/// `.0` when `Q >= 0`, else its integer part, `.` and its `-Q` fractional digits, the last one
/// nonzero; then `pNxM`. Every reading of kk:t90-float-literal-forms's `out-of-range-literal` is a
/// function of the literal's rational and format, which this text keeps, so it is faithful under
/// each of them, and it is one text per rational and format: `1.0e39f`, `10.0e38f` and
/// `1.e39p24x8` all give `1` and 39 zeros, then `.0p24x8`. kore.k's writer (rule
/// `t90-out-of-range-canonical-spelling`) writes the same text. It is not a value's spelling and
/// says nothing of what the literal names.
///
/// It is meant for normalising a backend's Float finals, which are texts of values in binary32
/// or binary64, into kore.k's spelling so that two ends compare by value. It is not a decision of
/// what a literal names. The value is read as [`canonical_float_text`] reads it, which is not
/// kore.k's reading at four kinds of literal (ticket `krust-float-reader-kore-k-differences`):
/// - a literal midway between two values: rounded here to the even one; kore.k's reader gives no
///   value (its ticket FLOAT-ROUND);
/// - a signed mantissa with no integer part, `+.5` and `-.5`: outside FLOAT-SYNTAX here, so
///   refused as unreadable; kore.k's reader reads them by t90's prose form;
/// - a format other than binary32 and binary64: computed here; kore.k's reader tickets it;
/// - a literal beyond [`MAX_FLOAT_CANONICAL_BITS`]: it names a value, which k-rust declines to
///   write because its text is beyond that resource bound of the build (ruling a8); the refusal
///   keeps the kind `Unreadable` and names the bound, and kore.k's reader has no such limit.
///
/// A backend's finals avoid the last three by construction (standard formats, at most 17
/// significant digits). The first does not arise either: a final is the value's decimal rounded to
/// 17 digits, strictly closer to that value than half the gap to either neighbour, so it is no
/// midpoint.
///
/// # Errors
///
/// A NaN and an infinity, which are written by no spelling here ([`KoreKFloatRefusal::NaN`] and
/// [`KoreKFloatRefusal::Infinity`] say why), and a literal [`canonical_float_text`] refuses.
pub fn kore_k_float_text(token: &str) -> Result<String, KoreKFloatRefusal> {
    use KoreKFloatRefusal as Refused;
    let unreadable = Refused::Unreadable;
    // An above-range literal's own rational, written in full. The writing adds no size bound: K's
    // text bounds no literal's exponent, so a huge one meets the run's memory or time bound, not a
    // refusal. (The reading before it, `Other::plan` and `Other::remote`, still declines digits
    // beyond MAX_FLOAT_CANONICAL_BITS and a decimal exponent of more than 20 digits.)
    let above_range = |other: &Other<'_>| {
        let Magnitude::Finite { digits, exponent } = &other.magnitude else {
            unreachable!("an above-range literal is finite")
        };
        kore_k_text(other.negative, Some((digits, exponent)), &other.suffix())
    };
    let binary = |value: Option<(bool, bool, bool, BigUint, i64)>,
                  body: &str,
                  precision: u32,
                  exponent_bits: u32| {
        let Some((nan, infinite, negative, significand, quantum)) = value else {
            return match binary_above_range_text(body, precision, exponent_bits)
                .map_err(unreadable)?
            {
                Some(_) => Ok(above_range(&binary_other(body, precision, exponent_bits))),
                None => Err(unreadable(FloatTextRefusal::NotALiteral)),
            };
        };
        if nan {
            return Err(Refused::NaN);
        }
        if infinite {
            return Err(Refused::Infinity);
        }
        let suffix = format!("p{precision}x{exponent_bits}");
        if significand.is_zero() {
            return Ok(kore_k_text(negative, None, &suffix));
        }
        let (digits, exponent) = exact_decimal(significand, BigInt::from(quantum));
        Ok(kore_k_text(negative, Some((&digits, &exponent)), &suffix))
    };
    match Literal::parse(token).map_err(unreadable)? {
        Literal::Binary32(body) => binary(parse_f32(body).map(binary32_parts), body, 24, 8),
        Literal::Binary64(body) => binary(parse_f64(body).map(binary64_parts), body, 53, 11),
        Literal::Other(other) => {
            let suffix = other.suffix();
            match other.plan().map_err(unreadable)?.named() {
                Named::NaN => Err(Refused::NaN),
                Named::Infinity => Err(Refused::Infinity),
                Named::AboveRange => Ok(above_range(&other)),
                Named::Zero => Ok(kore_k_text(other.negative, None, &suffix)),
                Named::Decimal { digits, exponent } => Ok(kore_k_text(
                    other.negative,
                    Some((&digits, &exponent)),
                    &suffix,
                )),
            }
        }
    }
}

/// A binary32 value as `(nan, infinite, negative, significand, quantum)`, its magnitude
/// `significand * 2^quantum` when finite: the IEEE 754 encoding's fields (a biased exponent field
/// of 0 is a subnormal or zero, `significand * 2^-149`; else the implicit bit is set).
fn binary32_parts(value: f32) -> (bool, bool, bool, BigUint, i64) {
    let bits = value.to_bits();
    let field = i64::from((bits >> 23) & 0xff);
    let fraction = bits & 0x7f_ffff;
    let (significand, quantum) = if field == 0 {
        (fraction, -149)
    } else {
        (fraction | (1 << 23), field - 150)
    };
    (
        value.is_nan(),
        value.is_infinite(),
        value.is_sign_negative(),
        BigUint::from(significand),
        quantum,
    )
}

/// A binary64 value as [`binary32_parts`] gives a binary32 one (a field of 0 is
/// `significand * 2^-1074`).
fn binary64_parts(value: f64) -> (bool, bool, bool, BigUint, i64) {
    let bits = value.to_bits();
    let field = i64::try_from((bits >> 52) & 0x7ff).expect("11 bits");
    let fraction = bits & 0xf_ffff_ffff_ffff;
    let (significand, quantum) = if field == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1 << 52), field - 1075)
    };
    (
        value.is_nan(),
        value.is_infinite(),
        value.is_sign_negative(),
        BigUint::from(significand),
        quantum,
    )
}

/// kore.k's spelling ([`kore_k_float_text`]) of the value of sign `negative` whose magnitude is
/// `digits * 10^exponent` (`digits` without leading or trailing zeros), or zero for `None`,
/// followed by `suffix`. A value's exponent is within [`MAX_FLOAT_CANONICAL_BITS`]; an
/// above-range literal's is bounded by nothing, and a text longer than the address space holds is
/// a stop of the host's memory, not a refusal.
fn kore_k_text(negative: bool, decimal: Option<(&str, &BigInt)>, suffix: &str) -> String {
    let sign = if negative { "-" } else { "" };
    let Some((digits, exponent)) = decimal else {
        return format!("{sign}0.0{suffix}");
    };
    let length = "a text of that length exceeds the address space";
    if !exponent.is_negative() {
        let zeros = exponent.to_usize().expect(length);
        return format!("{sign}{digits}{}.0{suffix}", "0".repeat(zeros));
    }
    let places = exponent.magnitude().to_usize().expect(length);
    let padded = format!("{digits:0>width$}", width = places + 1);
    let (whole, fraction) = padded.split_at(padded.len() - places);
    format!("{sign}{whole}.{fraction}{suffix}")
}

/// The sign of the Float domain value whose canonical text is `text` when that text is an
/// above-range text (`[-]D.e<Q>p<N>x<M>`, the module documentation): `Some(true)` for a negative
/// one, `None` for every other text. It reads the shape alone, which no value's canonical text
/// takes; the literal was classified on its exact rational when it was read.
pub fn above_range_sign(text: &str) -> Option<bool> {
    let natural = |text: &str| {
        !text.is_empty() && !text.starts_with('0') && text.bytes().all(|byte| byte.is_ascii_digit())
    };
    let (negative, unsigned) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text),
    };
    let (digits, rest) = unsigned.split_once(".e")?;
    let (exponent, suffix) = rest.split_once('p')?;
    let (precision, exponent_bits) = suffix.split_once('x')?;
    let exponent_canonical = match exponent.strip_prefix('-') {
        Some(magnitude) => natural(magnitude),
        None => exponent == "0" || natural(exponent),
    };
    let field = |text: &str| natural(text) && text != "1";
    (natural(digits)
        && !digits.ends_with('0')
        && exponent_canonical
        && field(precision)
        && field(exponent_bits))
    .then_some(negative)
}

/// The canonical text of the infinity of the format and sign of the above-range text `text`
/// ([`above_range_sign`]), `None` for every other text: the value krust's own pick at the row
/// `float-literal-above-range`, `overflow-to-infinity` (IEEE 754's overflow of a conversion under
/// roundTiesToEven), gives such a literal. The literal stays its own term; this is the value a
/// step that takes the pick reads it as.
pub fn above_range_overflow_text(text: &str) -> Option<String> {
    let negative = above_range_sign(text)?;
    let (_, suffix) = text.rsplit_once('p')?;
    let sign = if negative { "-" } else { "" };
    canonical_float_text(&format!("{sign}Infinityp{suffix}")).ok()
}

/// The above-range text of the binary32 or binary64 literal body `body` (of the format of
/// `precision` and `exponent_bits`) when its exact value is at or above the format's above-range
/// boundary in magnitude, `None` when it names a value, or why it has no text. The
/// other-format plan decides it, on the literal's exact rational; [`super::parse_f32`] and
/// [`super::parse_f64`] ask it only of a body Rust's parse reads as the largest finite value or
/// an infinity, the only ones that can lie at the boundary or above it.
pub(super) fn binary_above_range_text(
    body: &str,
    precision: u32,
    exponent_bits: u32,
) -> Result<Option<String>, FloatTextRefusal> {
    let text = binary_other(body, precision, exponent_bits)
        .plan()?
        .text()?;
    Ok(above_range_sign(&text).is_some().then_some(text))
}

/// The binary32 or binary64 literal body `body` as a literal of the general rounding.
fn binary_other(body: &str, precision: u32, exponent_bits: u32) -> Other<'_> {
    let (negative, magnitude) = Magnitude::parse(body);
    Other {
        negative,
        magnitude,
        precision: precision.into(),
        exponent_bits: exponent_bits.into(),
        _body: body,
    }
}

/// [`float_canonical_bits_estimate`] of a binary32 or binary64 literal body: 64 bits, but for a
/// body Rust's parse reads as the largest finite value or an infinity (`near`), whose canonical
/// text may be its above-range text, holding its own digits: the general plan's estimate.
fn binary_estimate(
    body: &str,
    near: bool,
    precision: u32,
    exponent_bits: u32,
) -> Result<u64, FloatTextRefusal> {
    if !near || body.strip_prefix(['+', '-']).unwrap_or(body) == "Infinity" {
        return Ok(64);
    }
    Ok(binary_other(body, precision, exponent_bits)
        .plan()?
        .estimate_bits
        .max(64))
}

/// An upper bound, in bits, on the canonical text of the Float literal `token` (its decimal
/// significand) and on the exact arithmetic that finds it, computed with no arithmetic on
/// numbers larger than [`MAX_FLOAT_CANONICAL_BITS`] bits. A literal whose estimate exceeds the
/// bound is refused (`BeyondBound`). binary32 and binary64 texts are at most 64 bits.
///
/// The frontend's constant fold uses it to leave unfolded a Float result whose canonical text
/// the backend would refuse.
pub fn float_canonical_bits_estimate(token: &str) -> Result<u64, FloatTextRefusal> {
    match Literal::parse(token)? {
        Literal::Binary32(body) => {
            let near = body
                .parse::<f32>()
                .is_ok_and(|value| value.is_infinite() || value.abs() == f32::MAX);
            binary_estimate(body, near, 24, 8)
        }
        Literal::Binary64(body) => {
            let near = body
                .parse::<f64>()
                .is_ok_and(|value| value.is_infinite() || value.abs() == f64::MAX);
            binary_estimate(body, near, 53, 11)
        }
        Literal::Other(other) => Ok(other.plan()?.estimate_bits),
    }
}

/// `log2(10)` and `log2(5)` bracketed by rationals over `10^9`: `LOW / 10^9 < log2 < HIGH / 10^9`.
const LOG2_10: (u64, u64) = (3_321_928_094, 3_321_928_095);
const LOG2_5: (u64, u64) = (2_321_928_094, 2_321_928_095);
const LOG_SCALE: u64 = 1_000_000_000;

/// How far `ceil(L * log2(10))` can exceed the bits of an `L`-digit integer: the integer is at
/// least `10^(L-1)`, which is `log2(10)` bits fewer, plus the rounding of the bracket.
const DIGIT_ESTIMATE_SLACK: u64 = 8;

/// A Float literal split into its body and its format.
enum Literal<'a> {
    Binary32(&'a str),
    Binary64(&'a str),
    Other(Other<'a>),
}

/// A literal of a format other than binary32 and binary64, both fields at least 2.
struct Other<'a> {
    negative: bool,
    magnitude: Magnitude,
    precision: BigUint,
    exponent_bits: BigUint,
    _body: &'a str,
}

/// The magnitude a literal's body names.
enum Magnitude {
    NaN,
    Infinity,
    Zero,
    /// `digits * 10^exponent`, `digits` a decimal integer without leading or trailing zeros.
    Finite {
        digits: String,
        exponent: BigInt,
    },
    /// A nonzero value whose written decimal exponent has `exponent_digits` digits, more than
    /// `REMOTE_EXPONENT_DIGITS` (its magnitude is at least `10^(exponent_digits - 1)`), negative
    /// when `tiny`, beside a mantissa of `mantissa_length` characters: `|log10 v|` is at least
    /// `10^(exponent_digits - 1) - mantissa_length`, beyond `3 * 10^19` binades.
    Remote {
        tiny: bool,
        exponent_digits: usize,
        mantissa_length: usize,
    },
}

/// The digits of a decimal exponent beyond which the exponent is not parsed: `10^20` is far
/// beyond every exponent a computed canonical text can have (`MAX_FLOAT_CANONICAL_BITS` bits).
const REMOTE_EXPONENT_DIGITS: usize = 20;

impl<'a> Literal<'a> {
    fn parse(token: &'a str) -> Result<Self, FloatTextRefusal> {
        if !super::is_float_syntax(token) {
            return Err(FloatTextRefusal::NotALiteral);
        }
        let (body, format) = super::split_token(token);
        let Some(format) = format else {
            return Err(FloatTextRefusal::ZeroFormatField);
        };
        if format.has_a_field_of_one() {
            return Err(FloatTextRefusal::UncomputedFormat);
        }
        if format.is_binary32() {
            return Ok(Self::Binary32(body));
        }
        if format.is_binary64() {
            return Ok(Self::Binary64(body));
        }
        let super::FloatFormat {
            precision,
            exponent_bits,
        } = format;
        let (negative, magnitude) = Magnitude::parse(body);
        Ok(Self::Other(Other {
            negative,
            magnitude,
            precision,
            exponent_bits,
            _body: body,
        }))
    }
}

impl Magnitude {
    /// The sign and magnitude of a body in FLOAT-SYNTAX (without its suffix).
    fn parse(body: &str) -> (bool, Self) {
        if body == "NaN" {
            return (false, Self::NaN);
        }
        let (negative, unsigned) = match body.as_bytes().first() {
            Some(b'-') => (true, &body[1..]),
            Some(b'+') => (false, &body[1..]),
            _ => (false, body),
        };
        if unsigned == "Infinity" {
            return (negative, Self::Infinity);
        }
        let (mantissa, exponent) = match unsigned.split_once(['e', 'E']) {
            Some((mantissa, exponent)) => (mantissa, Some(exponent)),
            None => (unsigned, None),
        };
        let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
        let all = format!("{whole}{fraction}");
        let significant = all.trim_start_matches('0');
        let trimmed = significant.trim_end_matches('0');
        if trimmed.is_empty() {
            return (negative, Self::Zero);
        }
        let (sign, magnitude) = match exponent {
            Some(exponent) => match exponent.as_bytes().first() {
                Some(b'-') => (Sign::Minus, &exponent[1..]),
                Some(b'+') => (Sign::Plus, &exponent[1..]),
                _ => (Sign::Plus, exponent),
            },
            None => (Sign::Plus, "0"),
        };
        let magnitude = magnitude.trim_start_matches('0');
        // An exponent of more than `REMOTE_EXPONENT_DIGITS` digits is decided by its length and
        // sign ([`Magnitude::Remote`]), never parsed: parsing is quadratic in its length.
        if magnitude.len() > REMOTE_EXPONENT_DIGITS {
            return (
                negative,
                Self::Remote {
                    tiny: sign == Sign::Minus,
                    exponent_digits: magnitude.len(),
                    mantissa_length: mantissa.len(),
                },
            );
        }
        let mut exponent = if magnitude.is_empty() {
            BigInt::zero()
        } else {
            BigInt::from_biguint(sign, magnitude.parse().expect("decimal digits"))
        };
        exponent -= fraction.len();
        exponent += significant.len() - trimmed.len();
        (
            negative,
            Self::Finite {
                digits: trimmed.to_owned(),
                exponent,
            },
        )
    }
}

/// The exponent range of a format: `Unbounded` when `emax` exceeds every exponent the value
/// could reach by more than its precision, so that neither overflow nor subnormals can occur and
/// `emax` (possibly `2^(2^40)`) is never materialized.
enum Range {
    Unbounded,
    Bounded { emax: BigInt, emin: BigInt },
}

/// What rounding a finite literal in its format leads to, with the estimate of its cost.
struct Plan<'a> {
    other: &'a Other<'a>,
    estimate_bits: u64,
    outcome: Outcome,
}

enum Outcome {
    /// The format's NaN.
    NaN,
    /// The infinity of the literal's sign.
    Infinity,
    /// The zero of the literal's sign: a zero literal, or an underflow decided by exponent bounds
    /// alone.
    Zero,
    /// The literal is above range, decided by exponent bounds alone: its above-range text.
    AboveRange,
    /// The value is exactly representable: its exact decimal is the literal's own digits and
    /// exponent.
    Exact,
    /// The value is rounded to `precision` bits (at most the bound) in this range.
    Round {
        significand: BigUint,
        exponent: BigInt,
        precision: u64,
        range: Range,
    },
}

impl Other<'_> {
    fn suffix(&self) -> String {
        format!("p{}x{}", self.precision, self.exponent_bits)
    }

    fn signed(&self, text: &str) -> String {
        let sign = if self.negative { "-" } else { "" };
        format!("{sign}{text}{}", self.suffix())
    }

    /// The above-range text of this finite literal: its own trimmed digits and normalised
    /// exponent, `[-]D.e<Q>p<N>x<M>`.
    fn above_range_text(&self) -> String {
        let Magnitude::Finite { digits, exponent } = &self.magnitude else {
            unreachable!("an above-range literal is finite")
        };
        self.signed(&format!("{digits}.e{exponent}"))
    }

    fn plan(&self) -> Result<Plan<'_>, FloatTextRefusal> {
        let small = |outcome| {
            Ok(Plan {
                other: self,
                estimate_bits: 1,
                outcome,
            })
        };
        let (digits, exponent) = match &self.magnitude {
            Magnitude::NaN => return small(Outcome::NaN),
            Magnitude::Infinity => return small(Outcome::Infinity),
            Magnitude::Zero => return small(Outcome::Zero),
            Magnitude::Remote {
                tiny,
                exponent_digits,
                mantissa_length,
            } => {
                self.remote(*tiny, *exponent_digits, *mantissa_length)?;
                return small(Outcome::Zero);
            }
            Magnitude::Finite { digits, exponent } => (digits, exponent),
        };
        let precision = BigInt::from(self.precision.clone());
        // `10^(d10) <= v < 10^(d10 + 1)`, so `log2 v` lies in `[d10, d10 + 1) * log2(10)`.
        let d10 = exponent + (digits.len() - 1);
        let e2_low = scale_floor(&d10, LOG2_10) - 1;
        let e2_high = scale_ceil(&(&d10 + 1), LOG2_10);
        let range = self.range(&e2_low, &e2_high);
        // `v < 2^(emin - N)`, below half the least subnormal `2^(emin - N + 1)`.
        if let Range::Bounded { emin, .. } = &range
            && e2_high < emin - &precision
        {
            return small(Outcome::Zero);
        }
        let bound = BigInt::from(MAX_FLOAT_CANONICAL_BITS);
        let refuse = |estimate: &BigInt| FloatTextRefusal::BeyondBound {
            estimate_bits: estimate.to_u64().unwrap_or(u64::MAX),
        };
        // The literal's digits, below `10^L`: estimated from their count first (within a few
        // bits of their size), then measured, so that a canonical text, whose significand is
        // its own digits, is refused exactly when its significand exceeds the bound, and every
        // text load accepts has a canonical text load accepts too.
        let digit_estimate = scale_ceil(&BigInt::from(digits.len()), LOG2_10);
        if digit_estimate > &bound + DIGIT_ESTIMATE_SLACK {
            return Err(refuse(&digit_estimate));
        }
        let value: BigUint = digits.parse().expect("decimal digits");
        let digit_bits = BigInt::from(value.bits());
        if digit_bits > bound {
            return Err(refuse(&digit_bits));
        }
        // `v >= 2^(emax + 1)`, beyond the above-range boundary `(2^(N+1) - 1) * 2^(emax - N)`:
        // its above-range text is its own digits.
        if let Range::Bounded { emax, .. } = &range
            && e2_low > *emax
        {
            return Ok(Plan {
                other: self,
                estimate_bits: digit_bits.to_u64().expect("within the bound"),
                outcome: Outcome::AboveRange,
            });
        }
        // An exactly representable value is written with the literal's own digits; whether it
        // is one is decided on its binary form `odd * 2^shift`, computed within the bound.
        let mut work = digit_bits.clone();
        let mut exact_e2 = None;
        if let Some(dyadic_bits) = dyadic_bits(exponent, &digit_bits) {
            work = work.max(dyadic_bits);
            if work > bound {
                return Err(refuse(&work));
            }
            if let Some((odd, shift)) = dyadic(value.clone(), exponent) {
                let bits = BigInt::from(odd.bits());
                let e2: BigInt = &shift + &bits - 1;
                // In range, and its lowest bit at or above the least subnormal's,
                // `2^(emin - N + 1)`.
                let fits = match &range {
                    Range::Unbounded => true,
                    Range::Bounded { emax, emin } => e2 <= *emax && shift > emin - &precision,
                };
                if bits <= precision && fits {
                    return Ok(Plan {
                        other: self,
                        estimate_bits: work.to_u64().expect("within the bound"),
                        outcome: Outcome::Exact,
                    });
                }
                exact_e2 = Some(e2);
            }
        }
        // Rounded to `N` bits with the quantum `2^u`, `u = max(e2, emin) - N + 1`: `D` has at
        // most `N + 2.33 * -u` bits for `u < 0` and `e2 + 2` for `u >= 0`; the exact quotient
        // works on `m * 10^max(q, 0) * 2^max(-u, 0)` and `10^max(-q, 0) * 2^max(u, 0)`.
        let (e2_low, e2_high) = match &exact_e2 {
            Some(e2) => (e2.clone(), e2.clone()),
            None => (e2_low, e2_high),
        };
        let floor_at = |e2: &BigInt| match &range {
            Range::Unbounded => e2.clone(),
            Range::Bounded { emin, .. } => e2.max(emin).clone(),
        };
        let quantum_low: BigInt = floor_at(&e2_low) - &precision + 1;
        let quantum_high: BigInt = floor_at(&e2_high) - &precision + 1;
        let zero = BigInt::zero();
        let significand_bits = if quantum_low.is_negative() {
            &precision + scale_ceil(&-&quantum_low, LOG2_5) + 1
        } else {
            zero.clone()
        }
        .max(if quantum_high.is_negative() {
            zero.clone()
        } else {
            &e2_high + 2
        });
        let numerator_bits = &digit_bits
            + scale_ceil(&exponent.max(&zero).clone(), LOG2_10)
            + (-&quantum_low).max(zero.clone())
            + 1;
        let denominator_bits =
            scale_ceil(&(-exponent).max(zero.clone()), LOG2_10) + quantum_high.max(zero) + 1;
        let estimate = work
            .max(significand_bits)
            .max(numerator_bits)
            .max(denominator_bits);
        if estimate > bound {
            return Err(refuse(&estimate));
        }
        Ok(Plan {
            other: self,
            estimate_bits: estimate.to_u64().expect("within the bound"),
            outcome: Outcome::Round {
                significand: value,
                exponent: exponent.clone(),
                precision: self.precision.to_u64().expect("within the bound"),
                range,
            },
        })
    }

    /// Whether a value whose decimal exponent has more than `REMOTE_EXPONENT_DIGITS` digits is
    /// the zero of its sign (`Ok`), decided from the exponent's length and sign, or refused. Its
    /// binary exponent `e2` is beyond
    /// `3 * 10^19` in magnitude, so its exact decimal, or the arithmetic that would find it, has
    /// more bits than the bound unless the value underflows. With an exponent field `M <= 64`
    /// (`emax < 2^63`), a small one underflows when `e2` is below `emin - N`, decided with the
    /// exponent's magnitude taken as at least `10^(min(digits - 1, digits of N + 22))`. Every
    /// other case is refused: a large value (above range at such a field) among them, since its
    /// above-range text normalises an exponent of that many digits.
    fn remote(
        &self,
        tiny: bool,
        exponent_digits: usize,
        mantissa_length: usize,
    ) -> Result<(), FloatTextRefusal> {
        let refused = Err(FloatTextRefusal::BeyondBound {
            estimate_bits: u64::MAX,
        });
        let Some(exponent_bits) = self.exponent_bits.to_u64().filter(|bits| *bits <= 64) else {
            return refused;
        };
        if !tiny {
            return refused;
        }
        let emax = (BigInt::one() << (exponent_bits - 1)) - 1;
        let emin = 1 - emax;
        let precision = BigInt::from(self.precision.clone());
        let power = (exponent_digits - 1).min(self.precision.bits() as usize / 3 + 22);
        // `d10 + 1 <= mantissa_length - 10^power`, and `log2 v < (d10 + 1) * log2(10)`.
        let d10_next = BigInt::from(mantissa_length) - BigInt::from(10_u8).pow(power as u32);
        let e2_high = scale_ceil(&d10_next, LOG2_10);
        if e2_high < emin - precision {
            Ok(())
        } else {
            refused
        }
    }

    fn range(&self, e2_low: &BigInt, e2_high: &BigInt) -> Range {
        range_of(&self.precision, &self.exponent_bits, e2_low, e2_high)
    }
}

/// The exponent range of the format of `precision` and `exponent_bits` for a value whose binary
/// exponent lies in `[e2_low, e2_high]` ([`Range`]).
fn range_of(
    precision: &BigUint,
    exponent_bits: &BigUint,
    e2_low: &BigInt,
    e2_high: &BigInt,
) -> Range {
    let reach = e2_low.bits().max(e2_high.bits()) + precision.bits() + 4;
    if *exponent_bits > BigUint::from(reach) + 1_u8 {
        return Range::Unbounded;
    }
    let emax = (BigInt::one() << (exponent_bits.to_u64().expect("small") - 1)) - 1;
    let emin = 1 - &emax;
    Range::Bounded { emax, emin }
}

/// The value a literal of a format other than binary32 and binary64 names, its sign aside.
enum Named {
    NaN,
    Infinity,
    Zero,
    /// No value: the literal is above range.
    AboveRange,
    /// The nonzero finite value `digits * 10^exponent`, exactly: `digits` a decimal integer
    /// without leading or trailing zeros.
    Decimal {
        digits: String,
        exponent: BigInt,
    },
}

impl Plan<'_> {
    /// The value the literal names: the plan carried out.
    fn named(self) -> Named {
        let other = self.other;
        match self.outcome {
            Outcome::NaN => Named::NaN,
            Outcome::Infinity => Named::Infinity,
            Outcome::Zero => Named::Zero,
            Outcome::AboveRange => Named::AboveRange,
            Outcome::Exact => {
                let Magnitude::Finite { digits, exponent } = &other.magnitude else {
                    unreachable!("an exact plan is of a finite literal")
                };
                Named::Decimal {
                    digits: digits.clone(),
                    exponent: exponent.clone(),
                }
            }
            Outcome::Round {
                significand,
                exponent,
                precision,
                range,
            } => match round(significand, &exponent, precision, &range) {
                Rounded::Zero => Named::Zero,
                Rounded::AboveRange => Named::AboveRange,
                Rounded::Finite(significand, quantum) => {
                    let (digits, exponent) = exact_decimal(significand, quantum);
                    Named::Decimal { digits, exponent }
                }
            },
        }
    }

    fn text(self) -> Result<String, FloatTextRefusal> {
        let other = self.other;
        Ok(match self.named() {
            Named::NaN => format!("NaN{}", other.suffix()),
            Named::Infinity => other.signed("Infinity"),
            Named::Zero => other.signed("0e0"),
            Named::AboveRange => other.above_range_text(),
            Named::Decimal { digits, exponent } => other.signed(&format!("{digits}e{exponent}")),
        })
    }
}

/// The bits `5^|q|` (and `m * 5^q`) take when the value `m * 10^q` may be dyadic: always for
/// `q >= 0`, and for `q < 0` only when `5^|q|` can divide `m`, that is when `|q| * log2(5)` is
/// below the digits' bits `B`; `None` when it cannot be dyadic.
fn dyadic_bits(exponent: &BigInt, digit_bits: &BigInt) -> Option<BigInt> {
    if exponent.is_negative() {
        let five_bits = scale_floor(&-exponent, LOG2_5);
        (five_bits < *digit_bits).then(|| digit_bits.clone())
    } else {
        Some(digit_bits + scale_ceil(exponent, LOG2_5) + 1)
    }
}

/// `value * 10^exponent` as `odd * 2^shift` with `odd` odd, when it is dyadic.
fn dyadic(value: BigUint, exponent: &BigInt) -> Option<(BigUint, BigInt)> {
    let power = exponent.magnitude().to_u32().expect("within the bound");
    let fives = BigUint::from(5_u8).pow(power);
    let (whole, shift) = if exponent.is_negative() {
        let (quotient, remainder) = (&value / &fives, &value % &fives);
        if !remainder.is_zero() {
            return None;
        }
        (quotient, exponent.clone())
    } else {
        (value * fives, exponent.clone())
    };
    let zeros = whole.trailing_zeros().expect("a nonzero value");
    Some((whole >> zeros, shift + zeros))
}

enum Rounded {
    Zero,
    /// At or above the format's above-range boundary in magnitude: no value.
    AboveRange,
    /// `significand * 2^quantum`.
    Finite(BigUint, BigInt),
}

/// `digits * 10^exponent` rounded to nearest, ties to even, with `precision` significant bits in
/// `range`, with subnormals; above range where [`exceeds_largest_finite`] says.
fn round(digits: BigUint, exponent: &BigInt, precision: u64, range: &Range) -> Rounded {
    let power = exponent.magnitude().to_u32().expect("within the bound");
    let tens = BigUint::from(10_u8).pow(power);
    let (numerator, denominator) = if exponent.is_negative() {
        (digits, tens)
    } else {
        (digits * tens, BigUint::one())
    };
    round_ratio(numerator, denominator, precision, range)
}

/// The positive rational `numerator / denominator` rounded to nearest, ties to even, with
/// `precision` significant bits in `range`, with subnormals; above range where
/// [`exceeds_largest_finite`] says. This is the one rounding of an exact rational to a format:
/// a literal's decimal ([`round`]) and every conversion of `value` ([`value::round_to_format`])
/// go through it.
fn round_ratio(
    mut numerator: BigUint,
    mut denominator: BigUint,
    precision: u64,
    range: &Range,
) -> Rounded {
    // `e2 = floor(log2(numerator / denominator))`.
    let mut e2 = numerator.bits() as i64 - denominator.bits() as i64;
    let at_least = |e2: i64| {
        if e2 >= 0 {
            numerator >= (&denominator << e2)
        } else {
            (&numerator << -e2) >= denominator
        }
    };
    if !at_least(e2) {
        e2 -= 1;
    }
    let precision = i64::try_from(precision).expect("within the bound");
    let floor = match range {
        Range::Unbounded => e2,
        Range::Bounded { emin, .. } => e2.max(emin.to_i64().unwrap_or(i64::MIN)),
    };
    let mut quantum = floor - precision + 1;
    if quantum <= 0 {
        numerator <<= -quantum;
    } else {
        denominator <<= quantum;
    }
    let mut significand = &numerator / &denominator;
    let twice_remainder = (&numerator % &denominator) << 1;
    if twice_remainder > denominator || (twice_remainder == denominator && significand.bit(0)) {
        significand += 1_u8;
    }
    if significand.bits() as i64 > precision {
        significand >>= 1;
        quantum += 1;
    }
    if significand.is_zero() {
        return Rounded::Zero;
    }
    if let Range::Bounded { emax, .. } = range
        && exceeds_largest_finite(&significand, quantum, emax)
    {
        return Rounded::AboveRange;
    }
    Rounded::Finite(significand, BigInt::from(quantum))
}

/// The above-range test of a format whose fields are both at least 2, IEEE 754's overflow
/// condition: a literal is above range when its exact value, rounded to the format's precision
/// `p` with an unbounded exponent under roundTiesToEven, exceeds the format's largest finite value
/// `MAX = (2^p - 1) * 2^(emax - p + 1)` in magnitude. `significand * 2^quantum` is that rounded
/// magnitude, `significand` of at most `p` bits, as [`round`] computes it: its grid is the
/// unbounded exponent's wherever the value's binade is at least `emin`; below `emin` the value is
/// below `2^emin <= MAX` and rounds to at most `2^emin`, in range on either grid.
///
/// A `p`-bit significand whose top bit is at most `2^emax` is at most `MAX`, so the test is that
/// the rounded value's top bit exceeds `emax`. Such a format's `MAX` is normal (`emax >= 1 >=
/// emin`), so the test is `|x| >= T` with `T = (2^(p+1) - 1) * 2^(emax - p)`, inclusive: at `T` the
/// tie goes to the even neighbour `2^(emax + 1)`, which exceeds `MAX`. This is the one statement
/// of the boundary, which the early decision of [`Other::plan`] (`|x| >= 2^(emax + 1)`) only
/// shortcuts.
fn exceeds_largest_finite(significand: &BigUint, quantum: i64, emax: &BigInt) -> bool {
    BigInt::from(quantum + significand.bits() as i64 - 1) > *emax
}

/// The exact decimal `D * 10^Q` of the nonzero `significand * 2^quantum`: `D`'s digits, without
/// leading or trailing zeros, and `Q`. For `quantum < 0` with `significand = odd * 2^z`, the value
/// is `odd * 5^k / 10^k` with `k = -(quantum + z)`, whose last digit is 5's.
fn exact_decimal(significand: BigUint, quantum: BigInt) -> (String, BigInt) {
    let zeros = significand.trailing_zeros().expect("a nonzero significand");
    let odd = significand >> zeros;
    let quantum = quantum + zeros;
    if quantum.is_negative() {
        let power = quantum.magnitude().to_u32().expect("within the bound");
        let digits = odd * BigUint::from(5_u8).pow(power);
        (digits.to_string(), quantum)
    } else {
        let shift = quantum.to_u64().expect("within the bound");
        let integer = (odd << shift).to_string();
        let trimmed = integer.trim_end_matches('0');
        let exponent = BigInt::from(integer.len() - trimmed.len());
        (trimmed.to_owned(), exponent)
    }
}

/// `floor(x * log)` for the logarithm bracketed by `(low, high)` over `LOG_SCALE`: a lower bound
/// of `x * log` whatever the sign of `x`.
fn scale_floor(x: &BigInt, (low, high): (u64, u64)) -> BigInt {
    let factor = if x.is_negative() { high } else { low };
    floor_div(&(x * factor), LOG_SCALE)
}

/// `ceil(x * log)`: an upper bound of `x * log` whatever the sign of `x`.
fn scale_ceil(x: &BigInt, (low, high): (u64, u64)) -> BigInt {
    let factor = if x.is_negative() { low } else { high };
    -floor_div(&-(x * factor), LOG_SCALE)
}

fn floor_div(x: &BigInt, divisor: u64) -> BigInt {
    let quotient = x / divisor;
    if x.is_negative() && !(x % divisor).is_zero() {
        quotient - 1
    } else {
        quotient
    }
}

pub mod value;

#[cfg(test)]
mod tests;

#[cfg(all(test, feature = "mpfr-oracle"))]
mod mpfr_oracle;
