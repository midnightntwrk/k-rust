//! The class of a Float domain value whose identity with another value depends on a reading.
//!
//! Two registry rows make the identity of Float domain values reading-dependent:
//! `float-zero-literal-sign` (kk:t290-float-literal-neg-zero), which zero a token of value 0
//! names, and `float-literal-above-range` (kk:t90-float-literal-forms, `out-of-range-literal`),
//! under whose decided `rest` a literal whose exact value lies above its format's largest
//! finite value names no value. The term layer (apartness, `==K`, the matcher, the unifier and
//! the rule index) asks [`FloatLiteralClass::of_canonical`] of each side of a domain-value pair
//! and routes a pair holding a class with a [`FloatLiteralClass::point`] through that point.
//!
//! The class is read from the stored term, never by comparing a canonical decimal with the
//! format's largest finite value: an above-range literal is classified when it is read, on its
//! exact rational, and stored in a form no in-range datum's canonical text takes.

use crate::open_point::OpenPoint;

/// A Float domain value's reading-dependent class.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FloatLiteralClass {
    /// A value whose identity rests on no reading.
    Ordinary,
    /// A token of value 0, written with a sign or without one.
    Zero { negative: bool },
    /// A literal whose exact value lies above its format's largest finite value in magnitude.
    AboveRange { negative: bool },
}

impl FloatLiteralClass {
    /// The class of a Float domain value stored with canonical text `text`.
    pub(crate) fn of_canonical(text: &str) -> Self {
        if let Some(negative) = above_range_marker(text) {
            return Self::AboveRange { negative };
        }
        if let Some(negative) = zero_token(text) {
            return Self::Zero { negative };
        }
        Self::Ordinary
    }

    /// The open point an answer resting on this value's identity reads, if any.
    pub(crate) fn point(self) -> Option<OpenPoint> {
        match self {
            Self::Ordinary => None,
            Self::Zero { .. } => Some(OpenPoint::FLOAT_ZERO_LITERAL_SIGN),
            Self::AboveRange { .. } => Some(OpenPoint::FLOAT_LITERAL_ABOVE_RANGE),
        }
    }
}

/// Whether `text` is the stored form of an above-range literal, and its sign.
///
/// The stored form is the above-range text `[-]D.e<Q>p<N>x<M>` the canonicalizer writes for such
/// a literal (`k_rust_domain::float`, `canonical_float_text`), which no value's canonical text
/// takes; the literal was classified on its exact rational when it was read. The shape is read
/// on a canonical text only: a text built without the canonicalizer may spell an in-range value
/// in that shape (`5.e1`), which the Float hooks classify on its value instead.
fn above_range_marker(text: &str) -> Option<bool> {
    k_rust_domain::float::above_range_sign(text)
}

/// Whether `text` is the canonical text of a zero token, and its sign.
///
/// The term layer lane (krust-float-literal-pairs) owns this body.
///
/// The canonicalizer writes a zero of every format as one text per sign
/// (`k_rust_domain::canonical_float_text`): `0e+00` and `-0e+00` with the suffix `p24x8` or
/// `p53x11` (the Float hooks' own text), and `0e0` and `-0e0` with the suffix `p<N>x<M>` in
/// every other format. No other canonical text has the value 0.
fn zero_token(text: &str) -> Option<bool> {
    let (negative, unsigned) = match text.strip_prefix('-') {
        Some(unsigned) => (true, unsigned),
        None => (false, text),
    };
    let (body, format) = unsigned.split_once('p')?;
    let (precision, exponent) = format.split_once('x')?;
    let numeral =
        |field: &str| !field.is_empty() && field.bytes().all(|byte| byte.is_ascii_digit());
    (matches!(body, "0e+00" | "0e0") && numeral(precision) && numeral(exponent)).then_some(negative)
}

/// How the identity of two Float domain values of one sort whose stored texts differ rests on a
/// reading: the Float case of the term layer's pair-level route (`head::ReadingPair`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FloatPair {
    /// Different values in every reading: two values of different formats, two different
    /// ordinary values, a zero and a nonzero value.
    Apart,
    /// The two zero tokens of one format: different values under `written-sign`, the default of
    /// `float-zero-literal-sign`, and possibly one zero under its `rest`.
    ZeroSigns,
    /// One side is an above-range literal, which names no value under `rest`, the decided
    /// reading of `float-literal-above-range`, and the two sides are different values under
    /// krust's pick `overflow-to-infinity`, which reads such a literal as the infinity of its
    /// format and sign: only that pick separates them.
    AboveRange,
    /// One side is an above-range literal, and the two sides are one infinity under
    /// `overflow-to-infinity`: two above-range literals of one format and sign (`1.0e400` and
    /// `2.0e400`), or one and the infinity of its format and sign. No reading separates them;
    /// the pick identifies them.
    AboveRangeOneInfinity,
}

impl FloatPair {
    /// The pair of Float domain values whose canonical texts are `left` and `right`, which
    /// differ.
    pub(crate) fn of_canonical(left: &str, right: &str) -> Self {
        debug_assert_ne!(left, right, "a Float pair of one text is one term");
        Self::of_classes(
            (FloatLiteralClass::of_canonical(left), left),
            (FloatLiteralClass::of_canonical(right), right),
        )
    }

    /// [`Self::of_canonical`] from each side's class and text.
    fn of_classes(left: (FloatLiteralClass, &str), right: (FloatLiteralClass, &str)) -> Self {
        match (left.0, right.0) {
            (FloatLiteralClass::AboveRange { .. }, _)
            | (_, FloatLiteralClass::AboveRange { .. }) => {
                // The value each side names under `overflow-to-infinity`, as its canonical text:
                // an above-range side's infinity, and any other side its own value.
                let overflowed = |(class, text): (FloatLiteralClass, &str)| match class {
                    FloatLiteralClass::AboveRange { .. } => {
                        k_rust_domain::float::above_range_overflow_text(text)
                    }
                    _ => Some(text.to_owned()),
                };
                match (overflowed(left), overflowed(right)) {
                    (Some(left), Some(right)) if left == right => Self::AboveRangeOneInfinity,
                    _ => Self::AboveRange,
                }
            }
            // Two zero tokens of different texts and one format differ only in their sign; the
            // format is the text after the sign.
            (FloatLiteralClass::Zero { .. }, FloatLiteralClass::Zero { .. })
                if left.1.trim_start_matches('-') == right.1.trim_start_matches('-') =>
            {
                Self::ZeroSigns
            }
            _ => Self::Apart,
        }
    }

    /// The open point an answer resting on the pair reads, if any.
    pub(crate) fn point(self) -> Option<OpenPoint> {
        match self {
            Self::Apart => None,
            Self::ZeroSigns => FloatLiteralClass::Zero { negative: false }.point(),
            Self::AboveRange | Self::AboveRangeOneInfinity => {
                FloatLiteralClass::AboveRange { negative: false }.point()
            }
        }
    }
}

/// [`crate::definition::BackendDefinition::literal_pair`] of two Float literals of one sort whose
/// stored canonical texts are `left` and `right`:
/// - two NaN literals, of one format (one stored text) or two, state nothing: which NaN datum a
///   NaN literal names is left open by kk:t90-float-literal-forms (3), and so is whether two
///   formats' NaNs are one element;
/// - a NaN literal against a number of its own format (an infinity included, and no above-range
///   literal) is two elements in every reading (KCore, 2026-12-04, lane FINCARRIER-4): the token
///   `NaN` writes a NaN datum of its format (domains.md:1497, 1541), every NaN datum differs
///   from every number datum, and kk:t405-hook-attribute D gives Float literals of different
///   values different elements, so whichever NaN the literal names, it is not the number;
/// - a NaN literal against a value of another format, or against an above-range literal, states
///   nothing (the identity across formats and the above-range literal's value are unruled);
/// - one stored text is one element; otherwise two elements in every reading where K's text
///   states both values, the zero tokens of one format two elements under `written-sign` alone,
///   and an above-range side (no value under `rest`) states nothing.
pub(crate) fn literal_pair(left: &str, right: &str) -> crate::definition::LiteralPair {
    use crate::definition::LiteralPair;
    let nan = |text: &str| {
        matches!(
            k_rust_domain::float::kore_k_float_text(text),
            Err(k_rust_domain::float::KoreKFloatRefusal::NaN)
        )
    };
    match (nan(left), nan(right)) {
        (true, true) => return LiteralPair::Unstated,
        (true, false) | (false, true) => {
            let number = if nan(left) { right } else { left };
            let format = |text: &str| k_rust_domain::float::split_token(text).1;
            let above_range = matches!(
                FloatLiteralClass::of_canonical(number),
                FloatLiteralClass::AboveRange { .. }
            );
            return match format(left) {
                Some(one) if !above_range && format(right).is_some_and(|other| one == other) => {
                    LiteralPair::Apart
                }
                _ => LiteralPair::Unstated,
            };
        }
        (false, false) => {}
    }
    if left == right {
        return LiteralPair::One;
    }
    match FloatPair::of_canonical(left, right) {
        FloatPair::Apart => LiteralPair::Apart,
        FloatPair::ZeroSigns => LiteralPair::ZeroSigns,
        FloatPair::AboveRange | FloatPair::AboveRangeOneInfinity => LiteralPair::Unstated,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The zeros the canonicalizer writes, in binary32, binary64 and another format, are zero
    /// tokens of their sign; its nonzero values, infinities and NaN are not.
    #[test]
    fn the_canonical_zeros_of_every_format_are_zero_tokens() {
        let canonical = |literal: &str| {
            k_rust_domain::canonical_float_text(literal)
                .unwrap_or_else(|refusal| panic!("{literal}: {refusal:?}"))
        };
        for suffix in ["f", "", "p11x5"] {
            for (literal, expected) in [
                ("0.0", Some(false)),
                ("-0.0", Some(true)),
                ("0.0e-400", Some(false)),
                ("-1.0e-400", Some(true)),
                ("1.0", None),
                ("-2.5", None),
                ("Infinity", None),
                ("-Infinity", None),
                ("NaN", None),
            ] {
                let text = canonical(&format!("{literal}{suffix}"));
                assert_eq!(zero_token(&text), expected, "{literal}{suffix}: {text}");
                assert_eq!(
                    FloatLiteralClass::of_canonical(&text),
                    expected.map_or(FloatLiteralClass::Ordinary, |negative| {
                        FloatLiteralClass::Zero { negative }
                    }),
                    "{text}"
                );
            }
        }
        assert_eq!(canonical("0.0"), "0e+00p53x11");
        assert_eq!(canonical("-0.0f"), "-0e+00p24x8");
        assert_eq!(canonical("-0.0p11x5"), "-0e0p11x5");
    }

    /// The two zeros of one format are a `ZeroSigns` pair; zeros of two formats, and a zero
    /// against a nonzero value, are apart; a pair with an above-range side is `AboveRange`
    /// whatever the other side. The above-range class is built here: no stored text is one
    /// until the representation gives such literals a form of their own.
    #[test]
    fn a_float_pair_is_routed_by_its_classes() {
        let canonical = |literal: &str| k_rust_domain::canonical_float_text(literal).unwrap();
        let (zero, negative_zero) = (canonical("0.0"), canonical("-0.0"));
        for (left, right) in [
            ("0.0", "-0.0"),
            ("-0.0", "0.0"),
            ("0.0f", "-0.0f"),
            ("-0.0p11x5", "0.0p11x5"),
        ] {
            assert_eq!(
                FloatPair::of_canonical(&canonical(left), &canonical(right)),
                FloatPair::ZeroSigns,
                "{left} {right}"
            );
        }
        for (left, right) in [
            ("0.0", "-0.0f"),
            ("0.0f", "0.0"),
            ("0.0", "1.0"),
            ("-0.0", "-1.0e-300"),
            ("1.0", "2.0"),
        ] {
            assert_eq!(
                FloatPair::of_canonical(&canonical(left), &canonical(right)),
                FloatPair::Apart,
                "{left} {right}"
            );
        }
        assert_eq!(
            FloatPair::ZeroSigns.point(),
            Some(OpenPoint::FLOAT_ZERO_LITERAL_SIGN)
        );
        let above = (FloatLiteralClass::AboveRange { negative: false }, "above");
        for other in [&zero, &negative_zero, &canonical("1.0")] {
            let other = (FloatLiteralClass::of_canonical(other), other.as_str());
            assert_eq!(FloatPair::of_classes(above, other), FloatPair::AboveRange);
            assert_eq!(FloatPair::of_classes(other, above), FloatPair::AboveRange);
        }
        assert_eq!(
            FloatPair::AboveRange.point(),
            Some(OpenPoint::FLOAT_LITERAL_ABOVE_RANGE)
        );
        assert_eq!(FloatPair::Apart.point(), None);
        // Under `overflow-to-infinity` an above-range literal is the infinity of its format and
        // sign: one value with that infinity and with another such literal of its format and
        // sign, a different one from every other value.
        for (left, right) in [
            ("1.0e400", "2.0e400"),
            ("1.0e400", "Infinity"),
            ("-1.0e400", "-Infinity"),
            ("1.0e39f", "Infinityf"),
            ("1.0e400p11x5", "Infinityp11x5"),
        ] {
            for (left, right) in [(left, right), (right, left)] {
                assert_eq!(
                    FloatPair::of_canonical(&canonical(left), &canonical(right)),
                    FloatPair::AboveRangeOneInfinity,
                    "{left} {right}"
                );
            }
        }
        for (left, right) in [
            ("1.0e400", "-1.0e400"),
            ("1.0e400", "-Infinity"),
            ("1.0e400", "Infinityf"),
            ("1.0e400", "1.0e400f"),
            ("1.0e400", "1.7976931348623157e308"),
            ("1.0e400", "2.0"),
            ("1.0e400", "NaN"),
            ("-1.0e400", "0.0"),
        ] {
            for (left, right) in [(left, right), (right, left)] {
                assert_eq!(
                    FloatPair::of_canonical(&canonical(left), &canonical(right)),
                    FloatPair::AboveRange,
                    "{left} {right}"
                );
            }
        }
        assert_eq!(
            FloatPair::AboveRangeOneInfinity.point(),
            Some(OpenPoint::FLOAT_LITERAL_ABOVE_RANGE)
        );
    }

    /// The literal pair of two Float literals (KCore, 2026-12-04, lane FINCARRIER-4): a NaN
    /// against a number of its format, an infinity included, is two elements; two NaNs (of one
    /// stored text too), a NaN against another format's value or against an above-range literal,
    /// and an above-range pair state nothing.
    #[test]
    fn literal_pair_reads_a_nan_against_a_number_of_its_format_as_apart() {
        use crate::definition::LiteralPair;
        let canonical = |literal: &str| k_rust_domain::canonical_float_text(literal).unwrap();
        let pair = |left: &str, right: &str| {
            let (left, right) = (canonical(left), canonical(right));
            let forward = literal_pair(&left, &right);
            assert_eq!(forward, literal_pair(&right, &left), "{left} {right}");
            forward
        };
        for (left, right) in [
            ("NaN", "1.0"),
            ("NaN", "Infinity"),
            ("NaN", "-Infinity"),
            ("NaN", "0.0"),
            ("NaNf", "1.0f"),
            ("NaNp11x5", "-2.0p11x5"),
            ("1.0", "2.0"),
            ("1.0f", "1.0"),
        ] {
            assert_eq!(pair(left, right), LiteralPair::Apart, "{left} {right}");
        }
        for (left, right) in [
            ("NaN", "NaNd"),
            ("NaN", "NaNf"),
            ("NaNf", "1.0"),
            ("NaN", "1.0f"),
            ("NaN", "1.0e400"),
            ("1.0e400", "2.0"),
            ("1.0e400", "Infinity"),
        ] {
            assert_eq!(pair(left, right), LiteralPair::Unstated, "{left} {right}");
        }
        assert_eq!(pair("1.0", "1.00"), LiteralPair::One);
        assert_eq!(pair("1.0e400", "10.0e399"), LiteralPair::One);
        assert_eq!(pair("0.0", "-0.0"), LiteralPair::ZeroSigns);
    }
}
