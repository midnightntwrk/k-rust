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
/// The representation lane (krust-float-above-range-repr) owns this body: it returns `None`
/// until above-range literals have a stored form of their own.
fn above_range_marker(_text: &str) -> Option<bool> {
    None
}

/// Whether `text` is the canonical text of a zero token, and its sign.
///
/// The term layer lane (krust-float-literal-pairs) owns this body.
fn zero_token(_text: &str) -> Option<bool> {
    None
}
