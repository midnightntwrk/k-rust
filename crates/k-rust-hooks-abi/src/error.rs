//! Encoding and decoding errors.

use std::fmt;

use k_rust_hooks::ChosenClass;

/// A value the ABI cannot encode.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EncodeError {
    /// A byte string, a string or a sequence is longer than `u32::MAX`.
    TooLong(usize),
    /// An index (an entry, a requirement, an argument) is above `u32::MAX`.
    IndexTooLarge(usize),
    /// Values, readings or kinds nest deeper than [`MAX_DEPTH`](crate::MAX_DEPTH).
    TooDeep,
    /// A chosen class this ABI version has no code for.
    UnsupportedClass(ChosenClass),
}

impl fmt::Display for EncodeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooLong(length) => write!(formatter, "a length of {length} exceeds u32::MAX"),
            Self::IndexTooLarge(index) => write!(formatter, "the index {index} exceeds u32::MAX"),
            Self::TooDeep => write!(formatter, "nesting deeper than {} levels", crate::MAX_DEPTH),
            Self::UnsupportedClass(class) => write!(
                formatter,
                "the chosen class `{}` has no code in ABI version {}",
                class.name(),
                crate::ABI_VERSION
            ),
        }
    }
}

impl std::error::Error for EncodeError {}

/// A byte string that is not the encoding of a value, and where it stops being one.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DecodeError {
    /// The offset in the input of the first byte of the item that is malformed (for
    /// [`DecodeDefect::TrailingBytes`], of the first trailing byte).
    pub offset: usize,
    /// What is wrong there.
    pub defect: DecodeDefect,
}

/// What [`DecodeError`] found.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DecodeDefect {
    /// The input ends inside an item, or a length or count exceeds the bytes that remain.
    UnexpectedEnd,
    /// A tag byte that no form of `item` has.
    UnknownTag {
        /// The item the tag introduces.
        item: Item,
        /// The tag read.
        tag: u8,
    },
    /// An `Int` whose two's-complement bytes are not the shortest (zero is the empty string).
    NonCanonicalInt,
    /// A string that is not UTF-8.
    InvalidUtf8,
    /// Nesting deeper than [`MAX_DEPTH`](crate::MAX_DEPTH).
    TooDeep,
    /// Bytes after the complete item.
    TrailingBytes,
    /// A manifest that does not start with [`MANIFEST_MAGIC`](crate::MANIFEST_MAGIC).
    BadMagic,
    /// A manifest of an ABI version this decoder does not implement.
    UnsupportedVersion(u32),
    /// A `u32` index or length that does not fit the platform's `usize`.
    Overflow,
}

/// The kinds of item a tag or flag byte introduces, for [`DecodeDefect::UnknownTag`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Item {
    /// A [`Value`](k_rust_hooks::Value).
    Value,
    /// A [`Reading`](k_rust_hooks::Reading).
    Reading,
    /// An [`Outcome`](k_rust_hooks::Outcome).
    Outcome,
    /// An [`Alternative`](k_rust_hooks::Alternative).
    Alternative,
    /// A [`ChosenClass`].
    ChosenClass,
    /// A [`BuiltinSort`](k_rust_hooks::BuiltinSort).
    BuiltinSort,
    /// A [`Kind`](k_rust_hooks::Kind).
    Kind,
    /// A [`Definedness`](k_rust_hooks::Definedness).
    Definedness,
    /// A flag: a `Bool` value, a list reading's completeness, or the presence of an entry's
    /// mismatch outcome.
    Flag,
}

impl fmt::Display for DecodeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "at byte {}: ", self.offset)?;
        match &self.defect {
            DecodeDefect::UnexpectedEnd => write!(formatter, "the input ends inside an item"),
            DecodeDefect::UnknownTag { item, tag } => {
                write!(formatter, "unknown {item:?} tag {tag:#04x}")
            }
            DecodeDefect::NonCanonicalInt => {
                write!(formatter, "an Int with a redundant leading byte")
            }
            DecodeDefect::InvalidUtf8 => write!(formatter, "a string that is not UTF-8"),
            DecodeDefect::TooDeep => {
                write!(formatter, "nesting deeper than {} levels", crate::MAX_DEPTH)
            }
            DecodeDefect::TrailingBytes => write!(formatter, "bytes after the complete item"),
            DecodeDefect::BadMagic => write!(formatter, "not a hook-module manifest"),
            DecodeDefect::UnsupportedVersion(version) => write!(
                formatter,
                "ABI version {version}, where this decoder implements {}",
                crate::ABI_VERSION
            ),
            DecodeDefect::Overflow => write!(formatter, "a length that does not fit usize"),
        }
    }
}

impl std::error::Error for DecodeError {}
