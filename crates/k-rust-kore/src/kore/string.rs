//! KORE string quoting and unquoting.
//!
//! A KORE string literal is a sequence of code points (`kore-syntax.md`): printable ASCII stands
//! for itself, and every escape names one code point, `\xhh` the code point U+00hh. A
//! [`KoreString`] stores those code points by [`LiteralEncoding`]: one byte per code point for a
//! domain value of the sort `SortBytes`, whose code points are its bytes' values, and their UTF-8
//! encoding for every other literal.

use std::fmt;
use std::ops::RangeInclusive;

use super::ast::{KoreString, Sort};
use crate::names::BuiltinSort;

/// The escapes that name a code point by a letter, as (code point, letter): `\"`, `\\`, `\n`,
/// `\r`, `\t` and `\f`. A literal writes these code points only so.
pub const NAMED_ESCAPES: [(char, char); 6] = [
    ('"', '"'),
    ('\\', '\\'),
    ('\n', 'n'),
    ('\r', 'r'),
    ('\t', 't'),
    ('\u{c}', 'f'),
];

/// The escapes that name a code point by its value in exactly so many hexadecimal digits, as
/// (letter, digits), shortest first: a writer writes a code point with the first that holds it.
pub const HEX_ESCAPES: [(char, usize); 3] = [('x', 2), ('u', 4), ('U', 8)];

/// The code points a literal writes as themselves, printable ASCII, except those
/// [`NAMED_ESCAPES`] names.
pub const UNESCAPED: RangeInclusive<char> = ' '..='~';

/// How a [`KoreString`] stores the code points of a literal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LiteralEncoding {
    /// The UTF-8 encoding of the code points: string patterns and the domain values of every
    /// sort but `SortBytes`.
    Utf8,
    /// One byte per code point, the code point's value: the domain values of `SortBytes`, the
    /// sort hooked to `BYTES.Bytes`, whose literals write each byte as the code point of its
    /// value. A code point above U+00FF names no byte.
    Bytes,
}

impl LiteralEncoding {
    /// The encoding of a domain value of `sort`.
    ///
    /// It is chosen by the sort's name, since a parser or printer holds no definition, so it is
    /// `Bytes` at a `SortBytes` declared without the hook `BYTES.Bytes` too. There it is storage
    /// only: that sort is no byte sort (its kind is its hook's), its values are its texts, and
    /// one byte per code point is injective on code points up to U+00FF and decoded the same
    /// way, so the texts and their identities are kept. A text there with a code point above
    /// U+00FF is stored wide ([`KoreString::wide`]), as at the hooked sort, and is a value of
    /// that sort; at the hooked sort it names no byte array.
    pub fn of_domain_value(sort: &Sort) -> Self {
        match sort {
            Sort::Application { name, arguments }
                if arguments.is_empty() && name == BuiltinSort::Bytes.kore_name() =>
            {
                Self::Bytes
            }
            Sort::Application { .. } | Sort::Variable(_) => Self::Utf8,
        }
    }

    /// The payload holding the code points of `text` in this encoding; `None` for `Bytes` when
    /// a code point is above U+00FF, which names no byte.
    pub fn store(self, text: &str) -> Option<KoreString> {
        match self {
            Self::Utf8 => Some(KoreString::from(text)),
            Self::Bytes => text
                .chars()
                .map(|character| u8::try_from(u32::from(character)).ok())
                .collect::<Option<Vec<u8>>>()
                .map(KoreString::from),
        }
    }

    /// The code points a payload of this encoding holds: for `Bytes` one per byte, the byte's
    /// value; for `Utf8` its UTF-8 reading, by [`text_from_bytes`] if it is not UTF-8.
    pub fn code_points(self, value: &KoreString) -> String {
        match self {
            Self::Bytes if !value.is_wide() => {
                value.as_bytes().iter().copied().map(char::from).collect()
            }
            Self::Bytes | Self::Utf8 => match value.as_utf8() {
                Ok(text) => text.to_owned(),
                Err(_) => text_from_bytes(value.as_bytes()),
            },
        }
    }
}

/// The code points of a byte sequence read as text: each valid UTF-8 sequence is its code point,
/// and a byte that begins none is the code point of its value. A stored `Utf8` payload is valid
/// UTF-8, so this is its exact reading; it is also how bytes from outside a literal (console
/// input, a binary KORE payload) become a string.
pub fn text_from_bytes(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(bytes.len());
    for chunk in bytes.utf8_chunks() {
        text.push_str(chunk.valid());
        text.extend(chunk.invalid().iter().map(|byte| char::from(*byte)));
    }
    text
}

/// `value`, a payload of `encoding`, as a payload holding the same code points in that encoding:
/// unchanged when it is one already, and otherwise, for `Utf8`, with each byte that begins no
/// UTF-8 sequence read as the code point of its value ([`text_from_bytes`]).
pub fn canonical(value: KoreString, encoding: LiteralEncoding) -> KoreString {
    match encoding {
        LiteralEncoding::Bytes => value,
        LiteralEncoding::Utf8 if value.as_utf8().is_ok() => value,
        LiteralEncoding::Utf8 => KoreString::from(text_from_bytes(value.as_bytes())),
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StringError {
    pub offset: usize,
    pub message: &'static str,
}

impl fmt::Display for StringError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} at byte {}", self.message, self.offset)
    }
}

impl std::error::Error for StringError {}

/// The code points of the literal `input` stored as UTF-8 (a string pattern, or a domain value of
/// a sort other than `SortBytes`).
pub fn unquote(input: &str) -> Result<KoreString, StringError> {
    unquote_as(input, LiteralEncoding::Utf8)
}

/// The code points of the literal `input` stored by `encoding`. A `Bytes` literal holding a code
/// point above U+00FF, which names no byte, is a string all the same, and a `\dv` of any string
/// is KORE: it is stored wide ([`KoreString::wide`]), and the `BYTES` domain, not the reader,
/// finds that it names no byte array.
///
/// A character outside printable ASCII written as itself, a control character (C0 or DEL) as much
/// as one at or above U+0080, is read as that code point, though the string literal grammar
/// admits it only as an escape (`kore-syntax.md`:17-29): the value records each such character
/// where it stands ([`KoreString::raw_written`]), the printer writes it back as itself
/// ([`spelled_as`]), and the text's validity names it (kk:t807 for a control character, kk:t492
/// for the rest), so reading stays total. Lexical faults are still refused: a missing quote, an
/// unknown, truncated or malformed escape, and an escape naming no Unicode scalar value.
pub fn unquote_as(input: &str, encoding: LiteralEncoding) -> Result<KoreString, StringError> {
    match unquote_reporting(input, encoding, &mut |_| {}) {
        Err(StringError {
            message: ABOVE_A_BYTE,
            ..
        }) => {
            let text = unquote_reporting(input, LiteralEncoding::Utf8, &mut |_| {})?;
            let raw = text.raw_written().to_vec();
            let wide = KoreString::wide(text.as_utf8().expect("a Utf8 literal is stored as UTF-8"));
            Ok(wide.written_with_raw(raw))
        }
        read => read,
    }
}

/// The refusal [`unquote_reporting`] gives a `Bytes` literal at a code point above U+00FF, on
/// which [`unquote_as`] reads it wide.
const ABOVE_A_BYTE: &str = "code point above U+00FF in a Bytes literal";

/// The letter of each escape the literal `input` writes (`n`, `x`, `U`; one of
/// [`NAMED_ESCAPES`]' letters or [`HEX_ESCAPES`]'), in order, read as [`unquote`] reads the
/// literal and refused where it refuses it. A literal's escapes are the same whatever its
/// encoding, so a `Bytes` literal is read as a `Utf8` one here.
///
/// # Errors
///
/// Where [`unquote`] refuses the literal.
pub fn escape_letters(input: &str) -> Result<Vec<char>, StringError> {
    let mut letters = Vec::new();
    unquote_reporting(input, LiteralEncoding::Utf8, &mut |letter| {
        letters.push(letter)
    })?;
    Ok(letters)
}

/// [`unquote_as`], calling `on_escape` with the letter of each escape it reads.
fn unquote_reporting(
    input: &str,
    encoding: LiteralEncoding,
    on_escape: &mut dyn FnMut(char),
) -> Result<KoreString, StringError> {
    if !input.starts_with('"') {
        return Err(error(0, "expected opening quote"));
    }
    if input.len() < 2 || !input.ends_with('"') {
        return Err(error(input.len(), "expected closing quote"));
    }

    let body = &input[1..input.len() - 1];
    let mut result = Vec::new();
    let push = |result: &mut Vec<u8>, character: char, at: usize| match encoding {
        LiteralEncoding::Utf8 => {
            let mut encoded = [0; 4];
            result.extend_from_slice(character.encode_utf8(&mut encoded).as_bytes());
            Ok(())
        }
        LiteralEncoding::Bytes => u8::try_from(u32::from(character))
            .map(|byte| result.push(byte))
            .map_err(|_| error(at, ABOVE_A_BYTE)),
    };
    let mut offset = 0;
    // Each character outside printable ASCII written as itself, at the payload offset of its
    // code point: a control character (C0 or DEL, kk:t807) as much as one at or above U+0080
    // (kk:t492). The grammar admits neither, but each has one reading, its code point, so the
    // reader reads it and validity names the text's fault.
    let mut raw = Vec::new();
    while offset < body.len() {
        let character = body[offset..].chars().next().expect("offset is in bounds");
        if character != '\\' {
            if !UNESCAPED.contains(&character) {
                raw.push((result.len(), character));
            }
            push(&mut result, character, offset)?;
            offset += character.len_utf8();
            continue;
        }

        let escape_offset = offset + 1;
        offset += 1;
        let Some(escape) = body[offset..].chars().next() else {
            return Err(error(escape_offset, "truncated escape"));
        };
        offset += escape.len_utf8();
        on_escape(escape);
        let character = if let Some((character, _)) =
            NAMED_ESCAPES.iter().find(|(_, letter)| *letter == escape)
        {
            *character
        } else if let Some((_, digits)) = HEX_ESCAPES.iter().find(|(letter, _)| *letter == escape) {
            read_code_point(body, &mut offset, *digits, escape_offset)?
        } else {
            return Err(error(escape_offset, "unknown escape"));
        };
        push(&mut result, character, escape_offset)?;
    }
    Ok(KoreString::from(result).written_with_raw(raw))
}

/// The literal of `value`, a UTF-8 payload (a string pattern, or a domain value of a sort other
/// than `SortBytes`).
pub fn quote(value: &KoreString) -> String {
    quote_as(value, LiteralEncoding::Utf8)
}

/// The literal of `value`, a payload of `encoding`: printable ASCII as itself, `\" \\ \n \r
/// \t \f`, a code point up to U+00FF as `\xhh`, up to U+FFFF as `\uhhhh`, and any other as
/// `\Uhhhhhhhh`. A `Utf8` payload that is not UTF-8 is read by [`text_from_bytes`].
pub fn quote_as(value: &KoreString, encoding: LiteralEncoding) -> String {
    write_literal(value, encoding, &[])
}

/// The literal of `value`, a UTF-8 payload, as the text it was read from spelled it
/// ([`spelled_as`]).
pub fn spelled(value: &KoreString) -> String {
    spelled_as(value, LiteralEncoding::Utf8)
}

/// The literal of `value`, a payload of `encoding`, as the KORE text it was read from spelled it:
/// each code point that literal wrote as itself outside printable ASCII
/// ([`KoreString::raw_written`]) as itself again, and every other code point as [`quote_as`]
/// writes it. A raw character and its escape are two texts, one invalid and one valid, so a
/// printer of a text it read writes this, and never turns the one into the other. A value not read
/// from KORE text records no raw character and is written as [`quote_as`] writes it.
pub fn spelled_as(value: &KoreString, encoding: LiteralEncoding) -> String {
    write_literal(value, encoding, value.raw_written())
}

/// The literal of `value`, a payload of `encoding`, writing as itself each code point `raw` names
/// (by the payload offset of its first byte, with the character stored there) and every other one
/// by [`push_quoted`]. An entry of `raw` that names no code point of the payload, or another
/// character than the one stored there, writes nothing raw: a raw character is written only where
/// the payload holds it.
fn write_literal(value: &KoreString, encoding: LiteralEncoding, raw: &[(usize, char)]) -> String {
    let mut result = String::with_capacity(value.as_bytes().len() + 2);
    result.push('"');
    let mut raw = raw.iter().peekable();
    let mut push = |result: &mut String, offset: usize, character: char| {
        while raw.next_if(|(at, _)| *at < offset).is_some() {}
        if raw
            .next_if(|(at, written)| *at == offset && *written == character)
            .is_some()
        {
            result.push(character);
        } else {
            push_quoted(result, character);
        }
    };
    match encoding {
        LiteralEncoding::Bytes if !value.is_wide() => {
            for (offset, byte) in value.as_bytes().iter().enumerate() {
                push(&mut result, offset, char::from(*byte));
            }
        }
        // A wide `Bytes` value stores the UTF-8 of its code points (`KoreString::wide`).
        LiteralEncoding::Bytes | LiteralEncoding::Utf8 => match value.as_utf8() {
            Ok(text) => text
                .char_indices()
                .for_each(|(offset, character)| push(&mut result, offset, character)),
            // A payload that is not UTF-8 was not read from a `Utf8` literal of KORE text, so it
            // records no raw character of this reading.
            Err(_) => text_from_bytes(value.as_bytes())
                .chars()
                .for_each(|character| push_quoted(&mut result, character)),
        },
    }
    result.push('"');
    result
}

fn push_quoted(result: &mut String, character: char) {
    use std::fmt::Write as _;
    if let Some((_, letter)) = NAMED_ESCAPES.iter().find(|(named, _)| *named == character) {
        result.push('\\');
        result.push(*letter);
    } else if UNESCAPED.contains(&character) {
        result.push(character);
    } else {
        let code_point = u32::from(character);
        let (letter, digits) = HEX_ESCAPES
            .iter()
            .find(|(_, digits)| u64::from(code_point) >> (4 * digits) == 0)
            .expect("eight hexadecimal digits hold every code point");
        let _ = write!(result, "\\{letter}{code_point:0digits$x}");
    }
}

/// The code point of the `digits` hexadecimal digits at `offset`, which it advances past them.
fn read_code_point(
    body: &str,
    offset: &mut usize,
    digits: usize,
    escape_offset: usize,
) -> Result<char, StringError> {
    let end = offset.saturating_add(digits);
    let Some(hex) = body.get(*offset..end) else {
        return Err(error(escape_offset, "truncated Unicode escape"));
    };
    let code_point =
        u32::from_str_radix(hex, 16).map_err(|_| error(escape_offset, "invalid Unicode escape"))?;
    let character = char::from_u32(code_point)
        .ok_or_else(|| error(escape_offset, "invalid Unicode scalar value"))?;
    *offset = end;
    Ok(character)
}

const fn error(offset: usize, message: &'static str) -> StringError {
    StringError { offset, message }
}
