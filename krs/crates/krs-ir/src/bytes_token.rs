//! Canonical transport spelling for compiler-owned Bytes tokens.

use std::fmt;

/// Encodes bytes as a `b"` token with one lowercase `\xHH` escape per byte.
#[must_use]
pub fn encode(bytes: &[u8]) -> String {
    use fmt::Write as _;

    let mut token = String::with_capacity(3 + bytes.len() * 4);
    token.push_str("b\"");
    for byte in bytes {
        write!(&mut token, "\\x{byte:02x}").expect("writing to a String cannot fail");
    }
    token.push('"');
    token
}

/// Decodes only the canonical spelling produced by [`encode`].
///
/// # Errors
///
/// Returns [`InvalidBytesToken`] if the framing, escape, or hex digit is invalid.
pub fn decode(token: &str) -> Result<Vec<u8>, InvalidBytesToken> {
    let body = token
        .strip_prefix("b\"")
        .and_then(|body| body.strip_suffix('"'))
        .ok_or(InvalidBytesToken)?;
    let (chunks, remainder) = body.as_bytes().as_chunks::<4>();
    if !remainder.is_empty() {
        return Err(InvalidBytesToken);
    }

    chunks
        .iter()
        .map(|chunk| {
            if chunk[0] != b'\\' || chunk[1] != b'x' {
                return Err(InvalidBytesToken);
            }
            let high = nibble(chunk[2]).ok_or(InvalidBytesToken)?;
            let low = nibble(chunk[3]).ok_or(InvalidBytesToken)?;
            Ok((high << 4) | low)
        })
        .collect()
}

/// Spells bytes as KRS writes them wherever a term holds them, and as a program writes them to
/// meet a static clause's subject: each printable ASCII byte as itself but `\` and `"`, a
/// backslash `\\`, a newline, a tab, a carriage return and a form feed `\n`, `\t`, `\r` and `\f`,
/// as `krs run` prints them (`krs-unparse`'s `enquote`), and every other byte `\xHH`, `"`
/// included: K's `#token("..", "Bytes")`, which emitted K writes a token in where a bare literal
/// would not lex, keeps a string's text but turns each `\"` into `"`, so a token holding `\"` has
/// no spelling there, and `\x22` is the one spelling every route carries. A program's parse keeps
/// a Bytes token as it is written, and static expansion compares tokens as written, so one
/// spelling wherever KRS writes them is what makes a term KRS writes meet a static subject KRS
/// writes (`b"ab"`, where the transport spelling is `b"\x61\x62"`).
#[must_use]
pub fn program_spelling(bytes: &[u8]) -> String {
    use fmt::Write as _;

    let mut token = String::with_capacity(3 + bytes.len());
    token.push_str("b\"");
    for &byte in bytes {
        match byte {
            b'\\' => token.push_str("\\\\"),
            b'"' => token.push_str("\\x22"),
            b'\n' => token.push_str("\\n"),
            b'\t' => token.push_str("\\t"),
            b'\r' => token.push_str("\\r"),
            b'\x0c' => token.push_str("\\f"),
            32..=126 => token.push(char::from(byte)),
            _ => write!(&mut token, "\\x{byte:02x}").expect("writing to a String cannot fail"),
        }
    }
    token.push('"');
    token
}

/// Reads a K `Bytes` literal as `BYTES-SYNTAX` lexes it (K 7.1.337 `domains.md`): `b"`, then
/// each byte as a printable ASCII character other than `"` and `\`, one of the escapes `\t`,
/// `\n`, `\f`, `\r`, `\"` and `\\`, or `\x` and two hexadecimal digits of either case, then
/// `"`. Every [`program_spelling`] is one, and reads back to its bytes; so does every other
/// spelling of the same bytes (`b"\x61"`, `b"\""`), whose [`program_spelling`] differs from it.
///
/// # Errors
///
/// Returns [`InvalidBytesToken`] for a text the literal syntax does not lex.
pub fn decode_literal(token: &str) -> Result<Vec<u8>, InvalidBytesToken> {
    let body = token
        .strip_prefix("b\"")
        .and_then(|body| body.strip_suffix('"'))
        .ok_or(InvalidBytesToken)?;
    let mut bytes = Vec::with_capacity(body.len());
    let mut rest = body.as_bytes();
    while let Some((&first, tail)) = rest.split_first() {
        rest = tail;
        if first != b'\\' {
            if !(32..=126).contains(&first) || first == b'"' {
                return Err(InvalidBytesToken);
            }
            bytes.push(first);
            continue;
        }
        let (&escape, tail) = rest.split_first().ok_or(InvalidBytesToken)?;
        rest = tail;
        bytes.push(match escape {
            b't' => b'\t',
            b'n' => b'\n',
            b'f' => b'\x0c',
            b'r' => b'\r',
            b'"' => b'"',
            b'\\' => b'\\',
            b'x' => {
                let [high, low, tail @ ..] = rest else {
                    return Err(InvalidBytesToken);
                };
                rest = tail;
                let digit = |byte: u8| nibble(byte.to_ascii_lowercase()).ok_or(InvalidBytesToken);
                (digit(*high)? << 4) | digit(*low)?
            }
            _ => return Err(InvalidBytesToken),
        });
    }
    Ok(bytes)
}

fn nibble(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        _ => None,
    }
}

/// A Bytes token that is not in canonical transport form.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InvalidBytesToken;

impl fmt::Display for InvalidBytesToken {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("invalid canonical Bytes token")
    }
}

impl std::error::Error for InvalidBytesToken {}

#[cfg(test)]
mod tests {
    use super::{decode, decode_literal, encode, program_spelling};

    #[test]
    fn a_program_spells_printable_bytes_as_themselves() {
        assert_eq!(program_spelling(b"ab"), r#"b"ab""#);
        assert_eq!(program_spelling(&[]), r#"b"""#);
        assert_eq!(
            program_spelling(b"a\"\\\n\t\r\x0c\x01\xc3"),
            r#"b"a\x22\\\n\t\r\f\x01\xc3""#
        );
    }

    #[test]
    fn bytes_tokens_accept_only_canonical_lower_hex_transport() {
        assert_eq!(decode(r#"b"\x00\x7f\xff""#).unwrap(), [0, 127, 255]);

        for malformed in [
            r#""\x00""#,
            r#"b"00""#,
            r#"b"\x0""#,
            r#"b"\xGG""#,
            r#"b"\xAF""#,
            r#"b"\x+1""#,
            r#"b"\u{00}""#,
            r#"b"\x00"#,
        ] {
            assert!(decode(malformed).is_err(), "accepted {malformed}");
        }
    }

    #[test]
    fn bytes_tokens_round_trip_empty_and_every_byte() {
        assert_eq!(encode(&[]), r#"b"""#);
        assert!(decode(&encode(&[])).unwrap().is_empty());

        let bytes = (u8::MIN..=u8::MAX).collect::<Vec<_>>();
        assert_eq!(decode(&encode(&bytes)).unwrap(), bytes);
        assert_eq!(encode(&[0, 65, 255]), r#"b"\x00\x41\xff""#);
    }

    /// Every byte's program spelling reads back to it, and so does every other spelling the
    /// literal syntax lexes; what it does not lex is refused.
    #[test]
    fn a_bytes_literal_reads_back_its_bytes() {
        let every = (0..=255_u8).collect::<Vec<_>>();
        assert_eq!(decode_literal(&program_spelling(&every)), Ok(every.clone()));
        assert_eq!(decode_literal(&encode(&every)), Ok(every));
        assert_eq!(decode_literal(r#"b"abd""#), Ok(b"abd".to_vec()));
        assert_eq!(decode_literal(r#"b"""#), Ok(Vec::new()));
        for (other, bytes) in [
            (r#"b"\x61\x62""#, b"ab".as_slice()),
            (r#"b"\xFF""#, b"\xff".as_slice()),
            (r#"b"\"\\\t\n\f\r""#, b"\"\\\t\n\x0c\r".as_slice()),
        ] {
            assert_eq!(decode_literal(other).as_deref(), Ok(bytes), "{other}");
        }
        for refused in [
            r#""ab""#,
            r#"b"a"#,
            r#"b"\X62""#,
            r#"b"a"b""#,
            r#"b"\q""#,
            r#"b"\x6""#,
            r#"b"\x6g""#,
            r#"b"\""#,
            "b\"\u{e9}\"",
            "b\"\u{7f}\"",
            "b\"\u{9}\"",
        ] {
            assert!(decode_literal(refused).is_err(), "{refused}");
        }
    }
}
