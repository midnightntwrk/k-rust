//! A KORE string literal holds as itself only printable ASCII other than `"` and `\`, and every
//! other code point as an escape (`kore-syntax.md`, "String literals"):
//!
//! ```text
//! <char> ::= <escape-sequence> | <printable-ascii-char> except ['"', '\']
//! <printable-ascii-char> ::= U+0020 through U+007E
//! ```
//!
//! So a raw character outside U+0020..=U+007E makes the text no literal, and the reader refuses
//! it where it stands, naming why, while the same code point written as an escape is read.
//!
//! The KORE texts here are built from Rust escapes (`'\u{e9}'`), so this file is ASCII.

use k_rust_kore::kore::ast::{KoreString, Pattern, Sort};
use k_rust_kore::kore::lexer::lex;
use k_rust_kore::kore::parser::parse_pattern;
use k_rust_kore::kore::string::unquote;

const NON_ASCII: &str = "non-ASCII character in string; write it as an escape";
const NON_PRINTABLE: &str = "non-printable character in string";

/// Each refused raw character with the cause the reader names, and the escapes that write its
/// code point.
const REFUSED: [(char, &str, &[&str]); 7] = [
    ('\u{e9}', NON_ASCII, &[r"\xe9", r"\u00e9", r"\U000000e9"]),
    ('\u{2028}', NON_ASCII, &[r"\u2028", r"\U00002028"]),
    ('\u{d7ff}', NON_ASCII, &[r"\ud7ff", r"\U0000d7ff"]),
    ('\u{85}', NON_ASCII, &[r"\x85", r"\u0085"]),
    ('\u{1f642}', NON_ASCII, &[r"\U0001f642"]),
    ('\u{7}', NON_PRINTABLE, &[r"\x07", r"\u0007"]),
    ('\u{7f}', NON_PRINTABLE, &[r"\x7f", r"\U0000007f"]),
];

const PREFIX: &str = r#"\dv{SortString{}}("a"#;

fn domain_value(body: &str) -> String {
    format!(r#"{PREFIX}{body}b")"#)
}

fn string_value(text: &str) -> KoreString {
    match &parse_pattern(text) {
        Ok(Pattern::DomainValue { value, .. }) => value.clone(),
        other => panic!("{text:?} is no domain value: {other:?}"),
    }
}

#[test]
fn a_raw_character_outside_printable_ascii_is_refused_where_it_stands() {
    for (raw, cause, _) in REFUSED {
        let text = domain_value(&raw.to_string());
        let at = PREFIX.len();

        let error = lex(&text).expect_err("the lexer refuses the raw character");
        assert_eq!(
            (error.offset, error.message),
            (at, cause),
            "lexing {raw:?}"
        );

        let error = parse_pattern(&text).expect_err("the parser refuses the raw character");
        assert_eq!(
            (error.offset, error.message.as_str()),
            (at, cause),
            "parsing {raw:?}"
        );

        let error = unquote(&format!("\"a{raw}b\"")).expect_err("unquote refuses it too");
        assert_eq!((error.offset, error.message), (1, cause), "unquoting {raw:?}");
    }
}

/// The contrast: each escape of a refused character is read, as that one code point.
#[test]
fn the_same_code_point_written_as_an_escape_is_read() {
    for (raw, _, escapes) in REFUSED {
        let expected = KoreString::from(format!("a{raw}b"));
        for escape in escapes {
            assert_eq!(
                string_value(&domain_value(escape)),
                expected,
                "{escape} names {raw:?}"
            );
        }
    }
}

/// A `Bytes` literal is held to the same rule: U+00E9 names a byte, but raw it is still no
/// literal, while `\xe9` is the byte 0xe9.
#[test]
fn a_bytes_literal_refuses_a_raw_character_and_reads_its_escape() {
    let error = parse_pattern("\\dv{SortBytes{}}(\"\u{e9}\")").expect_err("raw is refused");
    assert_eq!(
        (error.offset, error.message.as_str()),
        (18, NON_ASCII)
    );
    match &parse_pattern(r#"\dv{SortBytes{}}("\xe9")"#) {
        Ok(Pattern::DomainValue { sort, value }) => {
            assert!(matches!(sort, Sort::Application { name, .. } if name == "SortBytes"));
            assert_eq!(*value, KoreString::from(vec![0xe9]));
        }
        other => panic!("the escaped byte is read: {other:?}"),
    }
}

#[test]
fn every_escape_kind_is_read() {
    for (escape, expected) in [
        (r"\t", "\t"),
        (r"\n", "\n"),
        (r"\f", "\u{c}"),
        (r"\r", "\r"),
        (r#"\""#, "\""),
        (r"\\", "\\"),
        (r"\x41", "A"),
        (r"\u03b1", "\u{3b1}"),
        (r"\U0001f642", "\u{1f642}"),
    ] {
        assert_eq!(
            string_value(&domain_value(escape)),
            KoreString::from(format!("a{expected}b")),
            "{escape}"
        );
    }
}

/// Printable ASCII other than `"` and `\` stands for itself, the space and `~` at its ends.
#[test]
fn printable_ascii_stands_for_itself() {
    let printable: String = (' '..='~').filter(|c| !matches!(c, '"' | '\\')).collect();
    assert_eq!(
        string_value(&domain_value(&printable)),
        KoreString::from(format!("a{printable}b"))
    );
}
