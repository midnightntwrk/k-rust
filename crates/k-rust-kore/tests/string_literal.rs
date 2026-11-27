//! A KORE string literal holds as itself only printable ASCII other than `"` and `\`, and every
//! other code point as an escape (`kore-syntax.md`:17-29, "String literals"):
//!
//! ```text
//! <char> ::= <escape-sequence> | <printable-ascii-char> except ['"', '\']
//! <printable-ascii-char> ::= U+0020 through U+007E
//! ```
//!
//! The reader is total over such characters but for controls: it reads a raw character outside
//! printable ASCII as its code point and records it, and the text's validity reports it, while the
//! same code point written as an escape is valid. A raw control character is refused by the reader.
//!
//! The KORE texts here are built from Rust escapes (`'\u{e9}'`), so this file is ASCII.

use k_rust_kore::kore::ast::{KoreString, Pattern, Sort};
use k_rust_kore::kore::lexer::lex;
use k_rust_kore::kore::parser::{parse_definition, parse_pattern};
use k_rust_kore::kore::string::unquote;
use k_rust_kore::kore::validity::{Condition, first_violation};

const NON_PRINTABLE: &str = "non-printable character in string";

/// Each raw character the reader reads and validity reports, with the escapes that write its code
/// point.
const RAW: [(char, &[&str]); 4] = [
    ('\u{e9}', &[r"\xe9", r"\u00e9", r"\U000000e9"]),
    ('\u{2028}', &[r"\u2028", r"\U00002028"]),
    ('\u{d7ff}', &[r"\ud7ff", r"\U0000d7ff"]),
    ('\u{1f642}', &[r"\U0001f642"]),
];

/// Raw control characters, which the reader refuses: a C0 control, DEL and a C1 control.
const CONTROLS: [char; 3] = ['\u{7}', '\u{7f}', '\u{85}'];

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

/// A one-module definition whose literals are `"a<body>b"` with `body` at the place named, and
/// `"ab"` at the others: the definition's attributes, the axiom's domain value, the axiom's
/// attributes and the module's attributes.
fn definition_text(place: &str, body: &str) -> String {
    let literal = |at: &str| {
        if at == place {
            format!("\"a{body}b\"")
        } else {
            "\"ab\"".to_owned()
        }
    };
    format!(
        "[top{{}}({})]\nmodule M\n  sort SortString{{}} []\n  axiom{{}} \\dv{{SortString{{}}}}({}) [label{{}}({})]\nendmodule [note{{}}({})]\n",
        literal("definition"),
        literal("pattern"),
        literal("sentence"),
        literal("module"),
    )
}

#[test]
fn the_reader_reads_a_raw_character_as_its_code_point_and_records_it() {
    for (raw, _) in RAW {
        let text = domain_value(&raw.to_string());
        lex(&text).unwrap_or_else(|error| panic!("lexing {raw:?}: {error}"));
        let value = string_value(&text);
        assert_eq!(value, KoreString::from(format!("a{raw}b")), "{raw:?}");
        assert_eq!(value.raw_character(), Some(raw), "{raw:?}");

        let value = unquote(&format!("\"a{raw}b\"")).expect("unquote reads it");
        assert_eq!(value.raw_character(), Some(raw), "unquoting {raw:?}");
    }
}

/// The first raw character is the one recorded, whatever escapes stand before it.
#[test]
fn the_first_raw_character_is_recorded() {
    let value = unquote("\"\\u2028x\u{e9}\u{2028}\"").unwrap();
    assert_eq!(value, KoreString::from("\u{2028}x\u{e9}\u{2028}"));
    assert_eq!(value.raw_character(), Some('\u{e9}'));
}

#[test]
fn a_raw_control_character_is_refused_where_it_stands() {
    for raw in CONTROLS {
        let text = domain_value(&raw.to_string());
        let at = PREFIX.len();

        let error = lex(&text).expect_err("the lexer refuses the raw control");
        assert_eq!(
            (error.offset, error.message),
            (at, NON_PRINTABLE),
            "lexing {raw:?}"
        );

        let error = unquote(&format!("\"a{raw}b\"")).expect_err("unquote refuses it too");
        assert_eq!(
            (error.offset, error.message),
            (1, NON_PRINTABLE),
            "unquoting {raw:?}"
        );
    }
}

/// The value is the code point, so a raw character and its escape are one value: equality does
/// not see the spelling.
#[test]
fn the_same_code_point_written_as_an_escape_is_the_same_value_unmarked() {
    for (raw, escapes) in RAW {
        let expected = KoreString::from(format!("a{raw}b"));
        for escape in escapes {
            let value = string_value(&domain_value(escape));
            assert_eq!(value, expected, "{escape} names {raw:?}");
            assert_eq!(value.raw_character(), None, "{escape}");
        }
    }
}

/// Validity reports a raw character in a literal wherever the text holds it, at that place.
#[test]
fn validity_reports_a_raw_character_where_the_text_holds_it() {
    let raw = '\u{e9}';
    for (place, module, sentence) in [
        ("definition", "", None),
        ("pattern", "M", Some(1)),
        ("sentence", "M", Some(1)),
        ("module", "M", None),
    ] {
        let text = definition_text(place, &raw.to_string());
        let definition = parse_definition(&text).unwrap_or_else(|error| panic!("{place}: {error}"));
        let violation = first_violation(&definition)
            .unwrap_or_else(|| panic!("a raw character in the {place}'s literal is invalid"));
        assert_eq!(
            violation.condition,
            Condition::RawCharacterInLiteral,
            "{place}"
        );
        assert_eq!(
            violation.condition.citation(),
            "kore-syntax.md:17-29, String literals"
        );
        assert_eq!(
            (violation.module.as_str(), violation.sentence),
            (module, sentence),
            "{place}"
        );
        assert!(violation.message.contains("U+00E9"), "{violation:?}");
    }
}

/// The contrast: the same code point written as an escape, at every place, and plain ASCII give
/// a valid text.
#[test]
fn an_escape_or_plain_ascii_gives_no_violation() {
    for place in ["definition", "pattern", "sentence", "module"] {
        for (raw, escapes) in RAW {
            for escape in escapes {
                let text = definition_text(place, escape);
                assert_eq!(
                    first_violation(&parse_definition(&text).unwrap()),
                    None,
                    "{escape} for {raw:?} in the {place}'s literal"
                );
            }
        }
    }
    assert_eq!(
        first_violation(&parse_definition(&definition_text("pattern", "plain ~ ASCII")).unwrap()),
        None
    );
}

/// A `Bytes` literal is read so too: a raw U+00E9 is the byte 0xe9, recorded as written raw,
/// while `\xe9` is the same byte, unrecorded.
#[test]
fn a_bytes_literal_reads_a_raw_character_as_its_byte_and_records_it() {
    let bytes = |text: &str| match &parse_pattern(text) {
        Ok(Pattern::DomainValue { sort, value }) => {
            assert!(matches!(sort, Sort::Application { name, .. } if name == "SortBytes"));
            value.clone()
        }
        other => panic!("{text:?} is no domain value: {other:?}"),
    };
    let raw = bytes("\\dv{SortBytes{}}(\"\u{e9}\")");
    let escaped = bytes(r#"\dv{SortBytes{}}("\xe9")"#);
    assert_eq!(raw, KoreString::from(vec![0xe9]));
    assert_eq!(raw, escaped);
    assert_eq!(
        (raw.raw_character(), escaped.raw_character()),
        (Some('\u{e9}'), None)
    );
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
    let value = string_value(&domain_value(&printable));
    assert_eq!(value, KoreString::from(format!("a{printable}b")));
    assert_eq!(value.raw_character(), None);
}
