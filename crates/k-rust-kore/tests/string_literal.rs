//! A KORE string literal holds as itself only printable ASCII other than `"` and `\`, and every
//! other code point as an escape (`kore-syntax.md`:17-29, "String literals"):
//!
//! ```text
//! <char> ::= <escape-sequence> | <printable-ascii-char> except ['"', '\']
//! <printable-ascii-char> ::= U+0020 through U+007E
//! ```
//!
//! The reader is total over such characters: it reads a raw character outside printable ASCII as
//! its code point and records where it stood, and the text's validity names it, a C0 control
//! character or DEL by kk:t807-string-literal-control-character and a character at or above U+0080
//! by kk:t492-raw-non-ascii-literal, while the same code point written as an escape is valid. The
//! raw character and its escape are two texts, so the printer writes each as it was written, and
//! printing a text it read gives that text back. The reader still refuses a lexical fault: a
//! literal left open, an unknown or malformed escape.
//!
//! The KORE texts here are built from Rust escapes (`'\u{e9}'`, `'\t'`), so this file is ASCII.

use k_rust_kore::kore::ast::{KoreString, Pattern, Sort};
use k_rust_kore::kore::lexer::lex;
use k_rust_kore::kore::parser::{parse_definition, parse_pattern};
use k_rust_kore::kore::printer::Printer;
use k_rust_kore::kore::string::unquote;
use k_rust_kore::kore::validity::{
    Condition, PatternTextError, Site, first_violation, pattern_from_text, pattern_text_violation,
};
use k_rust_kore::kore::{codec, json as kore_json};

const T492: &str = "kk:t492-raw-non-ascii-literal";
const T807: &str = "kk:t807-string-literal-control-character";

/// Each raw character at or above U+0080 the reader reads and kk:t492 names, with the escapes that
/// write its code point, the printer's own first. A C1 control (U+0085) is among them: it is no
/// C0 control, and t492 rules every character at or above U+0080.
const RAW: [(char, &[&str]); 5] = [
    ('\u{e9}', &[r"\xe9", r"\u00e9", r"\U000000e9"]),
    ('\u{85}', &[r"\x85", r"\u0085"]),
    ('\u{2028}', &[r"\u2028", r"\U00002028"]),
    ('\u{d7ff}', &[r"\ud7ff", r"\U0000d7ff"]),
    ('\u{1f642}', &[r"\U0001f642"]),
];

/// Each raw C0 control character or DEL the reader reads and kk:t807 names, with the escapes that
/// write its code point, the printer's own first: tab, NUL, DEL, U+001F, the line breaks (which
/// do not end a literal) and BEL.
const CONTROLS: [(char, &[&str]); 7] = [
    ('\t', &[r"\t", r"\x09", r"\u0009"]),
    ('\0', &[r"\x00", r"\u0000"]),
    ('\u{7f}', &[r"\x7f", r"\u007f"]),
    ('\u{1f}', &[r"\x1f", r"\U0000001f"]),
    ('\n', &[r"\n", r"\x0a"]),
    ('\r', &[r"\r", r"\x0d"]),
    ('\u{7}', &[r"\x07"]),
];

/// Every raw character above with the entry that names a literal holding it.
fn every_raw() -> impl Iterator<Item = (char, &'static [&'static str], &'static str)> {
    RAW.into_iter()
        .map(|(raw, escapes)| (raw, escapes, T492))
        .chain(
            CONTROLS
                .into_iter()
                .map(|(raw, escapes)| (raw, escapes, T807)),
        )
}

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

/// A one-module definition whose literals are `"a<body>b"` with each place `bodies` names given
/// its body, and `"ab"` at the others: the definition's attributes, the axiom's domain value, the
/// axiom's attributes and the module's attributes.
fn definition_text_at(bodies: &[(&str, &str)]) -> String {
    let literal = |at: &str| match bodies.iter().find(|(place, _)| *place == at) {
        Some((_, body)) => format!("\"a{body}b\""),
        None => "\"ab\"".to_owned(),
    };
    format!(
        "[top{{}}({})]\nmodule M\n  sort SortString{{}} []\n  axiom{{}} \\dv{{SortString{{}}}}({}) [label{{}}({})]\nendmodule [note{{}}({})]\n",
        literal("definition"),
        literal("pattern"),
        literal("sentence"),
        literal("module"),
    )
}

fn definition_text(place: &str, body: &str) -> String {
    definition_text_at(&[(place, body)])
}

#[test]
fn the_reader_reads_a_raw_character_as_its_code_point_and_records_it() {
    for (raw, _, _) in every_raw() {
        let text = domain_value(&raw.to_string());
        lex(&text).unwrap_or_else(|error| panic!("lexing {raw:?}: {error}"));
        let value = string_value(&text);
        assert_eq!(value, KoreString::from(format!("a{raw}b")), "{raw:?}");
        assert_eq!(value.raw_character(), Some(raw), "{raw:?}");
        assert_eq!(value.raw_written(), &[(1, raw)], "{raw:?}");

        let value = unquote(&format!("\"a{raw}b\"")).expect("unquote reads it");
        assert_eq!(value.raw_character(), Some(raw), "unquoting {raw:?}");
    }
}

/// Every raw character is recorded where it stands, by the payload offset of its code point,
/// whatever escapes stand around it; the first is the one `raw_character` names.
#[test]
fn every_raw_character_is_recorded_where_it_stands() {
    let value = unquote("\"\\u2028x\u{e9}\t\\t\u{2028}\"").unwrap();
    assert_eq!(value, KoreString::from("\u{2028}x\u{e9}\t\t\u{2028}"));
    assert_eq!(value.raw_character(), Some('\u{e9}'));
    assert_eq!(
        value.raw_written(),
        &[(4, '\u{e9}'), (6, '\t'), (8, '\u{2028}')]
    );
}

/// A raw line break does not end a literal, which ends at its closing quote; a literal left open
/// is still refused, as are unknown and malformed escapes.
#[test]
fn a_lexical_fault_is_still_refused() {
    let lines = parse_pattern("\\dv{SortString{}}(\"a\nb\r\nc\")").expect("one literal");
    assert!(matches!(&lines, Pattern::DomainValue { value, .. } if *value == "a\nb\r\nc"));

    for (text, message) in [
        ("\\dv{SortString{}}(\"a\nb)", "unterminated string"),
        ("\\dv{SortString{}}(\"a\t", "unterminated string"),
        (r#"\dv{SortString{}}("a\q")"#, "unknown escape"),
        (r#"\dv{SortString{}}("a\x0")"#, "invalid Unicode escape"),
    ] {
        let error = lex(text).expect_err("the lexer refuses it");
        assert_eq!(error.message, message, "{text:?}");
        assert!(parse_pattern(text).is_err(), "{text:?}");
    }
}

/// The value is the code point, so a raw character and its escape are one value: equality does
/// not see the spelling.
#[test]
fn the_same_code_point_written_as_an_escape_is_the_same_value_unmarked() {
    for (raw, escapes, _) in every_raw() {
        let expected = KoreString::from(format!("a{raw}b"));
        for escape in escapes {
            let value = string_value(&domain_value(escape));
            assert_eq!(value, expected, "{escape} names {raw:?}");
            assert_eq!(value.raw_character(), None, "{escape}");
        }
    }
}

/// The printer writes a code point as the literal wrote it: a raw character as itself, so the
/// invalid text prints as itself, and an escape as the printer's escape of that code point, a
/// valid text of the same value. The printed text reads back to the same spelling.
#[test]
fn the_printer_writes_a_raw_character_raw_and_an_escape_escaped() {
    let print = |text: &str| {
        Printer::compact()
            .print_pattern(&parse_pattern(text).unwrap_or_else(|error| panic!("{text:?}: {error}")))
    };
    for (raw, escapes, _) in every_raw() {
        let text = domain_value(&raw.to_string());
        assert_eq!(print(&text), text, "{raw:?} prints raw");
        let written = domain_value(escapes[0]);
        for escape in escapes {
            assert_eq!(
                print(&domain_value(escape)),
                written,
                "{escape} prints escaped"
            );
        }
        assert_eq!(
            pattern_text_violation(&parse_pattern(&written).unwrap()),
            None
        );
    }
    // One literal mixing the two spellings of one code point, and two literals of one value
    // spelled differently: each code point is written as it stood.
    for text in [
        domain_value("\\t\t\\t\u{e9}\\xe9\0\\x00"),
        format!(
            r#"pair{{}}({}, {})"#,
            domain_value("\t"),
            domain_value(r"\t")
        ),
        "\\dv{SortBytes{}}(\"\u{e9}\\xe9\t\\t\")".to_owned(),
    ] {
        let printed = print(&text);
        assert_eq!(printed, text);
        assert_eq!(print(&printed), printed);
    }
}

/// A definition printed after reading keeps its raw characters, so it stays invalid, naming the
/// same entry, and printing is a fixed point.
#[test]
fn a_printed_definition_keeps_its_raw_characters() {
    for (raw, _, entry) in every_raw() {
        for place in ["definition", "pattern", "sentence", "module"] {
            let text = definition_text(place, &raw.to_string());
            let printed = Printer::pretty(100).print_definition(&parse_definition(&text).unwrap());
            let reread = parse_definition(&printed)
                .unwrap_or_else(|error| panic!("{raw:?} in the {place}: {error}"));
            assert_eq!(
                first_violation(&reread).map(|violation| violation.condition.entry()),
                Some(entry),
                "{raw:?} in the {place}"
            );
            assert_eq!(Printer::pretty(100).print_definition(&reread), printed);
        }
    }
}

/// Validity reports a raw character in a literal wherever the text holds it, at that place,
/// naming kk:t807 for a C0 control or DEL and kk:t492 for a character at or above U+0080.
#[test]
fn validity_reports_a_raw_character_where_the_text_holds_it() {
    for (raw, entry) in [
        ('\u{e9}', T492),
        ('\u{85}', T492),
        ('\t', T807),
        ('\0', T807),
        ('\u{7f}', T807),
        ('\u{1f}', T807),
        ('\n', T807),
    ] {
        let condition = if entry == T807 {
            Condition::ControlCharacterInLiteral
        } else {
            Condition::RawCharacterInLiteral
        };
        for (place, module, sentence) in [
            ("definition", "", None),
            ("pattern", "M", Some(1)),
            ("sentence", "M", Some(1)),
            ("module", "M", None),
        ] {
            let text = definition_text(place, &raw.to_string());
            let definition =
                parse_definition(&text).unwrap_or_else(|error| panic!("{place}: {error}"));
            let violation = first_violation(&definition)
                .unwrap_or_else(|| panic!("a raw {raw:?} in the {place}'s literal is invalid"));
            assert_eq!(violation.condition, condition, "{raw:?} in the {place}");
            assert_eq!(violation.condition.entry(), entry, "{raw:?} in the {place}");
            assert!(violation.condition.definite(), "{raw:?}");
            assert_eq!(
                (violation.site, violation.citation()),
                (
                    Site::Definition,
                    "kore-syntax.md:17-29, String literals".to_owned()
                ),
                "{raw:?} in the {place}"
            );
            assert_eq!(
                (violation.module.as_str(), violation.sentence),
                (module, sentence),
                "{raw:?} in the {place}"
            );
            let code_point = format!("U+{:04X}", u32::from(raw));
            assert!(violation.message.contains(&code_point), "{violation:?}");
        }
    }
}

/// A text holding a raw character of each class fails the production at both, and the refusal
/// names kk:t492, the entry kk:t807 rests on (kk:t807 ruling (5)): in one literal, in two
/// literals of one sentence, or with the control character earlier in the text.
#[test]
fn a_text_with_both_classes_is_refused_naming_t492() {
    for text in [
        definition_text("pattern", "\t\u{e9}"),
        definition_text_at(&[("pattern", "\t"), ("sentence", "\u{e9}")]),
        definition_text_at(&[("definition", "\0"), ("module", "\u{e9}")]),
    ] {
        let violation = first_violation(&parse_definition(&text).unwrap()).unwrap();
        assert_eq!(
            violation.condition,
            Condition::RawCharacterInLiteral,
            "{text:?}"
        );
        assert!(violation.message.contains("U+00E9"), "{violation:?}");
    }
    let violation =
        pattern_text_violation(&parse_pattern(&pair_text("\t\u{e9}")).unwrap()).unwrap();
    assert_eq!(violation.condition.entry(), T492);
}

/// The contrast: the same code point written as an escape, at every place, and plain ASCII give
/// a valid text.
#[test]
fn an_escape_or_plain_ascii_gives_no_violation() {
    for place in ["definition", "pattern", "sentence", "module"] {
        for (raw, escapes, _) in every_raw() {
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
/// while `\xe9` is the same byte, unrecorded; a raw tab is the byte 0x09, recorded so.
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
    let tab = bytes("\\dv{SortBytes{}}(\"a\tb\")");
    assert_eq!(tab, KoreString::from(vec![b'a', 9, b'b']));
    assert_eq!(tab.raw_written(), &[(1, '\t')]);
}

/// A `\dv` of any string is KORE, so a `Bytes` literal holding a code point above U+00FF is
/// read: no byte stores that code point, so the value is wide (`KoreString::wide`), the UTF-8 of
/// its code points so marked. It is another value than the `Bytes` literal of those UTF-8 bytes
/// (`"\u0100"` is one code point, `"\xc4\x80"` two), and it prints back as it was written. A
/// literal whose code points are each at most U+00FF stays one byte per code point, unmarked.
#[test]
fn a_bytes_literal_above_a_byte_is_read_wide() {
    let value = |text: &str| match &parse_pattern(text) {
        Ok(Pattern::DomainValue { value, .. }) => value.clone(),
        other => panic!("{text:?} is no domain value: {other:?}"),
    };
    let print = |text: &str| Printer::compact().print_pattern(&parse_pattern(text).unwrap());

    let wide = value(r#"\dv{SortBytes{}}("a\u0100")"#);
    assert!(wide.is_wide());
    assert_eq!(wide, KoreString::wide("a\u{100}"));
    let narrow = value(r#"\dv{SortBytes{}}("a\xc4\x80")"#);
    assert!(!narrow.is_wide());
    assert_eq!(narrow, KoreString::from(vec![b'a', 0xc4, 0x80]));
    assert_ne!(wide, narrow);
    assert_ne!(wide, KoreString::from("a\u{100}"));
    for text in [
        r#"\dv{SortBytes{}}("a\u0100")"#,
        r#"\dv{SortBytes{}}("\U0001f600\xff")"#,
        "\\dv{SortBytes{}}(\"\u{100}\")",
    ] {
        assert_eq!(print(text), text);
    }
    let raw = value("\\dv{SortBytes{}}(\"\u{e9}\u{100}\")");
    assert!(raw.is_wide());
    assert_eq!(raw.raw_written(), &[(0, '\u{e9}'), (2, '\u{100}')]);
    assert_eq!(
        value(r#"\dv{SortBytes{}}("\u00ff")"#),
        KoreString::from(vec![0xff])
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

/// `pair{}("ab", "a<body>b")`, both `SortString{}` domain values: the second literal is the
/// pattern's third node in pre-order (the application, then each domain value).
fn pair_text(body: &str) -> String {
    format!(
        r#"pair{{}}(\dv{{SortString{{}}}}("ab"), {})"#,
        domain_value(body)
    )
}

/// A pattern read on its own from KORE text breaks the string literal grammar as a definition's
/// pattern does: a raw U+00E9 is reported with the condition, its entry and citation, and the
/// literal's pre-order node, by `pattern_text_violation`, and is refused, so located, where a
/// consumer reads the text (`pattern_from_text`, and `codec::decode_bytes` on text).
#[test]
fn a_text_pattern_with_a_raw_character_is_refused_naming_the_condition_and_the_literal() {
    let text = pair_text(&'\u{e9}'.to_string());
    let read = parse_pattern(&text).expect("the reader is total on a raw U+00E9");
    let violation = pattern_text_violation(&read).expect("a raw U+00E9 is no KORE text");
    assert_eq!(violation.condition, Condition::RawCharacterInLiteral);
    assert_eq!(violation.condition.entry(), T492);
    // Found in a pattern read alone, it is cited to the grammar of <pattern> as well, which a
    // definition's violation is not (`validity_reports_a_raw_character_where_the_text_holds_it`).
    assert_eq!(violation.site, Site::Pattern);
    assert_eq!(
        violation.citation(),
        "kore-syntax.md:17-29, String literals; \
         kore-syntax.md:323, a valid pattern conforms to the grammar of <pattern>"
    );
    assert_eq!((violation.node, violation.sentence), (3, None));
    assert!(violation.message.contains("U+00E9"), "{violation:?}");

    let refused = pattern_from_text(&text).expect_err("a raw U+00E9 is refused");
    assert_eq!(refused, PatternTextError::Invalid(violation));
    let expected = "invalid KORE (kk:t492-raw-non-ascii-literal): pattern node 3: a string \
                    literal writes U+00E9 as itself; write it as an escape (kore-syntax.md:17-29, \
                    String literals; kore-syntax.md:323, a valid pattern conforms to the grammar \
                    of <pattern>)";
    assert_eq!(refused.to_string(), expected);

    let decoded = codec::decode_bytes(text.as_bytes()).expect_err("decoding text refuses it");
    assert_eq!(decoded.encoding, codec::Encoding::Text);
    assert_eq!(decoded.to_string(), format!("text KORE: {expected}"));
}

/// A raw control character in a pattern read on its own is refused so too, naming kk:t807, where
/// it once was a parse error that named no cause.
#[test]
fn a_text_pattern_with_a_raw_control_character_is_refused_naming_t807() {
    for (raw, _) in CONTROLS {
        let text = pair_text(&raw.to_string());
        let read = parse_pattern(&text).unwrap_or_else(|error| panic!("{raw:?}: {error}"));
        let violation = pattern_text_violation(&read).expect("a raw control is no KORE text");
        assert_eq!(violation.condition, Condition::ControlCharacterInLiteral);
        assert_eq!(violation.condition.entry(), T807);
        assert_eq!((violation.site, violation.node), (Site::Pattern, 3));
        assert_eq!(
            violation.citation(),
            "kore-syntax.md:17-29, String literals; \
             kore-syntax.md:323, a valid pattern conforms to the grammar of <pattern>"
        );
        let expected = format!(
            "invalid KORE ({T807}): pattern node 3: a string literal writes U+{:04X} as itself; \
             write it as an escape (kore-syntax.md:17-29, String literals; kore-syntax.md:323, a \
             valid pattern conforms to the grammar of <pattern>)",
            u32::from(raw)
        );
        assert_eq!(
            pattern_from_text(&text).expect_err("refused").to_string(),
            expected
        );
        let decoded = codec::decode_bytes(text.as_bytes()).expect_err("decoding text refuses it");
        assert_eq!(decoded.to_string(), format!("text KORE: {expected}"));
    }
}

/// The contrast: the same code point written as an escape is KORE text, and is read by every
/// consumer; and the same pattern given as KORE JSON, which spells no literal, is accepted,
/// whether the JSON was written from the escaped or from the raw reading, since both are one
/// value.
#[test]
fn the_same_code_point_as_an_escape_or_as_json_is_accepted() {
    for (raw, escapes, _) in every_raw() {
        let raw_reading = parse_pattern(&pair_text(&raw.to_string())).unwrap();
        assert!(pattern_text_violation(&raw_reading).is_some(), "{raw:?}");
        for escape in escapes {
            let text = pair_text(escape);
            let read = pattern_from_text(&text).unwrap_or_else(|error| panic!("{escape}: {error}"));
            assert_eq!(pattern_text_violation(&read), None, "{escape}");
            assert_eq!(read, raw_reading, "{escape}");
            assert_eq!(
                codec::decode_bytes(text.as_bytes()).unwrap(),
                read,
                "{escape}"
            );
        }
        for reading in [
            &raw_reading,
            &pattern_from_text(&pair_text(escapes[0])).unwrap(),
        ] {
            let json = kore_json::to_string(reading).unwrap();
            let decoded = codec::decode_bytes(json.as_bytes())
                .unwrap_or_else(|error| panic!("{raw:?} as JSON: {error}"));
            assert_eq!(&decoded, reading, "{raw:?}");
            assert_eq!(pattern_text_violation(&decoded), None, "{raw:?}");
        }
    }
}
