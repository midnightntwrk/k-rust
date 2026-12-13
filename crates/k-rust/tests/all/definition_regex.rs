use std::collections::BTreeMap;

use ::regex::Regex as RustRegex;
use indoc::indoc;
use k_rust::definition::regex;
use k_rust::definition::{
    Attributes, LOCATION_ATTRIBUTE, ProductionItem, SOURCE_ATTRIBUTE, Sentence, check_regexes,
};
use k_rust::diagnostic::DiagnosticCode;
use k_rust::kast::{Label, Sort};
use proptest::prelude::*;
use serde_json::{Value, json};

macro_rules! regex_snapshot {
    ($name:ident, $source:expr) => {
        #[test]
        fn $name() {
            let source = $source;
            let parsed = regex::parse(source).unwrap();
            insta::with_settings!({
                description => format!("K regex:\n\n{source}"),
                omit_expression => true,
                prepend_module_to_snapshot => true,
            }, {
                insta::assert_debug_snapshot!(parsed);
            });
        }
    };
}

macro_rules! regex_error_snapshot {
    ($name:ident, $source:expr) => {
        #[test]
        fn $name() {
            let source = $source;
            let error = regex::parse(source).unwrap_err();
            insta::with_settings!({
                description => format!("Invalid K regex:\n\n{source}"),
                omit_expression => true,
                prepend_module_to_snapshot => true,
            }, {
                insta::assert_debug_snapshot!(error);
            });
        }
    };
}

regex_snapshot!(
    anchors_precedence_and_repetition,
    "^({Digit}|[a-f])+x{2,4}$"
);
regex_snapshot!(classes_escapes_and_unicode, "[^\\n\\-🙂]");
regex_snapshot!(stacked_repetitions, "a?*+{2}{3,}{4,5}");
regex_snapshot!(nested_concatenation, "({Upper}{Lower})+|x(yz)?");
regex_snapshot!(
    actual_newline_character,
    indoc!(
        "
        a
        b
        "
    )
    .trim()
);

regex_error_snapshot!(empty_regex_error, "");
regex_error_snapshot!(unescaped_anchor_error, "a$b");
regex_error_snapshot!(unmatched_close_group_error, "a)");
regex_error_snapshot!(invalid_identifier_error, "{lowercase}");
regex_error_snapshot!(empty_character_class_error, "[]");
regex_error_snapshot!(oversized_repetition_error, "a{999999999999}");

#[test]
fn canonical_printer_keeps_each_anchor_as_written() {
    for (source, canonical) in [
        ("a", "a"),
        ("^a", "^a"),
        (r"\Aa", r"\Aa"),
        ("a$", "a$"),
        ("^a$", "^a$"),
        (r"\Aa$", r"\Aa$"),
        ("^a|b$", "^a|b$"),
        (r"\Aa|b$", r"\Aa|b$"),
        // The anchors apply to the whole top-level alternation, so the group is redundant.
        ("^(a|b)$", "^a|b$"),
        (r"\A(a|b)$", r"\Aa|b$"),
    ] {
        assert_eq!(
            regex::parse(source).unwrap().to_canonical_string(),
            canonical,
            "{source}"
        );
    }
    // Distinct anchors are distinct regexes, so they have distinct canonical forms.
    let forms = ["a", "^a", r"\Aa", "a$", "^a$", r"\Aa$"]
        .map(|source| regex::parse(source).unwrap().to_canonical_string());
    assert_eq!(
        forms
            .iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        6
    );
}

#[test]
fn flex_printer_mangles_named_lexical_identifiers() {
    assert_eq!(regex::mangle_flex_identifier("Word"), "Word");
    assert_eq!(regex::mangle_flex_identifier("#Word"), "_Hash_Word");
    assert_eq!(
        regex::parse("{#Word}{Digit}").unwrap().to_flex_string(),
        "{_Hash_Word}{Digit}"
    );
}

#[test]
fn flex_printer_escapes_flex_pattern_characters() {
    for (character, expected) in [
        ('^', r"\^"),
        ('$', r"\$"),
        ('|', r"\|"),
        ('?', r"\?"),
        ('*', r"\*"),
        ('+', r"\+"),
        ('(', r"\("),
        (')', r"\)"),
        ('{', r"\{"),
        ('}', r"\}"),
        ('[', r"\["),
        (']', r"\]"),
        ('\\', r"\\"),
        ('.', r"\."),
        ('"', r#"\""#),
        ('/', r"\/"),
        ('<', r"\<"),
        ('>', r"\>"),
        (' ', r"\ "),
    ] {
        let body = regex::RegexBody::Char(character);
        assert_eq!(body.to_flex_string(), expected, "character {character:?}");
    }
}

#[test]
fn flex_printer_uses_character_class_escaping() {
    for (character, expected) in [
        ('^', r"\^"),
        ('-', r"\-"),
        ('\\', r"\\"),
        ('[', r"\["),
        (']', r"\]"),
        (' ', r"\ "),
        ('/', "/"),
    ] {
        let member = regex::CharClass::Char(character);
        assert_eq!(member.to_flex_string(), expected, "character {character:?}");
    }
}

#[test]
fn flex_printer_preserves_repetition_and_precedence() {
    assert_eq!(
        regex::parse("(ab|c)?d{2}e{3,}f{4,5}")
            .unwrap()
            .to_flex_string(),
        "(ab|c)?d{2}e{3,}f{4,5}"
    );
}

#[test]
fn flex_printer_groups_non_ascii_code_points_and_encodes_classes() {
    assert_eq!(regex::parse("🙂+").unwrap().to_flex_string(), "(🙂)+");
    assert_eq!(
        regex::parse("[a🙂b🙁]").unwrap().to_flex_string(),
        r"([\x61-\x62]|\xF0\x9F\x99[\x81-\x82])"
    );
    assert_eq!(regex::parse("[a-z]").unwrap().to_flex_string(), "[a-z]");
    assert_eq!(
        regex::parse(".+").unwrap().to_flex_string(),
        concat!(
            r"([\x00-\x09\x0B-\x7F]|[\xC2-\xDF][\x80-\xBF]|\xE0[\xA0-\xBF][\x80-\xBF]",
            r"|[\xE1-\xEC][\x80-\xBF][\x80-\xBF]|\xED[\x80-\x9F][\x80-\xBF]",
            r"|[\xEE-\xEF][\x80-\xBF][\x80-\xBF]|\xF0[\x90-\xBF][\x80-\xBF][\x80-\xBF]",
            r"|[\xF1-\xF3][\x80-\xBF][\x80-\xBF][\x80-\xBF]|\xF4[\x80-\x8F][\x80-\xBF][\x80-\xBF])+"
        )
    );
}

#[test]
fn flex_name_keeps_classes_as_written() {
    assert_eq!(
        regex::parse("^[^a-z]+.[a🙂]$").unwrap().to_flex_name(),
        "^[^a-z]+.[a🙂]$"
    );
}

/// A Flex pattern as a pattern over bytes for Rust's regex engine: the Flex printer writes a
/// class, `.` and every byte outside ASCII in a syntax both engines read alike, but for the set
/// operations of Rust's class syntax (see [`flex_text_as_rust_regex`]).
fn flex_as_byte_regex(body: &regex::RegexBody) -> ::regex::bytes::Regex {
    let flex = body.to_flex_string();
    let rust = flex_text_as_rust_regex(&flex);
    ::regex::bytes::Regex::new(&format!(r"(?-u)\A(?:{rust})\z"))
        .unwrap_or_else(|error| panic!("{flex:?} as {rust:?}: {error}"))
}

/// The Flex printer's text in Rust's regex syntax.
///
/// A Flex class has no set operations: an unescaped `&` or `~` in it is that character, where
/// Rust reads a doubled `&&` or `~~` as an intersection or a symmetric difference, so each is
/// escaped here; outside a class both are plain characters in either syntax, and the escape changes
/// nothing. The printer escapes every other character Rust treats specially in a class (`[`, `]`,
/// `\`, `^` and `-`, so an unescaped `-` is a range and never the start of a `--` difference), and
/// each escape it writes (`\n`, `\r`, `\t`, `\xHH`, and `\` before punctuation or a space) means the
/// same byte in both syntaxes; an escaped character is copied with its backslash.
fn flex_text_as_rust_regex(flex: &str) -> String {
    let mut rust = String::with_capacity(flex.len());
    let mut characters = flex.chars();
    while let Some(character) = characters.next() {
        match character {
            '\\' => {
                rust.push('\\');
                rust.extend(characters.next());
            }
            '&' | '~' => {
                rust.push('\\');
                rust.push(character);
            }
            character => rust.push(character),
        }
    }
    rust
}

fn rust_character_regex(body: &regex::RegexBody) -> RustRegex {
    RustRegex::new(&format!(r"\A(?:{})\z", body.to_rust_string().unwrap())).unwrap()
}

/// Byte strings that encode no character: lone and stray continuation bytes, truncated, overlong
/// and surrogate encodings, a code point above U+10FFFF, and bytes no UTF-8 text holds.
const NOT_UTF8: [&[u8]; 9] = [
    b"\x80",
    b"\xC3",
    b"\xC0\x80",
    b"\xE0\x80\x80",
    b"\xED\xA0\x80",
    b"\xF4\x90\x80\x80",
    b"\xFF",
    b"\xC3\xA9\x80",
    b"\xF0\x9F\x99",
];

/// A generated scanner reads the UTF-8 bytes of its input, and the in-process scanner its
/// characters; a token is a sequence of characters, so a class or `.` in a Flex pattern must match
/// one whole character exactly where it matches that character in-process, never a part of one and
/// never a byte sequence that encodes no character.
#[test]
fn flex_printer_classes_match_whole_characters_as_the_in_process_pattern_does() {
    let mut characters = (0..=0x7F).filter_map(char::from_u32).collect::<Vec<_>>();
    characters.extend(
        [
            0x80, 0x81, 0xE9, 0xFC, 0xFF, 0x7FF, 0x800, 0x2028, 0x2029, 0x202A, 0xCFFF, 0xD000,
            0xD7FE, 0xD7FF, 0xE000, 0xE001, 0xE100, 0xE101, 0xFFFD, 0xFFFF, 0x10000, 0x1F640,
            0x1F641, 0x1F642, 0x1F643, 0x10FFFE, 0x10FFFF,
        ]
        .into_iter()
        .filter_map(char::from_u32),
    );
    let pairs = ['a', 'b', '\n', 'é', '\u{2028}', '🙂'];
    for source in [
        ".",
        "[^a-z]",
        r"[^\n]",
        "[a🙂b🙁]",
        "[^é]",
        "[^\u{7F}]",
        "[^\u{80}]",
        "[^\u{D7FF}]",
        "[^\u{E000}]",
        "[^\u{10FFFF}]",
        "[^\u{D7FF}\u{E000}]",
        "[^\u{D7FE}\u{E001}]",
        "[^\n\r\u{2028}]",
        "[\u{80}-\u{7FF}]",
        "[é-🙂]",
        "[^é-🙂]",
        "[\u{D7FF}-\u{E000}]",
        "[^\u{D7FF}-\u{E000}]",
        "[\u{D000}-\u{E100}]",
        "[^\u{D000}-\u{E100}]",
        "[a-é\u{2028}-\u{2029}]",
        "[^\u{0}-\u{10FFFF}]",
        "[^a]{2}",
        "a.b",
        "(.|[^b])+",
    ] {
        let body = regex::parse(source).unwrap().body;
        let bytes = flex_as_byte_regex(&body);
        let characters_regex = rust_character_regex(&body);
        let texts = characters
            .iter()
            .map(char::to_string)
            .chain(
                pairs
                    .iter()
                    .flat_map(|first| pairs.iter().map(move |second| format!("{first}{second}"))),
            )
            .chain(characters.iter().map(|character| format!("a{character}b")));
        for text in texts {
            assert_eq!(
                bytes.is_match(text.as_bytes()),
                characters_regex.is_match(&text),
                "{source:?} on {text:?}"
            );
        }
        for not_utf8 in NOT_UTF8 {
            for text in [not_utf8.to_vec(), [b"a", not_utf8, b"b"].concat()] {
                assert!(!bytes.is_match(&text), "{source:?} on {text:?}");
            }
        }
    }
}

/// The surrogate code points lie between U+D7FF and U+E000 and are no characters, so a range
/// across them holds the characters on either side and nothing else, and a negated one the
/// characters outside those; both printers' patterns must agree with that membership, the
/// in-process one included, whose engine computes the gaps between ranges across the surrogates
/// itself when it negates a class.
#[test]
fn a_class_range_across_the_surrogate_gap_holds_exactly_its_characters() {
    let probes = [
        0x0, 0x7F, 0x80, 0xCFFF, 0xD000, 0xD001, 0xD7FD, 0xD7FE, 0xD7FF, 0xE000, 0xE001, 0xE002,
        0xE0FF, 0xE100, 0xE101, 0x10FFFF,
    ]
    .into_iter()
    .filter_map(char::from_u32)
    .collect::<Vec<_>>();
    for (start, end) in [
        ('\u{D7FF}', '\u{E000}'),
        ('\u{D7FE}', '\u{E001}'),
        ('\u{D000}', '\u{E100}'),
        ('\u{80}', '\u{D7FF}'),
        ('\u{E000}', '\u{10FFFF}'),
    ] {
        for negated in [false, true] {
            let body = regex::RegexBody::CharClass {
                negated,
                members: vec![regex::CharClass::Range { start, end }],
            };
            let bytes = flex_as_byte_regex(&body);
            let characters = rust_character_regex(&body);
            for probe in &probes {
                let expected = (start..=end).contains(probe) != negated;
                let text = probe.to_string();
                assert_eq!(
                    bytes.is_match(text.as_bytes()),
                    expected,
                    "{:?} on {probe:?}",
                    body.to_flex_string()
                );
                assert_eq!(
                    characters.is_match(&text),
                    expected,
                    "{:?} on {probe:?}",
                    body.to_rust_string()
                );
            }
        }
    }
}

/// Both printers' patterns for the class `negated`/`members` match exactly the characters it
/// denotes among `probes`, each member's characters and their neighbours, and never a byte
/// sequence that encodes no character.
fn assert_class_denotes_its_characters(
    negated: bool,
    members: Vec<regex::CharClass>,
    probes: impl IntoIterator<Item = char>,
) -> Result<(), TestCaseError> {
    let body = regex::RegexBody::CharClass {
        negated,
        members: members.clone(),
    };
    let bytes = flex_as_byte_regex(&body);
    let characters = rust_character_regex(&body);
    let probes = probes.into_iter().chain(members.iter().flat_map(|member| {
        match *member {
            regex::CharClass::Char(character) => vec![character],
            regex::CharClass::Range { start, end } => [start as u32, end as u32]
                .into_iter()
                .flat_map(|point| [point.wrapping_sub(1), point, point + 1])
                .filter_map(char::from_u32)
                .collect(),
            regex::CharClass::UnicodeProperty { .. } => Vec::new(),
        }
    }));
    for probe in probes {
        let member = members.iter().any(|member| match *member {
            regex::CharClass::Char(character) => character == probe,
            regex::CharClass::Range { start, end } => (start..=end).contains(&probe),
            regex::CharClass::UnicodeProperty { negated, property } => {
                let cp = probe as u32;
                let in_prop = property
                    .scalar_ranges()
                    .iter()
                    .any(|&(s, e)| (s..=e).contains(&cp));
                in_prop != negated
            }
        });
        prop_assert_eq!(
            bytes.is_match(probe.to_string().as_bytes()),
            member != negated,
            "{:?} on {:?}",
            body.to_flex_string(),
            probe
        );
        prop_assert_eq!(
            characters.is_match(&probe.to_string()),
            member != negated,
            "{:?} on {:?}",
            body.to_rust_string(),
            probe
        );
    }
    for not_utf8 in NOT_UTF8 {
        prop_assert!(!bytes.is_match(not_utf8));
    }
    Ok(())
}

proptest! {
    #[test]
    fn flex_printer_classes_denote_the_characters_of_the_class(
        negated in any::<bool>(),
        members in prop::collection::vec(
            (any::<char>(), prop::option::of(0u32..0x2000)), 1..5),
        probes in prop::collection::vec(any::<char>(), 1..16),
    ) {
        let members = members
            .into_iter()
            .map(|(start, width)| match width.and_then(|width| char::from_u32(start as u32 + width)) {
                Some(end) => regex::CharClass::Range { start, end },
                None => regex::CharClass::Char(start),
            })
            .collect::<Vec<_>>();
        assert_class_denotes_its_characters(negated, members, probes)?;
    }
}

/// A Flex class has no set operations, so a class that holds a character twice, or a range and
/// one of its endpoints beside it, denotes each of those characters once, whichever character it
/// is: `&`, `~` and `-`, which Rust's class syntax doubles into operators, `[` and `:`, which it
/// reads as the start of a nested or named class, and the others it treats specially.
#[test]
fn flex_printer_class_with_a_repeated_character_denotes_that_character() {
    use regex::CharClass::{Char, Range};
    let range = |start, end| Range { start, end };
    let ascii = || (0..=0x7F).filter_map(char::from_u32);
    let mut classes = Vec::new();
    for character in ascii() {
        classes.push(vec![Char(character), Char(character)]);
        classes.push(vec![Char(character), Char(character), Char(character)]);
        classes.push(vec![Char('a'), Char(character), Char(character), Char('b')]);
    }
    classes.extend([
        vec![range('%', '&'), Char('&')],
        vec![Char('&'), range('&', '(')],
        vec![range('}', '~'), Char('~')],
        vec![Char('~'), range('~', '~')],
        vec![range(',', '-'), Char('-')],
        vec![Char('-'), range('-', '/')],
        vec![Char('&'), Char('~'), Char('&'), Char('~')],
        vec![Char('['), Char(':'), Char('a'), Char(':'), Char(']')],
        vec![Char('['), Char('='), Char('a'), Char('='), Char(']')],
    ]);
    for members in classes {
        for negated in [false, true] {
            assert_class_denotes_its_characters(negated, members.clone(), ascii()).unwrap();
        }
    }
}

#[test]
fn flex_printer_keeps_each_anchor_as_written() {
    // A Flex rule's leading `^` and trailing `$` apply to the whole rule, alternation included,
    // which is the scope a K token regex's line anchors have. Flex has no `\A` syntax (`\A` is
    // read as literal `'A'`), so `to_flex_string()` omits `start_of_input` while `to_flex_name()`
    // keeps `\A` to distinguish token names.
    for (source, flex, flex_name) in [
        ("a", "a", "a"),
        ("^a", "^a", "^a"),
        (r"\Aa", "a", r"\Aa"),
        ("a$", "a$", "a$"),
        ("^a$", "^a$", "^a$"),
        (r"\Aa$", "a$", r"\Aa$"),
        ("^a|b$", "^a|b$", "^a|b$"),
        (r"\Aa|b$", "a|b$", r"\Aa|b$"),
        ("^(a|b)", "^a|b", "^a|b"),
        (r"\A(a|b)", "a|b", r"\Aa|b"),
        ("(a|b)$", "a|b$", "a|b$"),
    ] {
        let parsed = regex::parse(source).unwrap();
        assert_eq!(parsed.to_flex_string(), flex, "{source}");
        assert_eq!(parsed.to_flex_name(), flex_name, "{source}");
    }
}

/// A K regex has no letter escape but `\n`, `\r` and `\t` (`\d` is refused), so a letter is the
/// letter, and the Rust pattern holds it as written, not as one of Rust's escapes.
#[test]
fn rust_printer_keeps_k_letters_literal() {
    assert!(regex::parse(r"\d+").is_err());
    let pattern = regex::parse("d+").unwrap().to_flex_pattern().unwrap();
    let compiled = RustRegex::new(&format!(r"\A(?:{})\z", pattern.body)).unwrap();

    assert!(compiled.is_match("ddd"));
    assert!(!compiled.is_match("123"));
}

#[test]
fn rust_printer_escapes_rust_metacharacters() {
    for character in [
        '\\', '.', '+', '*', '?', '(', ')', '|', '[', ']', '{', '}', '^', '$', '#', '&', '-', '~',
    ] {
        let source = if character == '\\' {
            r"\\".to_owned()
        } else if matches!(
            character,
            '.' | '+' | '*' | '?' | '(' | ')' | '|' | '[' | ']' | '{' | '}' | '^' | '$'
        ) {
            format!(r"\{character}")
        } else {
            character.to_string()
        };
        let body = regex::parse(&source)
            .unwrap_or_else(|error| panic!("{source:?}: {error}"))
            .to_flex_pattern()
            .unwrap()
            .body;
        let compiled = RustRegex::new(&format!(r"\A(?:{body})\z"))
            .unwrap_or_else(|error| panic!("{source:?} -> {body:?}: {error}"));
        assert!(
            compiled.is_match(&character.to_string()),
            "{source:?} -> {body:?}"
        );
    }
}

#[test]
fn flex_pattern_carries_each_anchor_as_written() {
    for (source, start_line, start_of_input, end_line) in [
        ("a", false, false, false),
        ("^a", true, false, false),
        (r"\Aa", false, true, false),
        ("a$", false, false, true),
        ("^a$", true, false, true),
        (r"\Aa$", false, true, true),
        ("^a|b", true, false, false),
        (r"\Aa|b", false, true, false),
        ("a|b$", false, false, true),
    ] {
        let pattern = regex::parse(source).unwrap().to_flex_pattern().unwrap();
        assert_eq!(
            (pattern.start_line, pattern.start_of_input, pattern.end_line),
            (start_line, start_of_input, end_line),
            "{source}"
        );
    }
}

#[test]
fn rust_printer_rejects_unexpanded_lexical_references() {
    let error = regex::parse("{Name}")
        .unwrap()
        .to_flex_pattern()
        .unwrap_err();

    assert_eq!(error.name, "Name");
}

#[test]
fn misplaced_anchors_and_empty_alternatives_are_rejected_and_anchors_are_parsed() {
    for invalid in [
        "^", "$", "^$", r"\A", r"\A$", r"\A^a", r"^\Aa", "a^b", "a$b", r"a\Ab", r"[\A]", "$a^",
        "|", "a|", "|a",
    ] {
        assert!(regex::parse(invalid).is_err(), "{invalid}");
    }
    // An anchor is a property of the whole regex: inside a group or next to an inner `|` it is a
    // syntax error, not an anchor of that alternative.
    for invalid in [
        "(^a)", "(a$)", r"(\Aa)", "a|^b", r"a|\Ab", "a$|b", "(a|^b)", "(a$|b)", "^(^a)", "(a$)$",
        "^a|^b", "a$|b$", r"\A\Aa",
    ] {
        assert!(regex::parse(invalid).is_err(), "{invalid}");
    }

    let start = regex::parse("^ab").unwrap();
    assert!(start.start_line);
    assert!(!start.start_of_input);
    assert!(!start.end_line);
    let soi = regex::parse(r"\Aab").unwrap();
    assert!(!soi.start_line);
    assert!(soi.start_of_input);
    assert!(!soi.end_line);
    let end = regex::parse("ab$").unwrap();
    assert!(!end.start_line);
    assert!(!end.start_of_input);
    assert!(end.end_line);
    let both = regex::parse("^a$").unwrap();
    assert!(both.start_line && !both.start_of_input && both.end_line);
    let soi_end = regex::parse(r"\Aa$").unwrap();
    assert!(!soi_end.start_line && soi_end.start_of_input && soi_end.end_line);

    assert_eq!(
        regex::parse("\\^ab").unwrap().to_canonical_string(),
        "\\^ab"
    );
    assert_eq!(
        regex::parse("a\\$b").unwrap().to_canonical_string(),
        "a\\$b"
    );
    assert_eq!(regex::parse("a|b").unwrap().to_canonical_string(), "a|b");
    assert_eq!(regex::parse("ab|c").unwrap().to_canonical_string(), "ab|c");
}

#[test]
fn token_regex_corpus_round_trips_through_the_canonical_printer() {
    // Curated directly from parser/outer/RegexTest.java at the README-pinned K commit.
    let corpus = [
        "#([a-fA-F0-9][a-fA-F0-9])*",
        "#\\(-*alloc[0-9]+(\\+0x[0-9a-fA-F]+)?-*\\)#",
        "%(@|[_a-zA-Z][_0-9a-zA-Z\\.]*)?",
        "(#.*)|[\\n \\t\\r]*",
        "([\\+\\-]?[0-9]+(\\.[0-9]*)?|\\.[0-9]+)([eE][\\+\\-]?[0-9]+)?",
        "(\\/\\*([^\\*]|(\\*+([^\\*\\/])))*\\*+\\/)",
        "({DecConstant}|{OctConstant}|{HexConstant})({IntSuffix}?)",
        "0x([0-9a-fA-F]{2})*",
        "C[A,D]{2,}R",
        "[A-Za-z'\\-][A-Za-z'0-9\\-]*",
        "[\\+\\-]?0x[0-9a-fA-F]+(_[0-9a-fA-F]+)*",
        "[\\\"]([^\\\"\\n\\r\\\\]|[\\\\][nrtf\\\"\\\\])*[\\\"]",
        "[a-zA-Z0-9\\+\\/=]+",
        "[a-zA-Z_#][A-Za-z_0-9]*",
        "\\$[0-9a-zA-Z!$%&'*+/<>?_`|~=:\\@\\^.\\-]+",
        "\\(;([^;]|(;+([^;\\)])))*;\\)",
        "`(\\\\`|\\\\\\\\|[^`\\\\\\n\\r])+`",
        "forall.[ab][#*]",
        "{EncodingPrefix}?\\\"{SCharSeq}?\\\"",
        "{IdentifierNonDigit}(({IdentifierNonDigit}|{Digit})*)",
        "🙁|🙂",
    ];
    for source in corpus {
        let parsed = regex::parse(source).unwrap_or_else(|error| panic!("{source}: {error}"));
        let printed = parsed.to_canonical_string();
        let reparsed = regex::parse(&printed).unwrap();
        assert_eq!(parsed, reparsed, "{source} -> {printed}");
        assert_eq!(printed, reparsed.to_canonical_string());
    }
}

#[test]
fn regex_checks_names_anchors_and_parse_errors() {
    let lexical_line = lexical("Anchor", "^a$", Attributes::default());
    let lexical_soi = lexical("SoiAnchor", r"\Aa", Attributes::default());
    let unknown = regex_production("{Missing}", Attributes::default());
    let invalid = regex_production("[]", located("invalid.k", 7));
    let local = [&lexical_line, &lexical_soi, &unknown, &invalid];
    let diagnostics = check_regexes(&local, &local);

    assert_eq!(diagnostics.len(), 4);
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic.message == "Named lexical syntax cannot contain line anchors."
    }));
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic.message == "Named lexical syntax cannot contain start-of-input anchor '\\A'."
    }));
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic
            .message
            .contains("Unrecognized lexical identifiers")
    }));
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic.code == DiagnosticCode::InvalidRegex
            && diagnostic
                .message
                .contains("Character class cannot be empty")
            && diagnostic.source.as_deref() == Some("invalid.k")
    }));
}

#[test]
fn lexical_cycles_are_disjoint_and_rotate_to_the_earliest_source() {
    let a = lexical("A", "{B}", located("cycle.k", 20));
    let b = lexical("B", "{A}", located("cycle.k", 10));
    let c = lexical("C", "{C}", located("cycle.k", 30));
    let local = [&a, &b, &c];
    let diagnostics = check_regexes(&local, &local);

    assert_eq!(diagnostics.len(), 2);
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic.message == "Circular dependency between lexical identifiers: [B, A]"
    }));
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic.message == "Circular dependency between lexical identifiers: [C]"
    }));
}

#[test]
fn every_issue_of_the_regexes_of_one_production_is_reported() {
    let production = Sentence::Production {
        label: Some(Label::new("token")),
        parameters: Vec::new(),
        sort: Sort::new("Token"),
        items: vec![
            ProductionItem::regex("[^é-zZ-A]"),
            ProductionItem::regex("[a-z][é-ü][\u{D7FF}-\u{E000}]"),
            ProductionItem::regex("[^ü]x{3,1}[à-a]"),
        ],
        attributes: Attributes::default(),
    };
    let messages = check_regexes(&[&production], &[&production])
        .into_iter()
        .map(|diagnostic| diagnostic.message)
        .collect::<Vec<_>>();

    assert_eq!(
        messages,
        [
            "Invalid character range 'é-z'. Start of range U+00E9 is greater than end of range U+007A.",
            "Invalid character range 'Z-A'. Start of range U+005A is greater than end of range U+0041.",
            "Invalid numeric range 'x{3,1}'. Start of range 3 is greater than end of range 1.",
            "Invalid character range 'à-a'. Start of range U+00E0 is greater than end of range U+0061.",
        ]
    );
}

fn regex_source() -> impl Strategy<Value = String> {
    let atom = prop_oneof![
        "[a-zA-Z0-9_]".prop_map(|value| value),
        Just(".".to_owned()),
        "[A-Z][a-zA-Z0-9]{0,5}".prop_map(|name| format!("{{{name}}}")),
        ("[a-z]", "[a-z]").prop_map(|(start, end)| format!("[{start}-{end}]")),
        prop::sample::select(vec!['^', '$', '|', '?', '*', '+', '(', ')', '[', ']', '\\'])
            .prop_map(|character| format!("\\{character}")),
    ];
    let repeated =
        (atom, 0_u8..6, 0_u8..8, 0_u8..8).prop_map(|(atom, repeat, lower, upper)| match repeat {
            0 => atom,
            1 => format!("{atom}?"),
            2 => format!("{atom}*"),
            3 => format!("{atom}+"),
            4 => format!("{atom}{{{lower}}}"),
            _ => format!("{atom}{{{lower},{upper}}}"),
        });
    let concat = prop::collection::vec(repeated, 1..5).prop_map(|members| members.join(""));
    (
        0_u8..3,
        prop::collection::vec(concat, 1..4),
        any::<bool>(),
    )
        .prop_map(|(start, members, end)| {
            format!(
                "{}{}{}",
                match start {
                    0 => "",
                    1 => "^",
                    _ => r"\A",
                },
                members.join("|"),
                if end { "$" } else { "" }
            )
        })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn generated_source_round_trips(source in regex_source()) {
        let parsed = regex::parse(&source).unwrap();
        let printed = parsed.to_canonical_string();
        let reparsed = regex::parse(&printed).unwrap();
        prop_assert_eq!(&parsed, &reparsed);
        prop_assert_eq!(printed, reparsed.to_canonical_string());
    }

    #[test]
    fn arbitrary_input_never_panics(source in any::<String>()) {
        let _ = regex::parse(&source);
    }
}

#[test]
fn unicode_property_tokens_preserve_longest_match_and_utf8_code_points() {
    // Verify Flex UTF-8 byte-sequence printer and Rust printer agree on Unicode properties.
    let ident_re = regex::parse(r"[\p{XID_Start}_]\p{XID_Continue}*").unwrap();
    let flex_bytes = flex_as_byte_regex(&ident_re.body);
    let rust_chars = rust_character_regex(&ident_re.body);
    for (sample, expected) in [
        ("abc", true),
        ("_x1", true),
        ("π", true),
        ("letπ", true),
        ("Élan", true),
        ("変数_1", true),
        ("1abc", false),
        (" ", false),
        ("🚀", false),
    ] {
        assert_eq!(
            flex_bytes.is_match(sample.as_bytes()),
            expected,
            "flex byte regex on {sample:?}"
        );
        assert_eq!(
            rust_chars.is_match(sample),
            expected,
            "rust char regex on {sample:?}"
        );
    }

    // End-to-end program parsing: keyword `let` vs Unicode identifier `letπ` (longest-match)
    // and exact UTF-8 code points preserved in KAST tokens.
    let source = r#"
module UNICODE-ID
  syntax Ident ::= r"[\\p{XID_Start}_]\\p{XID_Continue}*" [token]
  syntax Expr ::= Ident
                | "let" Ident "=" Ident [symbol(letBind)]
endmodule
"#;
    let parsed = k_rust::outer::parse("unicode.k", source).unwrap();
    let definition = k_rust::outer::lower(&parsed, "UNICODE-ID").unwrap();
    let parser = k_rust::inner::ProgramParser::new(&definition, "UNICODE-ID").unwrap();

    // `let π = Élan` parses `let` as keyword and exact UTF-8 tokens `π` and `Élan`.
    let parsed_let = parser
        .parse(&k_rust::kast::Sort::new("Expr"), "let π = Élan")
        .unwrap();
    assert_eq!(
        parsed_let.typed_term(),
        &k_rust::kast::Term::apply(
            "letBind",
            vec![
                k_rust::kast::Term::Token {
                    sort: k_rust::kast::Sort::new("Ident"),
                    token: "π".to_owned(),
                },
                k_rust::kast::Term::Token {
                    sort: k_rust::kast::Sort::new("Ident"),
                    token: "Élan".to_owned(),
                },
            ],
        )
    );

    // `letπ` scans as ONE Ident token `"letπ"` via longest-match, not keyword `"let"` + `"π"`.
    let parsed_ident = parser
        .parse(&k_rust::kast::Sort::new("Expr"), "letπ")
        .unwrap();
    assert_eq!(
        parsed_ident.typed_term(),
        &k_rust::kast::Term::Token {
            sort: k_rust::kast::Sort::new("Ident"),
            token: "letπ".to_owned(),
        }
    );

    // `let` alone is a keyword, not a bare Expr.
    assert!(
        parser
            .parse(&k_rust::kast::Sort::new("Expr"), "let")
            .is_err()
    );
}

fn attrs(entries: &[(&str, Value)]) -> Attributes {
    Attributes::new(
        entries
            .iter()
            .map(|(key, value)| ((*key).into(), value.clone()))
            .collect::<BTreeMap<_, _>>(),
    )
}

fn located(source: &str, line: u32) -> Attributes {
    attrs(&[
        (SOURCE_ATTRIBUTE, json!(source)),
        (LOCATION_ATTRIBUTE, json!([line, 1, line, 20])),
    ])
}

fn lexical(name: &str, regex: &str, attributes: Attributes) -> Sentence {
    Sentence::SyntaxLexical {
        name: name.into(),
        regex: regex.into(),
        attributes,
    }
}

fn regex_production(regex: &str, attributes: Attributes) -> Sentence {
    Sentence::Production {
        label: Some(Label::new("token")),
        parameters: Vec::new(),
        sort: Sort::new("Token"),
        items: vec![ProductionItem::regex(regex)],
        attributes,
    }
}
