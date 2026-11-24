use k_rust_regex::{Issue, RegexBody, check, parse};

fn issues(source: &str) -> Vec<Issue> {
    check(&parse(source).unwrap_or_else(|error| panic!("{source}: {error}")))
}

fn messages(source: &str) -> Vec<String> {
    issues(source).iter().map(ToString::to_string).collect()
}

#[test]
fn leftover_input_names_the_offending_token() {
    for (source, index, message) in [
        ("a)", 1, "Unexpected token ')'. Did you mean '\\)'?"),
        ("ab)c", 2, "Unexpected token ')'. Did you mean '\\)'?"),
        ("(a))", 3, "Unexpected token ')'. Did you mean '\\)'?"),
        ("a$b", 1, "Unexpected token '$'. Did you mean '\\$'?"),
        ("a$)", 1, "Unexpected token '$'. Did you mean '\\$'?"),
    ] {
        let error = parse(source).unwrap_err();
        assert_eq!(
            (error.index, error.message.as_str()),
            (index, message),
            "{source}"
        );
    }
}

#[test]
fn parse_error_index_counts_chars_and_byte_index_counts_bytes() {
    let error = parse("éé)").unwrap_err();
    assert_eq!(error.index, 2);
    assert_eq!(error.byte_index(), 4);
    assert_eq!(&error.input[error.byte_index()..], ")");

    let at_end = parse("é\\").unwrap_err();
    assert_eq!(at_end.index, 2);
    assert_eq!(at_end.byte_index(), at_end.input.len());
}

#[test]
fn descending_char_range_is_reported_per_occurrence() {
    assert_eq!(
        issues("[z-a]b[Z-A]"),
        [
            Issue::DescendingCharRange {
                start: 'z',
                end: 'a'
            },
            Issue::DescendingCharRange {
                start: 'Z',
                end: 'A'
            },
        ]
    );
    assert_eq!(
        messages("[z-a]")[0],
        "Invalid character range 'z-a'. Start of range U+007A is greater than end of range U+0061."
    );
    assert!(issues("[a-a][a-z]").is_empty());
}

#[test]
fn descending_repeat_is_reported_with_its_operand() {
    assert_eq!(
        issues("(ab){3,1}"),
        [Issue::DescendingRepeat {
            body: parse("ab").unwrap().body,
            at_least: 3,
            at_most: 1,
        }]
    );
    assert_eq!(
        messages("x{5,2}"),
        ["Invalid numeric range 'x{5,2}'. Start of range 5 is greater than end of range 2."]
    );
    assert!(issues("x{2,2}x{0,}").is_empty());
}

#[test]
fn a_class_may_hold_any_character_as_a_member_or_a_range_endpoint() {
    assert!(
        issues("[^é][^\u{2028}\u{2029}]é[^é🙂][é-ü][^a-ü][\u{D7FF}-\u{E000}][\u{80}-\u{10FFFF}]")
            .is_empty()
    );
}

#[test]
fn issues_are_reported_in_preorder() {
    assert_eq!(
        issues("[^é]x{3,1}[à-a][^ü-é]"),
        [
            Issue::DescendingRepeat {
                body: RegexBody::Char('x'),
                at_least: 3,
                at_most: 1,
            },
            Issue::DescendingCharRange {
                start: 'à',
                end: 'a'
            },
            Issue::DescendingCharRange {
                start: 'ü',
                end: 'é'
            },
        ]
    );
}

#[test]
fn named_references_are_deduplicated_in_preorder() {
    let regex = parse("{B}({A}|{B})*{C}{A}").unwrap();
    assert_eq!(regex.body.named_references(), ["B", "A", "C"]);
    assert!(parse("[a-z]+").unwrap().body.named_references().is_empty());
    // Name resolution is definition-dependent, so check does not report references.
    assert!(check(&regex).is_empty());
}

/// A letter or digit escape other than `\n`, `\r` and `\t` has no meaning in K's token regexes,
/// so it is refused at its backslash rather than read as the letter or digit itself; an escaped
/// reserved or other punctuation character is that character.
#[test]
fn an_escape_of_a_letter_or_digit_other_than_n_r_t_is_refused() {
    for (source, index) in [
        (r"\d+", 0),
        (r"a\f", 1),
        (r"[\v]", 1),
        (r"\x0b", 0),
        (r"[a-\u0085]", 3),
        (r"(a)\1", 3),
    ] {
        let error = parse(source).unwrap_err();
        let escaped = source[index + 1..].chars().next().unwrap();
        assert_eq!(error.index, index, "{source}: {error}");
        assert!(
            error
                .message
                .starts_with(&format!("Unknown escape '\\{escaped}'")),
            "{source}: {error}"
        );
    }
    for (source, character) in [
        (r"\n", '\n'),
        (r"\r", '\r'),
        (r"\t", '\t'),
        (r"\*", '*'),
        (r"\ ", ' '),
        (r"\-", '-'),
        (r"\é", 'é'),
    ] {
        assert_eq!(
            parse(source)
                .unwrap_or_else(|error| panic!("{source}: {error}"))
                .body,
            RegexBody::Char(character),
            "{source}"
        );
    }
}
