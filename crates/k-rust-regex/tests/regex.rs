use k_rust_regex::{CharClass, Issue, RegexBody, UNICODE_VERSION, UnicodeProperty, check, parse};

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

#[test]
fn unicode_property_escapes_match_pinned_unicode_16_tables() {
    assert_eq!(UNICODE_VERSION, "16.0.0");
    for &property in UnicodeProperty::ALL {
        let name = property.name();
        assert_eq!(UnicodeProperty::parse(name), Some(property));

        let pos_src = format!("\\p{{{name}}}");
        let neg_src = format!("\\P{{{name}}}");
        let pos = parse(&pos_src).unwrap_or_else(|err| panic!("{pos_src}: {err}"));
        let neg = parse(&neg_src).unwrap_or_else(|err| panic!("{neg_src}: {err}"));
        assert_eq!(pos.to_canonical_string(), pos_src);
        assert_eq!(neg.to_canonical_string(), neg_src);
        assert_eq!(
            pos.body,
            RegexBody::UnicodeProperty {
                negated: false,
                property
            }
        );
        assert_eq!(
            neg.body,
            RegexBody::UnicodeProperty {
                negated: true,
                property
            }
        );
        assert!(pos.body.has_unicode_property());
        assert!(neg.body.has_unicode_property());
        assert!(pos.body.named_references().is_empty());
        assert!(neg.body.named_references().is_empty());
        assert!(check(&pos).is_empty());
        assert!(check(&neg).is_empty());

        let extract_ranges = |hir: &regex_syntax::hir::Hir| -> Vec<(u32, u32)> {
            match hir.kind() {
                regex_syntax::hir::HirKind::Class(regex_syntax::hir::Class::Unicode(cls)) => cls
                    .iter()
                    .map(|range| (range.start() as u32, range.end() as u32))
                    .collect(),
                regex_syntax::hir::HirKind::Literal(lit) => {
                    let s = std::str::from_utf8(&lit.0).expect("valid UTF-8 literal");
                    let mut chars = s.chars();
                    let ch = chars.next().expect("non-empty literal");
                    assert!(chars.next().is_none(), "single-char literal expected");
                    vec![(ch as u32, ch as u32)]
                }
                other => panic!("expected unicode class or single literal for {pos_src}, got {other:?}"),
            }
        };

        let normalize_char_ranges = |ranges: &[(u32, u32)]| -> Vec<(char, char)> {
            let mut out: Vec<(char, char)> = Vec::new();
            for &(s, e) in ranges {
                let sc = char::from_u32(s).expect("scalar start");
                let ec = char::from_u32(e).expect("scalar end");
                if let Some((_, last_end)) = out.last_mut() {
                    let next_scalar = match *last_end as u32 {
                        0xD7FF => Some(0xE000),
                        v if v < 0x10_FFFF => Some(v + 1),
                        _ => None,
                    };
                    if next_scalar == Some(s) {
                        *last_end = ec;
                        continue;
                    }
                }
                out.push((sc, ec));
            }
            out
        };

        // Every raw table range must be sorted, disjoint, in-bounds, and strictly surrogate-free.
        let mut prev_end: Option<u32> = None;
        for &(s, e) in property.scalar_ranges() {
            assert!(s <= e, "{name}: inverted range ({s:#x}, {e:#x})");
            assert!(e <= 0x10_FFFF, "{name}: out-of-range end {e:#x}");
            assert!(
                !(s <= 0xDFFF && e >= 0xD800),
                "{name}: range ({s:#x}, {e:#x}) overlaps surrogates"
            );
            if let Some(prev) = prev_end {
                assert!(s > prev, "{name}: unsorted/overlapping ({s:#x}, {e:#x}) after {prev:#x}");
            }
            prev_end = Some(e);
        }

        // Compare our pinned scalar ranges against regex-syntax 0.8.11 (Unicode 16.0.0).
        let hir = regex_syntax::Parser::new()
            .parse(&pos_src)
            .unwrap_or_else(|err| panic!("regex-syntax {pos_src}: {err}"));
        let expected_ranges = extract_ranges(&hir);
        assert_eq!(
            normalize_char_ranges(property.scalar_ranges()),
            normalize_char_ranges(&expected_ranges),
            "property {name} diverged from pinned Unicode {UNICODE_VERSION}"
        );

        // Verify the printed Rust regex compiles via regex-syntax and denotes the exact same set
        // for both `\p{Name}` and `\P{Name}`.
        let rust_pos = pos.body.to_rust_string().unwrap();
        let rust_pos_hir = regex_syntax::Parser::new()
            .parse(&rust_pos)
            .unwrap_or_else(|err| panic!("rust printer {pos_src}: {err}"));
        let actual_ranges = extract_ranges(&rust_pos_hir);
        assert_eq!(
            normalize_char_ranges(&actual_ranges),
            normalize_char_ranges(&expected_ranges),
            "rust printer {pos_src}"
        );

        let neg_hir = regex_syntax::Parser::new()
            .parse(&neg_src)
            .unwrap_or_else(|err| panic!("regex-syntax {neg_src}: {err}"));
        let expected_neg_ranges = extract_ranges(&neg_hir);
        let rust_neg = neg.body.to_rust_string().unwrap();
        let rust_neg_hir = regex_syntax::Parser::new()
            .parse(&rust_neg)
            .unwrap_or_else(|err| panic!("rust printer {neg_src}: {err}"));
        let actual_neg_ranges = extract_ranges(&rust_neg_hir);
        assert_eq!(
            normalize_char_ranges(&actual_neg_ranges),
            normalize_char_ranges(&expected_neg_ranges),
            "rust printer {neg_src}"
        );

        // Verify Flex byte-sequence expansion succeeds and produces non-empty patterns for both.
        assert!(!pos.to_flex_string().is_empty(), "flex printer {pos_src}");
        assert!(!neg.to_flex_string().is_empty(), "flex printer {neg_src}");
    }

    // Empty-class Unicode negation `[^\p{L}\P{L}]` lowers cleanly to an empty set on both printers.
    let empty_unicode = parse(r"[^\p{L}\P{L}]").unwrap();
    let empty_rust = empty_unicode.body.to_rust_string().unwrap();
    let empty_hir = regex_syntax::Parser::new().parse(&empty_rust).unwrap();
    assert!(
        match empty_hir.kind() {
            regex_syntax::hir::HirKind::Class(regex_syntax::hir::Class::Unicode(cls)) => {
                cls.iter().next().is_none()
            }
            regex_syntax::hir::HirKind::Class(regex_syntax::hir::Class::Bytes(cls)) => {
                cls.iter().next().is_none()
            }
            _ => false,
        },
        "expected empty class for [^\\p{{L}}\\P{{L}}], got {empty_hir:?}"
    );
    assert_eq!(empty_unicode.to_flex_string(), r"[^\x00-\xFF]");

    // Class forms and canonical round-trip.
    let ident = parse(r"[\p{XID_Start}_]\p{XID_Continue}*").unwrap();
    assert_eq!(
        ident.to_canonical_string(),
        r"[\p{XID_Start}_]\p{XID_Continue}*"
    );
    assert!(ident.body.has_unicode_property());
    assert!(ident.body.named_references().is_empty());
    assert_eq!(
        parse(&ident.to_canonical_string()).unwrap(),
        ident
    );
    assert_eq!(
        ident.to_flex_name(),
        r"[\p{XID_Start}_]\p{XID_Continue}*"
    );

    // Double negation inside a character class: [^\P{White_Space}] equals \p{White_Space}.
    let double_neg = parse(r"[^\P{White_Space}]").unwrap();
    let ws = parse(r"\p{White_Space}").unwrap();
    let double_neg_hir = regex_syntax::Parser::new()
        .parse(&double_neg.body.to_rust_string().unwrap())
        .unwrap();
    let ws_hir = regex_syntax::Parser::new()
        .parse(&ws.body.to_rust_string().unwrap())
        .unwrap();
    assert_eq!(double_neg_hir, ws_hir);
    assert_eq!(
        double_neg.body,
        RegexBody::CharClass {
            negated: true,
            members: vec![CharClass::UnicodeProperty {
                negated: true,
                property: UnicodeProperty::WhiteSpace,
            }],
        }
    );
}

#[test]
fn unicode_property_escapes_reject_malformed_and_unknown() {
    for source in [
        r"\p",
        r"\P",
        r"\pX",
        r"\p{",
        r"\p{XID_Start",
        r"\p{}",
        r"\p{xid_start}",
        r"\p{UnknownProperty}",
        r"[\p{UnknownProperty}]",
        r"[\p{XID_Start}-z]",
        r"[a-\p{XID_Start}]",
        r"[\P{White_Space}-z]",
    ] {
        assert!(
            parse(source).is_err(),
            "expected parse error for malformed/unknown property escape {source:?}"
        );
    }
}

#[test]
fn start_of_input_anchor_parses_canonicalizes_and_distinguishes_names() {
    let input_anchored = parse(r"\Aa").unwrap();
    assert!(input_anchored.start_of_input);
    assert!(!input_anchored.start_line);
    assert!(!input_anchored.end_line);
    assert_eq!(input_anchored.body, RegexBody::Char('a'));
    assert_eq!(input_anchored.to_canonical_string(), r"\Aa");
    assert_eq!(input_anchored.to_string(), r"\Aa");
    assert_eq!(input_anchored.to_flex_name(), r"\Aa");
    // Flex has no `\A` anchor syntax (`\A` would match literal `'A'`), so `to_flex_string()` omits it.
    assert_eq!(input_anchored.to_flex_string(), "a");
    assert_eq!(parse(&input_anchored.to_canonical_string()).unwrap(), input_anchored);

    let input_and_end = parse(r"\A(a|b)$").unwrap();
    assert!(input_and_end.start_of_input);
    assert!(!input_and_end.start_line);
    assert!(input_and_end.end_line);
    assert_eq!(input_and_end.to_canonical_string(), r"\Aa|b$");
    assert_eq!(input_and_end.to_flex_name(), r"\Aa|b$");
    assert_eq!(parse(&input_and_end.to_canonical_string()).unwrap(), input_and_end);

    let pattern = input_and_end.to_flex_pattern().unwrap();
    assert!(pattern.start_of_input);
    assert!(!pattern.start_line);
    assert!(pattern.end_line);
    assert_eq!(pattern.body, "(?:a|b)");

    // `\Aa`, `^a`, and `a` (and their `$` variants) have distinct ASTs, canonical strings, and Flex names.
    let sources = [r"a", r"^a", r"\Aa", r"a$", r"^a$", r"\Aa$"];
    let parsed: Vec<_> = sources.iter().map(|s| parse(s).unwrap()).collect();
    let canonicals: std::collections::BTreeSet<_> =
        parsed.iter().map(|r| r.to_canonical_string()).collect();
    let flex_names: std::collections::BTreeSet<_> =
        parsed.iter().map(|r| r.to_flex_name()).collect();
    let asts: std::collections::BTreeSet<_> = parsed.iter().collect();
    assert_eq!(canonicals.len(), sources.len());
    assert_eq!(flex_names.len(), sources.len());
    assert_eq!(asts.len(), sources.len());

    // Real-world byte-0 patterns: shebang and UTF-8 BOM.
    let shebang = parse(r"\A#![^\n]*\n").unwrap();
    assert!(shebang.start_of_input);
    assert!(!shebang.start_line);
    assert_eq!(shebang.to_canonical_string(), r"\A#![^\n]*\n");
    assert_eq!(parse(&shebang.to_canonical_string()).unwrap(), shebang);

    let bom = parse("\\A\u{FEFF}").unwrap();
    assert!(bom.start_of_input);
    assert_eq!(bom.body, RegexBody::Char('\u{FEFF}'));
    assert_eq!(bom.to_canonical_string(), "\\A\u{FEFF}");
    assert_eq!(parse(&bom.to_canonical_string()).unwrap(), bom);

    // An escaped backslash followed by `A` is literal `\A`, not an anchor.
    let literal_backslash_a = parse(r"\\Aa").unwrap();
    assert!(!literal_backslash_a.start_of_input);
    assert!(!literal_backslash_a.start_line);
    assert_eq!(literal_backslash_a.to_canonical_string(), r"\\Aa");
    assert_eq!(
        literal_backslash_a.body,
        RegexBody::Concat(vec![
            RegexBody::Char('\\'),
            RegexBody::Char('A'),
            RegexBody::Char('a'),
        ])
    );
}

#[test]
fn start_of_input_anchor_rejects_invalid_combinations_and_placements() {
    for (source, expected_index, expected_substr) in [
        (r"\A", 0, "Cannot consist of only anchors"),
        (r"\A$", 0, "Cannot consist of only anchors"),
        (r"\A^", 2, "Cannot combine start-of-input anchor"),
        (r"\A^a", 2, "Cannot combine start-of-input anchor"),
        (r"\A^$", 2, "Cannot combine start-of-input anchor"),
        (r"^\A", 1, "Cannot combine start-of-line anchor"),
        (r"^\Aa", 1, "Cannot combine start-of-line anchor"),
        (r"^\A$", 1, "Cannot combine start-of-line anchor"),
        (r"\A\Aa", 2, "only valid at the start"),
        (r"a\Ab", 1, "only valid at the start"),
        (r"(\Aa)", 1, "only valid at the start"),
        (r"a|\Ab", 2, "only valid at the start"),
        (r"[\A]", 1, "cannot appear inside a character class"),
        (r"[a-\A]", 3, "cannot appear inside a character class"),
        (r"\A|b", 2, "Unexpected token '|'"),
    ] {
        let error = parse(source).unwrap_err();
        assert_eq!(error.index, expected_index, "{source}: {error}");
        assert!(
            error.message.contains(expected_substr),
            "{source}: expected {expected_substr:?} in {:?}",
            error.message
        );
    }
}
