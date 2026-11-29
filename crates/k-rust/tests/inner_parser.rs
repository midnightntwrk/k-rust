use k_rust::definition::{Associativity, Attributes, ProductionItem, Sentence};
use k_rust::inner::{
    Grammar, HaltReason, LITERAL_FIRST, LexingView, NoParseInput, NoParseNotes, ParseError,
    ShadowedToken,
};
use k_rust::k_rust_backend::{
    open_point::ParameterReading,
    registry_rows::{LITERAL_EQUAL_PREC_REGEX, LITERAL_OWN_PREC_BELOW_REGEX},
};
use k_rust::kast::{Label, Sort, Term};

macro_rules! assert_inner_parse_snapshot {
    ($grammar:expr, $sort:expr, $source:expr) => {{
        let source = indoc::indoc! { $source };
        let expected_sort = $sort;
        let parsed = $grammar.parse(&expected_sort, source);
        insta::with_settings!({
            description => format!("Input parsed as {expected_sort}:\n\n{source}"),
            omit_expression => true,
            prepend_module_to_snapshot => true,
        }, {
            insta::assert_debug_snapshot!(parsed);
        });
    }};
}

fn production(
    result: &str,
    items: Vec<ProductionItem>,
    label: Option<&str>,
    attributes: Attributes,
) -> Sentence {
    Sentence::Production {
        label: label.map(Label::new),
        parameters: vec![],
        sort: Sort::new(result),
        items,
        attributes,
    }
}

fn nonterminal(sort: &str) -> ProductionItem {
    ProductionItem::NonTerminal {
        sort: Sort::new(sort),
        name: None,
    }
}

fn precedence(value: &str) -> Attributes {
    let mut attributes = Attributes::default();
    attributes.insert("prec", serde_json::json!(value));
    attributes
}

/// The attributes of a token production that writes `prec(value)`: `prec` orders token
/// productions only, and is ignored on an ordinary one (`kk:t436-nontoken-prec`).
fn token_precedence(value: &str) -> Attributes {
    let mut attributes = precedence(value);
    attributes.insert("token", serde_json::json!(""));
    attributes
}

fn syntax_sort(sort: &str) -> Sentence {
    Sentence::SyntaxSort {
        parameters: vec![],
        sort: Sort::new(sort),
        attributes: Attributes::default(),
    }
}

#[test]
fn mint_literal_leading_zero_width_is_canonical_and_keeps_token_text() {
    let mint_eight = Sort::with_parameters("MInt", vec![Sort::new("8")]);
    let sentences = vec![
        Sentence::SyntaxSort {
            parameters: vec![],
            sort: mint_eight.clone(),
            attributes: Attributes::default(),
        },
        Sentence::Production {
            label: None,
            parameters: vec![],
            sort: mint_eight.clone(),
            items: vec![ProductionItem::regex("[0-9]+[pP][0-9]+")],
            attributes: Attributes::new(
                [
                    ("token".into(), serde_json::json!("")),
                    ("hook".into(), serde_json::json!("MINT.literal")),
                ]
                .into_iter()
                .collect(),
            ),
        },
    ];
    let grammar = Grammar::from_sentences(&sentences).unwrap();
    for text in ["0p08", "0P008", "0p8"] {
        #[cfg(feature = "z3-inference")]
        {
            let term = grammar.parse(&mint_eight, text).unwrap();
            assert_eq!(
                term.unannotated(),
                &Term::Token {
                    token: text.into(),
                    sort: mint_eight.clone(),
                }
            );
        }
        // Portable inference decides only monomorphic typings, and a literal's sort `MInt{8}`
        // carries a parameter, so every spelling reaches the same Z3 boundary; none is refused
        // earlier for its width spelling.
        #[cfg(not(feature = "z3-inference"))]
        assert!(
            matches!(
                grammar.parse(&mint_eight, text),
                Err(ParseError::Z3InferenceRequired {
                    ambiguity: false,
                    parametric_sorts: true,
                })
            ),
            "{text}"
        );
    }
}

#[test]
fn parses_recursive_grammars_tokens_subsorts_and_layout() {
    let mut token_attributes = Attributes::default();
    token_attributes.insert("token", serde_json::json!(""));
    let mut bracket_attributes = Attributes::default();
    bracket_attributes.insert("bracket", serde_json::json!(""));
    let sentences = vec![
        production(
            "Id",
            vec![ProductionItem::regex("[a-z]+")],
            None,
            token_attributes,
        ),
        production("Exp", vec![nonterminal("Id")], None, Attributes::default()),
        production(
            "Exp",
            vec![
                ProductionItem::Terminal("(".into()),
                nonterminal("Exp"),
                ProductionItem::Terminal(")".into()),
            ],
            None,
            bracket_attributes,
        ),
        production(
            "Exp",
            vec![
                nonterminal("Exp"),
                ProductionItem::Terminal("+".into()),
                nonterminal("Exp"),
            ],
            Some("plus"),
            Attributes::default(),
        ),
    ];
    let grammar = Grammar::from_sentences(&sentences).unwrap();

    assert_eq!(
        grammar
            .parse(&Sort::new("Exp"), " /* left */ (foo) + bar // tail")
            .unwrap(),
        Term::apply(
            "plus",
            vec![
                Term::Token {
                    token: "foo".into(),
                    sort: Sort::new("Id"),
                },
                Term::Token {
                    token: "bar".into(),
                    sort: Sort::new("Id"),
                },
            ],
        )
    );
}

fn layout_start_production() -> Sentence {
    production(
        "Start",
        vec![ProductionItem::Terminal("x".into())],
        Some("x"),
        Attributes::default(),
    )
}

fn custom_layout_grammar() -> Grammar {
    let start = layout_start_production();
    Grammar::from_sentences(&[
        start,
        Sentence::SyntaxLexical {
            name: "Gap".into(),
            regex: "[ _]".into(),
            attributes: Attributes::default(),
        },
        production(
            "#Layout",
            vec![ProductionItem::regex("{Gap}+")],
            None,
            Attributes::default(),
        ),
        production(
            "#Layout",
            vec![ProductionItem::regex("~+")],
            None,
            Attributes::default(),
        ),
    ])
    .unwrap()
}

fn disabled_layout_grammar() -> Grammar {
    Grammar::from_sentences(&[layout_start_production(), syntax_sort("#Layout")]).unwrap()
}

fn layout_token_competition_grammar(layout: &str, token: &str) -> Grammar {
    Grammar::from_sentences(&[
        production(
            "Start",
            vec![ProductionItem::Terminal(token.into())],
            Some("token"),
            Attributes::default(),
        ),
        production(
            "#Layout",
            vec![ProductionItem::regex(layout)],
            None,
            Attributes::default(),
        ),
    ])
    .unwrap()
}

fn no_parse_diagnostic_grammar() -> Grammar {
    Grammar::from_sentences(&[
        production(
            "Start",
            vec![
                ProductionItem::Terminal("ok".into()),
                ProductionItem::Terminal("done".into()),
            ],
            Some("start"),
            Attributes::default(),
        ),
        production(
            "Start",
            vec![
                ProductionItem::Terminal("λ".into()),
                ProductionItem::Terminal("done".into()),
            ],
            Some("lambdaStart"),
            Attributes::default(),
        ),
        production(
            "Other",
            vec![ProductionItem::Terminal("bad".into())],
            Some("bad"),
            Attributes::default(),
        ),
    ])
    .unwrap()
}

#[test]
fn no_parse_reports_the_unexpected_token_previous_token_and_absolute_span() {
    use k_rust::kast::TermSpan;
    use k_rust::provenance::SourceId;

    let error = no_parse_diagnostic_grammar()
        .parse_with_provenance(&Sort::new("Start"), "ok bad", SourceId(7), 100)
        .unwrap_err();
    assert_eq!(
        error,
        ParseError::NoParse {
            position: 3,
            expected: vec!["\"done\"".into()].into(),
            input: NoParseInput::Token {
                value: "bad".into(),
            },
            previous: Some("ok".into()),
            notes: None,
            span: Some(TermSpan {
                source: SourceId(7),
                start: 103,
                end: 106,
            }),
            work_limit: None,
        }
    );
    assert_eq!(
        error.to_string(),
        "Parse error: unexpected token 'bad' following token 'ok'."
    );
}

#[test]
fn no_parse_messages_omit_the_previous_clause_at_the_start_of_input() {
    let grammar = no_parse_diagnostic_grammar();
    let token = grammar
        .parse(&Sort::new("Start"), "bad")
        .expect_err("the registered Other token is invalid at Start");
    assert_eq!(token.to_string(), "Parse error: unexpected token 'bad'.");
    assert!(matches!(
        token,
        ParseError::NoParse {
            input: NoParseInput::Token { ref value },
            previous: None,
            span: None,
            ..
        } if value == "bad"
    ));

    let eof = grammar
        .parse(&Sort::new("Missing"), "")
        .expect_err("a missing start sort has no empty production");
    assert_eq!(eof.to_string(), "Parse error: unexpected end of file.");
    assert!(matches!(
        eof,
        ParseError::NoParse {
            input: NoParseInput::EndOfInput,
            previous: None,
            span: None,
            ..
        }
    ));
}

#[test]
fn no_parse_distinguishes_eof_unicode_offsets_and_unrecognized_input() {
    use k_rust::kast::TermSpan;
    use k_rust::provenance::SourceId;

    let grammar = no_parse_diagnostic_grammar();
    let cases = [
        (
            "ok",
            ParseError::NoParse {
                position: 2,
                expected: vec!["\"done\"".into()].into(),
                input: NoParseInput::EndOfInput,
                previous: Some("ok".into()),
                notes: None,
                span: Some(TermSpan {
                    source: SourceId(9),
                    start: 42,
                    end: 42,
                }),
                work_limit: None,
            },
            "Parse error: unexpected end of file following token 'ok'.",
        ),
        (
            "λ bad",
            ParseError::NoParse {
                position: 3,
                expected: vec!["\"done\"".into()].into(),
                input: NoParseInput::Token {
                    value: "bad".into(),
                },
                previous: Some("λ".into()),
                notes: None,
                span: Some(TermSpan {
                    source: SourceId(9),
                    start: 43,
                    end: 46,
                }),
                work_limit: None,
            },
            "Parse error: unexpected token 'bad' following token 'λ'.",
        ),
        (
            "ok ?! bad",
            ParseError::NoParse {
                position: 3,
                expected: vec!["\"done\"".into()].into(),
                input: NoParseInput::UnrecognizedInput { value: "?".into() },
                previous: Some("ok".into()),
                notes: None,
                span: Some(TermSpan {
                    source: SourceId(9),
                    start: 43,
                    end: 44,
                }),
                work_limit: None,
            },
            "Scanner error: unexpected character sequence '?'.",
        ),
        (
            "ok 😀! bad",
            ParseError::NoParse {
                position: 3,
                expected: vec!["\"done\"".into()].into(),
                input: NoParseInput::UnrecognizedInput {
                    value: "😀".into()
                },
                previous: Some("ok".into()),
                notes: None,
                span: Some(TermSpan {
                    source: SourceId(9),
                    start: 43,
                    end: 47,
                }),
                work_limit: None,
            },
            "Scanner error: unexpected character sequence '😀'.",
        ),
    ];
    for (input, expected, display) in cases {
        let error = grammar
            .parse_with_provenance(&Sort::new("Start"), input, SourceId(9), 40)
            .unwrap_err();
        assert_eq!(error, expected, "{input:?}");
        assert_eq!(error.to_string(), display, "{input:?}");
    }

    assert_eq!(
        grammar.parse(&Sort::new("Start"), "ok done").unwrap(),
        Term::apply("start", vec![])
    );
    assert_eq!(
        grammar.parse(&Sort::new("Start"), "λ done").unwrap(),
        Term::apply("lambdaStart", vec![])
    );
}

#[test]
fn no_parse_skips_layout_and_omits_unavailable_provenance() {
    let grammar = no_parse_diagnostic_grammar();
    assert_eq!(
        grammar.parse(&Sort::new("Start"), "ok   ").unwrap_err(),
        ParseError::NoParse {
            position: 5,
            expected: vec!["\"done\"".into()].into(),
            input: NoParseInput::EndOfInput,
            previous: Some("ok".into()),
            notes: None,
            span: None,
            work_limit: None,
        }
    );
    assert_eq!(
        grammar.parse(&Sort::new("Start"), "ok bad").unwrap_err(),
        ParseError::NoParse {
            position: 3,
            expected: vec!["\"done\"".into()].into(),
            input: NoParseInput::Token {
                value: "bad".into(),
            },
            previous: Some("ok".into()),
            notes: None,
            span: None,
            work_limit: None,
        }
    );

    let nullable = Grammar::from_sentences(&[
        production("Start", vec![], Some("empty"), Attributes::default()),
        production(
            "Other",
            vec![ProductionItem::Terminal("bad".into())],
            Some("bad"),
            Attributes::default(),
        ),
    ])
    .unwrap();
    assert_eq!(
        nullable.parse(&Sort::new("Start"), " bad").unwrap_err(),
        ParseError::NoParse {
            position: 1,
            expected: vec![].into(),
            input: NoParseInput::Token {
                value: "bad".into(),
            },
            previous: None,
            notes: None,
            span: None,
            work_limit: None,
        }
    );
}

#[test]
fn layout_token_competition_prefers_strictly_longer_token() {
    use k_rust::kast::TermSpan;
    use k_rust::provenance::SourceId;

    let grammar = layout_token_competition_grammar("a", "ab");
    let parsed = grammar
        .parse_with_provenance(&Sort::new("Start"), "ab", SourceId(7), 100)
        .unwrap();
    assert_eq!(parsed.unannotated(), &Term::apply("token", vec![]));
    assert_eq!(
        parsed.metadata().and_then(|metadata| metadata.span),
        Some(TermSpan {
            source: SourceId(7),
            start: 100,
            end: 102,
        })
    );
}

#[test]
fn layout_token_competition_prefers_equal_length_layout() {
    let grammar = layout_token_competition_grammar("ab", "ab");
    assert_eq!(
        grammar.parse(&Sort::new("Start"), "ab"),
        Err(ParseError::NoParse {
            position: 2,
            expected: vec!["\"ab\"".into()].into(),
            input: NoParseInput::EndOfInput,
            previous: None,
            notes: None,
            span: None,
            work_limit: None,
        })
    );
}

#[test]
fn layout_token_competition_prefers_strictly_longer_layout() {
    let grammar = layout_token_competition_grammar("ab", "a");
    assert_eq!(
        grammar.parse(&Sort::new("Start"), "ab"),
        Err(ParseError::NoParse {
            position: 2,
            expected: vec!["\"a\"".into()].into(),
            input: NoParseInput::EndOfInput,
            previous: None,
            notes: None,
            span: None,
            work_limit: None,
        })
    );
}

#[test]
fn layout_token_competition_preserves_consecutive_layout_and_eof() {
    let grammar = layout_token_competition_grammar("a", "x");
    assert_eq!(
        grammar.parse(&Sort::new("Start"), "aaxaa").unwrap(),
        Term::apply("token", vec![])
    );
}

#[test]
fn layout_token_competition_global_token_blocks_nullable_root() {
    let grammar = Grammar::from_sentences(&[
        production("Start", vec![], Some("empty"), Attributes::default()),
        production(
            "Other",
            vec![ProductionItem::Terminal("ab".into())],
            Some("other"),
            Attributes::default(),
        ),
        production(
            "#Layout",
            vec![ProductionItem::regex("[ab]")],
            None,
            Attributes::default(),
        ),
    ])
    .unwrap();
    for input in ["", "a", "aa"] {
        assert_eq!(
            grammar.parse(&Sort::new("Start"), input).unwrap(),
            Term::apply("empty", vec![])
        );
    }
    assert_eq!(
        grammar.parse(&Sort::new("Start"), "ab"),
        Err(ParseError::NoParse {
            position: 0,
            expected: vec![].into(),
            input: NoParseInput::Token { value: "ab".into() },
            previous: None,
            notes: None,
            span: None,
            work_limit: None,
        })
    );
}

#[test]
fn uses_default_layout_when_layout_is_undeclared() {
    let grammar = Grammar::from_sentences([&layout_start_production()]).unwrap();
    assert_inner_parse_snapshot!(grammar, Sort::new("Start"), " /* default */ x // tail");
}

#[test]
fn uses_module_defined_layout() {
    let grammar = custom_layout_grammar();
    assert_inner_parse_snapshot!(grammar, Sort::new("Start"), "~~ _ x~~~");
}

#[test]
fn module_defined_layout_rejects_default_comments() {
    let grammar = custom_layout_grammar();
    assert_inner_parse_snapshot!(grammar, Sort::new("Start"), "/* not custom */ x");
}

#[test]
fn production_free_layout_allows_adjacent_tokens() {
    let grammar = disabled_layout_grammar();
    assert_inner_parse_snapshot!(grammar, Sort::new("Start"), "x");
}

#[test]
fn production_free_layout_rejects_whitespace() {
    let grammar = disabled_layout_grammar();
    assert_inner_parse_snapshot!(grammar, Sort::new("Start"), " x");
}

#[test]
fn rejects_non_regex_layout_productions() {
    let start = production(
        "#Layout",
        vec![ProductionItem::Terminal(" ".into())],
        None,
        Attributes::default(),
    );
    assert_eq!(
        Grammar::from_sentences(&[syntax_sort("#Layout"), start]).unwrap_err(),
        ParseError::InvalidLayoutProduction
    );
}

#[test]
fn rejects_empty_matching_layout_regexes() {
    let sentences = [
        syntax_sort("#Layout"),
        production(
            "#Layout",
            vec![ProductionItem::regex("a*")],
            None,
            Attributes::default(),
        ),
    ];
    assert_eq!(
        Grammar::from_sentences(&sentences).unwrap_err(),
        ParseError::EmptyLayout
    );
}

#[test]
fn preserves_nullable_derivations() {
    let sentences = vec![
        production(
            "Start",
            vec![nonterminal("Empty"), ProductionItem::Terminal("x".into())],
            Some("start"),
            Attributes::default(),
        ),
        production(
            "Empty",
            vec![ProductionItem::Terminal(String::new())],
            Some("empty"),
            Attributes::default(),
        ),
    ];
    let grammar = Grammar::from_sentences(&sentences).unwrap();

    assert_eq!(
        grammar.parse(&Sort::new("Start"), "x").unwrap(),
        Term::apply("start", vec![Term::apply("empty", vec![])])
    );
}

#[test]
fn prediction_reuse_completes_early_and_late_nullable_callers() {
    let sentences = vec![
        production(
            "Start",
            vec![
                nonterminal("Empty"),
                ProductionItem::Terminal("early".into()),
            ],
            Some("early"),
            Attributes::default(),
        ),
        production(
            "Start",
            vec![
                nonterminal("Prefix"),
                nonterminal("Empty"),
                ProductionItem::Terminal("late".into()),
            ],
            Some("late"),
            Attributes::default(),
        ),
        production("Empty", vec![], Some("empty"), Attributes::default()),
        production(
            "Prefix",
            vec![nonterminal("Unit")],
            Some("prefix"),
            Attributes::default(),
        ),
        production("Unit", vec![], Some("unit"), Attributes::default()),
    ];
    let grammar = Grammar::from_sentences(&sentences).unwrap();
    // Empty finishes before Prefix creates the second caller waiting for Empty.
    assert_eq!(
        grammar.parse(&Sort::new("Start"), "late").unwrap(),
        Term::apply(
            "late",
            vec![
                Term::apply("prefix", vec![Term::apply("unit", vec![])]),
                Term::apply("empty", vec![])
            ]
        ),
    );
    assert_eq!(
        grammar.parse(&Sort::new("Start"), "early").unwrap(),
        Term::apply("early", vec![Term::apply("empty", vec![])]),
    );
}

#[test]
#[cfg(feature = "z3-inference")]
fn prediction_reuse_propagates_later_nullable_alternatives() {
    let sentences = vec![
        production(
            "Start",
            vec![nonterminal("Empty"), ProductionItem::Terminal("ok".into())],
            Some("start"),
            Attributes::default(),
        ),
        production("Empty", vec![], Some("early"), Attributes::default()),
        production(
            "Empty",
            vec![nonterminal("Unit")],
            Some("late"),
            Attributes::default(),
        ),
        production("Unit", vec![], Some("unit"), Attributes::default()),
    ];
    let grammar = Grammar::from_sentences(&sentences).unwrap();
    let ParseError::Ambiguous { alternatives, .. } =
        grammar.parse(&Sort::new("Start"), "ok").unwrap_err()
    else {
        panic!("both nullable derivations must survive");
    };
    assert_eq!(
        alternatives
            .into_iter()
            .map(|alternative| alternative.term)
            .collect::<Vec<_>>(),
        vec![
            Term::apply("early", vec![]).to_string(),
            Term::apply("late", vec![Term::apply("unit", vec![])]).to_string()
        ],
    );
}

#[test]
#[cfg(feature = "z3-inference")]
fn prediction_reuse_distinguishes_full_parameterized_sorts() {
    let mut sentences = Vec::new();
    for (parameter, suffix) in [("Int", "bad"), ("Bool", "ok")] {
        let sort = Sort::with_parameters("Box", vec![Sort::new(parameter)]);
        sentences.push(production(
            "Start",
            vec![
                ProductionItem::NonTerminal {
                    sort: sort.clone(),
                    name: None,
                },
                ProductionItem::Terminal(suffix.into()),
            ],
            Some(suffix),
            Attributes::default(),
        ));
        sentences.push(Sentence::Production {
            label: Some(Label::new(parameter)),
            parameters: vec![],
            sort,
            items: vec![ProductionItem::Terminal("x".into())],
            attributes: Attributes::default(),
        });
    }
    let grammar = Grammar::from_sentences(&sentences).unwrap();
    for (parameter, suffix) in [("Bool", "ok"), ("Int", "bad")] {
        assert_eq!(
            grammar
                .parse(&Sort::new("Start"), &format!("x {suffix}"))
                .unwrap(),
            Term::apply(suffix, vec![Term::apply(parameter, vec![])]),
        );
    }
}

#[test]
fn prediction_reuse_preserves_layout_positions_provenance_and_rejection() {
    use k_rust::definition::production_identity;
    use k_rust::kast::TermSpan;
    use k_rust::provenance::SourceId;

    let sentences = vec![
        production(
            "Start",
            vec![
                nonterminal("Empty"),
                ProductionItem::Terminal("x".into()),
                nonterminal("Empty"),
                ProductionItem::Terminal("x".into()),
                nonterminal("Empty"),
            ],
            Some("start"),
            Attributes::default(),
        ),
        production("Empty", vec![], Some("empty"), Attributes::default()),
    ];
    let grammar = Grammar::from_sentences(&sentences).unwrap();
    let input = " \tx \n x // tail";
    let source = SourceId(7);
    let offset = 100;
    let parsed = grammar
        .parse_with_provenance(&Sort::new("Start"), input, source, offset)
        .unwrap();
    let Term::Apply { arguments, .. } = parsed.unannotated() else {
        panic!("expected the start constructor");
    };
    assert_eq!(arguments.len(), 3);
    let empty_identity = production_identity(&sentences[1]).expect("empty is a production");
    // An empty node stands at the end of the token before it, or at the start of the input,
    // not past the layout after it.
    for (child, position) in arguments.iter().zip([
        0,
        input.find('x').unwrap() + 1,
        input.rfind('x').unwrap() + 1,
    ]) {
        let metadata = child.metadata().expect("nullable child retains metadata");
        assert_eq!(
            metadata.span,
            Some(TermSpan {
                source,
                start: offset + position,
                end: offset + position
            })
        );
        assert_eq!(metadata.production, Some(empty_identity));
    }
    assert_eq!(
        grammar.parse(&Sort::new("Start"), "x y"),
        Err(ParseError::NoParse {
            position: 2,
            expected: vec!["\"x\"".into(), "Empty".into()].into(),
            input: NoParseInput::UnrecognizedInput { value: "y".into() },
            previous: Some("x".into()),
            notes: None,
            span: None,
            work_limit: None,
        }),
    );
}

#[test]
fn reports_real_tree_ambiguity() {
    let sentences = vec![
        production(
            "Start",
            vec![ProductionItem::Terminal("x".into())],
            Some("first"),
            Attributes::default(),
        ),
        production(
            "Start",
            vec![ProductionItem::Terminal("x".into())],
            Some("second"),
            Attributes::default(),
        ),
    ];
    let grammar = Grammar::from_sentences(&sentences).unwrap();

    assert!(matches!(
        grammar.parse(&Sort::new("Start"), "x"),
        Err(ParseError::Ambiguous { alternatives, .. }) if alternatives.len() == 2
    ));
}

#[test]
fn expands_named_lexical_references() {
    let mut token_attributes = Attributes::default();
    token_attributes.insert("token", serde_json::json!(""));
    let sentences = vec![
        Sentence::SyntaxLexical {
            name: "Digit".into(),
            regex: "[0-9]".into(),
            attributes: Attributes::default(),
        },
        production(
            "Int",
            vec![ProductionItem::regex("{Digit}+")],
            None,
            token_attributes,
        ),
    ];
    let grammar = Grammar::from_sentences(&sentences).unwrap();

    assert_eq!(
        grammar.parse(&Sort::new("Int"), "123").unwrap(),
        Term::Token {
            token: "123".into(),
            sort: Sort::new("Int"),
        }
    );
}

fn lexical(name: &str, regex: &str) -> Sentence {
    Sentence::SyntaxLexical {
        name: name.into(),
        regex: regex.into(),
        attributes: Attributes::default(),
    }
}

/// A grammar whose only production is a `Tok` token matching `regex`, under `lexicals`.
fn token_grammar(lexicals: &[(&str, &str)], regex: &str) -> Result<Grammar, ParseError> {
    let mut token_attributes = Attributes::default();
    token_attributes.insert("token", serde_json::json!(""));
    let mut sentences = lexicals
        .iter()
        .map(|(name, regex)| lexical(name, regex))
        .collect::<Vec<_>>();
    sentences.push(production(
        "Tok",
        vec![ProductionItem::regex(regex)],
        None,
        token_attributes,
    ));
    Grammar::from_sentences(&sentences)
}

/// `parser.lower.regex`: a named reference inside a bounded repetition is inlined and keeps
/// its bounds, so the token language is exactly the bounded repetition of the named language.
#[test]
fn expands_named_lexical_references_under_bounded_repetitions() {
    let digit = [("Digit", "[0-9]")];
    for (regex, accepted, rejected) in [
        ("{Digit}{3}", &["123"][..], &["12", "1234", "a23"][..]),
        ("{Digit}{2,}", &["12", "1234567"][..], &["1", "1a"][..]),
        ("{Digit}{2,3}", &["12", "123"][..], &["1", "1234"][..]),
    ] {
        let grammar = token_grammar(&digit, regex).unwrap();
        for input in accepted {
            assert_eq!(
                grammar.parse(&Sort::new("Tok"), input).ok(),
                Some(Term::Token {
                    token: (*input).into(),
                    sort: Sort::new("Tok"),
                }),
                "{regex} should accept {input:?}"
            );
        }
        for input in rejected {
            assert!(
                grammar.parse(&Sort::new("Tok"), input).is_err(),
                "{regex} should reject {input:?}"
            );
        }
    }
}

/// `parser.lower.regex`: a name used twice along different paths is not a cycle; only a name
/// that reaches itself is, and the diagnostic spells the reference chain from the token.
#[test]
fn named_lexical_expansion_rejects_only_recursive_and_undefined_names() {
    let shared = [("D", "[0-9]"), ("Pair", "{D}{D}")];
    let grammar = token_grammar(&shared, "{Pair}-{D}{1,}").unwrap();
    assert!(grammar.parse(&Sort::new("Tok"), "12-345").is_ok());
    assert!(grammar.parse(&Sort::new("Tok"), "1-2").is_err());

    for (lexicals, regex, culprit, message) in [
        (
            &[("A", "x{B}"), ("B", "({A})?")][..],
            "{A}",
            "{A}",
            "recursive lexical reference: A -> B -> A",
        ),
        (
            &[("C", "{C}")][..],
            "y{C}{2,}",
            "{C}",
            "recursive lexical reference: C -> C",
        ),
        (
            &[("D", "[0-9]"), ("E", "{D}{2,3}{E}")][..],
            "{D}{E}",
            "{E}",
            "recursive lexical reference: E -> E",
        ),
        (
            &[("Ok", "z"), ("Outer", "{Ok}{1,}{Missing}")][..],
            "{Outer}",
            "{Missing}",
            "undefined lexical identifier \"Missing\"",
        ),
        (
            &[][..],
            "{Missing}{2}",
            "{Missing}",
            "undefined lexical identifier \"Missing\"",
        ),
    ] {
        assert_eq!(
            token_grammar(lexicals, regex).err(),
            Some(ParseError::InvalidRegex {
                regex: culprit.into(),
                message: message.into(),
            }),
            "{lexicals:?} with token {regex}"
        );
    }
}

#[test]
fn scanner_prefers_the_longer_terminal() {
    let grammar = Grammar::from_sentences(&[
        production(
            "Start",
            vec![
                ProductionItem::Terminal("=".into()),
                ProductionItem::Terminal("=".into()),
            ],
            Some("split"),
            Attributes::default(),
        ),
        production(
            "Start",
            vec![ProductionItem::Terminal("==".into())],
            Some("longTerminal"),
            Attributes::default(),
        ),
    ])
    .unwrap();
    assert_inner_parse_snapshot!(grammar, Sort::new("Start"), "==");
}

#[test]
fn scanner_prefers_a_literal_on_an_equal_length_match() {
    let grammar = Grammar::from_sentences(&[
        production(
            "Start",
            vec![ProductionItem::regex("[a-z]+")],
            Some("identifier"),
            Attributes::default(),
        ),
        production(
            "Start",
            vec![ProductionItem::Terminal("if".into())],
            Some("keyword"),
            Attributes::default(),
        ),
    ])
    .unwrap();
    assert_inner_parse_snapshot!(grammar, Sort::new("Start"), "if");
}

/// Two token productions of `Start`'s subsorts, `first` over the regex `first_regex` at
/// `prec(first_prec)` and `second` over `second_regex` at `prec(second_prec)`: `prec` orders
/// token productions only (`kk:t436-nontoken-prec`), and the token's sort names the winner.
fn two_regex_tokens(
    (first, first_regex, first_prec): (&str, &str, &str),
    (second, second_regex, second_prec): (&str, &str, &str),
) -> Grammar {
    Grammar::from_sentences(&[
        production(
            "Start",
            vec![nonterminal(first)],
            None,
            Attributes::default(),
        ),
        production(
            "Start",
            vec![nonterminal(second)],
            None,
            Attributes::default(),
        ),
        production(
            first,
            vec![ProductionItem::regex(first_regex)],
            None,
            token_precedence(first_prec),
        ),
        production(
            second,
            vec![ProductionItem::regex(second_regex)],
            None,
            token_precedence(second_prec),
        ),
    ])
    .unwrap()
}

#[test]
fn scanner_uses_precedence_to_break_equal_length_regex_ties() {
    let grammar = two_regex_tokens(("Word", "[a-z]+", "1"), ("Pair", "[a-z]{2}", "2"));
    assert_inner_parse_snapshot!(grammar, Sort::new("Start"), "ab");
}

#[test]
fn scanner_prefers_match_length_over_precedence() {
    let grammar = two_regex_tokens(
        ("HighPrecedence", "[a-z]{2}", "99"),
        ("Longer", "[a-z]{3}", "0"),
    );
    assert_inner_parse_snapshot!(grammar, Sort::new("Start"), "abc");
}

#[test]
fn a_no_parse_names_an_expected_lexeme_that_lost_the_text_of_a_token_by_precedence() {
    // `ab` is a `Name` where `use` is followed, but the scanner reads it with the `Keyword`
    // lexeme, which matches the same text at a higher precedence; the scanner does not ask
    // what the parse expects, so the error says which lexeme took the text.
    let token = |prec: &str| {
        let mut attributes = precedence(prec);
        attributes.insert("token", serde_json::json!(""));
        attributes
    };
    let grammar = Grammar::from_sentences(&[
        production(
            "Start",
            vec![ProductionItem::Terminal("use".into()), nonterminal("Name")],
            Some("use"),
            Attributes::default(),
        ),
        production(
            "Start",
            vec![nonterminal("Keyword")],
            None,
            Attributes::default(),
        ),
        production(
            "Name",
            vec![ProductionItem::regex("[a-z][a-z0-9]*")],
            None,
            token("0"),
        ),
        production(
            "Keyword",
            vec![ProductionItem::regex("[a-z]+")],
            None,
            token("1"),
        ),
    ])
    .unwrap();
    let error = grammar.parse(&Sort::new("Start"), "use ab").unwrap_err();
    let ParseError::NoParse {
        notes: ref shadowed,
        ..
    } = error
    else {
        panic!("expected no parse, got {error:?}")
    };
    assert_eq!(
        shadowed.as_deref(),
        Some(&NoParseNotes {
            previous: None,
            failing: Some(ShadowedToken {
                text: "ab".into(),
                scanned: r#"r"[a-z]+" (prec(1))"#.into(),
                scanned_sorts: vec![Sort::new("Keyword")],
                expected: r#"r"[a-z][a-z0-9]*" (prec(0))"#.into(),
                expected_sorts: vec![Sort::new("Name")],
                literal_sorts: vec![],
                label: None,
                in_phrase: false,
            }),
            program_text: None,
        })
    );
    // A program grammar has no `#token` literal to suggest.
    assert_eq!(
        error.to_string(),
        "Parse error: unexpected token 'ab' following token 'use'. The token 'ab' is read as \
         r\"[a-z]+\" (prec(1)) of sort Keyword, not as r\"[a-z][a-z0-9]*\" (prec(0)) of sort \
         Name, which the parse expects there and which matches the same text: the scanner reads \
         one token at each position, the longest match, then the one of highest precedence, \
         whatever the parse expects."
    );
    // A longer match is no shadowing: `ab1` is the one `Name` token it spells.
    assert!(grammar.parse(&Sort::new("Start"), "use ab1").is_ok());
}

/// A keyword whose production writes no `prec` is taken ahead of an equal-length regex of any
/// precedence (`kk:t432-literal-before-regex`, settled), and the parse error that names it as the
/// lexeme that took a text says so, rather than giving it a precedence no text wrote.
#[test]
fn a_no_parse_names_a_literal_without_prec_as_taken_ahead_of_every_regex() {
    let mut name_token = precedence("2");
    name_token.insert("token", serde_json::json!(""));
    let grammar = Grammar::from_sentences(&[
        production(
            "Start",
            vec![ProductionItem::Terminal("use".into()), nonterminal("Name")],
            Some("use"),
            Attributes::default(),
        ),
        production(
            "Start",
            vec![ProductionItem::Terminal("ab".into())],
            Some("ab"),
            Attributes::default(),
        ),
        production(
            "Name",
            vec![ProductionItem::regex("[a-z]+")],
            None,
            name_token,
        ),
    ])
    .unwrap();
    let message = grammar
        .parse(&Sort::new("Start"), "use ab")
        .unwrap_err()
        .to_string();
    assert!(
        message.contains(
            "The token 'ab' is read as \"ab\" (a literal without prec, which \
             kk:t432-literal-before-regex takes ahead of every equal-length regex), not as \
             r\"[a-z]+\" (prec(2)) of sort Name"
        ),
        "{message}"
    );
}

#[test]
fn scanner_uses_the_longest_regex_alternative() {
    let grammar = Grammar::from_sentences(&[production(
        "Start",
        vec![ProductionItem::regex("a|ab")],
        Some("longestAlternative"),
        Attributes::default(),
    )])
    .unwrap();
    assert_inner_parse_snapshot!(grammar, Sort::new("Start"), "ab");
}

/// Two token productions of one regex at two precedences are valid, each at its own precedence
/// (kk:t429-token-two-prec-int-syntax, settled, per-production; this grammar was refused as
/// "Inconsistent token precedence detected."): the higher precedence is tried first, so it takes
/// every text both match, and the other production yields no token, whatever the parse expects.
#[test]
fn a_regex_at_two_precedences_is_read_by_the_higher_one_only() {
    let sentences = vec![
        production(
            "First",
            vec![ProductionItem::regex("[a-z]+")],
            Some("first"),
            token_precedence("1"),
        ),
        production(
            "Second",
            vec![ProductionItem::regex("[a-z]+")],
            Some("second"),
            token_precedence("2"),
        ),
    ];

    let grammar = Grammar::from_sentences(&sentences).unwrap();
    assert!(grammar.parse(&Sort::new("Second"), "abc").is_ok());
    assert!(grammar.parse(&Sort::new("First"), "abc").is_err());
}

/// Regexes with one canonical form are one regex: at one precedence they share a lexeme, which
/// both productions accept, and at two precedences they are two lexemes, of which the higher
/// reads every text (kk:t429-token-two-prec-int-syntax).
#[test]
fn equivalent_k_regex_asts_share_a_scanner_lexeme() {
    let sentences = |second: &str| {
        vec![
            production(
                "First",
                vec![ProductionItem::regex("(a)b")],
                Some("first"),
                token_precedence("1"),
            ),
            production(
                "Second",
                vec![ProductionItem::regex("ab")],
                Some("second"),
                token_precedence(second),
            ),
        ]
    };

    let shared = Grammar::from_sentences(&sentences("1")).unwrap();
    assert!(shared.parse(&Sort::new("First"), "ab").is_ok());
    assert!(shared.parse(&Sort::new("Second"), "ab").is_ok());

    let ordered = Grammar::from_sentences(&sentences("2")).unwrap();
    assert!(ordered.parse(&Sort::new("First"), "ab").is_err());
    assert!(ordered.parse(&Sort::new("Second"), "ab").is_ok());
}

/// A literal that a keyword and a token production both write, whichever comes first: the
/// registry row `literal-keyword-and-token-production` (`kk:t431-literal-keyword-and-token`)
/// decides per-production-token (KCore's rel51), which tries the two tokens in the order of
/// their precedences, the token production's `prec` and the keyword's default zero (a `prec` on
/// an ordinary production is ignored, `kk:t436-nontoken-prec`, settled). With the token
/// production at `prec(-1)` the keyword is tried first, so `ab` is the keyword and the token
/// production yields no token: `ab` as a `Foo` is an ordinary failure to parse, naming no entry
/// and halting nowhere; at `prec(1)` the two answers swap. At `prec(0)` the two tokens share the
/// highest precedence, which the row does not order (the K user manual leaves the choice
/// arbitrary): a parse that meets `ab` stops there, with one headline in either order that names
/// the row, its ticket and the tied productions, refuses as taking no reading of the choice (not
/// as a default krust has yet to compute) and does not call the text invalid; each tied
/// production's site follows it, the keyword's marked `(no prec)`. One literal at one
/// precedence everywhere does not stop, nor do two keywords one of which writes an ignored
/// `prec`. Moved: at `prec(-1)` the parse stopped at `ab`, naming the row, its default not
/// computed (cause: per-production-token implemented).
#[test]
fn a_literal_a_keyword_and_a_token_production_write_lexes_as_the_higher_in_either_order() {
    let token = |prec: &str| {
        production(
            "Foo",
            vec![ProductionItem::Terminal("ab".into())],
            None,
            token_precedence(prec),
        )
    };
    let keyword = production(
        "Bar",
        vec![ProductionItem::Terminal("ab".into())],
        Some("defaulted"),
        Attributes::default(),
    );
    let ignored = production(
        "Baz",
        vec![ProductionItem::Terminal("ab".into())],
        Some("ignored"),
        precedence("-1"),
    );
    let in_either_order = |first: &Sentence| {
        [
            vec![first.clone(), keyword.clone()],
            vec![keyword.clone(), first.clone()],
        ]
        .map(|sentences| {
            Grammar::from_sentences(&sentences)
                .unwrap_or_else(|error| panic!("a literal given two precedences builds: {error}"))
        })
    };

    for (prec, keyword_first) in [("-1", true), ("1", false)] {
        for grammar in in_either_order(&token(prec)) {
            let (taken, refused) = if keyword_first {
                ("Bar", "Foo")
            } else {
                ("Foo", "Bar")
            };
            assert!(grammar.parse(&Sort::new(taken), "ab").is_ok(), "{prec}");
            let error = grammar.parse(&Sort::new(refused), "ab").unwrap_err();
            assert!(
                matches!(error, ParseError::NoParse { .. }),
                "{prec}: {error:?}"
            );
            assert!(!error.to_string().contains("kk:"), "{prec}: {error}");
        }
    }

    let headline = "stopped at the token \"ab\" (1:1), whose lexing \
                    literal-keyword-and-token-production (kk:t431-literal-keyword-and-token, \
                    default per-production-token, which rests on kk:t430-literal-two-prec; ticket \
                    krust-rel51-pending-literal-keyword-and-token-production) does not order: a \
                    keyword and a token production write the literal \"ab\" at the same highest \
                    precedence, 0, which places none of them first, and the K user manual leaves \
                    the choice between them arbitrary; krust takes no reading of the choice, and \
                    refuses rather than lex the token as one of them";
    let mut messages = Vec::new();
    for grammar in in_either_order(&token("0")) {
        for sort in ["Foo", "Bar"] {
            let error = grammar.parse(&Sort::new(sort), "ab").unwrap_err();
            let ParseError::LexingHalt(ref halt) = error else {
                panic!("expected a lexing halt, got {error:?}");
            };
            let HaltReason::TiedTokens {
                ref literal,
                precedence,
                ref declarations,
            } = halt.reason
            else {
                panic!("expected two tied tokens, got {halt:?}");
            };
            assert_eq!(literal, "\"ab\"");
            assert_eq!(halt.token, "ab");
            assert_eq!(precedence, 0);
            let mut written = declarations
                .iter()
                .map(|declaration| (declaration.token, declaration.precedence))
                .collect::<Vec<_>>();
            written.sort_unstable();
            assert_eq!(written, [(false, None), (true, Some(0))]);
            let message = error.to_string();
            let mut lines = message.lines();
            assert_eq!(lines.next(), Some(headline), "{message}");
            assert_eq!(lines.clone().count(), 2, "{message}");
            assert!(
                lines.any(|line| line.ends_with("[prec(0)] (\"ab\")")),
                "{message}"
            );
            assert!(message.contains("(no prec) (\"ab\")"), "{message}");
            assert!(!message.to_lowercase().contains("invalid"), "{message}");
            assert!(
                !message.to_lowercase().contains("inconsistent"),
                "{message}"
            );
            messages.push(message);
        }
    }
    assert!(messages.iter().all(|message| *message == messages[0]));

    let parses = |sentences: &[Sentence], sort: &str| {
        Grammar::from_sentences(sentences)
            .unwrap()
            .parse(&Sort::new(sort), "ab")
            .is_ok()
    };
    assert!(parses(&[token("-1"), token("-1")], "Foo"));
    assert!(parses(&[keyword.clone(), keyword.clone()], "Bar"));
    // The ordinary production's `prec(-1)` is ignored, so its keyword and the other one both
    // write no prec and share one precedence.
    assert!(parses(&[ignored, keyword], "Bar"));
}

/// The halt at a tie of `tied` tokens at `precedence` for the literal `ab`, whose headline names
/// `row`, from a parse of `ab` as `sort`.
fn assert_tied_at_ab(grammar: &Grammar, sort: &str, precedence: i32, tied: usize, row: &str) {
    let error = grammar.parse(&Sort::new(sort), "ab").unwrap_err();
    let ParseError::LexingHalt(ref halt) = error else {
        panic!("{sort}: expected a lexing halt, got {error:?}");
    };
    assert!(
        matches!(
            halt.reason,
            HaltReason::TiedTokens { precedence: at, ref declarations, .. }
                if at == precedence && declarations.len() == tied
        ),
        "{sort}: {halt:?}"
    );
    let message = error.to_string();
    assert!(
        message.starts_with(&format!(
            "stopped at the token \"ab\" (1:1), whose lexing {row}"
        )),
        "{sort}: {message}"
    );
    assert!(
        message.contains(&format!(
            "write the literal \"ab\" at the same highest precedence, {precedence}, which places \
             none of them first"
        )),
        "{sort}: {message}"
    );
}

/// Two token productions of different sorts that write one literal at the same `prec(2)`, and
/// no production that gives it another precedence: the literal has one precedence, and both
/// productions take the token. The K user manual's lexer gives one of the two, chosen
/// arbitrarily, and neither `literal-two-token-productions` (`kk:t430-literal-two-prec`) nor
/// `literal-keyword-and-token-production` (`kk:t431-literal-keyword-and-token`) orders tokens of
/// one precedence. A parse that succeeds read the token as one of them, which may be the choice
/// the lexer does not make, so it stops with the halt at a tie (`HaltReason::TiedTokens`) naming
/// the row of the pairing. A parse that finds both readings reports the ambiguity, and one that
/// fails with both fails under each choice; both stand. So too for a keyword beside a token
/// production without `prec`, both at the default zero. Beside a third production at `prec(1)`
/// the two share the highest precedence, and the parse stops at the literal whatever it
/// expects. Moved: `ab` parsed as a `Bar` and as a `Baz` (cause: a8's ruling on the one-precedence
/// double take, a silent pick made a refusal).
#[test]
fn a_tie_at_a_literals_only_precedence_refuses_a_parse_that_reads_one_and_one_below_it_stops() {
    let token = |sort: &str, prec: &str| {
        production(
            sort,
            vec![ProductionItem::Terminal("ab".into())],
            None,
            token_precedence(prec),
        )
    };
    let subsort = |result: &str, sort: &str| {
        production(result, vec![nonterminal(sort)], None, Attributes::default())
    };
    let other = production(
        "Qux",
        vec![ProductionItem::Terminal("q".into())],
        Some("q"),
        Attributes::default(),
    );
    let two_tokens = "literal-two-token-productions (kk:t430-literal-two-prec, default \
                      per-production; ticket krust-rel51-pending-literal-two-token-productions) \
                      does not order: two token productions of different sorts";
    let keyword_and_token = "literal-keyword-and-token-production \
                             (kk:t431-literal-keyword-and-token, default per-production-token, \
                             which rests on kk:t430-literal-two-prec; ticket \
                             krust-rel51-pending-literal-keyword-and-token-production) does not \
                             order: a keyword and a token production";
    let mut plain = Attributes::default();
    plain.insert("token", serde_json::json!(""));
    let keyword = production(
        "Bar",
        vec![ProductionItem::Terminal("ab".into())],
        Some("kw"),
        Attributes::default(),
    );
    let unprecedented = production(
        "Baz",
        vec![ProductionItem::Terminal("ab".into())],
        None,
        plain,
    );
    for (tied, row) in [
        ([token("Bar", "2"), token("Baz", "2")], two_tokens),
        ([keyword, unprecedented], keyword_and_token),
    ] {
        let precedence = if row == two_tokens { 2 } else { 0 };
        let mut sentences = tied.to_vec();
        sentences.extend([subsort("Pgm", "Bar"), subsort("Pgm", "Baz"), other.clone()]);
        let grammar = Grammar::from_sentences(&sentences).unwrap();
        for sort in ["Bar", "Baz"] {
            assert_tied_at_ab(&grammar, sort, precedence, 2, row);
        }
        assert!(
            matches!(
                grammar.parse(&Sort::new("Pgm"), "ab"),
                Err(ParseError::Ambiguous { ref alternatives, .. }) if alternatives.len() == 2
            ),
            "{row}"
        );
        assert!(
            matches!(
                grammar.parse(&Sort::new("Qux"), "ab"),
                Err(ParseError::NoParse { .. })
            ),
            "{row}"
        );
        assert!(grammar.parse(&Sort::new("Qux"), "q").is_ok(), "{row}");
    }
    let tied = [token("Bar", "2"), token("Baz", "2")];

    let below = [token("Foo", "1"), tied[0].clone(), tied[1].clone()];
    let error = Grammar::from_sentences(&below)
        .unwrap()
        .parse(&Sort::new("Bar"), "ab")
        .unwrap_err();
    let ParseError::LexingHalt(ref halt) = error else {
        panic!("expected a lexing halt, got {error:?}");
    };
    assert!(
        matches!(
            halt.reason,
            HaltReason::TiedTokens { precedence: 2, ref declarations, .. }
                if declarations.len() == 2 && declarations.iter().all(|declaration| declaration.token)
        ),
        "{halt:?}"
    );
    assert!(
        error.to_string().contains(
            "literal-two-token-productions (kk:t430-literal-two-prec, default per-production; \
             ticket krust-rel51-pending-literal-two-token-productions) does not order: two token \
             productions of different sorts write the literal \"ab\" at the same highest \
             precedence, 2"
        ),
        "{error}"
    );
}

/// The program parser of `MAIN` in `source`, or the error that stops its grammar.
fn main_program_parser(
    source: &str,
) -> Result<k_rust::inner::ProgramParser, k_rust::inner::ProgramError> {
    let parsed = k_rust::outer::parse("main.k", source).expect("the definition parses");
    let definition = k_rust::outer::lower(&parsed, "MAIN").expect("the definition lowers");
    let resolved =
        k_rust::definition::ResolvedDefinition::resolve(&definition).expect("it resolves");
    k_rust::inner::ProgramParser::from_resolved(&resolved, "MAIN")
}

/// `MAIN` with the literal token `Kw ::= "abc" [literal]` and the regex token
/// `Name ::= r"regex" [regex_attributes]`, the regex's production written first when
/// `regex_first`, and a program sort `Pgm ::= kw(Kw) | name(Name)` that observes how `abc` lexes.
fn literal_beside_regex(
    literal: &str,
    regex: &str,
    regex_attributes: &str,
    regex_first: bool,
) -> String {
    let literal = format!("  syntax Kw ::= \"abc\" [{literal}]\n");
    let regex = format!("  syntax Name ::= r\"{regex}\" [{regex_attributes}]\n");
    let (first, second) = if regex_first {
        (regex, literal)
    } else {
        (literal, regex)
    };
    format!("module MAIN\n{first}{second}  syntax Pgm ::= kw(Kw) | name(Name)\nendmodule\n")
}

/// A literal token production that writes `prec(2)` beside a regex that matches it at its whole
/// length, whichever is registered first: level with it at `prec(2)` the registry row
/// `literal-equal-prec-regex` (`kk:t434-literal-equal-prec-regex`), and above it at `prec(3)`
/// the row `literal-own-prec-below-regex` (`kk:t433-literal-own-prec-before-regex`), decide
/// literal-first (KCore's rel51), so `abc` is the literal's token. `kw(abc)` parses and
/// `name(abc)` is an ordinary failure to parse, naming no entry and halting nowhere, and both
/// record the reading of the row whose case the token stands in, on which each answer rests
/// (under prec-order the lexer may give `Name`'s token, and the answers swap); `name(cab)`, a
/// `Name` under every reading, records none. The contrast is the regex one precedence below the
/// literal, where every reading gives the literal: the same answers, recording nothing. Moved:
/// beside the regex at `prec(3)` the parse stopped at `abc`, naming
/// `literal-own-prec-below-regex`, its default not computed (cause: literal-first
/// implemented).
#[test]
fn a_program_parse_takes_a_literal_level_with_or_below_a_regex_by_literal_first_and_records_it() {
    let literal_first = |parameter| ParameterReading {
        parameter,
        reading: LITERAL_FIRST,
    };
    let pgm = Sort::new("Pgm");
    for (regex_prec, readings) in [
        (2, vec![literal_first(LITERAL_EQUAL_PREC_REGEX)]),
        (3, vec![literal_first(LITERAL_OWN_PREC_BELOW_REGEX)]),
        (1, Vec::new()),
    ] {
        for regex_first in [false, true] {
            let source = literal_beside_regex(
                "token, prec(2)",
                "[a-c]+",
                &format!("token, prec({regex_prec})"),
                regex_first,
            );
            let parser =
                main_program_parser(&source).unwrap_or_else(|error| panic!("{source}: {error}"));
            let parsed = parser
                .parse(&pgm, "kw(abc)")
                .unwrap_or_else(|error| panic!("{source}: {error}"));
            assert_eq!(parsed.readings(), readings, "{source}");
            let error = parser.parse(&pgm, "name(abc)").unwrap_err();
            assert!(
                matches!(*error.error, ParseError::NoParse { .. }),
                "{source}: {error:?}"
            );
            assert_eq!(error.readings, readings, "{source}");
            let shown = error.to_string();
            assert!(shown.starts_with("could not parse program"), "{shown}");
            assert!(!shown.contains("kk:"), "{shown}");
            let parsed = parser
                .parse(&pgm, "name(cab)")
                .unwrap_or_else(|error| panic!("{source}: {error}"));
            assert_eq!(parsed.readings(), [], "{source}");
        }
    }
}

/// A literal token production below `prec(0)` meets the layout, a token production of
/// `#Layout` at the default zero: a program whose layout regex spells the literal at the same
/// length stops there (`kk:t433-literal-own-prec-before-regex`), where the scanner would have
/// given the text to the layout.
#[test]
fn stops_a_program_parse_at_a_literal_token_below_zero_spelled_by_the_layout() {
    let source = "module MAIN\n  syntax #Layout ::= r\"[ ]+\"\n  syntax Kw ::= \"  \" [token, \
                  prec(-1)]\n  syntax Pgm ::= kw(Kw) | \"x\"\nendmodule\n";
    let parser = main_program_parser(source).unwrap_or_else(|error| panic!("{error}"));
    let pgm = Sort::new("Pgm");
    assert!(parser.parse(&pgm, "x").is_ok());
    let error = parser.parse(&pgm, "x  ").unwrap_err();
    let ParseError::LexingHalt(ref halt) = *error.error else {
        panic!("expected a lexing halt, got {error:?}");
    };
    assert_eq!(halt.token, "  ");
    let HaltReason::BesideRegex {
        view,
        ref literal_declaration,
        ref regex_declaration,
        ..
    } = halt.reason
    else {
        panic!("expected a literal beside a layout regex, got {halt:?}");
    };
    assert_eq!(view, LexingView::Program);
    assert_eq!(literal_declaration.precedence, Some(-1));
    assert!(literal_declaration.token);
    assert_eq!(regex_declaration.precedence, None);
    // literal-first is decided here, but the scanner gives the layout the text, so the halt
    // names the row, its default and its ticket, and refuses as not computing it there.
    let message = halt.to_string();
    let mut lines = message.lines();
    assert_eq!(
        lines.next(),
        Some(
            "stopped at the token \"  \" (1:2), whose lexing may depend on \
             literal-own-prec-below-regex (kk:t433-literal-own-prec-before-regex, default \
             literal-first; ticket krust-rel51-pending-literal-own-prec-below-regex): a literal \
             token production writes it at prec(-1), and the regex r\"[ ]+\" at precedence 0 (its \
             production writes no prec), a higher precedence, matches it at its whole length; \
             krust does not compute the default yet, and refuses rather than lex the token \
             another way"
        ),
        "{message}"
    );
    assert!(
        lines
            .next()
            .is_some_and(|line| line.starts_with("main.k:") && line.ends_with("(\"  \")")),
        "{message}"
    );
    assert!(
        lines
            .next()
            .is_some_and(|line| line.ends_with("(r\"[ ]+\")")),
        "{message}"
    );
    assert!(!message.to_lowercase().contains("invalid"), "{message}");
    // The program parse error names the halt, not a failure to parse.
    let shown = error.to_string();
    assert!(shown.starts_with("program as Pgm"), "{shown}");
}

/// A literal token production at `prec(0)` level with the layout, a token production of
/// `#Layout` at the default zero whose regex spells the literal at the same length: the
/// registry row `literal-equal-prec-regex` (`kk:t434-literal-equal-prec-regex`, whose view
/// counts the layout's regexes) decides literal-first, so `  ` is the literal's token, not
/// layout. `kw(  )` parses and `x  ` is an ordinary failure to parse, both recording the
/// reading; `x` alone records none. Moved: the parse of `x  ` stopped at `  `, citing
/// `kk:t434-literal-equal-prec-regex` as unsettled (cause: a8's ruling that the layout stop at
/// `prec(0)` is the decided row).
#[test]
fn a_literal_token_at_zero_spelled_by_the_layout_lexes_as_the_literal_and_records_it() {
    let source = "module MAIN\n  syntax #Layout ::= r\"[ ]+\"\n  syntax Kw ::= \"  \" [token, \
                  prec(0)]\n  syntax Pgm ::= kw(Kw) | \"x\"\nendmodule\n";
    let pgm = Sort::new("Pgm");
    let readings = [ParameterReading {
        parameter: LITERAL_EQUAL_PREC_REGEX,
        reading: LITERAL_FIRST,
    }];
    let parser = main_program_parser(source).unwrap_or_else(|error| panic!("{error}"));
    let parsed = parser
        .parse(&pgm, "kw(  )")
        .unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(parsed.readings(), readings);
    assert_eq!(parser.parse(&pgm, "x").unwrap().readings(), []);
    let error = parser.parse(&pgm, "x  ").unwrap_err();
    assert!(
        matches!(*error.error, ParseError::NoParse { .. }),
        "{error:?}"
    );
    assert_eq!(error.readings, readings);
}

/// The one-precedence double take in a program: the keyword `Pgm ::= "ab"` beside
/// `Foo ::= "ab" [token]`, both at the default zero, both take `ab`. `ab` and `f(ab)` each parse
/// only by reading `ab` as one of the two, which the K user manual's lexer chooses arbitrarily,
/// so each stops with the halt at a tie naming `literal-keyword-and-token-production`. Moved:
/// both parsed, `ab` the keyword and then a `Foo` (cause: a8's ruling on the one-precedence
/// double take).
#[test]
fn a_program_parse_that_reads_a_one_precedence_tie_as_one_token_stops() {
    let source = "module MAIN\n  syntax Foo ::= \"ab\" [token]\n  syntax Pgm ::= \"ab\" | \
                  f(Foo)\nendmodule\n";
    let parser = main_program_parser(source).unwrap_or_else(|error| panic!("{error}"));
    let pgm = Sort::new("Pgm");
    for program in ["ab", "f(ab)"] {
        let error = parser.parse(&pgm, program).unwrap_err();
        let ParseError::LexingHalt(ref halt) = *error.error else {
            panic!("{program}: expected a lexing halt, got {error:?}");
        };
        assert!(
            matches!(
                halt.reason,
                HaltReason::TiedTokens { precedence: 0, ref declarations, .. }
                    if declarations.len() == 2
            ),
            "{program}: {halt:?}"
        );
        assert!(
            halt.to_string()
                .contains("whose lexing literal-keyword-and-token-production"),
            "{program}: {halt}"
        );
        assert_eq!(error.readings, [], "{program}");
    }
}

/// Where both readings of `kk:t433-literal-own-prec-before-regex` agree, or the point does not
/// arise, the program grammar builds and lexes `abc` as the literal: a literal token with its own
/// precedence and no regex beside it, a regex at a strictly lower precedence (in either order), a
/// regex that matches only longer texts, and a literal token without `prec` beside a regex of a
/// higher one (`kk:t432-literal-before-regex`, settled). A keyword of an ordinary production that
/// writes `prec` is not a literal token production, and the check does not stop at it: the
/// `prec` is ignored (`kk:t436-nontoken-prec`, settled), so the keyword is a literal without
/// `prec` and is taken ahead of the regex, which does not read `abc`.
#[test]
fn a_program_grammar_builds_where_a_literal_token_with_its_own_prec_meets_no_higher_regex() {
    let no_regex = "module MAIN\n  syntax Kw ::= \"abc\" [token, prec(1)]\n  syntax Pgm ::= kw(Kw)\nendmodule\n";
    for (source, name_refused) in [
        (no_regex.to_owned(), false),
        (
            literal_beside_regex("token, prec(2)", "[a-c]+", "token, prec(1)", false),
            true,
        ),
        (
            literal_beside_regex("token, prec(2)", "[a-c]+", "token, prec(1)", true),
            true,
        ),
        (
            literal_beside_regex("token, prec(1)", "abc[a-c]+", "token, prec(2)", false),
            true,
        ),
        (
            literal_beside_regex("token", "[a-c]+", "token, prec(2)", false),
            true,
        ),
    ] {
        let parser =
            main_program_parser(&source).unwrap_or_else(|error| panic!("{source}: {error}"));
        let pgm = Sort::new("Pgm");
        assert!(parser.parse(&pgm, "kw(abc)").is_ok(), "{source}");
        if name_refused {
            assert!(parser.parse(&pgm, "name(abc)").is_err(), "{source}");
        }
    }

    let keyword = "module MAIN\n  syntax Name ::= r\"[a-c]+\" [token, prec(2)]\n  syntax Pgm ::= \
                   \"abc\" \"!\" [prec(1)] | name(Name)\nendmodule\n";
    let parser = main_program_parser(keyword).unwrap_or_else(|error| panic!("{error}"));
    assert!(parser.parse(&Sort::new("Pgm"), "abc !").is_ok());
    assert!(parser.parse(&Sort::new("Pgm"), "name(abc)").is_err());
    assert!(parser.parse(&Sort::new("Pgm"), "name(cab)").is_ok());
}

/// The record productions krust adds for a prefix production are written over its terminals and
/// declare no precedence of their own, so they share the lexemes of the source production's
/// literals. A prefix production is an ordinary production, whose `prec(1)` is ignored
/// (`kk:t436-nontoken-prec`), so its literals and the record form's are all literals without
/// `prec`, and the grammar builds and parses.
#[test]
fn record_productions_share_the_precedence_of_their_source_literals() {
    let sentences = [
        production(
            "Exp",
            vec![
                ProductionItem::Terminal("foo".into()),
                ProductionItem::Terminal("(".into()),
                nonterminal("Num"),
                ProductionItem::Terminal(")".into()),
            ],
            Some("foo"),
            precedence("1"),
        ),
        production(
            "Num",
            vec![ProductionItem::Terminal("1".into())],
            Some("one"),
            precedence("1"),
        ),
    ];
    let grammar = Grammar::from_sentences(&sentences)
        .expect("a prefix production with a prec builds, its record form sharing its lexemes");
    assert!(grammar.parse(&Sort::new("Exp"), "foo(1)").is_ok());
}

#[test]
fn reports_productive_unary_cycles_without_a_derivation_limit() {
    let sentences = vec![
        production(
            "Start",
            vec![ProductionItem::Terminal("x".into())],
            Some("base"),
            Attributes::default(),
        ),
        production(
            "Start",
            vec![nonterminal("Start")],
            Some("wrap"),
            Attributes::default(),
        ),
    ];
    let grammar = Grammar::from_sentences(&sentences).unwrap();

    let error = grammar
        .parse(&Sort::new("Start"), "x")
        .expect_err("a productive unary cycle has an infinite parse forest");

    let ParseError::CyclicDerivation(cycle) = error else {
        panic!("expected a cyclic derivation");
    };
    assert_eq!(cycle.sort, Sort::new("Start"));
    assert_eq!(cycle.text, "x");
    assert_eq!(cycle.empty, Vec::<String>::new());
    assert_eq!(cycle.productions.len(), 1);
    assert!(cycle.productions[0].contains("syntax Start ::= Start"));
    assert_eq!(cycle.span.unwrap().start, 0);
    assert_eq!(cycle.span.unwrap().end, 1);
}

#[test]
fn rejects_non_associative_nesting() {
    let mut token_attributes = Attributes::default();
    token_attributes.insert("token", serde_json::json!(""));
    let sentences = vec![
        production(
            "Id",
            vec![ProductionItem::regex("[a-z]")],
            None,
            token_attributes,
        ),
        production("Exp", vec![nonterminal("Id")], None, Attributes::default()),
        production(
            "Exp",
            vec![
                nonterminal("Exp"),
                ProductionItem::Terminal("<".into()),
                nonterminal("Exp"),
            ],
            Some("lessThan"),
            Attributes::default(),
        ),
        Sentence::SyntaxAssociativity {
            associativity: Associativity::NonAssoc,
            tags: vec!["lessThan".into()],
            attributes: Attributes::default(),
        },
    ];
    let grammar = Grammar::from_sentences(&sentences).unwrap();

    assert_inner_parse_snapshot!(grammar, Sort::new("Exp"), "a < b < c");
}

#[test]
fn a_violation_is_reported_only_for_a_derivation_of_the_whole_input() {
    // `a => b` completes before `c`, and recognition tries it as the left operand of another
    // `=>`, which right associativity rules out. No `=>` follows, so that derivation fails anyway
    // and the input fails at `c`, which nothing can follow `b` with.
    let mut token_attributes = Attributes::default();
    token_attributes.insert("token", serde_json::json!(""));
    let sentences = vec![
        production(
            "Exp",
            vec![ProductionItem::regex("[a-z]")],
            None,
            token_attributes,
        ),
        production(
            "Exp",
            vec![
                nonterminal("Exp"),
                ProductionItem::Terminal("=>".into()),
                nonterminal("Exp"),
            ],
            Some("rw"),
            Attributes::default(),
        ),
        production(
            "Exp",
            vec![
                nonterminal("Exp"),
                ProductionItem::Terminal("<".into()),
                nonterminal("Exp"),
            ],
            Some("lessThan"),
            Attributes::default(),
        ),
        Sentence::SyntaxAssociativity {
            associativity: Associativity::Right,
            tags: vec!["rw".into()],
            attributes: Attributes::default(),
        },
        Sentence::SyntaxAssociativity {
            associativity: Associativity::NonAssoc,
            tags: vec!["lessThan".into()],
            attributes: Attributes::default(),
        },
    ];
    let grammar = Grammar::from_sentences(&sentences).unwrap();

    let error = grammar.parse(&Sort::new("Exp"), "a => b c").unwrap_err();
    assert_eq!(
        error.to_string(),
        "Parse error: unexpected token 'c' following token 'b'.",
        "{error:?}"
    );

    // Every derivation of `a < b < c` nests `<` in `<`, which is the reason it fails.
    let error = grammar.parse(&Sort::new("Exp"), "a < b < c").unwrap_err();
    assert!(
        matches!(&error, ParseError::Associativity { parent, child, .. }
            if parent == "lessThan" && child == "lessThan"),
        "{error:?}"
    );
}

#[test]
fn apply_priority_checks_only_selected_arguments() {
    let mut token_attributes = Attributes::default();
    token_attributes.insert("token", serde_json::json!(""));
    let mut apply_priority = Attributes::default();
    apply_priority.insert("applyPriority", serde_json::json!("2"));
    let sentences = vec![
        production(
            "Exp",
            vec![ProductionItem::regex("[a-z]")],
            None,
            token_attributes,
        ),
        production(
            "Exp",
            vec![
                nonterminal("Exp"),
                ProductionItem::Terminal("+".into()),
                nonterminal("Exp"),
            ],
            Some("plus"),
            Attributes::default(),
        ),
        production(
            "Exp",
            vec![
                ProductionItem::Terminal("f(".into()),
                nonterminal("Exp"),
                ProductionItem::Terminal(",".into()),
                nonterminal("Exp"),
                ProductionItem::Terminal(",".into()),
                nonterminal("Exp"),
                ProductionItem::Terminal(")".into()),
            ],
            Some("f"),
            apply_priority,
        ),
        Sentence::SyntaxPriority {
            priorities: vec![vec!["f".into()], vec!["plus".into()]],
            attributes: Attributes::default(),
        },
    ];
    let grammar = Grammar::from_sentences(&sentences).unwrap();

    assert!(
        grammar
            .parse(&Sort::new("Exp"), "f(a + b, c, a + b)")
            .is_ok()
    );
    assert_inner_parse_snapshot!(grammar, Sort::new("Exp"), "f(a, b + c, a)");
}

#[test]
fn filters_associativity_before_the_forest_limit() {
    let mut token_attributes = Attributes::default();
    token_attributes.insert("token", serde_json::json!(""));
    let sentences = vec![
        production(
            "Exp",
            vec![ProductionItem::regex("[a-z]")],
            None,
            token_attributes,
        ),
        production(
            "Exp",
            vec![
                nonterminal("Exp"),
                ProductionItem::Terminal("+".into()),
                nonterminal("Exp"),
            ],
            Some("plus"),
            Attributes::default(),
        ),
        Sentence::SyntaxAssociativity {
            associativity: Associativity::Left,
            tags: vec!["plus".into()],
            attributes: Attributes::default(),
        },
    ];
    let grammar = Grammar::from_sentences(&sentences).unwrap();

    assert!(
        grammar
            .parse(
                &Sort::new("Exp"),
                "a + b + c + d + e + f + g + h + i + j + k + l",
            )
            .is_ok()
    );
}
