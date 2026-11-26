use k_rust::kast::parser;

#[test]
fn rejects_leading_zero_numeral_sorts_in_kast_text() {
    for source in ["08", "MInt{08}", "MInt{MInt{08}}"] {
        let error = parser::parse_sort(source).unwrap_err();
        assert_eq!(
            error.message, "numeral sort 08 is written with a leading zero; a width is spelled 8",
            "{source}"
        );
    }
    for source in ["MInt{8}", "0", "MInt{0}"] {
        assert_eq!(parser::parse_sort(source).unwrap().to_string(), source);
    }
}

#[test]
fn frontend_textual_kast_fixture_round_trips() {
    let source = include_str!("fixtures/kast/kast-data.kast");
    let term = parser::parse_term(source).unwrap();
    let printed = term.to_string();
    assert_eq!(parser::parse_term(&printed).unwrap(), term);
}

#[test]
fn accepts_legacy_spellings_and_double_commas() {
    let modern = parser::parse_term("foo(.KList) ~> .K").unwrap();
    let legacy = parser::parse_term("foo(.::KList) ~> .::K").unwrap();
    assert_eq!(modern, legacy);

    let term = parser::parse_term("foo(X,,Y)").unwrap();
    assert_eq!(term.to_string(), "foo(X,Y)");
}

/// The reader descends once per level of the term or sort it reads, and accepts any depth: a
/// chain of 100,000 applications, a chain of 100,000 rewrites (right-nested, as `=>` reads), and
/// a sort with 100,000 nested parameters are read on a thread of 256 KiB of stack.
#[test]
fn terms_and_sorts_of_any_depth_are_read_on_a_small_stack() {
    const DEPTH: usize = 100_000;
    let applications = format!("{}z(.KList){}", "s(".repeat(DEPTH), ")".repeat(DEPTH));
    let rewrites = format!("{}z(.KList)", "z(.KList) => ".repeat(DEPTH));
    let sort = format!("{}Nat{}", "Box{".repeat(DEPTH), "}".repeat(DEPTH));
    std::thread::Builder::new()
        .stack_size(256 << 10)
        .spawn(move || {
            let mut term = &parser::parse_term(&applications).unwrap();
            let mut depth = 0;
            while let k_rust::kast::Term::Apply { arguments, .. } = term
                && let [argument] = arguments.as_slice()
            {
                depth += 1;
                term = argument;
            }
            assert_eq!(depth, DEPTH);
            let mut term = &parser::parse_term(&rewrites).unwrap();
            let mut depth = 0;
            while let k_rust::kast::Term::Rewrite { right, .. } = term {
                depth += 1;
                term = right;
            }
            assert_eq!(depth, DEPTH);
            let mut sort = &parser::parse_sort(&sort).unwrap();
            let mut depth = 0;
            while let [parameter] = sort.parameters.as_slice() {
                depth += 1;
                sort = parameter;
            }
            assert_eq!(depth, DEPTH);
        })
        .expect("the worker should spawn")
        .join()
        .expect("the worker should finish");
}

/// A K `String` token's value is its code points with each escape decoded
/// (`kast::string::string_value`); the same text as a token of another sort, a term that is no
/// token, and a `String` token whose escape K does not define are each refused, by cause.
#[test]
fn string_token_value_decodes_its_escapes_and_other_sorts_are_refused() {
    use k_rust::kast::string::{StringValueError, string_value};
    use k_rust::kast::{Label, Sort, Term};

    let token = |text: &str, sort: &str| Term::Token {
        token: text.to_owned(),
        sort: Sort::new(sort),
    };
    let escaped = r#""a\"b\\c\n\t\x41é\U0001F600\101""#;
    assert_eq!(
        string_value(&token(escaped, "String")),
        Ok("a\"b\\c\n\tA\u{e9}\u{1F600}A".to_owned())
    );
    assert_eq!(string_value(&token(r#""""#, "String")), Ok(String::new()));
    // Contrast: the same text at another sort, a user sort among them, is no String token.
    for sort in ["Int", "KString", "MyString"] {
        let error = string_value(&token(escaped, sort)).unwrap_err();
        assert_eq!(
            error,
            StringValueError::NotAString {
                sort: sort.to_owned()
            }
        );
        assert!(
            error.to_string().starts_with("not a String token"),
            "{error}"
        );
    }
    let applied = Term::Apply {
        label: Label::new("foo"),
        arguments: vec![token(escaped, "String")],
    };
    assert_eq!(string_value(&applied), Err(StringValueError::NotAToken));
    // An escape K's String literals do not define is an error, never dropped; an unquoted text
    // is no literal.
    for text in [r#""a\qb""#, "abc"] {
        assert!(
            matches!(
                string_value(&token(text, "String")),
                Err(StringValueError::Undecodable(_))
            ),
            "{text}"
        );
    }
}
