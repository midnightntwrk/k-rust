// Ported from pyk's BSD-3-Clause-licensed KORE lexer tests.

use k_rust::kore::lexer::{TokenKind, lex};

fn kinds(input: &str) -> Vec<TokenKind> {
    lex(input)
        .unwrap_or_else(|error| panic!("failed to lex {input:?}: {error}"))
        .into_iter()
        .map(|token| token.kind)
        .collect()
}

#[test]
fn lexes_trivia_and_identifiers() {
    let cases = [
        ("", vec![]),
        (" ", vec![]),
        ("//", vec![]),
        ("/**/", vec![]),
        ("/*///***/", vec![]),
        ("/* comment */", vec![]),
        ("xyz", vec![TokenKind::Id]),
        ("x-y'z", vec![TokenKind::Id]),
        ("   xyz\n", vec![TokenKind::Id]),
        ("\\xyz", vec![TokenKind::Id]),
        ("@xyz", vec![TokenKind::SetVarId]),
        ("module", vec![TokenKind::Module]),
        ("a b c", vec![TokenKind::Id, TokenKind::Id, TokenKind::Id]),
        (
            "sort Map{K, V} []",
            vec![
                TokenKind::Sort,
                TokenKind::Id,
                TokenKind::LBrace,
                TokenKind::Id,
                TokenKind::Comma,
                TokenKind::Id,
                TokenKind::RBrace,
                TokenKind::LBracket,
                TokenKind::RBracket,
            ],
        ),
    ];

    for (input, expected) in cases {
        assert_eq!(kinds(input), expected, "input: {input:?}");
    }
}

#[test]
fn lexes_backslash_identifiers_ml_keywords_and_control_whitespace() {
    let cases = [
        ("\\foo", vec![TokenKind::Id]),
        ("\\@X", vec![TokenKind::SetVarId]),
        ("\\top", vec![TokenKind::MlTop]),
        ("\\topx", vec![TokenKind::Id]),
        ("\\left-assoc", vec![TokenKind::MlLeftAssoc]),
        ("\\left-assocx", vec![TokenKind::Id]),
        ("\u{c}\u{b}", vec![]),
    ];

    for (input, expected) in cases {
        assert_eq!(kinds(input), expected, "input: {input:?}");
    }
}

#[test]
fn rejects_invalid_or_truncated_tokens() {
    for input in [
        "-a", "'a", "*", "/*", "\\", "@", "\\@", r#""\q""#, r#""\0""#,
    ] {
        assert!(lex(input).is_err(), "expected {input:?} to fail");
    }
}

/// A raw line feed or tab inside a literal is no lexical fault: the literal is read, and the
/// text's validity names kk:t807-string-literal-control-character (k-rust-kore's
/// `tests/string_literal.rs`).
#[test]
fn reads_a_raw_control_character_inside_a_literal() {
    for input in ["\"a\nb\"", "\"a\tb\""] {
        assert_eq!(kinds(input), vec![TokenKind::String], "input: {input:?}");
    }
}

#[test]
fn recognizes_all_keywords_and_ml_symbols() {
    let input = "endmodule import hooked-sort symbol hooked-symbol axiom claim alias where \\top \\bottom \\not \\and \\or \\implies \\iff \\exists \\forall \\mu \\nu \\ceil \\floor \\equals \\in \\next \\rewrites \\dv \\left-assoc \\right-assoc";
    let expected = [
        TokenKind::EndModule,
        TokenKind::Import,
        TokenKind::HookedSort,
        TokenKind::Symbol,
        TokenKind::HookedSymbol,
        TokenKind::Axiom,
        TokenKind::Claim,
        TokenKind::Alias,
        TokenKind::Where,
        TokenKind::MlTop,
        TokenKind::MlBottom,
        TokenKind::MlNot,
        TokenKind::MlAnd,
        TokenKind::MlOr,
        TokenKind::MlImplies,
        TokenKind::MlIff,
        TokenKind::MlExists,
        TokenKind::MlForall,
        TokenKind::MlMu,
        TokenKind::MlNu,
        TokenKind::MlCeil,
        TokenKind::MlFloor,
        TokenKind::MlEquals,
        TokenKind::MlIn,
        TokenKind::MlNext,
        TokenKind::MlRewrites,
        TokenKind::MlDv,
        TokenKind::MlLeftAssoc,
        TokenKind::MlRightAssoc,
    ];
    assert_eq!(kinds(input), expected);
}

#[test]
fn preserves_text_and_byte_offsets() {
    let tokens = lex("  module α").expect_err("non-ASCII identifiers are not KORE identifiers");
    assert_eq!(tokens.offset, 9);

    let tokens = lex("  module X").unwrap();
    assert_eq!(tokens[0].text, "module");
    assert_eq!(tokens[0].offset, 2);
    assert_eq!(tokens[1].text, "X");
    assert_eq!(tokens[1].offset, 9);
}
