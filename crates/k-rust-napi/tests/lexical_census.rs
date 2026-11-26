//! The census behind `koreLexicalCensus` (`src/lexical_census.rs`), compiled here on its own: the
//! crate's library links against Node's symbols and has no test harness.

#[path = "../src/lexical_census.rs"]
mod lexical_census;

use serde_json::{Value, json};

fn census(text: &str) -> Value {
    serde_json::from_str(&lexical_census::census(text).unwrap_or_else(|error| panic!("{error}")))
        .unwrap()
}

fn escapes(pairs: &[(&str, usize)]) -> Value {
    let mut all = json!({
        "\\\"": 0, "\\\\": 0, "\\n": 0, "\\r": 0, "\\t": 0, "\\f": 0,
        "\\x": 0, "\\u": 0, "\\U": 0,
    });
    for (key, count) in pairs {
        assert!(all.get(*key).is_some(), "{key} is no escape of KORE");
        all[*key] = json!(count);
    }
    all
}

#[test]
fn a_text_without_escapes_or_comments_counts_every_escape_at_zero() {
    assert_eq!(
        census(r#"[] module M endmodule []"#),
        json!({ "escapes": escapes(&[]), "lineComments": 0, "blockComments": 0 })
    );
}

#[test]
fn each_escape_is_counted_by_its_letter() {
    let text = r#"[a{}("\n\n\x41\u0042\U00000043\"\\\t\r\f")] module M endmodule []"#;
    assert_eq!(
        census(text)["escapes"],
        escapes(&[
            ("\\n", 2),
            ("\\x", 1),
            ("\\u", 1),
            ("\\U", 1),
            ("\\\"", 1),
            ("\\\\", 1),
            ("\\t", 1),
            ("\\r", 1),
            ("\\f", 1),
        ])
    );
}

#[test]
fn comments_are_counted_by_form_and_hide_what_they_hold() {
    // A `//` inside a block comment is part of it, and an escape inside a comment is no escape.
    // A `//` inside a string literal is no comment; contrast the same text outside the literal.
    let text =
        "// one \\n\n[a{}(\"// no comment\")] /* two // \\x41 */ module M /* three */ endmodule []";
    assert_eq!(
        census(text),
        json!({ "escapes": escapes(&[]), "lineComments": 1, "blockComments": 2 })
    );
    let outside = "[a{}(\"x\")] // a comment\nmodule M endmodule []";
    assert_eq!(census(outside)["lineComments"], json!(1));
}

#[test]
fn a_literal_that_does_not_unquote_is_an_error_naming_its_place() {
    // `\uD800` is a surrogate, which names no code point (kore-syntax.md's escape table); the
    // lexer reads its four hexadecimal digits, and the unquoting refuses it. Contrast `\u0041`.
    let error = lexical_census::census(r#"[a{}("\uD800")] module M endmodule []"#).unwrap_err();
    assert!(
        error.contains("byte 5") && error.contains("does not unquote"),
        "{error}"
    );
    assert_eq!(
        census(r#"[a{}("\u0041")] module M endmodule []"#)["escapes"],
        escapes(&[("\\u", 1)])
    );
}

#[test]
fn a_text_the_lexer_refuses_is_an_error() {
    // `\q` is no escape of KORE; contrast `\t`, which is.
    let error = lexical_census::census(r#"[a{}("\q")] module M endmodule []"#).unwrap_err();
    assert!(error.starts_with("not a KORE text"), "{error}");
    census(r#"[a{}("\t")] module M endmodule []"#);
    // An unterminated block comment; contrast the terminated one.
    let error = lexical_census::census("/* open [] module M endmodule []").unwrap_err();
    assert!(error.starts_with("not a KORE text"), "{error}");
    assert_eq!(
        census("/* closed */ [] module M endmodule []")["blockComments"],
        json!(1)
    );
}
