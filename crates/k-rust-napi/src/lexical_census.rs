//! The lexical census of a KORE text: how often each escape sequence occurs in its string
//! literals (`haskell-backend/docs/kore-syntax.md`, the escape table), and how many comments of
//! each form it has (kore-syntax.md:7-14, `//` line and `/* */` block comments), counted by
//! k-rust-kore's own lexer.
//!
//! The module uses no Node-API item, so `tests/lexical_census.rs` compiles it on its own: this
//! crate's library has no test harness (its code links against Node's symbols).

use std::collections::BTreeMap;

use k_rust::kore::{
    lexer::{CommentKind, TokenKind, lex_with_comment_kinds},
    string::{HEX_ESCAPES, NAMED_ESCAPES, escape_letters},
};
use serde_json::json;

/// The census of `text` as JSON: `escapes`, an object of every escape sequence of KORE (`\n`,
/// `\x`, `\U`, ...) to the number of its occurrences, zero included; `lineComments` and
/// `blockComments`. A text the lexer refuses, or a string literal it holds that does not
/// unquote, is an error.
pub fn census(text: &str) -> Result<String, String> {
    let (tokens, comments) =
        lex_with_comment_kinds(text).map_err(|error| format!("not a KORE text: {error}"))?;
    let mut escapes: BTreeMap<String, usize> = NAMED_ESCAPES
        .iter()
        .map(|(_, letter)| *letter)
        .chain(HEX_ESCAPES.iter().map(|(letter, _)| *letter))
        .map(|letter| (format!("\\{letter}"), 0))
        .collect();
    for token in tokens
        .iter()
        .filter(|token| token.kind == TokenKind::String)
    {
        let letters = escape_letters(token.text).map_err(|error| {
            format!(
                "the string literal at byte {} does not unquote: {error}",
                token.offset
            )
        })?;
        for letter in letters {
            *escapes
                .get_mut(&format!("\\{letter}"))
                .expect("every escape the unquoting reads is one of the two tables") += 1;
        }
    }
    let count = |kind: CommentKind| comments.iter().filter(|(_, k)| *k == kind).count();
    Ok(json!({
        "escapes": escapes,
        "lineComments": count(CommentKind::Line),
        "blockComments": count(CommentKind::Block),
    })
    .to_string())
}
