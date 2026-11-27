//! String and quoted-label codecs used by textual KAST.

pub use k_rust_domain::string::{HEX_ESCAPES, NAMED_ESCAPES, quote, quote_bytes, unquote};

pub fn quote_label(value: &str) -> String {
    format!("`{}`", value.replace('\\', "\\\\").replace('`', "\\`"))
}

pub fn unquote_label(input: &str) -> Result<String, String> {
    if !input.starts_with('`') || !input.ends_with('`') || input.len() < 2 {
        return Err("expected a backtick-quoted label".into());
    }
    let mut output = String::new();
    let mut characters = input[1..input.len() - 1].chars();
    while let Some(character) = characters.next() {
        if character == '\\' {
            match characters.next().ok_or("truncated label escape")? {
                '\\' => output.push('\\'),
                '`' => output.push('`'),
                _ => return Err("unsupported label escape".into()),
            }
        } else if character.is_control() {
            return Err("control character in label".into());
        } else {
            output.push(character);
        }
    }
    Ok(output)
}

/// Why a KAST term has no string value ([`string_value`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StringValueError {
    /// The term is no token.
    NotAToken,
    /// The term is a token of another sort than K's `String` (named here as KAST writes it).
    NotAString { sort: String },
    /// The token is of sort `String`, but its text is no `String` literal: the decoder's reason.
    Undecodable(String),
}

impl std::fmt::Display for StringValueError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotAToken => write!(
                formatter,
                "not a String token: the term is no token, and only a token of K's String sort \
                 has a string value"
            ),
            Self::NotAString { sort } => write!(
                formatter,
                "not a String token: the token is of sort {sort}, and only a token of K's String \
                 sort (hooked STRING.String) has a string value"
            ),
            Self::Undecodable(reason) => {
                write!(formatter, "the String token does not decode: {reason}")
            }
        }
    }
}

impl std::error::Error for StringValueError {}

/// The value a K `String` token denotes: its code points, its quotes removed and each escape
/// decoded by the decoder of K's `String` literals ([`k_rust_domain::string::unquote_text`], the
/// one by which a token of a sort hooked `STRING.String` denotes its value; an unknown escape is
/// an error, never dropped).
///
/// The token's sort must be K's prelude sort `String` (`domains.md`, hooked `STRING.String`,
/// [`k_rust_domain::prelude_hook`]): a term given without its definition has no other sort whose
/// hook is known, so a token of any other sort, a user sort hooked `STRING.String` included, is
/// refused rather than read as a string.
///
/// # Errors
///
/// [`StringValueError::NotAToken`] for a term that is no token, [`StringValueError::NotAString`]
/// for a token of another sort, and [`StringValueError::Undecodable`] for a `String` token whose
/// text is no `String` literal.
pub fn string_value(term: &crate::kast::Term) -> Result<String, StringValueError> {
    let crate::kast::Term::Token { token, sort } = term.unannotated() else {
        return Err(StringValueError::NotAToken);
    };
    if k_rust_domain::prelude_hook(&sort.name, sort.parameters.len()) != Some("STRING.String") {
        return Err(StringValueError::NotAString {
            sort: sort.to_string(),
        });
    }
    k_rust_domain::string::unquote_text(token).map_err(StringValueError::Undecodable)
}
