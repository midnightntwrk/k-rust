//! Lexical analysis for textual KORE.

use std::fmt;
use std::ops::Range;

use super::lexical;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TokenKind {
    Comma,
    Colon,
    Walrus,
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    String,
    Id,
    SetVarId,
    MlTop,
    MlBottom,
    MlNot,
    MlAnd,
    MlOr,
    MlImplies,
    MlIff,
    MlExists,
    MlForall,
    MlMu,
    MlNu,
    MlCeil,
    MlFloor,
    MlEquals,
    MlIn,
    MlNext,
    MlRewrites,
    MlDv,
    MlLeftAssoc,
    MlRightAssoc,
    Module,
    EndModule,
    Import,
    Sort,
    HookedSort,
    Symbol,
    HookedSymbol,
    Axiom,
    Claim,
    Alias,
    Where,
}

/// A token kind as a reader of KORE text knows it: a punctuation mark or keyword in its own
/// spelling, quoted, and a token class by what it is.
impl fmt::Display for TokenKind {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let spelling = match self {
            Self::String => return formatter.write_str("a string literal"),
            Self::Id => return formatter.write_str("an identifier"),
            Self::SetVarId => return formatter.write_str("a set variable"),
            Self::Comma => ",",
            Self::Colon => ":",
            Self::Walrus => ":=",
            Self::LParen => "(",
            Self::RParen => ")",
            Self::LBrace => "{",
            Self::RBrace => "}",
            Self::LBracket => "[",
            Self::RBracket => "]",
            Self::MlTop => "\\top",
            Self::MlBottom => "\\bottom",
            Self::MlNot => "\\not",
            Self::MlAnd => "\\and",
            Self::MlOr => "\\or",
            Self::MlImplies => "\\implies",
            Self::MlIff => "\\iff",
            Self::MlExists => "\\exists",
            Self::MlForall => "\\forall",
            Self::MlMu => "\\mu",
            Self::MlNu => "\\nu",
            Self::MlCeil => "\\ceil",
            Self::MlFloor => "\\floor",
            Self::MlEquals => "\\equals",
            Self::MlIn => "\\in",
            Self::MlNext => "\\next",
            Self::MlRewrites => "\\rewrites",
            Self::MlDv => "\\dv",
            Self::MlLeftAssoc => "\\left-assoc",
            Self::MlRightAssoc => "\\right-assoc",
            Self::Module => "module",
            Self::EndModule => "endmodule",
            Self::Import => "import",
            Self::Sort => "sort",
            Self::HookedSort => "hooked-sort",
            Self::Symbol => "symbol",
            Self::HookedSymbol => "hooked-symbol",
            Self::Axiom => "axiom",
            Self::Claim => "claim",
            Self::Alias => "alias",
            Self::Where => "where",
        };
        write!(formatter, "'{spelling}'")
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Token<'a> {
    pub kind: TokenKind,
    pub text: &'a str,
    pub offset: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LexError {
    pub offset: usize,
    pub message: &'static str,
}

impl fmt::Display for LexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} at byte {}", self.message, self.offset)
    }
}

impl std::error::Error for LexError {}

pub fn lex(input: &str) -> Result<Vec<Token<'_>>, LexError> {
    Lexer {
        input,
        offset: 0,
        comments: None,
    }
    .collect()
}

/// [`lex`], and the byte range of each comment in `input`, in order: a `//` comment up to its
/// line's end (the `\n` excluded), a `/* */` comment through its `*/`.
///
/// # Errors
///
/// Returns the first lexical error, as [`lex`] does.
pub fn lex_with_comments(input: &str) -> Result<(Vec<Token<'_>>, Vec<Range<usize>>), LexError> {
    let (tokens, comments) = lex_with_comment_kinds(input)?;
    Ok((
        tokens,
        comments.into_iter().map(|(range, _)| range).collect(),
    ))
}

/// The two forms of a KORE comment (kore-syntax.md:7-14).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CommentKind {
    /// `//` up to the line's end.
    Line,
    /// `/*` through the first `*/` (comments do not nest).
    Block,
}

/// A comment's byte range and form.
pub type Comment = (Range<usize>, CommentKind);

/// [`lex_with_comments`], with each comment's form beside its byte range.
///
/// # Errors
///
/// Returns the first lexical error, as [`lex`] does.
pub fn lex_with_comment_kinds(input: &str) -> Result<(Vec<Token<'_>>, Vec<Comment>), LexError> {
    let mut lexer = Lexer {
        input,
        offset: 0,
        comments: Some(Vec::new()),
    };
    let tokens = lexer.by_ref().collect::<Result<Vec<_>, _>>()?;
    Ok((tokens, lexer.comments.take().unwrap_or_default()))
}

struct Lexer<'a> {
    input: &'a str,
    offset: usize,
    /// Each comment's byte range and form, when the caller asked for them.
    comments: Option<Vec<Comment>>,
}

impl<'a> Iterator for Lexer<'a> {
    type Item = Result<Token<'a>, LexError>;

    fn next(&mut self) -> Option<Self::Item> {
        match self.next_token() {
            Ok(Some(token)) => Some(Ok(token)),
            Ok(None) => None,
            Err(error) => {
                self.offset = self.input.len();
                Some(Err(error))
            }
        }
    }
}

impl<'a> Lexer<'a> {
    fn next_token(&mut self) -> Result<Option<Token<'a>>, LexError> {
        self.skip_trivia()?;
        if self.offset == self.input.len() {
            return Ok(None);
        }

        let start = self.offset;
        let first = self.bump().expect("offset checked above");
        let kind = match first {
            ',' => TokenKind::Comma,
            ':' if self.consume('=') => TokenKind::Walrus,
            ':' => TokenKind::Colon,
            '(' => TokenKind::LParen,
            ')' => TokenKind::RParen,
            '{' => TokenKind::LBrace,
            '}' => TokenKind::RBrace,
            '[' => TokenKind::LBracket,
            ']' => TokenKind::RBracket,
            '"' => {
                self.scan_string(start)?;
                TokenKind::String
            }
            '\\' if self.consume('@') => self.scan_prefixed_id(start, Prefix::SetVariable)?,
            '\\' => self.scan_prefixed_id(start, Prefix::Symbol)?,
            '@' => self.scan_prefixed_id(start, Prefix::SetVariable)?,
            character if character.is_ascii_alphabetic() => {
                self.scan_id_tail();
                classify_id(&self.input[start..self.offset])
            }
            _ => return Err(error(start, "unexpected character")),
        };

        Ok(Some(Token {
            kind,
            text: &self.input[start..self.offset],
            offset: start,
        }))
    }

    fn skip_trivia(&mut self) -> Result<(), LexError> {
        loop {
            while self.peek().is_some_and(is_whitespace) {
                self.bump();
            }

            let start = self.offset;
            let kind = if self.remaining().starts_with("//") {
                self.offset += 2;
                while self.peek().is_some_and(|character| character != '\n') {
                    self.bump();
                }
                CommentKind::Line
            } else if self.remaining().starts_with("/*") {
                let Some(length) = self.remaining()[2..].find("*/") else {
                    return Err(error(start, "unterminated block comment"));
                };
                self.offset += 2 + length + 2;
                CommentKind::Block
            } else {
                return Ok(());
            };
            if let Some(comments) = &mut self.comments {
                comments.push((start..self.offset, kind));
            }
        }
    }

    fn scan_string(&mut self, start: usize) -> Result<(), LexError> {
        loop {
            let Some(character) = self.peek() else {
                return Err(error(start, "unterminated string"));
            };
            match character {
                '"' => {
                    self.bump();
                    return Ok(());
                }
                '\\' => {
                    let escape_offset = self.offset;
                    self.bump();
                    let Some(escape) = self.peek() else {
                        return Err(error(escape_offset, "unterminated escape"));
                    };
                    match escape {
                        '"' | '\\' | 'n' | 'r' | 't' | 'f' => {
                            self.bump();
                        }
                        'x' => self.scan_hex_escape(2, escape_offset)?,
                        'u' => self.scan_hex_escape(4, escape_offset)?,
                        'U' => self.scan_hex_escape(8, escape_offset)?,
                        _ => return Err(error(self.offset, "unknown escape")),
                    }
                }
                // Any other character stands for itself, a control character (a line break
                // included, which does not end the literal) or one outside ASCII too: the grammar
                // admits only printable ASCII so, but each has one reading, so the literal is read
                // and the text's validity names the fault (kk:t807, kk:t492).
                _ => {
                    self.bump();
                }
            }
        }
    }

    fn scan_hex_escape(&mut self, digits: usize, escape_offset: usize) -> Result<(), LexError> {
        self.bump(); // the x, u, or U marker
        for _ in 0..digits {
            let Some(character) = self.peek() else {
                return Err(error(escape_offset, "truncated Unicode escape"));
            };
            if !character.is_ascii_hexdigit() {
                return Err(error(self.offset, "invalid Unicode escape"));
            }
            self.bump();
        }
        Ok(())
    }

    fn scan_prefixed_id(&mut self, start: usize, prefix: Prefix) -> Result<TokenKind, LexError> {
        if !self
            .peek()
            .is_some_and(|character| character.is_ascii_alphabetic())
        {
            return Err(error(
                start,
                "identifier prefix must be followed by a letter",
            ));
        }
        self.bump();
        self.scan_id_tail();
        let text = &self.input[start..self.offset];
        Ok(match prefix {
            Prefix::SetVariable => TokenKind::SetVarId,
            Prefix::Symbol => classify_symbol(text),
        })
    }

    fn scan_id_tail(&mut self) {
        while self.peek().is_some_and(lexical::is_id_char) {
            self.bump();
        }
    }

    fn consume(&mut self, expected: char) -> bool {
        if self.peek() == Some(expected) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn remaining(&self) -> &'a str {
        &self.input[self.offset..]
    }

    fn peek(&self) -> Option<char> {
        self.remaining().chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let character = self.peek()?;
        self.offset += character.len_utf8();
        Some(character)
    }
}

#[derive(Clone, Copy)]
enum Prefix {
    Symbol,
    SetVariable,
}

fn is_whitespace(character: char) -> bool {
    matches!(character, ' ' | '\t' | '\n' | '\u{b}' | '\u{c}' | '\r')
}

fn classify_id(text: &str) -> TokenKind {
    match text {
        "module" => TokenKind::Module,
        "endmodule" => TokenKind::EndModule,
        "import" => TokenKind::Import,
        "sort" => TokenKind::Sort,
        "hooked-sort" => TokenKind::HookedSort,
        "symbol" => TokenKind::Symbol,
        "hooked-symbol" => TokenKind::HookedSymbol,
        "axiom" => TokenKind::Axiom,
        "claim" => TokenKind::Claim,
        "alias" => TokenKind::Alias,
        "where" => TokenKind::Where,
        _ => TokenKind::Id,
    }
}

fn classify_symbol(text: &str) -> TokenKind {
    match text {
        "\\top" => TokenKind::MlTop,
        "\\bottom" => TokenKind::MlBottom,
        "\\not" => TokenKind::MlNot,
        "\\and" => TokenKind::MlAnd,
        "\\or" => TokenKind::MlOr,
        "\\implies" => TokenKind::MlImplies,
        "\\iff" => TokenKind::MlIff,
        "\\exists" => TokenKind::MlExists,
        "\\forall" => TokenKind::MlForall,
        "\\mu" => TokenKind::MlMu,
        "\\nu" => TokenKind::MlNu,
        "\\ceil" => TokenKind::MlCeil,
        "\\floor" => TokenKind::MlFloor,
        "\\equals" => TokenKind::MlEquals,
        "\\in" => TokenKind::MlIn,
        "\\next" => TokenKind::MlNext,
        "\\rewrites" => TokenKind::MlRewrites,
        "\\dv" => TokenKind::MlDv,
        "\\left-assoc" => TokenKind::MlLeftAssoc,
        "\\right-assoc" => TokenKind::MlRightAssoc,
        _ => TokenKind::Id,
    }
}

const fn error(offset: usize, message: &'static str) -> LexError {
    LexError { offset, message }
}
