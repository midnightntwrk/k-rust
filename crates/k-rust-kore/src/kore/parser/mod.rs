//! Recursive-descent parser for textual KORE.

mod definition;
mod pattern;
mod sentence;

use std::fmt;
use std::ops::Range;

use crate::kore::ast::{Definition, Module, Pattern, Sentence};
use crate::kore::lexer::{LexError, Token, TokenKind, lex, lex_with_comments};

pub fn parse_pattern(input: &str) -> Result<Pattern, ParseError> {
    Parser::new(input)?.finish(Parser::pattern)
}

/// The name of the sort variable [`parse_pattern_with_null_sorts`] reads `(null)` as. No KORE text
/// can write it: a sort variable's name is an identifier, which holds no `(`.
pub const NULL_SORT: &str = "(null)";

/// [`parse_pattern`] of a text that may write `(null)` in a sort's place, where a printer had no
/// sort to write (the LLVM backend's search interpreter does so for the sort of each final). Each
/// such place is read as the sort variable [`NULL_SORT`]; what the missing sort is, is the caller's
/// question. Every other text reads as under [`parse_pattern`].
pub fn parse_pattern_with_null_sorts(input: &str) -> Result<Pattern, ParseError> {
    let mut parser = Parser::new(input)?;
    parser.null_sorts = true;
    parser.finish(Parser::pattern)
}

pub fn parse_sentence(input: &str) -> Result<Sentence, ParseError> {
    Parser::new(input)?.finish(Parser::sentence)
}

pub fn parse_module(input: &str) -> Result<Module, ParseError> {
    Parser::new(input)?.finish(Parser::module)
}

pub fn parse_definition(input: &str) -> Result<Definition, ParseError> {
    Parser::new(input)?.finish(Parser::definition)
}

/// Parse a definition and say where in `input` each of its sentences is written.
pub fn parse_definition_with_spans(input: &str) -> Result<(Definition, SentenceSpans), ParseError> {
    let mut parser = Parser::new(input)?;
    parser.spans = Some(Vec::new());
    let definition = parser.definition()?;
    if let Some(token) = parser.peek() {
        return Err(ParseError {
            offset: token.offset,
            message: format!("unexpected trailing token {}", token.kind),
        });
    }
    let modules = parser.spans.take().unwrap_or_default();
    Ok((definition, SentenceSpans { modules }))
}

/// Parse a definition and say where in `input` each of its attribute lists is written: the
/// definition's, each module's, and each sentence's.
pub fn parse_definition_with_attribute_spans(
    input: &str,
) -> Result<(Definition, AttributeSpans), ParseError> {
    let mut parser = Parser::new(input)?;
    parser.attribute_spans = Some(AttributeSpans::default());
    let definition = parser.definition()?;
    if let Some(token) = parser.peek() {
        return Err(ParseError {
            offset: token.offset,
            message: format!("unexpected trailing token {}", token.kind),
        });
    }
    Ok((
        definition,
        parser.attribute_spans.take().unwrap_or_default(),
    ))
}

/// Where each attribute list of a parsed definition is written in the text it was parsed from:
/// the bytes from its `[` through its `]`, so comments and whitespace around the list are not
/// part of it (comments inside it are).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct AttributeSpans {
    /// The byte range of the definition's own attribute list, the one before its first module.
    pub definition: Range<usize>,
    /// For each module in definition order, its attribute lists' byte ranges.
    pub modules: Vec<ModuleAttributeSpans>,
}

/// The attribute lists of one module of [`AttributeSpans`].
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ModuleAttributeSpans {
    /// Each sentence's attribute list, in sentence order.
    pub sentences: Vec<Range<usize>>,
    /// The module's own attribute list, the one after its `endmodule`.
    pub module: Range<usize>,
}

/// Parse a bare sequence of sentences, with no module around them, as an excerpt of a definition
/// writes them, and say where each sentence and each comment is written.
///
/// # Errors
///
/// Returns an error for a text that is not a sequence of sentences.
pub fn parse_sentences_with_spans(input: &str) -> Result<SentenceSequence, ParseError> {
    let (tokens, comments) = lex_with_comments(input)?;
    let mut parser = Parser {
        tokens,
        cursor: 0,
        input_len: input.len(),
        spans: None,
        attribute_spans: None,
        last_attributes: 0..0,
        null_sorts: false,
    };
    let mut sentences = Vec::new();
    let mut spans = Vec::new();
    while let Some(first) = parser.peek() {
        sentences.push(parser.sentence()?);
        spans.push(first.offset..parser.consumed_end());
    }
    Ok(SentenceSequence {
        sentences,
        spans,
        comments,
    })
}

/// A sequence of sentences read by [`parse_sentences_with_spans`], with the byte ranges in the
/// text of each sentence (its first token's first byte to its last token's last byte) and of each
/// comment (a `//` comment up to its line's end, a `/* */` comment through its `*/`), in order.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SentenceSequence {
    pub sentences: Vec<Sentence>,
    pub spans: Vec<Range<usize>>,
    pub comments: Vec<Range<usize>>,
}

impl SentenceSequence {
    /// The lines, numbered from 1, of each sentence of `input`, the text it was read from.
    #[must_use]
    pub fn sentence_lines(&self, input: &str) -> Vec<LineSpan> {
        let lines = LineIndex::new(input);
        self.spans.iter().map(|range| lines.span(range)).collect()
    }

    /// The lines, numbered from 1, of each comment of `input`, the text it was read from.
    #[must_use]
    pub fn comment_lines(&self, input: &str) -> Vec<LineSpan> {
        let lines = LineIndex::new(input);
        self.comments
            .iter()
            .map(|range| lines.span(range))
            .collect()
    }
}

/// Where each sentence of a parsed definition is written in the text it was parsed from: the
/// bytes from its first token's first byte to its last token's last byte, so comments and
/// whitespace around it are not part of it.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SentenceSpans {
    /// For each module in definition order, its sentences' byte ranges in sentence order.
    pub modules: Vec<Vec<Range<usize>>>,
}

impl SentenceSpans {
    /// The byte range of sentence `index` of the module at position `module` in the definition.
    #[must_use]
    pub fn get(&self, module: usize, index: usize) -> Option<Range<usize>> {
        self.modules.get(module)?.get(index).cloned()
    }

    /// The same spans as one-based line numbers of `input`, the text they were parsed from.
    #[must_use]
    pub fn lines(&self, input: &str) -> SentenceLines {
        let lines = LineIndex::new(input);
        SentenceLines {
            modules: self
                .modules
                .iter()
                .map(|module| module.iter().map(|range| lines.span(range)).collect())
                .collect(),
        }
    }
}

/// The first and last line a sentence is written on, numbered from 1. A line ends after each
/// `\n` (so a CRLF text numbers its lines as an LF text does, and a lone `\r` ends none).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LineSpan {
    pub start_line: usize,
    pub end_line: usize,
}

/// [`SentenceSpans`] as lines, which is what the text's reader needs once the text itself is
/// no longer held.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SentenceLines {
    /// For each module in definition order, its sentences' lines in sentence order.
    pub modules: Vec<Vec<LineSpan>>,
}

impl SentenceLines {
    /// The lines of sentence `index` of the module at position `module` in the definition.
    #[must_use]
    pub fn get(&self, module: usize, index: usize) -> Option<LineSpan> {
        self.modules.get(module)?.get(index).copied()
    }
}

/// The byte offset at which each line of a text starts.
struct LineIndex {
    starts: Vec<usize>,
}

impl LineIndex {
    fn new(input: &str) -> Self {
        let mut starts = vec![0];
        starts.extend(
            input
                .bytes()
                .enumerate()
                .filter(|&(_, byte)| byte == b'\n')
                .map(|(offset, _)| offset + 1),
        );
        Self { starts }
    }

    /// The one-based line holding the byte at `offset`.
    fn line_of(&self, offset: usize) -> usize {
        self.starts.partition_point(|&start| start <= offset)
    }

    /// The lines of the first and last byte of `range`.
    fn span(&self, range: &Range<usize>) -> LineSpan {
        LineSpan {
            start_line: self.line_of(range.start),
            end_line: self.line_of(range.end.saturating_sub(1).max(range.start)),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParseError {
    pub offset: usize,
    pub message: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} at byte {}", self.message, self.offset)
    }
}

impl std::error::Error for ParseError {}

impl From<LexError> for ParseError {
    fn from(error: LexError) -> Self {
        Self {
            offset: error.offset,
            message: error.message.into(),
        }
    }
}

struct Parser<'a> {
    tokens: Vec<Token<'a>>,
    cursor: usize,
    input_len: usize,
    /// Each parsed module's sentences' byte ranges, when the caller asked for them.
    spans: Option<Vec<Vec<Range<usize>>>>,
    /// Each parsed module's attribute lists' byte ranges, when the caller asked for them.
    attribute_spans: Option<AttributeSpans>,
    /// The byte range of the attribute list read last, `[` through `]`.
    last_attributes: Range<usize>,
    /// Whether `(null)` reads in a sort's place, as [`NULL_SORT`].
    null_sorts: bool,
}

impl<'a> Parser<'a> {
    fn new(input: &'a str) -> Result<Self, ParseError> {
        Ok(Self {
            tokens: lex(input)?,
            cursor: 0,
            input_len: input.len(),
            spans: None,
            attribute_spans: None,
            last_attributes: 0..0,
            null_sorts: false,
        })
    }

    fn finish<T>(
        mut self,
        parse: impl FnOnce(&mut Self) -> Result<T, ParseError>,
    ) -> Result<T, ParseError> {
        let value = parse(&mut self)?;
        if let Some(token) = self.peek() {
            return Err(ParseError {
                offset: token.offset,
                message: format!("unexpected trailing token {}", token.kind),
            });
        }
        Ok(value)
    }

    /// The byte just past the last token consumed.
    fn consumed_end(&self) -> usize {
        self.cursor.checked_sub(1).map_or(0, |last| {
            self.tokens[last].offset + self.tokens[last].text.len()
        })
    }

    fn peek(&self) -> Option<Token<'a>> {
        self.tokens.get(self.cursor).copied()
    }

    fn at(&self, kind: TokenKind) -> bool {
        self.peek().is_some_and(|token| token.kind == kind)
    }

    fn consume(&mut self, kind: TokenKind) -> Option<Token<'a>> {
        if self.at(kind) {
            let token = self.tokens[self.cursor];
            self.cursor += 1;
            Some(token)
        } else {
            None
        }
    }

    fn expect(&mut self, kind: TokenKind) -> Result<Token<'a>, ParseError> {
        self.consume(kind).ok_or_else(|| self.expected(kind))
    }

    fn expected(&self, expected: TokenKind) -> ParseError {
        match self.peek() {
            Some(actual) => ParseError {
                offset: actual.offset,
                message: format!("expected {expected}, found {}", actual.kind),
            },
            None => ParseError {
                offset: self.input_len,
                message: format!("expected {expected}, found end of input"),
            },
        }
    }

    fn delimited<T>(
        &mut self,
        open: TokenKind,
        close: TokenKind,
        mut parse: impl FnMut(&mut Self) -> Result<T, ParseError>,
    ) -> Result<Vec<T>, ParseError> {
        self.expect(open)?;
        let mut values = Vec::new();
        if self.consume(close).is_some() {
            return Ok(values);
        }
        loop {
            values.push(parse(self)?);
            if self.consume(TokenKind::Comma).is_none() {
                self.expect(close)?;
                return Ok(values);
            }
        }
    }
}
