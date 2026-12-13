//! ```toml algorithm
//! id = "parser.scanner.winner"
//! name = "global-winner lexical scanning"
//! sites = ["Scanner::winner"]
//! variable = "B = input bytes; L = registered lexemes; Y = layout patterns; m = work of one regex attempt"
//! counters = ["ParserScannerWinnerComputations"]
//!
//! [[cost]]
//! mode = "one parse attempt"
//! bound = "O(B x (L + Y) x m)"
//! ```
//!
//! K global-winner scanning: longest token, then precedence, then lexeme key. A regex is one
//! lexeme per precedence its productions give it ([`LexemeIdentity`]). The line terminator
//! a `$` anchor requires is not part of the token, so it does not lengthen the candidate. Lines
//! are those of `crate::lines`, the ones locations count.
//!
//! A winner costs O(L) lexeme attempts (terminals only when they start with the input's next
//! byte) plus one attempt per layout pattern, each one anchored regex match; it is memoized per
//! position, giving O(input bytes * (L + layout patterns)) attempts per parse attempt.
//! `ParserScannerWinnerComputations` counts cache misses.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Mutex, PoisonError};

use regex_automata::{Anchored, Input, MatchKind, meta::Regex as LongestRegex};

use k_rust_backend::open_point::ParameterReading;
use k_rust_backend::registry_rows::{
    LITERAL_EQUAL_PREC_REGEX, LITERAL_KEYWORD_AND_TOKEN_PRODUCTION, LITERAL_OWN_PREC_BELOW_REGEX,
    LITERAL_OWN_PREC_IN_RULE_VIEW, LITERAL_TWO_TOKEN_PRODUCTIONS,
};
use k_rust_kore::measure::{self, Counter};

use crate::definition::{ProductionItem, Regex as KRegex, parse_regex};
use crate::kast::Sort;
use crate::lines;

use super::grammar::ProductionText;
use super::{HaltReason, LexingView, ParseError, TokenPrecedenceDeclaration, expand_regex_body};

/// The `#Layout` regexes of module `DEFAULT-LAYOUT` (`builtin/kast.md`): a block comment, a line
/// comment, which ends at a line end, and one whitespace character, which may be a line end. A
/// line end is a line terminator of `crate::lines`: `\n` through `\r` (line feed, vertical tab,
/// form feed and carriage return), U+0085, U+2028 and U+2029.
pub(crate) const DEFAULT_LAYOUT: [&str; 3] = [
    r"(\/\*([^\*]|(\*+([^\*\/])))*\*+\/)",
    "(\\/\\/[^\\n-\\r\u{85}\u{2028}\u{2029}]*)",
    "([\\ \\t\\n-\\r\u{85}\u{2028}\u{2029}])",
];

/// Built-in layout pattern kind for K's `DEFAULT-LAYOUT` rules; custom `#Layout` productions
/// carry `None`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum BuiltinLayoutKind {
    BlockComment,
    LineComment,
    Whitespace,
}

/// One compiled `#Layout` pattern in the scanner's layout table.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LayoutPatternInfo {
    /// Zero-based index in [`LayoutObservation::patterns`].
    pub index: usize,
    /// Canonicalized K regular expression for this layout rule.
    pub canonical: String,
    /// Original regex source text from `#Layout` (or `DEFAULT-LAYOUT`).
    pub source: String,
    /// Built-in kind when from `DEFAULT-LAYOUT`; `None` for custom `#Layout` productions.
    pub builtin_kind: Option<BuiltinLayoutKind>,
    /// Content-addressed identity of the declaring `#Layout` production, if custom.
    pub production: Option<crate::kast::ProductionIdentity>,
}

/// One winning layout match observed by the scanner during a deterministic left-to-right scan.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LayoutSpan {
    /// Half-open UTF-8 byte start offset in the scanned input.
    pub start: usize,
    /// Half-open UTF-8 byte end offset in the scanned input.
    pub end: usize,
    /// Indices into [`LayoutObservation::patterns`] of every `#Layout` pattern matching
    /// `[start, end)`, in ascending pattern-index order (non-empty).
    pub patterns: Vec<usize>,
    /// Whether more than one `#Layout` pattern tied at the winning longest match `end`.
    pub tied: bool,
}

/// Purely observational scanner layout record for an input string.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LayoutObservation {
    /// The grammar's compiled `#Layout` patterns, in grammar order.
    pub patterns: Vec<LayoutPatternInfo>,
    /// Every winning layout span observed before the scan stopped, in ascending byte order.
    pub spans: Vec<LayoutSpan>,
    /// Byte offset up to which the scanner advanced (`input_length` when complete).
    pub observed_extent: usize,
    /// Total UTF-8 byte length of the input.
    pub input_length: usize,
    /// Whether the linear scanner walk reached `input_length` without stopping on an unmatched
    /// byte or zero-width token winner.
    pub complete: bool,
}

const DEFAULT_LAYOUT_RULES: [(&str, BuiltinLayoutKind); 3] = [
    (DEFAULT_LAYOUT[0], BuiltinLayoutKind::BlockComment),
    (DEFAULT_LAYOUT[1], BuiltinLayoutKind::LineComment),
    (DEFAULT_LAYOUT[2], BuiltinLayoutKind::Whitespace),
];

#[derive(Clone, Debug)]
struct LayoutRule {
    regex: CompiledKRegex,
    source: String,
    builtin_kind: Option<BuiltinLayoutKind>,
    production: Option<crate::kast::ProductionIdentity>,
}

#[derive(Clone, Debug)]
pub(super) struct Layout {
    patterns: Vec<LayoutRule>,
}

impl Default for Layout {
    fn default() -> Self {
        Self::compile_rules(
            DEFAULT_LAYOUT_RULES.into_iter().map(|(source, kind)| {
                (source.to_owned(), Some(kind), None)
            }),
            &BTreeMap::new(),
        )
        .expect("the built-in DEFAULT-LAYOUT regular expressions must be valid")
    }
}

impl Layout {
    pub(super) fn disabled() -> Self {
        Self {
            patterns: Vec::new(),
        }
    }

    pub(super) fn compile(
        sources: impl IntoIterator<Item = (String, Option<crate::kast::ProductionIdentity>)>,
        lexical: &BTreeMap<String, KRegex>,
    ) -> Result<Self, ParseError> {
        Self::compile_rules(
            sources
                .into_iter()
                .map(|(source, production)| (source, None, production)),
            lexical,
        )
    }

    pub(super) fn compile_with_default(
        sources: impl IntoIterator<Item = (String, Option<crate::kast::ProductionIdentity>)>,
        lexical: &BTreeMap<String, KRegex>,
    ) -> Result<Self, ParseError> {
        Self::compile_rules(
            DEFAULT_LAYOUT_RULES
                .into_iter()
                .map(|(source, kind)| (source.to_owned(), Some(kind), None))
                .chain(
                    sources
                        .into_iter()
                        .map(|(source, production)| (source, None, production)),
                ),
            lexical,
        )
    }

    fn compile_rules(
        rules: impl IntoIterator<
            Item = (
                String,
                Option<BuiltinLayoutKind>,
                Option<crate::kast::ProductionIdentity>,
            ),
        >,
        lexical: &BTreeMap<String, KRegex>,
    ) -> Result<Self, ParseError> {
        let patterns = rules
            .into_iter()
            .map(|(source, builtin_kind, production)| {
                let regex = compile_k_regex(&source, lexical)?;
                Ok(LayoutRule {
                    regex,
                    source,
                    builtin_kind,
                    production,
                })
            })
            .collect::<Result<Vec<_>, ParseError>>()?;
        if patterns.is_empty() {
            return Ok(Self::disabled());
        }
        // A layout that may be empty somewhere would let the scanner stop without consuming
        // input, so its body may not match the empty string, whatever its anchors.
        if patterns
            .iter()
            .any(|rule| rule.regex.may_match_empty())
        {
            return Err(ParseError::EmptyLayout);
        }
        Ok(Self { patterns })
    }

    fn longest_match(&self, input: &str, position: usize) -> Option<usize> {
        self.patterns
            .iter()
            .filter_map(|rule| match_k_regex(&rule.regex, input, position))
            .max()
    }

    /// Indices of every `#Layout` pattern matching `input[position..end]` at its whole length,
    /// in ascending pattern-index order.
    pub(super) fn matching_patterns(
        &self,
        input: &str,
        position: usize,
        end: usize,
    ) -> Vec<usize> {
        self.patterns
            .iter()
            .enumerate()
            .filter_map(|(index, rule)| {
                (match_k_regex(&rule.regex, input, position) == Some(end)).then_some(index)
            })
            .collect()
    }

    /// Metadata for every compiled `#Layout` pattern in grammar order.
    pub(super) fn pattern_infos(&self) -> Vec<LayoutPatternInfo> {
        self.patterns
            .iter()
            .enumerate()
            .map(|(index, rule)| LayoutPatternInfo {
                index,
                canonical: rule.regex.canonical.clone(),
                source: rule.source.clone(),
                builtin_kind: rule.builtin_kind,
                production: rule.production,
            })
            .collect()
    }

    /// Whether a layout regex matches `input[position..end]` at its whole length.
    fn matches_whole(&self, input: &str, position: usize, end: usize) -> bool {
        self.patterns
            .iter()
            .any(|rule| match_k_regex(&rule.regex, input, position) == Some(end))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ScanWinner {
    Layout { end: usize },
    Token { lexeme: usize, end: usize },
}

pub(super) type ScanCacheEntry = Option<Option<ScanWinner>>;

/// A token regex compiled for the scanner. Its anchors are positions in the scanned text
/// (see [`KRegex::start_line`], [`KRegex::start_of_input`], and `crate::lines`): `\A` and `^` are
/// checked before matching, and `$` is compiled into `pattern` as a trailing line terminator at a
/// line end, so the longest match is taken among the body matches that end a line.
#[derive(Clone, Debug)]
pub(super) struct CompiledKRegex {
    canonical: String,
    rust_body: String,
    pattern: LongestRegex,
    start_line: bool,
    start_of_input: bool,
    end_line: bool,
}

#[derive(Clone, Debug)]
pub(super) enum Item {
    NonTerminal(Sort),
    Terminal(String),
    Regex {
        source: String,
        regex: CompiledKRegex,
    },
}

impl Item {
    pub(super) fn description(&self) -> String {
        match self {
            Self::NonTerminal(sort) => sort.to_string(),
            Self::Terminal(terminal) => format!("{terminal:?}"),
            Self::Regex { source, .. } => format!("r{source:?}"),
        }
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum LexemeKey {
    Terminal(String),
    Regex(String),
}

/// What makes two registered items one lexeme of a scanner: a literal terminal by its text, a
/// regex by its canonical form and the precedence of the token production that declares it.
///
/// A regex is one lexeme per precedence. The K user manual (`prec` attribute) orders token
/// productions, not regular expressions: of two different tokens of equal length, "token
/// productions with higher precedence are tried first". Two productions that write the same
/// regular expression at two precedences are two such productions; no sentence of K's text makes
/// their regular expressions one object with one precedence, so each production keeps its own,
/// and the one at the higher precedence takes every text both match, which the other then never
/// yields (`kk:t429-token-two-prec-int-syntax`: `Int`'s `r"[0-9]+"` at `prec(2)` beside
/// `syntax Foo ::= r"[0-9]+" [token]`, where every digit string is an `Int`). Productions that
/// write the same regular expression at the same precedence share one lexeme, which every one of
/// them accepts, as before.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum LexemeIdentity {
    Terminal(String),
    Regex(String, i32),
}

impl LexemeIdentity {
    fn new(key: &LexemeKey, precedence: i32) -> Self {
        match key {
            LexemeKey::Terminal(text) => Self::Terminal(text.clone()),
            LexemeKey::Regex(canonical) => Self::Regex(canonical.clone(), precedence),
        }
    }
}

#[derive(Clone, Debug)]
struct Lexeme {
    key: LexemeKey,
    item: Item,
    precedence: i32,
    /// Whether the production that registered the lexeme declares `precedence` with `prec`, or
    /// writes none and `precedence` is the default ([`token_precedence`]).
    declared: bool,
    /// Whether the lexeme is one of K's own rule syntax ([`Scanner::mark_kernel`]).
    kernel: bool,
    declaration: DeclarationSite,
    /// For a literal, the first token production that registered it writing `prec` (the literal
    /// is then a literal token production's own precedence, at which lexing may halt,
    /// [`Scanner::halt_at`]); `None` when no token production writes one, and for a regex.
    token_precedence_site: Option<DeclarationSite>,
    /// For a literal two productions give two precedences, the first two declarations that give
    /// it different ones, sorted ([`Scanner::register`]): the literal lexes as the token written
    /// at the highest precedence, and lexing halts at a token it spells only where two tokens
    /// share that precedence or the layout spells it ([`Scanner::halt_at`],
    /// [`Scanner::halt_at_layout`]). `None` while every production gives it one precedence.
    precedence_conflict: Option<Vec<TokenPrecedenceDeclaration>>,
    /// The sorts of the productions that registered the lexeme.
    sorts: BTreeSet<Sort>,
    /// For a literal, the tokens its productions write, by the precedence each has in the order
    /// among literals of one text ([`literal_order`]). Empty for a regex.
    writings: BTreeMap<i32, BTreeMap<LiteralToken, Writing>>,
    /// For a literal two productions give two precedences, the precedence at which the one token
    /// that per-production lexing gives is written, when one token holds the highest
    /// ([`Lexeme::top_writing`]): only the productions that write the literal at it take the
    /// token ([`Scanner::admits`]). `None` otherwise.
    taken_at: Option<i32>,
}

/// A token a literal's production writes: a keyword, the terminal of an ordinary production,
/// which every ordinary production that writes the literal shares, or a token production's
/// token of its sort.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum LiteralToken {
    Keyword,
    Token(Sort),
}

/// How the productions of one [`LiteralToken`] write a literal at one precedence
/// ([`Lexeme::writings`]).
#[derive(Clone, Debug)]
struct Writing {
    /// Whether some production of the token writes `prec` there.
    declared: bool,
    /// The first production of the token that writes the literal there, which a halt at two
    /// tokens that share the highest precedence reports ([`HaltReason::TiedTokens`]); its text
    /// is rendered only when that halt is built ([`DeclarationSite`]).
    first: DeclarationSite,
    /// The precedence the first production declares for the literal there (`None` when it
    /// writes no `prec`).
    first_declared: Option<i32>,
}

/// The precedence a production that writes a literal gives it in the order among literals of
/// one text: the `prec` a token production writes, and otherwise zero, the default the K user
/// manual (`prec` attribute) gives a production that writes none. A keyword's production is
/// ordinary, and a `prec` on it is ignored (`kk:t436-nontoken-prec`), so it has the default.
///
/// This is not the precedence the scanner ranks a literal by against a regex
/// ([`token_precedence`]): a literal is taken ahead of every regex of its length
/// ([`Lexeme::wins_over`]), so that precedence orders nothing between literals, and this one
/// orders the tokens one literal's productions write (registry rows
/// `literal-two-token-productions`, `kk:t430-literal-two-prec`, and
/// `literal-keyword-and-token-production`, `kk:t431-literal-keyword-and-token`).
pub(super) fn literal_order(token: bool, precedence: Option<&str>) -> i32 {
    precedence
        .filter(|_| token)
        .and_then(|value| value.parse().ok())
        .unwrap_or(0)
}

/// How a token whose lexing [`Scanner::halt_at`] judges stands.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum TokenLexing {
    /// Lexing stops at the token.
    Halt(HaltReason),
    /// The token is lexed by the decided defaults of the registry rows given, whose readings
    /// differ in how it lexes, which a program parse records ([`Scanner::halt_at`]).
    Readings(Vec<ParameterReading>),
    /// The token's literal is written by two or more tokens at the one precedence its
    /// productions give it, and every one of them takes the token ([`Lexeme::tied_at_one`]): a
    /// parse that reads it and succeeds stops with the halt given, while a failure, or an
    /// ambiguity between the tokens, stands, resting on the readings given.
    TiedAtOnePrecedence {
        halt: HaltReason,
        readings: Vec<ParameterReading>,
    },
}

/// The reading krust takes of the registry rows `literal-equal-prec-regex`,
/// `literal-own-prec-below-regex` and `literal-own-prec-in-rule-view`, their decided default.
pub const LITERAL_FIRST: &str = "literal-first";

/// The reading krust takes of the registry row `literal-two-token-productions`, its decided
/// default.
pub const PER_PRODUCTION: &str = "per-production";

/// The reading krust takes of the registry row `literal-keyword-and-token-production`, its
/// decided default.
pub const PER_PRODUCTION_TOKEN: &str = "per-production-token";

impl Lexeme {
    /// Whether this lexeme wins over a layout regex that matches its text at the same length
    /// ([`Scanner::winner`]): it is a literal token production's literal at the one precedence
    /// its productions give it, `prec(0)`, written.
    ///
    /// A layout regex is a token production of `#Layout` at the default zero, a regular
    /// expression beside the literal as any other (`kk:t434-literal-equal-prec-regex` (1) counts
    /// `DEFAULT-LAYOUT`'s among what is in view), so this is the case of the registry row
    /// `literal-equal-prec-regex`, decided literal-first, which a program parse records
    /// ([`Scanner::halt_at`]). Below zero the row `literal-own-prec-below-regex` decides
    /// literal-first as well, but the layout still takes the text, and lexing stops there
    /// ([`Scanner::halt_at_layout`], ticket `krust-rel51-pending-literal-own-prec-below-regex`),
    /// as it does at a literal two productions give two precedences. Above zero, where every
    /// reading of `kk:t433-literal-own-prec-before-regex` takes the literal, and for a literal
    /// whose productions write no `prec` (`kk:t432-literal-before-regex`), the layout still takes
    /// the text at equal length, as the generated Bison scanner's layout rules do: a known gap,
    /// left as it was.
    fn wins_over_layout(&self) -> bool {
        matches!(self.item, Item::Terminal(_))
            && self.token_precedence_site.is_some()
            && self.precedence_conflict.is_none()
            && self.precedence == 0
    }

    /// Whether lexing may halt at a token this literal spells ([`Scanner::halt_at`]): a token
    /// production writes its own precedence for it, two productions give it two, or two tokens
    /// share the one they give it ([`Self::tied_at_one`]).
    fn may_halt(&self) -> bool {
        self.token_precedence_site.is_some()
            || self.precedence_conflict.is_some()
            || self.tied_at_one().is_some()
    }

    /// For a literal, the highest precedence its productions write it at in the order among
    /// literals of one text ([`literal_order`]), with the one token written there and whether a
    /// production of it writes `prec`; `None` for a regex, or when two tokens share the highest.
    ///
    /// Two productions that write one literal at two precedences give the lexer two tokens of
    /// equal length, and the one of the higher precedence is tried first (the K user manual,
    /// `prec` attribute): `literal-two-token-productions` (`kk:t430-literal-two-prec`) decides
    /// per-production for two token productions, and `literal-keyword-and-token-production`
    /// (`kk:t431-literal-keyword-and-token`) per-production-token for a keyword beside one,
    /// the keyword at the default zero. So the token is the top one's, and a production that
    /// writes the literal lower yields no token. Two tokens at the highest precedence are two
    /// tokens no precedence orders, of which the manual says the lexer chooses an arbitrary
    /// sort; neither row decides that, so no token is the top one.
    fn top_writing(&self) -> Option<(i32, &LiteralToken, bool)> {
        let (order, tokens) = self.writings.last_key_value()?;
        let mut tokens = tokens.iter();
        let (token, writing) = tokens.next()?;
        tokens
            .next()
            .is_none()
            .then_some((*order, token, writing.declared))
    }

    /// For a literal two productions give two precedences, the halt at a token it spells where
    /// two tokens share the highest precedence its productions write it at ([`Self::top_writing`]
    /// is `None`), which neither `literal-two-token-productions` nor
    /// `literal-keyword-and-token-production` orders; `None` otherwise.
    fn tie(&self) -> Option<HaltReason> {
        self.precedence_conflict.as_ref()?;
        self.tied_tokens()
    }

    /// For a literal its productions give one precedence, the halt at a token it spells where two
    /// tokens are written at it (two token productions of different sorts at one `prec`, or a
    /// keyword beside a token production without `prec`, both at the default zero in the order
    /// among literals of one text, [`literal_order`]); `None` otherwise.
    ///
    /// No other precedence is written, so no token is ranked below another, and both take the
    /// token ([`Scanner::admits`]): the lexer hands the parse both. The K user manual's lexer
    /// gives one, chosen arbitrarily (`prec` attribute), and `literal-two-token-productions`
    /// (`kk:t430-literal-two-prec`) and `literal-keyword-and-token-production`
    /// (`kk:t431-literal-keyword-and-token`) order only tokens of two precedences. So a parse
    /// that fails with both fails under each choice, and one that finds both readings reports the
    /// ambiguity, but one that succeeds has read the token as one of them, which may be the
    /// choice the lexer does not make: it stops ([`TokenLexing::TiedAtOnePrecedence`]).
    fn tied_at_one(&self) -> Option<HaltReason> {
        if self.precedence_conflict.is_some() {
            return None;
        }
        self.tied_tokens()
    }

    /// The halt at a token this literal spells where two or more tokens are written at the
    /// highest precedence its productions give it, naming the first production of each; `None`
    /// where one token is written there, or for a regex.
    fn tied_tokens(&self) -> Option<HaltReason> {
        let (order, tokens) = self.writings.last_key_value()?;
        (tokens.len() > 1).then(|| {
            let mut declarations = tokens
                .values()
                .map(|writing| writing.first.declaration(writing.first_declared))
                .collect::<Vec<_>>();
            declarations.sort();
            HaltReason::TiedTokens {
                literal: self.item.description(),
                precedence: *order,
                declarations,
            }
        })
    }

    /// Record that a production writes this literal as `token` at `order`
    /// ([`literal_order`]), writing `prec` or not (`declared`), as `declaration` reports the
    /// production, and update the precedence the token is taken at ([`Self::taken_at`]).
    fn record_writing(
        &mut self,
        token: LiteralToken,
        order: i32,
        declared: bool,
        declaration: &DeclarationSite,
    ) {
        self.writings
            .entry(order)
            .or_default()
            .entry(token)
            .or_insert_with(|| Writing {
                declared: false,
                first: declaration.clone(),
                first_declared: declared.then_some(order),
            })
            .declared |= declared;
        self.taken_at = self
            .precedence_conflict
            .as_ref()
            .and_then(|_| self.top_writing())
            .map(|(order, _, _)| order);
    }

    /// The order in which lexemes matching from one position win: the longer match, then a
    /// literal over a regex, then the higher precedence, then a lexeme of K's own rule syntax over
    /// one the definition declares, then the lexeme whose key is smaller.
    ///
    /// A literal is taken ahead of a regex that matches it at equal length, whatever their
    /// precedences: `kk:t432-literal-before-regex` (settled) for a literal whose productions
    /// write no `prec`, and, for a literal token production that writes `prec`, the registry
    /// rows `literal-own-prec-below-regex` (a regex at a higher precedence,
    /// `kk:t433-literal-own-prec-before-regex`), `literal-equal-prec-regex` (one at the same,
    /// `kk:t434-literal-equal-prec-regex`) and `literal-own-prec-in-rule-view` (either, where
    /// K's lexemes are in view, `kk:t435-literal-rule-view`), all decided literal-first. The
    /// prec order does not place a literal against a regex (`kk:t432-literal-before-regex` (5)),
    /// and against a regex at a lower precedence every reading gives the literal; so precedence
    /// orders a literal only against a literal of the same text.
    ///
    /// The K user manual (`prec` attribute) orders tokens by length and then precedence only, and
    /// says the lexer "chooses an arbitrary sort" among the rest. A rule is K text over the
    /// definition's syntax: its variables, labels, strings and cell names are K's, and a
    /// definition that declares a token of its own at a K lexeme's precedence (KORE's string
    /// syntax beside K's `String`) has not asked for K's to be read otherwise; a `prec` above K's
    /// is how it would. So a K lexeme wins over a definition's at equal length and precedence,
    /// where the arbitrary order would have read every K string of a rule as the definition's.
    /// Lexemes otherwise tied are ordered by key, which is arbitrary but fixed.
    fn wins_over(&self, end: usize, other: &Self, other_end: usize) -> Ordering {
        let literal = |lexeme: &Self| matches!(lexeme.item, Item::Terminal(_));
        end.cmp(&other_end)
            .then_with(|| literal(self).cmp(&literal(other)))
            .then_with(|| self.precedence.cmp(&other.precedence))
            .then_with(|| self.kernel.cmp(&other.kernel))
            .then_with(|| other.key.cmp(&self.key))
    }
}

/// Where a lexeme was declared, for the halts of lexing at a literal given two precedences and
/// at a literal token production's own precedence beside a regex ([`ParseError::LexingHalt`]);
/// the production's text is rendered only when a halt reports it.
#[derive(Clone, Debug)]
pub(super) struct DeclarationSite {
    pub(super) source: Option<String>,
    pub(super) location: Option<crate::definition::Location>,
    pub(super) production: ProductionText,
    /// Whether the production is a token production, or an ordinary one whose literals are its
    /// keywords.
    pub(super) token: bool,
    /// The production's sort.
    pub(super) sort: Sort,
}

impl DeclarationSite {
    /// The declaration as the refusal reports it, with the precedence the production declares
    /// (`None` when it writes no `prec`).
    fn declaration(&self, declared: Option<i32>) -> TokenPrecedenceDeclaration {
        TokenPrecedenceDeclaration {
            source: self.source.clone(),
            location: self.location,
            production: self.production.as_str().to_owned(),
            precedence: declared,
            token: self.token,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub(in crate::inner) struct Scanner {
    lexemes: Vec<Lexeme>,
    ids: BTreeMap<LexemeIdentity, usize>,
    // Invariant: every lexeme id is in exactly one of these: a nonempty terminal under its first
    // byte, any other lexeme (a regex, or an empty terminal) in `unindexed`.
    terminals_by_first_byte: BTreeMap<u8, Vec<usize>>,
    unindexed: Vec<usize>,
    /// The number of literal lexemes at which lexing may halt ([`Lexeme::may_halt`]).
    halting_literals: usize,
}

impl Scanner {
    /// Register the lexeme of a terminal or regex item, as a production of precedence
    /// `precedence` mentions it, and return its id; a nonterminal has none.
    ///
    /// A regex is one lexeme per precedence ([`LexemeIdentity`]). The scanner keys a literal by
    /// its text alone. Two productions that give one literal two precedences record the conflict
    /// on its lexeme, which keeps the first precedence, and the tokens the productions write
    /// ([`Lexeme::writings`]): the token at the highest precedence is the one the lexer gives
    /// (registry rows `literal-two-token-productions` and
    /// `literal-keyword-and-token-production`, decided per-production and per-production-token,
    /// [`Lexeme::top_writing`]), and only its productions take it ([`Self::admits`]). Where two
    /// tokens share the highest, lexing halts at a token the literal spells ([`Self::halt_at`],
    /// [`HaltReason::TiedTokens`]), taking no reading.
    pub(super) fn register(
        &mut self,
        item: &Item,
        precedence: Option<&str>,
        declaration: &DeclarationSite,
    ) -> Result<Option<usize>, ParseError> {
        let Some(key) = lexeme_key(item) else {
            return Ok(None);
        };
        let declared = precedence.is_some();
        let writing = matches!(item, Item::Terminal(terminal) if !terminal.is_empty()).then(|| {
            let token = if declaration.token {
                LiteralToken::Token(declaration.sort.clone())
            } else {
                LiteralToken::Keyword
            };
            (
                token,
                literal_order(declaration.token, precedence),
                declared && declaration.token,
            )
        });
        let precedence = token_precedence(item, precedence)?;
        let identity = LexemeIdentity::new(&key, precedence);
        let token_precedence_site = (declared
            && declaration.token
            && matches!(item, Item::Terminal(terminal) if !terminal.is_empty()))
        .then(|| declaration.clone());
        if let Some(existing) = self.ids.get(&identity).copied() {
            let halted = self.lexemes[existing].may_halt();
            let lexeme = &mut self.lexemes[existing];
            if lexeme.precedence != precedence && lexeme.precedence_conflict.is_none() {
                let mut declarations = vec![
                    lexeme
                        .declaration
                        .declaration(lexeme.declared.then_some(lexeme.precedence)),
                    declaration.declaration(declared.then_some(precedence)),
                ];
                declarations.sort();
                lexeme.precedence_conflict = Some(declarations);
            }
            // A literal some production writes `prec(N)` for has a written precedence, even where
            // another, without `prec`, gives it the same one by default.
            if lexeme.precedence == precedence {
                lexeme.declared |= declared;
            }
            lexeme.sorts.insert(declaration.sort.clone());
            if let Some((token, order, declared)) = writing {
                lexeme.record_writing(token, order, declared, declaration);
            }
            if lexeme.token_precedence_site.is_none() {
                lexeme.token_precedence_site = token_precedence_site;
            }
            if !halted && lexeme.may_halt() {
                self.halting_literals += 1;
            }
            return Ok(Some(existing));
        }
        if token_precedence_site.is_some() {
            self.halting_literals += 1;
        }

        let index = self.lexemes.len();
        self.ids.insert(identity, index);
        match item {
            Item::Terminal(terminal) if !terminal.is_empty() => self
                .terminals_by_first_byte
                .entry(terminal.as_bytes()[0])
                .or_default()
                .push(index),
            _ => self.unindexed.push(index),
        }
        self.lexemes.push(Lexeme {
            key,
            item: item.clone(),
            precedence,
            declared,
            kernel: false,
            declaration: declaration.clone(),
            token_precedence_site,
            precedence_conflict: None,
            sorts: BTreeSet::from([declaration.sort.clone()]),
            writings: writing
                .map(|(token, order, declared)| {
                    let writing = Writing {
                        declared,
                        first: declaration.clone(),
                        first_declared: declared.then_some(order),
                    };
                    BTreeMap::from([(order, BTreeMap::from([(token, writing)]))])
                })
                .unwrap_or_default(),
            taken_at: None,
        });
        Ok(Some(index))
    }

    /// Every regex lexeme, as a diagnostic spells it, with its precedence and the sorts of the
    /// productions that registered it.
    #[cfg(test)]
    pub(super) fn regex_lexemes(&self) -> BTreeSet<(String, i32, Vec<String>)> {
        self.lexemes
            .iter()
            .filter(|lexeme| matches!(lexeme.item, Item::Regex { .. }))
            .map(|lexeme| {
                (
                    lexeme.item.description(),
                    lexeme.precedence,
                    lexeme.sorts.iter().map(|sort| sort.name.clone()).collect(),
                )
            })
            .collect()
    }

    /// Whether lexing with this scanner may halt ([`Self::halt_at`]): a literal that a token
    /// production writes its own precedence for, or that two productions give two precedences,
    /// is among its lexemes. A scanner without one never halts, so a parse need not walk its
    /// token stream for a halt.
    pub(super) fn may_halt(&self) -> bool {
        self.halting_literals > 0
    }

    /// Why lexing stops at the token `position..end` of `input`, the scanner's winner at
    /// `position`, judged in `view`; `None` when it does not.
    ///
    /// A literal whose productions write no `prec` is taken ahead of every regex that matches it
    /// at equal length (`kk:t432-literal-before-regex`, settled), and krust's default precedence
    /// for it is that reading ([`token_precedence`]). A literal token production that writes
    /// `prec(p)` is another case: K's text does not settle whether such a literal is still taken
    /// ahead of a regex of equal length or is ordered by `p` as a token production
    /// (`kk:t433-literal-own-prec-before-regex`, a regex at a higher precedence,
    /// `kk:t434-literal-equal-prec-regex`, at the same one, and `kk:t435-literal-rule-view`,
    /// either where K's lexemes are in view, all unsettled). KCore's registry decides their rows,
    /// `literal-own-prec-below-regex`, `literal-equal-prec-regex` and
    /// `literal-own-prec-in-rule-view`, literal-first, and the scanner takes it
    /// ([`Lexeme::wins_over`]): the literal is the winner, and no such token stops lexing. The
    /// parse records the reading of each row whose case the token stands in
    /// ([`TokenLexing::Readings`]), a regex lexeme at a precedence above `p`, or at `p`,
    /// matching the same text at the same length: in a program view, `literal-own-prec-below-regex`
    /// above and `literal-equal-prec-regex` at `p`; in a rule or configuration view,
    /// `literal-own-prec-in-rule-view` above and `literal-equal-prec-regex` at `p` with none
    /// above (`kk:t435-literal-rule-view` (4), (5)). Under both readings a regex at a lower precedence gives the
    /// literal, and a regex whose match from there is longer wins by length, so neither is
    /// recorded. A `prec` written on an ordinary production is ignored (`kk:t436-nontoken-prec`,
    /// settled), so its keywords write none.
    ///
    /// A regex lexeme competes only where some production of it is in `view`: one whose
    /// productions are all of `unruled` sorts (K's `#LowerId` and `#UpperId` in a program grammar
    /// whose view the ruling leaves open, [`super::Grammar`]'s `unruled_halt_sorts`) is passed
    /// over, so no record rests on a lexeme the view may not hold; the literal wins over it
    /// whether or not the view holds it.
    ///
    /// A literal two productions give two precedences (`kk:t430-literal-two-prec`, two token
    /// productions, and `kk:t431-literal-keyword-and-token`, a keyword beside one) lexes as the
    /// token written at the highest of them ([`Lexeme::top_writing`]), the decided defaults
    /// per-production and per-production-token of the rows `literal-two-token-productions` and
    /// `literal-keyword-and-token-production`, and only the productions that write it there take
    /// it ([`Self::admits`]). In a program view the parse records the reading of each row whose
    /// pairing stands between the token taken and one a lower production writes: two token
    /// productions, or a keyword and a token production. Under per-production-token the top
    /// token, tried before the keyword, stands ahead of every regex the keyword does
    /// (`kk:t431-literal-keyword-and-token` (4)), which is literal-first; a top token production
    /// that writes `prec(p)` beside a regex at `p` or above records literal-first as above. Where
    /// two tokens share the highest precedence, which neither row orders, lexing stops at the
    /// token ([`HaltReason::TiedTokens`]), and its headline names the row of the tied pairing.
    /// Where they share the one precedence the literal's productions give it, both take the
    /// token, and a parse that reads it stops with that halt if it succeeds
    /// ([`TokenLexing::TiedAtOnePrecedence`], [`Lexeme::tied_at_one`]).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn halt_at(
        &self,
        layout: &Layout,
        input: &str,
        position: usize,
        end: usize,
        winner: usize,
        view: LexingView,
        unruled: &BTreeSet<Sort>,
    ) -> Option<TokenLexing> {
        let (literal_index, literal) = self.literal_at(input, position, end)?;
        // The scanner takes a literal ahead of a regex of equal length ([`Lexeme::wins_over`]),
        // and a literal of the same text is the same lexeme, so the literal is the winner.
        debug_assert_eq!(
            winner, literal_index,
            "a literal wins over a regex of its length"
        );
        let mut readings = Vec::new();
        // The precedence a literal token production that writes `prec` gives the token taken.
        let written = if literal.precedence_conflict.is_some() {
            if let Some(tie) = literal.tie() {
                return Some(TokenLexing::Halt(tie));
            }
            let (order, top, declared) = literal.top_writing()?;
            let lower = || {
                literal
                    .writings
                    .range(..order)
                    .flat_map(|(_, tokens)| tokens.keys())
            };
            let top_token = matches!(top, LiteralToken::Token(_));
            if top_token && lower().any(|token| matches!(token, LiteralToken::Token(_))) {
                readings.push(ParameterReading {
                    parameter: LITERAL_TWO_TOKEN_PRODUCTIONS,
                    reading: PER_PRODUCTION,
                });
            }
            if lower().any(|token| matches!(token, LiteralToken::Token(_)) != top_token) {
                readings.push(ParameterReading {
                    parameter: LITERAL_KEYWORD_AND_TOKEN_PRODUCTION,
                    reading: PER_PRODUCTION_TOKEN,
                });
            }
            (top_token && declared).then_some(order)
        } else {
            literal
                .token_precedence_site
                .as_ref()
                .map(|_| literal.precedence)
        };
        if let Some(written) = written {
            let mut competing = self
                .unindexed
                .iter()
                .map(|index| &self.lexemes[*index])
                .filter(|lexeme| {
                    matches!(lexeme.item, Item::Regex { .. })
                        && lexeme.precedence >= written
                        && lexeme.sorts.iter().any(|sort| !unruled.contains(sort))
                        && match_lexeme(&lexeme.item, input, position) == Some(end)
                })
                .map(|lexeme| lexeme.precedence)
                .collect::<BTreeSet<_>>();
            // A layout regex, a token production of `#Layout` at the default zero, that matches
            // the token's text at its whole length competes as any regex does
            // ([`Lexeme::wins_over_layout`]).
            if written <= 0 && layout.matches_whole(input, position, end) {
                competing.insert(0);
            }
            // Where K's lexemes are in view, a regex above the literal's precedence is the
            // pairing of `kk:t435-literal-rule-view`, whose row is
            // `literal-own-prec-in-rule-view`; one at that precedence, with none above, is
            // `kk:t434-literal-equal-prec-regex`'s pairing there (`kk:t435-literal-rule-view`
            // (4), (5)).
            let above = competing.last() > Some(&written);
            if above {
                readings.push(ParameterReading {
                    parameter: if view == LexingView::RuleOrConfiguration {
                        LITERAL_OWN_PREC_IN_RULE_VIEW
                    } else {
                        LITERAL_OWN_PREC_BELOW_REGEX
                    },
                    reading: LITERAL_FIRST,
                });
            }
            if competing.contains(&written)
                && !(above && view == LexingView::RuleOrConfiguration)
            {
                readings.push(ParameterReading {
                    parameter: LITERAL_EQUAL_PREC_REGEX,
                    reading: LITERAL_FIRST,
                });
            }
        }
        if let Some(halt) = literal.tied_at_one() {
            return Some(TokenLexing::TiedAtOnePrecedence { halt, readings });
        }
        (!readings.is_empty()).then_some(TokenLexing::Readings(readings))
    }

    /// Whether a production that writes the literal or regex of lexeme `lexeme` at `order` in the
    /// order among literals of one text ([`literal_order`]) takes the token: always, unless the
    /// lexeme is a literal two productions give two precedences whose token is the one written at
    /// a higher precedence ([`Lexeme::taken_at`]). `order` is `None` for a production krust adds
    /// that only reads a literal the text's productions write ([`Self::register_shared`]), which
    /// states nothing of how the literal lexes and takes the token whichever production's it is.
    pub(super) fn admits(&self, lexeme: usize, order: Option<i32>) -> bool {
        match (self.lexemes[lexeme].taken_at, order) {
            (Some(taken_at), Some(order)) => taken_at == order,
            _ => true,
        }
    }

    /// The literal lexeme that spells `input[position..end]`, with its id, when lexing may halt
    /// at it.
    fn literal_at(&self, input: &str, position: usize, end: usize) -> Option<(usize, &Lexeme)> {
        input
            .as_bytes()
            .get(position)
            .and_then(|byte| self.terminals_by_first_byte.get(byte))
            .into_iter()
            .flatten()
            .map(|index| (*index, &self.lexemes[*index]))
            .find(|(_, lexeme)| {
                lexeme.may_halt() && match_lexeme(&lexeme.item, input, position) == Some(end)
            })
    }

    /// Why lexing stops where the layout `layout` wins at `position`, ending at `end`: a literal
    /// token production that writes its own precedence `p` below zero spells the same text, and
    /// a layout regex, a token production of `#Layout` at the default zero, matches it at its
    /// whole length (`kk:t433-literal-own-prec-before-regex`). The registry row
    /// `literal-own-prec-below-regex` decides literal-first, which would give the literal; the
    /// scanner gives the layout the text, so lexing stops there rather than read it against the
    /// default (ticket `krust-rel51-pending-literal-own-prec-below-regex`). At `p` zero the
    /// literal wins over the layout ([`Lexeme::wins_over_layout`]), so the layout never wins
    /// there; above zero the layout takes the text and lexing goes on (a known gap, where every
    /// reading gives the literal). A literal two productions give two precedences stops there
    /// too: at two tokens that
    /// share the highest precedence as it does everywhere ([`HaltReason::TiedTokens`]), and
    /// otherwise because the scanner gives the layout a text the decided defaults give the top
    /// token ([`HaltReason::TwoPrecedences`]).
    pub(super) fn halt_at_layout(
        &self,
        layout: &Layout,
        input: &str,
        position: usize,
        end: usize,
        view: LexingView,
    ) -> Option<HaltReason> {
        let (_, literal) = self.literal_at(input, position, end)?;
        if let Some(tie) = literal.tie() {
            return Some(tie);
        }
        if let Some(declarations) = &literal.precedence_conflict {
            return Some(HaltReason::TwoPrecedences {
                literal: literal.item.description(),
                declarations: declarations.clone(),
            });
        }
        let literal_site = literal.token_precedence_site.as_ref()?;
        if literal.precedence >= 0 {
            return None;
        }
        let regex = layout
            .patterns
            .iter()
            .filter(|rule| match_k_regex(&rule.regex, input, position) == Some(end))
            .min_by(|left, right| left.regex.canonical.cmp(&right.regex.canonical))?;
        let description = format!("r{:?}", regex.regex.canonical);
        Some(HaltReason::BesideRegex {
            view,
            literal_declaration: literal_site.declaration(Some(literal.precedence)),
            regex_declaration: TokenPrecedenceDeclaration {
                source: None,
                location: None,
                production: format!("syntax #Layout ::= {description}"),
                precedence: None,
                token: true,
            },
            regex: description,
        })
    }

    /// The lexeme of `item` for a production that krust adds to a grammar and that declares no
    /// precedence of its own, only reading a literal the grammar's other productions write: the
    /// lexeme those productions registered for the literal, whatever precedence they gave it;
    /// `item` is registered at its default precedence only when it is no literal or no
    /// production has written it yet.
    ///
    /// Such a production (a `#CellName` reading of a terminal, a record production over its
    /// source production's terminals) is krust's construction and states nothing about how its
    /// literal lexes. Registering its literal at the default precedence would give the literal a
    /// precedence no text wrote, and, where the text gave it another, halt lexing at it
    /// ([`HaltReason::TwoPrecedences`]) over a mention the text does not hold; sharing the lexeme
    /// leaves the literal exactly as the text orders it.
    pub(super) fn register_shared(
        &mut self,
        item: &Item,
        declaration: &DeclarationSite,
    ) -> Result<Option<usize>, ParseError> {
        if let Item::Terminal(terminal) = item
            && let Some(existing) = self.terminal_lexeme_id(terminal)
        {
            return Ok(Some(existing));
        }
        let id = self.register(item, None, declaration)?;
        // The production writes no token of the literal in the order among literals of one text
        // ([`Lexeme::writings`]): a token the text's productions write later is not tied with it
        // ([`Lexeme::tied_at_one`]).
        if let Some(id) = id {
            self.lexemes[id].writings.clear();
        }
        Ok(id)
    }

    /// Mark the lexeme of `item` at `precedence`, as [`Self::register`] reads them, as one of K's
    /// own rule syntax, which wins over a definition's lexeme at equal length and precedence
    /// ([`Lexeme::wins_over`]). A definition token with the same regex at the same precedence is
    /// the same lexeme (the domains `String` and K's `KString`), so it stays marked whichever
    /// registered it first.
    pub(super) fn mark_kernel(
        &mut self,
        item: &Item,
        precedence: Option<&str>,
    ) -> Result<(), ParseError> {
        let Some(key) = lexeme_key(item) else {
            return Ok(());
        };
        let identity = LexemeIdentity::new(&key, token_precedence(item, precedence)?);
        if let Some(index) = self.ids.get(&identity).copied() {
            self.lexemes[index].kernel = true;
        }
        Ok(())
    }

    /// The end of the scanner's winning token at `position` when that token is lexeme `target`.
    pub(super) fn matches(
        &self,
        layout: &Layout,
        target: usize,
        input: &str,
        position: usize,
        cached: &mut ScanCacheEntry,
    ) -> Option<usize> {
        self.winner(layout, input, position, cached)
            .and_then(|winner| match winner {
                ScanWinner::Token { lexeme, end } if lexeme == target => Some(end),
                _ => None,
            })
    }

    /// Whether lexeme `lexeme` matches `input` from `position` to exactly `end`, whichever lexeme
    /// wins there.
    pub(super) fn matches_text(
        &self,
        lexeme: usize,
        input: &str,
        position: usize,
        end: usize,
    ) -> bool {
        match_lexeme(&self.lexemes[lexeme].item, input, position) == Some(end)
    }

    /// Lexeme `lexeme` as a diagnostic names it: its spelling and its precedence. A literal
    /// whose productions write no `prec` is said to be one, which `kk:t432-literal-before-regex`
    /// (settled) takes ahead of every regular expression that matches it at equal length.
    pub(super) fn lexeme_description(&self, lexeme: usize) -> String {
        let lexeme = &self.lexemes[lexeme];
        match (&lexeme.item, lexeme.declared) {
            (Item::Terminal(_), false) => format!(
                "{} (a literal without prec, which kk:t432-literal-before-regex takes ahead of \
                 every equal-length regex)",
                lexeme.item.description()
            ),
            (item, _) => format!("{} (prec({}))", item.description(), lexeme.precedence),
        }
    }

    /// The lexeme of the literal terminal `terminal`, when a production registered it. A regex is
    /// one lexeme per precedence, so a production's own regex lexemes are its `item_lexeme_ids`.
    // IDs belong to this scanner and remain stable across append-only registration and clones.
    pub(super) fn terminal_lexeme_id(&self, terminal: &str) -> Option<usize> {
        self.ids
            .get(&LexemeIdentity::Terminal(terminal.to_owned()))
            .copied()
    }

    /// The token or layout that wins at `position`: the longer match, and at equal length the
    /// layout, unless the token is a literal token production's literal at its own `prec(0)`
    /// ([`Lexeme::wins_over_layout`]).
    pub(super) fn winner(
        &self,
        layout: &Layout,
        input: &str,
        position: usize,
        cached: &mut ScanCacheEntry,
    ) -> Option<ScanWinner> {
        match cached {
            Some(winner) => *winner,
            None => {
                measure::bump(Counter::ParserScannerWinnerComputations);
                // A terminal matches only where the input continues with its first byte, so only
                // that byte's terminals are attempted. The comparison below orders distinct
                // lexemes strictly (their keys differ, or, for one regex, their precedences), so
                // the maximum does not depend on the order in which candidates are attempted.
                let terminals = input
                    .as_bytes()
                    .get(position)
                    .and_then(|byte| self.terminals_by_first_byte.get(byte))
                    .map_or(&[][..], Vec::as_slice);
                let token = terminals
                    .iter()
                    .chain(&self.unindexed)
                    .map(|index| (*index, &self.lexemes[*index]))
                    .filter_map(|(index, lexeme)| {
                        match_lexeme(&lexeme.item, input, position).map(|end| (index, lexeme, end))
                    })
                    .max_by(|(_, left, left_end), (_, right, right_end)| {
                        left.wins_over(*left_end, right, *right_end)
                    })
                    .map(|(index, _, end)| (index, end));
                let winner = match (layout.longest_match(input, position), token) {
                    (Some(layout_end), Some((lexeme, token_end)))
                        if token_end > layout_end
                            || (token_end == layout_end
                                && self.lexemes[lexeme].wins_over_layout()) =>
                    {
                        Some(ScanWinner::Token {
                            lexeme,
                            end: token_end,
                        })
                    }
                    (Some(end), _) => Some(ScanWinner::Layout { end }),
                    (None, Some((lexeme, end))) => Some(ScanWinner::Token { lexeme, end }),
                    (None, None) => None,
                };
                *cached = Some(winner);
                winner
            }
        }
    }

    #[cfg(test)]
    pub(in crate::inner) fn winner_description(&self, input: &str) -> Option<String> {
        self.lexemes
            .iter()
            .filter_map(|lexeme| {
                match_lexeme(&lexeme.item, input, 0)
                    .and_then(|end| (end == input.len()).then_some((lexeme, end)))
            })
            .max_by(|(left, left_end), (right, right_end)| {
                left.wins_over(*left_end, right, *right_end)
            })
            .map(|(lexeme, _)| lexeme.item.description())
    }
}

pub(super) fn compile_item(
    item: &ProductionItem,
    lexical: &BTreeMap<String, KRegex>,
) -> Result<Item, ParseError> {
    match item {
        ProductionItem::NonTerminal { sort, .. } => Ok(Item::NonTerminal(sort.clone())),
        ProductionItem::Terminal(terminal) => Ok(Item::Terminal(terminal.clone())),
        ProductionItem::RegexTerminal { regex } => Ok(Item::Regex {
            source: regex.clone(),
            regex: compile_k_regex(regex, lexical)?,
        }),
    }
}

/// The regex of a token production, compiled as the scanners compile it, to tell whether a text
/// is one of its tokens.
#[derive(Clone, Debug)]
pub(crate) struct TokenRegex(CompiledKRegex);

impl TokenRegex {
    /// `source` with the named lexical declarations `lexical` expanded, or `None` when it is no
    /// valid token regex (the regex checks report that).
    pub(crate) fn compile(source: &str, lexical: &BTreeMap<String, KRegex>) -> Option<Self> {
        compile_k_regex(source, lexical).ok().map(Self)
    }

    /// Whether `text`, as a whole text of its own, is one token of this regex. The start of the
    /// text starts a line and its end is no line end, so a `$`-anchored regex matches no text.
    pub(crate) fn matches_whole(&self, text: &str) -> bool {
        match_k_regex(&self.0, text, 0) == Some(text.len())
    }

    /// Whether this regex can match the literal `literal` at its whole length somewhere the
    /// literal stands in a text: unlike [`Self::matches_whole`], a `$`-anchored regex counts when
    /// it reads the literal at a line end. The Bison exporter decides by it which literals its
    /// generated scanner halts at, where the in-process scanner decides at each token
    /// (`Scanner::halt_at`). KORE emission decides by it whether a token production of a sort
    /// can read a `#token` text of that sort (`module_to_kore::token_readings`).
    pub(crate) fn matches_literal(&self, literal: &str) -> bool {
        regex_matches_literal(&self.0, literal)
    }
}

impl CompiledKRegex {
    /// The Rust regex syntax this regex compiles to, after named references are expanded.
    pub(super) fn rust_body(&self) -> &str {
        &self.rust_body
    }

    /// Whether the regex may match the empty string somewhere: its shortest match has length
    /// zero, whatever its line anchors require of the surroundings.
    pub(super) fn may_match_empty(&self) -> bool {
        regex_automata::util::syntax::parse(&self.rust_body)
            .map_or(true, |hir| hir.properties().minimum_len() == Some(0))
    }
}

fn compile_k_regex(
    source: &str,
    lexical: &BTreeMap<String, KRegex>,
) -> Result<CompiledKRegex, ParseError> {
    let parsed = parse_regex(source).map_err(|error| ParseError::InvalidRegex {
        regex: source.to_owned(),
        message: error.to_string(),
    })?;
    let canonical = parsed.to_canonical_string();
    let expanded = KRegex {
        start_line: parsed.start_line,
        start_of_input: parsed.start_of_input,
        body: expand_regex_body(&parsed.body, lexical, &mut Vec::new())?,
        end_line: parsed.end_line,
    };
    let flex = expanded
        .to_flex_pattern()
        .map_err(|error| ParseError::InvalidRegex {
            regex: source.to_owned(),
            message: error.to_string(),
        })?;
    let pattern = compile_longest_regex(&flex.body, flex.end_line, source)?;
    Ok(CompiledKRegex {
        canonical,
        rust_body: flex.body,
        pattern,
        start_line: flex.start_line,
        start_of_input: flex.start_of_input,
        end_line: flex.end_line,
    })
}

fn compile_longest_regex(
    source: &str,
    end_line: bool,
    reported_source: &str,
) -> Result<LongestRegex, ParseError> {
    // Matched anchored at a position of the whole text (see `match_k_regex`), so the line end
    // after the body sees the characters before it.
    let pattern = if end_line {
        format!(r"(?:{source}){}", lines::line_end_regex())
    } else {
        format!(r"(?:{source})")
    };
    // Every module grammar of a run compiles the same lexeme and layout patterns again, so the
    // compiled regexes are shared within the process. A compiled regex is a function of the
    // pattern text and of the builder configuration; the configuration below is the same constant
    // for every call (no syntax, size-limit or engine option is set besides the match kind), so
    // the pattern text alone is the key, and an entry is the regex this call would build. A clone
    // shares the immutable automaton and gets its own search cache, which holds no match
    // results, so a shared regex matches exactly as a freshly built one. Only successful builds
    // are stored: a pattern that fails is built again by each grammar that compiles it, and each
    // reports the error under its own `reported_source`, as without the cache. An option added
    // to the builder must be added to the key.
    static COMPILED: Mutex<BTreeMap<String, LongestRegex>> = Mutex::new(BTreeMap::new());
    if let Some(regex) = COMPILED
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .get(&pattern)
    {
        return Ok(regex.clone());
    }
    let regex = LongestRegex::builder()
        .configure(LongestRegex::config().match_kind(MatchKind::All))
        .build(&pattern)
        .map_err(|error| ParseError::InvalidRegex {
            regex: reported_source.to_owned(),
            message: error.to_string(),
        })?;
    COMPILED
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .entry(pattern)
        .or_insert_with(|| regex.clone());
    Ok(regex)
}

fn lexeme_key(item: &Item) -> Option<LexemeKey> {
    match item {
        Item::NonTerminal(_) => None,
        Item::Terminal(value) => Some(LexemeKey::Terminal(value.clone())),
        Item::Regex { regex, .. } => Some(LexemeKey::Regex(regex.canonical.clone())),
    }
}

/// The precedence a production gives its lexeme `item`: the production's `prec(N)` when it
/// declares one, otherwise the largest precedence (`i32::MAX`) for a literal terminal and 0 for a
/// regex.
///
/// A literal's default takes it ahead of every regex that matches it at equal length, whatever
/// the regex's precedence: a literal whose production writes no `prec`, a keyword (`if` beside an
/// identifier regex) or a literal token, is taken ahead of such a regex
/// (`kk:t432-literal-before-regex`, settled: the manual's keyword `underbar` beside `#LowerId` at
/// `prec(2)`, and `domains.md`'s rule `notBool true => false` with `Bool ::= "true" [token]`
/// beside `#LowerId`). A literal whose production writes `prec(N)` is ordered at `N`, exactly as
/// a regex is. Whether that is how a literal token production that writes `prec(N)` stands
/// against a regex of a higher or the same precedence that matches it at equal length is open
/// (`kk:t433-literal-own-prec-before-regex` and `kk:t434-literal-equal-prec-regex`, both
/// unsettled): a parse that meets such a token stops there, taking no reading
/// ([`Scanner::halt_at`], [`ParseError::LexingHalt`]), and against a regex at a lower precedence
/// both readings give the literal, as the order at `N` does. A `prec` written on an ordinary
/// production is ignored, `prec(_)` having the type `token` (`kk:t436-nontoken-prec`, settled):
/// the grammar passes such a production no precedence ([`crate::definition::Attributes::token_precedence`]),
/// so its keywords are literals that write none, at the default above.
///
/// The rule grammar, which parses rules, contexts and claims, and the configuration grammar add
/// K's own lexemes (`add_builtin_tokens`): `#LowerId` and `#UpperId` at `prec(2)`, `KLabel`'s
/// regex and `#KVariable` at `prec(1)`, `KConfigVar`, `KString` and the backquoted `KLabel` at 0,
/// and in a configuration `#CellName` at `prec(1)`, exactly the lexemes K's text puts in those
/// views beside the module's (`kk:t437-lexemes-in-rule-view`, settled). There the open point
/// reaches a literal a sentence writes (`kk:t435-literal-rule-view`), and the parse stops at it as
/// a program parse does. Known gap: the parse of a context alias is not ruled, and keeps this
/// order without the halt.
///
/// The program grammar of a main syntax module whose imports reach `ID-SYNTAX` publicly holds
/// `Id`'s regex at `prec(1)` and `#LowerId` and `#UpperId` at `prec(2)` through
/// `ID-SYNTAX-PROGRAM-PARSING`, as K's text has it (`kk:t438-id-syntax-program-view`, settled for
/// `Id`), and a program parse records literal-first against them there. Known gaps, kept on
/// purpose: a reach of `ID-SYNTAX` only through a private import and the program view of a module
/// reaching `KVAR-SYNTAX` are not ruled; krust's program grammar holds those companions there all
/// the same, the literal is taken ahead of their lexemes as of every regex of its length, and no
/// record rests on them (`programs::program_lexeme_view`), while the module's own regexes still
/// count.
///
/// Every production of the text that
/// mentions a lexeme declares its precedence this way, explicitly or by default; a production
/// krust adds that only reads a literal of the text declares none and shares its lexeme
/// ([`Scanner::register_shared`]). A regex at two precedences is two lexemes
/// ([`LexemeIdentity`]); a literal two productions order differently, whatever their order in
/// the grammar, lexes as the token written at the highest precedence in the order among literals
/// ([`literal_order`]; `kk:t430-literal-two-prec` and `kk:t431-literal-keyword-and-token`,
/// decided per-production and per-production-token): [`Scanner::register`] records it, and lexing
/// halts at a token the literal spells only where two tokens share the highest precedence
/// ([`HaltReason::TiedTokens`]) or the layout spells it ([`Scanner::halt_at_layout`]).
fn token_precedence(item: &Item, precedence: Option<&str>) -> Result<i32, ParseError> {
    let Some(value) = precedence else {
        return Ok(if matches!(item, Item::Terminal(_)) {
            i32::MAX
        } else {
            0
        });
    };
    value
        .parse()
        .map_err(|_| ParseError::InvalidTokenPrecedence {
            value: value.to_owned(),
        })
}

fn match_lexeme(item: &Item, input: &str, position: usize) -> Option<usize> {
    match item {
        Item::Terminal(terminal) => input[position..]
            .starts_with(terminal)
            .then_some(position + terminal.len()),
        Item::Regex { regex, .. } => match_k_regex(regex, input, position),
        Item::NonTerminal(_) => None,
    }
}

/// Whether `regex` matches `literal` at the literal's whole length where the literal stands in a
/// text: matched by the scanner's own matcher from the start of `literal`, which starts a line,
/// and, for a `$`-anchored regex, followed by a line end, so that an anchored regex that can read
/// the literal at the start or the end of a line counts. A match that ends before the literal's
/// end, or one that only a longer text gives, is no match of the literal.
fn regex_matches_literal(regex: &CompiledKRegex, literal: &str) -> bool {
    let input = if regex.end_line {
        format!("{literal}\n")
    } else {
        literal.to_owned()
    };
    match_k_regex(regex, &input, 0) == Some(literal.len())
}

fn match_k_regex(regex: &CompiledKRegex, input: &str, position: usize) -> Option<usize> {
    if regex.start_of_input && position != 0 {
        return None;
    }
    if regex.start_line && !lines::starts_line(input, position) {
        return None;
    }
    let found = regex
        .pattern
        .search(&Input::new(input).range(position..).anchored(Anchored::Yes))?;
    if !regex.end_line {
        return Some(found.end());
    }
    // An end-anchored pattern's match ends with the line terminator after the token: the first in
    // table order that the match ends with, since a terminator precedes its suffixes and a `\n`
    // after a `\r` belongs to the `\r\n` it completes.
    let matched = &input[position..found.end()];
    let terminator = lines::LINE_TERMINATORS
        .into_iter()
        .find(|terminator| matched.ends_with(terminator))
        .expect("an end-anchored match ends with a line terminator");
    Some(found.end() - terminator.len())
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use crate::{definition::Sentence, outer};

    use super::*;

    fn declaration(terminal: &str) -> DeclarationSite {
        DeclarationSite {
            source: None,
            location: None,
            production: ProductionText::rendered(format!("syntax S ::= {terminal:?}")),
            token: false,
            sort: Sort::new("S"),
        }
    }

    fn semantic_winner(
        scanner: &Scanner,
        input: &str,
        position: usize,
    ) -> Option<(Option<LexemeKey>, usize)> {
        match scanner.winner(&Layout::disabled(), input, position, &mut None) {
            Some(ScanWinner::Layout { end }) => Some((None, end)),
            Some(ScanWinner::Token { lexeme, end }) => {
                Some((Some(scanner.lexemes[lexeme].key.clone()), end))
            }
            None => None,
        }
    }

    /// At equal length and precedence a lexeme of K's own rule syntax wins over a definition's,
    /// whichever key is smaller and whichever registered first; a definition token with K's
    /// regex is K's lexeme (the domains `String` and `KString`) in either order.
    #[test]
    fn a_kernel_lexeme_wins_a_tie_with_a_definition_lexeme() {
        let item =
            |regex: &str| compile_item(&ProductionItem::regex(regex), &BTreeMap::new()).unwrap();
        let kernel = "[a-z]+";
        let definitions = ["([a-z])+[a-z]*", "[a-z]+z*", "z*[a-z]+", "(a|[a-z])+"];
        let key = |regex: &str| lexeme_key(&item(regex)).unwrap();
        // Keys on both sides of the kernel's, so neither outcome is the key order's.
        assert!(definitions.iter().any(|regex| key(regex) < key(kernel)));
        assert!(definitions.iter().any(|regex| key(regex) > key(kernel)));
        let winner =
            |scanner: &Scanner| semantic_winner(scanner, "kseq", 0).and_then(|(key, _)| key);
        for definition in definitions {
            for definition_first in [false, true] {
                for shared in [false, true] {
                    let mut scanner = Scanner::default();
                    let add_definition = |scanner: &mut Scanner| {
                        scanner
                            .register(&item(definition), None, &declaration(definition))
                            .unwrap();
                        if shared {
                            scanner
                                .register(&item(kernel), None, &declaration(kernel))
                                .unwrap();
                        }
                    };
                    if definition_first {
                        add_definition(&mut scanner);
                    }
                    scanner
                        .register(&item(kernel), None, &declaration(kernel))
                        .unwrap();
                    scanner.mark_kernel(&item(kernel), None).unwrap();
                    if !definition_first {
                        add_definition(&mut scanner);
                    }
                    assert_eq!(
                        winner(&scanner),
                        Some(key(kernel)),
                        "{definition}, definition first: {definition_first}, shared: {shared}"
                    );
                }
            }
        }
    }

    proptest! {
        #[test]
        fn scanner_winners_do_not_depend_on_registration_order(
            lexemes in prop::collection::btree_set("[abc]{1,3}", 1..8),
            order_keys in prop::collection::vec(any::<u8>(), 1..8),
            input in "[abc]{0,16}",
        ) {
            let canonical = lexemes.into_iter().collect::<Vec<_>>();
            let mut reordered = canonical.clone();
            reordered.sort_by_key(|terminal| {
                let index = canonical.binary_search(terminal).unwrap();
                (order_keys[index % order_keys.len()], index)
            });

            let scanner = |terminals: &[String]| {
                let mut scanner = Scanner::default();
                for terminal in terminals {
                    let item = Item::Terminal(terminal.clone());
                    scanner.register(&item, None, &declaration(terminal)).unwrap();
                }
                scanner
            };
            let canonical = scanner(&canonical);
            let reordered = scanner(&reordered);
            for position in 0..=input.len() {
                prop_assert_eq!(
                    semantic_winner(&canonical, &input, position),
                    semantic_winner(&reordered, &input, position),
                    "position {}",
                    position,
                );
            }
        }
    }

    #[test]
    fn regex_line_anchors_are_part_of_the_lexeme_identity() {
        let key = |regex: &str| {
            lexeme_key(&compile_item(&ProductionItem::regex(regex), &BTreeMap::new()).unwrap())
                .unwrap()
        };
        let keys = ["a", "^a", r"\Aa", "a$", "^a$", r"\Aa$"].map(key);
        for (index, left) in keys.iter().enumerate() {
            for right in &keys[index + 1..] {
                assert_ne!(left, right);
            }
        }
        assert_eq!(key("^(a)$"), key("^a$"));
        assert_eq!(key(r"\A(a)$"), key(r"\Aa$"));
    }

    #[test]
    fn invalid_regexes_retain_their_source() {
        assert!(matches!(
            compile_item(&ProductionItem::regex("("), &BTreeMap::new()),
            Err(ParseError::InvalidRegex { regex, .. }) if regex == "("
        ));
    }

    /// The scanners use `DEFAULT_LAYOUT` where a definition declares no layout, and the prelude
    /// declares the same layout as module `DEFAULT-LAYOUT`, so the two must be one layout.
    #[test]
    fn the_default_layout_is_the_default_layout_module_of_the_prelude() {
        let text =
            outer::extract_fenced_k_code(include_str!("../../../builtin/kast.md"), "k").unwrap();
        let file = outer::parse("kast.md", &text).unwrap();
        let module = file
            .modules
            .iter()
            .find(|module| module.name == "DEFAULT-LAYOUT")
            .unwrap();
        let regexes = module
            .sentences
            .iter()
            .flat_map(|sentence| match sentence {
                outer::Sentence::Syntax(outer::SyntaxDeclaration {
                    body: outer::SyntaxBody::Productions(blocks),
                    ..
                }) => blocks.as_slice(),
                _ => &[],
            })
            .flat_map(|block| &block.productions)
            .flat_map(|production| &production.items)
            .map(|item| match item {
                outer::ProductionItem::Regex(regex) => regex.as_str(),
                other => panic!("DEFAULT-LAYOUT holds a non-regex item {other:?}"),
            })
            .collect::<Vec<_>>();

        assert_eq!(regexes, DEFAULT_LAYOUT);
    }

    /// A line comment ends where its line does: at every line terminator a location counts, so
    /// the text after the terminator is scanned again, not swallowed by the comment.
    #[test]
    fn the_default_line_comment_ends_at_every_line_terminator() {
        let layout = Layout::default();
        for terminator in lines::LINE_TERMINATORS {
            let input = format!("// a\u{2027}é{terminator}b");
            assert_eq!(
                layout.longest_match(&input, 0),
                Some(input.len() - terminator.len() - 1),
                "{terminator:?}"
            );
        }
        let unterminated = "// a\u{2027}é\u{86}\u{e}b";
        assert_eq!(
            layout.longest_match(unterminated, 0),
            Some(unterminated.len())
        );
    }

    /// Every line end is layout, so a line terminator a comment ends at, or one between two
    /// tokens, is skipped like `\n`.
    #[test]
    fn every_line_terminator_is_default_layout() {
        let layout = Layout::default();
        for terminator in lines::LINE_TERMINATORS {
            let input = format!("{terminator}b");
            assert_eq!(
                layout.longest_match(&input, 0),
                Some(terminator.chars().next().unwrap().len_utf8()),
                "{terminator:?}"
            );
        }
        for not_layout in ["\u{e}", "\u{86}", "\u{2027}", "\u{a0}"] {
            assert_eq!(layout.longest_match(not_layout, 0), None, "{not_layout:?}");
        }
    }

    #[test]
    fn builtin_string_regex_matches_an_empty_quoted_string() {
        let source = r#"module STRING-SYNTAX
  syntax String ::= r"[\\\"](([^\\\"\\n\\r\\\\])|([\\\\][nrtf\\\"\\\\])|([\\\\][x][0-9a-fA-F]{2})|([\\\\][u][0-9a-fA-F]{4})|([\\\\][U][0-9a-fA-F]{8}))*[\\\"]" [token]
endmodule"#;
        let file = outer::parse("string.k", source).unwrap();
        let definition = outer::lower(&file, "STRING-SYNTAX").unwrap();
        let Sentence::Production { items, .. } = &*definition.modules[0].local_sentences[0] else {
            panic!("expected production")
        };
        let item = compile_item(&items[0], &BTreeMap::new()).unwrap();

        assert_eq!(match_lexeme(&item, "\"\"", 0), Some(2));
    }
}
