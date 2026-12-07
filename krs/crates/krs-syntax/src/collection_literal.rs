//! Collection literals: `map![k1 -> v1, .., kn -> vn]` and `set![x1, .., xn]`
//! wherever a term is built, each with an optional base `..rest`, written
//! last.
//!
//! A literal is notation for the builtin calls that build its collection, and
//! has no meaning of its own:
//!
//! - `map![k1 -> v1, .., kn -> vn]` is
//!   `map::update(..map::update(map::empty(), k1, v1).., kn, vn)`: each entry
//!   is written over the map before it, so the map is total, like a Rust map
//!   literal, and of two keys that evaluate equal the later one wins;
//! - `map![k -> v, ..m]` is `map::update(m, k, v)`: the rest is the base the
//!   written entries are applied over, as a record update `Ctor { f: e, ..t }`
//!   writes its fields over the record `t`;
//! - `set![x1, .., xn]` is `set::union(..set::union(set::item(x1),
//!   set::item(x2)).., set::item(xn))`, so elements that evaluate equal
//!   collapse, where `set::concat`, which is defined only on disjoint sets,
//!   would be undefined;
//! - `set![x, ..s]` is `set::union(s, set![x])`;
//! - `map![]` and `set![]` are `map::empty()` and `set::empty()`.
//!
//! Two keys written as the same term could never differ, so a map's earlier
//! value would never be read: a literal that writes a key twice is an error, as
//! a pattern that reads one key twice is. Two elements written as the same term
//! are one element, and `set![a, a]` is exactly the set `set![a]`.
//!
//! A `cells!` entry's and an initializer's `map![..]` are those surfaces' own
//! spelling of a cell's map, which they read before any term is (as K's
//! concatenation); this module reads a literal where a term stands.
//!
//! As for list notation (`crate::list_notation`), each function here returns
//! one level, a call of the operation's path in the facade's `builtin` module
//! (`map::update`), and leaves the remaining entries as a literal of their
//! own, so that term validation, which marks each notation call it validates,
//! reaches every level. Each level's head starts at its own token: an entry's
//! key, an element, the comma before an element a union adds, a rest's `..`,
//! or, for the empty collection, the brackets.

use proc_macro2::{Span, TokenStream};
use quote::ToTokens;
use syn::parse::{ParseStream, Parser};
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::{
    Expr, ExprCall, ExprMacro, ExprPath, Ident, Macro, MacroDelimiter, Path, PathSegment, Token,
};

use crate::{SyntaxError, SyntaxErrorKind};

/// The collection a literal builds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Collection {
    /// `map![..]`.
    Map,
    /// `set![..]`.
    Set,
}

impl Collection {
    const fn module(self) -> &'static str {
        match self {
            Self::Map => "map",
            Self::Set => "set",
        }
    }
}

/// The collection the literal macro `path` builds: a plain path whose last
/// segment is `map` or `set` (`map!`, `k::map!`), as the compiler-owned
/// islands are named.
pub(crate) fn literal_collection(path: &Path) -> Option<Collection> {
    if !crate::path::is_plain_path(path) {
        return None;
    }
    match path.segments.last()?.ident.to_string().as_str() {
        "map" => Some(Collection::Map),
        "set" => Some(Collection::Set),
        _ => None,
    }
}

/// Whether `expression` is a collection literal at its root: `map![..]` or
/// `set![..]`, notation for the builtin calls that build its collection.
#[must_use]
pub fn is_collection_literal(expression: &Expr) -> bool {
    matches!(expression, Expr::Macro(literal) if literal_collection(&literal.mac.path).is_some())
}

/// Whether `head`, the head of a notation application, builds a collection
/// value rather than applying an operation: the empty map or set and a set's
/// singleton, which only a literal generates as notation.
pub(crate) fn is_value_head(head: &Path) -> bool {
    matches!(
        crate::path::path_text(head).as_str(),
        "map::empty" | "set::empty" | "set::item" | "set::concat"
    )
}

/// The module of the collection whose literal writes entries, when `head`, the head of a
/// notation application, is the outermost level of one: `map::update`, each entry of
/// `map![k -> v, ..]` written over the map before it, or `set::union`, an element of
/// `set![a, b, ..]` joined to the set before it. Only a literal generates them as notation.
pub(crate) fn entry_head_collection(head: &Path) -> Option<&'static str> {
    match crate::path::path_text(head).as_str() {
        "map::update" => Some(Collection::Map.module()),
        "set::union" => Some(Collection::Set.module()),
        _ => None,
    }
}

/// Why a built map's rest is no anonymous `..`.
const ANONYMOUS_MAP_REST: &str = "in a term, `map![..]` is a literal, and its rest is the map its entries are written over, `map![k -> v, ..m]`; an anonymous `..` names no map. A pattern reads a map's entries with `map![k -> v, ..]`, and a readable record with `{ k -> v, .. }`";

/// Why a built set's rest is no anonymous `..`.
const ANONYMOUS_SET_REST: &str = "in a term, `set![..]` is a literal, and its rest is the set its elements join, `set![x, ..s]`; an anonymous `..` names no set. A pattern matches a set's elements with `set![x, ..]` or `set::concat(set::item(x), rest)`";

/// The refusal of an anonymous `..` that ends a map built in a term, wherever the map is
/// written (a `map![..]` term, a `cells!` result's `k::map![..]`): the rest is the map the
/// entries are written over, and `..` names none. (A `cells!` result's `k::set![..]` is a term,
/// whose literal refuses its `..` itself.)
pub(crate) fn anonymous_map_rest(span: Span) -> SyntaxError {
    literal_error(ANONYMOUS_MAP_REST, span)
}

fn literal_error(reason: impl Into<String>, span: Span) -> SyntaxError {
    SyntaxError::new(
        SyntaxErrorKind::InvalidExpressionNotation {
            reason: reason.into(),
        },
        span,
    )
}

/// The rest of a map pattern ([`pattern_parts`]).
pub(crate) enum PatternRest {
    /// `..`: the map's other entries, unnamed.
    Anonymous(Token![..]),
    /// `name @ ..`: the map's other entries, named.
    Named {
        /// The name.
        binding: Ident,
        /// The `..` it names.
        dots: Token![..],
    },
}

/// A map literal in a pattern read as the entries it matches: each entry's key and value tokens,
/// and its rest.
pub(crate) struct PatternParts {
    /// Each entry's key and value, as authored.
    pub(crate) entries: Vec<(TokenStream, TokenStream)>,
    /// The rest, last; `None` when the entries are the whole map.
    pub(crate) rest: Option<PatternRest>,
}

/// A set literal in a pattern with a rest (`set![x, ..]` or `set![x, rest @ ..]`) read as the
/// disjoint elements it matches and its rest.
pub(crate) struct SetPatternParts {
    /// Each element's tokens, as authored, paired with the span of the comma preceding it (`None`
    /// for the first element) so nested `set::concat` heads receive distinct single-token spans.
    pub(crate) elements: Vec<(TokenStream, Option<Span>)>,
    /// The rest (`..` or `rest @ ..`), last.
    pub(crate) rest: PatternRest,
}

/// The single element of a singleton set pattern `set![x]` (no rest, one element), or `None` for
/// non-`set!`, empty `set![]`, multi-element `set![a, b]`, or patterns with a rest.
pub(crate) fn set_singleton_pattern(literal: &Macro) -> Option<TokenStream> {
    if literal_collection(&literal.path) != Some(Collection::Set) || writes_rest(literal) {
        return None;
    }
    let parser = |input: ParseStream<'_>| -> syn::Result<Option<TokenStream>> {
        if input.is_empty() || input.peek(Token![..]) {
            input.parse::<TokenStream>()?;
            return Ok(None);
        }
        let start = input.cursor();
        if input.call(crate::term::parse_term_pattern).is_err() {
            input.parse::<TokenStream>()?;
            return Ok(None);
        }
        let tokens = crate::term::tokens_between(start, input.cursor());
        if input.peek(Token![,]) {
            let _ = input.parse::<Token![,]>();
        }
        if !input.is_empty() {
            input.parse::<TokenStream>()?;
            return Ok(None);
        }
        Ok(Some(tokens))
    };
    parser.parse2(literal.tokens.clone()).ok().flatten()
}

/// Single-token start span of a collection literal macro's path (safe across proc-macro host and
/// `krs-collector` reparse, unlike `Path::span()`).
pub(crate) fn macro_first_span(literal: &syn::PatMacro) -> Span {
    first_span(&literal.mac.path.to_token_stream())
}

/// Delimiter span of a collection literal macro's brackets/braces/parens.
pub(crate) fn macro_close_span(literal: &syn::PatMacro) -> Span {
    delimiter_span(&literal.mac.delimiter)
}

/// Single-token start span of an authored token stream.
pub(crate) fn tokens_first_span(tokens: &TokenStream) -> Span {
    first_span(tokens)
}

/// Whether `pattern` denotes a single determinate shape (no `_`, `..`, `|`, or macro pattern with
/// wildcards/rest), so two syntactically identical occurrences cannot match distinct entries.
fn pattern_is_determinate(pattern: &syn::Pat) -> bool {
    struct Check(bool);
    impl<'a> syn::visit::Visit<'a> for Check {
        fn visit_pat(&mut self, pat: &'a syn::Pat) {
            if !self.0 {
                return;
            }
            match pat {
                syn::Pat::Wild(_) | syn::Pat::Rest(_) | syn::Pat::Or(_) => {
                    self.0 = false;
                }
                syn::Pat::Struct(s) if s.rest.is_some() => {
                    self.0 = false;
                }
                syn::Pat::Macro(m) => {
                    if let Ok(Some(parts)) = pattern_parts(&m.mac) {
                        if parts.rest.is_some() {
                            self.0 = false;
                            return;
                        }
                        for (k, v) in parts.entries {
                            if !tokens_are_determinate(&k) || !tokens_are_determinate(&v) {
                                self.0 = false;
                                return;
                            }
                        }
                    } else if set_pattern_parts(&m.mac).ok().flatten().is_some() {
                        self.0 = false;
                    } else if let Some(elem) = set_singleton_pattern(&m.mac)
                        && !tokens_are_determinate(&elem)
                    {
                        self.0 = false;
                    }
                }
                _ => syn::visit::visit_pat(self, pat),
            }
        }
    }
    let mut check = Check(true);
    syn::visit::Visit::visit_pat(&mut check, pattern);
    check.0
}

fn tokens_are_determinate(tokens: &TokenStream) -> bool {
    crate::term::parse_term_pattern
        .parse2(tokens.clone())
        .map_or(true, |pat| pattern_is_determinate(&pat))
}

/// The elements and rest of `literal`, a `set![..]` in a pattern when it carries a pattern rest
/// (`..` or `rest @ ..`). Returns `Ok(None)` for non-`set!` macros or `set![]` / `set![x]` /
/// `set![x, ..s]` without a pattern rest (which fall through to expression validation).
pub(crate) fn set_pattern_parts(literal: &Macro) -> Result<Option<SetPatternParts>, SyntaxError> {
    if literal_collection(&literal.path) != Some(Collection::Set) || !writes_rest(literal) {
        return Ok(None);
    }
    let parser =
        |input: ParseStream<'_>| -> syn::Result<Result<Option<SetPatternParts>, SyntaxError>> {
            let parts = read_set_pattern_parts(input);
            if !matches!(parts, Ok(Some(_))) {
                input.parse::<TokenStream>()?;
            }
            Ok(parts)
        };
    parser.parse2(literal.tokens.clone())?
}

/// The entries and rest of `literal`, a `map![..]` in a pattern, when it is a map pattern
/// (`TermTree::MapEntries`): one or more entries `key -> value` and a rest `rest @ ..` or `..`,
/// or none. `None` for what the pattern holds as the term it builds: `map![]`, the empty map, and
/// a literal written over a base, `map![k -> v, ..m]`, the update `m[k <- v]`.
///
/// A pattern reads a map by its entries: it holds an entry at each key, the keys pairwise
/// different, and its rest is the map without them. Two keys written as the same term could
/// never differ, so such a pattern never matches: a syntax error, as in a `cells!` map.
///
/// # Errors
///
/// Returns [`SyntaxErrorKind::InvalidExpressionNotation`] for a malformed entry, a key written
/// twice, a rest that is not last, and a rest with no entry, which is the whole map (`_` or the
/// name).
pub(crate) fn pattern_parts(literal: &Macro) -> Result<Option<PatternParts>, SyntaxError> {
    if literal_collection(&literal.path) != Some(Collection::Map) {
        return Ok(None);
    }
    let parser =
        |input: ParseStream<'_>| -> syn::Result<Result<Option<PatternParts>, SyntaxError>> {
            let parts = read_pattern_parts(input);
            // A mistake is reported where it is found, and a literal the pattern holds as the term
            // it builds is read again whole: the tokens after either are not read here.
            if !matches!(parts, Ok(Some(_))) {
                input.parse::<TokenStream>()?;
            }
            Ok(parts)
        };
    parser.parse2(literal.tokens.clone())?
}

/// Whether `literal` writes a map pattern's rest, `..` or `name @ ..`, as one of its items. A
/// base `..m` is no rest: it makes the literal the update it is.
pub(crate) fn writes_rest(literal: &Macro) -> bool {
    let mut item = Vec::new();
    let mut found = false;
    let mut close = |item: &mut Vec<proc_macro2::TokenTree>| {
        let text = item
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .concat();
        found |=
            text == ".." || (item.len() == 4 && text.ends_with("@..") && !text.starts_with('@'));
        item.clear();
    };
    for tree in literal.tokens.clone() {
        match &tree {
            proc_macro2::TokenTree::Punct(comma) if comma.as_char() == ',' => close(&mut item),
            _ => item.push(tree),
        }
    }
    close(&mut item);
    found
}

fn read_pattern_parts(input: ParseStream<'_>) -> Result<Option<PatternParts>, SyntaxError> {
    let mut entries = Vec::new();
    let mut keys: Vec<String> = Vec::new();
    let mut rest = None;
    while !input.is_empty() {
        // A base `..m` makes the literal the update it is.
        if input.peek(Token![..]) && !is_anonymous_rest(input) {
            return Ok(None);
        }
        if input.peek(Token![..]) {
            rest = Some(PatternRest::Anonymous(
                input.parse::<Token![..]>().map_err(SyntaxError::from)?,
            ));
        } else if input.peek(Ident) && input.peek2(Token![@]) && input.peek3(Token![..]) {
            let binding = input.parse::<Ident>().map_err(SyntaxError::from)?;
            if crate::path::is_constant_name(&binding) {
                return Err(literal_error(
                    format!(
                        "`{binding} @ ..`: a map rest binder is a variable, not an uppercase constant name"
                    ),
                    binding.span(),
                ));
            }
            input.parse::<Token![@]>().map_err(SyntaxError::from)?;
            let dots = input.parse::<Token![..]>().map_err(SyntaxError::from)?;
            rest = Some(PatternRest::Named { binding, dots });
        }
        if let Some(found) = &rest {
            if input.peek(Token![,]) {
                input.parse::<Token![,]>().map_err(SyntaxError::from)?;
            }
            if !input.is_empty() {
                let dots = match found {
                    PatternRest::Anonymous(dots) | PatternRest::Named { dots, .. } => dots,
                };
                return Err(literal_error(
                    "the rest `rest @ ..` of a map pattern comes last: it is the map without the entries written before it",
                    dots.spans[0],
                ));
            }
            break;
        }
        let key_start = input.cursor();
        let (key, _) = parse_map_entry_key(input)?;
        let key_tokens = crate::term::tokens_between(key_start, input.cursor());
        input.parse::<Token![->]>().map_err(SyntaxError::from)?;
        let value_start = input.cursor();
        input
            .call(crate::term::parse_term_pattern)
            .map_err(SyntaxError::from)?;
        let value_tokens = crate::term::tokens_between(value_start, input.cursor());
        // The entries are distinct entries of the map, so two identical determinate keys can
        // never both match; patterns containing `_`, `..`, or `|` may match distinct entries.
        let text = key.to_token_stream().to_string();
        if tokens_are_determinate(&key_tokens) {
            if keys.contains(&text) {
                return Err(literal_error(
                    "a map pattern names one key twice; its entries are distinct entries of the map, so no map matches it",
                    key.span(),
                ));
            }
            keys.push(text);
        }
        entries.push((key_tokens, value_tokens));
        if !input.is_empty() {
            input.parse::<Token![,]>().map_err(|_| {
                literal_error(
                    "expected `,` between the entries of a `map![..]`",
                    input.span(),
                )
            })?;
        }
    }
    if entries.is_empty() {
        return match rest {
            None => Ok(None),
            Some(PatternRest::Anonymous(dots)) => Err(literal_error(
                "`map![..]` names no entry: it matches every map, which `_` says",
                dots.spans[0],
            )),
            Some(PatternRest::Named { binding, .. }) => Err(literal_error(
                format!(
                    "`map![{binding} @ ..]` names no entry: it is the whole map `{binding}`, so write `{binding}`"
                ),
                binding.span(),
            )),
        };
    }
    Ok(Some(PatternParts { entries, rest }))
}

fn parse_set_pattern_rest(input: ParseStream<'_>) -> Result<Option<PatternRest>, SyntaxError> {
    if input.peek(Token![..]) {
        return Ok(Some(PatternRest::Anonymous(
            input.parse::<Token![..]>().map_err(SyntaxError::from)?,
        )));
    }
    if input.peek(Token![_]) && input.peek2(Token![@]) && input.peek3(Token![..]) {
        let under = input.parse::<Token![_]>().map_err(SyntaxError::from)?;
        return Err(literal_error(
            "write `..` for an anonymous set rest, not `_ @ ..`",
            under.span,
        ));
    }
    if input.peek(Ident) && input.peek2(Token![@]) && input.peek3(Token![..]) {
        let binding = input.parse::<Ident>().map_err(SyntaxError::from)?;
        if crate::path::is_constant_name(&binding) {
            return Err(literal_error(
                format!(
                    "`{binding} @ ..`: a set rest binder is a variable, not an uppercase constant name"
                ),
                binding.span(),
            ));
        }
        input.parse::<Token![@]>().map_err(SyntaxError::from)?;
        let dots = input.parse::<Token![..]>().map_err(SyntaxError::from)?;
        return Ok(Some(PatternRest::Named { binding, dots }));
    }
    Ok(None)
}

fn read_set_pattern_parts(input: ParseStream<'_>) -> Result<Option<SetPatternParts>, SyntaxError> {
    let mut elements = Vec::new();
    let mut seen: Vec<String> = Vec::new();
    let mut rest = None;
    let mut prev_comma: Option<Span> = None;
    while !input.is_empty() {
        // A base `..s` makes the literal a union term, not a pattern rest.
        if input.peek(Token![..]) && !is_anonymous_rest(input) {
            return Ok(None);
        }
        if input.peek(Token![.]) && input.peek2(Ident) {
            let dot = input.parse::<Token![.]>().map_err(SyntaxError::from)?;
            let name = input.parse::<Ident>().map_err(SyntaxError::from)?;
            let message = if name == "Set" {
                "`.Set` is K's empty set; a term writes the empty set `set![]`".to_owned()
            } else {
                format!("`.{name}` is not a set element pattern")
            };
            return Err(literal_error(message, dot.span));
        }
        if let Some(found) = parse_set_pattern_rest(input)? {
            if input.peek(Token![,]) {
                input.parse::<Token![,]>().map_err(SyntaxError::from)?;
            }
            if !input.is_empty() {
                let dots = match &found {
                    PatternRest::Anonymous(dots) | PatternRest::Named { dots, .. } => dots,
                };
                return Err(literal_error(
                    "the rest `rest @ ..` of a set pattern comes last: it is the set without the elements written before it",
                    dots.spans[0],
                ));
            }
            rest = Some(found);
            break;
        }
        let elem_start = input.cursor();
        let elem = input
            .call(crate::term::parse_term_pattern)
            .map_err(SyntaxError::from)?;
        let elem_tokens = crate::term::tokens_between(elem_start, input.cursor());
        if pattern_is_determinate(&elem) {
            let text = elem.to_token_stream().to_string();
            if seen.contains(&text) {
                return Err(literal_error(
                    "a set pattern names one element twice; its elements are distinct elements of the set, so no set matches it",
                    elem.span(),
                ));
            }
            seen.push(text);
        }
        elements.push((elem_tokens, prev_comma));
        if !input.is_empty() {
            let comma = input.parse::<Token![,]>().map_err(|_| {
                literal_error(
                    "expected `,` between the elements of a `set![..]`",
                    input.span(),
                )
            })?;
            prev_comma = Some(comma.span);
        }
    }
    let Some(rest) = rest else {
        return Ok(None);
    };
    if elements.is_empty() {
        return match rest {
            PatternRest::Anonymous(dots) => Err(literal_error(
                "`set![..]` names no element: it matches every set, which `_` says",
                dots.spans[0],
            )),
            PatternRest::Named { binding, .. } => Err(literal_error(
                format!(
                    "`set![{binding} @ ..]` names no element: it is the whole set `{binding}`, so write `{binding}`"
                ),
                binding.span(),
            )),
        };
    }
    Ok(Some(SetPatternParts { elements, rest }))
}

/// Build the notation path `module::operation` at `(first, last)`.
pub(crate) fn notation_head(module: &str, operation: &str, first: Span, last: Span) -> Path {
    head(module, operation, first, last)
}

/// Whether the next tokens are an anonymous rest `..`, which ends the literal or a comma
/// follows, rather than a base `..m`.
fn is_anonymous_rest(input: ParseStream<'_>) -> bool {
    let fork = input.fork();
    fork.parse::<Token![..]>().is_ok() && (fork.is_empty() || fork.peek(Token![,]))
}

/// One written entry: a map's `key -> value` or a set's element, with its
/// tokens, which the remaining literal of a level is written with.
struct Entry {
    tokens: TokenStream,
    key: Expr,
    value: Option<Expr>,
    /// The comma that follows the entry, if any.
    comma: Option<Token![,]>,
}

/// The base `..rest`, with its tokens.
struct Rest {
    tokens: TokenStream,
    dots: Token![..],
    base: Expr,
}

struct Parts {
    entries: Vec<Entry>,
    rest: Option<Rest>,
}

/// One level of the literal `literal`, a collection literal at a term
/// position: the call it denotes, whose operands are the written terms and
/// what remains of the literal.
///
/// # Errors
///
/// Returns [`SyntaxErrorKind::InvalidExpressionNotation`] for a malformed
/// entry, a key or an element written twice, an anonymous `..`, a rest that
/// is not last, and a rest with no entry.
pub(crate) fn literal_level(literal: &ExprMacro) -> Result<ExprCall, SyntaxError> {
    crate::term::reject_attributes(&literal.attrs, literal.span())?;
    let collection =
        literal_collection(&literal.mac.path).expect("only a collection literal has a level");
    let close = delimiter_span(&literal.mac.delimiter);
    let parts = parse_parts(collection, literal.mac.tokens.clone())?;
    if collection == Collection::Map {
        reject_repeated_keys(&parts.entries)?;
    }
    let module = collection.module();
    let remaining =
        |entries: &[Entry], rest: Option<&Rest>| remaining_literal(literal, close, entries, rest);
    // The authored literal's level spans the whole literal, from its path to
    // its brackets, where a mistake of the whole term is told; each remaining
    // level starts at the token of the entry it adds.
    let whole =
        (!is_remainder(&literal.mac.path)).then(|| first_span(&literal.mac.path.to_token_stream()));
    let Some((last, init)) = parts.entries.split_last() else {
        if let Some(rest) = &parts.rest {
            return Err(literal_error(
                format!(
                    "`{module}![..{base}]` has no entry: it is the {module} `{base}` itself, so write `{base}`",
                    base = rest.base.to_token_stream()
                ),
                rest.dots.spans[0],
            ));
        }
        return Ok(call(
            head(module, "empty", whole.unwrap_or(close), close),
            close,
            [],
        ));
    };
    match collection {
        Collection::Map => {
            let value = last.value.clone().expect("a map entry has a value");
            let head = head(
                module,
                "update",
                whole.unwrap_or_else(|| first_span(&last.tokens)),
                close,
            );
            let base = remaining(init, parts.rest.as_ref());
            Ok(call(head, close, [base, last.key.clone(), value]))
        }
        Collection::Set => {
            if let Some(rest) = &parts.rest {
                let head = head(module, "union", whole.unwrap_or(rest.dots.spans[0]), close);
                let elements = remaining(&parts.entries, None);
                return Ok(call(head, close, [rest.base.clone(), elements]));
            }
            let Some(before) = init.last() else {
                let head = head(
                    module,
                    "item",
                    whole.unwrap_or_else(|| first_span(&last.tokens)),
                    close,
                );
                return Ok(call(head, close, [last.key.clone()]));
            };
            let comma = before
                .comma
                .expect("an element that another follows ends in a comma");
            let head = head(module, "union", whole.unwrap_or(comma.span), close);
            let element = remaining(std::slice::from_ref(last), None);
            Ok(call(head, close, [remaining(init, None), element]))
        }
    }
}

/// The span of a literal's delimiters, which is the same where a macro
/// re-emits the tokens and where the collector reparses the source.
fn delimiter_span(delimiter: &MacroDelimiter) -> Span {
    match delimiter {
        MacroDelimiter::Paren(paren) => paren.span.join(),
        MacroDelimiter::Brace(brace) => brace.span.join(),
        MacroDelimiter::Bracket(bracket) => bracket.span.join(),
    }
}

/// What remains of a literal after one level: `rest` alone is the base
/// itself, and anything else a literal of the same collection, in brackets
/// that span the authored literal, under a path no author writes.
fn remaining_literal(
    literal: &ExprMacro,
    close: Span,
    entries: &[Entry],
    rest: Option<&Rest>,
) -> Expr {
    if let (true, Some(rest)) = (entries.is_empty(), rest) {
        return rest.base.clone();
    }
    let mut tokens = TokenStream::new();
    for (index, entry) in entries.iter().enumerate() {
        tokens.extend(entry.tokens.clone());
        if index + 1 < entries.len() || rest.is_some() {
            match entry.comma {
                Some(comma) => comma.to_tokens(&mut tokens),
                None => Token![,](close).to_tokens(&mut tokens),
            }
        }
    }
    if let Some(rest) = rest {
        tokens.extend(rest.tokens.clone());
    }
    let mut group = proc_macro2::Group::new(proc_macro2::Delimiter::Bracket, TokenStream::new());
    group.set_span(close);
    let name = literal
        .mac
        .path
        .segments
        .last()
        .expect("a literal's path names it")
        .ident
        .clone();
    let mut path = Path::from(Ident::new(REMAINDER, name.span()));
    path.segments.push(PathSegment::from(name));
    Expr::Macro(ExprMacro {
        attrs: Vec::new(),
        mac: Macro {
            path,
            bang_token: literal.mac.bang_token,
            delimiter: MacroDelimiter::Bracket(syn::token::Bracket(group.delim_span())),
            tokens,
        },
    })
}

/// The first segment of the path of what remains of a literal after a level,
/// which no author writes.
const REMAINDER: &str = "__krs_literal_remainder";

/// Whether `path` names what remains of a literal after a level.
fn is_remainder(path: &Path) -> bool {
    path.segments.len() == 2 && path.segments[0].ident == REMAINDER
}

/// Reads a literal's entries and its rest.
fn parse_parts(collection: Collection, tokens: TokenStream) -> Result<Parts, SyntaxError> {
    // A mistake is reported where it is found: the tokens after it are read
    // as part of the error, so the parser does not report them instead.
    let parser = |input: ParseStream<'_>| -> syn::Result<Result<Parts, SyntaxError>> {
        let parts = read_parts(collection, input);
        if parts.is_err() {
            input.parse::<TokenStream>()?;
        }
        Ok(parts)
    };
    parser.parse2(tokens)?
}

fn read_parts(collection: Collection, input: ParseStream<'_>) -> Result<Parts, SyntaxError> {
    let mut entries: Vec<Entry> = Vec::new();
    let mut rest = None;
    while !input.is_empty() {
        if input.peek(Token![..]) {
            rest = Some(parse_rest(collection, input)?);
            break;
        }
        // `name @ ..` names the rest a pattern matched, and a literal is a term built where
        // nothing was matched: it has no rest to name, only a base it is written over (`..m`).
        if input.peek(Ident) && input.peek2(Token![@]) && input.peek3(Token![..]) {
            return Err(SyntaxError::new(
                SyntaxErrorKind::InvalidPatternAs {
                    reason: crate::positions::Class::AliasOutsidePattern
                        .summary()
                        .to_owned(),
                },
                input.span(),
            ));
        }
        let start = input.cursor();
        let (key, value) = match collection {
            Collection::Map => {
                let (key, value) = parse_map_entry(input)?;
                (key, Some(value))
            }
            Collection::Set => {
                if input.peek(Token![.]) && !input.peek(Token![..]) {
                    return Err(literal_error(
                        "`.Set` is K's empty set; a term writes the empty set `set![]`",
                        input.span(),
                    ));
                }
                (parse_part(input)?, None)
            }
        };
        let tokens = crate::term::tokens_between(start, input.cursor());
        let comma = if input.is_empty() {
            None
        } else {
            Some(input.parse::<Token![,]>().map_err(|_| {
                literal_error(
                    format!(
                        "expected `,` between the {} of a `{}![..]`",
                        match collection {
                            Collection::Map => "entries",
                            Collection::Set => "elements",
                        },
                        collection.module()
                    ),
                    input.span(),
                )
            })?)
        };
        entries.push(Entry {
            tokens,
            key,
            value,
            comma,
        });
    }
    Ok(Parts { entries, rest })
}

/// Reads `key -> value`. The key runs to its arrow, so a comma inside it, as
/// in a turbofish `Wrap::<A, B>(x)`, is the key's; a comma that separates
/// what no arrow follows, or what is no term, ends an entry without one.
fn parse_map_entry(input: ParseStream<'_>) -> Result<(Expr, Expr), SyntaxError> {
    let (key, _) = parse_map_entry_key(input)?;
    input.parse::<Token![->]>().map_err(SyntaxError::from)?;
    let value = parse_part(input)?;
    Ok((key, value))
}

/// Reads an entry's key, up to its arrow `->`, which it leaves unread; the key's tokens beside.
fn parse_map_entry_key(input: ParseStream<'_>) -> Result<(Expr, TokenStream), SyntaxError> {
    let start = input.span();
    if input.peek(Token![.]) && !input.peek(Token![..]) {
        return Err(literal_error(
            "`.Map` is K's empty map; a term writes the empty map `map![]`",
            start,
        ));
    }
    let without_arrow = |span| literal_error("a map's entry is written `key -> value`", span);
    let mut key = TokenStream::new();
    let mut comma = None;
    while !input.is_empty() && !input.peek(Token![->]) && !input.peek(Token![=>]) {
        if comma.is_none() && input.peek(Token![,]) {
            comma = Some(input.span());
        }
        key.extend([input
            .parse::<proc_macro2::TokenTree>()
            .map_err(SyntaxError::from)?]);
    }
    if input.peek(Token![=>]) {
        return Err(literal_error(
            "`=>` is a rewrite; a map's entry is written `key -> value`",
            input.span(),
        ));
    }
    if key.is_empty() {
        return Err(without_arrow(input.span()));
    }
    if !input.peek(Token![->]) {
        return Err(without_arrow(comma.unwrap_or(start)));
    }
    // A key that is no term past a comma is entries the comma separates, the
    // last of which has the arrow.
    let tokens = key.clone();
    let key = crate::term::parse_term_expression
        .parse2(key)
        .map_err(|error| comma.map_or_else(|| error.into(), without_arrow))?;
    Ok((key, tokens))
}

/// Reads one term of a literal: a value, or a set's element.
fn parse_part(input: ParseStream<'_>) -> Result<Expr, SyntaxError> {
    input
        .call(crate::term::parse_term_expression)
        .map_err(SyntaxError::from)
}

/// Reads the base `..rest`, which ends the literal.
fn parse_rest(collection: Collection, input: ParseStream<'_>) -> Result<Rest, SyntaxError> {
    let module = collection.module();
    let start = input.cursor();
    let dots = input.parse::<Token![..]>().map_err(SyntaxError::from)?;
    if input.is_empty() || input.peek(Token![,]) {
        let reason = match collection {
            Collection::Map => ANONYMOUS_MAP_REST,
            Collection::Set => ANONYMOUS_SET_REST,
        };
        return Err(literal_error(reason, dots.spans[0]));
    }
    if input.peek(Token![=]) {
        return Err(literal_error(
            format!("the base of a `{module}![..]` is written `..base`"),
            input.span(),
        ));
    }
    let base = input
        .call(crate::term::parse_term_expression)
        .map_err(SyntaxError::from)?;
    let tokens = crate::term::tokens_between(start, input.cursor());
    // A trailing comma ends the literal; anything else follows the base.
    if input.peek(Token![,]) {
        input.parse::<Token![,]>().map_err(SyntaxError::from)?;
    }
    if !input.is_empty() {
        return Err(literal_error(
            format!(
                "the base `..rest` of a `{module}![..]` comes last: the written {} are applied over it, as `Ctor {{ f: e, ..base }}` writes its fields over `base`",
                match collection {
                    Collection::Map => "entries",
                    Collection::Set => "elements",
                }
            ),
            dots.spans[0].join(base.span()).unwrap_or(dots.spans[0]),
        ));
    }
    Ok(Rest { tokens, dots, base })
}

/// Rejects a map's key written twice: the two could never differ, so the
/// earlier entry's value would never be read. A set's element written twice is
/// the same element, and the union denotes the set exactly, so it is no
/// mistake.
fn reject_repeated_keys(entries: &[Entry]) -> Result<(), SyntaxError> {
    let mut seen = Vec::with_capacity(entries.len());
    for entry in entries {
        let text = entry.key.to_token_stream().to_string();
        if seen.contains(&text) {
            return Err(repeated_key(&text, entry.key.span()));
        }
        seen.push(text);
    }
    Ok(())
}

/// A built map's key `text` written twice, at the second spelling: the
/// collection literal's error, and a built cell's whole `map![..]`'s.
pub(crate) fn repeated_key(text: &str, span: Span) -> SyntaxError {
    literal_error(
        format!(
            "the key `{text}` is written twice; two keys written as the same term are one key, so the earlier entry's value would never be read: write the key once, with the value it maps to"
        ),
        span,
    )
}

/// The first span of a term's tokens.
fn first_span(tokens: &TokenStream) -> Span {
    tokens
        .clone()
        .into_iter()
        .next()
        .map_or_else(Span::call_site, |token| match token {
            proc_macro2::TokenTree::Group(group) => group.span_open(),
            other => other.span(),
        })
}

/// `module::operation`, its module at `first` and its operation at `last`.
fn head(module: &str, operation: &str, first: Span, last: Span) -> Path {
    let mut segments = Punctuated::new();
    segments.push_value(PathSegment::from(Ident::new(module, first)));
    segments.push_punct(Token![::](last));
    segments.push_value(PathSegment::from(Ident::new(operation, last)));
    Path {
        leading_colon: None,
        segments,
    }
}

fn call<const N: usize>(head: Path, close: Span, operands: [Expr; N]) -> ExprCall {
    let mut args = Punctuated::new();
    for operand in operands {
        if !args.is_empty() {
            args.push_punct(Token![,](close));
        }
        args.push_value(operand);
    }
    ExprCall {
        attrs: Vec::new(),
        func: Box::new(Expr::Path(ExprPath {
            attrs: Vec::new(),
            qself: None,
            path: head,
        })),
        paren_token: syn::token::Paren(close),
        args,
    }
}
