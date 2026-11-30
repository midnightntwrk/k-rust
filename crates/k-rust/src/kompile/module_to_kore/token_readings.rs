//! The readings of KCore's open parameters an emitted axiom rests on at points of its K text that
//! its KORE no longer shows, listed on the axiom ([`KoreAttribute::AxiomReadings`]).
//!
//! One point is met here: `hookless-token-beyond-regex` (kk:t443-hookless-token-beyond-regex,
//! default `element`). The rule parser lowers `#token("t", "S")` to the token of `S` whose text
//! is `t` at every text, and KORE writes that token as the domain value `\dv{S}("t")`. Where `S`
//! is a hookless token sort and no token production of `S`, or of a sort below it, reads `t` at
//! its full length, the K text leaves open whether `t` is an element of `S` at all; the term the
//! KORE writes is that element only under the reading `element`, so the axiom holding it states
//! what its K text states under that reading only.
//!
//! The point is decided on the sentence's terms, after parsing: a token that the scanner read is
//! one some token production of its sort matched, so only a token the text names otherwise
//! (`#token`, or a copy of one a macro, a context or an initializer carries into the sentence)
//! can meet it.

use std::collections::{BTreeMap, BTreeSet};

use k_rust_kore::kore::ast::{Pattern, Symbol};
use k_rust_backend::open_point::ParameterReading;
use k_rust_kore::names::KoreAttribute;

use crate::definition::{AttributeKey, PartialOrder, ProductionItem, Sentence, SortCatalog};
use crate::definition::{SortHead, parse_regex};
use crate::inner::TokenRegex;
use crate::kast::{Sort, Term};

/// How a token production of a sort reads a token's text.
enum TokenForm {
    /// One regex: the texts it matches at their full length somewhere a text holds them.
    Regex(TokenRegex),
    /// One literal: that text.
    Literal(String),
    /// One nonterminal: the token texts of that sort.
    Sort(Sort),
    /// Any other form, whose texts are not computed here: taken to read every text, so that no
    /// token of its sort is reported beyond it.
    Unread,
}

/// The token productions of a module's view, by sort, and its subsorts: what decides whether a
/// token of a hookless sort lies beyond its sort's token productions.
pub(super) struct TokenTexts<'a> {
    forms: BTreeMap<Sort, Vec<TokenForm>>,
    subsorts: &'a PartialOrder<Sort>,
    sorts: &'a SortCatalog<'a>,
}

impl<'a> TokenTexts<'a> {
    /// The token productions among `visible`, the sentences of every module of the definition
    /// (every production marked `token`, with the named lexical declarations its regex mentions
    /// expanded), and the main module's `subsorts` and `sorts`.
    pub(super) fn new(
        visible: &[&Sentence],
        subsorts: &'a PartialOrder<Sort>,
        sorts: &'a SortCatalog<'a>,
    ) -> Self {
        let lexical = visible
            .iter()
            .filter_map(|sentence| {
                let Sentence::SyntaxLexical { name, regex, .. } = sentence else {
                    return None;
                };
                parse_regex(regex).ok().map(|regex| (name.clone(), regex))
            })
            .collect();
        let mut forms = BTreeMap::<Sort, Vec<TokenForm>>::new();
        for sentence in visible {
            let Sentence::Production {
                sort,
                items,
                attributes,
                ..
            } = *sentence
            else {
                continue;
            };
            if !attributes.has(AttributeKey::Token) {
                continue;
            }
            let form = match items.as_slice() {
                [ProductionItem::RegexTerminal { regex }] => {
                    TokenRegex::compile(regex, &lexical).map_or(TokenForm::Unread, TokenForm::Regex)
                }
                [ProductionItem::Terminal(literal)] => TokenForm::Literal(literal.clone()),
                [ProductionItem::NonTerminal { sort, .. }] => TokenForm::Sort(sort.clone()),
                _ => TokenForm::Unread,
            };
            forms.entry(sort.clone()).or_default().push(form);
        }
        Self {
            forms,
            subsorts,
            sorts,
        }
    }

    /// Whether `sort` is a hookless token sort: its values include domain values, its head
    /// declares no hook, and it has no sort parameter. `Bool` and `KConfigVar`, whose literals
    /// the compiler writes itself, are left out.
    fn hookless(&self, sort: &Sort) -> bool {
        let head = SortHead::from(sort);
        head.parameters() == 0
            && !self.sorts.declares_hooked_sort(&head)
            && self.sorts.admits_domain_value(sort)
            && !sort.is_builtin(crate::names::BuiltinSort::Bool)
            && !sort.is_builtin(crate::names::BuiltinSort::KConfigVar)
    }

    /// Whether some token production of `sort`, or of a sort below it, reads `text` at its full
    /// length. `seen` holds the sorts already asked, so that productions over nonterminals that
    /// close a cycle end.
    fn reads(&self, sort: &Sort, text: &str, seen: &mut BTreeSet<Sort>) -> bool {
        if !seen.insert(sort.clone()) {
            return false;
        }
        self.forms
            .iter()
            .filter(|(owner, _)| *owner == sort || self.subsorts.less_than(owner, sort))
            .flat_map(|(_, forms)| forms)
            .any(|form| match form {
                TokenForm::Regex(regex) => regex.matches_literal(text),
                TokenForm::Literal(literal) => literal == text,
                TokenForm::Sort(inner) => self.reads(inner, text, seen),
                TokenForm::Unread => true,
            })
    }

    /// Whether `term` holds a token of a hookless sort whose text no token production of the
    /// sort, or of a sort below it, reads: the point of `hookless-token-beyond-regex`.
    fn beyond(&self, term: &Term) -> bool {
        let mut found = false;
        term.visit_preorder(&mut |node| {
            if let Term::Token { token, sort } = node
                && !found
                && self.hookless(sort)
                && !self.reads(sort, token, &mut BTreeSet::new())
            {
                found = true;
            }
        });
        found
    }

    /// The readings `sentence` rests on, as the [`KoreAttribute::AxiomReadings`] attribute of
    /// the axiom it is emitted as: `hookless-token-beyond-regex=element` where one of its terms
    /// holds a token beyond its sort's token productions; `None` where it rests on none.
    pub(super) fn attribute(&self, sentence: &Sentence) -> Option<Pattern> {
        self.beyond_reading(sentence)
            .and_then(|reading| axiom_readings_attribute(&[reading]))
    }

    /// `hookless-token-beyond-regex=element` where one of `sentence`'s terms holds a token
    /// beyond its sort's token productions.
    fn beyond_reading(&self, sentence: &Sentence) -> Option<ParameterReading> {
        sentence
            .terms()
            .any(|(_, term)| self.beyond(term))
            .then_some(k_rust_backend::open_point::HOOKLESS_TOKEN_ELEMENT)
    }

    /// Every reading the axiom `sentence` is emitted as rests on, in order, each once: the one
    /// of [`Self::attribute`], then those its parse took lexing a token of it
    /// (`inner::parse_readings`; the literal rows `literal-two-token-productions`,
    /// `literal-keyword-and-token-production`, `literal-own-prec-in-rule-view` and
    /// `literal-equal-prec-regex`, frontend rows). Under another reading of such a row the lexer
    /// may give another token there, and the K text another axiom, so the axiom states what its
    /// K text states under these readings only.
    pub(super) fn readings(&self, sentence: &Sentence) -> Vec<ParameterReading> {
        let mut readings: Vec<ParameterReading> =
            self.beyond_reading(sentence).into_iter().collect();
        for reading in crate::inner::listed_parse_readings(sentence.attributes()) {
            if !readings.contains(&reading) {
                readings.push(reading);
            }
        }
        readings
    }
}

/// The [`KoreAttribute::AxiomReadings`] attribute listing `readings`: string arguments in pairs,
/// each a row's registry name followed by the reading; `None` for none.
pub(super) fn axiom_readings_attribute(readings: &[ParameterReading]) -> Option<Pattern> {
    if readings.is_empty() {
        return None;
    }
    Some(Pattern::Application {
        symbol: Symbol {
            name: KoreAttribute::AxiomReadings.as_str().into(),
            sort_parameters: Vec::new(),
        },
        arguments: readings
            .iter()
            .flat_map(|reading| [reading.parameter, reading.reading])
            .map(|text| Pattern::String(text.into()))
            .collect(),
    })
}
