//! Variables spelled as tokens of a sort they stand at.
//!
//! A rule grammar reads K's own lexemes beside a module's: `#UpperId` (`prec(2)`) and the
//! `#KVariable` spelling (`prec(1)`) outrank a token regex of the default precedence, so a
//! capitalised name in a rule is a variable whatever regex the module declares
//! (docs/compatibility.md, "Grammar scope of token precedence"). Where the module's own syntax
//! also spells that name as a token of a sort the variable stands at, the rule reads a variable
//! that matches every term of its sort where the text also spells one constant, and no parse
//! error says so: in a module that writes KORE, `inj{SortBool, SortKItem}` in a rule matches every
//! pair of sorts. These are the facts the variable checks report it from.

use std::collections::{BTreeMap, BTreeSet};

use crate::definition::ast::{ProductionItem, Sentence};
use crate::definition::partial_order::PartialOrder;
use crate::definition::relations::disambiguation_subsort_pairs;
use crate::definition::{AttributeKey, parse_regex};
use crate::inner::TokenRegex;
use crate::kast::{GeneratedLabel, Sort, Term};
use crate::names::BuiltinSort;

/// The token regexes of a module's view, each with the sort of its production, and the order in
/// which the view's rule grammar admits a term of one sort where another stands.
pub(crate) struct TokenShadows {
    tokens: Vec<(Sort, TokenRegex)>,
    places: PartialOrder<Sort>,
}

impl TokenShadows {
    /// The token productions among `visible` that consist of one regex, the only ones whose text
    /// is a regex's: a token production over a nonterminal reads that nonterminal's tokens, and
    /// one over a literal reads a literal, which outranks every regex in the scanner.
    ///
    /// A token stands where its sort is at or below the place's in the view's syntactic subsorts,
    /// and also as the one element of a user list (`SortKItem` in `inj{SortBool, SortKItem}` is
    /// read at the list sort), so the order adds `element <= list` for every user list. Where
    /// those pairs close a cycle, the syntactic subsorts alone are the order.
    pub(crate) fn new(visible: &[&Sentence], subsorts: &PartialOrder<Sort>) -> Self {
        let places = PartialOrder::new(
            subsorts
                .direct_relations()
                .iter()
                .cloned()
                .chain(disambiguation_subsort_pairs(visible)),
        )
        .unwrap_or_else(|_| subsorts.clone());
        let lexical = visible
            .iter()
            .filter_map(|sentence| {
                let Sentence::SyntaxLexical { name, regex, .. } = sentence else {
                    return None;
                };
                parse_regex(regex).ok().map(|regex| (name.clone(), regex))
            })
            .collect::<BTreeMap<_, _>>();
        let mut tokens = Vec::new();
        let mut seen = BTreeSet::new();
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
            let [ProductionItem::RegexTerminal { regex }] = items.as_slice() else {
                continue;
            };
            // `#UpperId`, `#LowerId` and K's other `#` sorts are the lexemes of K's own syntax,
            // which no term of the definition holds a token of.
            if !attributes.has(AttributeKey::Token)
                || sort.name.starts_with('#')
                || !seen.insert((sort.clone(), regex.clone()))
            {
                continue;
            }
            if let Some(compiled) = TokenRegex::compile(regex, &lexical) {
                tokens.push((sort.clone(), compiled));
            }
        }
        Self { tokens, places }
    }

    /// The sorts at or below `sort` of which `name` is a whole token. A variable of `K` or
    /// `KItem` stands where a term of any sort does, so the sorts it might have been a token of
    /// say nothing about its place, and none are reported.
    pub(crate) fn shadowed(&self, name: &str, sort: &Sort) -> BTreeSet<Sort> {
        if sort.is_builtin(BuiltinSort::K) || sort.is_builtin(BuiltinSort::KItem) {
            return BTreeSet::new();
        }
        self.tokens
            .iter()
            .filter(|(token_sort, regex)| {
                (token_sort == sort || self.places.less_than_eq(token_sort, sort))
                    && regex.matches_whole(name)
            })
            .map(|(token_sort, _)| token_sort.clone())
            .collect()
    }

    /// [`Self::shadowed`], except that at `K` or `KItem`, where a term of every sort stands,
    /// every sort of which `name` is a whole token is reported. In a pattern a named variable
    /// there matches every term, so a name that is also a token may be one its author meant; in
    /// a rule the variable at `K` is the ordinary one, and [`Self::shadowed`] reports none.
    pub(crate) fn shadowed_in_pattern(&self, name: &str, sort: &Sort) -> BTreeSet<Sort> {
        if sort.is_builtin(BuiltinSort::K) || sort.is_builtin(BuiltinSort::KItem) {
            return self
                .tokens
                .iter()
                .filter(|(_, regex)| regex.matches_whole(name))
                .map(|(token_sort, _)| token_sort.clone())
                .collect();
        }
        self.shadowed(name, sort)
    }

    /// [`Self::shadowed`] at every sort the variable `name` stands at in `sentence`, or none
    /// where the sentence writes a sort cast on the variable `name` (`F:KoreId`): a cast on a
    /// variable is how K text declares one, so the author states a variable there, and the rule
    /// reads what they wrote.
    pub(crate) fn shadowed_in(&self, sentence: &Sentence, name: &str) -> BTreeSet<Sort> {
        if has_written_cast(sentence, name) {
            return BTreeSet::new();
        }
        variable_sorts(sentence, name)
            .iter()
            .flat_map(|sort| self.shadowed(name, sort))
            .collect()
    }
}

/// The sorts the occurrences of variable `name` stand at in `sentence`: the sort a variable
/// records, or the sort of the semantic cast that wraps it, which sort inference puts around
/// every variable it types and which a written `X:S` is.
fn variable_sorts(sentence: &Sentence, name: &str) -> BTreeSet<Sort> {
    let mut sorts = BTreeSet::new();
    let is_named = |term: &Term| matches!(term.unannotated(), Term::Variable { name: found, .. } if found == name);
    for (_, root) in sentence.terms() {
        root.visit_preorder(&mut |term| {
            let term = term.unannotated();
            if let Term::Variable {
                name: found,
                sort: Some(sort),
            } = term
                && found == name
            {
                sorts.insert(sort.clone());
            } else if let Term::Apply { label, arguments } = term
                && let Some(GeneratedLabel::SemanticCast { sort_text }) = label.generated()
                && !sort_text.contains('{')
                && let [argument] = arguments.as_slice()
                && is_named(argument)
            {
                sorts.insert(Sort::new(sort_text));
            }
        });
    }
    sorts
}

/// Whether `sentence` writes a semantic cast on the variable `name`. Sort inference records a
/// variable's sort with a cast of its own (`insert_inferred_casts`), which it builds with no
/// metadata, and the parser locates every node it reads from the source; so a cast that carries a
/// source span is one the text wrote. A sentence with no spans, such as one loaded from JSON, has
/// none that counts as written, and its variables are not located for the checks either.
pub(crate) fn has_written_cast(sentence: &Sentence, name: &str) -> bool {
    let mut pending = sentence.terms().map(|(_, root)| root).collect::<Vec<_>>();
    // Invariant: every term popped so far that is a located cast was not on `name`, and
    // `pending` holds the subterms not yet examined, annotations kept.
    while let Some(term) = pending.pop() {
        let located = term
            .metadata()
            .is_some_and(|metadata| metadata.span.is_some());
        if located
            && let Term::Apply { label, arguments } = term.unannotated()
            && let Some(GeneratedLabel::SemanticCast { .. }) = label.generated()
            && let [argument] = arguments.as_slice()
            && matches!(argument.unannotated(), Term::Variable { name: found, .. } if found == name)
        {
            return true;
        }
        pending.extend(term.children());
    }
    false
}

/// The named variables of a pattern `sentence` spelled as a token of a sort at or below a sort
/// they stand at ([`TokenShadows::shadowed_in_pattern`], so a place of `K` or `KItem` counts), in
/// order of first occurrence, each once per place: `(name, place, token sorts)`. A variable
/// `excluded` names (generated or anonymous, which no author spelled), and a set variable, is
/// none; how often a variable occurs does not matter, since in a pattern one occurrence already
/// matches every term where it stands.
pub(crate) fn shadowing_variables(
    shadows: &TokenShadows,
    sentence: &Sentence,
    excluded: impl Fn(&str) -> bool,
) -> Vec<(String, Sort, BTreeSet<Sort>)> {
    let mut names = Vec::new();
    let mut seen = BTreeSet::new();
    for (_, root) in sentence.terms() {
        root.visit_preorder(&mut |term| {
            if let Term::Variable { name, .. } = term.unannotated()
                && !name.starts_with('@')
                && !excluded(name)
                && seen.insert(name.clone())
            {
                names.push(name.clone());
            }
        });
    }
    let mut found = Vec::new();
    for name in names {
        if has_written_cast(sentence, &name) {
            continue;
        }
        for place in variable_sorts(sentence, &name) {
            let sorts = shadows.shadowed_in_pattern(&name, &place);
            if !sorts.is_empty() {
                found.push((name.clone(), place, sorts));
            }
        }
    }
    found
}

/// The advice for a variable `name` spelled as a token of each of `sorts`: the `#token` literal
/// that writes the token in a rule.
pub(crate) fn token_spellings(name: &str, sorts: &BTreeSet<Sort>) -> String {
    sorts
        .iter()
        .map(|sort| format!("#token({name:?}, {:?})", sort.to_string()))
        .collect::<Vec<_>>()
        .join(" or ")
}
