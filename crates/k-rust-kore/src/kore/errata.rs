//! Compiler errata: written KORE sentences that the K text does not state, each recognised by
//! the exact form its ruling gives, and by nothing else.
//!
//! An erratum is matched by the sentence's form in the definition it belongs to, never by which
//! compiler wrote the text: a reader of a KORE text cannot know that. The frontend leaves a
//! matching sentence out of what it emits, and a comparison of two texts accepts a sentence only
//! one side holds when it matches, naming the entry. Both call [`matching`], so there is one
//! form and one implementation.

use super::ast::{Definition, Pattern, Sentence, Sort, VariableKind};
use super::query::{attribute, attribute_string, cell_collection_sort};

/// An erratum a sentence can match.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Erratum {
    /// kk:t35-set-concat-overlap, [ruling.kore] (4): the unconditional idempotency axiom of a
    /// nilpotent set concatenation. `\equals{S, R}(f(K:S, K:S), K:S)` states `K K = K` at every
    /// set, and `SET.concat` has no value on two sets with an element in common (domains.md
    /// 705-709), so at a set with an element the left side has no value and the right one has:
    /// the text with the sentence has no model.
    T35,
}

impl Erratum {
    /// The id of the entry that rules the erratum.
    #[must_use]
    pub fn id(self) -> &'static str {
        match self {
            Self::T35 => "kk:t35-set-concat-overlap",
        }
    }
}

/// The erratum `sentence` of `definition` is, if it is one.
///
/// [`Erratum::T35`]'s form: an axiom `axiom{R} \equals{S, R}(f(K:S, K:S), K:S)`, its pattern the
/// `\equals` itself (unconditional: no `\implies`, `\and` or requires around it), matched up to
/// the names of `R` and `K`, where `R` is the axiom's one sort parameter, `K` is an element
/// variable of sort `S` written in all three places, and `f` is a symbol applied with no sort
/// arguments, declared once without sort parameters and with `hook{}("SET.concat")`. The axiom's
/// own attributes are not part of the match.
///
/// `S` must be a sort at which K's text states that nilpotence: the library's Set sort, by
/// kk:t405-hook-attribute [ruling.kore] (2)'s test ([`library_set_sort`]). At a sort without the
/// `SET.Set` hook, the hook's meaning is the open point kk:t207-hook-result-sort (7), and at a
/// `SET.Set` sort whose element is declared at another sort, (2) does not apply; in both cases
/// t35 states no erratum, so the sentence is not one.
///
/// The form leaves out an `f` whose result sort is a cell collection's sort
/// ([`cell_collection_sort`]): whether a cell Set collection's concatenation is nilpotent there,
/// or de-duplicates, is open (kk:t207-hook-result-sort (5)), and under de-duplication the
/// sentence holds. The form names `SET.concat` alone: `MAP.concat` is nilpotent too, but K's text
/// gives `_Map_` no `idem` (t35 (4)).
#[must_use]
pub fn matching(definition: &Definition, sentence: &Sentence) -> Option<Erratum> {
    let Sentence::Axiom {
        parameters,
        pattern,
        ..
    } = sentence
    else {
        return None;
    };
    let [result_parameter] = parameters.as_slice() else {
        return None;
    };
    let Pattern::Equals {
        operand_sort,
        result_sort: Sort::Variable(result_variable),
        left,
        right,
    } = pattern.as_ref()
    else {
        return None;
    };
    if result_variable != result_parameter {
        return None;
    }
    let (Pattern::Application { symbol, arguments }, Pattern::Variable(variable)) =
        (left.as_ref(), right.as_ref())
    else {
        return None;
    };
    let [Pattern::Variable(first), Pattern::Variable(second)] = arguments.as_slice() else {
        return None;
    };
    if variable.kind != VariableKind::Element
        || first != variable
        || second != variable
        || variable.sort != **operand_sort
        || !symbol.sort_parameters.is_empty()
    {
        return None;
    }
    let declarations = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                symbol: declared,
                result_sort,
                attributes,
                ..
            } if declared.name == symbol.name => Some((declared, result_sort, attributes)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [(declared, result_sort, attributes)] = declarations.as_slice() else {
        return None;
    };
    if !declared.sort_parameters.is_empty()
        || attribute_string(attributes, "hook") != Some("SET.concat")
    {
        return None;
    }
    let Sort::Application {
        name: result_name,
        arguments: result_arguments,
    } = result_sort
    else {
        return None;
    };
    if !result_arguments.is_empty()
        || !library_set_sort(definition, result_name)
        || cell_collection_sort(definition, result_name)
    {
        return None;
    }
    Some(Erratum::T35)
}

/// Whether the sort `name` passes kk:t405-hook-attribute [ruling.kore] (2)'s test of the
/// library's Set sort: it is declared exactly once, without sort parameters, with
/// `hook{}("SET.Set")` and an `element{}()` attribute naming a symbol declared exactly once,
/// without sort parameters, at the one argument sort `SortKItem{}`.
fn library_set_sort(definition: &Definition, name: &str) -> bool {
    let all = || {
        definition
            .modules
            .iter()
            .flat_map(|module| &module.sentences)
    };
    let sorts = all()
        .filter_map(|sentence| match sentence {
            Sentence::SortDeclaration {
                name: declared,
                parameters,
                attributes,
                ..
            } if declared == name => Some((parameters, attributes)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [(parameters, attributes)] = sorts.as_slice() else {
        return false;
    };
    if !parameters.is_empty() || attribute_string(attributes, "hook") != Some("SET.Set") {
        return false;
    }
    let Some(Pattern::Application { arguments, .. }) = attribute(attributes, "element") else {
        return false;
    };
    let [
        Pattern::Application {
            symbol: element,
            arguments: element_arguments,
        },
    ] = arguments.as_slice()
    else {
        return false;
    };
    if !element.sort_parameters.is_empty() || !element_arguments.is_empty() {
        return false;
    }
    let declarations = all()
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                symbol,
                argument_sorts,
                ..
            } if symbol.name == element.name => Some((symbol, argument_sorts)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [(declared, argument_sorts)] = declarations.as_slice() else {
        return false;
    };
    declared.sort_parameters.is_empty()
        && matches!(
            argument_sorts.as_slice(),
            [Sort::Application { name, arguments }] if name == "SortKItem" && arguments.is_empty()
        )
}
