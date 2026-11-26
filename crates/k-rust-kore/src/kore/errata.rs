//! Compiler errata: written KORE sentences that the K text does not state, each recognised by
//! the exact form its ruling gives, and by nothing else.
//!
//! An erratum is matched by the sentence's form in the definition it belongs to, never by which
//! compiler wrote the text: a reader of a KORE text cannot know that. The frontend leaves a
//! matching sentence out of what it emits, a comparison of two texts accepts a sentence only
//! one side holds when it matches, naming the entry, and the backend leaves a matching sentence
//! of a text it loads out of the theory, recording it. All call [`matching`], so there is one
//! form and one implementation.

use super::ast::{Definition, Pattern, Sentence, Sort, VariableKind};
use super::query::{
    attribute, attribute_string, cell_collection_instance_sort, cell_collection_sort,
    library_set_sort,
};

/// An erratum a sentence can match.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Erratum {
    /// kk:t35-set-concat-overlap, [ruling.kore] (4): the unconditional idempotency axiom of a
    /// nilpotent set concatenation. `\equals{S, R}(f(K:S, K:S), K:S)` states `K K = K` at every
    /// set, and `SET.concat` has no value on two sets with an element in common (domains.md
    /// 705-709), so at a set with an element the left side has no value and the right one has:
    /// the text with the sentence has no model.
    T35,
    /// kk:t446-cell-collection-nojunk-erratum, [ruling.kore] (1): the one-step no-junk sentence
    /// `\or{Y}(\exists{Y}(V:C, inj{C, Y}(V:C)), \bottom{Y}())` at the sort `Y` of a `Set` or
    /// `Map` cell collection, `C` its instance sort, scoped by kk:t405-hook-attribute
    /// [ruling.kore] (5)'s test of a cell collection's sort. It states that every element of `Y`
    /// is the injection of one instance. K's text states what the elements of `Y` are, the
    /// finite collections of instances built from the unit, the element and the concatenation,
    /// the empty one among them (t446 [ruling] and reason (1)-(2)), and names no injection of a
    /// cell among their generators: the sentence is one the text does not state (reason (4)).
    T446,
}

impl Erratum {
    /// The id of the entry that rules the erratum.
    #[must_use]
    pub fn id(self) -> &'static str {
        match self {
            Self::T35 => "kk:t35-set-concat-overlap",
            Self::T446 => "kk:t446-cell-collection-nojunk-erratum",
        }
    }
}

/// The erratum `sentence` of `definition` is, if it is one: the one whose form it has, among
/// [`Erratum::T35`]'s (`idempotent_set_concatenation`) and [`Erratum::T446`]'s
/// (`cell_collection_injection_no_junk`). Each form is checked on the sentence's own shape
/// before any declaration of `definition` is read. The axiom's own attributes are part of
/// neither match.
#[must_use]
pub fn matching(definition: &Definition, sentence: &Sentence) -> Option<Erratum> {
    if idempotent_set_concatenation(definition, sentence) {
        Some(Erratum::T35)
    } else if cell_collection_injection_no_junk(definition, sentence) {
        Some(Erratum::T446)
    } else {
        None
    }
}

/// Whether `sentence` has [`Erratum::T35`]'s form in `definition`.
///
/// The form: an axiom `axiom{R} \equals{S, R}(f(K:S, K:S), K:S)`, its pattern the `\equals`
/// itself (unconditional: no `\implies`, `\and` or requires around it), matched up to the names
/// of `R` and `K`, where `R` is the axiom's one sort parameter, `K` is an element variable of
/// sort `S` written in all three places, and `f` is a symbol applied with no sort arguments,
/// declared once without sort parameters and with `hook{}("SET.concat")`.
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
fn idempotent_set_concatenation(definition: &Definition, sentence: &Sentence) -> bool {
    let Sentence::Axiom {
        parameters,
        pattern,
        ..
    } = sentence
    else {
        return false;
    };
    let [result_parameter] = parameters.as_slice() else {
        return false;
    };
    let Pattern::Equals {
        operand_sort,
        result_sort: Sort::Variable(result_variable),
        left,
        right,
    } = pattern.as_ref()
    else {
        return false;
    };
    if result_variable != result_parameter {
        return false;
    }
    let (Pattern::Application { symbol, arguments }, Pattern::Variable(variable)) =
        (left.as_ref(), right.as_ref())
    else {
        return false;
    };
    let [Pattern::Variable(first), Pattern::Variable(second)] = arguments.as_slice() else {
        return false;
    };
    if variable.kind != VariableKind::Element
        || first != variable
        || second != variable
        || variable.sort != **operand_sort
        || !symbol.sort_parameters.is_empty()
    {
        return false;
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
        return false;
    };
    if !declared.sort_parameters.is_empty()
        || attribute_string(attributes, "hook") != Some("SET.concat")
    {
        return false;
    }
    let Sort::Application {
        name: result_name,
        arguments: result_arguments,
    } = result_sort
    else {
        return false;
    };
    result_arguments.is_empty()
        && library_set_sort(definition, result_name)
        && !cell_collection_sort(definition, result_name)
}

/// Whether `sentence` has [`Erratum::T446`]'s form in `definition`
/// (kk:t446-cell-collection-nojunk-erratum [ruling.kore] (1)).
///
/// The form: an axiom `axiom{} \or{Y}(\exists{Y}(V:C, inj{C, Y}(V:C)), \bottom{Y}())`, with no
/// sort parameter and nothing around the `\or`. The `\or` has exactly these two operands, in this
/// order: one `\exists` over an element variable `V` of sort `C`, whose body is `inj{C, Y}`
/// applied to `V` and nothing else, and `\bottom{Y}()`. It is matched up to renaming `V`. The
/// conditions, each read from the written text:
///
/// - `inj` is the symbol declared with `sortInjection{}()`: the applied symbol's one declaration
///   carries that attribute, whatever its name;
/// - `Y` is a sort applied to no arguments, declared with `hook{}("SET.Set")` or
///   `hook{}("MAP.Map")`, that passes kk:t405-hook-attribute [ruling.kore] (5)'s test of a cell
///   collection's sort ([`cell_collection_sort`]);
/// - `C` is that test's instance sort ([`cell_collection_instance_sort`]).
///
/// Not this form (t446 [ruling.kore] (4)): an optional cell's no-junk, whose sort carries no
/// collection hook and whose `\or` has the absent cell as a further operand; a `List` cell
/// collection, which kk:t405-hook-attribute leaves to kk:t207-hook-result-sort; a sentence at
/// `Y` with any further disjunct; and a sentence of the same meaning in another form. Each of
/// those stays in the theory with what it states.
fn cell_collection_injection_no_junk(definition: &Definition, sentence: &Sentence) -> bool {
    let Sentence::Axiom {
        parameters,
        pattern,
        ..
    } = sentence
    else {
        return false;
    };
    if !parameters.is_empty() {
        return false;
    }
    let Pattern::Or {
        sort: collection,
        arguments: disjuncts,
    } = pattern.as_ref()
    else {
        return false;
    };
    let [
        Pattern::Exists {
            sort: exists_sort,
            variable,
            body,
        },
        Pattern::Bottom { sort: bottom_sort },
    ] = disjuncts.as_slice()
    else {
        return false;
    };
    let Pattern::Application {
        symbol: injection,
        arguments: injected,
    } = body.as_ref()
    else {
        return false;
    };
    let [Pattern::Variable(argument)] = injected.as_slice() else {
        return false;
    };
    let [instance, target] = injection.sort_parameters.as_slice() else {
        return false;
    };
    if exists_sort != collection
        || bottom_sort != collection
        || target != collection
        || variable.kind != VariableKind::Element
        || argument != variable.as_ref()
        || variable.sort != *instance
    {
        return false;
    }
    let Sort::Application {
        name: collection_name,
        arguments: collection_arguments,
    } = collection
    else {
        return false;
    };
    if !collection_arguments.is_empty() {
        return false;
    }
    let declarations = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                symbol: declared,
                attributes,
                ..
            } if declared.name == injection.name => Some(attributes),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [attributes] = declarations.as_slice() else {
        return false;
    };
    attribute(attributes, "sortInjection").is_some()
        && cell_collection_instance_sort(definition, collection_name) == Some(instance)
}
