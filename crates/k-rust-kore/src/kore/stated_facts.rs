//! The facts a KORE text states of its symbols in written sentences, each recognised by its
//! form: one value, apart and one way.
//!
//! A symbol declared with no attribute is a relation: it has a value, one value, injectivity or
//! distinctness from another symbol only where a sentence says so (introduction-to-matching-logic
//! .tex:955-959, quoted at kk:t396-ctor-attribute-alone). A sentence states what it states
//! whatever attributes it or its symbols carry (kk:t396 reason (2)-(3), kk:t397 reason (2)), so
//! these facts are read from the sentence's form alone. Every reader of the facts (the
//! backend's load, its axiom classification, the binding) calls [`stated_fact`], so there is one
//! form and one implementation, as for [`super::errata`].
//!
//! The library never refuses: a sentence of no form states none of these facts, and that is
//! only the absence of an entry.

use std::collections::{BTreeMap, BTreeSet};

use super::ast::{Definition, Module, Pattern, Sentence, Sort, Variable, VariableKind};
use super::errata::{Declarations, matching_in, unit_no_confusion_under_sort_parameters};
use super::query::{attribute, sentence_attributes};
use super::silence::Silence;

/// A fact one sentence states of its symbols, each named by its KORE name.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum StatedFact {
    /// Form F1: `\exists{R}(V:S, \equals{S, R}(V:S, f(X1:S1, ..., Xn:Sn)))`, or with the
    /// `\equals` operands exchanged. `f(x̄)` is exactly one element at every argument
    /// (introduction-to-matching-logic.tex:960-964; kk:t397-functional-attribute-alone reason
    /// (1), its [ruling.kore] (2); kk:t423-unstated-fact-conditional-end reason (1)). `f` may be
    /// a sort-parametric symbol applied at the axiom's own sort variables, and then the fact
    /// holds at every instance of `f` ([`stated_fact`]).
    OneValue(String),
    /// Form F2: `\not{S}(\and{S}(f(X1, ..., Xm), g(Y1, ..., Yn)))`, `f` and `g` different, in
    /// either operand order: no element is in both images (tex:1011-1027, quoted at kk:t396).
    /// The two names are in the order the sentence writes them.
    Apart(String, String),
    /// Form F3: `\implies{S}(\and{S}(f(X1, ..., Xn), f(Y1, ..., Yn)), f(\and{S1}(X1, Y1), ...,
    /// \and{Sn}(Xn, Yn)))`, each inner `\and` in either order: "no confusion, same constructor"
    /// (tex:1011-1027, quoted at kk:t396).
    OneWay(String),
}

/// The fact `sentence` states by its form, read against `declarations`' definition, if it
/// states one.
///
/// Every form is an `axiom` whose pattern is the form itself: nothing around the `\exists`, the
/// `\not` or the `\implies`. The axiom's sort parameters and the connectives' sorts are not part
/// of the match: a predicate pattern's meaning does not depend on its result sort. The
/// applied symbols are applied with no sort arguments and declared once without sort
/// parameters, but for F1's symbol, which may also be one declared once with sort parameters
/// and applied at pairwise different sort variables of the axiom. An axiom with sort parameters
/// holds at every instance of them, so F1 written at the symbol's instance at the axiom's own
/// sort variables states one value at every instance of the symbol: `f{T̄}(X̄)` is `f{S̄}(X̄)`
/// with `T̄` for the axiom's `S̄`. Every `Xi`, `Yi` and `V` is an element variable; the `Xi` are pairwise different
/// and different from `V` (F1), from every `Yi` (F2, F3), the `Yi` pairwise different too,
/// by name. Renaming the variables and exchanging the operands of `\equals` (symmetric) or of
/// `\and` (an intersection, tex:732-736) give the same sentence, so each counts.
///
/// A variant that states a weaker sentence is not read, since reading it as the fact would be
/// stronger than the text: a repeated variable, an argument that is no variable, a variable
/// shared between F2's operands, a set variable, a symbol applied with sort arguments (F2,
/// F3), or at sort arguments of which some is no sort variable of the axiom or two are the same
/// variable (F1: such an axiom states one value only at some instances, which this reader, that
/// records one value for every instance, does not record; a named limit, and the conservative
/// absence of a fact). Three
/// equivalent spellings are not read either, a named limit of this reader: F2 written as
/// `\implies(\and(f(X̄), g(Ȳ)), \bottom)`, an `\and` of more than two operands, a form inside
/// `\forall`.
///
/// The sentence's attributes are not part of the match, with two exceptions. A sentence
/// carrying `simplification{}()` is a claim, no sentence of the theory
/// (kk:t217-simp-ens), and states no fact. A sentence that is a compiler erratum
/// ([`matching_in`]) is out of the theory and states no fact.
///
/// A sentence at a named silence ([`passed_silence`]) states no fact either: the reader passes
/// it, and does not read it as what its pattern would state.
#[must_use]
pub fn stated_fact(declarations: &Declarations<'_>, sentence: &Sentence) -> Option<StatedFact> {
    let Sentence::Axiom {
        parameters,
        pattern,
        ..
    } = sentence
    else {
        return None;
    };
    let fact = form(declarations, parameters, pattern)?;
    if attribute(sentence_attributes(sentence), "simplification").is_some()
        || matching_in(declarations, sentence).is_some()
        || passed_silence(declarations, sentence).is_some()
    {
        return None;
    }
    Some(fact)
}

/// The named silence `sentence` stands at, read against `declarations`' definition, if it
/// stands at one: a sentence of the theory whose statement no ruling gives, so it is neither
/// read as a fact nor left out.
///
/// Today that is [`Silence::UNIT_NO_CONFUSION_UNDER_SORT_PARAMETERS`]: kk:t100-ctor-unit's
/// erratum form in everything but the axiom's sort parameters
/// ([`unit_no_confusion_under_sort_parameters`]). A sentence carrying `simplification{}()` is
/// a claim, no sentence of the theory (kk:t217-simp-ens), and stands at no silence.
#[must_use]
pub fn passed_silence(declarations: &Declarations<'_>, sentence: &Sentence) -> Option<Silence> {
    (attribute(sentence_attributes(sentence), "simplification").is_none()
        && unit_no_confusion_under_sort_parameters(declarations, sentence))
    .then_some(Silence::UNIT_NO_CONFUSION_UNDER_SORT_PARAMETERS)
}

fn form(
    declarations: &Declarations<'_>,
    parameters: &[String],
    pattern: &Pattern,
) -> Option<StatedFact> {
    match pattern {
        Pattern::Exists { variable, body, .. } => {
            let Pattern::Equals { left, right, .. } = body.as_ref() else {
                return None;
            };
            let application = match (left.as_ref(), right.as_ref()) {
                (Pattern::Variable(bound), application)
                | (application, Pattern::Variable(bound))
                    if bound == variable.as_ref() && bound.kind == VariableKind::Element =>
                {
                    application
                }
                _ => return None,
            };
            let (symbol, xs) = plain_application(declarations, application)
                .or_else(|| every_instance_application(declarations, parameters, application))?;
            let mut seen = BTreeSet::from([variable.name.as_str()]);
            all_new(&mut seen, &xs).then(|| StatedFact::OneValue(symbol.to_owned()))
        }
        Pattern::Not { argument, .. } => {
            let [left, right] = two_conjuncts(argument)?;
            let (f, xs) = plain_application(declarations, left)?;
            let (g, ys) = plain_application(declarations, right)?;
            let mut seen = BTreeSet::new();
            (f != g && all_new(&mut seen, &xs) && all_new(&mut seen, &ys))
                .then(|| StatedFact::Apart(f.to_owned(), g.to_owned()))
        }
        Pattern::Implies { left, right, .. } => {
            let [first, second] = two_conjuncts(left)?;
            let (f, xs) = plain_application(declarations, first)?;
            let (f_again, ys) = plain_application(declarations, second)?;
            let Pattern::Application { symbol, arguments } = right.as_ref() else {
                return None;
            };
            let mut seen = BTreeSet::new();
            let paired = arguments.len() == xs.len()
                && xs.len() == ys.len()
                && arguments.iter().zip(xs.iter().zip(&ys)).all(|(z, (x, y))| {
                    two_conjuncts(z).is_some_and(|[a, b]| {
                        let (a, b) = (as_variable(a), as_variable(b));
                        (a == Some(*x) && b == Some(*y)) || (a == Some(*y) && b == Some(*x))
                    })
                });
            (f == f_again
                && symbol.name == f
                && symbol.sort_parameters.is_empty()
                && paired
                && all_new(&mut seen, &xs)
                && all_new(&mut seen, &ys))
            .then(|| StatedFact::OneWay(f.to_owned()))
        }
        _ => None,
    }
}

/// The two operands of `pattern` when it is an `\and` of exactly two.
fn two_conjuncts(pattern: &Pattern) -> Option<[&Pattern; 2]> {
    match pattern {
        Pattern::And { arguments, .. } => match arguments.as_slice() {
            [left, right] => Some([left, right]),
            _ => None,
        },
        _ => None,
    }
}

fn as_variable(pattern: &Pattern) -> Option<&Variable> {
    match pattern {
        Pattern::Variable(variable) => Some(variable),
        _ => None,
    }
}

/// The name and the element-variable arguments of `pattern` when it applies, with no sort
/// arguments, a symbol declared once without sort parameters, to element variables only.
fn plain_application<'p>(
    declarations: &Declarations<'_>,
    pattern: &'p Pattern,
) -> Option<(&'p str, Vec<&'p Variable>)> {
    let Pattern::Application { symbol, arguments } = pattern else {
        return None;
    };
    let (declared, ..) = declarations.sole(&symbol.name)?;
    if !symbol.sort_parameters.is_empty() || !declared.sort_parameters.is_empty() {
        return None;
    }
    let variables = arguments
        .iter()
        .map(|argument| match argument {
            Pattern::Variable(variable) if variable.kind == VariableKind::Element => Some(variable),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some((symbol.name.as_str(), variables))
}

/// The name and the element-variable arguments of `pattern` when it applies a symbol declared
/// once with sort parameters at pairwise different sort variables of the axiom (`parameters`),
/// one for each of the declaration's, to element variables only: an axiom with sort parameters
/// holds at every instance of them, so what it states of this application it states of the
/// symbol at every instance. Read for F1 only ([`stated_fact`]).
fn every_instance_application<'p>(
    declarations: &Declarations<'_>,
    parameters: &[String],
    pattern: &'p Pattern,
) -> Option<(&'p str, Vec<&'p Variable>)> {
    let Pattern::Application { symbol, arguments } = pattern else {
        return None;
    };
    let (declared, ..) = declarations.sole(&symbol.name)?;
    if declared.sort_parameters.is_empty()
        || symbol.sort_parameters.len() != declared.sort_parameters.len()
    {
        return None;
    }
    let mut instance = BTreeSet::new();
    let at_axiom_variables = symbol.sort_parameters.iter().all(|sort| match sort {
        Sort::Variable(name) => parameters.contains(name) && instance.insert(name.as_str()),
        Sort::Application { .. } => false,
    });
    if !at_axiom_variables {
        return None;
    }
    let variables = arguments
        .iter()
        .map(|argument| match argument {
            Pattern::Variable(variable) if variable.kind == VariableKind::Element => Some(variable),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some((symbol.name.as_str(), variables))
}

/// Whether every name of `variables` is new to `seen`, recording each.
fn all_new<'v>(seen: &mut BTreeSet<&'v str>, variables: &[&'v Variable]) -> bool {
    variables
        .iter()
        .all(|variable| seen.insert(variable.name.as_str()))
}

/// The facts the sentences of a module and of the modules it imports state ([`stated_fact`]).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct StatedFacts {
    one_value: BTreeSet<String>,
    /// Each pair with the lesser name first: apartness is symmetric.
    apart: BTreeSet<(String, String)>,
    one_way: BTreeSet<String>,
    /// The symbols of no argument, declared once without sort parameters: one way holds of
    /// each with no sentence, since `c() ∧ c() → c()` holds of every pattern `c()`.
    nullary: BTreeSet<String>,
}

impl StatedFacts {
    /// Whether a sentence states that `symbol` has one value (F1).
    #[must_use]
    pub fn one_value(&self, symbol: &str) -> bool {
        self.one_value.contains(symbol)
    }

    /// Whether a sentence states that `f` and `g` share no element (F2).
    #[must_use]
    pub fn apart(&self, f: &str, g: &str) -> bool {
        let pair = if f <= g { (f, g) } else { (g, f) };
        self.apart
            .iter()
            .any(|(a, b)| (a.as_str(), b.as_str()) == pair)
    }

    /// Whether `symbol` is one way: a sentence states it (F3), or `symbol` takes no argument.
    #[must_use]
    pub fn one_way(&self, symbol: &str) -> bool {
        self.one_way.contains(symbol) || self.nullary.contains(symbol)
    }

    /// The symbols a sentence states `symbol` apart from, in name order.
    #[must_use]
    pub fn apart_from(&self, symbol: &str) -> BTreeSet<&str> {
        self.apart
            .iter()
            .filter_map(|(a, b)| {
                if a == symbol {
                    Some(b.as_str())
                } else if b == symbol {
                    Some(a.as_str())
                } else {
                    None
                }
            })
            .collect()
    }

    fn record(&mut self, fact: StatedFact) {
        match fact {
            StatedFact::OneValue(symbol) => {
                self.one_value.insert(symbol);
            }
            StatedFact::Apart(f, g) => {
                self.apart.insert(if f <= g { (f, g) } else { (g, f) });
            }
            StatedFact::OneWay(symbol) => {
                self.one_way.insert(symbol);
            }
        }
    }
}

/// The facts the sentences of the module `module` of `definition` and of every module it
/// imports, directly or not, state. A module the definition does not hold states nothing.
#[must_use]
pub fn stated_facts(definition: &Definition, module: &str) -> StatedFacts {
    let modules = definition
        .modules
        .iter()
        .map(|module| (module.name.as_str(), module))
        .collect::<BTreeMap<_, _>>();
    let mut reached = BTreeSet::new();
    let mut pending = vec![module];
    while let Some(name) = pending.pop() {
        let Some(found) = modules.get(name) else {
            continue;
        };
        if !reached.insert(name) {
            continue;
        }
        pending.extend(
            found
                .sentences
                .iter()
                .filter_map(|sentence| match sentence {
                    Sentence::Import { module, .. } => Some(module.as_str()),
                    _ => None,
                }),
        );
    }
    let declarations = Declarations::indexed(definition);
    stated_facts_of(&declarations, reached.into_iter().map(|name| modules[name])).facts
}

/// What [`stated_facts_of`] read from the sentences of some modules. A position is a
/// sentence's module's name and its index among that module's sentences.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct StatedFactsReading<'m> {
    /// The facts the sentences state.
    pub facts: StatedFacts,
    /// The position of every sentence read as a fact.
    pub read: Vec<(&'m str, usize)>,
    /// The position of every sentence at a named silence ([`passed_silence`]), with the
    /// silence: passed, neither read as a fact nor left out.
    pub passed: Vec<((&'m str, usize), Silence)>,
}

/// The facts the sentences of `modules` state, read against `declarations`' definition, with
/// the position of every sentence read as a fact and of every sentence passed at a named
/// silence. A reader that also classifies the sentences (the backend's load) takes both kinds
/// of position as read, so no sentence is both a fact and something else, and a sentence at a
/// silence is classified as nothing it might be read as.
#[must_use]
pub fn stated_facts_of<'m>(
    declarations: &Declarations<'_>,
    modules: impl IntoIterator<Item = &'m Module>,
) -> StatedFactsReading<'m> {
    let mut facts = StatedFacts::default();
    let mut read = Vec::new();
    let mut passed = Vec::new();
    for module in modules {
        for (index, sentence) in module.sentences.iter().enumerate() {
            match sentence {
                Sentence::SymbolDeclaration {
                    symbol,
                    argument_sorts,
                    ..
                } if argument_sorts.is_empty()
                    && symbol.sort_parameters.is_empty()
                    && declarations.sole(&symbol.name).is_some() =>
                {
                    facts.nullary.insert(symbol.name.clone());
                }
                _ => {
                    let position = (module.name.as_str(), index);
                    if let Some(silence) = passed_silence(declarations, sentence) {
                        passed.push((position, silence));
                    } else if let Some(fact) = stated_fact(declarations, sentence) {
                        facts.record(fact);
                        read.push(position);
                    }
                }
            }
        }
    }
    StatedFactsReading {
        facts,
        read,
        passed,
    }
}
