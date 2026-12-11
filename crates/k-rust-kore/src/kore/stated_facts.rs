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
use super::errata::{
    Declarations, expanded_axiom, matching_in, unit_no_confusion_under_sort_parameters,
};
use super::query::{attribute, sentence_attributes};
use super::silence::Silence;

/// A fact one sentence states of its symbols, each named by its KORE name.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum StatedFact {
    /// Form F1: `\exists{R}(V:S, \equals{S, R}(V:S, f(X1:S1, ..., Xn:Sn)))`, or with the
    /// `\equals` operands exchanged. `f(x̄)` is exactly one element at every argument
    /// (introduction-to-matching-logic.tex:960-964; kk:t397-functional-attribute-alone reason
    /// (1), its [ruling.kore] (2); kk:t423-unstated-fact-conditional-end reason (1)). `f` may be
    /// a sort-parametric symbol applied at the axiom's own sort variables, and then the fact
    /// holds at every instance of `f` ([`stated_fact`]).
    OneValue(String),
    /// Form F1 written at an instance of a sort-parametric `f` that is not every instance: some
    /// sort argument is no sort variable (`par{SortS{}}`, `par{SortList{P}}`), or one variable
    /// of the axiom is at two positions (`pair{P, P}`). An axiom holds at every instance of its
    /// own sort variables, so `f` has exactly one value at every argument at each instance of
    /// `f` that these sort arguments give with sorts for the axiom's variables
    /// ([`StatedFacts::one_value_at`]), and nothing is stated at the others. Every sort
    /// variable in `sort_arguments` is one of the axiom's.
    OneValueAt {
        symbol: String,
        sort_arguments: Vec<Sort>,
    },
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
/// and applied at sort arguments whose sort variables are the axiom's. An axiom with sort
/// parameters holds at every instance of them, so F1 written at the symbol's instance at
/// pairwise different sort variables of the axiom states one value at every instance of the
/// symbol (`f{T̄}(X̄)` is `f{S̄}(X̄)` with `T̄` for the axiom's `S̄`; [`StatedFact::OneValue`]),
/// and F1 written at any other instance states it at the instances that instance gives
/// ([`StatedFact::OneValueAt`]; kk:t454 (3)). Every `Xi`, `Yi` and `V` is an element variable; the `Xi` are pairwise different
/// and different from `V` (F1), from every `Yi` (F2, F3), the `Yi` pairwise different too,
/// by name. Renaming the variables and exchanging the operands of `\equals` (symmetric) or of
/// `\and` (an intersection, tex:732-736) give the same sentence, so each counts.
///
/// A variant that states a weaker sentence is not read, since reading it as the fact would be
/// stronger than the text: a repeated variable, an argument that is no variable, a variable
/// shared between F2's operands, a set variable, a symbol applied with sort arguments (F2,
/// F3), or at sort arguments that name a sort variable the axiom does not declare (F1). Three
/// equivalent spellings are not read either, a named limit of this reader: F2 written as
/// `\implies(\and(f(X̄), g(Ȳ)), \bottom)`, an `\and` of more than two operands, F2 or F3
/// inside `\forall`.
///
/// F1 is read under a prefix of `\forall` binders, `\forall X_i1. .. \forall X_ik. \exists V. ..`,
/// where each binder is an element variable that is one of the application's arguments `Xi`
/// (name and sort) and no two binders are one variable. An axiom holds in a model where it
/// denotes the whole carrier at every valuation of its free variables (tex:769-786), and
/// `\forall X. P`, which is `\not(\exists X. \not(P))` (tex:685), denotes the whole carrier at a
/// valuation exactly where `P` does at every value of `X` (tex:737-741), so binding a free
/// variable of the axiom by `\forall` states the same sentence; the text's own functional
/// axiom is written so, "\forall x . \exists y . f(x) = y" (tex:960-964). A binder that is not one of the
/// arguments (a variable the body does not hold, or `V` itself) is a variant this reader does not
/// read.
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

/// The fact a sentence at [`Silence::UNIT_NO_CONFUSION_UNDER_SORT_PARAMETERS`] states, read as
/// its aliases expand it: kk:t833-erratum-parametric-variant (settled) rules such a sentence, an
/// axiom whose sort variables its pattern does not use, a fact of the text, its pattern read as
/// written ((2), (3)), so its F2 or F3 form states the apartness or one way it writes. `None` for
/// every other sentence. [`stated_fact`] does not read it, for the readers that still pass it
/// (the backend's load, whose run answers unsupported there: DEEPREVIEW K035); the boundary
/// checker reads it with this.
#[must_use]
pub fn variant_fact(declarations: &Declarations<'_>, sentence: &Sentence) -> Option<StatedFact> {
    passed_silence(declarations, sentence)?;
    let expanded = expanded_axiom(declarations, sentence);
    let Sentence::Axiom {
        parameters,
        pattern,
        ..
    } = expanded.as_ref().unwrap_or(sentence)
    else {
        return None;
    };
    form(declarations, parameters, pattern)
}

fn form(
    declarations: &Declarations<'_>,
    parameters: &[String],
    pattern: &Pattern,
) -> Option<StatedFact> {
    match pattern {
        Pattern::Exists { variable, body, .. } => {
            one_value_form(declarations, parameters, variable, body).map(|(fact, _)| fact)
        }
        Pattern::Forall { .. } => {
            let mut binders = Vec::new();
            let mut inner = pattern;
            while let Pattern::Forall { variable, body, .. } = inner {
                binders.push(variable.as_ref());
                inner = body;
            }
            let Pattern::Exists { variable, body, .. } = inner else {
                return None;
            };
            let (fact, xs) = one_value_form(declarations, parameters, variable, body)?;
            let mut seen = BTreeSet::new();
            (binders
                .iter()
                .all(|binder| binder.kind == VariableKind::Element && xs.contains(binder))
                && all_new(&mut seen, &binders))
            .then_some(fact)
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

/// Form F1's body, `\equals(V, f(X̄))` under the `\exists` binding `variable` (V), as
/// [`form`] reads it: the fact, and the element variables `X̄` the application takes.
fn one_value_form<'p>(
    declarations: &Declarations<'_>,
    parameters: &[String],
    variable: &'p Variable,
    body: &'p Pattern,
) -> Option<(StatedFact, Vec<&'p Variable>)> {
    let Pattern::Equals { left, right, .. } = body else {
        return None;
    };
    let application = match (left.as_ref(), right.as_ref()) {
        (Pattern::Variable(bound), application) | (application, Pattern::Variable(bound))
            if bound == variable && bound.kind == VariableKind::Element =>
        {
            application
        }
        _ => return None,
    };
    let VariableApplication {
        symbol,
        arguments: xs,
        instance,
    } = match plain_application(declarations, application) {
        Some((symbol, arguments)) => VariableApplication {
            symbol,
            arguments,
            instance: None,
        },
        None => instance_application(declarations, parameters, application)?,
    };
    let mut seen = BTreeSet::from([variable.name.as_str()]);
    all_new(&mut seen, &xs).then(|| {
        let fact = match instance {
            None => StatedFact::OneValue(symbol.to_owned()),
            Some(sort_arguments) => StatedFact::OneValueAt {
                symbol: symbol.to_owned(),
                sort_arguments: sort_arguments.to_vec(),
            },
        };
        (fact, xs)
    })
}

/// The symbol `sentence` states one way of at every instance, when it is form F3 written at a
/// sort-parametric symbol: `axiom{P̄} \implies{S}(\and{S}(f{Q̄}(X1, ..., Xn), f{Q̄}(Y1, ..., Yn)),
/// f{Q̄}(\and{S1}(X1, Y1), ..., \and{Sn}(Xn, Yn)))`, `f` declared once with sort parameters, the
/// same sort arguments `Q̄` at the three applications, pairwise different sort variables of the
/// axiom's `P̄`, and the element variables as [`stated_fact`]'s F3 takes them. An axiom holds at
/// every instance of its sort parameters, so at every instance `f{T̄}` the injectivity holds: what
/// F3 states of a plain symbol, it states here of every instance of `f`. Kompile writes it so for
/// its sort-parametric constructors (`#location{S}`, `amb{S}`).
///
/// Not part of [`stated_fact`], which the backend's load also calls: reading the form there is a
/// change of the backend's facts, made in its own lane. A sentence carrying `simplification{}()`
/// or matching an erratum states nothing, as for [`stated_fact`].
#[must_use]
pub fn parametric_one_way(declarations: &Declarations<'_>, sentence: &Sentence) -> Option<String> {
    let Sentence::Axiom {
        parameters,
        pattern,
        ..
    } = sentence
    else {
        return None;
    };
    let Pattern::Implies { left, right, .. } = pattern.as_ref() else {
        return None;
    };
    let [first, second] = two_conjuncts(left)?;
    let applied = |pattern: &'_ Pattern| -> Option<(String, Vec<Sort>)> {
        let Pattern::Application { symbol, .. } = pattern else {
            return None;
        };
        Some((symbol.name.clone(), symbol.sort_parameters.clone()))
    };
    let (f, instance) = applied(first)?;
    if applied(second)? != (f.clone(), instance.clone())
        || applied(right)? != (f.clone(), instance.clone())
    {
        return None;
    }
    let (declared, ..) = declarations.sole(&f)?;
    let mut distinct = BTreeSet::new();
    if declared.sort_parameters.is_empty()
        || instance.len() != declared.sort_parameters.len()
        || !instance.iter().all(|sort| {
            matches!(sort, Sort::Variable(name) if parameters.contains(name) && distinct.insert(name.as_str()))
        })
    {
        return None;
    }
    let (xs, ys) = (element_arguments(first)?, element_arguments(second)?);
    let Pattern::Application { arguments, .. } = right.as_ref() else {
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
    (paired
        && all_new(&mut seen, &xs)
        && all_new(&mut seen, &ys)
        && attribute(sentence_attributes(sentence), "simplification").is_none()
        && matching_in(declarations, sentence).is_none())
    .then_some(f)
}

/// The arguments of `pattern` when it is an application to element variables only.
fn element_arguments(pattern: &Pattern) -> Option<Vec<&Variable>> {
    let Pattern::Application { arguments, .. } = pattern else {
        return None;
    };
    arguments
        .iter()
        .map(|argument| match argument {
            Pattern::Variable(variable) if variable.kind == VariableKind::Element => Some(variable),
            _ => None,
        })
        .collect()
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

/// An application of a symbol to element variables, as an F1 sentence writes it
/// ([`plain_application`], [`instance_application`]).
struct VariableApplication<'p> {
    symbol: &'p str,
    arguments: Vec<&'p Variable>,
    /// The instances the application states its symbol at: `None` for every instance, else
    /// the sort arguments written, over the axiom's sort variables.
    instance: Option<&'p [Sort]>,
}

/// The name, the element-variable arguments and the instance of `pattern` when it applies a
/// symbol declared once with sort parameters, at one sort argument for each of the
/// declaration's, every sort variable of which is one of the axiom's (`parameters`), to element
/// variables only. An axiom with sort parameters holds at every instance of them, so what it
/// states of this application it states of the symbol at every instance the sort arguments give
/// with sorts for the axiom's variables: at every instance where they are pairwise different
/// variables (the instance `None`), and at the instances of the sort arguments (`Some`)
/// otherwise. Read for F1 only ([`stated_fact`]).
fn instance_application<'p>(
    declarations: &Declarations<'_>,
    parameters: &[String],
    pattern: &'p Pattern,
) -> Option<VariableApplication<'p>> {
    let Pattern::Application { symbol, arguments } = pattern else {
        return None;
    };
    let (declared, ..) = declarations.sole(&symbol.name)?;
    if declared.sort_parameters.is_empty()
        || symbol.sort_parameters.len() != declared.sort_parameters.len()
        || !symbol
            .sort_parameters
            .iter()
            .all(|sort| variables_declared(sort, parameters))
    {
        return None;
    }
    let mut instance = BTreeSet::new();
    let every_instance = symbol.sort_parameters.iter().all(|sort| match sort {
        Sort::Variable(name) => instance.insert(name.as_str()),
        Sort::Application { .. } => false,
    });
    let instance = (!every_instance).then_some(symbol.sort_parameters.as_slice());
    let variables = arguments
        .iter()
        .map(|argument| match argument {
            Pattern::Variable(variable) if variable.kind == VariableKind::Element => Some(variable),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some(VariableApplication {
        symbol: symbol.name.as_str(),
        arguments: variables,
        instance,
    })
}

/// Whether every sort variable of `sort` is one of `parameters`.
fn variables_declared(sort: &Sort, parameters: &[String]) -> bool {
    match sort {
        Sort::Variable(name) => parameters.contains(name),
        Sort::Application { arguments, .. } => arguments
            .iter()
            .all(|argument| variables_declared(argument, parameters)),
    }
}

/// Whether `instance` is an instance of `written`, sort arguments of an axiom whose sort
/// variables stand for any sort: some sort for each variable of `written`, the same at each of
/// its positions, makes the two equal. One-sided: a sort variable of `instance` is one sort
/// the caller does not know, equal only to itself, so only a variable of `written` covers it.
fn instance_of(written: &[Sort], instance: &[Sort]) -> bool {
    fn bind<'s>(
        written: &'s Sort,
        instance: &'s Sort,
        bound: &mut BTreeMap<&'s str, &'s Sort>,
    ) -> bool {
        match written {
            Sort::Variable(name) => *bound.entry(name.as_str()).or_insert(instance) == instance,
            Sort::Application { name, arguments } => match instance {
                Sort::Application {
                    name: other,
                    arguments: others,
                } => {
                    name == other
                        && arguments.len() == others.len()
                        && arguments
                            .iter()
                            .zip(others)
                            .all(|(written, instance)| bind(written, instance, bound))
                }
                Sort::Variable(_) => false,
            },
        }
    }
    let mut bound = BTreeMap::new();
    written.len() == instance.len()
        && written
            .iter()
            .zip(instance)
            .all(|(written, instance)| bind(written, instance, &mut bound))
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
    /// For each symbol, the instances an F1 sentence is written at that are not every instance
    /// ([`StatedFact::OneValueAt`]), each as its sort arguments over the axiom's variables.
    one_value_at: BTreeMap<String, BTreeSet<Vec<Sort>>>,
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

    /// The instances of `symbol` at which an F1 sentence written at less than every instance
    /// states one value ([`StatedFact::OneValueAt`]), each as sort arguments whose sort
    /// variables are its axiom's and stand for any sort: the facts hold at every instance these
    /// give. Empty where none is written; [`Self::one_value`] covers every instance.
    pub fn one_value_instances(&self, symbol: &str) -> impl Iterator<Item = &[Sort]> {
        self.one_value_at
            .get(symbol)
            .into_iter()
            .flatten()
            .map(Vec::as_slice)
    }

    /// Whether a sentence states that `symbol` has one value at its instance `sort_arguments`:
    /// at every instance (F1, [`Self::one_value`]), or at an instance written that gives
    /// `sort_arguments` with some sort for each of its axiom's variables
    /// ([`Self::one_value_instances`]). A sort variable of `sort_arguments` is a sort the
    /// caller does not know, so only an axiom variable covers it.
    #[must_use]
    pub fn one_value_at(&self, symbol: &str, sort_arguments: &[Sort]) -> bool {
        self.one_value(symbol)
            || self
                .one_value_instances(symbol)
                .any(|written| instance_of(written, sort_arguments))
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

    pub(crate) fn record(&mut self, fact: StatedFact) {
        match fact {
            StatedFact::OneValue(symbol) => {
                self.one_value.insert(symbol);
            }
            StatedFact::OneValueAt {
                symbol,
                sort_arguments,
            } => {
                self.one_value_at
                    .entry(symbol)
                    .or_default()
                    .insert(sort_arguments);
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
