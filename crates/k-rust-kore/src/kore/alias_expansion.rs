//! The alias expansion of a written pattern: each application of an alias replaced by what it
//! denotes, the alias's right side at the instance its sort arguments write with its arguments in
//! place of its parameters (kk:t480-alias-sort-instance (2)).
//!
//! An alias is an abbreviation, so a sentence that applies one states what its expansion states.
//! kk:t100-ctor-unit [ruling.kore] (4), as the owner's ruling of 2026-12-01 states it (00dc47dfde),
//! compares the expansion with an erratum's form: a sentence that expands to the form is of it,
//! whether or not it spells it with an alias, since otherwise one sentence would leave or stay in
//! the theory by its notation. The same reading holds of every erratum a form defines
//! (k-rust-a8, BOUNDALIAS): [`super::errata::matching_expanded_in`] reads it.
//!
//! The expansion is the one the native kore.k computes (its section 15, `expand`), with the same
//! stops:
//!
//! - a recursive alias applied ([`Stop::Recursive`]): an alias reached again from its own right
//!   side, through the right sides of the aliases they apply (kore.k's `recReached`). What such an
//!   application denotes is kk:t481-recursive-alias's open point, and its decided default
//!   (undefined) leaves a theory that applies one no meaning, so the expansion has none. The test
//!   reads the right sides alone, as kore.k's does, before anything is expanded;
//! - a construct the expansion does not read ([`Stop::Unread`]): `\left-assoc` or `\right-assoc`
//!   at an alias that is not binary (kk:t691-assoc-chain (3)(a), not ruled), an application with
//!   another number of sort arguments or arguments than the alias declares (no valid text has
//!   one, kk:t412), or an expansion larger than [`EXPANSION_LIMIT`] nodes.
//!
//! An `\left-assoc` or `\right-assoc` at a binary alias stands for its chain
//! (kk:t691-assoc-chain (1)(a)-(d)), and one operand for that operand ((1)(e)): the alias is then
//! applied nowhere.
//!
//! The arguments of an application are expanded first, then the right side at the instance; a
//! binder of the right side whose variable is free in an argument is renamed first, so no
//! argument variable is captured. With no recursive alias applied every expansion ends, since the
//! aliases a right side applies are never the one being expanded, and every order of expansion
//! gives one pattern up to the names of the renamed binders.

use std::collections::{BTreeMap, BTreeSet};

use super::ast::{Module, Pattern, Sentence, Sort, Symbol, Variable, VariableKind};
use super::walk::{children, clone_node, for_each_post_order, rebuild};

/// The most pattern nodes one expansion builds before it stops ([`Stop::Unread`]): an alias that
/// uses a parameter twice, applied along a chain, doubles its argument at each link.
pub const EXPANSION_LIMIT: usize = 1 << 20;

/// Why an expansion has no result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Stop {
    /// A recursive alias is applied: the alias named, reached from the pattern and again from its
    /// own right side.
    Recursive(String),
    /// A construct the expansion does not read, at the alias named, with what it is.
    Unread { alias: String, construct: String },
}

/// The expansion of one pattern ([`Aliases::expand`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Expansion {
    /// The pattern applies no alias: it is its own expansion.
    Unchanged,
    /// The pattern's expansion, which applies no alias.
    Expanded(Pattern),
    /// The expansion stops.
    Stops(Stop),
}

/// One alias declaration: its sort parameters, its parameters and its right side.
struct Alias<'a> {
    sort_parameters: Vec<&'a str>,
    parameters: Vec<&'a Variable>,
    right: &'a Pattern,
}

/// The aliases declared in some modules, with the recursive ones among them.
pub struct Aliases<'a> {
    declared: BTreeMap<&'a str, Alias<'a>>,
    /// Each alias's number of parameters.
    arities: BTreeMap<&'a str, usize>,
    /// Each alias's aliases applied in its right side.
    applies: BTreeMap<&'a str, BTreeSet<&'a str>>,
    /// The aliases reached again from their own right sides.
    recursive: BTreeSet<&'a str>,
}

impl<'a> Aliases<'a> {
    /// The aliases `modules` declare. A declaration whose left side is not an application of the
    /// alias at variables (no valid text has one, kk:t419-alias-sentence) is not read, and an
    /// application of that alias stops the expansion.
    #[must_use]
    pub fn declared_in(modules: impl IntoIterator<Item = &'a Module>) -> Self {
        let mut declared = BTreeMap::new();
        for module in modules {
            for sentence in &module.sentences {
                let Sentence::AliasDeclaration {
                    alias, left, right, ..
                } = sentence
                else {
                    continue;
                };
                let Pattern::Application { arguments, .. } = left.as_ref() else {
                    continue;
                };
                let parameters: Option<Vec<&Variable>> = arguments
                    .iter()
                    .map(|argument| match argument {
                        Pattern::Variable(variable) => Some(variable),
                        _ => None,
                    })
                    .collect();
                let sort_parameters: Option<Vec<&str>> = alias
                    .sort_parameters
                    .iter()
                    .map(|sort| match sort {
                        Sort::Variable(name) => Some(name.as_str()),
                        Sort::Application { .. } => None,
                    })
                    .collect();
                if let (Some(parameters), Some(sort_parameters)) = (parameters, sort_parameters) {
                    declared.insert(
                        alias.name.as_str(),
                        Alias {
                            sort_parameters,
                            parameters,
                            right,
                        },
                    );
                }
            }
        }
        let arities: BTreeMap<&str, usize> = declared
            .iter()
            .map(|(name, alias)| (*name, alias.parameters.len()))
            .collect();
        let applies: BTreeMap<&str, BTreeSet<&str>> = declared
            .iter()
            .map(|(name, alias)| (*name, applied_aliases(&arities, alias.right)))
            .collect();
        let recursive = declared
            .keys()
            .copied()
            .filter(|name| reach(&applies, applies[name].iter().copied()).contains(name))
            .collect();
        Self {
            declared,
            arities,
            applies,
            recursive,
        }
    }

    /// Whether no alias is declared.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.declared.is_empty()
    }

    /// The expansion of `pattern` (see the module documentation).
    #[must_use]
    pub fn expand(&self, pattern: &Pattern) -> Expansion {
        if self.declared.is_empty() {
            return Expansion::Unchanged;
        }
        let applied = applied_aliases(&self.arities, pattern);
        if applied.is_empty() {
            return Expansion::Unchanged;
        }
        if let Some(recursive) = reach(&self.applies, applied.iter().copied())
            .into_iter()
            .find(|name| self.recursive.contains(name))
        {
            return Expansion::Stops(Stop::Recursive(recursive.to_owned()));
        }
        let mut built = 0;
        match self.expand_within(pattern, &mut built) {
            Ok(expanded) => Expansion::Expanded(expanded),
            Err(stop) => Expansion::Stops(stop),
        }
    }

    /// `pattern` with every alias application expanded, `built` the nodes built so far. No
    /// recursive alias is reached from `pattern`, so the recursion into right sides ends: each
    /// level enters an alias that no level above it is expanding.
    fn expand_within(&self, pattern: &Pattern, built: &mut usize) -> Result<Pattern, Stop> {
        rebuild(pattern, |node, expanded: Vec<Result<Pattern, Stop>>| {
            let arguments = expanded.into_iter().collect::<Result<Vec<_>, _>>()?;
            match node {
                Pattern::Application { symbol, .. }
                    if self.declared.contains_key(symbol.name.as_str()) =>
                {
                    let instance = self.instance(symbol, arguments, built)?;
                    self.expand_within(&instance, built)
                }
                Pattern::AssociativeApplication {
                    associativity,
                    symbol,
                    ..
                } if self.declared.contains_key(symbol.name.as_str()) => {
                    let alias = &self.declared[symbol.name.as_str()];
                    if alias.parameters.len() != 2 || arguments.is_empty() {
                        return Err(Stop::Unread {
                            alias: symbol.name.clone(),
                            construct: format!(
                                "an associative chain of {} operands at an alias of {} parameters",
                                arguments.len(),
                                alias.parameters.len()
                            ),
                        });
                    }
                    let chain = chain_of(*associativity, symbol, arguments);
                    self.expand_within(&chain, built)
                }
                _ => {
                    *built += 1;
                    if *built > EXPANSION_LIMIT {
                        return Err(Stop::Unread {
                            alias: String::new(),
                            construct: format!("an expansion of more than {EXPANSION_LIMIT} nodes"),
                        });
                    }
                    Ok(clone_node(node, arguments))
                }
            }
        })
    }

    /// The right side of `symbol`'s alias at the instance its sort arguments write, its
    /// parameters replaced by `arguments`, which apply no alias.
    fn instance(
        &self,
        symbol: &Symbol,
        arguments: Vec<Pattern>,
        built: &mut usize,
    ) -> Result<Pattern, Stop> {
        let alias = &self.declared[symbol.name.as_str()];
        if alias.sort_parameters.len() != symbol.sort_parameters.len()
            || alias.parameters.len() != arguments.len()
        {
            return Err(Stop::Unread {
                alias: symbol.name.clone(),
                construct: "an application with another number of sort arguments or arguments than the alias declares".to_owned(),
            });
        }
        let sorts: BTreeMap<&str, &Sort> = alias
            .sort_parameters
            .iter()
            .copied()
            .zip(&symbol.sort_parameters)
            .collect();
        let mut avoid: BTreeSet<String> = BTreeSet::new();
        for argument in &arguments {
            for variable in argument.variables() {
                avoid.insert(variable.name);
            }
        }
        for variable in alias.right.variables() {
            avoid.insert(variable.name);
        }
        let free: BTreeSet<(VariableKind, String)> = arguments
            .iter()
            .flat_map(Pattern::free_variables)
            .map(|variable| (variable.kind, variable.name))
            .collect();
        let replacements: BTreeMap<(VariableKind, &str), Pattern> = alias
            .parameters
            .iter()
            .map(|parameter| (parameter.kind, parameter.name.as_str()))
            .zip(arguments)
            .collect();
        let mut substitution = Substitution {
            sorts: &sorts,
            free: &free,
            avoid,
            next: 0,
            built,
        };
        substitution.apply(alias.right, &replacements)
    }
}

/// A capture-avoiding instance of a right side: its sort variables as `sorts` maps them, and its
/// parameters as the replacements map them.
struct Substitution<'s, 'b> {
    sorts: &'s BTreeMap<&'s str, &'s Sort>,
    /// The free variables of the replacements: a binder of one of these is renamed.
    free: &'s BTreeSet<(VariableKind, String)>,
    /// The names in use, which no renamed binder takes.
    avoid: BTreeSet<String>,
    next: usize,
    built: &'b mut usize,
}

impl Substitution<'_, '_> {
    /// `pattern` (a right side or part of one) with its sorts and its free parameters replaced.
    /// The recursion follows the right side's binders, so its depth is the right side's.
    fn apply(
        &mut self,
        pattern: &Pattern,
        replacements: &BTreeMap<(VariableKind, &str), Pattern>,
    ) -> Result<Pattern, Stop> {
        *self.built += 1;
        if *self.built > EXPANSION_LIMIT {
            return Err(Stop::Unread {
                alias: String::new(),
                construct: format!("an expansion of more than {EXPANSION_LIMIT} nodes"),
            });
        }
        if let Pattern::Variable(variable) = pattern {
            if let Some(replacement) = replacements.get(&(variable.kind, variable.name.as_str())) {
                *self.built += replacement_size(replacement);
                return Ok(replacement.clone());
            }
            return Ok(Pattern::Variable(self.variable(variable)));
        }
        if let Pattern::Exists { variable, .. }
        | Pattern::Forall { variable, .. }
        | Pattern::Mu { variable, .. }
        | Pattern::Nu { variable, .. } = pattern
        {
            let key = (variable.kind, variable.name.as_str());
            // The binder's own variable is no parameter inside it.
            let mut inner: BTreeMap<(VariableKind, &str), Pattern> = replacements
                .iter()
                .filter(|(parameter, _)| **parameter != key)
                .map(|(parameter, replacement)| (*parameter, replacement.clone()))
                .collect();
            let mut bound = self.variable(variable);
            if self.free.contains(&(variable.kind, variable.name.clone())) && !inner.is_empty() {
                let fresh = self.fresh(&variable.name);
                bound.name.clone_from(&fresh);
                let renamed = Variable {
                    kind: variable.kind,
                    name: fresh,
                    sort: bound.sort.clone(),
                };
                inner.insert(key, Pattern::Variable(renamed));
            }
            let body = match pattern {
                Pattern::Exists { body, .. }
                | Pattern::Forall { body, .. }
                | Pattern::Mu { body, .. }
                | Pattern::Nu { body, .. } => body,
                _ => unreachable!("matched as a binder above"),
            };
            let body = self.apply(body, &inner)?;
            return Ok(match pattern {
                Pattern::Exists { sort, .. } => Pattern::Exists {
                    sort: self.sort(sort),
                    variable: Box::new(bound),
                    body: Box::new(body),
                },
                Pattern::Forall { sort, .. } => Pattern::Forall {
                    sort: self.sort(sort),
                    variable: Box::new(bound),
                    body: Box::new(body),
                },
                Pattern::Mu { .. } => Pattern::Mu {
                    variable: Box::new(bound),
                    body: Box::new(body),
                },
                _ => Pattern::Nu {
                    variable: Box::new(bound),
                    body: Box::new(body),
                },
            });
        }
        let parts = children(pattern)
            .into_iter()
            .map(|child| self.apply(child, replacements))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(self.with_sorts(clone_node(pattern, parts)))
    }

    fn sort(&self, sort: &Sort) -> Sort {
        substitute_sort(sort, self.sorts)
    }

    fn variable(&self, variable: &Variable) -> Variable {
        Variable {
            kind: variable.kind,
            name: variable.name.clone(),
            sort: self.sort(&variable.sort),
        }
    }

    /// A name built from `base` that no variable in use has.
    fn fresh(&mut self, base: &str) -> String {
        loop {
            let candidate = format!("{base}'Alias{}", self.next);
            self.next += 1;
            if self.avoid.insert(candidate.clone()) {
                return candidate;
            }
        }
    }

    /// `pattern`'s own node with its sorts substituted (its children are already).
    fn with_sorts(&self, mut pattern: Pattern) -> Pattern {
        let sort = |sort: &mut Sort| *sort = substitute_sort(sort, self.sorts);
        match &mut pattern {
            Pattern::String(_) | Pattern::Variable(_) => {}
            Pattern::Application { symbol, .. }
            | Pattern::AssociativeApplication { symbol, .. } => {
                symbol.sort_parameters.iter_mut().for_each(sort);
            }
            Pattern::Top { sort: s }
            | Pattern::Bottom { sort: s }
            | Pattern::And { sort: s, .. }
            | Pattern::Or { sort: s, .. }
            | Pattern::Not { sort: s, .. }
            | Pattern::Next { sort: s, .. }
            | Pattern::Implies { sort: s, .. }
            | Pattern::Iff { sort: s, .. }
            | Pattern::Rewrites { sort: s, .. }
            | Pattern::DomainValue { sort: s, .. } => sort(s),
            Pattern::Exists { sort: s, .. } | Pattern::Forall { sort: s, .. } => sort(s),
            Pattern::Mu { .. } | Pattern::Nu { .. } => {}
            Pattern::Ceil {
                operand_sort,
                result_sort,
                ..
            }
            | Pattern::Floor {
                operand_sort,
                result_sort,
                ..
            }
            | Pattern::Equals {
                operand_sort,
                result_sort,
                ..
            }
            | Pattern::In {
                operand_sort,
                result_sort,
                ..
            } => {
                sort(operand_sort);
                sort(result_sort);
            }
        }
        pattern
    }
}

fn replacement_size(pattern: &Pattern) -> usize {
    let mut size = 0;
    for_each_post_order(pattern, |_| size += 1);
    size
}

/// `sort` with its sort variables replaced as `sorts` maps them.
fn substitute_sort(sort: &Sort, sorts: &BTreeMap<&str, &Sort>) -> Sort {
    match sort {
        Sort::Variable(name) => sorts
            .get(name.as_str())
            .map_or_else(|| sort.clone(), |replacement| (*replacement).clone()),
        Sort::Application { name, arguments } => Sort::Application {
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| substitute_sort(argument, sorts))
                .collect(),
        },
    }
}

/// The chain an associative construct at a binary symbol stands for (kk:t691-assoc-chain
/// (1)(a)-(d)): nested on the left for `\left-assoc`, on the right for `\right-assoc`; one
/// operand stands for itself ((1)(e)).
fn chain_of(
    associativity: super::ast::Associativity,
    symbol: &Symbol,
    operands: Vec<Pattern>,
) -> Pattern {
    let apply = |left: Pattern, right: Pattern| Pattern::Application {
        symbol: symbol.clone(),
        arguments: vec![left, right],
    };
    match associativity {
        super::ast::Associativity::Left => {
            let mut operands = operands.into_iter();
            let first = operands.next().expect("a chain has an operand");
            operands.fold(first, apply)
        }
        super::ast::Associativity::Right => {
            let mut operands = operands.into_iter().rev();
            let last = operands.next().expect("a chain has an operand");
            operands.fold(last, |right, left| apply(left, right))
        }
    }
}

/// The aliases `pattern` applies, `arities` the declared aliases with their numbers of parameters:
/// at an application, and at an associative construct unless it is one operand at a binary alias
/// (kk:t691-assoc-chain (1)(e)), which applies it nowhere. The operands are read either way.
fn applied_aliases<'n>(arities: &BTreeMap<&'n str, usize>, pattern: &Pattern) -> BTreeSet<&'n str> {
    let mut applied = BTreeSet::new();
    for_each_post_order(pattern, |node| {
        let name = match node {
            Pattern::Application { symbol, .. } => symbol.name.as_str(),
            Pattern::AssociativeApplication {
                arguments, symbol, ..
            } => {
                if arguments.len() == 1 && arities.get(symbol.name.as_str()) == Some(&2) {
                    return;
                }
                symbol.name.as_str()
            }
            _ => return,
        };
        if let Some((found, _)) = arities.get_key_value(name) {
            applied.insert(*found);
        }
    });
    applied
}

/// The aliases reached from `start` through the right sides' applications, `start` included.
fn reach<'n>(
    applies: &BTreeMap<&'n str, BTreeSet<&'n str>>,
    start: impl Iterator<Item = &'n str>,
) -> BTreeSet<&'n str> {
    let mut reached = BTreeSet::new();
    let mut work: Vec<&str> = start.collect();
    // Invariant: every alias pushed is inserted into `reached` at most once, so the loop ends
    // after each alias's applications are pushed at most once.
    while let Some(name) = work.pop() {
        if reached.insert(name) {
            work.extend(applies.get(name).into_iter().flatten().copied());
        }
    }
    reached
}

#[cfg(test)]
mod tests {
    use super::{Aliases, Expansion, Stop};
    use crate::kore::parser::{parse_module, parse_pattern};

    fn expansion(aliases: &str, pattern: &str) -> Expansion {
        let module =
            parse_module(&format!("module M\n{aliases}\nendmodule []")).expect("the aliases parse");
        let pattern = parse_pattern(pattern).expect("the pattern parses");
        Aliases::declared_in([&module]).expand(&pattern)
    }

    fn expanded(aliases: &str, pattern: &str, expected: &str) {
        assert_eq!(
            expansion(aliases, pattern),
            Expansion::Expanded(parse_pattern(expected).expect("the expected pattern parses"))
        );
    }

    #[test]
    fn a_pattern_applying_no_alias_is_unchanged() {
        assert_eq!(
            expansion(
                "  alias al{}(S{}) : S{} where al{}(Y:S{}) := x{}() []",
                "f{}(X:S{})"
            ),
            Expansion::Unchanged
        );
    }

    #[test]
    fn an_application_is_its_right_side_with_its_arguments_in_place() {
        expanded(
            "  alias al{}(S{}, S{}) : S{} where al{}(Y:S{}, Z:S{}) := f{}(Z:S{}, Y:S{}) []",
            "al{}(Y:S{}, g{}(Z:S{}))",
            "f{}(g{}(Z:S{}), Y:S{})",
        );
    }

    #[test]
    fn the_right_side_is_read_at_the_sort_arguments_instance() {
        expanded(
            "  alias al{A}(A) : A where al{A}(Y:A) := \\and{A}(Y:A, \\top{A}()) []",
            "al{S{}}(x{}())",
            "\\and{S{}}(x{}(), \\top{S{}}())",
        );
    }

    #[test]
    fn aliases_applied_in_a_right_side_are_expanded() {
        expanded(
            "  alias a{}(S{}) : S{} where a{}(Y:S{}) := b{}(f{}(Y:S{})) []
  alias b{}(S{}) : S{} where b{}(Y:S{}) := g{}(Y:S{}, Y:S{}) []",
            "a{}(x{}())",
            "g{}(f{}(x{}()), f{}(x{}()))",
        );
    }

    #[test]
    fn a_binder_of_the_right_side_is_renamed_where_it_would_capture_an_argument() {
        expanded(
            "  alias al{}(S{}) : S{} where al{}(W:S{}) := \\exists{S{}}(X:S{}, f{}(X:S{}, W:S{})) []",
            "al{}(X:S{})",
            "\\exists{S{}}(X'Alias0:S{}, f{}(X'Alias0:S{}, X:S{}))",
        );
    }

    #[test]
    fn a_chain_at_a_binary_alias_is_expanded_and_one_operand_is_itself() {
        expanded(
            "  alias al{}(S{}, S{}) : S{} where al{}(Y:S{}, Z:S{}) := f{}(Y:S{}, Z:S{}) []",
            "\\left-assoc{}(al{}(a{}(), b{}(), c{}()))",
            "f{}(f{}(a{}(), b{}()), c{}())",
        );
        expanded(
            "  alias al{}(S{}, S{}) : S{} where al{}(Y:S{}, Z:S{}) := f{}(Y:S{}, Z:S{}) []
  alias one{}(S{}) : S{} where one{}(Y:S{}) := Y:S{} []",
            "one{}(\\right-assoc{}(al{}(a{}())))",
            "a{}()",
        );
    }

    #[test]
    fn a_recursive_alias_applied_stops_the_expansion() {
        assert_eq!(
            expansion(
                "  alias a{}(S{}) : S{} where a{}(Y:S{}) := b{}(Y:S{}) []
  alias b{}(S{}) : S{} where b{}(Y:S{}) := a{}(Y:S{}) []
  alias c{}(S{}) : S{} where c{}(Y:S{}) := a{}(Y:S{}) []",
                "f{}(c{}(x{}()))"
            ),
            Expansion::Stops(Stop::Recursive("a".to_owned()))
        );
    }
}
