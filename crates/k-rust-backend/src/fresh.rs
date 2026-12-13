//! ```toml algorithm
//! id = "backend.fresh.variables"
//! name = "request-scoped variable naming with collision retry"
//! sites = ["FreshCounter::mint", "fresh_name", "fresh_variable"]
//! variable = "c = colliding candidate names; v = variable names collected into a site's avoid set"
//! counters = []
//! no_counter = "fresh backend variable naming has no dedicated counter"
//! span = "none"
//!
//! [[cost]]
//! mode = "request counter"
//! bound = "O(c log v) per name, amortized O(log v) with one growing counter per request"
//!
//! [[cost]]
//! mode = "local counter"
//! bound = "O(c) per name, amortized O(1)"
//!
//! [[cost]]
//! mode = "avoid-set construction at a site (freshen_claim, rename_apart, the recovery paths); an alias binder renamed to avoid capture looks its candidates up in the names of its alias body, laid out at load, and in the names of the form {base}Alias{digits} of the variables the unfolding has built, recorded as it builds them, one lookup each, and resumes from the last candidate of its base name, so each candidate is tried once per unfolding (alias Expander::rename_to_avoid_capture)"
//! bound = "O(v log v) per call before the retry loop"
//!
//! [[cost]]
//! mode = "names a rewrite step mints apart from its state (freshen_existentials, mint_unbound_rule_variables through rewrite::StateNames): the state term's variable set and the bound terms' are looked up, not copied; the path condition's free variable names are collected"
//! bound = "O(p log p) per step that mints, for p free variables of the path condition, plus O(g log v) per candidate name for g kinds and sorts among the v variables of the state and the bound terms; a rule that mints nothing returns at once"
//!
//! [[cost]]
//! mode = "state and solution keys (RequestNames::state_key, RequestNames::solution_key)"
//! bound = "a state key and a shape hash first read the state's redundant equations (RequestNames::without_redundant_equations): O(c) to find none among c constraints, otherwise O(size) to collect each conjunct's variables, O(c x v log v) for each candidate equation's occurrence test, and O(c) term comparisons for its witness; then per refinement pass O(n + v log v) for an object of n nodes and v variables, plus labelling and sorting each map, set, conjunction or disjunction of k elements holding a variable not yet numbered, O(size + k log k); at most v + 1 passes, usually one or two; where passes leave tied elements, a search that numbers one more variable and refines again, at most v times along a path, completing at most 32 numberings (LEAF_BUDGET) with an O(n) key each, and checking at most 1024 exchanges of two variables (EXCHANGE_CHECKS), O(n) each"
//!
//! [[cost]]
//! mode = "freshen_existentials"
//! bound = "O(c) per name without amortization, since the suffix restarts at each existential's index"
//! ```
//!
//! Counter-suffixed fresh variable naming with collision retry against a name set, the one home
//! for backend-term names (alias unfolding keeps its own `{name}Alias{index}` loop in `alias.rs`,
//! a declared variant): one loop, O(collisions) per name; no measurement counter. The spelling is
//! `term::names::with_fresh_marker` (`{base}!{marker}{counter}`; marker `""` for variables a
//! rewrite introduces, `claim` for claim variables, `exists` for implication existentials,
//! `binder` for renamed quantifier variables).
//!
//! A variable a rewrite introduces into a state (a right-hand-side existential, a rule variable
//! the match left unbound, a narrowed collection frame) or a claim variable a proof renames is
//! minted by the request's [`FreshCounter`]: one counter that only grows through the request, so
//! no two such names of a request share a counter, and a name never denotes a second variable
//! after the first one left the state. The counter skips every candidate spelled like a variable
//! of the request ([`RequestNames`]), so no mint prints like a name of the request either.
//! Rule variables renamed apart from an application's scope (`rule::rename_apart`) use marker
//! `apart` with the counter of the enclosing request (`rule::ApartScope`); the other local
//! markers name variables bound inside one predicate or one check.
//!
//! Because the counter names every introduced variable apart, two states that one search or
//! execution reaches twice differ in those names; `RequestNames::state_key` and
//! `RequestNames::solution_key` identify states, search solutions, and state-set leaves up to
//! them.

use std::{
    collections::{BTreeMap, BTreeSet},
    hash::{DefaultHasher, Hash, Hasher},
    sync::Arc,
};

use k_rust_kore::kore::ast as kore;
use rustc_hash::FxHashMap;

use crate::{
    rewrite::Pattern,
    rule::{Predicate, collect_all_variables, rename_predicates},
    substitution::{Substitution, substitute},
    term::{
        Name, Term, TermKind, Variable, VariableKind,
        names::{FreshMarker, encode_variable_name, with_fresh_marker},
    },
};

#[cfg(test)]
thread_local! {
    /// The state keys this thread has computed ([`RequestNames::state_key`]), so a test can
    /// tell whether a caller computed a key it never compares.
    pub(crate) static STATE_KEYS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The shape hashes this thread has computed ([`RequestNames::shape_hash`]).
    pub(crate) static SHAPE_HASHES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The printed spellings of every variable, free or bound, of the patterns of one request.
///
/// A name read from KORE never equals a name the backend makes (`term::names`), but it may be
/// spelled like one: a request variable named `Ex-hX-b0` prints like the mint `Ex#X!0`. A name
/// that the backend introduces into a response must therefore avoid the spellings of the
/// request, not only its names, or the response would print two variables alike. Bound names
/// count too: a mint may be substituted under a request binder of its spelling.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct RequestNames(Arc<BTreeSet<String>>);

impl RequestNames {
    /// The spellings of every variable of `patterns`, free or bound.
    pub fn of(patterns: &[&Pattern]) -> Self {
        let mut names = Self::default();
        for pattern in patterns {
            names.add_pattern(pattern);
        }
        names
    }

    /// The spellings of every variable, free or bound, of the patterns of a request as it was
    /// received, before its aliases were unfolded.
    ///
    /// Unfolding an alias drops the variables of an argument that the alias ignores, so the
    /// internal patterns of a request ([`RequestNames::of`]) may lack spellings that the client
    /// wrote, and a mint spelled like one of them would print as a variable of the request. A
    /// caller that internalizes a request's patterns passes these names along with them
    /// (`ExecutionOptions::request_names`, `SearchOptions::request_names`).
    pub fn of_received(patterns: &[&kore::Pattern]) -> Self {
        let mut names = Self::default();
        let spellings = Arc::make_mut(&mut names.0);
        for pattern in patterns {
            spellings.extend(
                pattern
                    .variable_occurrences()
                    .into_keys()
                    .map(|(_, name)| encode_variable_name(&name)),
            );
        }
        names
    }

    /// Add the spellings of every variable of `pattern`, free or bound.
    pub fn add_pattern(&mut self, pattern: &Pattern) {
        let mut variables = pattern.term.attributes().variables.to_btree_set();
        collect_all_variables(&pattern.constraints, &mut variables);
        self.add_variables(&variables);
    }

    /// Add the spellings of `variables`.
    pub fn add_variables<'a>(&mut self, variables: impl IntoIterator<Item = &'a Variable>) {
        let spellings = Arc::make_mut(&mut self.0);
        spellings.extend(
            variables
                .into_iter()
                .map(|variable| encode_variable_name(&variable.name)),
        );
    }

    /// Add the spellings of every name of `other`.
    pub fn extend(&mut self, other: &Self) {
        if !other.0.is_empty() {
            Arc::make_mut(&mut self.0).extend(other.0.iter().cloned());
        }
    }

    /// Whether some variable of the request prints as `name` prints.
    pub fn spells(&self, name: &str) -> bool {
        !self.0.is_empty() && self.0.contains(&encode_variable_name(name))
    }

    /// Whether `self` holds any printed variable spelling absent from `base`.
    pub(crate) fn has_extra_names_beyond(&self, base: &Self) -> bool {
        self.0.iter().any(|name| !base.0.contains(name))
    }

    /// Whether `pattern` holds any variable (free or bound) not spelled by this request.
    /// O(1) fast-path false on ground patterns without constraints.
    pub(crate) fn has_non_request_variable(&self, pattern: &Pattern) -> bool {
        if pattern.term.attributes().variables.is_empty() && pattern.constraints.is_empty() {
            return false;
        }
        if pattern
            .term
            .attributes()
            .variables
            .iter()
            .any(|variable| self.renames(variable))
        {
            return true;
        }
        if pattern.constraints.is_empty() {
            return false;
        }
        let mut variables = BTreeSet::new();
        collect_all_variables(&pattern.constraints, &mut variables);
        variables.iter().any(|variable| self.renames(variable))
    }

    /// `pattern` as a state of this request whatever names the request's counter gave its
    /// other variables: the pattern under [`RequestNames::canonical`]'s renaming, its
    /// constraints sorted (a conjunction, so their order does not change what the state
    /// denotes) and the two sides of each equality in order (equality is symmetric).
    ///
    /// A variable of a state that the request does not name was introduced into it by a
    /// rewrite (a right-hand-side existential, a rule variable the match left unbound, a
    /// narrowed frame) or is bound inside it. Either way it is quantified over that state
    /// alone (docs/compatibility.md#result-variables), so an injective renaming of such
    /// variables that fixes the request's names gives a state that denotes the same
    /// configurations and whose successors are the renamed successors. The key is built
    /// without the state's redundant equations ([`RequestNames::without_redundant_equations`]),
    /// each of which the rest of the state implies once its own variable is quantified: the
    /// state without them denotes the same configurations. Two states with equal keys are
    /// such renamings of each other, up to the order of conjuncts, the sides of an equality and
    /// their redundant equations: each key is its state without those equations under an
    /// injective renaming that fixes the request's names, so the second state is, up to them,
    /// the first under the first key's renaming followed by the inverse of the second's.
    /// Conversely, two such renamings of one state have equal keys, except where
    /// [`RequestNames::canonical`] gives up its search.
    pub(crate) fn state_key(&self, pattern: &Pattern) -> Pattern {
        #[cfg(test)]
        STATE_KEYS.with(|keys| keys.set(keys.get() + 1));
        let predicates = self.without_redundant_equations(&pattern.term, &pattern.constraints);
        let object = Object {
            variables: &[],
            terms: &[&pattern.term],
            predicates: &predicates,
        };
        let (term, constraints) = self.canonical(&object, |renaming| {
            (
                renaming.term(&pattern.term),
                renaming.constraints(&predicates),
            )
        });
        Pattern { term, constraints }
    }

    /// `constraints`, the conjunction of a state of term `term`, without its redundant
    /// equations. An equation `W = t` (either side written first) is redundant when `W` is an
    /// element variable the key renames that occurs nowhere else in the state (not in `t`, not
    /// in `term`, not in another conjunct, free or bound), and `t` is an element variable or
    /// another conjunct still kept equates `t` to an element variable.
    ///
    /// Such a `W` is quantified over the state alone ([`RequestNames::state_key`]), so the
    /// state with the equation is `∃W. (rest ∧ W = t)`, which is `rest ∧ ∃W. W = t` since `W`
    /// is free in nothing else. Where `t` is an element variable, `∃W. W = t` holds: `t`
    /// denotes one element, which `W` takes. Where `rest` states `V = t` for an element
    /// variable `V`, `t` denotes one element wherever `rest` holds, so `rest ∧ ∃W. W = t` is
    /// `rest`. Dropping the equation leaves the configurations the state denotes unchanged.
    /// An equation is dropped only with its witness among the conjuncts still kept, so every
    /// `V = t` a dropped equation relies on is in the result.
    ///
    /// The equations are visited in their stored order. Of equations `W1 = t, ..., Wn = t`
    /// whose variables occur nowhere else, where no other conjunct equates `t` to an element
    /// variable, all but the last are dropped: another order keeps another of them, which a
    /// renaming of the key's variables maps to this one. Such an equation is what a step leaves
    /// behind when it narrows a variable subject to a rule's left side `t` and its successor
    /// no longer mentions that subject; without this, a cycle through such states adds one such
    /// equation per step and never meets an equal key.
    fn without_redundant_equations<'p>(
        &self,
        term: &Term,
        constraints: &'p [Predicate],
    ) -> std::borrow::Cow<'p, [Predicate]> {
        fn element(term: &Term) -> Option<&Variable> {
            match term.kind() {
                TermKind::Variable(variable) if variable.kind == VariableKind::Element => {
                    Some(variable)
                }
                _ => None,
            }
        }
        // The pairs `(W, t)` of an equation `W = t` for a side `W` that the key renames and
        // that neither `t` nor `term` holds.
        let candidates = |predicate: &'p Predicate| -> Vec<(&'p Variable, &'p Term)> {
            let Predicate::Equals(left, right) = predicate else {
                return Vec::new();
            };
            [(left, right), (right, left)]
                .into_iter()
                .filter_map(|(side, other)| {
                    element(side)
                        .filter(|variable| {
                            self.renames(variable)
                                && !other.attributes().variables.contains(variable)
                                && !term.attributes().variables.contains(variable)
                        })
                        .map(|variable| (variable, other))
                })
                .collect()
        };
        if constraints
            .iter()
            .all(|predicate| candidates(predicate).is_empty())
        {
            return std::borrow::Cow::Borrowed(constraints);
        }
        let variables = constraints
            .iter()
            .map(|predicate| {
                let mut variables = BTreeSet::new();
                collect_all_variables(std::iter::once(predicate), &mut variables);
                variables
            })
            .collect::<Vec<_>>();
        // Whether `predicate` equates `value` to an element variable.
        let equates_to_element = |predicate: &Predicate, value: &Term| match predicate {
            Predicate::Equals(left, right) => {
                (right == value && element(left).is_some())
                    || (left == value && element(right).is_some())
            }
            _ => false,
        };
        let mut dropped = vec![false; constraints.len()];
        for (index, predicate) in constraints.iter().enumerate() {
            let redundant = candidates(predicate).into_iter().any(|(variable, value)| {
                variables
                    .iter()
                    .enumerate()
                    .all(|(other, variables)| other == index || !variables.contains(variable))
                    && (element(value).is_some()
                        || constraints.iter().enumerate().any(|(other, witness)| {
                            other != index && !dropped[other] && equates_to_element(witness, value)
                        }))
            });
            dropped[index] = redundant;
        }
        if !dropped.contains(&true) {
            return std::borrow::Cow::Borrowed(constraints);
        }
        std::borrow::Cow::Owned(
            constraints
                .iter()
                .zip(dropped)
                .filter(|(_, dropped)| !dropped)
                .map(|(predicate, _)| predicate.clone())
                .collect(),
        )
    }

    /// A hash of `pattern` that every pattern with the same [`RequestNames::state_key`] shares,
    /// computed without building the key: a filter, so that the keys of two states are built and
    /// compared only when their hashes agree.
    ///
    /// Two patterns with equal keys are renamings of each other that fix the request's names
    /// and keep each variable's kind and sort, up to the order of conjuncts and disjuncts, a
    /// repeated one, and the order of the two sides of an equality. The hash reads none of what
    /// such a renaming changes: a variable the request may not name hashes as one placeholder of
    /// its kind and sort, a conjunction or disjunction as the set of its operands' hashes, an
    /// equality as the set of its sides' hashes, and a map's entries and a set's elements, which
    /// are stored in an order their variables' names decide, as the sum of their hashes. A
    /// subterm without variables hashes as the hash it already carries. A variable whose
    /// spelling must be escaped to print is taken for a placeholder, which still agrees on equal
    /// keys and only lets more patterns share a hash. The constraints are read without their
    /// redundant equations, as the key reads them
    /// ([`RequestNames::without_redundant_equations`]).
    ///
    /// The term is walked once with an explicit stack; the predicates recurse as deep as they
    /// nest, as the key's own sort does.
    pub(crate) fn shape_hash(&self, pattern: &Pattern) -> u64 {
        #[cfg(test)]
        SHAPE_HASHES.with(|hashes| hashes.set(hashes.get() + 1));
        let mut hasher = rustc_hash::FxHasher::default();
        self.write_term_shape(&pattern.term, &mut hasher);
        let mut constraints = self
            .without_redundant_equations(&pattern.term, &pattern.constraints)
            .iter()
            .map(|predicate| self.predicate_shape(predicate))
            .collect::<Vec<_>>();
        constraints.sort_unstable();
        constraints.dedup();
        constraints.hash(&mut hasher);
        hasher.finish()
    }

    /// Whether the key may rename `variable`, read without allocating: a variable spelled as it
    /// prints is looked up, and one whose spelling would be escaped is taken as renamable.
    fn may_rename(&self, variable: &Variable) -> bool {
        self.0.is_empty()
            || !crate::term::names::is_variable_identifier(&variable.name)
            || !self.0.contains(&*variable.name)
    }

    fn write_variable_shape(&self, variable: &Variable, hasher: &mut impl Hasher) {
        if self.may_rename(variable) {
            hasher.write_u8(0);
            variable.kind.hash(hasher);
            variable.sort.hash(hasher);
        } else {
            hasher.write_u8(1);
            variable.hash(hasher);
        }
    }

    fn term_shape(&self, term: &Term) -> u64 {
        let mut hasher = rustc_hash::FxHasher::default();
        self.write_term_shape(term, &mut hasher);
        hasher.finish()
    }

    /// The term's nodes in preorder, each as its kind, its head and its number of subterms, so
    /// that the sequence determines the tree up to the placeholders.
    fn write_term_shape(&self, term: &Term, hasher: &mut impl Hasher) {
        let mut pending = vec![term];
        // Invariant: `pending` holds, last first, the subterms still to write in preorder.
        while let Some(term) = pending.pop() {
            if term.attributes().variables.is_empty() {
                hasher.write_u8(2);
                term.hash(hasher);
                continue;
            }
            let start = pending.len();
            match term.kind() {
                TermKind::Variable(variable) => self.write_variable_shape(variable, hasher),
                TermKind::DomainValue { sort, value } => {
                    hasher.write_u8(3);
                    sort.hash(hasher);
                    value.hash(hasher);
                }
                TermKind::And(left, right) => {
                    hasher.write_u8(4);
                    pending.extend([left, right]);
                }
                TermKind::Application {
                    symbol,
                    sort_arguments,
                    arguments,
                } => {
                    hasher.write_u8(5);
                    symbol.hash(hasher);
                    sort_arguments.hash(hasher);
                    hasher.write_usize(arguments.len());
                    pending.extend(arguments);
                }
                TermKind::Injection {
                    source,
                    target,
                    term,
                } => {
                    hasher.write_u8(6);
                    source.hash(hasher);
                    target.hash(hasher);
                    pending.push(term);
                }
                TermKind::Map {
                    definition,
                    entries,
                    rest,
                } => {
                    hasher.write_u8(7);
                    definition.hash(hasher);
                    hasher.write_usize(entries.len());
                    let sum = entries.iter().fold(0_u64, |sum, (key, value)| {
                        let entry = (self.term_shape(key), self.term_shape(value));
                        sum.wrapping_add(hash_of(&entry))
                    });
                    hasher.write_u64(sum);
                    hasher.write_u8(u8::from(rest.is_some()));
                    pending.extend(rest);
                }
                TermKind::List {
                    definition,
                    heads,
                    rest,
                } => {
                    hasher.write_u8(8);
                    definition.hash(hasher);
                    hasher.write_usize(heads.len());
                    pending.extend(heads.iter());
                    match rest {
                        Some((middle, tails)) => {
                            hasher.write_u8(1);
                            hasher.write_usize(tails.len());
                            pending.push(middle);
                            pending.extend(tails.iter());
                        }
                        None => hasher.write_u8(0),
                    }
                }
                TermKind::Set {
                    definition,
                    elements,
                    rest,
                } => {
                    hasher.write_u8(9);
                    definition.hash(hasher);
                    hasher.write_usize(elements.len());
                    let sum = elements.iter().fold(0_u64, |sum, element| {
                        sum.wrapping_add(hash_of(&self.term_shape(element)))
                    });
                    hasher.write_u64(sum);
                    hasher.write_u8(u8::from(rest.is_some()));
                    pending.extend(rest);
                }
            }
            pending[start..].reverse();
        }
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn predicate_shape(&self, predicate: &Predicate) -> u64 {
        let mut hasher = rustc_hash::FxHasher::default();
        match predicate {
            Predicate::True => hasher.write_u8(0),
            Predicate::False => hasher.write_u8(1),
            Predicate::Term(term) => {
                hasher.write_u8(2);
                self.write_term_shape(term, &mut hasher);
            }
            Predicate::Equals(left, right) => {
                hasher.write_u8(3);
                let (left, right) = (self.term_shape(left), self.term_shape(right));
                (left.min(right), left.max(right)).hash(&mut hasher);
            }
            Predicate::Ceil(term) => {
                hasher.write_u8(4);
                self.write_term_shape(term, &mut hasher);
            }
            Predicate::Floor(term) => {
                hasher.write_u8(5);
                self.write_term_shape(term, &mut hasher);
            }
            Predicate::Defined(term) => {
                hasher.write_u8(6);
                self.write_term_shape(term, &mut hasher);
            }
            Predicate::In(left, right) => {
                hasher.write_u8(7);
                self.write_term_shape(left, &mut hasher);
                self.write_term_shape(right, &mut hasher);
            }
            Predicate::Not(inner) => {
                hasher.write_u8(8);
                hasher.write_u64(self.predicate_shape(inner));
            }
            Predicate::Implies(left, right) => {
                hasher.write_u8(9);
                hasher.write_u64(self.predicate_shape(left));
                hasher.write_u64(self.predicate_shape(right));
            }
            Predicate::Iff(left, right) => {
                hasher.write_u8(10);
                hasher.write_u64(self.predicate_shape(left));
                hasher.write_u64(self.predicate_shape(right));
            }
            Predicate::And(operands) | Predicate::Or(operands) => {
                hasher.write_u8(if matches!(predicate, Predicate::And(_)) {
                    11
                } else {
                    12
                });
                let mut shapes = operands
                    .iter()
                    .map(|operand| self.predicate_shape(operand))
                    .collect::<Vec<_>>();
                shapes.sort_unstable();
                shapes.dedup();
                shapes.hash(&mut hasher);
            }
            Predicate::Exists(variable, inner) | Predicate::Forall(variable, inner) => {
                hasher.write_u8(if matches!(predicate, Predicate::Exists(..)) {
                    13
                } else {
                    14
                });
                self.write_variable_shape(variable, &mut hasher);
                hasher.write_u64(self.predicate_shape(inner));
            }
            Predicate::Absent(absence) => {
                hasher.write_u8(15);
                absence.collection().hash(&mut hasher);
                self.write_term_shape(absence.key(), &mut hasher);
                self.write_term_shape(absence.rest(), &mut hasher);
            }
        }
        hasher.finish()
    }

    /// A solution of a pattern search, the substitution of the target's variables and the
    /// constraints under which the state matches, whatever names the request's counter gave the
    /// state's other variables: both under one renaming of [`RequestNames::canonical`], the
    /// constraints sorted.
    ///
    /// A variable of the solution that the request does not name is a variable of the matched
    /// state the request does not name, so it is quantified over that solution alone, as in
    /// [`RequestNames::state_key`]: two solutions with equal keys are injective renamings of each
    /// other that fix the request's names, and denote the same instances of the target.
    pub(crate) fn solution_key(
        &self,
        substitution: &Substitution,
        constraints: &[Predicate],
    ) -> SolutionKey {
        let bound = substitution.keys().collect::<Vec<_>>();
        let values = substitution.values().collect::<Vec<_>>();
        let object = Object {
            variables: &bound,
            terms: &values,
            predicates: constraints,
        };
        self.canonical(&object, |renaming| {
            let substitution = substitution
                .iter()
                .map(|(variable, value)| (renaming.variable(variable), renaming.term(value)))
                .collect();
            (substitution, renaming.constraints(constraints))
        })
    }

    /// The least `key` of `object` under the canonical numberings of the variables of
    /// `object` (free or bound) that no variable of the request is spelled as: each such
    /// variable renamed to `!{index}`, its position in a numbering. No name of the backend has
    /// an empty base (`term::names`), so `!{index}` captures no variable of them.
    ///
    /// The result must not depend on the names it replaces, so that every injective renaming
    /// of those variables gets one key. A numbering is built by [`Numbering::refine`]: the
    /// variables in order of first occurrence, visiting the elements of a map or a set, the
    /// operands of a conjunction or a disjunction and the two sides of an equality (stored in
    /// an order that may compare names) in the order of a label that sees a renamed variable only through its kind, its sort and
    /// its number, if it has one. Elements whose labels tie are passed over until the numbers
    /// their variables receive elsewhere tell them apart. When nothing more tells tied
    /// elements apart, the search numbers next, in turn, each variable that occurs in the
    /// first such group, skipping a variable whose exchange with one already tried maps
    /// `object` to itself (it leads to the same keys), and keeps the least key of the
    /// numberings this completes ([`Numbering::search`]). Every step depends only on the
    /// structure of `object` and on the numbers given so far, so a renaming of `object`
    /// builds the renamed numberings and the same least key.
    ///
    /// The search stops after [`LEAF_BUDGET`] complete numberings; the numbering is then
    /// completed by visiting tied elements in their stored order, which compares names, so
    /// two renamings of such an `object` can keep different keys. Any key is `object` under an
    /// injective renaming that fixes the request's names, so equal keys never identify two
    /// objects that are not renamings of each other.
    fn canonical<K: Ord>(&self, object: &Object<'_>, key: impl Fn(&CanonicalRenaming) -> K) -> K {
        let renamable = object
            .all_variables()
            .into_iter()
            .filter(|variable| self.renames(variable))
            .collect::<BTreeSet<_>>();
        if renamable.is_empty() {
            return key(&CanonicalRenaming::default());
        }
        let mut root = Numbering {
            renamable: &renamable,
            index: BTreeMap::new(),
            order: Vec::new(),
        };
        let Some(candidates) = root.refine(object) else {
            return key(&root.renaming());
        };
        let mut search = Search {
            object,
            leaves: 0,
            exchange_checks: 0,
            class: BTreeMap::new(),
        };
        if let Some(least) = root.clone().search(candidates, &mut search, &key) {
            return least;
        }
        let mut pass = Pass::new(&mut root, true);
        pass.object(object);
        key(&root.renaming())
    }

    /// Whether the key renames `variable`: no variable of the request is spelled as it is.
    fn renames(&self, variable: &Variable) -> bool {
        !self.spells(&variable.name)
    }
}

/// The most complete numberings [`Numbering::search`] builds before [`RequestNames::canonical`]
/// falls back to stored order.
const LEAF_BUDGET: usize = 32;

/// The most exchanges of two variables [`Numbering::search`] checks
/// ([`Object::exchange_fixes`]); past it, candidates are tried without that pruning.
const EXCHANGE_CHECKS: usize = 1024;

/// The key of a pattern-search solution ([`RequestNames::solution_key`]).
pub(crate) type SolutionKey = (Substitution, Vec<Predicate>);

/// What a key is built over: variables, then terms, in a fixed order, then constraints, a
/// conjunction.
struct Object<'a> {
    variables: &'a [&'a Variable],
    terms: &'a [&'a Term],
    predicates: &'a [Predicate],
}

impl Object<'_> {
    /// Every variable of the object, free or bound.
    fn all_variables(&self) -> BTreeSet<Variable> {
        let mut variables = self
            .variables
            .iter()
            .map(|variable| (*variable).clone())
            .collect::<BTreeSet<_>>();
        for term in self.terms {
            variables.extend(term.attributes().variables.iter().cloned());
        }
        collect_all_variables(self.predicates, &mut variables);
        variables
    }

    /// Whether exchanging `first` and `second`, two variables of one kind and sort, maps the
    /// object to itself: the variables are left in place, every term is unchanged, and the
    /// constraints are the same set.
    fn exchange_fixes(&self, first: &Variable, second: &Variable) -> bool {
        if self
            .variables
            .iter()
            .any(|variable| *variable == first || *variable == second)
        {
            return false;
        }
        let exchange = Substitution::from([
            (first.clone(), Term::variable(second.clone())),
            (second.clone(), Term::variable(first.clone())),
        ]);
        self.terms
            .iter()
            .all(|term| substitute(term, &exchange) == **term)
            && {
                let exchanged = rename_predicates(self.predicates, |variable| {
                    if variable == first {
                        second.clone()
                    } else if variable == second {
                        first.clone()
                    } else {
                        variable.clone()
                    }
                });
                conjunction_set(exchanged) == conjunction_set(self.predicates.to_vec())
            }
    }
}

/// `predicates`, a conjunction, as a set: the operands of every conjunction and disjunction
/// and the predicates themselves sorted and deduplicated, and the two sides of every equality
/// in order ([`sort_operands`]).
fn conjunction_set(mut predicates: Vec<Predicate>) -> Vec<Predicate> {
    for predicate in &mut predicates {
        sort_operands(predicate);
    }
    predicates.sort();
    predicates.dedup();
    predicates
}

/// A numbering, possibly partial, of the variables a key renames.
#[derive(Clone)]
struct Numbering<'r> {
    /// The variables the key renames.
    renamable: &'r BTreeSet<Variable>,
    /// The number of each numbered variable: its position in `order`.
    index: BTreeMap<Variable, usize>,
    /// The numbered variables, in the order of their numbers.
    order: Vec<Variable>,
}

impl Numbering<'_> {
    /// Whether `variable` is renamed and not yet numbered.
    fn pending(&self, variable: &Variable) -> bool {
        self.renamable.contains(variable) && !self.index.contains_key(variable)
    }

    fn term_pending(&self, term: &Term) -> bool {
        term.attributes()
            .variables
            .iter()
            .any(|variable| self.pending(variable))
    }

    fn predicate_pending(&self, predicate: &Predicate) -> bool {
        let mut variables = BTreeSet::new();
        collect_all_variables(std::iter::once(predicate), &mut variables);
        variables.iter().any(|variable| self.pending(variable))
    }

    /// Give `variable` the next number, if it is renamed and has none.
    fn number(&mut self, variable: &Variable) {
        if self.pending(variable) {
            self.index.insert(variable.clone(), self.order.len());
            self.order.push(variable.clone());
        }
    }

    /// Number what the object's structure orders: repeat passes ([`Pass`]) while one gives a
    /// new number. `None` when every renamed variable is numbered; otherwise the variables,
    /// not yet numbered, of the first group of elements no pass could order.
    ///
    /// Each pass numbers at least one variable or is the last, so there are at most one more
    /// passes than renamed variables; a pass that leaves no group behind is the last.
    fn refine(&mut self, object: &Object<'_>) -> Option<Vec<Variable>> {
        loop {
            let before = self.order.len();
            let mut pass = Pass::new(self, false);
            pass.object(object);
            let stuck = pass.stuck;
            match stuck {
                None => return None,
                Some(candidates) if self.order.len() == before => return Some(candidates),
                Some(_) => {}
            }
        }
    }

    /// The least key over the numberings that complete this one by numbering next one of
    /// `candidates`, then refining, recursively; `None` once more than [`LEAF_BUDGET`]
    /// numberings were completed in all.
    ///
    /// Only one of each class of candidates that exchanges map into each other is tried
    /// ([`Search::representatives`]): such an exchange maps the object to itself and fixes
    /// every numbered variable, so it maps the numberings that start with one candidate to
    /// those that start with the other, and both give the same keys. The search recurses only
    /// where it branches, so at most [`LEAF_BUDGET`] times along a path.
    fn search<K: Ord>(
        mut self,
        mut candidates: Vec<Variable>,
        search: &mut Search<'_, '_>,
        key: &impl Fn(&CanonicalRenaming) -> K,
    ) -> Option<K> {
        loop {
            let representatives = search.representatives(candidates);
            if let [only] = representatives.as_slice() {
                self.number(only);
                match self.refine(search.object) {
                    Some(next) => {
                        candidates = next;
                        continue;
                    }
                    None => return self.leaf(search, key),
                }
            }
            let mut least: Option<K> = None;
            for candidate in &representatives {
                let mut branch = self.clone();
                branch.number(candidate);
                let found = match branch.refine(search.object) {
                    Some(next) => branch.search(next, search, key)?,
                    None => branch.leaf(search, key)?,
                };
                if least.as_ref().is_none_or(|least| found < *least) {
                    least = Some(found);
                }
            }
            return least;
        }
    }

    /// The key of this complete numbering, counted; `None` past [`LEAF_BUDGET`].
    fn leaf<K>(
        &self,
        search: &mut Search<'_, '_>,
        key: &impl Fn(&CanonicalRenaming) -> K,
    ) -> Option<K> {
        search.leaves += 1;
        (search.leaves <= LEAF_BUDGET).then(|| key(&self.renaming()))
    }

    fn renaming(&self) -> CanonicalRenaming {
        let renaming = self
            .order
            .iter()
            .enumerate()
            .map(|(index, variable)| (variable.clone(), variable.with_name(format!("!{index}"))))
            .collect::<BTreeMap<_, _>>();
        let substitution = renaming
            .iter()
            .map(|(variable, renamed)| (variable.clone(), Term::variable(renamed.clone())))
            .collect::<Substitution>();
        CanonicalRenaming {
            renaming,
            substitution,
        }
    }
}

/// What one [`Numbering::search`] has used, and the classes of variables whose exchange it
/// found to map the object to itself.
struct Search<'o, 'a> {
    object: &'o Object<'a>,
    /// Complete numberings built.
    leaves: usize,
    /// Exchanges checked.
    exchange_checks: usize,
    /// The classes found so far, as chains: each variable found exchangeable with another
    /// points to a variable of its class; the end of the chain stands for the class.
    class: BTreeMap<Variable, Variable>,
}

impl Search<'_, '_> {
    /// `candidates` without each one whose exchange with a kept one maps the object to itself.
    ///
    /// Such exchanges, which depend on the object alone, are an equivalence (two of them
    /// compose to the third), so a candidate in the class of a kept one is dropped without a
    /// check, and one candidate of each class is kept. Past [`EXCHANGE_CHECKS`] checks, a
    /// candidate not known to be in a kept one's class is kept: trying more candidates than
    /// needed changes the cost, not the least key.
    fn representatives(&mut self, candidates: Vec<Variable>) -> Vec<Variable> {
        debug_assert!(
            !candidates.is_empty(),
            "a tied group holds a pending variable"
        );
        let mut kept: Vec<Variable> = Vec::new();
        for candidate in candidates {
            let class = self.class_of(&candidate).clone();
            if kept.iter().any(|kept| *self.class_of(kept) == class) {
                continue;
            }
            let mut exchangeable = None;
            for kept in &kept {
                if self.exchange_checks >= EXCHANGE_CHECKS {
                    break;
                }
                if kept.kind != candidate.kind || kept.sort != candidate.sort {
                    continue;
                }
                self.exchange_checks += 1;
                if self.object.exchange_fixes(kept, &candidate) {
                    exchangeable = Some(self.class_of(kept).clone());
                    break;
                }
            }
            match exchangeable {
                // Join the candidate's class to the kept one's; `first` is no variable of
                // the candidate's class, so the classes stay chains that end.
                Some(first) => {
                    self.class.insert(class, first);
                }
                None => kept.push(candidate),
            }
        }
        kept
    }

    /// The variable that stands for `variable`'s class as found so far.
    fn class_of<'v>(&'v self, mut variable: &'v Variable) -> &'v Variable {
        // An entry is added only from the end of one chain to the end of another.
        while let Some(earlier) = self.class.get(variable) {
            variable = earlier;
        }
        variable
    }
}

/// One walk of an object that numbers its pending variables in order of first occurrence.
///
/// Terms are walked in preorder; a subterm with no pending variable is skipped. The
/// elements of a map or a set and the operands of a conjunction or a disjunction that hold a
/// pending variable are walked in the order of their labels ([`Pass::label`]), computed with
/// the numbers given before the pass began. Elements whose labels tie form a group that the
/// pass leaves for a later pass (recording the pending variables of the first such group), or,
/// for the stored-order completion, walks in stored order.
struct Pass<'n, 'r> {
    numbering: &'n mut Numbering<'r>,
    /// Labels see the numbers below this one, those given before the pass began.
    frozen: usize,
    /// The label of each term labelled in this pass, by the address of its allocation.
    labels: FxHashMap<usize, u64>,
    stored_order: bool,
    /// The pending variables of the first group of tied elements the pass left.
    stuck: Option<Vec<Variable>>,
}

impl<'n, 'r> Pass<'n, 'r> {
    fn new(numbering: &'n mut Numbering<'r>, stored_order: bool) -> Self {
        let frozen = numbering.order.len();
        Self {
            numbering,
            frozen,
            labels: FxHashMap::default(),
            stored_order,
            stuck: None,
        }
    }

    fn object(&mut self, object: &Object<'_>) {
        for variable in object.variables {
            self.numbering.number(variable);
        }
        for term in object.terms {
            self.term(term);
        }
        self.predicates(object.predicates.iter());
    }

    /// The variables of `term` in preorder. The walk keeps an explicit stack, so a deep term
    /// does not deepen the call stack.
    fn term(&mut self, term: &Term) {
        let mut pending = vec![term];
        // Invariant: `pending` holds, last first, the subterms still to walk in preorder.
        while let Some(term) = pending.pop() {
            if !self.numbering.term_pending(term) {
                continue;
            }
            match term.kind() {
                TermKind::Variable(variable) => self.numbering.number(variable),
                TermKind::DomainValue { .. } => {}
                TermKind::And(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                TermKind::Application { arguments, .. } => pending.extend(arguments.iter().rev()),
                TermKind::Injection { term, .. } => pending.push(term),
                TermKind::Map { entries, rest, .. } => {
                    pending.extend(rest);
                    let entries = entries
                        .iter()
                        .filter(|(key, value)| {
                            self.numbering.term_pending(key) || self.numbering.term_pending(value)
                        })
                        .collect::<Vec<_>>();
                    let entries = self.order(
                        entries,
                        |pass, (key, value)| {
                            let labels = (pass.label(key), pass.label(value));
                            hash_of(&labels)
                        },
                        |numbering, (key, value), candidates| {
                            pending_of_term(numbering, key, candidates);
                            pending_of_term(numbering, value, candidates);
                        },
                    );
                    for (key, value) in entries.into_iter().rev() {
                        pending.push(value);
                        pending.push(key);
                    }
                }
                TermKind::List { heads, rest, .. } => {
                    if let Some((middle, tails)) = rest {
                        pending.extend(tails.iter().rev());
                        pending.push(middle);
                    }
                    pending.extend(heads.iter().rev());
                }
                TermKind::Set { elements, rest, .. } => {
                    pending.extend(rest);
                    let elements = elements
                        .iter()
                        .filter(|element| self.numbering.term_pending(element))
                        .collect::<Vec<_>>();
                    let elements = self.order(elements, Self::label, pending_of_term);
                    pending.extend(elements.into_iter().rev());
                }
            }
        }
    }

    /// The operands of a conjunction or a disjunction (or the constraints) that hold a pending
    /// variable, walked in label order.
    fn predicates<'p>(&mut self, predicates: impl IntoIterator<Item = &'p Predicate>) {
        let predicates = predicates
            .into_iter()
            .filter(|predicate| self.numbering.predicate_pending(predicate))
            .collect::<Vec<_>>();
        for predicate in self.order(predicates, Self::predicate_label, pending_of_predicate) {
            self.predicate(predicate);
        }
    }

    fn predicate(&mut self, predicate: &Predicate) {
        match predicate {
            Predicate::True | Predicate::False => {}
            Predicate::Term(term)
            | Predicate::Ceil(term)
            | Predicate::Defined(term)
            | Predicate::Floor(term) => {
                self.term(term);
            }
            // The two sides of an equality are unordered, like the operands of a conjunction.
            Predicate::Equals(left, right) => {
                let sides = [left, right]
                    .into_iter()
                    .filter(|side| self.numbering.term_pending(side))
                    .collect::<Vec<_>>();
                for side in self.order(sides, Self::label, pending_of_term) {
                    self.term(side);
                }
            }
            Predicate::In(left, right) => {
                self.term(left);
                self.term(right);
            }
            Predicate::Absent(absence) => {
                self.term(absence.key());
                self.term(absence.rest());
            }
            Predicate::Not(inner) => self.predicate(inner),
            Predicate::And(inner) | Predicate::Or(inner) => self.predicates(inner.iter()),
            Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
                self.predicate(left);
                self.predicate(right);
            }
            Predicate::Exists(binder, body) | Predicate::Forall(binder, body) => {
                self.numbering.number(binder);
                self.predicate(body);
            }
        }
    }

    /// `items`, unordered elements that each hold a pending variable, in the order to walk
    /// them: sorted by `label`; a group of two or more with one label is walked in stored
    /// order for the stored-order completion and left otherwise, its pending variables
    /// (`pending_of`) recorded when it is the first group left.
    fn order<'t, T: ?Sized>(
        &mut self,
        items: Vec<&'t T>,
        label: impl Fn(&mut Self, &T) -> u64,
        pending_of: impl Fn(&Numbering<'_>, &T, &mut BTreeSet<Variable>),
    ) -> Vec<&'t T> {
        if items.len() < 2 {
            return items;
        }
        let mut labelled = items
            .into_iter()
            .map(|item| (label(self, item), item))
            .collect::<Vec<_>>();
        // Stable, so a group keeps its stored order.
        labelled.sort_by_key(|(label, _)| *label);
        let mut ordered = Vec::with_capacity(labelled.len());
        for group in labelled.chunk_by(|left, right| left.0 == right.0) {
            if group.len() == 1 || self.stored_order {
                ordered.extend(group.iter().map(|(_, item)| *item));
            } else if self.stuck.is_none() {
                let mut candidates = BTreeSet::new();
                for (_, item) in group {
                    pending_of(self.numbering, item, &mut candidates);
                }
                self.stuck = Some(candidates.into_iter().collect());
            }
        }
        ordered
    }

    /// A hash of `term` that a renaming of the renamed variables among themselves does not
    /// change once it maps numbers to numbers: a renamed variable is labelled by its kind, its
    /// sort and its number if it had one when the pass began, every other node by its
    /// structure, the elements of a map or a set as a multiset. Labels equal for different
    /// terms only make the pass leave a group it could have ordered. Computed bottom-up with
    /// an explicit stack, once per allocation in a pass.
    fn label(&mut self, term: &Term) -> u64 {
        let mut stack = vec![(term, false)];
        // Invariant: a pair `(t, true)` sits below the pairs of all of `t`'s children.
        while let Some((node, children_labelled)) = stack.pop() {
            let address = address_of(node);
            if self.labels.contains_key(&address) {
                continue;
            }
            if !node
                .attributes()
                .variables
                .iter()
                .any(|variable| self.numbering.renamable.contains(variable))
            {
                // No renamed variable: the term itself, through its stored hash.
                self.labels.insert(address, hash_of(&(0u8, node)));
                continue;
            }
            if children_labelled {
                let label = self.node_label(node);
                self.labels.insert(address, label);
                continue;
            }
            stack.push((node, true));
            for_each_child(node, |child| stack.push((child, false)));
        }
        self.labels[&address_of(term)]
    }

    /// The label of `term` from the labels of its children.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn node_label(&self, term: &Term) -> u64 {
        let child = |child: &Term| self.labels[&address_of(child)];
        match term.kind() {
            TermKind::And(left, right) => hash_of(&(1u8, child(left), child(right))),
            TermKind::Application {
                symbol,
                sort_arguments,
                arguments,
            } => hash_of(&(
                2u8,
                &symbol.name,
                sort_arguments,
                arguments.iter().map(child).collect::<Vec<_>>(),
            )),
            TermKind::DomainValue { .. } => hash_of(&(0u8, term)),
            TermKind::Variable(variable) => self.variable_label(variable),
            TermKind::Injection {
                source,
                target,
                term,
            } => hash_of(&(4u8, source, target, child(term))),
            TermKind::Map {
                definition,
                entries,
                rest,
            } => {
                let mut entries = entries
                    .iter()
                    .map(|(key, value)| hash_of(&(child(key), child(value))))
                    .collect::<Vec<_>>();
                entries.sort_unstable();
                hash_of(&(5u8, definition, entries, rest.as_ref().map(child)))
            }
            TermKind::List {
                definition,
                heads,
                rest,
            } => hash_of(&(
                6u8,
                definition,
                heads.iter().map(child).collect::<Vec<_>>(),
                rest.as_ref().map(|(middle, tails)| {
                    (child(middle), tails.iter().map(child).collect::<Vec<_>>())
                }),
            )),
            TermKind::Set {
                definition,
                elements,
                rest,
            } => {
                let mut elements = elements.iter().map(child).collect::<Vec<_>>();
                elements.sort_unstable();
                hash_of(&(7u8, definition, elements, rest.as_ref().map(child)))
            }
        }
    }

    fn variable_label(&self, variable: &Variable) -> u64 {
        if self.numbering.renamable.contains(variable) {
            let number = self
                .numbering
                .index
                .get(variable)
                .filter(|number| **number < self.frozen);
            hash_of(&(3u8, variable.kind, &variable.sort, number))
        } else {
            hash_of(&(8u8, variable))
        }
    }

    /// [`Pass::label`] for a predicate, the operands of a conjunction or a disjunction as a
    /// multiset.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn predicate_label(&mut self, predicate: &Predicate) -> u64 {
        match predicate {
            Predicate::True => hash_of(&10u8),
            Predicate::False => hash_of(&11u8),
            Predicate::Term(term) => hash_of(&(12u8, self.label(term))),
            Predicate::Equals(left, right) => {
                let (left, right) = (self.label(left), self.label(right));
                hash_of(&(13u8, left.min(right), left.max(right)))
            }
            Predicate::Ceil(term) => hash_of(&(14u8, self.label(term))),
            Predicate::Defined(term) => hash_of(&(25u8, self.label(term))),
            Predicate::Floor(term) => hash_of(&(15u8, self.label(term))),
            Predicate::In(left, right) => hash_of(&(16u8, self.label(left), self.label(right))),
            Predicate::Not(inner) => hash_of(&(17u8, self.predicate_label(inner))),
            Predicate::And(operands) | Predicate::Or(operands) => {
                let tag = if matches!(predicate, Predicate::And(_)) {
                    18u8
                } else {
                    19
                };
                let mut operands = operands
                    .iter()
                    .map(|operand| self.predicate_label(operand))
                    .collect::<Vec<_>>();
                operands.sort_unstable();
                hash_of(&(tag, operands))
            }
            Predicate::Implies(left, right) => hash_of(&(
                20u8,
                self.predicate_label(left),
                self.predicate_label(right),
            )),
            Predicate::Iff(left, right) => hash_of(&(
                21u8,
                self.predicate_label(left),
                self.predicate_label(right),
            )),
            Predicate::Exists(binder, body) => hash_of(&(
                22u8,
                self.variable_label(binder),
                self.predicate_label(body),
            )),
            Predicate::Forall(binder, body) => hash_of(&(
                23u8,
                self.variable_label(binder),
                self.predicate_label(body),
            )),
            // The binder is a function of the key and the rest, so it adds no information.
            Predicate::Absent(absence) => hash_of(&(
                24u8,
                absence.collection(),
                self.label(absence.key()),
                self.label(absence.rest()),
            )),
        }
    }
}

/// Add the pending variables of `term` to `candidates`.
fn pending_of_term(numbering: &Numbering<'_>, term: &Term, candidates: &mut BTreeSet<Variable>) {
    candidates.extend(
        term.attributes()
            .variables
            .iter()
            .filter(|variable| numbering.pending(variable))
            .cloned(),
    );
}

/// Add the pending variables of `predicate`, free or bound, to `candidates`.
fn pending_of_predicate(
    numbering: &Numbering<'_>,
    predicate: &Predicate,
    candidates: &mut BTreeSet<Variable>,
) {
    let mut variables = BTreeSet::new();
    collect_all_variables(std::iter::once(predicate), &mut variables);
    candidates.extend(
        variables
            .into_iter()
            .filter(|variable| numbering.pending(variable)),
    );
}

/// The address of `term`'s allocation, which identifies it while it is alive.
fn address_of(term: &Term) -> usize {
    std::ptr::from_ref(term.kind()) as usize
}

fn hash_of(value: &impl Hash) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

#[deny(clippy::wildcard_enum_match_arm)]
fn for_each_child<'t>(term: &'t Term, mut visit: impl FnMut(&'t Term)) {
    match term.kind() {
        TermKind::Variable(_) | TermKind::DomainValue { .. } => {}
        TermKind::And(left, right) => {
            visit(left);
            visit(right);
        }
        TermKind::Application { arguments, .. } => arguments.iter().for_each(visit),
        TermKind::Injection { term, .. } => visit(term),
        TermKind::Map { entries, rest, .. } => {
            for (key, value) in entries {
                visit(key);
                visit(value);
            }
            rest.iter().for_each(visit);
        }
        TermKind::List { heads, rest, .. } => {
            heads.iter().for_each(&mut visit);
            if let Some((middle, tails)) = rest {
                visit(middle);
                tails.iter().for_each(visit);
            }
        }
        TermKind::Set { elements, rest, .. } => {
            elements.iter().for_each(&mut visit);
            rest.iter().for_each(visit);
        }
    }
}

/// The renaming [`RequestNames::canonical`] chose.
#[derive(Default)]
struct CanonicalRenaming {
    renaming: BTreeMap<Variable, Variable>,
    substitution: Substitution,
}

impl CanonicalRenaming {
    fn variable(&self, variable: &Variable) -> Variable {
        self.renaming
            .get(variable)
            .cloned()
            .unwrap_or_else(|| variable.clone())
    }

    fn term(&self, term: &Term) -> Term {
        if self.substitution.is_empty() {
            term.clone()
        } else {
            substitute(term, &self.substitution)
        }
    }

    /// `predicates` renamed, with the operands of every conjunction and disjunction and the
    /// predicates themselves sorted and deduplicated: each list is a conjunction or a
    /// disjunction, so neither its order nor a repeated operand changes what it denotes.
    fn constraints(&self, predicates: &[Predicate]) -> Vec<Predicate> {
        conjunction_set(if self.renaming.is_empty() {
            predicates.to_vec()
        } else {
            rename_predicates(predicates, |variable| self.variable(variable))
        })
    }
}

/// Sort and deduplicate the operands of every conjunction and disjunction in `predicate`, and
/// put the two sides of every equality in order: `\equals(a, b)` and `\equals(b, a)` denote
/// the same predicate, and which side a backend operation stores first may depend on the
/// names of the variables a key renames.
#[deny(clippy::wildcard_enum_match_arm)]
fn sort_operands(predicate: &mut Predicate) {
    match predicate {
        Predicate::Equals(left, right) => {
            if right < left {
                std::mem::swap(left, right);
            }
        }
        Predicate::True
        | Predicate::False
        | Predicate::Term(_)
        | Predicate::Ceil(_)
        | Predicate::Defined(_)
        | Predicate::Floor(_)
        | Predicate::In(..)
        | Predicate::Absent(_) => {}
        Predicate::Not(inner) | Predicate::Exists(_, inner) | Predicate::Forall(_, inner) => {
            sort_operands(Arc::make_mut(inner));
        }
        Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
            sort_operands(Arc::make_mut(left));
            sort_operands(Arc::make_mut(right));
        }
        Predicate::And(operands) | Predicate::Or(operands) => {
            let mut sorted = operands.to_vec();
            for operand in &mut sorted {
                sort_operands(operand);
            }
            sorted.sort();
            sorted.dedup();
            *operands = sorted.into();
        }
    }
}

/// The first `{base}!{marker}{counter}` not in `avoid`, added to `avoid`; `counter` ends one
/// past the value that was used.
pub(crate) fn fresh_name(
    base: &str,
    marker: FreshMarker,
    counter: &mut u64,
    avoid: &mut BTreeSet<Name>,
) -> String {
    fresh_name_apart(base, marker, counter, avoid, &RequestNames::default())
}

/// [`fresh_name`], skipping also every candidate spelled like a variable of `request`, for a
/// local mint that a response can print next to the request's variables.
pub(crate) fn fresh_name_apart(
    base: &str,
    marker: FreshMarker,
    counter: &mut u64,
    avoid: &mut BTreeSet<Name>,
    request: &RequestNames,
) -> String {
    // Invariant: `counter` only grows, so at most |avoid| + |request| + 1 names are tried.
    loop {
        let name = with_fresh_marker(base, marker, *counter);
        *counter += 1;
        if !request.spells(&name) && avoid.insert(name.as_str().into()) {
            return name;
        }
    }
}

/// The counter of one request (an execution, a search, a proof, or a sequence of steps a
/// caller treats as one), and the spellings of the request's variables.
///
/// Every name a rewrite introduces into a state, and every claim variable a proof renames, is
/// minted by `FreshCounter::mint`, which takes the next value of one counter that only grows:
/// two mints of a request differ in their counter, so no name is reused along a path, even
/// after its first variable left the state. A candidate spelled like a variable of the request
/// is skipped, so no mint prints like a name of the request, free or bound. Requests built
/// from the same patterns mint the same names.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct FreshCounter {
    next: u64,
    request: RequestNames,
}

impl FreshCounter {
    /// The counter of a request whose patterns are `patterns`: every variable of them, free or
    /// bound, is a name of the request.
    pub fn for_request(patterns: &[&Pattern]) -> Self {
        Self::for_request_names(RequestNames::of(patterns))
    }

    /// The counter of a request with the given names.
    pub fn for_request_names(request: RequestNames) -> Self {
        Self { next: 0, request }
    }

    /// The next value of the counter: how many values the request has used, so a caller can
    /// tell whether a step minted a name.
    pub fn next_index(&self) -> u64 {
        self.next
    }

    /// The names of the request.
    pub fn request(&self) -> &RequestNames {
        &self.request
    }

    /// The first `{base}!{marker}{counter}` from this request's counter that `avoid` does not
    /// hold and that no variable of the request is spelled as, taken in `avoid`.
    pub(crate) fn mint(
        &mut self,
        base: &str,
        marker: FreshMarker,
        avoid: &mut (impl NamesToAvoid + ?Sized),
    ) -> String {
        // Invariant: `next` only grows, so at most |avoid| + |request| + 1 names are tried.
        loop {
            let name = with_fresh_marker(base, marker, self.next);
            self.next = self
                .next
                .checked_add(1)
                .expect("a request mints fewer than 2^64 names");
            if !self.request.spells(&name) && avoid.take(&name) {
                return name;
            }
        }
    }
}

/// The names a mint must not take: those of the variables it must stay apart from, and the
/// names it has taken.
pub(crate) trait NamesToAvoid {
    /// Takes `name` when it is not held: whether it was free.
    fn take(&mut self, name: &str) -> bool;
}

impl NamesToAvoid for BTreeSet<Name> {
    fn take(&mut self, name: &str) -> bool {
        self.insert(name.into())
    }
}

/// `variable` renamed to a `{name}!{counter}` from the request's counter
/// ([`FreshCounter::mint`]) that is not in `names_to_avoid`.
///
/// `name` is the variable's name up to its first `!`: a rule variable renamed apart
/// (`Rule#X!apart3`) or an earlier mint mints from its original name (`X`), since the new
/// counter alone makes the name new.
pub(crate) fn fresh_variable(
    variable: &Variable,
    names_to_avoid: &mut (impl NamesToAvoid + ?Sized),
    counter: &mut FreshCounter,
) -> Term {
    let base = variable
        .name
        .split_once('!')
        .map_or(variable.name.as_ref(), |(base, _)| base);
    let name = counter.mint(base, FreshMarker::Rewrite, names_to_avoid);
    Term::variable(variable.with_name(name))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        rule::{Absence, KeyedCollection, Predicate},
        term::{CollectionSymbols, ListDefinition, MapDefinition, Sort, Symbol},
    };

    fn variable(name: &str) -> Variable {
        Variable::new(name, Sort::simple("SortS"))
    }

    fn pattern(free: &str, bound: &str) -> Pattern {
        Pattern {
            term: Term::variable(variable(free)),
            constraints: vec![Predicate::Exists(
                variable(bound),
                Arc::new(Predicate::True),
            )],
        }
    }

    #[test]
    fn request_names_hold_the_spellings_of_free_and_bound_variables() {
        let names = RequestNames::of(&[&pattern("Ex-hX-b0", "Y")]);
        assert!(names.spells("Ex-hX-b0"));
        assert!(
            names.spells("Ex#X!0"),
            "the mint prints like the request variable"
        );
        assert!(names.spells("Y"));
        assert!(!names.spells("Ex#Y!0"));
        assert!(!names.spells("X"));
    }

    /// A state's key, with its shape hash, which every state of that key shares
    /// ([`RequestNames::shape_hash`]): the key tests below compare both.
    fn keyed(request: &RequestNames, pattern: &Pattern) -> (Pattern, u64) {
        (request.state_key(pattern), request.shape_hash(pattern))
    }

    #[test]
    fn a_state_key_identifies_states_up_to_the_names_the_request_did_not_give() {
        let request = RequestNames::of(&[&pattern("X", "B")]);
        let state = |term: &str, left: &str, right: &str| Pattern {
            term: Term::variable(variable(term)),
            constraints: vec![Predicate::Exists(
                variable("Ex#W!9"),
                Arc::new(Predicate::Equals(
                    Term::variable(variable(left)),
                    Term::variable(variable(right)),
                )),
            )],
        };
        let key = |term, left, right| keyed(&request, &state(term, left, right));
        assert_eq!(
            key("Ex#Y!0", "Ex#Y!0", "Ex#Z!1"),
            key("Ex#Y!4", "Ex#Y!4", "Ex#Z!2"),
            "states that differ in the names of their mints share a key"
        );
        assert_eq!(
            key("Ex#Y!0", "Ex#Y!0", "Ex#W!9"),
            key("Ex#Y!3", "Ex#Y!3", "Ex#W!9"),
            "a bound variable is renamed with its binder"
        );
        assert_ne!(
            key("Ex#Y!0", "Ex#Y!0", "Ex#Z!1"),
            key("Ex#Y!0", "Ex#Z!1", "Ex#Z!1"),
            "the key keeps which positions share a variable"
        );
        assert_ne!(
            key("X", "X", "Ex#Z!1"),
            key("Ex#Y!0", "Ex#Y!0", "Ex#Z!1"),
            "a variable of the request is not a mint"
        );
        assert_eq!(key("X", "X", "Ex#Z!1"), key("X", "X", "Ex#Z!7"));
        let named = Pattern {
            term: Term::variable(variable("X")),
            constraints: Vec::new(),
        };
        assert_eq!(request.state_key(&named), named);
        assert_ne!(
            request.shape_hash(&named),
            request.shape_hash(&state("Ex#Y!0", "Ex#Y!0", "Ex#Z!1")),
            "a variable of the request hashes as itself"
        );
    }

    /// The map `{key |-> value}` over element variables named by `entries`' keys and integer
    /// values.
    fn map(entries: &[(&str, &str)]) -> Term {
        let definition = Arc::new(MapDefinition {
            symbols: CollectionSymbols {
                unit: "unit".into(),
                element: "element".into(),
                concat: "concat".into(),
            },
            key_sort: Sort::simple("SortS"),
            value_sort: Sort::simple("SortInt"),
            map_sort: "SortMap".into(),
            map_kind: crate::term::CollectionSortKind::Library,
        });
        Term::map(
            definition,
            entries
                .iter()
                .map(|(key, value)| {
                    (
                        Term::variable(variable(key)),
                        Term::raw_domain_value(Sort::simple("SortInt"), *value),
                    )
                })
                .collect(),
            None,
        )
    }

    /// Map entries are stored in the order of their keys, which compares names, so two
    /// renamings of one map store their entries in different orders; the key numbers the
    /// entries in an order that compares the renamed variables by sort only, so both get one
    /// key, while maps that are not renamings of each other keep different keys.
    #[test]
    fn a_state_key_numbers_map_entries_whatever_the_names_of_their_keys() {
        let request = RequestNames::default();
        let key = |entries: &[(&str, &str)]| {
            keyed(
                &request,
                &Pattern {
                    term: map(entries),
                    constraints: Vec::new(),
                },
            )
        };
        let first = [
            ("Ex#K!0", "5"),
            ("Ex#K!3", "4"),
            ("Ex#K!6", "3"),
            ("Ex#K!9", "2"),
        ];
        let second = [
            ("Ex#K!0", "5"),
            ("Ex#K!3", "4"),
            ("Ex#K!6", "3"),
            ("Ex#K!10", "2"),
        ];
        assert_eq!(key(&first), key(&second));
        assert_ne!(
            key(&first),
            key(&[
                ("Ex#K!0", "5"),
                ("Ex#K!3", "4"),
                ("Ex#K!6", "3"),
                ("Ex#K!10", "1"),
            ])
        );
    }

    /// `go(map, list)`: a map from element variables named by `keys` to `0`, and the list of
    /// the element variables named by `list`, the shape a rule `go(M, L) => go(M (?K |-> 0), L
    /// ListItem(?K))` builds.
    fn map_and_list(keys: &[&str], list: &[&str]) -> Pattern {
        let entries = keys.iter().map(|key| (*key, "0")).collect::<Vec<_>>();
        let list_definition = Arc::new(ListDefinition {
            symbols: CollectionSymbols {
                unit: "listUnit".into(),
                element: "listElement".into(),
                concat: "listConcat".into(),
            },
            element_sort: Sort::simple("SortS"),
            list_sort: "SortList".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let list = Term::list(
            list_definition,
            list.iter()
                .map(|name| Term::variable(variable(name)))
                .collect(),
            None,
        );
        Pattern {
            term: go(vec![map(&entries), list]),
            constraints: Vec::new(),
        }
    }

    /// A step that narrows a fresh variable subject `Ex#Y!k` to a rule's left side `c` and
    /// mints a fresh `Ex#Y!(k+2)` as its successor leaves `Ex#Y!k = c` behind, which the
    /// successor no longer mentions: a cycle through such steps reaches `Y4 ∧ Y0 = c ∧ Y2 = c`
    /// from `Y2 ∧ Y0 = c`. Both say there is one element `c` denotes and nothing more of `Y0`
    /// or `Y2`, so they share a key. A lone such equation is no redundancy (it states that `c`
    /// denotes one element), nor is one whose variable the request names or another conjunct
    /// mentions; an equation of two variables, one of them occurring nowhere else, is.
    #[test]
    fn a_state_key_drops_an_equation_its_own_variable_and_the_rest_of_the_state_imply() {
        let request = RequestNames::of(&[&pattern("N", "B")]);
        let c = Term::application(
            Arc::new(Symbol::constructor("c", Vec::new(), Sort::simple("SortS"))),
            Vec::new(),
            Vec::new(),
        );
        let var = |name: &str| Term::variable(variable(name));
        let equals = |name: &str, value: &Term| Predicate::Equals(var(name), value.clone());
        let state = |term: &str, constraints: Vec<Predicate>| Pattern {
            term: var(term),
            constraints,
        };
        let key = |pattern: &Pattern| keyed(&request, pattern);
        let two = state("Ex#Y!2", vec![equals("Ex#Y!0", &c)]);
        let three = state(
            "Ex#Y!4",
            vec![equals("Ex#Y!0", &c), Predicate::Equals(c.clone(), var("Ex#Y!2"))],
        );
        assert_eq!(key(&two), key(&three), "the cycle's states share a key");
        assert_ne!(
            key(&two),
            key(&state("Ex#Y!2", Vec::new())),
            "a lone equation states that c denotes one element"
        );
        assert_ne!(
            key(&state("Ex#Y!4", vec![equals("Ex#Y!0", &c), equals("N", &c)])),
            key(&state("Ex#Y!4", vec![equals("Ex#Y!0", &c)])),
            "an equation of a variable the request names is the request's"
        );
        assert_eq!(
            key(&state("Ex#Y!4", vec![equals("Ex#Y!0", &c), equals("N", &c)])),
            key(&state("Ex#Y!4", vec![equals("N", &c)])),
            "the request's variable is the witness of the other"
        );
        let apart = Predicate::Not(Arc::new(equals("Ex#Y!2", &var("Ex#Y!4"))));
        let mentioned = state(
            "Ex#Y!4",
            vec![equals("Ex#Y!0", &c), equals("Ex#Y!2", &c), apart.clone()],
        );
        assert_eq!(
            key(&mentioned),
            key(&state("Ex#Y!4", vec![equals("Ex#Y!2", &c), apart.clone()])),
            "the equation of the variable no other conjunct mentions goes"
        );
        assert_ne!(
            key(&mentioned),
            key(&state("Ex#Y!4", vec![equals("Ex#Y!0", &c), apart])),
            "a variable another conjunct mentions keeps its equation"
        );
        assert_eq!(
            key(&state("Ex#Y!4", vec![equals("Ex#Y!0", &var("Ex#Y!4"))])),
            key(&state("Ex#Y!4", Vec::new())),
            "a variable equal to an element variable and nothing more is any element"
        );
        assert_ne!(
            key(&state("Ex#Y!0", vec![equals("Ex#Y!0", &c)])),
            key(&state("Ex#Y!0", Vec::new())),
            "the term's own variable keeps its equation"
        );
    }

    /// `go(arguments)`, a constructor application.
    fn go(arguments: Vec<Term>) -> Term {
        let symbol = Arc::new(Symbol::constructor(
            "go",
            arguments.iter().map(Term::sort).collect(),
            Sort::simple("SortS"),
        ));
        Term::application(symbol, Vec::new(), arguments)
    }

    /// Map entries that differ only in the names of their keys tie, and their stored order
    /// compares names (`!10` before `!3`); the list tells them apart, so two renamings of
    /// one state get one key whatever order their names store the entries in.
    #[test]
    fn a_state_key_orders_tied_map_entries_by_where_their_variables_occur_elsewhere() {
        let request = RequestNames::default();
        let first = map_and_list(
            &["Ex#K!0", "Ex#K!3", "Ex#K!6", "Ex#K!9"],
            &["Ex#K!0", "Ex#K!3", "Ex#K!6", "Ex#K!9"],
        );
        let second = map_and_list(
            &["Ex#K!0", "Ex#K!10", "Ex#K!3", "Ex#K!6"],
            &["Ex#K!0", "Ex#K!3", "Ex#K!6", "Ex#K!10"],
        );
        assert_eq!(keyed(&request, &first), keyed(&request, &second));
        let reordered = map_and_list(
            &["Ex#K!0", "Ex#K!3", "Ex#K!6", "Ex#K!9"],
            &["Ex#K!9", "Ex#K!0", "Ex#K!3", "Ex#K!6"],
        );
        assert_eq!(
            keyed(&request, &first),
            keyed(&request, &reordered),
            "a permutation of the list is a renaming of the map's keys"
        );
        let repeated = map_and_list(
            &["Ex#K!0", "Ex#K!3", "Ex#K!6", "Ex#K!9"],
            &["Ex#K!0", "Ex#K!0", "Ex#K!6", "Ex#K!9"],
        );
        assert_ne!(keyed(&request, &first), keyed(&request, &repeated));
    }

    /// The map `{key |-> value}` over element variables of sort `SortS` on both sides.
    fn variable_map(entries: &[(&str, &str)]) -> Pattern {
        let definition = Arc::new(MapDefinition {
            symbols: CollectionSymbols {
                unit: "unit".into(),
                element: "element".into(),
                concat: "concat".into(),
            },
            key_sort: Sort::simple("SortS"),
            value_sort: Sort::simple("SortS"),
            map_sort: "SortMap".into(),
            map_kind: crate::term::CollectionSortKind::Library,
        });
        Pattern {
            term: Term::map(
                definition,
                entries
                    .iter()
                    .map(|(key, value)| {
                        (
                            Term::variable(variable(key)),
                            Term::variable(variable(value)),
                        )
                    })
                    .collect(),
                None,
            ),
            constraints: Vec::new(),
        }
    }

    /// `{X |-> Y, Y |-> Y}`: the two entries tie while neither variable has a number, and
    /// nothing outside the map tells them apart, so a numbering must start from one of the
    /// variables. Stored order starts from whichever name sorts first, which a renaming
    /// changes; the key is the least over both starts, so it does not.
    #[test]
    fn a_state_key_tries_each_variable_of_a_group_nothing_orders() {
        let request = RequestNames::default();
        let key = |entries: &[(&str, &str)]| keyed(&request, &variable_map(entries));
        let first = key(&[("Ex#A!0", "Ex#B!1"), ("Ex#B!1", "Ex#B!1")]);
        let second = key(&[("Ex#B!1", "Ex#A!0"), ("Ex#A!0", "Ex#A!0")]);
        assert_eq!(first, second);
        assert_ne!(
            first,
            key(&[("Ex#A!0", "Ex#A!0"), ("Ex#B!1", "Ex#B!1")]),
            "two loops are not a loop and an edge into it"
        );
        let cycle = key(&[
            ("Ex#A!0", "Ex#B!1"),
            ("Ex#B!1", "Ex#C!2"),
            ("Ex#C!2", "Ex#A!0"),
        ]);
        assert_eq!(
            cycle,
            key(&[
                ("Ex#A!0", "Ex#C!2"),
                ("Ex#C!2", "Ex#B!1"),
                ("Ex#B!1", "Ex#A!0"),
            ])
        );
    }

    /// The set of `names` as element variables of sort `SortS`.
    fn variable_set(names: &[String]) -> Term {
        let definition = Arc::new(ListDefinition {
            symbols: CollectionSymbols {
                unit: "setUnit".into(),
                element: "setElement".into(),
                concat: "setConcat".into(),
            },
            element_sort: Sort::simple("SortS"),
            list_sort: "SortSet".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        Term::set(
            definition,
            names
                .iter()
                .map(|name| Term::variable(variable(name)))
                .collect(),
            None,
        )
    }

    /// Variables that every exchange maps the state to itself are tried once: the 40 elements
    /// of the set are one class, so the search numbers them along one path and still has
    /// budget for the two starts the map `{X |-> Y, Y |-> Y}` needs, where trying every
    /// element would exhaust it and fall back to stored order, which depends on the names
    /// of `X` and `Y`. A few kilobytes, well under a second.
    #[test]
    fn a_state_key_tries_interchangeable_variables_once() {
        let request = RequestNames::default();
        let key = |offset: usize, x: &str, y: &str| {
            let set = (0..40)
                .map(|index| format!("Ex#K!{}", index + offset))
                .collect::<Vec<_>>();
            let map = variable_map(&[(x, y), (y, y)]).term;
            keyed(
                &request,
                &Pattern {
                    term: go(vec![variable_set(&set), map]),
                    constraints: Vec::new(),
                },
            )
        };
        assert_eq!(key(0, "Ex#A!0", "Ex#B!1"), key(95, "Ex#B!1", "Ex#A!0"),);
    }

    /// Constraints are a conjunction: the key numbers them in an order that does not compare
    /// the renamed names, and sorts them after renaming, so states that list one set of
    /// constraints in different orders, under different names, share a key.
    #[test]
    fn a_state_key_does_not_depend_on_the_order_of_constraints() {
        let request = RequestNames::default();
        let state = |first: &str, second: &str, swap: bool| {
            let mut constraints = vec![
                Predicate::Equals(
                    Term::variable(variable(first)),
                    Term::raw_domain_value(Sort::simple("SortInt"), "1"),
                ),
                Predicate::Ceil(Term::variable(variable(second))),
            ];
            if swap {
                constraints.reverse();
            }
            Pattern {
                term: Term::variable(variable("Ex#Z!7")),
                constraints,
            }
        };
        assert_eq!(
            keyed(&request, &state("Ex#A!1", "Ex#B!2", false)),
            keyed(&request, &state("Ex#B!5", "Ex#A!4", true))
        );
        assert_ne!(
            keyed(&request, &state("Ex#A!1", "Ex#B!2", false)),
            keyed(&request, &state("Ex#A!1", "Ex#A!1", false))
        );
    }

    /// `\equals(a, b)` and `\equals(b, a)` denote the same predicate, and which side an
    /// operation stores first may follow the names of its variables (`!10` before `!3`). So
    /// two renamings of a state that store an equality's sides in the two orders share a key,
    /// whether the term numbers the equality's variables first (`go(X, Y)`) or only the
    /// equality and another constraint do; an equality with another constraint on the other
    /// side (which no renaming reaches) does not.
    #[test]
    fn a_state_key_does_not_depend_on_the_order_of_the_sides_of_an_equality() {
        let request = RequestNames::default();
        let element = |name: &str| Term::variable(variable(name));
        let numbered = |first: &str, second: &str, swap: bool| {
            let (left, right) = if swap {
                (element(second), element(first))
            } else {
                (element(first), element(second))
            };
            Pattern {
                term: go(vec![element(first), element(second)]),
                constraints: vec![Predicate::Not(Arc::new(Predicate::Equals(left, right)))],
            }
        };
        assert_eq!(
            keyed(&request, &numbered("Ex#K!3", "Ex#K!9", false)),
            keyed(&request, &numbered("Ex#K!3", "Ex#K!10", true))
        );
        // Set variables: an equation of two element variables, one of which occurs nowhere
        // else, is redundant and leaves the key ([`RequestNames::without_redundant_equations`]),
        // which would give every state below one key.
        let set = |name: &str| Term::variable(Variable::set(name, Sort::simple("SortS")));
        let unnumbered = |left: &str, right: &str, defined: &str| Pattern {
            term: go(Vec::new()),
            constraints: vec![
                Predicate::Equals(set(left), set(right)),
                Predicate::Ceil(set(defined)),
            ],
        };
        assert_eq!(
            keyed(&request, &unnumbered("Ex#X!1", "Ex#Y!2", "Ex#Y!2")),
            keyed(&request, &unnumbered("Ex#A!3", "Ex#B!4", "Ex#A!3"))
        );
        assert_eq!(
            keyed(&request, &unnumbered("Ex#X!1", "Ex#Y!2", "Ex#X!1")),
            keyed(&request, &unnumbered("Ex#X!1", "Ex#Y!2", "Ex#Y!2"))
        );
        assert_ne!(
            keyed(&request, &unnumbered("Ex#X!1", "Ex#Y!2", "Ex#Y!2")),
            keyed(
                &request,
                &Pattern {
                    term: go(Vec::new()),
                    constraints: vec![
                        Predicate::Equals(set("Ex#X!1"), set("Ex#Y!2")),
                        Predicate::Ceil(set("Ex#Z!3")),
                    ],
                }
            )
        );
    }

    /// `predicate` with the operands of every conjunction and disjunction in reverse order,
    /// which denotes the same predicate.
    fn reverse_operands(predicate: &mut Predicate) {
        match predicate {
            Predicate::And(operands) | Predicate::Or(operands) => {
                let mut reversed = operands.to_vec();
                reversed.reverse();
                reversed.iter_mut().for_each(reverse_operands);
                *operands = reversed.into();
            }
            Predicate::Not(inner) | Predicate::Exists(_, inner) | Predicate::Forall(_, inner) => {
                reverse_operands(Arc::make_mut(inner));
            }
            Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
                reverse_operands(Arc::make_mut(left));
                reverse_operands(Arc::make_mut(right));
            }
            _ => {}
        }
    }

    /// `go([K1, .., K6])` with one constraint `wrap(Ki, Vi)` per element, where `Vi` occurs
    /// nowhere else. The constraints differ only in the names of their variables, so they tie
    /// until the list has numbered the `Ki`; the order the `Vi` are then numbered in must come
    /// from the `Ki` alone, through the label of every kind of constraint, so a renaming that
    /// also lists the constraints, and the operands of their conjunctions and disjunctions, in
    /// another order keeps the key. Six constraints, because a label that ignores the `Ki`
    /// leaves the `Vi` tied, and the search over their 6! = 720 orders exceeds
    /// [`LEAF_BUDGET`], so the key then falls back to stored order, which compares names;
    /// with four (24 orders) the search would hide such a label. A state with as many
    /// variables where one `Ki` is constrained twice and another not at all (which no
    /// renaming reaches) gets another key.
    #[test]
    fn a_state_key_orders_tied_constraints_of_every_kind_by_their_numbered_variables() {
        let request = RequestNames::default();
        let element = |name: &str| Term::variable(variable(name));
        let equals = |key: &str, value: &str| Predicate::Equals(element(key), element(value));
        let map = Arc::new(MapDefinition {
            symbols: CollectionSymbols {
                unit: "unit".into(),
                element: "element".into(),
                concat: "concat".into(),
            },
            key_sort: Sort::simple("SortS"),
            value_sort: Sort::simple("SortS"),
            map_sort: "SortMap".into(),
            map_kind: crate::term::CollectionSortKind::Library,
        });
        type Wrap<'a> = &'a dyn Fn(&str, &str) -> Predicate;
        let wrappers: [(&str, Wrap<'_>); 10] = [
            ("in", &|key, value| {
                Predicate::In(element(key), element(value))
            }),
            ("floor", &|key, value| {
                Predicate::Floor(go(vec![element(key), element(value)]))
            }),
            ("or", &|key, value| {
                Predicate::Or(vec![equals(key, value), Predicate::False].into())
            }),
            ("and", &|key, value| {
                Predicate::And(vec![Predicate::True, equals(key, value)].into())
            }),
            ("not", &|key, value| {
                Predicate::Not(Arc::new(equals(key, value)))
            }),
            ("implies", &|key, value| {
                Predicate::Implies(Arc::new(Predicate::True), Arc::new(equals(key, value)))
            }),
            ("iff", &|key, value| {
                Predicate::Iff(Arc::new(equals(key, value)), Arc::new(Predicate::False))
            }),
            ("forall", &|key, value| {
                let bound = value.replace('V', "W");
                Predicate::Forall(
                    variable(&bound),
                    Arc::new(Predicate::Or(
                        vec![equals(key, value), Predicate::Ceil(element(&bound))].into(),
                    )),
                )
            }),
            ("absent key", &|key, value| {
                Absence::predicate(
                    KeyedCollection::Map(map.clone()),
                    element(key),
                    Term::variable(Variable::new(value, Sort::simple("SortMap"))),
                )
            }),
            // `Vi` absent from `{Ki |-> Ki}`: only the rest tells the constraints apart.
            ("absent from", &|key, value| {
                Absence::predicate(
                    KeyedCollection::Map(map.clone()),
                    element(value),
                    Term::map(map.clone(), vec![(element(key), element(key))], None),
                )
            }),
        ];
        let list = Arc::new(ListDefinition {
            symbols: CollectionSymbols {
                unit: "listUnit".into(),
                element: "listElement".into(),
                concat: "listConcat".into(),
            },
            element_sort: Sort::simple("SortS"),
            list_sort: "SortList".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        for (kind, wrap) in wrappers {
            // The list holds `keys`; the constraints pair `constrained` with `values`.
            let key = |keys: [&str; 6], constrained: [&str; 6], values: [&str; 6], reversed| {
                let mut constraints = constrained
                    .iter()
                    .zip(values)
                    .map(|(key, value)| wrap(key, value))
                    .collect::<Vec<_>>();
                if reversed {
                    constraints.reverse();
                    constraints.iter_mut().for_each(reverse_operands);
                }
                let elements = keys.iter().map(|key| element(key)).collect();
                keyed(
                    &request,
                    &Pattern {
                        term: go(vec![Term::list(list.clone(), elements, None)]),
                        constraints,
                    },
                )
            };
            let keys = ["Ex#K!0", "Ex#K!3", "Ex#K!6", "Ex#K!9", "Ex#K!15", "Ex#K!18"];
            let values = [
                "Ex#V!1", "Ex#V!4", "Ex#V!7", "Ex#V!10", "Ex#V!16", "Ex#V!19",
            ];
            let renamed_keys = [
                "Ex#K!12", "Ex#K!2", "Ex#K!5", "Ex#K!8", "Ex#K!20", "Ex#K!22",
            ];
            let renamed_values = [
                "Ex#V!11", "Ex#V!14", "Ex#V!13", "Ex#V!3", "Ex#V!23", "Ex#V!21",
            ];
            assert_eq!(
                key(keys, keys, values, false),
                key(renamed_keys, renamed_keys, renamed_values, true),
                "{kind}"
            );
            let mut twice = keys;
            twice[1] = keys[0];
            assert_ne!(
                key(keys, keys, values, false),
                key(keys, twice, values, false),
                "{kind}"
            );
        }
    }

    /// A solution's key renames the variables the request does not name in the bound values
    /// and the constraints together, and keeps the request's names.
    #[test]
    fn a_solution_key_identifies_solutions_up_to_the_names_the_request_did_not_give() {
        let request = RequestNames::of(&[&pattern("VarV", "B")]);
        let solution = |value: &str| {
            let substitution =
                Substitution::from([(variable("VarV"), Term::variable(variable(value)))]);
            let constraints = vec![Predicate::Ceil(Term::variable(variable(value)))];
            request.solution_key(&substitution, &constraints)
        };
        assert_eq!(solution("Ex#X!0"), solution("Ex#X!1"));
        assert_ne!(solution("Ex#X!0"), solution("VarV"));
        let (substitution, _) = solution("Ex#X!0");
        assert!(substitution.contains_key(&variable("VarV")));
    }

    #[test]
    fn a_request_counter_never_reuses_a_value() {
        let mut counter = FreshCounter::for_request(&[]);
        let mut first = BTreeSet::new();
        let mut second = BTreeSet::new();
        assert_eq!(counter.mint("X", FreshMarker::Rewrite, &mut first), "X!0");
        // Another avoid set, as in a later step whose state no longer has `X!0`.
        assert_eq!(counter.mint("X", FreshMarker::Rewrite, &mut second), "X!1");
        assert_eq!(
            counter.mint("Y", FreshMarker::Claim, &mut second),
            "Y!claim2"
        );
    }

    #[test]
    fn a_request_counter_skips_the_spellings_of_the_request() {
        let mut counter =
            FreshCounter::for_request(&[&pattern("Ex-hX-b0", "Ex-hX-b1"), &pattern("Z", "Y")]);
        let mut avoid = BTreeSet::new();
        assert_eq!(
            counter.mint("Ex#X", FreshMarker::Rewrite, &mut avoid),
            "Ex#X!2"
        );
        assert_eq!(
            counter.mint("Ex#Y", FreshMarker::Rewrite, &mut avoid),
            "Ex#Y!3"
        );
    }
}
