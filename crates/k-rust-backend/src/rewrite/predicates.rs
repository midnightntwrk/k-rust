//! Predicate vocabulary shared by the rewriting, search, and proof layers (a
//! responsibility, not an algorithm): three-valued predicate truth, alpha equivalence of
//! quantified conditions, unique extension with an `FxHashMap` position index, substitution
//! into predicates, constructor-domain coverage (the finite no-junk check), and the
//! concreteness check of rule attributes. O(|predicates|) per call; no worklist beyond the binder
//! peel. Predicate truth bumps `Counter::SimplifyPredicateNodesVisited` once per node it reads.

use std::sync::Arc;
use std::{
    collections::{BTreeMap, BTreeSet},
    hash::{Hash, Hasher},
};

use k_rust_kore::{
    measure::{self, Counter},
    names::BuiltinSort,
};
use rustc_hash::{FxHashMap, FxHasher};

use crate::{
    definition::{BackendDefinition, ConstructorHead, constructor_head},
    fresh::fresh_name,
    rule::{
        Concreteness, ConstraintKind, Predicate, RewriteRule, collect_all_variables, mentions_free,
    },
    substitution::{Substitution, substitute},
    term::{
        Term, TermKind, Variable, VariableKind, immediate_children,
        names::{FreshMarker, VariableProvenance, split_marker},
    },
};

use super::{Pattern, Truth, is_functional_pattern};

fn conjoin(mut predicates: Vec<Predicate>) -> Predicate {
    match predicates.len() {
        0 => Predicate::True,
        1 => predicates.pop().unwrap(),
        _ => Predicate::And(predicates.into()),
    }
}

/// The conjunction of `predicates`, with each of its free variables that `pattern` does not hold
/// (neither its term nor its constraints) bound by an existential, outermost first in order of
/// first occurrence in the conjunction ([`free_variables_by_first_occurrence`]). The order of the
/// binders so depends on where the variables occur, not on their names, which a renaming of the
/// rule that introduced them changes.
///
/// The state's term is looked up variable by variable, never copied: a step on a configuration
/// of `V` variables pays for the condition's variables, not for `V`. The constraints' variables
/// are gathered only when some variable of the condition is not the term's.
pub(crate) fn quantify_introduced_variables(
    pattern: &Pattern,
    predicates: Vec<Predicate>,
) -> Predicate {
    let introduced_in = |condition: &Predicate| {
        let state_term_variables = &pattern.term.attributes().variables;
        let mut introduced = free_variables_by_first_occurrence(condition)
            .into_iter()
            .filter(|variable| !state_term_variables.contains(variable))
            .collect::<Vec<_>>();
        if !introduced.is_empty() {
            let constraint_variables = pattern
                .constraints
                .iter()
                .flat_map(Predicate::free_variables)
                .collect::<BTreeSet<_>>();
            introduced.retain(|variable| !constraint_variables.contains(variable));
        }
        introduced
    };
    let is_existential = |variable: &Variable| {
        split_marker(&variable.name, &[VariableProvenance::Existential]).0
            == Some(VariableProvenance::Existential)
    };
    let mut condition = conjoin(predicates);
    let mut introduced = introduced_in(&condition);
    // A rule's existential (`?Y`, marked `Ex#`) that a conjunct equates with a defined term is
    // that term ([`eliminate_equated_variables`]); the step's other introduced variables are
    // left as they were.
    if introduced.iter().any(is_existential) {
        let conjuncts = match &condition {
            Predicate::And(conjuncts) => conjuncts.to_vec(),
            Predicate::True => Vec::new(),
            single => vec![single.clone()],
        };
        let eliminated = eliminate_equated_variables(conjuncts, |predicates| {
            introduced_in(&conjoin(predicates.to_vec()))
                .into_iter()
                .filter(is_existential)
                .collect()
        });
        condition = conjoin(eliminated);
        introduced = introduced_in(&condition);
    }
    for variable in introduced.into_iter().rev() {
        condition = Predicate::Exists(variable, Arc::new(condition));
    }
    condition
}

/// `predicates` with each variable that `quantified` gives (the variables about to be bound by
/// an existential) eliminated where a conjunct equates it with a defined term: an element
/// variable `?Y` and a term `t` free of `?Y` and of the other quantified variables and with no
/// undefined part make `∃?Y. (?Y = t ∧ ψ)` equal to `ψ[t/?Y]`, since an element variable
/// denotes a defined element and `t` is one. So an `ensures` that binds a rule's existential
/// to a value of the configuration states that value rather than an existential over it, which
/// a solver may not decide.
pub(crate) fn eliminate_equated_variables(
    mut predicates: Vec<Predicate>,
    quantified: impl Fn(&[Predicate]) -> BTreeSet<Variable>,
) -> Vec<Predicate> {
    loop {
        let fresh = quantified(&predicates);
        if fresh.is_empty() {
            return predicates;
        }
        let binding = predicates
            .iter()
            .enumerate()
            .find_map(|(index, predicate)| {
                let Predicate::Equals(left, right) = predicate else {
                    return None;
                };
                [(left, right), (right, left)]
                    .into_iter()
                    .find_map(|(variable, value)| match variable.kind() {
                        TermKind::Variable(variable)
                            if variable.kind == VariableKind::Element
                                && fresh.contains(variable)
                                && value.attributes().ceil_free()
                                && value.attributes().variables.is_disjoint(&fresh) =>
                        {
                            Some((index, variable.clone(), value.clone()))
                        }
                        _ => None,
                    })
            });
        let Some((index, variable, value)) = binding else {
            return predicates;
        };
        predicates.remove(index);
        #[expect(
            clippy::disallowed_methods,
            reason = "the one-point rule over an element variable and a defined (ceil-free) value: the binding states the value's definedness already, so no obligation is lost"
        )]
        let substituted =
            substitute_predicates(&predicates, &Substitution::from([(variable, value)]));
        predicates = substituted;
    }
}

/// The free variables of `predicate`, each once, in order of first occurrence: its terms in the
/// order [`Predicate::visit_terms`] visits them, each in preorder ([`immediate_children`]). An
/// occurrence that a quantifier of `predicate` binds is not free. Like
/// [`Predicate::free_variables`], it bumps `Counter::SimplifyPredicateNodesVisited` once per
/// predicate node it reads.
pub(crate) fn free_variables_by_first_occurrence(predicate: &Predicate) -> Vec<Variable> {
    fn term(term: &Term, bound: &[Variable], found: &mut Vec<Variable>) {
        let mut pending = vec![term];
        // Invariant: `found` holds the free variables of the subterms visited so far, in order
        // of first occurrence; `pending` the unvisited subterms that hold a variable, the next
        // on top.
        while let Some(node) = pending.pop() {
            if node.attributes().variables.is_empty() {
                continue;
            }
            if let TermKind::Variable(variable) = node.kind() {
                if !bound.contains(variable) && !found.contains(variable) {
                    found.push(variable.clone());
                }
                continue;
            }
            pending.extend(immediate_children(node.kind()).into_iter().rev());
        }
    }
    fn walk(predicate: &Predicate, bound: &mut Vec<Variable>, found: &mut Vec<Variable>) {
        measure::bump(Counter::SimplifyPredicateNodesVisited);
        match predicate {
            Predicate::True | Predicate::False => {}
            Predicate::Term(inner)
            | Predicate::Ceil(inner)
            | Predicate::Defined(inner)
            | Predicate::Floor(inner) => term(inner, bound, found),
            Predicate::Equals(left, right) | Predicate::In(left, right) => {
                term(left, bound, found);
                term(right, bound, found);
            }
            Predicate::Absent(absence) => {
                term(absence.key(), bound, found);
                term(absence.rest(), bound, found);
            }
            Predicate::Not(inner) => walk(inner, bound, found),
            Predicate::And(inner) | Predicate::Or(inner) => {
                for predicate in inner.iter() {
                    walk(predicate, bound, found);
                }
            }
            Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
                walk(left, bound, found);
                walk(right, bound, found);
            }
            Predicate::Exists(variable, inner) | Predicate::Forall(variable, inner) => {
                bound.push(variable.clone());
                walk(inner, bound, found);
                bound.pop();
            }
        }
    }
    let mut found = Vec::new();
    walk(predicate, &mut Vec::new(), &mut found);
    found
}

/// `predicate` with each bound variable renamed to a name given by its binder's position (the
/// binders numbered in preorder), and its free variables as they are: two predicates that differ
/// only in the names of bound variables have the same key.
pub(crate) fn alpha_normal(predicate: &Predicate) -> Predicate {
    alpha_normalize(predicate, &mut 0)
}

pub(crate) fn conjunctively_contains_alpha_equivalent(
    predicates: &[Predicate],
    target: &Predicate,
) -> bool {
    predicates.iter().any(|predicate| {
        alpha_equivalent(predicate, target)
            || matches!(predicate, Predicate::And(inner) if conjunctively_contains_alpha_equivalent(inner, target))
    })
}

fn alpha_equivalent(left: &Predicate, right: &Predicate) -> bool {
    let mut left_index = 0;
    let mut right_index = 0;
    alpha_normalize(left, &mut left_index) == alpha_normalize(right, &mut right_index)
}

fn alpha_normalize(predicate: &Predicate, next: &mut usize) -> Predicate {
    match predicate {
        Predicate::Exists(variable, inner) | Predicate::Forall(variable, inner) => {
            // NUL cannot occur in parsed KORE identifiers, so these canonical names cannot capture
            // a free source variable.
            let normalized = variable.with_name(format!("\0bound{next}"));
            *next += 1;
            let substitution = [(variable.clone(), Term::variable(normalized.clone()))]
                .into_iter()
                .collect();
            let inner = substitute_predicate(inner, &substitution);
            let inner = Arc::new(alpha_normalize(&inner, next));
            if matches!(predicate, Predicate::Exists(..)) {
                Predicate::Exists(normalized, inner)
            } else {
                Predicate::Forall(normalized, inner)
            }
        }
        Predicate::Not(inner) => Predicate::Not(Arc::new(alpha_normalize(inner, next))),
        Predicate::And(predicates) => Predicate::And(
            predicates
                .iter()
                .map(|predicate| alpha_normalize(predicate, next))
                .collect(),
        ),
        Predicate::Or(predicates) => Predicate::Or(
            predicates
                .iter()
                .map(|predicate| alpha_normalize(predicate, next))
                .collect(),
        ),
        Predicate::Implies(left, right) => Predicate::Implies(
            Arc::new(alpha_normalize(left, next)),
            Arc::new(alpha_normalize(right, next)),
        ),
        Predicate::Iff(left, right) => Predicate::Iff(
            Arc::new(alpha_normalize(left, next)),
            Arc::new(alpha_normalize(right, next)),
        ),
        predicate => predicate.clone(),
    }
}

/// The length below which [`extend_unique`] looks for a duplicate by scanning the list rather
/// than through a hash index. Both find a duplicate exactly when some held predicate equals the
/// added one, so the result is the same; the scan builds nothing, and on the lists a rewrite
/// step carries (a few predicates) it compares fewer terms than hashing all of them does.
const EXTEND_UNIQUE_SCAN: usize = 16;

pub(super) fn extend_unique(
    predicates: &mut Vec<Predicate>,
    added: impl IntoIterator<Item = Predicate>,
) {
    let mut added = added.into_iter();
    while predicates.len() < EXTEND_UNIQUE_SCAN {
        let Some(predicate) = added.next() else {
            return;
        };
        if !predicates.contains(&predicate) {
            predicates.push(predicate);
        }
    }
    extend_unique_indexed(predicates, added);
}

fn extend_unique_indexed(predicates: &mut Vec<Predicate>, added: impl Iterator<Item = Predicate>) {
    let hash = |predicate: &Predicate| {
        let mut hasher = FxHasher::default();
        predicate.hash(&mut hasher);
        hasher.finish()
    };
    let mut positions = FxHashMap::<u64, Vec<usize>>::default();
    for (position, predicate) in predicates.iter().enumerate() {
        positions.entry(hash(predicate)).or_default().push(position);
    }
    for predicate in added {
        let predicate_hash = hash(&predicate);
        let duplicate = positions.get(&predicate_hash).is_some_and(|candidates| {
            candidates
                .iter()
                .any(|&index| predicates[index] == predicate)
        });
        if !duplicate {
            let position = predicates.len();
            predicates.push(predicate);
            positions.entry(predicate_hash).or_default().push(position);
        }
    }
}

/// Checks the equation-only `concrete` and `symbolic` application attributes.
/// Rewrite rules never call this: K defines `concrete` and `symbolic` as conditions on the
/// application of equations (K user manual, "`concrete` and `symbolic` attributes").
pub(crate) fn check_concreteness(
    rule: &RewriteRule,
    substitution: &Substitution,
) -> Option<Variable> {
    let constrained = match &rule.attributes.concreteness {
        Concreteness::Unconstrained => return None,
        Concreteness::All(kind) => rule
            .lhs
            .attributes()
            .variables
            .iter()
            .cloned()
            .map(|variable| (variable, *kind))
            .collect::<Vec<_>>(),
        Concreteness::Some(constrained) => constrained
            .iter()
            .filter_map(|((name, sort), kind)| {
                rule.lhs
                    .attributes()
                    .variables
                    .iter()
                    .find(|variable| {
                        matches!(
                            split_marker(
                                &variable.name,
                                &[VariableProvenance::Rule, VariableProvenance::Equation],
                            ),
                            (Some(_), rest) if rest == name.as_ref()
                        ) && variable.sort == *sort
                    })
                    .cloned()
                    .map(|variable| (variable, *kind))
            })
            .collect(),
    };
    constrained.into_iter().find_map(|(variable, kind)| {
        let Some(term) = substitution.get(&variable) else {
            return Some(variable);
        };
        // `concrete` and `symbolic` condition an equation on how the bound term is written,
        // not on the value it denotes: the shape.
        let concrete = term.attributes().constructor_shape();
        let satisfied = match kind {
            ConstraintKind::Concrete => concrete,
            ConstraintKind::Symbolic => !concrete,
        };
        (!satisfied).then_some(variable)
    })
}

/// The names a rewrite step mints apart from: those of a state's free variables, and of the
/// variables of the terms a rule's match bound, looked up rather than copied.
///
/// The state's term holds the configuration's variables, as many as the configuration has, and
/// a match may bind a variable to a large part of it; a copy of their names at each step that
/// mints would cost a step `O(V)` for `V` of them. Their sets are kept as they are and each
/// candidate name is looked up in them (`Variables::holds_name`, `O(g log V)` for `g` kinds and
/// sorts); the names of the path condition's free variables, and those minted, are held as a set.
/// A name is held exactly when it is in the set [`pattern_variable_names`] gives, extended by the
/// bound terms' variables' names, so a mint takes the same names as from that set.
pub(super) struct StateNames<'a> {
    sets: Vec<&'a crate::term::Variables>,
    names: BTreeSet<crate::term::Name>,
}

impl<'a> StateNames<'a> {
    /// The names of `pattern`'s free variables.
    pub(super) fn of(pattern: &'a Pattern) -> Self {
        Self {
            sets: vec![&pattern.term.attributes().variables],
            names: pattern
                .constraints
                .iter()
                .flat_map(Predicate::free_variables)
                .map(|variable| variable.name)
                .collect(),
        }
    }

    /// These names and those of `term`'s variables.
    pub(super) fn with_variables_of(mut self, term: &'a Term) -> Self {
        let variables = &term.attributes().variables;
        if !variables.is_empty() {
            self.sets.push(variables);
        }
        self
    }
}

impl crate::fresh::NamesToAvoid for StateNames<'_> {
    fn take(&mut self, name: &str) -> bool {
        !self.sets.iter().any(|variables| variables.holds_name(name))
            && self.names.insert(name.into())
    }
}

pub(super) fn pattern_variable_names(pattern: &Pattern) -> BTreeSet<crate::term::Name> {
    pattern_free_variables(pattern)
        .into_iter()
        .map(|variable| variable.name)
        .collect()
}

pub(super) fn pattern_free_variables(pattern: &Pattern) -> BTreeSet<Variable> {
    pattern
        .term
        .attributes()
        .variables
        .iter()
        .cloned()
        .chain(
            pattern
                .constraints
                .iter()
                .flat_map(Predicate::free_variables),
        )
        .collect()
}

/// Apply a saturated substitution throughout a predicate collection.
///
/// This module holds the crate's one implementation of substitution into a predicate; outside
/// it, this function is the only way to reach it, and the workspace `clippy.toml` lists it in
/// `disallowed-methods` so that a condition is instantiated through `crate::condition`.
pub fn substitute_predicates(
    predicates: &[Predicate],
    substitution: &Substitution,
) -> Vec<Predicate> {
    predicates
        .iter()
        .map(|predicate| substitute_predicate(predicate, substitution))
        .collect()
}

#[deny(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]
fn substitute_predicate(predicate: &Predicate, substitution: &Substitution) -> Predicate {
    match predicate {
        Predicate::True => Predicate::True,
        Predicate::False => Predicate::False,
        Predicate::Term(term) => Predicate::Term(substitute(term, substitution)),
        Predicate::Equals(left, right) => Predicate::Equals(
            substitute(left, substitution),
            substitute(right, substitution),
        ),
        Predicate::Ceil(term) => Predicate::Ceil(substitute(term, substitution)),
        Predicate::Defined(term) => Predicate::Defined(substitute(term, substitution)),
        Predicate::Floor(term) => Predicate::Floor(substitute(term, substitution)),
        Predicate::In(left, right) => Predicate::In(
            substitute(left, substitution),
            substitute(right, substitution),
        ),
        Predicate::Absent(absence) => absence.map_terms(|term| substitute(term, substitution)),
        Predicate::Not(inner) => {
            Predicate::Not(Arc::new(substitute_predicate(inner, substitution)))
        }
        Predicate::And(inner) => Predicate::And({
            #[expect(clippy::disallowed_methods, reason = "the function's own recursion")]
            substitute_predicates(inner, substitution).into()
        }),
        Predicate::Or(inner) => Predicate::Or({
            #[expect(clippy::disallowed_methods, reason = "the function's own recursion")]
            substitute_predicates(inner, substitution).into()
        }),
        Predicate::Implies(left, right) => Predicate::Implies(
            Arc::new(substitute_predicate(left, substitution)),
            Arc::new(substitute_predicate(right, substitution)),
        ),
        Predicate::Iff(left, right) => Predicate::Iff(
            Arc::new(substitute_predicate(left, substitution)),
            Arc::new(substitute_predicate(right, substitution)),
        ),
        Predicate::Exists(variable, inner) => {
            let (variable, inner) = substitute_under_binder(variable, inner, substitution);
            Predicate::Exists(variable, Arc::new(inner))
        }
        Predicate::Forall(variable, inner) => {
            let (variable, inner) = substitute_under_binder(variable, inner, substitution);
            Predicate::Forall(variable, Arc::new(inner))
        }
    }
}

/// The binder and body of a quantifier after substituting `substitution` into it, avoiding
/// capture.
///
/// The binder shadows its variable, so the substitution is applied without it. A value that
/// mentions the bound variable, substituted for a variable free in the body, would otherwise
/// be captured: the substituted variable would denote the bound one instead of the free one.
/// The binder is then renamed first, at every occurrence it binds, to a
/// `{name}!binder{counter}` name of no variable of the body, of the substitution or of the
/// binder itself, so the renaming captures nothing either. Otherwise the binder keeps its name.
fn substitute_under_binder(
    variable: &Variable,
    inner: &Predicate,
    substitution: &Substitution,
) -> (Variable, Predicate) {
    let substitution = without_variable(substitution, variable);
    let captures = substitution.iter().any(|(key, value)| {
        value.attributes().variables.contains(variable) && mentions_free(inner, key)
    });
    if !captures {
        return (variable.clone(), substitute_predicate(inner, &substitution));
    }
    let mut variables = BTreeSet::from([variable.clone()]);
    collect_all_variables(std::slice::from_ref(inner), &mut variables);
    for (key, value) in &substitution {
        variables.insert(key.clone());
        variables.extend(value.attributes().variables.iter().cloned());
    }
    let mut avoid = variables
        .into_iter()
        .map(|variable| variable.name)
        .collect::<BTreeSet<_>>();
    let fresh = variable.with_name(fresh_name(
        &variable.name,
        FreshMarker::Binder,
        &mut 0,
        &mut avoid,
    ));
    let renamed = substitute_predicate(
        inner,
        &Substitution::from([(variable.clone(), Term::variable(fresh.clone()))]),
    );
    (fresh, substitute_predicate(&renamed, &substitution))
}

fn without_variable(substitution: &Substitution, variable: &Variable) -> Substitution {
    let mut substitution = substitution.clone();
    substitution.remove(variable);
    substitution
}

pub(crate) fn predicates_truth(predicates: &[Predicate]) -> Truth {
    predicates.iter().fold(Truth::True, |result, predicate| {
        and_truth(result, predicate_truth(predicate))
    })
}

/// What a solver query says of whether constraints have an instance, where a step would keep a
/// branch, a successor or an undefined part unless they are refuted ([`solver_refutation`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Refutation {
    /// The constraints have no instance: their constants are false, or the solver answered
    /// `Unsat`.
    Refuted,
    /// The constraints have an instance: their constants are true, or the solver answered `Sat`.
    NotRefuted,
    /// Whether the constraints have an instance was not decided, for the reason the payload
    /// names ([`UndecidedCause`]). Keeping the branch would give an answer its instances may not
    /// have, and dropping it would lose one they may have: the caller ends undecided instead.
    Undecided(UndecidedCause),
}

impl Refutation {
    /// Whether the constraints are refuted.
    pub(crate) fn refuted(&self) -> bool {
        *self == Self::Refuted
    }
}

/// Why a query left undecided whether constraints have an instance ([`Refutation::Undecided`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum UndecidedCause {
    /// The query was not posed because its translation took no reading of the point, a hookless
    /// literal (kk:t440-hookless-token-dv, sentence (b): a literal is one SMT value only where it
    /// denotes at most one element), in work that withholds the point or in a strict run that
    /// stops at it. The readings with (b) may refute the constraints, so the caller ends
    /// undecided at the point. Likewise a strict query the solver left `Unknown` where its
    /// translation stopped at a constructor term's value count (`constructor-term-value-count`,
    /// a8's T400-SMT (7)). Work that stopped at several points together is undecided at their
    /// set.
    Point(crate::open_point::OpenPoints),
    /// The solver did not decide the query: it answered `Unknown` within its own bounds (a
    /// per-query timeout or resource limit among them), there is no solver, or it refused the
    /// query (an untranslatable predicate, a fault, a rejected script). The payload is that
    /// answer as the [`crate::smt::SmtError`] that names it, and the caller ends undecided with
    /// it.
    Solver(crate::smt::SmtError),
}

impl UndecidedCause {
    /// The reason a step of `rule_id` ends undecided for this cause: at the point
    /// ([`IndeterminateReason::OpenPoint`]) or with the solver's answer
    /// ([`IndeterminateReason::Smt`]).
    pub(crate) fn reason(self, rule_id: String) -> super::IndeterminateReason {
        match self {
            Self::Point(points) => super::IndeterminateReason::OpenPoint {
                rule_id,
                points,
                at: super::OpenPointAt::Step,
            },
            Self::Solver(error) => super::IndeterminateReason::Smt { rule_id, error },
        }
    }
}

/// The point a satisfiability query that gave `answer` is undecided at, where the run's scope
/// stopped at one during it (since `stops`): a strict query whose translation left a
/// constructor term's value count unread (`constructor-term-value-count`,
/// kk:t400-ctor-functional) answers `Unknown`, and a reading of the count may decide it (a8's
/// T400-SMT (7)), so a consumer that acts on "not refuted" is undecided at the point, not by
/// the solver, and names it instead of a bare `Unknown`. Any point the query's work stopped at
/// is named so, not only that one: the query's answer may rest on each, and the points named
/// are the last stop the scope recorded (`open_point::stopped_since`): one point, or several
/// together. `None` where the query decided, or stopped at no point.
pub(crate) fn undecided_at_point(
    stops: &crate::open_point::StopMark,
    answer: &Result<crate::smt::Satisfiability, crate::smt::SmtError>,
) -> Option<crate::open_point::OpenPoints> {
    use crate::smt::Satisfiability;
    if matches!(answer, Ok(Satisfiability::Sat | Satisfiability::Unsat)) {
        return None;
    }
    crate::open_point::stopped_since(stops)
}

/// Whether `constraints` have an instance ([`Refutation`]): decided by their constants where
/// those decide them, otherwise by asking `solver`. A stop of the query is returned. A query the
/// solver left undecided after its translation took no reading of a hookless literal is
/// undecided at that point ([`UndecidedCause::Point`]), as is one whose work stopped at a point
/// ([`undecided_at_point`]); any other with the solver's answer.
pub(crate) fn solver_refutation(
    solver: &dyn crate::smt::SmtSolver,
    constraints: &[Predicate],
) -> crate::stop::Stoppable<Refutation> {
    use crate::smt::{Satisfiability, SmtError};
    Ok(match predicates_truth(constraints) {
        Truth::False => Refutation::Refuted,
        Truth::True => Refutation::NotRefuted,
        Truth::Unknown => {
            let unread = crate::hookless::unread_mark();
            let stops = crate::open_point::stops();
            let answer = solver.is_sat(constraints, &Substitution::new())?;
            let point = undecided_at_point(&stops, &answer);
            let error = match answer {
                Ok(Satisfiability::Unsat) => return Ok(Refutation::Refuted),
                Ok(Satisfiability::Sat) => return Ok(Refutation::NotRefuted),
                Ok(Satisfiability::Unknown(reason)) => SmtError::Unknown(reason),
                Err(error) => error,
            };
            Refutation::Undecided(if crate::hookless::unread_since(unread) {
                UndecidedCause::Point(crate::open_point::OpenPoint::HOOKLESS_TOKEN_LITERAL.into())
            } else {
                point.map_or(UndecidedCause::Solver(error), UndecidedCause::Point)
            })
        }
    })
}

/// Detect a constructor exclusion that contradicts an internalized finite no-junk axiom.
///
/// Precondition: every term an exclusion `\not(s = c)` is about is defined wherever
/// `predicates` hold. The no-junk axiom covers the elements of a sort, and an undefined `s` is
/// none of them: `\not(s = c)` holds there for every constructor `c`, so exclusions of every
/// constructor over a partial `s` (`f(X)` with `f` partial) are satisfiable exactly where `s` is
/// undefined. The internal callers meet it by applying this to a remainder or path constraints
/// conjoined to a pattern whose term holds `s` (where `s` is defined on every instance), or to
/// exclusions whose normalization states `\ceil(s)` beside them; a caller with predicates of
/// another origin must state the definedness of each such `s` first.
pub(crate) fn violates_finite_constructor_domain(
    definition: &BackendDefinition,
    predicates: &[Predicate],
) -> bool {
    let mut exclusions = BTreeMap::<Term, BTreeSet<ConstructorHead>>::new();
    for predicate in predicates {
        collect_constructor_exclusions(definition, predicate, &mut exclusions);
    }
    exclusions.into_iter().any(|(subject, excluded)| {
        definition
            .finite_constructor_heads(&subject.sort())
            .is_some_and(|constructors| constructors.is_covered_by(&excluded))
    })
}

fn collect_constructor_exclusions(
    definition: &BackendDefinition,
    predicate: &Predicate,
    exclusions: &mut BTreeMap<Term, BTreeSet<ConstructorHead>>,
) {
    if let Predicate::And(predicates) = predicate {
        for predicate in predicates.iter() {
            collect_constructor_exclusions(definition, predicate, exclusions);
        }
        return;
    }
    let Predicate::Not(inner) = predicate else {
        return;
    };
    let mut inner = inner.as_ref();
    let mut binders = BTreeSet::new();
    // Invariant: `binders` holds every `Exists` above `inner`; on exit `inner` is not an `Exists`.
    while let Predicate::Exists(variable, body) = inner {
        binders.insert(variable.clone());
        inner = body;
    }
    let Predicate::Equals(left, right) = inner else {
        return;
    };
    let pair = [(left, right), (right, left)]
        .into_iter()
        .find_map(|(subject, constructor)| {
            let head = constructor_head(constructor)?;
            definition
                .finite_constructor_heads(&subject.sort())
                .is_some_and(|constructors| constructors.contains(&head))
                .then_some((subject, constructor, head))
        });
    let Some((subject, constructor, head)) = pair else {
        return;
    };
    // The functional-pattern test, which may ask a constructor's count, comes last: the
    // reading-free tests decline first, and a decline records nothing (ruling a8, which sites
    // ask t400 (3)).
    if !subject.attributes().variables.is_disjoint(&binders)
        || !constructor_pattern_covers_head(constructor, &binders)
        || !is_functional_pattern(subject)
    {
        return;
    }
    exclusions.entry(subject.clone()).or_default().insert(head);
}

/// Whether the pattern denotes every value with its constructor head, rather than one
/// instantiated constructor value.
fn constructor_pattern_covers_head(constructor: &Term, binders: &BTreeSet<Variable>) -> bool {
    let arguments = match constructor.kind() {
        TermKind::Application { arguments, .. } => arguments.as_slice(),
        TermKind::Injection { term, .. } => std::slice::from_ref(term),
        _ => return false,
    };
    if arguments.len() != binders.len() {
        return false;
    }
    let argument_variables = arguments
        .iter()
        .map(|argument| match argument.kind() {
            TermKind::Variable(variable) => Some(variable.clone()),
            _ => None,
        })
        .collect::<Option<BTreeSet<_>>>();
    argument_variables
        .is_some_and(|variables| variables.len() == arguments.len() && variables == *binders)
}

/// The truth of `predicate` read from its top node alone: a constant is itself, an atom is
/// decided by the atom rules of [`predicate_truth`], and a connective or quantifier is
/// `Unknown`, whatever its operands.
///
/// For a predicate whose sub-predicates are all fixed points of
/// `simplify::normalize_predicate` this equals [`predicate_truth`]: such a predicate holds no
/// constant below its top, so every connective of it combines `Unknown`s.
pub(crate) fn predicate_root_truth(predicate: &Predicate) -> Truth {
    match predicate {
        Predicate::Not(_)
        | Predicate::And(_)
        | Predicate::Or(_)
        | Predicate::Implies(..)
        | Predicate::Iff(..)
        | Predicate::Exists(..)
        | Predicate::Forall(..) => {
            measure::bump(Counter::SimplifyPredicateNodesVisited);
            Truth::Unknown
        }
        atom => predicate_truth(atom),
    }
}

pub(crate) fn predicate_truth(predicate: &Predicate) -> Truth {
    measure::bump(Counter::SimplifyPredicateNodesVisited);
    match predicate {
        Predicate::True => Truth::True,
        Predicate::False => Truth::False,
        Predicate::Term(term) => bool_term_truth(term),
        Predicate::Equals(left, right) if left == right => Truth::True,
        // Two different constructor-like terms holding no hookless literal are different
        // values, except where they differ only through an overloaded production at uncovered
        // arguments, which its family's reading of kk:t407-overload-uncovered decides
        // (`Term::constructor_like_terms_separate`), or only through a free constructor's no
        // confusion that `constructor{}()` alone states, which kk:t396-ctor-attribute-alone's
        // `constructors-unless-equated` decides (asked there, as in the apartness search that
        // `structurally_distinct_after_normalization` runs). With a hookless literal they are apart only
        // under kk:t440-hookless-token-dv's sentence (a), which the apartness search reads where
        // no other pair separates them. A constructor-like term is defined (the `Ceil` arm
        // below); two other apart terms refute their equality only where one is defined
        // (`Term::structurally_distinct_after_normalization`): both are `\bottom` otherwise. Where
        // a side holds a set whose value rests on the reading `hook-carries`
        // (`TermAttributes::constructor_claimed`), its being defined, and so the two
        // different values, rest on that reading, asked once the texts separate: the shape
        // guards before it decide nothing of the value.
        Predicate::Equals(left, right)
            if (left.attributes().constructor_shape()
                && right.attributes().constructor_shape()
                && !left.holds_reading_pair_value()
                && !right.holds_reading_pair_value()
                && left.constructor_like_terms_separate(right)
                && left.attributes().constructor_claimed()
                && right.attributes().constructor_claimed())
                || left.structurally_distinct_after_normalization(right) =>
        {
            Truth::False
        }
        Predicate::Not(inner) => match predicate_truth(inner) {
            Truth::True => Truth::False,
            Truth::False => Truth::True,
            Truth::Unknown => Truth::Unknown,
        },
        Predicate::And(inner) => predicates_truth(inner),
        Predicate::Or(inner) => inner.iter().fold(Truth::False, |result, predicate| {
            or_truth(result, predicate_truth(predicate))
        }),
        Predicate::Implies(left, right) => or_truth(
            match predicate_truth(left) {
                Truth::True => Truth::False,
                Truth::False => Truth::True,
                Truth::Unknown => Truth::Unknown,
            },
            predicate_truth(right),
        ),
        Predicate::Iff(left, right) => match (predicate_truth(left), predicate_truth(right)) {
            (Truth::True, Truth::True) | (Truth::False, Truth::False) => Truth::True,
            (Truth::True, Truth::False) | (Truth::False, Truth::True) => Truth::False,
            _ => Truth::Unknown,
        },
        // A constructor-like term is defined, except where it holds a collection whose keys are
        // apart only under a reading (`head::ReadingPair`: hookless literals under sentence (a)
        // of kk:t440-hookless-token-dv, Float zero tokens under `written-sign`): such a term is
        // not `ceil_free`, and the definedness walk reads the point. Where it holds a set whose
        // value rests on the reading `hook-carries` of hook-at-declared-sort, its definedness
        // rests on that reading, asked as the definedness walk asks it
        // (`TermAttributes::constructor_claimed`): a default run takes and records it;
        // strict work and work that takes no reading leave the atom to the walk, which keeps
        // the set's one opaque `\ceil`. The shape guard before it decides nothing of the value.
        Predicate::Ceil(term) | Predicate::Defined(term)
            if term.attributes().constructor_shape()
                && (!term.holds_reading_pair_value() || term.attributes().ceil_free())
                && term.attributes().constructor_claimed() =>
        {
            Truth::True
        }
        Predicate::Equals(..)
        | Predicate::Ceil(_)
        | Predicate::Defined(_)
        | Predicate::Floor(_)
        | Predicate::In(..)
        | Predicate::Absent(_)
        | Predicate::Exists(..)
        | Predicate::Forall(..) => Truth::Unknown,
    }
}

/// The truth of [`Predicate::Term`] `term`, which states that `term` is the Boolean `true`.
///
/// Only a domain value that is a Boolean decides it: `true` holds and `false` does not. A
/// Boolean is a value of the sort hooked `BOOL.Bool` (kk:t405-hook-attribute D), and no
/// definition is at hand here, so the value's own mark stands in for the hook: a domain value
/// of a `SortBool` declared with domain values and no hook is a hookless literal
/// ([`Term::holds_hookless_literal`]), a text of a sort like any other, not a Boolean. Such a
/// term reaches here from the readings that take a term of any sort as a conjunct (the sides of
/// a simplification of a term-level conjunction, an unstated claim's sides,
/// `rule::internalize_predicate_reading`), where a term of `SortInt` is no Boolean either: the
/// predicate is left undecided, as at any other sort, rather than decided by the literal's
/// text, which would answer which of the sort's texts is the Boolean `false`, a reading of
/// kk:t440-hookless-token-dv that nothing states.
///
/// The mark is set only for the kind `Token`; a `SortBool` declared with another builtin's hook
/// or an unknown one would give values with no mark, which this would read by the sort's name,
/// so the load refuses such a definition
/// ([`DefinitionError::BuiltinNameWithOtherHook`](crate::definition::DefinitionError::BuiltinNameWithOtherHook)):
/// an unmarked value of `SortBool` is a Boolean.
fn bool_term_truth(term: &Term) -> Truth {
    match term.kind() {
        TermKind::DomainValue { sort, value }
            if sort.is_builtin(BuiltinSort::Bool) && !term.holds_hookless_literal() =>
        {
            if value == "true" {
                Truth::True
            } else if value == "false" {
                Truth::False
            } else {
                Truth::Unknown
            }
        }
        _ => Truth::Unknown,
    }
}

fn and_truth(left: Truth, right: Truth) -> Truth {
    match (left, right) {
        (Truth::False, _) | (_, Truth::False) => Truth::False,
        (Truth::True, Truth::True) => Truth::True,
        _ => Truth::Unknown,
    }
}

fn or_truth(left: Truth, right: Truth) -> Truth {
    match (left, right) {
        (Truth::True, _) | (_, Truth::True) => Truth::True,
        (Truth::False, Truth::False) => Truth::False,
        _ => Truth::Unknown,
    }
}

#[cfg(test)]
mod tests {
    use crate::term::Sort;

    use super::*;

    #[test]
    fn large_unique_extensions_preserve_first_occurrence_order() {
        let sort = Sort::simple("SortS");
        let mut predicates = (0..20)
            .map(|index| {
                Predicate::Equals(
                    Term::variable(Variable::new(format!("X{index}"), sort)),
                    Term::raw_domain_value(sort, index.to_string()),
                )
            })
            .collect::<Vec<_>>();
        let original = predicates.clone();

        extend_unique(
            &mut predicates,
            [original[19].clone(), Predicate::True, original[0].clone()],
        );

        assert_eq!(&predicates[..20], original);
        assert_eq!(predicates[20], Predicate::True);
    }

    /// A free constructor's application of sort `SortS`, with the no-confusion sentences a
    /// kompiled text writes (one way, and apart from each of `apart`) when `written`.
    fn constructor(name: &str, arguments: Vec<Term>, written: Option<&[&str]>) -> Term {
        let sort = Sort::simple("SortS");
        let mut symbol = crate::term::Symbol::constructor(name, vec![sort; arguments.len()], sort);
        if let Some(apart) = written {
            symbol.attributes =
                symbol
                    .attributes
                    .with_stated_facts(crate::term::StatedSymbolFacts::new(
                        true,
                        true,
                        apart
                            .iter()
                            .map(|name| crate::term::Name::from(*name))
                            .collect(),
                    ));
        }
        Term::application(std::sync::Arc::new(symbol), Vec::new(), arguments)
    }

    /// `\equals(l, r)` of two different constructor-like terms whose difference rests on a free
    /// constructor's no confusion with no written sentence, at a clash (`a` against `b`) or at
    /// a decomposition (`f(a)` against `f(b)`, `f` stated one way by no sentence), is `false`
    /// in every reading where no sentence equates the constructors (kk:t396-ctor-attribute-alone
    /// (4)): reading nothing, in every mode and outside a run. Where a written equation equates
    /// one of them with a variable of its sort, the readings of kk:t396 part, and the same
    /// pairs are `false` only under `constructors-unless-equated` (ruling a8): a default-mode
    /// run records it, a strict run stops there, and work no run answers with leaves the
    /// equality undecided. Over constructors whose written sentences state them apart and one
    /// way the pairs are `false` reading nothing, the equation or not.
    #[test]
    fn constructor_like_equality_reads_constructors_unless_equated_only_where_a_sentence_equates() {
        use crate::open_point::{
            CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ReadingMode, ReadingScope,
        };
        let a = || constructor("a", Vec::new(), None);
        let b = || constructor("b", Vec::new(), None);
        let reading_free = [
            (a(), b()),
            (
                constructor("f", vec![constructor("a", Vec::new(), Some(&["b"]))], None),
                constructor("f", vec![constructor("b", Vec::new(), Some(&["a"]))], None),
            ),
            (
                constructor("f", vec![a()], Some(&[])),
                constructor("f", vec![b()], Some(&[])),
            ),
        ];
        for (left, right) in reading_free {
            let equality = Predicate::Equals(left, right);
            assert_eq!(predicate_truth(&equality), Truth::False, "{equality:?}");
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let scope = ReadingScope::enter(mode);
                assert_eq!(predicate_truth(&equality), Truth::False, "{equality:?}");
                assert!(scope.readings().is_empty());
                assert_eq!(scope.opened(), None);
            }
        }
        // A free constructor a written equation `X = c(...)` equates with a variable of its sort.
        let equated = |name: &str, arguments: Vec<Term>| {
            let sort = Sort::simple("SortS");
            let mut symbol =
                crate::term::Symbol::constructor(name, vec![sort; arguments.len()], sort);
            symbol.attributes.equated_with_variable = true;
            Term::application(std::sync::Arc::new(symbol), Vec::new(), arguments)
        };
        let attribute_only = [
            (equated("a", Vec::new()), b()),
            (
                equated("f", vec![constructor("a", Vec::new(), Some(&["b"]))]),
                equated("f", vec![constructor("b", Vec::new(), Some(&["a"]))]),
            ),
        ];
        for (left, right) in attribute_only {
            let equality = Predicate::Equals(left.clone(), right.clone());
            assert_eq!(predicate_truth(&equality), Truth::Unknown, "{equality:?}");
            {
                let scope = ReadingScope::enter(ReadingMode::Strict);
                assert_ne!(predicate_truth(&equality), Truth::False, "{equality:?}");
                assert_eq!(
                    scope.opened(),
                    Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into())
                );
            }
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert_eq!(predicate_truth(&equality), Truth::False, "{equality:?}");
            assert_eq!(scope.readings(), [CONSTRUCTORS_UNLESS_EQUATED]);
        }
        let a = constructor("a", Vec::new(), Some(&["b"]));
        let b = constructor("b", Vec::new(), Some(&["a"]));
        let written = [
            (a.clone(), b.clone()),
            (
                constructor("f", vec![a], Some(&[])),
                constructor("f", vec![b], Some(&[])),
            ),
        ];
        for (left, right) in written {
            let equality = Predicate::Equals(left, right);
            assert_eq!(predicate_truth(&equality), Truth::False, "{equality:?}");
            let scope = ReadingScope::enter(ReadingMode::Strict);
            assert_eq!(predicate_truth(&equality), Truth::False, "{equality:?}");
            assert!(scope.readings().is_empty());
            assert_eq!(scope.opened(), None);
        }
    }
}
