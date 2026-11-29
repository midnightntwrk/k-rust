//! The normal form of a conditioned end, and the shape of one (SCHEMA.md section 2.3, "The
//! normal form of a conditioned end", k-rust-a8's ruling CONDNF of 2026-11-28).
//!
//! An end is a list of final patterns; it denotes the union of what they denote. Two ends are
//! compared by meaning through this form, never by string. The form is end normalisation only:
//! it is a separate entry point for comparing ends, and the definition canonicaliser
//! ([`super::canonical`]'s sentence steps) never takes it.
//!
//! Every law but C has two sides that denote one set at every valuation in every model of
//! matching logic over the signature, whatever the text's axioms. In a model under a valuation
//! `\and` is intersection, `\or` union and `\not` complement in its sort's carrier; a predicate
//! (`\ceil`, `\floor`, `\equals`, `\in`, `\top`, `\bottom`, and `\not`, `\and` and `\or` of
//! predicates) denotes the whole carrier or nothing; an application is its symbol's
//! interpretation extended to sets pointwise. C, the collection laws, is the one law the text
//! states, through its hook attributes ([`CollectionLaws`]). Each law is decided by the syntax
//! of the node and its children in normal form, with no search, so it may be applied at any
//! depth.
//!
//! Before anything else, every `\left-assoc` or `\right-assoc` application of one operand is
//! replaced by that operand, from the leaves up
//! ([`super::canonical::collapse_one_operand_notation`], the canonical form's step, unchanged;
//! kk:t691-assoc-chain (1)(e)). The notation stands for the fold of a chain of binary
//! applications of its head over its operands, and the fold of one operand is that operand, of
//! its own sort, whatever the head: both sides denote one set at every valuation in every model.
//! It is taken first because the operand it exposes is what the other laws read: a nest of a
//! concatenation (C), an `\and` under an `\and` (A1), a `\not` under a `\not` (N1), two equal
//! sides of an `\equals` (E1), or an `\or` final the list splits. A form with two or more
//! operands is kept, and so is one with none, which is no pattern (kk:t691-assoc-chain (1)(f)):
//! validity refuses it, and the form does not repair it.
//!
//! [`normalize_end_pattern`] is then one bottom-up pass; at each node, after its children are in
//! normal form, it applies, in this order:
//!
//! 1. C: a maximal nest of a LIST, SET or MAP concatenation is flattened, its units dropped, its
//!    operands ordered for SET and MAP, and it is rebuilt right-nested
//!    ([`super::canonical::order_collections`]'s form, unchanged). No collection operand is
//!    ever merged or dropped for another: no concatenation is idempotent
//!    (kk:t35-set-concat-overlap).
//! 2. A1: an operand of `\and{S}` that is `\and{S}` is replaced by its operands, and so for
//!    `\or{S}`; at its own sort only.
//! 3. N1: `\not{S}(\not{S}(P))` is `P`, `\not{S}(\top{S}())` is `\bottom{S}()` and
//!    `\not{S}(\bottom{S}())` is `\top{S}()`. E1: the two sides of `\equals` are ordered (as in
//!    A4), and `\equals{S1, S2}(t, t)` is `\top{S2}()`.
//! 4. A2: `\top{S}()` operands of `\and{S}` and `\bottom{S}()` operands of `\or{S}` are dropped.
//!    A3: `\and{S}` with a `\bottom{S}()` operand is `\bottom{S}()`, `\or{S}` with a `\top{S}()`
//!    operand is `\top{S}()`.
//! 5. Absorption: an operand `\ceil{S', S}(t)` of `\and{S}` is dropped where `t` is a term
//!    operand of that `\and`, or an argument reached from one through applications alone. Where
//!    `t` denotes nothing the term operand does too (applications are strict, pointwise), and
//!    where `t` denotes something the `\ceil` is the whole carrier. The applications are those
//!    written out: `t` is a term with no `\left-assoc` or `\right-assoc` in it, and the path to it
//!    crosses none (a8, 2026-11-28: the notation is left out of absorption). A one-operand form
//!    is already its operand by then, so the notation left is one of two or more operands (or
//!    none).
//! 6. A4: the operands of `\and` and `\or` are ordered by [`Pattern`]'s total order (the order of
//!    SCHEMA.md 2.3's "The normal form of a library collection", items 1 to 5) of each operand's
//!    normal form with its variables renamed by first occurrence; operands with one key keep
//!    their written order.
//! 7. A5: an operand of `\and` or `\or` equal, exactly and with its variable names, to an earlier
//!    one is dropped.
//! 8. A6: `\and{S}` with no operand is `\top{S}()`, with one is that operand; `\or{S}` with none
//!    is `\bottom{S}()`, with one is that operand.
//!
//! At an `\exists` node, after its body is in normal form, its run of adjacent `\exists` binders
//! is ordered ([`super::canonical::normalize_commuting_exists`], the canonical form's step,
//! unchanged): adjacent existential binders commute. It is taken inside the pass, so that the A4
//! key of an operand that holds such a run reads the run in its final order.
//!
//! A law fires only where the sorts its own nodes write are one (the connective's and its
//! operand's `\top`, `\bottom`, `\and`, `\or` or `\not`, a `\ceil`'s result sort and its
//! `\and`'s), and the form changes no sort parameter. It reads no signature, so it does not
//! check the sorts of what a law drops: absorption drops `\ceil{W, S}(t)` whatever `W` is, E1
//! makes `\equals{W, S}(t, t)` `\top{S}()`, and A3 drops every other operand. An end is
//! sort-checked as written (`validity::read_pattern`), before its normal form is taken.
//!
//! What stays out: no condition is distributed over an `\or`, there is no De Morgan law, no
//! fact of the text's theory is used (one-element facts, constructor apartness, a hooked
//! operation's values, a function's equations, Bool's carrier), and no satisfiability, validity
//! or implication is decided. `\ceil(t)` and `\equals(t, t)` stay apart, and `\not` of a term
//! stays as written.
//!
//! [`normalize_end`] reads the list after each final's own normal form: a final that is an `\or`
//! at the end's sort is split into its disjuncts, a final that is exactly `\bottom{S}()` is
//! dropped, each final's variables are renamed in order of first occurrence
//! ([`super::canonical::normalize_standalone_pattern`], the canonical form's alpha-normalisation
//! of a pattern read on its own, unchanged), finals one pattern are merged, and the list is put
//! in [`Pattern`]'s order, since its order does not count. The renaming comes after the laws:
//! taken before them, the names would follow the written order of operands that A4 then
//! reorders, and two spellings A4 identifies would keep apart names. Every law commutes with an
//! injective renaming of variables (each reads names only through equality and through the
//! renamed key of A4), so the renamed finals are still in normal form. A final read on its own
//! has its free variables renamed too, so `[P(X), P(Y)]` is one final: the list identifies two
//! finals that differ by a renaming of their variables. [`end_shape_violation`] then checks the shape of each final, and reports
//! the first that fails it; it never repairs one.
//!
//! A written end is in normal form up to the names of its variables (a8, 2026-11-28): a final
//! written with `X` need not say `VarAlpha0`. [`is_normal_end`] tests that: the end's normal
//! form is the written list with each final's variables renamed on its own
//! ([`super::canonical::normalize_standalone_pattern`], and no law), the list's order not
//! counted. A written `\or` or `\bottom` final at the end's sort, a final written twice, or a law
//! left unapplied (`\and(t, \top)`, or a one-operand `\left-assoc`) fails it. The renaming is per final, so a written end that
//! relies on a variable shared between two finals, or with the start, says something else in
//! normal form; the test does not see that, and such an end is written without one.

use super::ast::{Pattern, Sort, VariableKind};
use super::canonical::{
    CollectionLaws, collapse_one_operand_notation, flatten_connective, is_term, nest_symbol,
    normalize_commuting_exists, normalize_standalone_pattern, order_collection_nest,
    renamed_by_first_occurrence,
};
use crate::json_tree::Node;

/// The normal form of one pattern of an end (the module documentation's laws), under the
/// collection laws `laws` of the end's definition: each one-operand associative application
/// replaced by its operand ([`collapse_one_operand_notation`], kk:t691-assoc-chain (1)(e)), then
/// the bottom-up pass.
///
/// It is a fixed point of itself: `normalize_end_pattern(&normalize_end_pattern(p, laws), laws)`
/// is `normalize_end_pattern(p, laws)`.
#[must_use]
pub fn normalize_end_pattern(pattern: &Pattern, laws: &CollectionLaws) -> Pattern {
    let mut collapsed = pattern.clone();
    collapse_one_operand_notation(&mut collapsed);
    let mut normal = super::walk::rebuild(&collapsed, |node, mut children: Vec<Pattern>| {
        // C at each maximal nest: a child that is a concatenation is the root of its nest
        // unless this node applies the same concatenation, in which case its nest goes on here
        // and is ordered at its own root.
        let own = nest_symbol(node, laws);
        for child in &mut children {
            let root = nest_symbol(child, laws).is_some_and(|symbol| own != Some(symbol));
            if root {
                order_collection_nest(child, laws);
            }
        }
        let mut node = super::walk::clone_node(node, children);
        connective_laws(&mut node);
        node
    });
    order_collection_nest(&mut normal, laws);
    normal
}

/// The normal form of the end `finals` at the end's sort `sort`: each final's
/// [`normalize_end_pattern`], then the list stage. A final that is an `\or{sort}` is split into
/// its disjuncts; a final that is `\bottom{sort}()` is dropped; each final's variables are
/// renamed in order of first occurrence ([`normalize_standalone_pattern`]); finals one pattern
/// are one; and the list is in [`Pattern`]'s order. Each step keeps the union the list denotes:
/// `[\or(P1, P2)]` and `[P1, P2]` denote P1 ∪ P2, `[P, \bottom]` denotes P, `[P, P]` denotes P,
/// and a final read on its own denotes what it denotes under any injective renaming of its
/// variables.
///
/// Two ends agree by this form where their normal forms are equal lists. A written end is
/// tested to be in normal form up to the names of its variables by [`is_normal_end`], not by
/// equality with this list, whose finals hold the renaming's names (`VarAlpha0`, ...);
/// [`normalize_end_pattern`] keeps the written names.
#[must_use]
pub fn normalize_end(sort: &Sort, finals: &[Pattern], laws: &CollectionLaws) -> Vec<Pattern> {
    let mut list = Vec::new();
    for pattern in finals {
        let mut normal = normalize_end_pattern(pattern, laws);
        match &mut normal {
            Pattern::Or {
                sort: disjunction,
                arguments,
            } if disjunction == sort => list.append(arguments),
            _ => list.push(normal),
        }
    }
    list.retain(|pattern| !matches!(pattern, Pattern::Bottom { sort: bottom } if bottom == sort));
    for pattern in &mut list {
        normalize_standalone_pattern(pattern);
    }
    list.sort();
    list.dedup();
    list
}

/// Whether the written end `finals` at the end's sort `sort` is in normal form up to the names
/// of its variables: [`normalize_end`] of it is the written finals each renamed on its own
/// ([`normalize_standalone_pattern`] alone, no law), put in [`Pattern`]'s order. The written
/// order of the finals does not count; their number does, so a final written twice fails, as
/// does an `\or` or `\bottom` final at `sort` or a final a law rewrites.
#[must_use]
pub fn is_normal_end(sort: &Sort, finals: &[Pattern], laws: &CollectionLaws) -> bool {
    let mut renamed = finals.to_vec();
    for pattern in &mut renamed {
        normalize_standalone_pattern(pattern);
    }
    renamed.sort();
    renamed == normalize_end(sort, finals, laws)
}

/// The laws A1 to A6, N1 and E1 at `node`, whose children are in normal form, and the order of
/// a run of adjacent `\exists` binders.
fn connective_laws(node: &mut Pattern) {
    match node {
        Pattern::And { .. } | Pattern::Or { .. } => connective(node),
        Pattern::Exists { .. } => normalize_commuting_exists(node),
        Pattern::Not { sort, argument } => {
            let replacement = match argument.as_mut() {
                Pattern::Not {
                    sort: inner,
                    argument: twice,
                } if inner == sort => Some(take(twice)),
                Pattern::Top { sort: top } if top == sort => {
                    Some(Pattern::Bottom { sort: sort.clone() })
                }
                Pattern::Bottom { sort: bottom } if bottom == sort => {
                    Some(Pattern::Top { sort: sort.clone() })
                }
                _ => None,
            };
            if let Some(replacement) = replacement {
                *node = replacement;
            }
        }
        Pattern::Equals {
            result_sort,
            left,
            right,
            ..
        } => {
            if renamed_by_first_occurrence(right) < renamed_by_first_occurrence(left) {
                std::mem::swap(left, right);
            }
            if left == right {
                *node = Pattern::Top {
                    sort: result_sort.clone(),
                };
            }
        }
        _ => {}
    }
}

/// A1 to A6 at an `\and` or `\or` node, whose operands are in normal form.
fn connective(node: &mut Pattern) {
    let is_and = matches!(node, Pattern::And { .. });
    let (Pattern::And { sort, arguments } | Pattern::Or { sort, arguments }) = node else {
        return;
    };
    // A1.
    let mut operands = Vec::new();
    flatten_connective(is_and, sort, std::mem::take(arguments), &mut operands);
    // A3, then A2.
    let annihilates = |operand: &Pattern| match operand {
        Pattern::Bottom { sort: bottom } => is_and && bottom == sort,
        Pattern::Top { sort: top } => !is_and && top == sort,
        _ => false,
    };
    if operands.iter().any(annihilates) {
        *node = if is_and {
            Pattern::Bottom { sort: sort.clone() }
        } else {
            Pattern::Top { sort: sort.clone() }
        };
        return;
    }
    let unit = |operand: &Pattern| match operand {
        Pattern::Top { sort: top } => is_and && top == sort,
        Pattern::Bottom { sort: bottom } => !is_and && bottom == sort,
        _ => false,
    };
    operands.retain(|operand| !unit(operand));
    // Absorption.
    if is_and {
        let dropped: Vec<bool> = operands
            .iter()
            .map(|operand| absorbed(operand, sort, &operands))
            .collect();
        let mut dropped = dropped.into_iter();
        operands.retain(|_| !dropped.next().unwrap_or(false));
    }
    // A4: `sort_by` is stable, so operands with one key keep their written order.
    let mut keyed: Vec<(Pattern, Pattern)> = operands
        .into_iter()
        .map(|operand| (renamed_by_first_occurrence(&operand), operand))
        .collect();
    keyed.sort_by(|(left, _), (right, _)| left.cmp(right));
    // A5: an exact repeat has the key of the operand it repeats, so it is in that operand's run
    // of equal keys.
    let mut kept: Vec<(Pattern, Pattern)> = Vec::with_capacity(keyed.len());
    let mut run_start = 0;
    // Invariant: `kept` holds the operands visited, in order, less every exact repeat of an
    // earlier one; `kept[run_start..]` are those whose key is the last one visited.
    for (key, operand) in keyed {
        if kept.get(run_start).is_none_or(|(run, _)| *run != key) {
            run_start = kept.len();
        }
        if !kept[run_start..]
            .iter()
            .any(|(_, earlier)| *earlier == operand)
        {
            kept.push((key, operand));
        }
    }
    let mut operands: Vec<Pattern> = kept.into_iter().map(|(_, operand)| operand).collect();
    // A6.
    match operands.len() {
        0 => {
            *node = if is_and {
                Pattern::Top { sort: sort.clone() }
            } else {
                Pattern::Bottom { sort: sort.clone() }
            };
        }
        1 => *node = operands.pop().expect("one operand"),
        _ => *arguments = operands,
    }
}

/// Whether `operand` of an `\and{sort}` whose operands are `operands` is a `\ceil{S', sort}(t)`
/// that absorption drops: `t` is a term written with applications alone
/// ([`is_written_out_term`]), and it is a term operand of the `\and` (an operand that is a term),
/// or an argument reached from one through applications written out.
fn absorbed(operand: &Pattern, sort: &Sort, operands: &[Pattern]) -> bool {
    let Pattern::Ceil {
        result_sort,
        argument,
        ..
    } = operand
    else {
        return false;
    };
    result_sort == sort
        && is_written_out_term(argument)
        && operands
            .iter()
            .filter(|state| is_term(state))
            .any(|state| under_applications(state, argument))
}

/// Whether `pattern` is a term whose applications are all written out: built from applications,
/// domain values and element variables, with no `\left-assoc` or `\right-assoc` in it.
fn is_written_out_term(pattern: &Pattern) -> bool {
    let mut work = vec![pattern];
    // Invariant: every subpattern of `pattern` visited and not in `work` is an application, a
    // domain value or an element variable.
    while let Some(pattern) = work.pop() {
        match pattern {
            Pattern::Application { arguments, .. } => work.extend(arguments),
            Pattern::DomainValue { .. } => {}
            Pattern::Variable(variable) if variable.kind == VariableKind::Element => {}
            _ => return false,
        }
    }
    true
}

/// Whether `target` is `term` or an argument reached from it through applications written out
/// alone: no `\left-assoc` or `\right-assoc` is crossed.
fn under_applications(term: &Pattern, target: &Pattern) -> bool {
    let mut work = vec![term];
    // Invariant: every subpattern of `term` reached through written-out applications alone and
    // not visited is in `work` or under one in `work` through written-out applications alone.
    while let Some(pattern) = work.pop() {
        if pattern == target {
            return true;
        }
        if let Pattern::Application { arguments, .. } = pattern {
            work.extend(arguments);
        }
    }
    false
}

/// `pattern`'s value, leaving a placeholder in its place.
fn take(pattern: &mut Pattern) -> Pattern {
    std::mem::replace(pattern, Pattern::String(String::new().into()))
}

/// How one final of an end fails the shape SCHEMA.md 2.3 states ("The shape (checked)").
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShapeViolationKind {
    /// The final is `\bottom{S}()` at the end's sort, which the normal form drops.
    Bottom,
    /// The final is an `\or` at the end's sort, which the normal form splits into finals.
    Disjunction,
    /// The final is neither a term nor an `\and`.
    NotTermOrConjunction,
    /// The final is an `\and` at a sort that is not the end's.
    ConjunctionSort { found: Sort },
    /// The `\and` has no term operand.
    NoState,
    /// The `\and` has a second term operand, at `operand`, after the one at `first`.
    SeveralStates { first: usize, operand: usize },
    /// The operand is neither a term nor a condition (a predicate, or `\not{S}` of a term or of
    /// `\exists` binders over a term).
    NotCondition { operand: usize },
    /// The operand is a condition at a sort that is not its `\and`'s: a predicate with a
    /// connective or a result sort other than S, or a `\not`, or an `\exists` under it, at
    /// another sort.
    ConditionSort { operand: usize },
}

/// The first final of an end that fails the shape, with how it fails.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShapeViolation {
    /// The position of the final in the end, from 0.
    pub index: usize,
    pub kind: ShapeViolationKind,
}

/// The first final of `finals`, an end at the sort `sort`, that fails the shape of a final, or
/// `None` where every final has it.
///
/// A final has the shape where it is a term (an application of symbols to terms, an element
/// variable or a `\dv`), or `\and{sort}(...)` with exactly one term operand, the state, every other
/// operand being a condition: a predicate whose connectives and result sorts are `sort`, or
/// `\not{sort}(L)` where `L` is a term or `\exists{sort}` binders over a term (W1's spelling, the
/// left side of an untaken rule with its variables bound: a8's amendment of 2026-11-28). A
/// `\not` of a term is a condition only as the operand itself: inside a predicate's `\or` it is
/// none, so an `\or` of a predicate and `\not` of a term fails the shape. An operand is
/// classified by its kind, not its position. The
/// rule reads the final's own operands only: inside a condition an `\and` may have several term
/// operands. A final that is `\bottom{sort}()` or an `\or{sort}` fails it, since the normal form
/// would drop or split it.
///
/// Only sorts written as a connective's or a predicate's parameters are compared here. Whether a
/// term has the end's sort, and whether a pattern is well-sorted throughout, depends on the
/// signature, and is `validity::read_pattern`'s question.
#[must_use]
pub fn end_shape_violation(sort: &Sort, finals: &[Pattern]) -> Option<ShapeViolation> {
    finals.iter().enumerate().find_map(|(index, pattern)| {
        final_shape(sort, pattern).map(|kind| ShapeViolation { index, kind })
    })
}

/// How `pattern`, a final at `sort`, fails the shape, or `None`.
fn final_shape(sort: &Sort, pattern: &Pattern) -> Option<ShapeViolationKind> {
    if is_term(pattern) {
        return None;
    }
    let (conjunction, operands) = match pattern {
        Pattern::And { sort, arguments } => (sort, arguments),
        Pattern::Bottom { sort: bottom } if bottom == sort => {
            return Some(ShapeViolationKind::Bottom);
        }
        Pattern::Or { sort: or, .. } if or == sort => {
            return Some(ShapeViolationKind::Disjunction);
        }
        _ => return Some(ShapeViolationKind::NotTermOrConjunction),
    };
    if conjunction != sort {
        return Some(ShapeViolationKind::ConjunctionSort {
            found: conjunction.clone(),
        });
    }
    let mut state = None;
    for (operand, pattern) in operands.iter().enumerate() {
        if is_term(pattern) {
            if let Some(first) = state {
                return Some(ShapeViolationKind::SeveralStates { first, operand });
            }
            state = Some(operand);
            continue;
        }
        match condition(sort, pattern) {
            Condition::Sorted => {}
            Condition::OtherSort => return Some(ShapeViolationKind::ConditionSort { operand }),
            Condition::Not => return Some(ShapeViolationKind::NotCondition { operand }),
        }
    }
    state.is_none().then_some(ShapeViolationKind::NoState)
}

/// What [`condition`] finds of an operand.
enum Condition {
    /// A condition at the conjunction's sort.
    Sorted,
    /// A condition by its form, with a connective or a result sort other than the conjunction's.
    OtherSort,
    /// No condition.
    Not,
}

/// Whether `pattern`, an operand of `\and{sort}` that is no term, is a condition: `\not{sort}(L)`
/// where `L` is a term or `\exists{sort}` binders over a term, or a predicate whose connectives
/// and result sorts are `sort`.
fn condition(sort: &Sort, pattern: &Pattern) -> Condition {
    if let Pattern::Not {
        sort: not,
        argument,
    } = pattern
    {
        let mut sorted = not == sort;
        let mut body = argument.as_ref();
        while let Pattern::Exists {
            sort: exists,
            body: inner,
            ..
        } = body
        {
            sorted &= exists == sort;
            body = inner;
        }
        if is_term(body) {
            return if sorted {
                Condition::Sorted
            } else {
                Condition::OtherSort
            };
        }
    }
    let mut sorted = true;
    let mut work = vec![pattern];
    // Invariant: every subpattern visited and not in `work` is a predicate node (`\top`,
    // `\bottom`, `\ceil`, `\floor`, `\equals`, `\in`, or a `\not`, `\and` or `\or` whose operands
    // are in `work` or were visited), and `sorted` is whether each of their sorts so far is `sort`.
    while let Some(pattern) = work.pop() {
        let at = match pattern {
            Pattern::Top { sort } | Pattern::Bottom { sort } => sort,
            Pattern::Ceil { result_sort, .. }
            | Pattern::Floor { result_sort, .. }
            | Pattern::Equals { result_sort, .. }
            | Pattern::In { result_sort, .. } => result_sort,
            Pattern::Not { sort, argument } => {
                work.push(argument);
                sort
            }
            Pattern::And { sort, arguments } | Pattern::Or { sort, arguments } => {
                work.extend(arguments);
                sort
            }
            _ => return Condition::Not,
        };
        sorted &= at == sort;
    }
    if sorted {
        Condition::Sorted
    } else {
        Condition::OtherSort
    }
}

impl ShapeViolationKind {
    /// The kind's name, as [`shape_violation_node`] writes it.
    #[must_use]
    pub fn name(&self) -> &'static str {
        match self {
            Self::Bottom => "bottom",
            Self::Disjunction => "disjunction",
            Self::NotTermOrConjunction => "notTermOrConjunction",
            Self::ConjunctionSort { .. } => "conjunctionSort",
            Self::NoState => "noState",
            Self::SeveralStates { .. } => "severalStates",
            Self::NotCondition { .. } => "notCondition",
            Self::ConditionSort { .. } => "conditionSort",
        }
    }
}

impl std::fmt::Display for ShapeViolation {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let index = self.index;
        match &self.kind {
            ShapeViolationKind::Bottom => write!(
                formatter,
                "final {index} is \\bottom at the end's sort, which the normal form drops"
            ),
            ShapeViolationKind::Disjunction => write!(
                formatter,
                "final {index} is an \\or at the end's sort; its disjuncts are written as separate finals"
            ),
            ShapeViolationKind::NotTermOrConjunction => {
                write!(formatter, "final {index} is neither a term nor an \\and")
            }
            ShapeViolationKind::ConjunctionSort { .. } => write!(
                formatter,
                "final {index} is an \\and at a sort other than the end's"
            ),
            ShapeViolationKind::NoState => {
                write!(formatter, "final {index} is an \\and with no term operand")
            }
            ShapeViolationKind::SeveralStates { first, operand } => write!(
                formatter,
                "final {index} is an \\and with term operands {first} and {operand}; it holds exactly one"
            ),
            ShapeViolationKind::NotCondition { operand } => write!(
                formatter,
                "operand {operand} of final {index} is neither a term nor a condition (a predicate, or \\not of a term or of \\exists over a term)"
            ),
            ShapeViolationKind::ConditionSort { operand } => write!(
                formatter,
                "operand {operand} of final {index} is a condition at a sort other than its \\and's"
            ),
        }
    }
}

/// The JSON of a shape violation: `index` (the final's position, from 0), `kind`
/// ([`ShapeViolationKind::name`]), `operand` (the operand's position in the final's `\and`, from
/// 0, or `null`), `first` (for `severalStates`, the first term operand's position, else `null`),
/// `found` (for `conjunctionSort`, the `\and`'s sort as KORE JSON v1 writes a sort, else `null`),
/// and `message`.
#[must_use]
pub fn shape_violation_node(violation: &ShapeViolation) -> Node {
    let number = |value: usize| Node::Number(value.to_string());
    let (operand, first, found) = match &violation.kind {
        ShapeViolationKind::SeveralStates { first, operand } => {
            (Some(*operand), Some(*first), None)
        }
        ShapeViolationKind::NotCondition { operand }
        | ShapeViolationKind::ConditionSort { operand } => (Some(*operand), None, None),
        ShapeViolationKind::ConjunctionSort { found } => (None, None, Some(found)),
        ShapeViolationKind::Bottom
        | ShapeViolationKind::Disjunction
        | ShapeViolationKind::NotTermOrConjunction
        | ShapeViolationKind::NoState => (None, None, None),
    };
    Node::Object(vec![
        ("index".to_owned(), number(violation.index)),
        (
            "kind".to_owned(),
            Node::String(violation.kind.name().to_owned()),
        ),
        ("operand".to_owned(), operand.map_or(Node::Null, number)),
        ("first".to_owned(), first.map_or(Node::Null, number)),
        (
            "found".to_owned(),
            found.map_or(Node::Null, super::json::sort_node),
        ),
        ("message".to_owned(), Node::String(violation.to_string())),
    ])
}
