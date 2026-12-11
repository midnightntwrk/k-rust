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
//!    normal form with its variables renamed by first occurrence, except the free variables of
//!    the start, which are names and keep them; operands with one key keep their written order.
//!    So `\and(p(Y), p(Z))` and `\and(p(Z), p(Y))`, `Y` and `Z` start variables, are one form,
//!    while operands that differ only in the names of variables a binder around them binds
//!    keep their written order, whatever those names.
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
//! dropped, each final's bound variables are renamed ([`super::canonical::rename_bound_variables`]),
//! finals one pattern are merged, and the list is put in [`Pattern`]'s order, since its order
//! does not count. The renaming comes after the laws: taken before them, the names would follow
//! the written order of operands that A4 then reorders, and two spellings A4 identifies would
//! keep apart names. Every law commutes with an injective renaming of bound variables that gives
//! none a start variable's name (each reads names only through equality and through the keys of
//! A4, E1 and C, which keep only the start variables' names), so the renamed finals are still in
//! normal form. For the same reason each final's bound variables are renamed once before the
//! laws too, so that no binder bears a start variable's name and the keys read a kept name as a
//! start variable wherever it stands. [`end_shape_violation`] then checks the shape of each final, and reports the
//! first that fails it; it never repairs one.
//!
//! An end is the end of a start, and it is read at each valuation of the start's free variables
//! (SCHEMA.md 2.3, the finals row; a8's ruling of 2026-11-30): a free variable of the start is
//! one variable across all of the end's finals, fixed by the one valuation of the start, so
//! `[done ∧ Y = a, wrap(Y) ∧ ¬(Y = a)]` speaks of one `Y` in both finals. Renaming it in one
//! final and not in another, or renaming two of them apart, would change what the list denotes,
//! so every free variable keeps its name in every final, and `[P(X), P(Y)]` is two finals where
//! `X` and `Y` are two start variables. A variable bound in a final is local to it, and is
//! renamed in that final alone: one `VarAlpha<n>` per kind, name and sort, in order of first
//! binder, a number passed over where `VarAlpha<n>` is the name of a free variable of the start
//! (kore.k's `condAlpha`). A variable's identity is its kind, name and sort, so `Y:S` and `Y:T`
//! are two variables. A final with a free variable that is not the start's says something of a
//! name no valuation of the start fixes, so the end is refused ([`UnboundName`]); the check reads
//! each final as written, before the laws, since a law may drop the operand that holds the name.
//! Where the start is ground and every final closed, every variable is bound and the names are
//! those of the canonical form's renaming by first occurrence
//! ([`super::canonical::normalize_standalone_pattern`]).
//!
//! A written end is in normal form up to the names of its bound variables (a8, 2026-11-28): a
//! final written with `\exists X` need not say `VarAlpha0`. [`is_normal_end`] tests that: the
//! end's normal form is the written list with each final's bound variables renamed
//! ([`super::canonical::rename_bound_variables`], and no law), the list's order not counted. A
//! written `\or` or `\bottom` final at the end's sort, a final written twice, or a law left
//! unapplied (`\and(t, \top)`, or a one-operand `\left-assoc`) fails it.

use std::collections::BTreeSet;
use std::fmt;

use super::ast::{Pattern, Sort, Variable, VariableKind};
use super::canonical::{
    CollectionLaws, collapse_one_operand_notation, flatten_connective, is_term, nest_symbol,
    normalize_commuting_exists, order_collection_nest, rename_bound_variables,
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
///
/// `pattern`'s free variables are taken for its start's, and the order keys of A4, E1 and C keep
/// them by name ([`renamed_by_first_occurrence`]); [`normalize_end`] passes the start's own.
#[must_use]
pub fn normalize_end_pattern(pattern: &Pattern, laws: &CollectionLaws) -> Pattern {
    normalize_final(pattern, laws, &pattern.free_variables())
}

/// [`normalize_end_pattern`] of a final of a start whose free variables are `fixed`: the order
/// keys rename every variable but those of `fixed`, which are names.
fn normalize_final(
    pattern: &Pattern,
    laws: &CollectionLaws,
    fixed: &BTreeSet<Variable>,
) -> Pattern {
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
                order_collection_nest(child, laws, fixed);
            }
        }
        let mut node = super::walk::clone_node(node, children);
        connective_laws(&mut node, fixed);
        node
    });
    order_collection_nest(&mut normal, laws, fixed);
    normal
}

/// A final of an end with a free variable that is not a free variable of the end's start: an
/// unbound name, since an end is read at each valuation of its start's free variables and no
/// valuation of the start fixes this one (a8's ruling of 2026-11-30).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnboundName {
    /// The final's index in the end as written.
    pub index: usize,
    /// The free variable, with its kind and sort.
    pub variable: Variable,
}

impl fmt::Display for UnboundName {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "final {} has the free variable {}, which is no free variable of the start: an \
             unbound name (an end is read at each valuation of its start's free variables, so a \
             final's free variables are among the start's; a variable is its name and its sort)",
            self.index, self.variable
        )
    }
}

impl std::error::Error for UnboundName {}

/// The first free variable of the first final of `finals` that is not among `start`'s free
/// variables, else `start`'s free variables, which every final keeps.
fn start_variables(finals: &[Pattern], start: &Pattern) -> Result<BTreeSet<Variable>, UnboundName> {
    let free = start.free_variables();
    for (index, pattern) in finals.iter().enumerate() {
        if let Some(variable) = pattern
            .free_variables()
            .into_iter()
            .find(|variable| !free.contains(variable))
        {
            return Err(UnboundName { index, variable });
        }
    }
    Ok(free)
}

/// The names of `variables`, which a renaming of bound variables gives to none.
fn names(variables: &BTreeSet<Variable>) -> BTreeSet<String> {
    variables
        .iter()
        .map(|variable| variable.name.clone())
        .collect()
}

/// The normal form of the end `finals` of the start `start` at the end's sort `sort`: each
/// final's [`normalize_end_pattern`], then the list stage. A final that is an `\or{sort}` is
/// split into its disjuncts; a final that is `\bottom{sort}()` is dropped; each final's bound
/// variables are renamed ([`rename_bound_variables`]), its free variables, the start's, keeping
/// their names; finals one pattern are one; and the list is in [`Pattern`]'s order. Each step
/// keeps the union the list denotes at every valuation of the start's free variables:
/// `[\or(P1, P2)]` and `[P1, P2]` denote P1 ∪ P2, `[P, \bottom]` denotes P, `[P, P]` denotes P,
/// and a final denotes what it denotes under any injective renaming of its bound variables that
/// captures none of its free ones.
///
/// Two ends of one start agree by this form where their normal forms are equal lists. A written
/// end is tested to be in normal form up to the names of its bound variables by
/// [`is_normal_end`], not by equality with this list, whose binders hold the renaming's names
/// (`VarAlpha0`, ...); [`normalize_end_pattern`] keeps the written names.
///
/// # Errors
/// [`UnboundName`] where a written final has a free variable that is not one of `start`'s (each
/// variable its kind, name and sort, as matching logic binds them).
pub fn normalize_end(
    sort: &Sort,
    finals: &[Pattern],
    start: &Pattern,
    laws: &CollectionLaws,
) -> Result<Vec<Pattern>, UnboundName> {
    let fixed = start_variables(finals, start)?;
    let kept = names(&fixed);
    let mut list = Vec::new();
    for pattern in finals {
        // The order keys keep a variable by name where it is one of `fixed`; a binder of the
        // final written with a start variable's name would be kept so too, and its name is the
        // writer's choice. Renaming the bound variables first gives no binder such a name, so a
        // kept name is a free start variable's wherever it stands. The renaming is injective, so
        // the laws read the same patterns up to it; the names it gives are replaced below.
        let mut written = pattern.clone();
        rename_bound_variables(&mut written, &kept);
        let mut normal = normalize_final(&written, laws, &fixed);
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
        rename_bound_variables(pattern, &kept);
    }
    list.sort();
    list.dedup();
    Ok(list)
}

/// Whether the written end `finals` of the start `start` at the end's sort `sort` is in normal
/// form up to the names of its bound variables: [`normalize_end`] of it is the written finals
/// each with its bound variables renamed ([`rename_bound_variables`] alone, no law), put in
/// [`Pattern`]'s order. The written order of the finals does not count; their number does, so a
/// final written twice fails, as does an `\or` or `\bottom` final at `sort` or a final a law
/// rewrites.
///
/// # Errors
/// [`UnboundName`], as [`normalize_end`].
pub fn is_normal_end(
    sort: &Sort,
    finals: &[Pattern],
    start: &Pattern,
    laws: &CollectionLaws,
) -> Result<bool, UnboundName> {
    let normal = normalize_end(sort, finals, start, laws)?;
    let kept = names(&start_variables(finals, start)?);
    let mut renamed = finals.to_vec();
    for pattern in &mut renamed {
        rename_bound_variables(pattern, &kept);
    }
    renamed.sort();
    Ok(renamed == normal)
}

/// The laws A1 to A6, N1 and E1 at `node`, whose children are in normal form, and the order of
/// a run of adjacent `\exists` binders. The order keys keep the variables of `fixed` by name.
fn connective_laws(node: &mut Pattern, fixed: &BTreeSet<Variable>) {
    match node {
        Pattern::And { .. } | Pattern::Or { .. } => connective(node, fixed),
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
            if renamed_by_first_occurrence(right, fixed) < renamed_by_first_occurrence(left, fixed)
            {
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
fn connective(node: &mut Pattern, fixed: &BTreeSet<Variable>) {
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
        .map(|operand| (renamed_by_first_occurrence(&operand, fixed), operand))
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
    /// A binder of the final's `\exists` prefix is at a sort that is not the end's.
    BinderSort { found: Sort },
    /// A binder of the final's `\exists` prefix binds a variable that the state (the final's term
    /// part) does not read: absent, read by a condition alone, or bound again by an inner binder.
    /// A variable a condition alone reads is bound inside its `\ceil` (a8, 2026-12-12, ENDFIX2).
    BinderNotInState { variable: String },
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
/// A final may also be `\exists{sort}(x1, ... \exists{sort}(xn, F))`, F of the shape above and each
/// xi occurring in F's state, its term part; it denotes the union of F's sets over the valuations
/// of the xi (a8, 2026-12-12, ENDFIX: a widening of the finals form, not an end kind of its own).
/// A binder at another sort than `sort`, or one whose variable the state does not read (absent,
/// read by a condition alone, or bound again by an inner binder of the prefix), fails the shape: a
/// variable a condition alone reads is bound inside that condition, `\ceil(\exists X. P)`, as W2
/// writes it at a closed state, so that one meaning has one spelling (a8, 2026-12-12, ENDFIX2).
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
    let mut pattern = pattern;
    let mut binders: Vec<&Variable> = Vec::new();
    // Invariant: every binder passed over so far is at `sort` and is in `binders`, outermost
    // first; `pattern` is the body under them.
    while let Pattern::Exists {
        sort: exists,
        variable,
        body,
    } = pattern
    {
        if exists != sort {
            return Some(ShapeViolationKind::BinderSort {
                found: exists.clone(),
            });
        }
        binders.push(variable);
        pattern = body;
    }
    let state = match body_shape(sort, pattern) {
        Ok(state) => state,
        Err(kind) => return Some(kind),
    };
    // A binder is read where its variable occurs in the state and no inner binder of the prefix
    // binds it again (a term binds nothing, so an occurrence in it is free).
    let read = state.free_variables();
    binders.iter().enumerate().find_map(|(at, variable)| {
        let shadowed = binders[at + 1..].contains(variable);
        (shadowed || !read.contains(*variable)).then(|| ShapeViolationKind::BinderNotInState {
            variable: variable.name.clone(),
        })
    })
}

/// The state of `pattern`, a final's body under its `\exists` prefix at `sort` (the pattern itself
/// where it is a term, else the one term operand of its `\and`), or how it fails the shape.
fn body_shape<'a>(sort: &Sort, pattern: &'a Pattern) -> Result<&'a Pattern, ShapeViolationKind> {
    if is_term(pattern) {
        return Ok(pattern);
    }
    let (conjunction, operands) = match pattern {
        Pattern::And { sort, arguments } => (sort, arguments),
        Pattern::Bottom { sort: bottom } if bottom == sort => {
            return Err(ShapeViolationKind::Bottom);
        }
        Pattern::Or { sort: or, .. } if or == sort => {
            return Err(ShapeViolationKind::Disjunction);
        }
        _ => return Err(ShapeViolationKind::NotTermOrConjunction),
    };
    if conjunction != sort {
        return Err(ShapeViolationKind::ConjunctionSort {
            found: conjunction.clone(),
        });
    }
    let mut state = None;
    for (operand, pattern) in operands.iter().enumerate() {
        if is_term(pattern) {
            if let Some((first, _)) = state {
                return Err(ShapeViolationKind::SeveralStates { first, operand });
            }
            state = Some((operand, pattern));
            continue;
        }
        match condition(sort, pattern) {
            Condition::Sorted => {}
            Condition::OtherSort => return Err(ShapeViolationKind::ConditionSort { operand }),
            Condition::Not => return Err(ShapeViolationKind::NotCondition { operand }),
        }
    }
    state.map(|(_, state)| state).ok_or(ShapeViolationKind::NoState)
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
            Self::BinderSort { .. } => "binderSort",
            Self::BinderNotInState { .. } => "binderNotInState",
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
            ShapeViolationKind::BinderSort { .. } => write!(
                formatter,
                "final {index} has an \\exists binder at a sort other than the end's"
            ),
            ShapeViolationKind::BinderNotInState { variable } => write!(
                formatter,
                "final {index} has an \\exists binder of {variable}, which its state does not read; a variable a condition alone reads is bound inside its \\ceil"
            ),
        }
    }
}

/// The JSON of a shape violation: `index` (the final's position, from 0), `kind`
/// ([`ShapeViolationKind::name`]), `operand` (the operand's position in the final's `\and`, from
/// 0, or `null`), `first` (for `severalStates`, the first term operand's position, else `null`),
/// `found` (for `conjunctionSort`, the `\and`'s sort, and for `binderSort`, the `\exists`'s, as
/// KORE JSON v1 writes a sort, else `null`), and `message`. Under an `\exists` prefix the operand
/// is one of the `\and` under it.
#[must_use]
pub fn shape_violation_node(violation: &ShapeViolation) -> Node {
    let number = |value: usize| Node::Number(value.to_string());
    let (operand, first, found) = match &violation.kind {
        ShapeViolationKind::SeveralStates { first, operand } => {
            (Some(*operand), Some(*first), None)
        }
        ShapeViolationKind::NotCondition { operand }
        | ShapeViolationKind::ConditionSort { operand } => (Some(*operand), None, None),
        ShapeViolationKind::ConjunctionSort { found } | ShapeViolationKind::BinderSort { found } => {
            (None, None, Some(found))
        }
        ShapeViolationKind::Bottom
        | ShapeViolationKind::Disjunction
        | ShapeViolationKind::NotTermOrConjunction
        | ShapeViolationKind::NoState
        | ShapeViolationKind::BinderNotInState { .. } => (None, None, None),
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kore::canonical::normalize_standalone_pattern;
    use crate::kore::parser::parse_pattern;

    fn parsed(text: &str) -> Pattern {
        parse_pattern(text).unwrap_or_else(|error| panic!("{text}: {error}"))
    }

    fn sort_s() -> Sort {
        Sort::Application {
            name: "SortS".to_owned(),
            arguments: Vec::new(),
        }
    }

    /// The normal form of the end `finals` of the start `start`, at `SortS{}` and no collection
    /// law, each a KORE text.
    fn end(start: &str, finals: &[&str]) -> Result<Vec<Pattern>, UnboundName> {
        let finals: Vec<Pattern> = finals.iter().map(|text| parsed(text)).collect();
        normalize_end(
            &sort_s(),
            &finals,
            &parsed(start),
            &CollectionLaws::default(),
        )
    }

    /// The finals `expected`, each in its own normal form with no renaming, in the list's order.
    fn listed(expected: &[&str]) -> Vec<Pattern> {
        let mut list: Vec<Pattern> = expected
            .iter()
            .map(|text| normalize_end_pattern(&parsed(text), &CollectionLaws::default()))
            .collect();
        list.sort();
        list
    }

    const DONE: &str =
        r"\and{SortS{}}(Lbldone{}(), \equals{SortS{}, SortS{}}(Y:SortS{}, Lbla{}()))";
    const WRAP: &str = r"\and{SortS{}}(Lblwrap{}(Y:SortS{}), \not{SortS{}}(\equals{SortS{}, SortS{}}(Y:SortS{}, Lbla{}())))";

    /// Start `f(Y)` under `f(a) => done` and `f(X) => wrap(X)`: the end
    /// `[done ∧ Y = a, wrap(Y) ∧ ¬(Y = a)]` speaks of the start's one `Y` in both finals, and
    /// keeps its name in each.
    #[test]
    fn a_free_start_variable_keeps_its_name_in_every_final() {
        let normal = end("Lblf{}(Y:SortS{})", &[DONE, WRAP]).unwrap();
        assert_eq!(normal, listed(&[DONE, WRAP]));
        let y = parsed("Y:SortS{}").free_variables();
        for pattern in &normal {
            assert_eq!(pattern.free_variables(), y);
        }
        let finals = [parsed(DONE), parsed(WRAP)];
        let start = parsed("Lblf{}(Y:SortS{})");
        let normal_written = normalize_end(&sort_s(), &normal, &start, &CollectionLaws::default());
        assert_eq!(normal_written.unwrap(), normal);
        assert_eq!(
            is_normal_end(&sort_s(), &finals, &start, &CollectionLaws::default()),
            Ok(true)
        );
    }

    /// A binder of the final named `Y` at the start's `Y`'s sort is local: it is renamed, and the
    /// free `Y` beside it keeps its name.
    #[test]
    fn a_binder_named_as_a_free_start_variable_is_renamed_and_the_free_one_kept() {
        let normal = end(
            "Lblf{}(Y:SortS{})",
            &[r"\and{SortS{}}(Lblwrap{}(Y:SortS{}), \exists{SortS{}}(Y:SortS{}, Lblg{}(Y:SortS{})))"],
        )
        .unwrap();
        assert_eq!(
            normal,
            listed(&[
                r"\and{SortS{}}(Lblwrap{}(Y:SortS{}), \exists{SortS{}}(VarAlpha0:SortS{}, Lblg{}(VarAlpha0:SortS{})))"
            ])
        );
    }

    /// A start variable named `VarAlpha0` keeps that name, so the first binder takes `VarAlpha1`,
    /// whatever the start variable's sort.
    #[test]
    fn a_number_whose_name_is_a_start_variable_is_passed_over() {
        let binder = r"\exists{SortS{}}(X:SortS{}, Lblg{}(X:SortS{}))";
        let renamed = r"\exists{SortS{}}(VarAlpha1:SortS{}, Lblg{}(VarAlpha1:SortS{}))";
        let normal = end(
            "Lblf{}(VarAlpha0:SortS{})",
            &[&format!(
                r"\and{{SortS{{}}}}(Lblwrap{{}}(VarAlpha0:SortS{{}}), {binder})"
            )],
        )
        .unwrap();
        assert_eq!(
            normal,
            listed(&[&format!(
                r"\and{{SortS{{}}}}(Lblwrap{{}}(VarAlpha0:SortS{{}}), {renamed})"
            )])
        );
        assert_eq!(
            end("Lblh{}(VarAlpha0:SortT{})", &[binder]).unwrap(),
            listed(&[renamed])
        );
    }

    /// A final's free variable that is not the start's is an unbound name: the end is refused,
    /// naming the final and the variable.
    #[test]
    fn a_free_variable_the_start_lacks_is_refused() {
        let refusal = end("Lblf{}(Y:SortS{})", &[DONE, "Lblwrap{}(Z:SortS{})"]).unwrap_err();
        assert_eq!(refusal.index, 1);
        assert_eq!(
            Some(refusal.variable.clone()),
            parsed("Z:SortS{}").free_variables().into_iter().next()
        );
        assert!(refusal.to_string().contains("unbound name"), "{refusal}");
        let ground = end("Lbla{}()", &["Lblwrap{}(Y:SortS{})"]).unwrap_err();
        assert_eq!(ground.index, 0);
        let finals = [parsed("Lblwrap{}(Z:SortS{})")];
        assert!(
            is_normal_end(
                &sort_s(),
                &finals,
                &parsed("Lblf{}(Y:SortS{})"),
                &CollectionLaws::default()
            )
            .is_err()
        );
    }

    /// A variable is its name and its sort: `Y:SortT{}` is not the start's `Y:SortS{}`, a binder
    /// of `Y:SortT{}` is renamed beside a free `Y:SortS{}`, and two binders of one name at two
    /// sorts take two numbers.
    #[test]
    fn one_name_at_two_sorts_is_two_variables() {
        assert!(end("Lblf{}(Y:SortS{})", &["Lblk{}(Y:SortT{})"]).is_err());
        let both = "Lblk{}(Y:SortS{}, Y:SortT{})";
        assert_eq!(
            end("Lblh{}(Y:SortS{}, Y:SortT{})", &[both]).unwrap(),
            listed(&[both])
        );
        assert_eq!(
            end(
                "Lblf{}(Y:SortS{})",
                &[r"\and{SortS{}}(Lblwrap{}(Y:SortS{}), \exists{SortS{}}(Y:SortT{}, Lblm{}(Y:SortT{})))"],
            )
            .unwrap(),
            listed(&[
                r"\and{SortS{}}(Lblwrap{}(Y:SortS{}), \exists{SortS{}}(VarAlpha0:SortT{}, Lblm{}(VarAlpha0:SortT{})))"
            ])
        );
        assert_eq!(
            end(
                "Lbla{}()",
                &[r"\exists{SortS{}}(Y:SortS{}, \exists{SortS{}}(Y:SortT{}, Lblk{}(Y:SortS{}, Y:SortT{})))"],
            )
            .unwrap(),
            listed(&[
                r"\exists{SortS{}}(VarAlpha0:SortS{}, \exists{SortS{}}(VarAlpha1:SortT{}, Lblk{}(VarAlpha0:SortS{}, VarAlpha1:SortT{})))"
            ])
        );
    }

    /// A closed final with nothing kept is renamed as the canonical form renames a pattern read on
    /// its own: two binders of one name and sort share a number, a later one takes the next.
    #[test]
    fn a_closed_final_is_renamed_as_by_first_occurrence() {
        let closed = parsed(
            r"\and{SortS{}}(\exists{SortS{}}(X:SortS{}, Lblg{}(X:SortS{})), \exists{SortS{}}(Z:SortS{}, Lblp{}(Z:SortS{})), \exists{SortS{}}(X:SortS{}, Lblp{}(X:SortS{})))",
        );
        let mut bound = closed.clone();
        rename_bound_variables(&mut bound, &BTreeSet::new());
        let mut standalone = closed;
        normalize_standalone_pattern(&mut standalone);
        assert_eq!(bound, standalone);
    }

    const P_Y_P_Z: &str = r"\and{SortS{}}(Lblp{}(Y:SortS{}), Lblp{}(Z:SortS{}))";
    const P_Z_P_Y: &str = r"\and{SortS{}}(Lblp{}(Z:SortS{}), Lblp{}(Y:SortS{}))";
    const START_Y_Z: &str = "Lblf{}(Y:SortS{}, Z:SortS{})";

    /// `Y` and `Z` are start variables, two names: A4 orders `p(Y)` and `p(Z)` by them, so both
    /// written orders are one form, and that form keeps both names.
    #[test]
    fn a4_orders_operands_by_the_names_of_start_variables() {
        let one = end(START_Y_Z, &[P_Y_P_Z]).unwrap();
        assert_eq!(one, end(START_Y_Z, &[P_Z_P_Y]).unwrap());
        assert_eq!(one, vec![parsed(P_Y_P_Z)]);
    }

    /// E1 orders the sides of `\equals` by the names of the start variables `X` and `Y`, so
    /// `X = Y` and `Y = X` are one form.
    #[test]
    fn e1_orders_sides_by_the_names_of_start_variables() {
        let start = "Lblf{}(X:SortS{}, Y:SortS{})";
        let x_y = r"\equals{SortS{}, SortS{}}(X:SortS{}, Y:SortS{})";
        let y_x = r"\equals{SortS{}, SortS{}}(Y:SortS{}, X:SortS{})";
        let one = end(start, &[x_y]).unwrap();
        assert_eq!(one, end(start, &[y_x]).unwrap());
        assert_eq!(one, vec![parsed(x_y)]);
    }

    /// Two finals over the start variables `Y` and `Z`, listed in either order and each with its
    /// operands in either order, are one end.
    #[test]
    fn two_finals_in_either_order_are_one_end() {
        let q_z_q_y = r"\and{SortS{}}(Lblq{}(Z:SortS{}), Lblq{}(Y:SortS{}))";
        let q_y_q_z = r"\and{SortS{}}(Lblq{}(Y:SortS{}), Lblq{}(Z:SortS{}))";
        let one = end(START_Y_Z, &[P_Y_P_Z, q_z_q_y]).unwrap();
        assert_eq!(one, end(START_Y_Z, &[q_y_q_z, P_Z_P_Y]).unwrap());
        assert_eq!(one, end(START_Y_Z, &[q_z_q_y, P_Y_P_Z]).unwrap());
        assert_eq!(one.len(), 2);
    }

    /// A binder written with a start variable's name is still a place, not that name: `\exists
    /// A. (p(A) ∧ p(B))` under a start with `A` and `B` free is the same final as with the binder
    /// written `W`, though `A` sorts before `B` and the renamed `VarAlpha0` after it.
    #[test]
    fn a_binder_named_as_a_start_variable_is_ordered_as_a_place() {
        let start = "Lblf{}(A:SortS{}, B:SortS{})";
        let named = r"\and{SortS{}}(Lblq{}(A:SortS{}), \exists{SortS{}}(A:SortS{}, \and{SortS{}}(Lblp{}(A:SortS{}), Lblp{}(B:SortS{}))))";
        let other = r"\and{SortS{}}(Lblq{}(A:SortS{}), \exists{SortS{}}(W:SortS{}, \and{SortS{}}(Lblp{}(W:SortS{}), Lblp{}(B:SortS{}))))";
        assert_eq!(end(start, &[named]).unwrap(), end(start, &[other]).unwrap());
    }
}
