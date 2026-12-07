//! Soundness checks for single-entry associative-commutative (`Map` / `Set`) self-pairs and
//! complementary root cross-pairs (`confluence.rs`).
//!
//! When an equation's left-hand side matches a `Map` or `Set` with one open entry and a rest
//! variable (`(K |-> V) R` or `SetItem(X) R`), a subject with two or more entries matches in
//! several ways, creating a self-pair `(e, e)`. Beyond the non-reading case handled directly in
//! `confluence.rs` (`vars(rhs ∪ ensures) ∩ undetermined == ∅`), two strictly sound classes of
//! single-entry AC equations also join semantically over the fixed builtin carriers (`M'`):
//!
//! 1. **Commutative homomorphisms** ([`is_commutative_ac_self_pair`]):
//!    An equation in its symbol's **highest priority group** (minimum rank, so no higher-priority
//!    equation such as a singleton case can intercept `f(R)` differently depending on which entry
//!    was removed) whose right-hand side combines the entry's pure contribution with `f(R, ...)`
//!    (direct recursive) or updates a linear accumulator `Acc` in `f(R, Act(Acc, ...), ...)` using
//!    one strictly-evaluated associative-commutative builtin algebra (with no short-circuit open
//!    point):
//!    - key-preserving `MAP.update(M', K, g)` (where `K` is syntactically the matched key pattern,
//!      so `K1 != K2` follows from the left-hand map's own definedness),
//!    - `MAP.concat` (either `TermKind::Map` with rest `M'` or `MAP.concat` application; symmetric
//!      `\bottom` on key collision),
//!    - `SET.union` / `SET.concat` (or `TermKind::Set` with rest `S'`),
//!    - `INT.add` / `INT.mul` / `INT.min` / `INT.max`.
//!
//!    Actions may be nested inside `KEQUAL.ite` filters whose every leaf recurses on `R` with the
//!    same algebra (or identity) and whose conditions and payloads never reference `R` (or `Acc`).
//!    Two sibling equations with the same single-entry AC left-hand side, compatible algebras, and
//!    mutually contradictory `requires` on the same entry also join their Stage-2 root cross-pair
//!    ([`is_commutative_ac_cross_pair`]).
//!
//! 2. **Asymmetric universal guard contradictions** ([`is_asymmetric_guard_self_pair`]):
//!    `requires` asserts `P(R, X)` (or `P(keys(R), X)` / `notBool P(...)`) where `P` is a closed,
//!    unhooked universal predicate over the remaining entries whose definition implies a relation
//!    `C(X, Y)` for every remaining element `Y` such that `C(X1, X2) ∧ C(X2, X1)` is refuted by
//!    [`super::conditions::contradictory_in`] (for example, `extractMin` with `allGtInt` /
//!    `allGtString`). Then no subject admits two distinct matchings satisfying `requires`, so the
//!    self-pair joins vacuously without induction.

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use crate::{
    condition::Condition,
    definition::BackendDefinition,
    rule::{Concreteness, Predicate, RewriteRule, RuleRhs, TermIndex},
    substitution::Substitution,
    term::{DomainKind, Sort, Sorts, Symbol, Term, TermKind, Variable},
};

use super::{
    Context,
    conditions::{self, Memberships},
    switches, undetermined_variables,
};

/// Maximum nesting depth of `KEQUAL.ite` branches accepted in a commutative action.
const MAX_ITE_DEPTH: usize = 8;

/// An associative-commutative strictly-evaluated builtin algebra (no short-circuit open point)
/// whose actions commute pairwise on distinct entries `(K1, V1)` and `(K2, V2)` and propagate
/// `\bottom` symmetrically in both orders.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CommutativeAlgebra {
    /// Key-preserving `MAP.update(acc, K, g(K, V, Args))` where `K` is the matched map key.
    MapUpdate,
    /// `MAP.concat` / `TermKind::Map` join (symmetric `\bottom` on key collision).
    MapConcat,
    /// `SET.union` (AC + idempotent).
    SetUnion,
    /// `SET.concat` / `TermKind::Set` join (symmetric `\bottom` on element collision).
    SetConcat,
    /// `INT.add`.
    IntAdd,
    /// `INT.mul`.
    IntMul,
    /// `INT.min`.
    IntMin,
    /// `INT.max`.
    IntMax,
}

/// Which single-entry open collection pattern stands at `col_idx` in a function's left-hand side.
#[derive(Clone, Debug)]
struct SingleEntryCollection {
    col_idx: usize,
    is_map: bool,
    /// The matched key pattern (for `Map`) or element pattern (for `Set`), as it sits in the
    /// collection (i.e., including any `SortKItem` injection).
    item_pat: Term,
    /// The linear rest variable term (`TermKind::Variable(rest_var)`).
    rest_term: Term,
    rest_var: Variable,
}

/// Extracted structure of a function equation whose left-hand side has exactly one single-entry
/// open `Map` or `Set` pattern and all other arguments determined.
#[derive(Clone, Debug)]
struct SingleEntryLhs {
    symbol: Arc<Symbol>,
    sort_arguments: Sorts,
    arguments: Vec<Term>,
    collection: SingleEntryCollection,
}

/// Recursion shape of a commutative AC homomorphism (`Direct` vs `Tail(acc_idx)`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RecursionForm {
    /// Direct recursion `f(..., R, ...)` with all other arguments passed unchanged.
    Direct,
    /// Tail recursion `f(..., R, ..., Act(Acc, ...), ...)` updating the linear accumulator at
    /// `acc_idx` (with `Acc` absent from `requires` and every non-accumulator subterm).
    Tail(usize),
}

/// Whether `rule` is a single-entry AC commutative homomorphism in its symbol's highest priority
/// group whose self-pair `(rule, rule)` joins semantically in `M'`.
pub(super) fn is_commutative_ac_self_pair(
    definition: &BackendDefinition,
    context: &Context<'_>,
    rule: &RewriteRule,
    undetermined: &BTreeSet<Variable>,
) -> bool {
    if !switches::active().ac_self_pair_ignores_priority_rank
        && !is_at_minimum_rank(context, rule)
    {
        return false;
    }
    !commutative_forms_of_rule(definition, rule, undetermined).is_empty()
}

/// Whether `rule` is an **unconditional**, **linear-LHS** single-entry AC commutative homomorphism
/// (returning `(col_idx, is_map)` when eligible; callers in `definition.rs` additionally verify
/// that `rule` is the sole non-empty-collection rule in its unoverloaded symbol's minimum-rank
/// priority group).
pub(crate) fn is_unconditional_commutative_ac_rule(
    definition: &BackendDefinition,
    rule: &RewriteRule,
) -> Option<(usize, bool)> {
    if !rule.requires.is_empty()
        || rule.computed_attributes.owise_premise
        || rule.computed_attributes.ranked_after_siblings
        || rule.computed_attributes.nonexecutable_siblings.is_some()
    {
        return None;
    }
    let undetermined = undetermined_variables(&rule.lhs);
    if undetermined.is_empty() {
        return None;
    }
    if !term_is_linear(&rule.lhs) {
        return None;
    }
    let lhs = extract_single_entry_lhs(&rule.lhs, &undetermined)?;
    if commutative_forms_of_rule(definition, rule, &undetermined).is_empty() {
        return None;
    }
    Some((lhs.collection.col_idx, lhs.collection.is_map))
}

/// Whether `rule` is an empty-collection base case at `(col_idx, is_map)`.
pub(crate) fn is_empty_collection_rule_at(
    rule: &RewriteRule,
    col_idx: usize,
    is_map: bool,
) -> bool {
    let TermKind::Application { arguments, .. } = rule.lhs.kind() else {
        return false;
    };
    arguments
        .get(col_idx)
        .is_some_and(|arg| is_empty_collection(arg, is_map))
}

/// Whether `rule` lies in the minimum-rank (highest-priority) group of its root symbol in
/// `context.groups` (and no catch-all equation is offered at `Variable` / `And`). Lower-priority
/// equations (such as `[owise]`) cannot assume `f(R)` steps by the same equation rather than
/// being intercepted by a higher-priority equation (e.g., a singleton-map equation
/// `pick(K |-> V) => V`).
fn is_at_minimum_rank(context: &Context<'_>, rule: &RewriteRule) -> bool {
    let offered_everywhere = [TermIndex::Variable, TermIndex::And]
        .iter()
        .any(|index| context.groups.contains_key(index));
    if offered_everywhere {
        return false;
    }
    let TermKind::Application { symbol, .. } = rule.lhs.kind() else {
        return false;
    };
    let Some(groups) = context.groups.get(&TermIndex::Symbol(symbol.name.clone())) else {
        return false;
    };
    groups
        .keys()
        .next()
        .is_some_and(|&min_rank| rule.rank() == min_rank)
}

/// Classify all valid `(RecursionForm, Option<CommutativeAlgebra>)` readings of a single-entry AC
/// rule (`None` algebra = pure identity `f(R, ...)`; an identity rule may satisfy both `Direct`
/// and `Tail(acc_idx)` for each linear `acc_idx` absent from `requires`).
fn commutative_forms_of_rule(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    undetermined: &BTreeSet<Variable>,
) -> Vec<(RecursionForm, Option<CommutativeAlgebra>)> {
    let mut forms = Vec::new();
    if !rule.ensures.is_empty()
        || !rule.existentials.is_empty()
        || rule.attributes.concreteness != Concreteness::Unconstrained
        || !rule.computed_attributes.unbound_variables.is_empty()
        || !rule.computed_attributes.unbound_result_variables.is_empty()
        || rule.computed_attributes.nonexecutable_siblings.is_some()
        || (!switches::active().ac_self_pair_ignores_priority_rank
            && (rule.computed_attributes.owise_premise
                || rule.computed_attributes.ranked_after_siblings))
    {
        return forms;
    }
    let RuleRhs::Term(rhs) = &rule.rhs else {
        return forms;
    };
    let Some(lhs) = extract_single_entry_lhs(&rule.lhs, undetermined) else {
        return forms;
    };
    if lhs.symbol.attributes.hook.is_some() {
        return forms;
    }
    let ignore_rest = switches::active().ac_self_pair_ignores_rest_leak;
    if !ignore_rest && condition_mentions_var(&rule.requires, &lhs.collection.rest_var) {
        return forms;
    }
    let map_key_pat = lhs.collection.is_map.then_some(&lhs.collection.item_pat);

    // Form 1: Direct recursive `f(..., R, ...)` with all other arguments unchanged.
    let rec_call = direct_recursive_call(&lhs);
    let mut forbidden = BTreeSet::new();
    if !ignore_rest {
        forbidden.insert(lhs.collection.rest_var.clone());
    }
    if let Some(alg) =
        classify_direct_rhs(definition, rhs, &rec_call, &forbidden, map_key_pat, 0)
    {
        forms.push((RecursionForm::Direct, alg));
    }

    // Form 2: Tail-recursive accumulator `f(..., R, ..., Act(Acc, ...), ...)`.
    for (acc_idx, acc_term) in lhs.arguments.iter().enumerate() {
        if acc_idx == lhs.collection.col_idx {
            continue;
        }
        let TermKind::Variable(acc_var) = acc_term.kind() else {
            continue;
        };
        // `acc_var` must be linear in `lhs` (appears only at `acc_idx`) and absent from `requires`.
        if lhs
            .arguments
            .iter()
            .enumerate()
            .any(|(i, arg)| i != acc_idx && arg.attributes().variables.contains(acc_var))
        {
            continue;
        }
        if !ignore_rest && condition_mentions_var(&rule.requires, acc_var) {
            continue;
        }
        let mut forbidden = BTreeSet::new();
        if !ignore_rest {
            forbidden.insert(lhs.collection.rest_var.clone());
            forbidden.insert(acc_var.clone());
        }
        if let Some(alg) = classify_tail_rhs(
            definition,
            rhs,
            &lhs,
            acc_idx,
            acc_term,
            &forbidden,
            map_key_pat,
            0,
        ) {
            forms.push((RecursionForm::Tail(acc_idx), alg));
        }
    }

    forms
}

/// Whether every variable occurrence in `term` is distinct (no variable appears more than once).
fn term_is_linear(term: &Term) -> bool {
    fn visit(term: &Term, seen: &mut BTreeSet<Variable>) -> bool {
        if let TermKind::Variable(v) = term.kind() {
            return seen.insert(v.clone());
        }
        crate::term::immediate_children(term.kind())
            .into_iter()
            .all(|child| visit(child, seen))
    }
    let mut seen = BTreeSet::new();
    visit(term, &mut seen)
}

/// Whether two root equations `first` and `second` in the same priority group whose Stage-2
/// unification deferred/failed with `UnresolvedShape::Collection` are complementary single-entry
/// AC commutative equations that join on every overlap:
/// 1. Same single-entry AC left-hand side shape up to a bijective variable renaming `σ`.
/// 2. Compatible commutative algebras (same `CommutativeAlgebra` or identity `f(R)`).
/// 3. Mutually contradictory `requires` on the same entry (`first.requires ∧ σ(second.requires)`
///    refuted by `conditions::contradictory_in`), so they never both apply to one entry.
pub(super) fn is_commutative_ac_cross_pair(
    definition: &BackendDefinition,
    context: &Context<'_>,
    first: &RewriteRule,
    second: &RewriteRule,
) -> bool {
    if !switches::active().ac_self_pair_ignores_priority_rank
        && (!is_at_minimum_rank(context, first) || !is_at_minimum_rank(context, second))
    {
        return false;
    }
    let u1 = undetermined_variables(&first.lhs);
    let u2 = undetermined_variables(&second.lhs);
    if u1.is_empty() || u2.is_empty() {
        return false;
    }
    let forms1 = commutative_forms_of_rule(definition, first, &u1);
    let forms2 = commutative_forms_of_rule(definition, second, &u2);
    let compatible = forms1.iter().any(|&(f1, a1)| {
        forms2
            .iter()
            .any(|&(f2, a2)| f1 == f2 && compatible_algebras(a1, a2))
    });
    if !compatible {
        return false;
    }
    let Some(renaming) = bijective_renaming(&second.lhs, &first.lhs) else {
        return false;
    };
    let mut conjuncts: Vec<Predicate> = first.requires.iter().cloned().collect();
    let instantiated = second.requires.instantiate(&renaming).report();
    if let Predicate::And(parts) = instantiated {
        conjuncts.extend(parts.iter().cloned());
    } else if !matches!(instantiated, Predicate::True) {
        conjuncts.push(instantiated);
    }
    conditions::contradictory_in(definition, &context.memberships, &conjuncts)
}

/// Whether `rule`'s self-pair joins vacuously because `rule.requires` asserts a closed universal
/// predicate `P` over the remaining collection entries whose implied binary relation `C(X, Y)` is
/// asymmetric (`C(X1, X2) ∧ C(X2, X1)` refuted by [`conditions::contradictory_in`]).
pub(super) fn is_asymmetric_guard_self_pair(
    definition: &BackendDefinition,
    context: &Context<'_>,
    rule: &RewriteRule,
    undetermined: &BTreeSet<Variable>,
) -> bool {
    if rule.requires.is_empty()
        || !rule.ensures.is_empty()
        || !rule.existentials.is_empty()
        || rule.attributes.concreteness != Concreteness::Unconstrained
        || rule.computed_attributes.nonexecutable_siblings.is_some()
    {
        return false;
    }
    let Some(lhs) = extract_single_entry_lhs(&rule.lhs, undetermined) else {
        return false;
    };
    let Some(item_var) = bare_item_variable(&lhs.collection.item_pat) else {
        return false;
    };
    let item_var_term = Term::variable(item_var.clone());

    // Refuse if any executable equation is offered at every index (`Variable` / `And`), mirroring
    // `conditions::memberships`.
    let offered_everywhere = [TermIndex::Variable, TermIndex::And]
        .iter()
        .any(|index| context.groups.contains_key(index));
    if offered_everywhere {
        return false;
    }

    let mut guards = Vec::new();
    collect_boolean_guard_calls(definition, &rule.requires, &mut guards);

    for (symbol, arguments, expected_bool) in guards {
        if symbol.attributes.hook.is_some() || definition.overloads().is_overloaded(&symbol.name) {
            continue;
        }
        // Locate the collection argument (`R` or `MAP.keys(R)`) and the picked item argument.
        let mut col_match = None;
        let mut item_match = None;
        let mut rest_leaks = false;
        for (idx, arg) in arguments.iter().enumerate() {
            if *arg == lhs.collection.rest_term {
                if col_match.is_some() {
                    rest_leaks = true;
                    break;
                }
                col_match = Some((idx, lhs.collection.is_map));
                continue;
            }
            if lhs.collection.is_map
                && let Some(("MAP.keys", [inner])) = hooked(arg)
                && sort_has_hook(definition, &arg.sort(), "SET.Set")
                && *inner == lhs.collection.rest_term
            {
                if col_match.is_some() {
                    rest_leaks = true;
                    break;
                }
                col_match = Some((idx, false));
                continue;
            }
            if arg.attributes().variables.contains(&lhs.collection.rest_var) {
                rest_leaks = true;
                break;
            }
            if *arg == lhs.collection.item_pat || peel_injection(arg) == &item_var_term {
                if item_match.is_some() {
                    item_match = None;
                    rest_leaks = true;
                    break;
                }
                item_match = Some(idx);
            }
        }
        if rest_leaks {
            continue;
        }
        let (Some((p_col_idx, p_is_map)), Some(p_item_idx)) = (col_match, item_match) else {
            continue;
        };

        let Some(p_groups) = context.groups.get(&TermIndex::Symbol(symbol.name.clone())) else {
            continue;
        };
        if universal_helper_contradicts_pair(
            definition,
            &context.memberships,
            p_groups,
            p_col_idx,
            p_is_map,
            p_item_idx,
            &arguments,
            expected_bool,
            &lhs.collection.item_pat,
            &item_var,
        ) {
            return true;
        }
    }

    false
}

/// Inspect `P`'s priority groups to see whether `P(args) == expected_bool` strictly implies a
/// binary predicate `Imp(X, Y)` for every element `Y` of `args[p_col_idx]` such that
/// `Imp(X1, X2) ∧ Imp(X2, X1)` is contradictory.
#[allow(clippy::too_many_arguments)]
fn universal_helper_contradicts_pair(
    definition: &BackendDefinition,
    memberships: &Memberships,
    p_groups: &BTreeMap<u64, Vec<Arc<RewriteRule>>>,
    p_col_idx: usize,
    p_is_map: bool,
    p_item_idx: usize,
    call_args: &[Term],
    expected_bool: bool,
    outer_item_pat: &Term,
    outer_item_var: &Variable,
) -> bool {
    let loose_helper = switches::active().ac_guard_ignores_helper_uniqueness;
    let total_rules: usize = p_groups.values().map(Vec::len).sum();
    if !loose_helper && total_rules != 2 {
        return false;
    }

    // Shape A: Non-reading violation equation at higher priority + catch-all `[owise]` at lower.
    if let Some((x_var, y_var, implied_pred)) = match_violation_helper(
        definition,
        p_groups,
        p_col_idx,
        p_is_map,
        p_item_idx,
        call_args,
        expected_bool,
        outer_item_pat,
        loose_helper,
    ) && asymmetry_refuted(
        definition,
        memberships,
        &x_var,
        &y_var,
        &implied_pred,
        outer_item_var,
    ) {
        return true;
    }

    // Shape B: Recursive strict conjunction `P(ColItem(Y) R, X) => C(X, Y) andBool P(R, X)` with
    // empty base equation `P(.Col, _) => true` (only when `expected_bool == true`).
    if expected_bool
        && let Some((x_var, y_var, implied_pred)) = match_recursive_conjunction_helper(
            definition,
            p_groups,
            p_col_idx,
            p_is_map,
            p_item_idx,
            call_args,
            outer_item_pat,
            loose_helper,
        )
        && asymmetry_refuted(
            definition,
            memberships,
            &x_var,
            &y_var,
            &implied_pred,
            outer_item_var,
        )
    {
        return true;
    }

    false
}

/// Shape A: `P` has a higher-priority violation equation returning `!expected_bool` on
/// `ColItem(Y) _` when `NegCond(X, Y)` holds, and a lower-priority catch-all returning
/// `expected_bool`. When `NegCond` is a total comparison over `Int`/`String`, `P == expected_bool`
/// implies `NegCond(X, Y) == false`.
#[allow(clippy::too_many_arguments)]
fn match_violation_helper(
    definition: &BackendDefinition,
    p_groups: &BTreeMap<u64, Vec<Arc<RewriteRule>>>,
    p_col_idx: usize,
    p_is_map: bool,
    p_item_idx: usize,
    call_args: &[Term],
    expected_bool: bool,
    outer_item_pat: &Term,
    loose_helper: bool,
) -> Option<(Variable, Variable, Predicate)> {
    let mut iter = p_groups.values();
    let hi_group = iter.next()?;
    let lo_group = iter.next()?;
    if !loose_helper && (iter.next().is_some() || hi_group.len() != 1 || lo_group.len() != 1) {
        return None;
    }
    let e_bad = &hi_group[0];
    let e_ok = &lo_group[0];
    if !e_bad.ensures.is_empty()
        || !e_bad.existentials.is_empty()
        || e_bad.attributes.concreteness != Concreteness::Unconstrained
        || e_bad.computed_attributes.nonexecutable_siblings.is_some()
        || !e_ok.requires.is_empty()
        || !e_ok.ensures.is_empty()
        || !e_ok.existentials.is_empty()
        || e_ok.attributes.concreteness != Concreteness::Unconstrained
        || e_ok.computed_attributes.nonexecutable_siblings.is_some()
    {
        return None;
    }
    let RuleRhs::Term(bad_rhs) = &e_bad.rhs else {
        return None;
    };
    let RuleRhs::Term(ok_rhs) = &e_ok.rhs else {
        return None;
    };
    if bool_literal(definition, bad_rhs) != Some(!expected_bool)
        || bool_literal(definition, ok_rhs) != Some(expected_bool)
    {
        return None;
    }
    // `e_ok` must be a catch-all over bare distinct variables matching `call_args` arity and sorts,
    // with no sort arguments (matching the unparameterized guard call).
    let TermKind::Application {
        sort_arguments: ok_sorts,
        arguments: ok_args,
        ..
    } = e_ok.lhs.kind()
    else {
        return None;
    };
    if !ok_sorts.is_empty()
        || ok_args.len() != call_args.len()
        || !all_distinct_variables(ok_args)
        || !ok_args
            .iter()
            .zip(call_args)
            .all(|(ok_arg, call_arg)| ok_arg.sort() == call_arg.sort())
    {
        return None;
    }

    let (x_var, y_var, rest_var) = match_helper_step_lhs(
        &e_bad.lhs,
        p_col_idx,
        p_is_map,
        p_item_idx,
        call_args,
        outer_item_pat,
    )?;
    if condition_mentions_var(&e_bad.requires, &rest_var) {
        return None;
    }
    if e_bad.requires.len() != 1 {
        return None;
    }
    let neg_term = extract_positive_bool_term(definition, e_bad.requires.iter().next()?)?;
    if !is_total_order_expr(definition, &neg_term, &x_var, &y_var) {
        return None;
    }
    // `bad_rhs` is `!expected_bool` and `ok_rhs` is `expected_bool`, so `bad_rhs` is `false` when
    // `expected_bool` is `true`, and `ok_rhs` is `false` when `expected_bool` is `false`.
    let false_term = if expected_bool {
        bad_rhs.clone()
    } else {
        ok_rhs.clone()
    };
    Some((x_var, y_var, Predicate::Equals(neg_term, false_term)))
}

/// Shape B: `P` has an empty-collection base equation returning `true` and a single-entry
/// recursive step equation `P(ColItem(Y) R, X) => C(X, Y) andBool P(R, X)` (or `andThenBool`).
#[allow(clippy::too_many_arguments)]
fn match_recursive_conjunction_helper(
    definition: &BackendDefinition,
    p_groups: &BTreeMap<u64, Vec<Arc<RewriteRule>>>,
    p_col_idx: usize,
    p_is_map: bool,
    p_item_idx: usize,
    call_args: &[Term],
    outer_item_pat: &Term,
    loose_helper: bool,
) -> Option<(Variable, Variable, Predicate)> {
    let all_rules: Vec<&RewriteRule> = p_groups.values().flatten().map(AsRef::as_ref).collect();
    if !loose_helper && all_rules.len() != 2 {
        return None;
    }
    let mut base_ok = false;
    let mut step_rule = None;
    for candidate in all_rules {
        if !candidate.requires.is_empty()
            || !candidate.ensures.is_empty()
            || !candidate.existentials.is_empty()
            || candidate.attributes.concreteness != Concreteness::Unconstrained
            || candidate.computed_attributes.nonexecutable_siblings.is_some()
        {
            return None;
        }
        let TermKind::Application {
            sort_arguments,
            arguments,
            ..
        } = candidate.lhs.kind()
        else {
            return None;
        };
        if !sort_arguments.is_empty() || arguments.len() != call_args.len() {
            return None;
        }
        if is_empty_collection(&arguments[p_col_idx], p_is_map) {
            let RuleRhs::Term(rhs) = &candidate.rhs else {
                return None;
            };
            if bool_literal(definition, rhs) == Some(true) {
                base_ok = true;
            }
        } else {
            if step_rule.is_some() && !loose_helper {
                return None;
            }
            step_rule = Some(candidate);
        }
    }
    if !base_ok {
        return None;
    }
    let step = step_rule?;
    let (x_var, y_var, rest_var) = match_helper_step_lhs(
        &step.lhs,
        p_col_idx,
        p_is_map,
        p_item_idx,
        call_args,
        outer_item_pat,
    )?;
    let TermKind::Application {
        symbol: step_sym,
        sort_arguments: step_sort_args,
        arguments: step_args,
    } = step.lhs.kind()
    else {
        return None;
    };
    let mut rec_args = step_args.clone();
    rec_args[p_col_idx] = Term::variable(rest_var.clone());
    let expected_rec_call = Term::application(Arc::clone(step_sym), *step_sort_args, rec_args);
    let RuleRhs::Term(rhs) = &step.rhs else {
        return None;
    };
    let truth = Term::domain_value_in(definition, rhs.sort(), "true")?;
    let mut conjuncts = Vec::new();
    split_bool_conjunction(rhs, &mut conjuncts);
    if !conjuncts.iter().any(|c| c == &expected_rec_call) {
        return None;
    }
    for conjunct in conjuncts {
        if is_total_order_expr(definition, &conjunct, &x_var, &y_var) {
            return Some((x_var, y_var, Predicate::Equals(conjunct, truth)));
        }
    }
    None
}

/// Test whether `implied(X1, X2) ∧ implied(X2, X1)` is contradictory for two fresh variables of
/// `outer_item_var`'s sort.
fn asymmetry_refuted(
    definition: &BackendDefinition,
    memberships: &Memberships,
    x_var: &Variable,
    y_var: &Variable,
    implied: &Predicate,
    outer_item_var: &Variable,
) -> bool {
    if x_var.sort != y_var.sort || outer_item_var.sort != x_var.sort {
        return false;
    }
    let x1 = x_var.with_name("VarAcAsym1");
    let x2 = x_var.with_name("VarAcAsym2");
    let t1 = Term::variable(x1);
    let t2 = Term::variable(x2);
    let sub12 = Substitution::from([(x_var.clone(), t1.clone()), (y_var.clone(), t2.clone())]);
    let sub21 = Substitution::from([(x_var.clone(), t2), (y_var.clone(), t1)]);
    let Predicate::Equals(lhs, rhs) = implied else {
        return false;
    };
    let c1 = Predicate::Equals(
        crate::substitution::substitute(lhs, &sub12),
        crate::substitution::substitute(rhs, &sub12),
    );
    let c2 = Predicate::Equals(
        crate::substitution::substitute(lhs, &sub21),
        crate::substitution::substitute(rhs, &sub21),
    );
    conditions::contradictory_in(definition, memberships, &[c1, c2])
}

/// Extract `(x_var, y_var, rest_var)` from a helper predicate's single-entry step LHS.
fn match_helper_step_lhs(
    lhs: &Term,
    p_col_idx: usize,
    p_is_map: bool,
    p_item_idx: usize,
    call_args: &[Term],
    outer_item_pat: &Term,
) -> Option<(Variable, Variable, Variable)> {
    let TermKind::Application {
        sort_arguments,
        arguments,
        ..
    } = lhs.kind()
    else {
        return None;
    };
    if !sort_arguments.is_empty() || arguments.len() != call_args.len() {
        return None;
    }
    let (y_pat, val_var, rest_var) = match (p_is_map, arguments[p_col_idx].kind()) {
        (
            true,
            TermKind::Map {
                entries,
                rest: Some(rest),
                ..
            },
        ) if entries.len() == 1 => {
            let TermKind::Variable(rest_var) = rest.kind() else {
                return None;
            };
            let (key_pat, val_pat) = entries.iter().next()?;
            // Must be a bare, unconstrained variable of the map's value sort (no sort injection),
            // so `e_bad` cannot fail to match entries with values of another sort and fall through
            // to `[owise] => true`.
            let TermKind::Variable(val_var) = val_pat.kind() else {
                return None;
            };
            (key_pat, Some(val_var.clone()), rest_var.clone())
        }
        (
            false,
            TermKind::Set {
                elements,
                rest: Some(rest),
                ..
            },
        ) if elements.len() == 1 => {
            let TermKind::Variable(rest_var) = rest.kind() else {
                return None;
            };
            (elements.iter().next()?, None, rest_var.clone())
        }
        _ => return None,
    };
    let y_var = bare_item_variable(y_pat)?;
    let outer_var = bare_item_variable(outer_item_pat)?;
    if y_var.sort != outer_var.sort {
        return None;
    }
    let TermKind::Variable(x_var) = peel_injection(&arguments[p_item_idx]).kind() else {
        return None;
    };
    if x_var.sort != outer_var.sort {
        return None;
    }
    let mut seen = BTreeSet::new();
    seen.insert(rest_var.clone());
    if !seen.insert(y_var.clone()) || !seen.insert(x_var.clone()) {
        return None;
    }
    if let Some(val_var) = val_var
        && !seen.insert(val_var)
    {
        return None;
    }
    for (idx, arg) in arguments.iter().enumerate() {
        if idx == p_col_idx || idx == p_item_idx {
            continue;
        }
        let TermKind::Variable(var) = arg.kind() else {
            return None;
        };
        if !seen.insert(var.clone()) || var.sort != call_args[idx].sort() {
            return None;
        }
    }
    Some((x_var.clone(), y_var, rest_var))
}

/// Extract a single-entry open `Map` or `Set` LHS where `undetermined` lives exclusively inside
/// that collection argument and `rest_var` is linear in `lhs`.
fn extract_single_entry_lhs(lhs: &Term, undetermined: &BTreeSet<Variable>) -> Option<SingleEntryLhs> {
    let TermKind::Application {
        symbol,
        sort_arguments,
        arguments,
    } = lhs.kind()
    else {
        return None;
    };
    let mut found = None;
    for (idx, arg) in arguments.iter().enumerate() {
        let has_undetermined = arg
            .attributes()
            .variables
            .iter()
            .any(|v| undetermined.contains(v));
        if !has_undetermined {
            continue;
        }
        if found.is_some() {
            return None;
        }
        let collection = match arg.kind() {
            TermKind::Map {
                entries,
                rest: Some(rest),
                ..
            } if entries.len() == 1 => {
                let TermKind::Variable(rest_var) = rest.kind() else {
                    return None;
                };
                if !undetermined.contains(rest_var) {
                    return None;
                }
                let (key_pat, val_pat) = entries.iter().next()?;
                if key_pat.attributes().variables.contains(rest_var)
                    || val_pat.attributes().variables.contains(rest_var)
                    || !undetermined_variables(key_pat).is_empty()
                    || !undetermined_variables(val_pat).is_empty()
                {
                    return None;
                }
                SingleEntryCollection {
                    col_idx: idx,
                    is_map: true,
                    item_pat: key_pat.clone(),
                    rest_term: rest.clone(),
                    rest_var: rest_var.clone(),
                }
            }
            TermKind::Set {
                elements,
                rest: Some(rest),
                ..
            } if elements.len() == 1 => {
                let TermKind::Variable(rest_var) = rest.kind() else {
                    return None;
                };
                if !undetermined.contains(rest_var) {
                    return None;
                }
                let elem_pat = elements.iter().next()?;
                if elem_pat.attributes().variables.contains(rest_var)
                    || !undetermined_variables(elem_pat).is_empty()
                {
                    return None;
                }
                SingleEntryCollection {
                    col_idx: idx,
                    is_map: false,
                    item_pat: elem_pat.clone(),
                    rest_term: rest.clone(),
                    rest_var: rest_var.clone(),
                }
            }
            _ => return None,
        };
        found = Some(collection);
    }
    let collection = found?;
    if arguments.iter().enumerate().any(|(i, arg)| {
        i != collection.col_idx && arg.attributes().variables.contains(&collection.rest_var)
    }) {
        return None;
    }
    Some(SingleEntryLhs {
        symbol: Arc::clone(symbol),
        sort_arguments: *sort_arguments,
        arguments: arguments.clone(),
        collection,
    })
}

/// Build the direct recursive call `f(arg0, ..., rest_term, ..., argN)`.
fn direct_recursive_call(lhs: &SingleEntryLhs) -> Term {
    let mut args = lhs.arguments.clone();
    args[lhs.collection.col_idx] = lhs.collection.rest_term.clone();
    Term::application(Arc::clone(&lhs.symbol), lhs.sort_arguments, args)
}

/// Classify a direct-recursive RHS (either `rec_call`, a commutative action on `rec_call`, or a
/// `KEQUAL.ite` tree whose leaves all share one commutative algebra / identity).
fn classify_direct_rhs(
    definition: &BackendDefinition,
    rhs: &Term,
    rec_call: &Term,
    forbidden: &BTreeSet<Variable>,
    map_key_pat: Option<&Term>,
    depth: usize,
) -> Option<Option<CommutativeAlgebra>> {
    if rhs == rec_call {
        return Some(None);
    }
    if let Some(alg) = classify_action(definition, rhs, rec_call, forbidden, map_key_pat) {
        return Some(Some(alg));
    }
    if depth < MAX_ITE_DEPTH
        && let Some(("KEQUAL.ite", [cond, then_br, else_br])) = hooked(rhs)
        && definition.has_domain(&cond.sort(), DomainKind::Bool)
        && then_br.sort() == rhs.sort()
        && else_br.sort() == rhs.sort()
    {
        if mentions_any(cond, forbidden) {
            return None;
        }
        let then_alg =
            classify_direct_rhs(definition, then_br, rec_call, forbidden, map_key_pat, depth + 1)?;
        let else_alg =
            classify_direct_rhs(definition, else_br, rec_call, forbidden, map_key_pat, depth + 1)?;
        return combine_algebras(then_alg, else_alg);
    }
    None
}

/// Classify a tail-recursive accumulator RHS (either `f(..., R, ..., Act(Acc), ...)` or a
/// `KEQUAL.ite` tree of such calls sharing one commutative algebra / identity).
#[allow(clippy::too_many_arguments)]
fn classify_tail_rhs(
    definition: &BackendDefinition,
    rhs: &Term,
    lhs: &SingleEntryLhs,
    acc_idx: usize,
    acc_term: &Term,
    forbidden: &BTreeSet<Variable>,
    map_key_pat: Option<&Term>,
    depth: usize,
) -> Option<Option<CommutativeAlgebra>> {
    if let TermKind::Application {
        symbol,
        sort_arguments,
        arguments,
    } = rhs.kind()
        && symbol.name == lhs.symbol.name
        && sort_arguments == &lhs.sort_arguments
        && arguments.len() == lhs.arguments.len()
        && arguments[lhs.collection.col_idx] == lhs.collection.rest_term
        && arguments.iter().enumerate().all(|(i, arg)| {
            i == lhs.collection.col_idx || i == acc_idx || *arg == lhs.arguments[i]
        })
    {
        let next_acc = &arguments[acc_idx];
        if next_acc == acc_term {
            return Some(None);
        }
        return classify_action(definition, next_acc, acc_term, forbidden, map_key_pat).map(Some);
    }
    if depth < MAX_ITE_DEPTH
        && let Some(("KEQUAL.ite", [cond, then_br, else_br])) = hooked(rhs)
        && definition.has_domain(&cond.sort(), DomainKind::Bool)
        && then_br.sort() == rhs.sort()
        && else_br.sort() == rhs.sort()
    {
        if mentions_any(cond, forbidden) {
            return None;
        }
        let then_alg = classify_tail_rhs(
            definition,
            then_br,
            lhs,
            acc_idx,
            acc_term,
            forbidden,
            map_key_pat,
            depth + 1,
        )?;
        let else_alg = classify_tail_rhs(
            definition,
            else_br,
            lhs,
            acc_idx,
            acc_term,
            forbidden,
            map_key_pat,
            depth + 1,
        )?;
        return combine_algebras(then_alg, else_alg);
    }
    None
}

fn sort_has_hook(definition: &BackendDefinition, sort: &Sort, hook: &str) -> bool {
    definition
        .sorts()
        .get(sort.name())
        .and_then(|info| info.hook.as_deref())
        == Some(hook)
}

/// Classify a single strict commutative action combining `target` (`f(R)` or `Acc`) with pure
/// entry terms that mention no variable in `forbidden`, verifying the result sort carries the
/// expected builtin domain/collection hook.
fn classify_action(
    definition: &BackendDefinition,
    term: &Term,
    target: &Term,
    forbidden: &BTreeSet<Variable>,
    map_key_pat: Option<&Term>,
) -> Option<CommutativeAlgebra> {
    // Internalized `TermKind::Map { entries, rest: Some(target) }` == `MAP.concat`.
    if let TermKind::Map {
        entries,
        rest: Some(rest),
        ..
    } = term.kind()
        && rest == target
        && sort_has_hook(definition, &term.sort(), "MAP.Map")
        && entries
            .iter()
            .all(|(k, v)| !mentions_any(k, forbidden) && !mentions_any(v, forbidden))
    {
        return Some(CommutativeAlgebra::MapConcat);
    }
    // Internalized `TermKind::Set { elements, rest: Some(target) }` == `SET.concat`.
    if let TermKind::Set {
        elements,
        rest: Some(rest),
        ..
    } = term.kind()
        && rest == target
        && sort_has_hook(definition, &term.sort(), "SET.Set")
        && elements.iter().all(|e| !mentions_any(e, forbidden))
    {
        return Some(CommutativeAlgebra::SetConcat);
    }

    let (hook, args) = hooked(term)?;
    match (hook, args) {
        ("MAP.update", [map_arg, key_arg, val_arg])
            if map_arg == target && sort_has_hook(definition, &term.sort(), "MAP.Map") =>
        {
            if mentions_any(key_arg, forbidden) || mentions_any(val_arg, forbidden) {
                return None;
            }
            if !switches::active().ac_self_pair_ignores_key_preservation
                && map_key_pat != Some(key_arg)
            {
                return None;
            }
            Some(CommutativeAlgebra::MapUpdate)
        }
        ("MAP.concat", [a, b]) if sort_has_hook(definition, &term.sort(), "MAP.Map") => {
            binary_ac(a, b, target, forbidden, CommutativeAlgebra::MapConcat)
        }
        ("SET.union", [a, b]) if sort_has_hook(definition, &term.sort(), "SET.Set") => {
            binary_ac(a, b, target, forbidden, CommutativeAlgebra::SetUnion)
        }
        ("SET.concat", [a, b]) if sort_has_hook(definition, &term.sort(), "SET.Set") => {
            binary_ac(a, b, target, forbidden, CommutativeAlgebra::SetConcat)
        }
        ("INT.add", [a, b])
            if definition.has_domain(&term.sort(), DomainKind::Int)
                && a.sort() == term.sort()
                && b.sort() == term.sort() =>
        {
            binary_ac(a, b, target, forbidden, CommutativeAlgebra::IntAdd)
        }
        ("INT.mul", [a, b])
            if definition.has_domain(&term.sort(), DomainKind::Int)
                && a.sort() == term.sort()
                && b.sort() == term.sort() =>
        {
            binary_ac(a, b, target, forbidden, CommutativeAlgebra::IntMul)
        }
        ("INT.min", [a, b])
            if definition.has_domain(&term.sort(), DomainKind::Int)
                && a.sort() == term.sort()
                && b.sort() == term.sort() =>
        {
            binary_ac(a, b, target, forbidden, CommutativeAlgebra::IntMin)
        }
        ("INT.max", [a, b])
            if definition.has_domain(&term.sort(), DomainKind::Int)
                && a.sort() == term.sort()
                && b.sort() == term.sort() =>
        {
            binary_ac(a, b, target, forbidden, CommutativeAlgebra::IntMax)
        }
        _ => None,
    }
}

fn binary_ac(
    a: &Term,
    b: &Term,
    target: &Term,
    forbidden: &BTreeSet<Variable>,
    algebra: CommutativeAlgebra,
) -> Option<CommutativeAlgebra> {
    if (a == target && !mentions_any(b, forbidden)) || (b == target && !mentions_any(a, forbidden))
    {
        Some(algebra)
    } else {
        None
    }
}

fn combine_algebras(
    left: Option<CommutativeAlgebra>,
    right: Option<CommutativeAlgebra>,
) -> Option<Option<CommutativeAlgebra>> {
    match (left, right) {
        (None, other) | (other, None) => Some(other),
        (Some(a), Some(b)) if a == b => Some(Some(a)),
        _ => None,
    }
}

fn compatible_algebras(
    left: Option<CommutativeAlgebra>,
    right: Option<CommutativeAlgebra>,
) -> bool {
    combine_algebras(left, right).is_some()
}

/// Build a bijective variable renaming `src -> dst` if `src` and `dst` are structurally identical
/// up to variable renaming (same sorts at every variable position).
fn bijective_renaming(src: &Term, dst: &Term) -> Option<Substitution> {
    fn walk(
        src: &Term,
        dst: &Term,
        fwd: &mut BTreeMap<Variable, Variable>,
        rev: &mut BTreeMap<Variable, Variable>,
    ) -> bool {
        match (src.kind(), dst.kind()) {
            (TermKind::Variable(sv), TermKind::Variable(dv)) => {
                if sv.sort != dv.sort {
                    return false;
                }
                if let Some(prev) = fwd.get(sv) {
                    return prev == dv;
                }
                if let Some(prev) = rev.get(dv) {
                    return prev == sv;
                }
                fwd.insert(sv.clone(), dv.clone());
                rev.insert(dv.clone(), sv.clone());
                true
            }
            (
                TermKind::DomainValue { sort: s1, value: v1 },
                TermKind::DomainValue { sort: s2, value: v2 },
            ) => s1 == s2 && v1 == v2,
            (
                TermKind::Injection {
                    source: s1,
                    target: t1,
                    term: a1,
                },
                TermKind::Injection {
                    source: s2,
                    target: t2,
                    term: a2,
                },
            ) => s1 == s2 && t1 == t2 && walk(a1, a2, fwd, rev),
            (
                TermKind::Application {
                    symbol: sym1,
                    sort_arguments: sa1,
                    arguments: args1,
                },
                TermKind::Application {
                    symbol: sym2,
                    sort_arguments: sa2,
                    arguments: args2,
                },
            ) => {
                sym1.name == sym2.name
                    && sa1 == sa2
                    && args1.len() == args2.len()
                    && args1
                        .iter()
                        .zip(args2.iter())
                        .all(|(a, b)| walk(a, b, fwd, rev))
            }
            (
                TermKind::Map {
                    definition: d1,
                    entries: e1,
                    rest: r1,
                },
                TermKind::Map {
                    definition: d2,
                    entries: e2,
                    rest: r2,
                },
            ) => {
                d1 == d2
                    && e1.len() == e2.len()
                    && e1
                        .iter()
                        .zip(e2.iter())
                        .all(|((k1, v1), (k2, v2))| walk(k1, k2, fwd, rev) && walk(v1, v2, fwd, rev))
                    && match (r1, r2) {
                        (Some(a), Some(b)) => walk(a, b, fwd, rev),
                        (None, None) => true,
                        _ => false,
                    }
            }
            (
                TermKind::Set {
                    definition: d1,
                    elements: e1,
                    rest: r1,
                },
                TermKind::Set {
                    definition: d2,
                    elements: e2,
                    rest: r2,
                },
            ) => {
                d1 == d2
                    && e1.len() == e2.len()
                    && e1.iter().zip(e2.iter()).all(|(a, b)| walk(a, b, fwd, rev))
                    && match (r1, r2) {
                        (Some(a), Some(b)) => walk(a, b, fwd, rev),
                        (None, None) => true,
                        _ => false,
                    }
            }
            (
                TermKind::List {
                    definition: d1,
                    heads: h1,
                    rest: r1,
                },
                TermKind::List {
                    definition: d2,
                    heads: h2,
                    rest: r2,
                },
            ) => {
                d1 == d2
                    && h1.len() == h2.len()
                    && h1.iter().zip(h2.iter()).all(|(a, b)| walk(a, b, fwd, rev))
                    && match (r1, r2) {
                        (Some((m1, t1)), Some((m2, t2))) => {
                            walk(m1, m2, fwd, rev)
                                && t1.len() == t2.len()
                                && t1.iter().zip(t2.iter()).all(|(a, b)| walk(a, b, fwd, rev))
                        }
                        (None, None) => true,
                        _ => false,
                    }
            }
            (TermKind::And(a1, b1), TermKind::And(a2, b2)) => {
                walk(a1, a2, fwd, rev) && walk(b1, b2, fwd, rev)
            }
            _ => false,
        }
    }
    let mut fwd = BTreeMap::new();
    let mut rev = BTreeMap::new();
    if !walk(src, dst, &mut fwd, &mut rev) {
        return None;
    }
    Some(
        fwd.into_iter()
            .map(|(k, v)| (k, Term::variable(v)))
            .collect(),
    )
}

fn hooked(term: &Term) -> Option<(&str, &[Term])> {
    match term.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } => symbol
            .attributes
            .hook
            .as_deref()
            .map(|hook| (hook, arguments.as_slice())),
        _ => None,
    }
}

fn peel_injection(term: &Term) -> &Term {
    match term.kind() {
        TermKind::Injection { term: inner, .. } => inner,
        _ => term,
    }
}

fn bare_item_variable(term: &Term) -> Option<Variable> {
    match peel_injection(term).kind() {
        TermKind::Variable(var) => Some(var.clone()),
        _ => None,
    }
}

fn mentions_any(term: &Term, forbidden: &BTreeSet<Variable>) -> bool {
    !forbidden.is_empty()
        && term
            .attributes()
            .variables
            .iter()
            .any(|v| forbidden.contains(v))
}

fn condition_mentions_var(condition: &Condition, var: &Variable) -> bool {
    condition
        .iter()
        .any(|predicate| predicate.free_variables().contains(var))
}

fn bool_literal(definition: &BackendDefinition, term: &Term) -> Option<bool> {
    match term.kind() {
        TermKind::DomainValue { sort, value }
            if definition.domain_kind(sort) == Some(DomainKind::Bool) =>
        {
            match value.as_bytes() {
                b"true" => Some(true),
                b"false" => Some(false),
                _ => None,
            }
        }
        _ => None,
    }
}

fn all_distinct_variables(terms: &[Term]) -> bool {
    let mut seen = BTreeSet::new();
    for term in terms {
        let TermKind::Variable(var) = term.kind() else {
            return false;
        };
        if !seen.insert(var.clone()) {
            return false;
        }
    }
    true
}

fn is_empty_collection(term: &Term, is_map: bool) -> bool {
    match (is_map, term.kind()) {
        (true, TermKind::Map { entries, rest: None, .. }) => entries.is_empty(),
        (false, TermKind::Set { elements, rest: None, .. }) => elements.is_empty(),
        _ => false,
    }
}

fn extract_positive_bool_term(definition: &BackendDefinition, predicate: &Predicate) -> Option<Term> {
    match predicate {
        Predicate::Term(t) => Some(t.clone()),
        Predicate::Equals(l, r) => {
            if bool_literal(definition, r) == Some(true) {
                Some(l.clone())
            } else if bool_literal(definition, l) == Some(true) {
                Some(r.clone())
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Whether `term` is a total `Int`/`String` comparison over `{x_var, y_var}` (optionally wrapped
/// in `BOOL.not`). Total comparisons never evaluate to `\bottom` on valid `Int`/`String` values,
/// so the failure of a higher-priority `[owise]`-guarded equation strictly implies `term == false`.
fn is_total_order_expr(
    definition: &BackendDefinition,
    term: &Term,
    x_var: &Variable,
    y_var: &Variable,
) -> bool {
    if !definition.has_domain(&term.sort(), DomainKind::Bool) {
        return false;
    }
    match hooked(term) {
        Some(("BOOL.not", [inner])) => is_total_order_expr(definition, inner, x_var, y_var),
        Some(("INT.lt" | "INT.le" | "INT.gt" | "INT.ge" | "INT.eq" | "INT.ne", [l, r])) => {
            is_var_pair_of_kind(definition, l, r, x_var, y_var, DomainKind::Int)
        }
        Some(("STRING.lt" | "STRING.le" | "STRING.gt" | "STRING.ge" | "STRING.eq" | "STRING.ne", [l, r])) => {
            is_var_pair_of_kind(definition, l, r, x_var, y_var, DomainKind::String)
        }
        _ => false,
    }
}

fn is_var_pair_of_kind(
    definition: &BackendDefinition,
    left: &Term,
    right: &Term,
    x_var: &Variable,
    y_var: &Variable,
    kind: DomainKind,
) -> bool {
    let (TermKind::Variable(lv), TermKind::Variable(rv)) = (left.kind(), right.kind()) else {
        return false;
    };
    definition.domain_kind(&lv.sort) == Some(kind)
        && definition.domain_kind(&rv.sort) == Some(kind)
        && ((lv == x_var && rv == y_var) || (lv == y_var && rv == x_var))
}

fn split_bool_conjunction(term: &Term, out: &mut Vec<Term>) {
    match hooked(term) {
        Some(("BOOL.and" | "BOOL.andThen", [l, r])) => {
            split_bool_conjunction(l, out);
            split_bool_conjunction(r, out);
        }
        _ => out.push(term.clone()),
    }
}

/// Extract positive Boolean guard calls `(symbol, arguments, expected_bool)` from `condition`.
fn collect_boolean_guard_calls(
    definition: &BackendDefinition,
    condition: &Condition,
    out: &mut Vec<(Arc<Symbol>, Vec<Term>, bool)>,
) {
    fn visit_term(term: &Term, expected: bool, out: &mut Vec<(Arc<Symbol>, Vec<Term>, bool)>) {
        match hooked(term) {
            Some(("BOOL.and" | "BOOL.andThen", [l, r])) if expected => {
                visit_term(l, true, out);
                visit_term(r, true, out);
            }
            Some(("BOOL.or" | "BOOL.orElse", [l, r])) if !expected => {
                visit_term(l, false, out);
                visit_term(r, false, out);
            }
            Some(("BOOL.not", [inner])) => visit_term(inner, !expected, out),
            _ => {
                if let TermKind::Application {
                    symbol,
                    sort_arguments,
                    arguments,
                } = term.kind()
                    && sort_arguments.is_empty()
                {
                    out.push((Arc::clone(symbol), arguments.clone(), expected));
                }
            }
        }
    }
    fn visit_pred(
        definition: &BackendDefinition,
        pred: &Predicate,
        out: &mut Vec<(Arc<Symbol>, Vec<Term>, bool)>,
    ) {
        match pred {
            Predicate::And(parts) => {
                for p in parts.iter() {
                    visit_pred(definition, p, out);
                }
            }
            Predicate::Term(t) => visit_term(t, true, out),
            Predicate::Equals(l, r) => {
                if let Some(b) = bool_literal(definition, r) {
                    visit_term(l, b, out);
                } else if let Some(b) = bool_literal(definition, l) {
                    visit_term(r, b, out);
                }
            }
            _ => {}
        }
    }
    for pred in condition.iter() {
        visit_pred(definition, pred, out);
    }
}
