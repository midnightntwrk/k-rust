//! ```toml algorithm
//! id = "backend.fresh.object_language"
//! name = "capture-avoiding substitution of object-language variables"
//! sites = ["evaluate", "KVarSorts::of", "FreshNames::mint", "substitute", "freshen_bound_kvar_identities", "freshen_bound_kvar_identities_inner", "peel_injections"]
//! variable = "t = term size; r = replacement size; k = binders traversed whose bound variable differs from the target; b = binders renamed; m = entries of one map; s = sorts in the definition; y = symbols of the definition; a = largest symbol arity; e = subsort closure pairs"
//! counters = []
//! span = "per call"
//! no_counter = "object-language substitution has no dedicated counter; its hook caller simplify_root bumps SimplifyBuiltinEvaluations"
//!
//! [[cost]]
//! mode = "one object-language substitution"
//! bound = "O((t + r) x log s) opacity pre-pass, then O((k + b + 1) x t + k x r + m^2 per map) plus collision retries"
//!
//! [[cost]]
//! mode = "the may-contain-KVar sort fact (KVarSorts::of), once per definition"
//! bound = "O((s + y x a + e) x log s), a least fixpoint by one worklist pass over dependency edges, each edge, reach test and sort lookup an ordered-map operation keyed by sort name"
//! ```
//!
//! Capture-avoiding substitution of object-language `KVar` tokens (Barendregt renaming through
//! `FreshNames::mint`), one recursive pass over the term that rescans the binder body for free
//! `KVar`s at each binder, freshens the replacement at each binder the target occurs under, and
//! substitutes a renamed body twice; its hook caller counts it under
//! `Counter::SimplifyBuiltinEvaluations`; besides the fresh-name retry and the injection peel it
//! loops over application arguments, map entries (pairwise for key distinctness), list heads and
//! tails, and set elements. Its name domain is the object language, distinct from the
//! backend-variable fresh naming.
//!
//! `substOne` is a rule-less function defined by recursion over constructor terms, so a call on
//! symbolic arguments has a value only when that recursion gives the same result for every
//! instance. An *opaque* subterm (a variable, or an application of a non-constructor symbol)
//! denotes some constructor term that is not known. When its sort may contain a `KVar` token,
//! whether the target occurs in it, which `KVar`s are free in it and which names a fresh name must
//! avoid depend on the instance, so the call stays unevaluated. When its sort cannot contain a
//! `KVar` token, none of its values has a `KVar` or a binder, substitution is the identity on it,
//! and every traversal copies it verbatim without descending into its arguments. The sort fact is
//! the least fixpoint in [`KVarSorts::of`], computed once per definition.

use super::Undefinedness;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use k_rust_kore::{
    measure::{self, Algorithm},
    names::WellKnownSymbol,
};

use super::{BuiltinResult, HookResult, UnsupportedHookReason, expect_arity};
use crate::{
    definition::BackendDefinition,
    matching::SortGraph,
    open_point::{OpenPoint, ParameterReading, chosen_reading, parameter_reading},
    term::{DomainKind, HeadRole, Name, Sort, SortNode, Term, TermKind},
};

/// The sorts hooked `KVAR.KVar`, each with the kind the definition gives it (none for a sort
/// without domain values), with which a renamed token is built.
type KVarTokens = BTreeMap<Name, Option<DomainKind>>;

pub(super) fn evaluate(
    hook: &str,
    arguments: &[Term],
    definition: Option<&BackendDefinition>,
) -> HookResult<BuiltinResult> {
    let _span = measure::algorithm_span(Algorithm::BackendFreshObjectLanguage);
    match hook {
        "SUBSTITUTION.substOne" => {
            expect_arity(hook, arguments, 3)?;
            let Some(definition) = definition else {
                return Ok(BuiltinResult::NotApplicable);
            };
            let facts = definition.kvar_sorts();
            if facts.tokens.is_empty() {
                return Ok(BuiltinResult::NotApplicable);
            }
            subst_one(arguments, facts, definition.sort_graph())
        }
        "SUBSTITUTION.substMany" => Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        )),
        _ => Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        )),
    }
}

/// Whether `substOne`'s `arguments` substitute into a term that holds an application of a
/// `binder` production, anywhere in it, collections included. KORE terms are not quotiented by
/// renaming, and the contract fixes no names for the binders a substitution traverses, so the
/// value of such a substitution is one the definition leaves open, whether or not it renames a
/// variable (`super::chosen_value`, `FreshName`). `O(t)` in the size of the term.
pub(super) fn substitutes_under_a_binder(arguments: &[Term]) -> bool {
    let Some(body) = arguments.first() else {
        return false;
    };
    let mut pending = vec![body];
    while let Some(term) = pending.pop() {
        if let TermKind::Application { symbol, .. } = term.kind()
            && symbol.attributes.binder
        {
            return true;
        }
        pending.extend(crate::term::immediate_children(term.kind()));
    }
    false
}

/// Which sorts of a definition have constructor terms that may contain a `KVar` token.
///
/// The sorts that may contain one form the least set of sort names closed under three clauses: a
/// sort hooked `KVAR.KVar` is in it; the result sort of a constructor, or of a collection element
/// or concat symbol, is in it when some argument sort is; and a supersort is in it when some
/// subsort is. A sort variable, a sort with arguments, and a sort the definition does not declare
/// are treated as members, because no finite fact about them is known here; a non-injection
/// constructor whose result is a sort variable makes every sort a member. Every other declared
/// sort is `kvar_free`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct KVarSorts {
    /// Sorts hooked `KVAR.KVar`, whose domain values are the `KVar` tokens, with their kinds.
    tokens: KVarTokens,
    /// Declared sorts none of whose constructor terms contains a `KVar` token.
    kvar_free: BTreeSet<Name>,
}

impl KVarSorts {
    /// One worklist pass over the dependency edges,
    /// O((sorts + symbols x arity + subsort pairs) x log sorts): every edge insert, reach test and
    /// sort lookup is an ordered-map operation keyed by sort name. Subsort edges merge all
    /// instances of a head into one node. This only adds reachability, so `kvar_free` stays
    /// an under-approximation.
    pub(crate) fn of(definition: &BackendDefinition) -> Self {
        let tokens = definition
            .sorts()
            .iter()
            .filter(|(_, info)| info.hook.as_deref() == Some("KVAR.KVar"))
            .map(|(name, _)| {
                (
                    name.clone(),
                    definition.domain_kind(&Sort::simple(name.clone())),
                )
            })
            .collect::<KVarTokens>();
        // `dependents[a]` holds the sorts that contain a `KVar` whenever `a` does.
        let mut dependents = BTreeMap::<Name, BTreeSet<Name>>::new();
        let mut seeds = tokens.keys().cloned().collect::<Vec<_>>();
        for symbol in definition.symbols().values() {
            // Every symbol declared constructor, whatever its role: an equation head or a macro
            // declared constructor may keep its application, arguments included, in a value, so
            // counting it keeps `kvar_free` an under-approximation.
            let builds_values =
                symbol.attributes.is_constructed() || symbol.attributes.collection.is_some();
            if !builds_values || symbol.is(WellKnownSymbol::Inj) || symbol.argument_sorts.is_empty()
            {
                continue;
            }
            let SortNode::Application { name: result, .. } = symbol.result_sort.node() else {
                // A constructor whose result is a sort variable may build a term of any sort.
                return Self {
                    tokens,
                    kvar_free: BTreeSet::new(),
                };
            };
            for argument in &symbol.argument_sorts {
                match argument.node() {
                    SortNode::Application { name, arguments } if arguments.is_empty() => {
                        dependents
                            .entry(name.clone())
                            .or_default()
                            .insert(result.clone());
                    }
                    _ => seeds.push(result.clone()),
                }
            }
        }
        for supersort in definition.sorts().keys() {
            if let Some(subsorts) = definition.sort_graph().heads_possibly_below(supersort) {
                for subsort in subsorts.iter().filter(|subsort| *subsort != supersort) {
                    dependents
                        .entry(subsort.clone())
                        .or_default()
                        .insert(supersort.clone());
                }
            }
        }
        let mut reaching = BTreeSet::new();
        // Invariant: every sort enters `reaching` at most once, so each edge is followed once.
        while let Some(sort) = seeds.pop() {
            if !reaching.insert(sort.clone()) {
                continue;
            }
            if let Some(next) = dependents.get(&sort) {
                seeds.extend(
                    next.iter()
                        .filter(|next| !reaching.contains(*next))
                        .cloned(),
                );
            }
        }
        let kvar_free = definition
            .sorts()
            .keys()
            .filter(|sort| !reaching.contains(*sort))
            .cloned()
            .collect();
        Self { tokens, kvar_free }
    }

    fn may_contain_kvar(&self, sort: &Sort) -> bool {
        match sort.node() {
            SortNode::Application { name, arguments } if arguments.is_empty() => {
                !self.kvar_free.contains(name)
            }
            _ => true,
        }
    }
}

/// A variable or an application of a symbol that is not a free constructor: a subterm whose
/// value is some constructor term that the call cannot see.
fn is_opaque(term: &Term) -> bool {
    match term.kind() {
        TermKind::Variable(_) => true,
        TermKind::Application { symbol, .. } => {
            symbol.attributes.head_role() != HeadRole::FreeConstructor
        }
        _ => false,
    }
}

/// True when `term` has an opaque subterm whose sort may contain a `KVar` token. Opaque subterms
/// of `KVar`-free sorts are not descended into, as in the substitution traversals.
fn has_blocking_subterm(term: &Term, facts: &KVarSorts) -> HookResult<bool> {
    crate::stop::check()?;
    if is_opaque(term) {
        return Ok(facts.may_contain_kvar(&term.sort()));
    }
    Ok(match term.kind() {
        TermKind::And(left, right) => {
            has_blocking_subterm(left, facts)? || has_blocking_subterm(right, facts)?
        }
        TermKind::Application { arguments, .. } => {
            for argument in arguments {
                if has_blocking_subterm(argument, facts)? {
                    return Ok(true);
                }
            }
            false
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => false,
        TermKind::Injection { term, .. } => has_blocking_subterm(term, facts)?,
        TermKind::Map { entries, rest, .. } => {
            for (key, value) in entries {
                if has_blocking_subterm(key, facts)? || has_blocking_subterm(value, facts)? {
                    return Ok(true);
                }
            }
            match rest {
                Some(rest) => has_blocking_subterm(rest, facts)?,
                None => false,
            }
        }
        TermKind::List { heads, rest, .. } => {
            for head in heads {
                if has_blocking_subterm(head, facts)? {
                    return Ok(true);
                }
            }
            if let Some((middle, tails)) = rest {
                if has_blocking_subterm(middle, facts)? {
                    return Ok(true);
                }
                for tail in tails {
                    if has_blocking_subterm(tail, facts)? {
                        return Ok(true);
                    }
                }
            }
            false
        }
        TermKind::Set { elements, rest, .. } => {
            for element in elements {
                if has_blocking_subterm(element, facts)? {
                    return Ok(true);
                }
            }
            match rest {
                Some(rest) => has_blocking_subterm(rest, facts)?,
                None => false,
            }
        }
    })
}

fn subst_one(
    arguments: &[Term],
    facts: &KVarSorts,
    sort_graph: &SortGraph,
) -> HookResult<BuiltinResult> {
    let [body, replacement, variable] = arguments else {
        unreachable!("substOne arity was checked by the dispatcher")
    };
    let kvar_sorts = &facts.tokens;
    let Some(target) = read_kvar(variable, kvar_sorts) else {
        if is_no_kvar(variable, kvar_sorts) {
            return at_uncovered_argument(!is_no_kvar(replacement, kvar_sorts), variable);
        }
        return Ok(BuiltinResult::NotApplicable);
    };
    let replacement = peel_injections(replacement);
    // Past this check every opaque subterm of `body` and `replacement` has a KVar-free sort, so
    // the traversals below may copy each one verbatim and the result holds for every instance.
    if has_blocking_subterm(body, facts)? || has_blocking_subterm(&replacement, facts)? {
        return Ok(BuiltinResult::NotApplicable);
    }
    let Some(replacement_free) = free_kvars(&replacement, kvar_sorts)? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let mut used = BTreeSet::new();
    collect_kvars(body, kvar_sorts, &mut used)?;
    collect_kvars(&replacement, kvar_sorts, &mut used)?;
    used.insert(target.clone());
    // Under a `choice_sampling` seed, every binder the substitution traverses is renamed apart,
    // to names from another suffix: the contract fixes no names for these binders, so any
    // alpha-variant is a value some model gives (class `fresh-name`, which every substitution
    // into a term holding a binder is marked with, `substitutes_under_a_binder`).
    let mut fresh = if let Some(seed) = crate::choice_sampling::seed() {
        FreshNames {
            used,
            // Bounded so that the suffix cannot overflow however many names are minted.
            next_suffix: seed % (1 << 32),
            force: true,
        }
    } else {
        FreshNames {
            used,
            next_suffix: 0,
            force: false,
        }
    };
    // The KVars some reading of binder-middle-variable-position replaces: `B` (`variable-last`)
    // and `A` where it denotes a KVar (`variable-first`), over-approximated by every KVar of `A`
    // (`\and(y, y)` denotes `y`).
    let mut candidates = BTreeSet::from([target.clone()]);
    collect_kvars(&replacement, kvar_sorts, &mut candidates)?;
    let middle_site = binder_with_a_middle_holding(body, &candidates, kvar_sorts)?;
    let position_parts = variable_position_parts(body, &replacement, &target, kvar_sorts)?;
    let computed = match substitute(
        body,
        &target,
        &replacement,
        &replacement_free,
        kvar_sorts,
        sort_graph,
        &mut fresh,
    )? {
        SubstituteOutcome::Value(term) => BuiltinResult::Value(term),
        SubstituteOutcome::NotApplicable => return Ok(BuiltinResult::NotApplicable),
        SubstituteOutcome::Bottom => BuiltinResult::Bottom(Undefinedness::Stated),
    };
    at_variable_positions(middle_site.as_ref(), position_parts, variable, computed)
}

struct FreshNames {
    used: BTreeSet<Name>,
    next_suffix: u64,
    /// Whether every binder the substitution traverses is renamed, not only one that would
    /// capture a free variable of the replacement: set only under a `choice_sampling` seed.
    force: bool,
}

impl FreshNames {
    fn mint(&mut self, base: &str) -> Name {
        // Invariant: `next_suffix` only grows, so at most |used| + 1 candidates are tried.
        loop {
            let candidate: Name = format!("{base}{}", self.next_suffix).into();
            self.next_suffix += 1;
            if self.used.insert(candidate.clone()) {
                return candidate;
            }
        }
    }
}

enum SubstituteOutcome {
    Value(Term),
    NotApplicable,
    Bottom,
}

macro_rules! substitution_value {
    ($result:expr) => {
        match $result? {
            SubstituteOutcome::Value(term) => term,
            SubstituteOutcome::NotApplicable => return Ok(SubstituteOutcome::NotApplicable),
            SubstituteOutcome::Bottom => return Ok(SubstituteOutcome::Bottom),
        }
    };
}

/// kk:t796-binder-middle-nonterminals, point kvar-position: which argument of `T[A / B]` is the
/// `KVar` replaced, at a `binder` production of more than two nonterminals. A binder's middle
/// nonterminals lie outside its bound term (substitution.md:65-68: the first nonterminal holds
/// the bound variable, the last the term that is bound), so an occurrence of the replaced `KVar`
/// in one is free and is replaced, under every reading; which `KVar` that is rests on this
/// point. krust computes `variable-last`'s value, `B` the `KVar` and `A` its replacement.
const MIDDLE_VARIABLE_POSITION: OpenPoint = OpenPoint::at("binder-middle-variable-position");

/// kk:t476-substitution-capture-aware, point uncovered-argument, decided `uncovered-no-value`
/// (KCore's rel58): `T[A / B]` where `B`, under `variable-last` the position of the `KVar`,
/// holds a KItem that is no `KVar`. The description substitutes for a `KVar`
/// (substitution.md:76-78) and the operation is declared a function and not total (95-96):
/// there is no variable to substitute for, so under `uncovered-no-value` the application has
/// no value. krust computes that at a `B` that is no `KVar` in every instance ([`is_no_kvar`],
/// [`at_uncovered_argument`]); at a `B` that may be a `KVar` in some instance it leaves the
/// application unevaluated, taking no reading. The point's other case, an ill-sorted
/// replacement, is left unevaluated too. `T[M]`'s map case is `substMany`, which krust refuses
/// whole.
const UNCOVERED_ARGUMENT: OpenPoint = OpenPoint::at("substitution-uncovered-argument");

/// [`UNCOVERED_ARGUMENT`]'s reading `uncovered-no-value`, the one krust computes.
const UNCOVERED_NO_VALUE: ParameterReading =
    parameter_reading!(UNCOVERED_ARGUMENT, "uncovered-no-value");

/// `substOne` at an argument `variable` (`B`) that is no `KVar` in any instance, the point of
/// [`UNCOVERED_ARGUMENT`] under `variable-last`. Under `uncovered-no-value` that reading gives
/// no value (`\bottom`). Where `A` may be a `KVar` (`replacement_may_be_kvar`) `variable-first`
/// takes `A` as the `KVar` and gives the substitution of `B` for it, which may be a value, so
/// the value rests on [`VARIABLE_POSITION`] too; where `A` is no `KVar` either, both readings of
/// it meet an uncovered argument, and only [`UNCOVERED_ARGUMENT`] is read. A default-mode run
/// takes the registry's choice at each, records it and, where each is the reading krust
/// computes, gives `\bottom`; a strict run stops at [`UNCOVERED_ARGUMENT`]; work no run answers
/// with leaves the application unevaluated (`super::at_open_points`).
fn at_uncovered_argument(
    replacement_may_be_kvar: bool,
    variable: &Term,
) -> HookResult<BuiltinResult> {
    let mut readings = vec![(
        UNCOVERED_ARGUMENT,
        chosen_reading(UNCOVERED_ARGUMENT, false),
        UNCOVERED_NO_VALUE.reading,
    )];
    if replacement_may_be_kvar {
        readings.push((
            VARIABLE_POSITION,
            chosen_reading(VARIABLE_POSITION, false),
            POSITION_VARIABLE_LAST.reading,
        ));
    }
    let taken: Vec<_> = readings
        .iter()
        .map(|&(point, reading, _)| (point, reading))
        .collect();
    super::at_open_points(UNCOVERED_ARGUMENT, &taken, variable, || {
        readings
            .iter()
            .all(|&(_, reading, computed)| reading == Some(computed))
            .then_some(super::Stated::Answer(BuiltinResult::Bottom(
                Undefinedness::Stated,
            )))
    })
}

/// [`MIDDLE_VARIABLE_POSITION`]'s reading `variable-last`, the one krust computes.
const VARIABLE_LAST: ParameterReading =
    parameter_reading!(MIDDLE_VARIABLE_POSITION, "variable-last");

/// kk:t476-substitution-capture-aware, point kvar-position, decided `variable-last`: which
/// argument of `T[A / B]` is the `KVar` replaced (its (6)): `B`, replaced by `A`, under
/// `variable-last`; `A`, replaced by `B`, under `variable-first`; either, as each interpretation
/// gives, under `position-rest`. krust computes `variable-last`'s value.
/// [`MIDDLE_VARIABLE_POSITION`] is this point at a binder of more than two nonterminals, and
/// rests on this row.
const VARIABLE_POSITION: OpenPoint = OpenPoint::at("substitution-variable-position");

/// [`VARIABLE_POSITION`]'s reading `variable-last`, the one krust computes.
const POSITION_VARIABLE_LAST: ParameterReading =
    parameter_reading!(VARIABLE_POSITION, "variable-last");

/// Whether the readings of [`VARIABLE_POSITION`] may give `T[A / B]` (`body`, `replacement`
/// with its injections peeled, `target` the `KVar` `B`) different values. They give the same
/// one, `T` itself, where `A` is the `KVar` `B` (each replaces the free occurrences of a `KVar`
/// by that `KVar`), or where `A` is a `KVar` and neither it nor `B` occurs free in `T` (each
/// replaces nothing; kk:t476 (6): `(lambda x . x)[y / x]` is `lambda x . x` under each).
/// Everywhere else they may part: where one of the two occurs free, each reading replaces
/// another `KVar` (`x[y / x]` is `y` under `variable-last` and `x` under `variable-first`), and
/// where `A` is no `KVar` `variable-first` puts `B` in place of a KItem that is no `KVar`, the
/// uncovered argument of kk:t476 (7), where the default of [`UNCOVERED_ARGUMENT`] gives no
/// value, not `variable-last`'s. A middle nonterminal's occurrence counts as free (kk:t796-binder-middle-nonterminals
/// (1), (2)), and a `T` whose free `KVar`s are not known counts as one where they part, so the
/// test may find a site where the readings agree, never miss one where they part.
fn variable_position_parts(
    body: &Term,
    replacement: &Term,
    target: &Name,
    kvar_sorts: &KVarTokens,
) -> HookResult<bool> {
    let Some(first) = read_kvar(replacement, kvar_sorts) else {
        return Ok(true);
    };
    if first == *target {
        return Ok(false);
    }
    let Some(free) = free_kvars(body, kvar_sorts)? else {
        return Ok(true);
    };
    Ok(free.contains(target) || free.contains(&first))
}

/// The first application of a `binder` production with a middle nonterminal (more than two
/// arguments) in `body`, outside opaque subterms, one of whose middle nonterminals holds a `KVar`
/// of `candidates`: the `KVar`s some reading of [`MIDDLE_VARIABLE_POSITION`] may replace (`B`,
/// and every `KVar` of `A`). Elsewhere no middle nonterminal changes under any of those
/// readings (a middle one changes only where the replaced `KVar` occurs in it, and renaming a
/// binder's bound variable reaches only its last nonterminal), so what the readings may give
/// apart lies at a binder's first and last nonterminals, which a binder of two nonterminals has
/// too: no question of this point. Every occurrence counts, free or not, which may find a site
/// where the readings agree, never miss one where they part.
fn binder_with_a_middle_holding(
    body: &Term,
    candidates: &BTreeSet<Name>,
    kvar_sorts: &KVarTokens,
) -> HookResult<Option<Term>> {
    let mut pending = vec![body];
    while let Some(term) = pending.pop() {
        crate::stop::check()?;
        if is_opaque(term) {
            continue;
        }
        if let TermKind::Application {
            symbol, arguments, ..
        } = term.kind()
            && symbol.attributes.binder
            && arguments.len() > 2
        {
            let mut names = BTreeSet::new();
            for middle in &arguments[1..arguments.len() - 1] {
                collect_kvars(middle, kvar_sorts, &mut names)?;
            }
            if !names.is_disjoint(candidates) {
                return Ok(Some(term.clone()));
            }
        }
        pending.extend(crate::term::immediate_children(term.kind()));
    }
    Ok(None)
}

/// `substOne`'s result `computed` (`variable-last`'s, a value or `\bottom`), at the rows its
/// value rests on: [`MIDDLE_VARIABLE_POSITION`] where the body has a site of it, `middle`
/// ([`binder_with_a_middle_holding`]), and [`VARIABLE_POSITION`] where its readings may part
/// (`position_parts`, [`variable_position_parts`]), at the argument `variable`, the `KVar` `B`.
/// Where neither is read, `computed` is the value under every reading. Elsewhere a default-mode
/// run takes the registry's choice at each, records it and, where each is `variable-last`,
/// gives `computed`; a strict run stops, at the middle point where there is one; work no run
/// answers with leaves the application unevaluated (`super::at_open_points`).
fn at_variable_positions(
    middle: Option<&Term>,
    position_parts: bool,
    variable: &Term,
    computed: BuiltinResult,
) -> HookResult<BuiltinResult> {
    let mut readings = Vec::new();
    if middle.is_some() {
        let point = MIDDLE_VARIABLE_POSITION;
        readings.push((point, chosen_reading(point, false), VARIABLE_LAST.reading));
    }
    if position_parts {
        let point = VARIABLE_POSITION;
        readings.push((
            point,
            chosen_reading(point, false),
            POSITION_VARIABLE_LAST.reading,
        ));
    }
    let Some(&(point, _, _)) = readings.first() else {
        return Ok(computed);
    };
    let at = middle.unwrap_or(variable);
    let taken: Vec<_> = readings
        .iter()
        .map(|&(point, reading, _)| (point, reading))
        .collect();
    super::at_open_points(point, &taken, at, || {
        readings
            .iter()
            .all(|&(_, reading, last)| reading == Some(last))
            .then_some(super::Stated::Answer(computed))
    })
}

fn substitute(
    term: &Term,
    target: &Name,
    replacement: &Term,
    replacement_free: &BTreeSet<Name>,
    kvar_sorts: &KVarTokens,
    sort_graph: &SortGraph,
    fresh: &mut FreshNames,
) -> HookResult<SubstituteOutcome> {
    crate::stop::check()?;
    if read_kvar(term, kvar_sorts).as_ref() == Some(target) {
        return Ok(inject_to_sort(replacement.clone(), term.sort(), sort_graph)
            .map_or(SubstituteOutcome::NotApplicable, SubstituteOutcome::Value));
    }
    if is_opaque(term) {
        return Ok(SubstituteOutcome::Value(term.clone()));
    }

    Ok(SubstituteOutcome::Value(match term.kind() {
        // `\and(L, R)` denotes the values L and R share, and the result is the image of those
        // values. When L and R are one term that image is the image of L, computed once so that
        // both sides carry the same fresh names: two different renamings of one value are two
        // distinct constructor terms, whose conjunction denotes no value.
        TermKind::And(left, right) if left == right => {
            let side = substitution_value!(substitute(
                left,
                target,
                replacement,
                replacement_free,
                kvar_sorts,
                sort_graph,
                fresh,
            ));
            Term::and(side.clone(), side)
        }
        // For distinct sides the image of the shared values is the conjunction of the images
        // only when no two values are identified, and substitution identifies some (`x` and
        // `y` under `x := y`). Where the target does not occur free the substitution renames
        // nothing and is the identity on both sides, so the conjunction is kept as it is.
        // Otherwise two distinct concrete values share none, so the conjunction denotes no
        // value; with an opaque subterm the shared values depend on the instance, and the call
        // stays unevaluated.
        TermKind::And(left, right) => {
            let (Some(left_occurs), Some(right_occurs)) = (
                contains_free_kvar(left, target, kvar_sorts)?,
                contains_free_kvar(right, target, kvar_sorts)?,
            ) else {
                return Ok(SubstituteOutcome::NotApplicable);
            };
            if !left_occurs && !right_occurs {
                term.clone()
            } else if left.attributes().constructor_like && right.attributes().constructor_like {
                return Ok(SubstituteOutcome::Bottom);
            } else {
                return Ok(SubstituteOutcome::NotApplicable);
            }
        }
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } if symbol.attributes.binder => {
            if arguments.len() < 2 {
                return Ok(SubstituteOutcome::NotApplicable);
            }
            let Some(bound) = read_kvar(&arguments[0], kvar_sorts) else {
                return Ok(SubstituteOutcome::NotApplicable);
            };
            let last = arguments.len() - 1;
            let mut updated = Vec::with_capacity(arguments.len());
            updated.push(arguments[0].clone());
            // A middle nonterminal lies outside the bound term (substitution.md:65-68), so a
            // free occurrence of the target in it is replaced, whatever the bound variable, and
            // a free KVar of the replacement put there stays free even where it is the bound
            // variable: the binder's scope does not reach it, so there is no capture to prevent
            // (kk:t796-binder-middle-nonterminals, point middle-scope, settled by its text). The
            // renaming below, where the last nonterminal would capture, renames the declaration
            // and the last nonterminal only, never a middle one.
            for argument in &arguments[1..last] {
                let argument = substitution_value!(substitute(
                    argument,
                    target,
                    replacement,
                    replacement_free,
                    kvar_sorts,
                    sort_graph,
                    fresh,
                ));
                updated.push(argument);
            }
            if &bound == target {
                updated.push(arguments[last].clone());
            } else {
                let mut body = arguments[last].clone();
                let Some(target_occurs) = contains_free_kvar(&body, target, kvar_sorts)? else {
                    return Ok(SubstituteOutcome::NotApplicable);
                };
                let mut effective_bound = bound.clone();
                let captures = target_occurs && replacement_free.contains(&bound);
                if captures || fresh.force {
                    if fresh.force {
                        crate::choice_sampling::taken(super::ChosenClass::FreshName);
                    }
                    let renamed = fresh.mint(&bound);
                    let declaration = rename_kvar_token(&updated[0], &renamed, kvar_sorts)
                        .expect("the binder declaration was validated as a KVar");
                    let renamed_token = peel_injections(&declaration);
                    let renamed_free = BTreeSet::from([renamed.clone()]);
                    // The renaming of the bound variable renames no binder of its own: the
                    // binders inside `body` are renamed once, by the substitution below, and
                    // renaming them here too would rename each nested binder once per enclosing
                    // one (exponential in the nesting).
                    let force = std::mem::replace(&mut fresh.force, false);
                    let renamed_body = substitute(
                        &body,
                        &bound,
                        &renamed_token,
                        &renamed_free,
                        kvar_sorts,
                        sort_graph,
                        fresh,
                    );
                    fresh.force = force;
                    let renamed_body = substitution_value!(renamed_body);
                    updated[0] = declaration;
                    body = renamed_body;
                    effective_bound = renamed;
                }
                let hygienic_replacement;
                let replacement = if target_occurs {
                    let Some(value) = freshen_bound_kvar_identities(
                        replacement,
                        &effective_bound,
                        kvar_sorts,
                        fresh,
                    )?
                    else {
                        return Ok(SubstituteOutcome::NotApplicable);
                    };
                    hygienic_replacement = value;
                    &hygienic_replacement
                } else {
                    replacement
                };
                let body = substitution_value!(substitute(
                    &body,
                    target,
                    replacement,
                    replacement_free,
                    kvar_sorts,
                    sort_graph,
                    fresh,
                ));
                updated.push(body);
            }
            Term::application(symbol.clone(), *sort_arguments, updated)
        }
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } => {
            let mut updated = Vec::with_capacity(arguments.len());
            for argument in arguments {
                updated.push(substitution_value!(substitute(
                    argument,
                    target,
                    replacement,
                    replacement_free,
                    kvar_sorts,
                    sort_graph,
                    fresh,
                )));
            }
            Term::application(symbol.clone(), *sort_arguments, updated)
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => term.clone(),
        TermKind::Injection {
            source,
            target: injection_target,
            term,
        } => {
            let inner = substitution_value!(substitute(
                term,
                target,
                replacement,
                replacement_free,
                kvar_sorts,
                sort_graph,
                fresh,
            ));
            Term::injection(*source, *injection_target, inner)
        }
        TermKind::Map {
            definition,
            entries,
            rest,
        } => {
            let mut updated_entries = Vec::with_capacity(entries.len());
            let mut key_changed = Vec::with_capacity(entries.len());
            for (key, value) in entries {
                let updated_key = substitution_value!(substitute(
                    key,
                    target,
                    replacement,
                    replacement_free,
                    kvar_sorts,
                    sort_graph,
                    fresh,
                ));
                let updated_value = substitution_value!(substitute(
                    value,
                    target,
                    replacement,
                    replacement_free,
                    kvar_sorts,
                    sort_graph,
                    fresh,
                ));
                key_changed.push(updated_key != *key);
                updated_entries.push((updated_key, updated_value));
            }
            for left in 0..updated_entries.len() {
                for right in left + 1..updated_entries.len() {
                    let left_key = &updated_entries[left].0;
                    let right_key = &updated_entries[right].0;
                    if left_key == right_key {
                        return Ok(SubstituteOutcome::Bottom);
                    }
                    if (key_changed[left] || key_changed[right])
                        && (!left_key.attributes().constructor_like
                            || !right_key.attributes().constructor_like)
                    {
                        return Ok(SubstituteOutcome::NotApplicable);
                    }
                }
            }
            if rest.is_some() && key_changed.iter().any(|changed| *changed) {
                return Ok(SubstituteOutcome::NotApplicable);
            }
            let rest = match rest {
                Some(rest) => {
                    let rest = substitution_value!(substitute(
                        rest,
                        target,
                        replacement,
                        replacement_free,
                        kvar_sorts,
                        sort_graph,
                        fresh,
                    ));
                    Some(rest)
                }
                None => None,
            };
            Term::map(definition.clone(), updated_entries, rest)
        }
        TermKind::List {
            definition,
            heads,
            rest,
        } => {
            let mut updated_heads = Vec::with_capacity(heads.len());
            for head in heads {
                updated_heads.push(substitution_value!(substitute(
                    head,
                    target,
                    replacement,
                    replacement_free,
                    kvar_sorts,
                    sort_graph,
                    fresh,
                )));
            }
            let rest = match rest {
                Some((middle, tails)) => {
                    let middle = substitution_value!(substitute(
                        middle,
                        target,
                        replacement,
                        replacement_free,
                        kvar_sorts,
                        sort_graph,
                        fresh,
                    ));
                    let mut updated_tails = Vec::with_capacity(tails.len());
                    for tail in tails {
                        updated_tails.push(substitution_value!(substitute(
                            tail,
                            target,
                            replacement,
                            replacement_free,
                            kvar_sorts,
                            sort_graph,
                            fresh,
                        )));
                    }
                    Some((middle, updated_tails))
                }
                None => None,
            };
            Term::list(definition.clone(), updated_heads, rest)
        }
        TermKind::Set {
            definition,
            elements,
            rest,
        } => {
            let mut updated_elements = Vec::with_capacity(elements.len());
            for element in elements {
                updated_elements.push(substitution_value!(substitute(
                    element,
                    target,
                    replacement,
                    replacement_free,
                    kvar_sorts,
                    sort_graph,
                    fresh,
                )));
            }
            // Set concatenation is nilpotent (`Term::set`): two elements the substitution makes
            // syntactically equal make the set `\bottom` on every instance.
            let mut distinct = updated_elements.iter().collect::<Vec<_>>();
            distinct.sort();
            if distinct.windows(2).any(|pair| pair[0] == pair[1]) {
                return Ok(SubstituteOutcome::Bottom);
            }
            let rest = match rest {
                Some(rest) => {
                    let rest = substitution_value!(substitute(
                        rest,
                        target,
                        replacement,
                        replacement_free,
                        kvar_sorts,
                        sort_graph,
                        fresh,
                    ));
                    Some(rest)
                }
                None => None,
            };
            Term::set(definition.clone(), updated_elements, rest)
        }
    }))
}

fn freshen_bound_kvar_identities(
    term: &Term,
    conflict: &Name,
    kvar_sorts: &KVarTokens,
    fresh: &mut FreshNames,
) -> HookResult<Option<Term>> {
    freshen_bound_kvar_identities_inner(term, conflict, kvar_sorts, fresh, &mut Vec::new())
}

fn freshen_bound_kvar_identities_inner(
    term: &Term,
    conflict: &Name,
    kvar_sorts: &KVarTokens,
    fresh: &mut FreshNames,
    bound_renamings: &mut Vec<Name>,
) -> HookResult<Option<Term>> {
    crate::stop::check()?;
    if read_kvar(term, kvar_sorts).as_ref() == Some(conflict) {
        let Some(renamed) = bound_renamings.last() else {
            return Ok(Some(term.clone()));
        };
        return Ok(rename_kvar_token(term, renamed, kvar_sorts));
    }
    if is_opaque(term) {
        return Ok(Some(term.clone()));
    }

    Ok(Some(match term.kind() {
        // Renaming is a function of the value: one term is renamed once, for both sides.
        TermKind::And(left, right) if left == right => {
            let Some(side) = freshen_bound_kvar_identities_inner(
                left,
                conflict,
                kvar_sorts,
                fresh,
                bound_renamings,
            )?
            else {
                return Ok(None);
            };
            Term::and(side.clone(), side)
        }
        // Distinct sides renamed apart get different fresh names, so a value they shared would
        // no longer be shared: keep the conjunction only when the renaming leaves both sides.
        TermKind::And(left, right) => {
            let Some(renamed_left) = freshen_bound_kvar_identities_inner(
                left,
                conflict,
                kvar_sorts,
                fresh,
                bound_renamings,
            )?
            else {
                return Ok(None);
            };
            let Some(renamed_right) = freshen_bound_kvar_identities_inner(
                right,
                conflict,
                kvar_sorts,
                fresh,
                bound_renamings,
            )?
            else {
                return Ok(None);
            };
            if renamed_left != *left || renamed_right != *right {
                return Ok(None);
            }
            term.clone()
        }
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } if symbol.attributes.binder => {
            if arguments.len() < 2 {
                return Ok(None);
            }
            let Some(bound) = read_kvar(&arguments[0], kvar_sorts) else {
                return Ok(None);
            };
            let last = arguments.len() - 1;
            let mut updated = Vec::with_capacity(arguments.len());
            if &bound == conflict {
                let renamed = fresh.mint(&bound);
                updated.push(
                    rename_kvar_token(&arguments[0], &renamed, kvar_sorts)
                        .expect("the binder declaration was validated as a KVar"),
                );
                for argument in &arguments[1..last] {
                    let Some(argument) = freshen_bound_kvar_identities_inner(
                        argument,
                        conflict,
                        kvar_sorts,
                        fresh,
                        bound_renamings,
                    )?
                    else {
                        return Ok(None);
                    };
                    updated.push(argument);
                }
                bound_renamings.push(renamed);
                let body = freshen_bound_kvar_identities_inner(
                    &arguments[last],
                    conflict,
                    kvar_sorts,
                    fresh,
                    bound_renamings,
                )?;
                bound_renamings.pop();
                let Some(body) = body else {
                    return Ok(None);
                };
                updated.push(body);
            } else {
                updated.push(arguments[0].clone());
                for argument in &arguments[1..] {
                    let Some(argument) = freshen_bound_kvar_identities_inner(
                        argument,
                        conflict,
                        kvar_sorts,
                        fresh,
                        bound_renamings,
                    )?
                    else {
                        return Ok(None);
                    };
                    updated.push(argument);
                }
            }
            Term::application(symbol.clone(), *sort_arguments, updated)
        }
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } => {
            let Some(arguments) = arguments
                .iter()
                .map(|argument| {
                    freshen_bound_kvar_identities_inner(
                        argument,
                        conflict,
                        kvar_sorts,
                        fresh,
                        bound_renamings,
                    )
                })
                .collect::<Result<Option<Vec<_>>, _>>()?
            else {
                return Ok(None);
            };
            Term::application(symbol.clone(), *sort_arguments, arguments)
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => term.clone(),
        TermKind::Injection {
            source,
            target,
            term,
        } => {
            let Some(inner) = freshen_bound_kvar_identities_inner(
                term,
                conflict,
                kvar_sorts,
                fresh,
                bound_renamings,
            )?
            else {
                return Ok(None);
            };
            Term::injection(*source, *target, inner)
        }
        TermKind::Map {
            definition,
            entries,
            rest,
        } => {
            let Some(entries) = entries
                .iter()
                .map(|(key, value)| {
                    Ok(freshen_bound_kvar_identities_inner(
                        key,
                        conflict,
                        kvar_sorts,
                        fresh,
                        bound_renamings,
                    )?
                    .zip(freshen_bound_kvar_identities_inner(
                        value,
                        conflict,
                        kvar_sorts,
                        fresh,
                        bound_renamings,
                    )?))
                })
                .collect::<HookResult<Option<Vec<_>>>>()?
            else {
                return Ok(None);
            };
            let rest = match rest {
                Some(rest) => {
                    let Some(rest) = freshen_bound_kvar_identities_inner(
                        rest,
                        conflict,
                        kvar_sorts,
                        fresh,
                        bound_renamings,
                    )?
                    else {
                        return Ok(None);
                    };
                    Some(rest)
                }
                None => None,
            };
            Term::map(definition.clone(), entries, rest)
        }
        TermKind::List {
            definition,
            heads,
            rest,
        } => {
            let Some(heads) = heads
                .iter()
                .map(|head| {
                    freshen_bound_kvar_identities_inner(
                        head,
                        conflict,
                        kvar_sorts,
                        fresh,
                        bound_renamings,
                    )
                })
                .collect::<Result<Option<Vec<_>>, _>>()?
            else {
                return Ok(None);
            };
            let rest = match rest {
                Some((middle, tails)) => {
                    let Some(middle) = freshen_bound_kvar_identities_inner(
                        middle,
                        conflict,
                        kvar_sorts,
                        fresh,
                        bound_renamings,
                    )?
                    else {
                        return Ok(None);
                    };
                    let Some(tails) = tails
                        .iter()
                        .map(|tail| {
                            freshen_bound_kvar_identities_inner(
                                tail,
                                conflict,
                                kvar_sorts,
                                fresh,
                                bound_renamings,
                            )
                        })
                        .collect::<Result<Option<Vec<_>>, _>>()?
                    else {
                        return Ok(None);
                    };
                    Some((middle, tails))
                }
                None => None,
            };
            Term::list(definition.clone(), heads, rest)
        }
        TermKind::Set {
            definition,
            elements,
            rest,
        } => {
            let Some(elements) = elements
                .iter()
                .map(|element| {
                    freshen_bound_kvar_identities_inner(
                        element,
                        conflict,
                        kvar_sorts,
                        fresh,
                        bound_renamings,
                    )
                })
                .collect::<Result<Option<Vec<_>>, _>>()?
            else {
                return Ok(None);
            };
            let rest = match rest {
                Some(rest) => {
                    let Some(rest) = freshen_bound_kvar_identities_inner(
                        rest,
                        conflict,
                        kvar_sorts,
                        fresh,
                        bound_renamings,
                    )?
                    else {
                        return Ok(None);
                    };
                    Some(rest)
                }
                None => None,
            };
            Term::set(definition.clone(), elements, rest)
        }
    }))
}

fn free_kvars(term: &Term, kvar_sorts: &KVarTokens) -> HookResult<Option<BTreeSet<Name>>> {
    let mut free = BTreeSet::new();
    let mut bound = BTreeMap::new();
    if collect_free_kvars(term, kvar_sorts, &mut bound, &mut free)? {
        Ok(Some(free))
    } else {
        Ok(None)
    }
}

fn contains_free_kvar(
    term: &Term,
    target: &Name,
    kvar_sorts: &KVarTokens,
) -> HookResult<Option<bool>> {
    Ok(free_kvars(term, kvar_sorts)?.map(|free| free.contains(target)))
}

fn collect_free_kvars(
    term: &Term,
    kvar_sorts: &KVarTokens,
    bound: &mut BTreeMap<Name, usize>,
    free: &mut BTreeSet<Name>,
) -> HookResult<bool> {
    crate::stop::check()?;
    if let Some(name) = read_kvar(term, kvar_sorts) {
        if !bound.contains_key(&name) {
            free.insert(name);
        }
        return Ok(true);
    }
    if is_opaque(term) {
        return Ok(true);
    }
    match term.kind() {
        TermKind::And(left, right) => Ok(collect_free_kvars(left, kvar_sorts, bound, free)?
            && collect_free_kvars(right, kvar_sorts, bound, free)?),
        TermKind::Application {
            symbol, arguments, ..
        } if symbol.attributes.binder => {
            if arguments.len() < 2 {
                return Ok(false);
            }
            let Some(name) = read_kvar(&arguments[0], kvar_sorts) else {
                return Ok(false);
            };
            for argument in &arguments[1..arguments.len() - 1] {
                if !collect_free_kvars(argument, kvar_sorts, bound, free)? {
                    return Ok(false);
                }
            }
            *bound.entry(name.clone()).or_default() += 1;
            let valid = collect_free_kvars(
                arguments
                    .last()
                    .expect("a binder has at least two arguments"),
                kvar_sorts,
                bound,
                free,
            )?;
            let count = bound.get_mut(&name).expect("the binder count was inserted");
            *count -= 1;
            if *count == 0 {
                bound.remove(&name);
            }
            Ok(valid)
        }
        TermKind::Application { arguments, .. } => {
            for argument in arguments {
                if !collect_free_kvars(argument, kvar_sorts, bound, free)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => Ok(true),
        TermKind::Injection { term, .. } => collect_free_kvars(term, kvar_sorts, bound, free),
        TermKind::Map { entries, rest, .. } => {
            for (key, value) in entries {
                if !collect_free_kvars(key, kvar_sorts, bound, free)?
                    || !collect_free_kvars(value, kvar_sorts, bound, free)?
                {
                    return Ok(false);
                }
            }
            if let Some(rest) = rest {
                collect_free_kvars(rest, kvar_sorts, bound, free)
            } else {
                Ok(true)
            }
        }
        TermKind::List { heads, rest, .. } => {
            for head in heads {
                if !collect_free_kvars(head, kvar_sorts, bound, free)? {
                    return Ok(false);
                }
            }
            if let Some((middle, tails)) = rest {
                if !collect_free_kvars(middle, kvar_sorts, bound, free)? {
                    return Ok(false);
                }
                for tail in tails {
                    if !collect_free_kvars(tail, kvar_sorts, bound, free)? {
                        return Ok(false);
                    }
                }
            }
            Ok(true)
        }
        TermKind::Set { elements, rest, .. } => {
            for element in elements {
                if !collect_free_kvars(element, kvar_sorts, bound, free)? {
                    return Ok(false);
                }
            }
            if let Some(rest) = rest {
                collect_free_kvars(rest, kvar_sorts, bound, free)
            } else {
                Ok(true)
            }
        }
    }
}

fn collect_kvars(
    term: &Term,
    kvar_sorts: &KVarTokens,
    names: &mut BTreeSet<Name>,
) -> HookResult<()> {
    crate::stop::check()?;
    if let Some(name) = read_kvar(term, kvar_sorts) {
        names.insert(name);
        return Ok(());
    }
    if is_opaque(term) {
        return Ok(());
    }
    match term.kind() {
        TermKind::And(left, right) => {
            collect_kvars(left, kvar_sorts, names)?;
            collect_kvars(right, kvar_sorts, names)?;
        }
        TermKind::Application { arguments, .. } => {
            for argument in arguments {
                collect_kvars(argument, kvar_sorts, names)?;
            }
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => {}
        TermKind::Injection { term, .. } => collect_kvars(term, kvar_sorts, names)?,
        TermKind::Map { entries, rest, .. } => {
            for (key, value) in entries {
                collect_kvars(key, kvar_sorts, names)?;
                collect_kvars(value, kvar_sorts, names)?;
            }
            if let Some(rest) = rest {
                collect_kvars(rest, kvar_sorts, names)?;
            }
        }
        TermKind::List { heads, rest, .. } => {
            for head in heads {
                collect_kvars(head, kvar_sorts, names)?;
            }
            if let Some((middle, tails)) = rest {
                collect_kvars(middle, kvar_sorts, names)?;
                for tail in tails {
                    collect_kvars(tail, kvar_sorts, names)?;
                }
            }
        }
        TermKind::Set { elements, rest, .. } => {
            for element in elements {
                collect_kvars(element, kvar_sorts, names)?;
            }
            if let Some(rest) = rest {
                collect_kvars(rest, kvar_sorts, names)?;
            }
        }
    }
    Ok(())
}

fn read_kvar(term: &Term, kvar_sorts: &KVarTokens) -> Option<Name> {
    match term.kind() {
        TermKind::DomainValue { sort, value }
            if sort.arguments().is_empty()
                && sort.as_variable().is_none()
                && kvar_sorts.contains_key(sort.name()) =>
        {
            value.as_utf8().ok().map(Arc::<str>::from)
        }
        TermKind::Injection { term, .. } => read_kvar(term, kvar_sorts),
        _ => None,
    }
}

/// Whether `term`, which [`read_kvar`] reads as no `KVar` token, denotes a KItem that is no
/// `KVar` in every instance: it holds no variable and is constructor-like, so it denotes the one
/// value its normal form names (`TermAttributes::constructor_like`), and neither it nor any
/// term its injections wrap is at a sort hooked `KVAR.KVar` (or at a sort variable), so that
/// value is no token of a `KVar` sort. A term this does not hold of may still be or become a
/// `KVar` (a variable, a function application, an element of a `KVar` sort that is no token),
/// and krust leaves the application unevaluated there.
fn is_no_kvar(term: &Term, kvar_sorts: &KVarTokens) -> bool {
    fn at_kvar_sort(term: &Term, kvar_sorts: &KVarTokens) -> bool {
        let sort = term.sort();
        sort.as_variable().is_some()
            || kvar_sorts.contains_key(sort.name())
            || matches!(term.kind(), TermKind::Injection { term, .. } if at_kvar_sort(term, kvar_sorts))
    }
    let attributes = term.attributes();
    attributes.variables.is_empty()
        && attributes.constructor_like
        && !at_kvar_sort(term, kvar_sorts)
}

/// `term`, a `KVar` token (possibly injected), re-spelled `new` at its own sort, with the kind
/// the definition gives that sort.
fn rename_kvar_token(term: &Term, new: &Name, kvar_sorts: &KVarTokens) -> Option<Term> {
    match term.kind() {
        TermKind::DomainValue { sort, .. }
            if sort.arguments().is_empty() && sort.as_variable().is_none() =>
        {
            let kind = (*kvar_sorts.get(sort.name())?)?;
            Some(Term::domain_value_of(kind, *sort, new.clone()))
        }
        TermKind::Injection {
            source,
            target,
            term,
        } => Some(Term::injection(
            *source,
            *target,
            rename_kvar_token(term, new, kvar_sorts)?,
        )),
        _ => None,
    }
}

fn peel_injections(term: &Term) -> Term {
    let mut term = term;
    // Invariant: each iteration steps to the injected subterm; on exit `term` is not an injection.
    while let TermKind::Injection { term: inner, .. } = term.kind() {
        term = inner;
    }
    term.clone()
}

fn inject_to_sort(term: Term, target: Sort, sorts: &SortGraph) -> Option<Term> {
    let source = term.sort();
    if source == target {
        return Some(term);
    }
    sorts
        .check_subsort(&source, &target)
        .ok()?
        .then(|| Term::injection(source, target, term))
}

#[cfg(test)]
mod tests {
    use std::{sync::Arc, time::Duration};

    use indoc::indoc;
    use k_rust_kore::kore::parser::parse_definition;

    use super::*;
    use crate::{
        builtin::BuiltinError,
        stop::{StopCause, Unwind},
        term::{CollectionSymbols, ListDefinition, MapDefinition, Symbol},
        timeout::{StepTimeoutController, StepTimeoutOptions},
    };

    fn kvar_sort() -> Sort {
        Sort::simple("SortKVar")
    }

    fn exp_sort() -> Sort {
        Sort::simple("SortExp")
    }

    fn val_sort() -> Sort {
        Sort::simple("SortVal")
    }

    fn kvar_sorts() -> KVarTokens {
        KVarTokens::from([("SortKVar".into(), Some(DomainKind::UnknownHook))])
    }

    fn sort_graph() -> SortGraph {
        let mut graph = SortGraph::default();
        graph.insert("SortKVar", ["SortKVar".into()]);
        graph.insert("SortVal", ["SortVal".into()]);
        graph.insert(
            "SortExp",
            ["SortExp".into(), "SortKVar".into(), "SortVal".into()],
        );
        graph.insert(
            "SortKItem",
            [
                "SortKItem".into(),
                "SortExp".into(),
                "SortKVar".into(),
                "SortVal".into(),
            ],
        );
        graph
    }

    fn kvar(name: &str) -> Term {
        Term::raw_domain_value(kvar_sort(), name)
    }

    fn exp_var(name: &str) -> Term {
        Term::injection(kvar_sort(), exp_sort(), kvar(name))
    }

    fn lambda(name: &str, body: Term) -> Term {
        let mut symbol = Symbol::constructor("lambda", vec![kvar_sort(), exp_sort()], val_sort());
        symbol.attributes.binder = true;
        Term::application(Arc::new(symbol), Vec::new(), vec![kvar(name), body])
    }

    fn apply(left: Term, right: Term) -> Term {
        Term::application(
            Arc::new(Symbol::constructor(
                "apply",
                vec![exp_sort(), exp_sort()],
                exp_sort(),
            )),
            Vec::new(),
            vec![left, right],
        )
    }

    fn test_map_definition() -> Arc<MapDefinition> {
        Arc::new(MapDefinition {
            symbols: CollectionSymbols {
                unit: "map-unit".into(),
                element: "map-element".into(),
                concat: "map-concat".into(),
            },
            key_sort: Sort::simple("SortExp"),
            value_sort: Sort::simple("SortExp"),
            map_sort: "SortMap".into(),
            map_kind: crate::term::CollectionSortKind::Library,
        })
    }

    /// Only `SortInt` is KVar-free; every other sort, declared here or not, may contain a KVar.
    fn facts() -> KVarSorts {
        KVarSorts {
            tokens: kvar_sorts(),
            kvar_free: BTreeSet::from(["SortInt".into()]),
        }
    }

    /// `body[replacement / target]` in a default-mode run, which takes `variable-last` of
    /// substitution-variable-position (kk:t476-substitution-capture-aware) where its readings
    /// part, and gives that reading's value.
    fn run(body: Term, replacement: Term, target: Term) -> BuiltinResult {
        let _run = crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        subst_one(&[body, replacement, target], &facts(), &sort_graph()).unwrap()
    }

    fn int_sort() -> Sort {
        Sort::simple("SortInt")
    }

    fn function(name: &str, argument: Sort, result: Sort) -> Arc<Symbol> {
        let mut symbol = Symbol::constructor(name, vec![argument], result);
        symbol
            .attributes
            .set_symbol_type(crate::term::SymbolType::Function(
                crate::term::FunctionType::Total,
            ));
        Arc::new(symbol)
    }

    fn plus(left: Term, right: Term) -> Term {
        Term::application(
            Arc::new(Symbol::constructor(
                "plus",
                vec![exp_sort(), int_sort()],
                exp_sort(),
            )),
            Vec::new(),
            vec![left, right],
        )
    }

    fn variable(name: &str, sort: Sort) -> Term {
        Term::variable(crate::term::Variable::new(name, sort))
    }

    #[test]
    fn replaces_free_kvars_and_preserves_absent_terms() {
        assert_eq!(
            run(kvar("x"), kvar("y"), kvar("x")),
            BuiltinResult::Value(kvar("y"))
        );
        assert_eq!(
            run(kvar("z"), kvar("y"), kvar("x")),
            BuiltinResult::Value(kvar("z"))
        );
    }

    #[test]
    fn respects_shadowing_and_avoids_capture() {
        let shadowed = lambda("x", exp_var("x"));
        assert_eq!(
            run(shadowed.clone(), kvar("y"), kvar("x")),
            BuiltinResult::Value(shadowed)
        );

        assert_eq!(
            run(lambda("y", exp_var("x")), kvar("y"), kvar("x")),
            BuiltinResult::Value(lambda("y0", exp_var("y")))
        );
        assert_eq!(
            run(lambda("y", exp_var("x")), kvar("y0"), kvar("x")),
            BuiltinResult::Value(lambda("y", exp_var("y0")))
        );
    }

    #[test]
    fn renames_only_occurrences_owned_by_the_conflicting_binder() {
        let body = lambda(
            "y",
            apply(exp_var("x"), lambda("y", apply(exp_var("y"), exp_var("x")))),
        );
        let expected = lambda(
            "y0",
            apply(
                exp_var("y"),
                lambda("y1", apply(exp_var("y1"), exp_var("y"))),
            ),
        );
        assert_eq!(
            run(body, kvar("y"), kvar("x")),
            BuiltinResult::Value(expected)
        );
    }

    /// `substitution.md` fixes no names for the binders a substitution traverses, so every
    /// `substOne` into a term holding an application of a `binder` production is `fresh-name`,
    /// whether or not the substitution renames a variable (here the target `x` is not even free);
    /// a term without one is determined.
    #[test]
    fn substitution_into_a_term_holding_a_binder_is_fresh_name() {
        let class = |body: Term| {
            crate::builtin::chosen_value(
                "SUBSTITUTION.substOne",
                &[body, exp_var("v"), kvar("x")],
                crate::builtin::HookOutcome::Unknown,
                false,
            )
            .map(|chosen| chosen.class)
        };
        assert_eq!(
            class(lambda("y", exp_var("y"))),
            Some(crate::builtin::ChosenClass::FreshName)
        );
        assert_eq!(
            class(apply(
                exp_var("x"),
                Term::injection(val_sort(), exp_sort(), lambda("x", exp_var("x")))
            )),
            Some(crate::builtin::ChosenClass::FreshName)
        );
        assert_eq!(class(apply(exp_var("x"), exp_var("z"))), None);
        assert_eq!(class(exp_var("x")), None);
    }

    #[test]
    fn handles_closed_replacements_and_distinct_nested_binders() {
        let closed = lambda("z", exp_var("z"));
        let body = lambda("y", exp_var("x"));
        assert_eq!(
            run(body, closed.clone(), kvar("x")),
            BuiltinResult::Value(lambda("y", Term::injection(val_sort(), exp_sort(), closed)))
        );

        let colliding = lambda("x", lambda("y", apply(exp_var("x"), exp_var("y"))));
        assert_eq!(
            run(lambda("y", exp_var("q")), colliding, kvar("q")),
            BuiltinResult::Value(lambda(
                "y",
                Term::injection(
                    val_sort(),
                    exp_sort(),
                    lambda("x", lambda("y0", apply(exp_var("x"), exp_var("y0"))))
                )
            ))
        );

        let replacement = apply(exp_var("y"), exp_var("z"));
        let body = lambda("y", lambda("z", exp_var("x")));
        let expected = lambda("y0", lambda("z1", replacement.clone()));
        assert_eq!(
            run(body, replacement, kvar("x")),
            BuiltinResult::Value(expected)
        );
    }

    #[test]
    fn aligns_replacements_to_the_occurrence_sort() {
        let replacement = Term::injection(
            val_sort(),
            Sort::simple("SortKItem"),
            lambda("z", exp_var("z")),
        );
        let expected = Term::injection(val_sort(), exp_sort(), lambda("z", exp_var("z")));
        assert_eq!(
            run(exp_var("x"), replacement, kvar("x")),
            BuiltinResult::Value(expected)
        );
        assert_eq!(
            run(
                kvar("x"),
                Term::injection(kvar_sort(), Sort::simple("SortKItem"), kvar("y")),
                kvar("x")
            ),
            BuiltinResult::Value(kvar("y"))
        );
    }

    fn exp_lambda(name: &str, body: Term) -> Term {
        Term::injection(val_sort(), exp_sort(), lambda(name, body))
    }

    #[test]
    fn renames_the_two_sides_of_a_repeated_conjunct_alike() {
        // `y` is free in the replacement, so the binder `y` is renamed; the conjunct is one
        // value and must stay one value.
        let side = exp_lambda("y", exp_var("x"));
        let renamed = exp_lambda("y0", exp_var("y"));
        assert_eq!(
            run(Term::and(side.clone(), side), kvar("y"), kvar("x")),
            BuiltinResult::Value(Term::and(renamed.clone(), renamed))
        );
        // The replacement's own binder `y` lands under the body's binder `y` and is renamed
        // apart: once, for both copies of the repeated conjunct.
        let identity = exp_lambda("y", exp_var("y"));
        let renamed = exp_lambda("y0", exp_var("y0"));
        assert_eq!(
            run(
                lambda("y", exp_var("x")),
                Term::and(identity.clone(), identity),
                kvar("x")
            ),
            BuiltinResult::Value(lambda("y", Term::and(renamed.clone(), renamed)))
        );
    }

    #[test]
    fn does_not_merge_distinct_conjuncts_the_substitution_identifies() {
        // `\and(x, y)` denotes no value (distinct tokens); `x := y` must not make it `y`.
        assert_eq!(
            run(Term::and(exp_var("x"), exp_var("y")), kvar("y"), kvar("x")),
            BuiltinResult::Bottom(Undefinedness::Stated)
        );
        // With an opaque `Int` the sides share a value for no instance before the substitution
        // and for `N = M` after it, so the call has no value it could return.
        let (n, m) = (variable("N", int_sort()), variable("M", int_sort()));
        assert_eq!(
            run(
                Term::and(plus(exp_var("x"), n.clone()), plus(exp_var("y"), m.clone())),
                kvar("y"),
                kvar("x")
            ),
            BuiltinResult::NotApplicable
        );
        // Where the target does not occur the conjunction is kept.
        let untouched = Term::and(plus(exp_var("z"), n), plus(exp_var("y"), m));
        assert_eq!(
            run(untouched.clone(), kvar("y"), kvar("x")),
            BuiltinResult::Value(untouched)
        );
        // A replacement conjunction whose distinct sides would be renamed apart.
        assert_eq!(
            run(
                lambda("y", exp_var("x")),
                Term::and(exp_lambda("y", exp_var("y")), exp_lambda("y", exp_var("z"))),
                kvar("x")
            ),
            BuiltinResult::NotApplicable
        );
    }

    #[test]
    fn traverses_maps_lists_and_sets() {
        let map_definition = test_map_definition();
        let list_definition = Arc::new(ListDefinition {
            symbols: CollectionSymbols {
                unit: "list-unit".into(),
                element: "list-element".into(),
                concat: "list-concat".into(),
            },
            element_sort: Sort::simple("SortExp"),
            list_sort: "SortList".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let map = Term::map(
            map_definition.clone(),
            vec![(exp_var("z"), exp_var("x"))],
            Some(exp_var("x")),
        );
        let list = Term::list(
            list_definition.clone(),
            vec![exp_var("x")],
            Some((exp_var("x"), vec![exp_var("x")])),
        );
        let set = Term::set(
            list_definition.clone(),
            vec![exp_var("x")],
            Some(exp_var("x")),
        );
        assert_eq!(
            run(map, kvar("y"), kvar("x")),
            BuiltinResult::Value(Term::map(
                map_definition,
                vec![(exp_var("z"), exp_var("y"))],
                Some(exp_var("y"))
            ))
        );
        assert_eq!(
            run(list, kvar("y"), kvar("x")),
            BuiltinResult::Value(Term::list(
                list_definition.clone(),
                vec![exp_var("y")],
                Some((exp_var("y"), vec![exp_var("y")]))
            ))
        );
        assert_eq!(
            run(set, kvar("y"), kvar("x")),
            BuiltinResult::Value(Term::set(
                list_definition,
                vec![exp_var("y")],
                Some(exp_var("y"))
            ))
        );
    }

    #[test]
    fn returns_bottom_when_substitution_duplicates_a_map_key() {
        let definition = test_map_definition();
        let map = Term::map(
            definition,
            vec![(exp_var("x"), exp_var("a")), (exp_var("y"), exp_var("b"))],
            None,
        );

        assert_eq!(
            run(map, kvar("y"), kvar("x")),
            BuiltinResult::Bottom(Undefinedness::Stated)
        );
    }

    #[test]
    fn returns_bottom_when_substitution_duplicates_a_set_element() {
        let definition = Arc::new(ListDefinition {
            symbols: CollectionSymbols {
                unit: "set-unit".into(),
                element: "set-element".into(),
                concat: "set-concat".into(),
            },
            element_sort: Sort::simple("SortExp"),
            list_sort: "SortSet".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let set = Term::set(definition, vec![exp_var("x"), exp_var("y")], None);

        assert_eq!(
            run(set, kvar("y"), kvar("x")),
            BuiltinResult::Bottom(Undefinedness::Stated)
        );
    }

    #[test]
    fn rejects_a_changed_map_key_with_unresolved_equality() {
        let definition = test_map_definition();
        let symbolic_key = Term::variable(crate::term::Variable::new("KEY", exp_sort()));
        let map = Term::map(
            definition,
            vec![(exp_var("x"), exp_var("a")), (symbolic_key, exp_var("b"))],
            None,
        );

        assert_eq!(run(map, kvar("y"), kvar("x")), BuiltinResult::NotApplicable);
    }

    #[test]
    fn preserves_distinct_constructor_like_map_keys() {
        let definition = test_map_definition();
        let map = Term::map(
            definition.clone(),
            vec![(exp_var("x"), exp_var("a")), (exp_var("y"), exp_var("b"))],
            None,
        );
        let expected = Term::map(
            definition,
            vec![(exp_var("z"), exp_var("a")), (exp_var("y"), exp_var("b"))],
            None,
        );

        assert_eq!(
            run(map, kvar("z"), kvar("x")),
            BuiltinResult::Value(expected)
        );
    }

    #[test]
    fn rejects_a_changed_map_key_with_a_symbolic_remainder() {
        let definition = test_map_definition();
        let symbolic_rest =
            Term::variable(crate::term::Variable::new("REST", Sort::simple("SortMap")));
        let map = Term::map(
            definition,
            vec![(exp_var("x"), exp_var("a"))],
            Some(symbolic_rest),
        );

        assert_eq!(run(map, kvar("y"), kvar("x")), BuiltinResult::NotApplicable);
    }

    #[test]
    fn rejects_malformed_or_symbolic_inputs_without_partial_substitution() {
        let malformed_shape = {
            let mut symbol = Symbol::constructor("bad-binder", vec![kvar_sort()], val_sort());
            symbol.attributes.binder = true;
            Term::application(Arc::new(symbol), Vec::new(), vec![kvar("x")])
        };
        assert_eq!(
            run(malformed_shape, kvar("y"), kvar("x")),
            BuiltinResult::NotApplicable
        );
        let malformed_declaration = {
            let mut symbol =
                Symbol::constructor("bad-binder", vec![exp_sort(), exp_sort()], val_sort());
            symbol.attributes.binder = true;
            Term::application(
                Arc::new(symbol),
                Vec::new(),
                vec![apply(exp_var("x"), exp_var("x")), exp_var("x")],
            )
        };
        assert_eq!(
            run(malformed_declaration, kvar("y"), kvar("x")),
            BuiltinResult::NotApplicable
        );
        assert_eq!(
            run(
                kvar("x"),
                kvar("y"),
                Term::variable(crate::term::Variable::new("X", kvar_sort()))
            ),
            BuiltinResult::NotApplicable
        );
    }

    #[test]
    fn stays_unevaluated_when_an_opaque_subterm_may_contain_a_kvar() {
        let symbolic_exp = variable("X", exp_sort());
        assert_eq!(
            run(symbolic_exp.clone(), kvar("v"), kvar("x")),
            BuiltinResult::NotApplicable
        );
        assert_eq!(
            run(variable("X", kvar_sort()), kvar("v"), kvar("x")),
            BuiltinResult::NotApplicable
        );
        assert_eq!(
            run(
                lambda("y", exp_var("x")),
                variable("R", exp_sort()),
                kvar("x")
            ),
            BuiltinResult::NotApplicable
        );
        let f = function("f", exp_sort(), exp_sort());
        assert_eq!(
            run(
                Term::application(f, Vec::new(), vec![exp_var("x")]),
                kvar("v"),
                kvar("x")
            ),
            BuiltinResult::NotApplicable
        );
        let map = Term::map(
            test_map_definition(),
            vec![(exp_var("z"), exp_var("a"))],
            Some(variable("REST", Sort::simple("SortMap"))),
        );
        assert_eq!(run(map, kvar("v"), kvar("x")), BuiltinResult::NotApplicable);
    }

    #[test]
    fn copies_opaque_subterms_of_kvar_free_sorts_verbatim() {
        let n = variable("N", int_sort());
        assert_eq!(
            run(
                lambda("y", plus(exp_var("x"), n.clone())),
                kvar("v"),
                kvar("x")
            ),
            BuiltinResult::Value(lambda("y", plus(exp_var("v"), n)))
        );
        let g_of_x = Term::application(
            function("g", exp_sort(), int_sort()),
            Vec::new(),
            vec![exp_var("x")],
        );
        assert_eq!(
            run(plus(exp_var("x"), g_of_x.clone()), kvar("v"), kvar("x")),
            BuiltinResult::Value(plus(exp_var("v"), g_of_x))
        );
    }

    #[test]
    fn computes_the_sorts_that_may_contain_a_kvar() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                hooked-sort SortKVar{} [hook{}("KVAR.KVar"), hasDomainValues{}()]
                sort SortExp{} []
                sort SortWrap{} []
                sort SortInt{} []
                sort SortIntBox{} []
                sort SortBox{S} []
                symbol inj{From, To}(From) : To [sortInjection{}()]
                symbol wrap{}(SortExp{}) : SortWrap{} [constructor{}()]
                symbol intBox{}(SortInt{}) : SortIntBox{} [constructor{}()]
                symbol box{S}(S) : SortBox{S} [constructor{}()]
                symbol g{}(SortExp{}) : SortInt{} [function{}(), total{}()]
                axiom{R}
                    \exists{R}(
                        Val:SortExp{},
                        \equals{SortExp{}, R}(
                            Val:SortExp{},
                            inj{SortKVar{}, SortExp{}}(From:SortKVar{})
                        )
                    )
                    [subsort{SortKVar{}, SortExp{}}()]
            endmodule []
        "#})
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let facts = definition.kvar_sorts();
        assert_eq!(
            facts.tokens,
            KVarTokens::from([("SortKVar".into(), Some(DomainKind::UnknownHook))])
        );
        assert_eq!(
            facts.kvar_free,
            BTreeSet::from(["SortInt".into(), "SortIntBox".into()])
        );
        for sort in [
            "SortKVar",
            "SortExp",
            "SortWrap",
            "SortBox",
            "SortUndeclared",
        ] {
            assert!(facts.may_contain_kvar(&Sort::simple(sort)), "{sort}");
        }
        assert!(facts.may_contain_kvar(&Sort::variable("S")));
        assert!(std::ptr::eq(facts, definition.kvar_sorts()));
    }

    #[test]
    fn enforces_subst_one_arity_and_keeps_subst_many_unsupported() {
        let arguments = [kvar("x"), kvar("y")];
        assert_eq!(
            evaluate("SUBSTITUTION.substOne", &arguments, None),
            Err(BuiltinError::WrongArity {
                hook: "SUBSTITUTION.substOne".into(),
                expected: 3,
                actual: 2,
            }
            .into())
        );
        assert_eq!(
            evaluate("SUBSTITUTION.substMany", &arguments, None),
            Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::NotImplemented
            ))
        );
    }

    #[test]
    fn evaluates_subst_one_with_definition_metadata() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                hooked-sort SortKVar{} [hook{}("KVAR.KVar"), hasDomainValues{}()]
                hooked-symbol substOne{}(SortKVar{}, SortKVar{}, SortKVar{}) : SortKVar{}
                    [function{}(), total{}(), hook{}("SUBSTITUTION.substOne")]
            endmodule []
        "#})
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let application = Term::application(
            definition.symbols()["substOne"].clone(),
            Vec::new(),
            vec![kvar("x"), kvar("y"), kvar("x")],
        );

        // `x[y / x]` is `y` under `variable-last`, which a default-mode run takes and records.
        let scope = crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        assert_eq!(
            crate::builtin::evaluate_in_definition(&application, &definition),
            Ok(Ok(BuiltinResult::Value(kvar("y"))))
        );
        assert_eq!(scope.readings(), vec![POSITION_VARIABLE_LAST]);
    }

    /// `x[y / lambda y . y]`, whose `B` is no `KVar` in any instance, is the uncovered argument
    /// of kk:t476-substitution-capture-aware (7) under `variable-last`, where
    /// substitution-uncovered-argument's default `uncovered-no-value` (KCore's rel58) gives no
    /// value. Under `variable-first` `y` is the `KVar`, replaced by `B`, which gives `x`, so the
    /// value rests on substitution-variable-position too: a default-mode run takes both
    /// defaults, records them and gives `\bottom`; a strict run stops at
    /// substitution-uncovered-argument. Where `A` is no `KVar` either
    /// (`x[lambda y . y / lambda y . y]`) both readings of the position meet an uncovered
    /// argument, and only substitution-uncovered-argument is read. A `B` that is a variable may
    /// be a `KVar`, and the application is left unevaluated, reading nothing. Moved: krust left
    /// the first unevaluated, an answer `uncovered-rest` admitted; then, from KCore's rel58, it
    /// refused it in every mode naming ticket krust-rel58-pending-substitution-uncovered-argument
    /// (cause: the ticket's follow-up computes the default's value).
    #[test]
    fn a_substitution_for_no_kvar_has_no_value_under_the_recorded_default() {
        use crate::open_point::ReadingMode;
        let closed = Term::injection(val_sort(), exp_sort(), lambda("y", exp_var("y")));
        let no_value = BuiltinResult::Bottom(Undefinedness::Stated);
        assert_eq!(
            in_mode(ReadingMode::Strict, &exp_var("x"), &kvar("y"), &closed),
            Err(UNCOVERED_ARGUMENT)
        );
        assert_eq!(
            in_mode(ReadingMode::Default, &exp_var("x"), &kvar("y"), &closed),
            Ok((
                no_value.clone(),
                vec![UNCOVERED_NO_VALUE, POSITION_VARIABLE_LAST]
            ))
        );
        assert_eq!(
            in_mode(ReadingMode::Strict, &exp_var("x"), &closed, &closed),
            Err(UNCOVERED_ARGUMENT)
        );
        assert_eq!(
            in_mode(ReadingMode::Default, &exp_var("x"), &closed, &closed),
            Ok((no_value, vec![UNCOVERED_NO_VALUE]))
        );
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                in_mode(mode, &exp_var("x"), &kvar("y"), &variable("B", kvar_sort())),
                Ok((BuiltinResult::NotApplicable, Vec::new())),
                "{mode:?}"
            );
        }
    }

    /// `x[y / x]` is `y` under `variable-last` and `x` under `variable-first`
    /// (kk:t476-substitution-capture-aware (6)): a strict run stops at
    /// substitution-variable-position, and a default-mode run takes `variable-last`, records it
    /// and gives `y`. `x[lambda y . y / x]`, whose `A` is no `KVar`, is `variable-first`'s
    /// uncovered argument (7), where substitution-uncovered-argument's default
    /// `uncovered-no-value` gives no value, so the readings part there too. They agree, and
    /// nothing is read, where `A` is `B` (`x[x / x]`) and where neither occurs free in `T`
    /// (`(lambda x . x)[y / x]`, and `w[y / x]`).
    #[test]
    fn the_variable_position_is_read_where_its_readings_part() {
        use crate::builtin::open_point_scopes::assert_reads;
        use crate::open_point::ReadingMode;
        assert_reads(
            VARIABLE_POSITION,
            POSITION_VARIABLE_LAST.reading,
            &BuiltinResult::Value(kvar("y")),
            || subst_one(&[kvar("x"), kvar("y"), kvar("x")], &facts(), &sort_graph()),
        );
        let closed = Term::injection(val_sort(), exp_sort(), lambda("y", exp_var("y")));
        assert_reads(
            VARIABLE_POSITION,
            POSITION_VARIABLE_LAST.reading,
            &BuiltinResult::Value(closed.clone()),
            || {
                subst_one(
                    &[exp_var("x"), closed.clone(), kvar("x")],
                    &facts(),
                    &sort_graph(),
                )
            },
        );
        for (body, replacement) in [
            (exp_var("x"), kvar("x")),
            (lambda("x", exp_var("x")), kvar("y")),
            (exp_var("w"), kvar("y")),
        ] {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, &body, &replacement, &kvar("x")),
                    Ok((BuiltinResult::Value(body.clone()), Vec::new())),
                    "{body:?}[{replacement:?} / x], {mode:?}"
                );
            }
        }
    }

    #[test]
    fn observes_the_active_step_deadline() {
        let controller = StepTimeoutController::new(StepTimeoutOptions {
            manual: Some(Duration::ZERO),
            moving_average: false,
        });
        let _timer = controller.begin_step();
        match subst_one(&[kvar("x"), kvar("y"), kvar("x")], &facts(), &sort_graph()) {
            Err(Unwind::Stop(stop)) => {
                assert!(matches!(stop.into_cause(), StopCause::Deadline(..)))
            }
            other => panic!("{other:?}"),
        }
    }

    /// `let K = E in B`, kk:t796-binder-middle-nonterminals' production
    /// `syntax Exp ::= "let" KVar "=" Exp "in" Exp [binder]`: a binder of three nonterminals,
    /// `E` its middle one.
    fn let_in(name: &str, middle: Term, body: Term) -> Term {
        let mut symbol =
            Symbol::constructor("let", vec![kvar_sort(), exp_sort(), exp_sort()], exp_sort());
        symbol.attributes.binder = true;
        Term::application(Arc::new(symbol), Vec::new(), vec![kvar(name), middle, body])
    }

    fn in_mode(
        mode: crate::open_point::ReadingMode,
        body: &Term,
        replacement: &Term,
        target: &Term,
    ) -> Result<(BuiltinResult, Vec<ParameterReading>), OpenPoint> {
        crate::builtin::open_point_scopes::in_mode(mode, || {
            subst_one(
                &[body.clone(), replacement.clone(), target.clone()],
                &facts(),
                &sort_graph(),
            )
        })
    }

    /// `(let x = x in x)[y / x]`: the middle `x` lies outside the bound term, so it is free and
    /// replaced, and the last one bound and kept. Which argument is the KVar decides the value
    /// (`variable-first` replaces `y`, which does not occur, and gives the term unchanged): a
    /// default-mode run takes `variable-last` of binder-middle-variable-position and of
    /// substitution-variable-position, on which it rests, records both and gives
    /// `let x = y in x`; a strict run stops at binder-middle-variable-position.
    #[test]
    fn a_middle_occurrence_is_replaced_under_the_recorded_variable_position() {
        use crate::open_point::ReadingMode;
        let both = vec![VARIABLE_LAST, POSITION_VARIABLE_LAST];
        let body = let_in("x", exp_var("x"), exp_var("x"));
        let expected = BuiltinResult::Value(let_in("x", exp_var("y"), exp_var("x")));
        assert_eq!(
            in_mode(ReadingMode::Strict, &body, &kvar("y"), &kvar("x")),
            Err(MIDDLE_VARIABLE_POSITION)
        );
        assert_eq!(
            in_mode(ReadingMode::Default, &body, &kvar("y"), &kvar("x")),
            Ok((expected, both.clone()))
        );
        // `variable-first`'s KVar in a middle nonterminal reads the point too, where
        // `variable-last`'s does not occur: `(let x = y in x)[y / z]` is unchanged under
        // `variable-last` and replaces the middle `y` by `z` under `variable-first`.
        let body = let_in("x", exp_var("y"), exp_var("x"));
        assert_eq!(
            in_mode(ReadingMode::Strict, &body, &kvar("y"), &kvar("z")),
            Err(MIDDLE_VARIABLE_POSITION)
        );
        assert_eq!(
            in_mode(ReadingMode::Default, &body, &kvar("y"), &kvar("z")),
            Ok((BuiltinResult::Value(body.clone()), both))
        );
    }

    /// Where neither candidate KVar occurs in a middle nonterminal, the middle is the same under
    /// every reading, and the value rests on no question of binder-middle-variable-position:
    /// no reading of it is taken and a strict run does not stop at it (nor at
    /// substitution-variable-position, whose `KVar`s occur free nowhere there). A binder of two
    /// nonterminals has no middle one and never reads the point; `(lambda y . x)[v / x]` reads
    /// substitution-variable-position alone, its `x` free.
    #[test]
    fn a_middle_holding_neither_candidate_reads_no_variable_position() {
        use crate::open_point::ReadingMode;
        let body = let_in("x", exp_var("w"), exp_var("x"));
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                in_mode(mode, &body, &kvar("y"), &kvar("z")),
                Ok((BuiltinResult::Value(body.clone()), Vec::new())),
                "{mode:?}"
            );
        }
        let lambda_body = lambda("y", exp_var("x"));
        assert_eq!(
            in_mode(ReadingMode::Strict, &lambda_body, &kvar("v"), &kvar("x")),
            Err(VARIABLE_POSITION)
        );
        assert_eq!(
            in_mode(ReadingMode::Default, &lambda_body, &kvar("v"), &kvar("x")),
            Ok((
                BuiltinResult::Value(lambda("y", exp_var("v"))),
                vec![POSITION_VARIABLE_LAST]
            ))
        );
    }

    /// `(let y = x in y)[y / x]`, the capture case of kk:t796-binder-middle-nonterminals' point
    /// middle-scope: the replacement `y` lands in the middle nonterminal and holds the binder's
    /// bound variable free. The middle lies outside the bound term, so that `y` stays free and
    /// nothing is renamed: the settled point's value under `variable-last` is `let y = y in y`,
    /// and middle-scope has no reading to record. The value still rests on
    /// binder-middle-variable-position (`variable-first` leaves the term unchanged): a
    /// default-mode run records `variable-last` and gives that value, a strict run stops at that
    /// point. Moved: the default-mode run recorded binder-middle-capture's `rest` and left the
    /// application unevaluated; then, from KCore's rel51, it refused naming ticket
    /// krust-rel51-pending-binder-middle-capture (cause: rel51 dropped that row, the point
    /// settled by its text).
    #[test]
    fn a_middle_capture_keeps_the_inserted_variable_free() {
        use crate::open_point::ReadingMode;
        let both = vec![VARIABLE_LAST, POSITION_VARIABLE_LAST];
        let body = let_in("y", exp_var("x"), exp_var("y"));
        assert_eq!(
            in_mode(ReadingMode::Strict, &body, &kvar("y"), &kvar("x")),
            Err(MIDDLE_VARIABLE_POSITION)
        );
        assert_eq!(
            in_mode(ReadingMode::Default, &body, &kvar("y"), &kvar("x")),
            Ok((
                BuiltinResult::Value(let_in("y", exp_var("y"), exp_var("y"))),
                both.clone()
            ))
        );
        // A free `x` in the last nonterminal too: there the inserted `y` would be captured, so
        // the bound variable is renamed in the declaration and the last nonterminal, and the
        // middle's inserted `y` stays free.
        let body = let_in("y", exp_var("x"), exp_var("x"));
        assert_eq!(
            in_mode(ReadingMode::Default, &body, &kvar("y"), &kvar("x")),
            Ok((
                BuiltinResult::Value(let_in("y0", exp_var("y"), exp_var("y"))),
                both.clone()
            ))
        );
        // The bound variable as the target itself: the middle `x` is free and replaced by `x`,
        // the last `x` bound and kept, so the term is unchanged. Each reading gives that term,
        // but the point's site test counts every middle occurrence, so a strict run stops here
        // too; substitution-variable-position's readings do not part (`V` is `X`).
        let body = let_in("x", exp_var("x"), exp_var("x"));
        assert_eq!(
            in_mode(ReadingMode::Strict, &body, &kvar("x"), &kvar("x")),
            Err(MIDDLE_VARIABLE_POSITION)
        );
        assert_eq!(
            in_mode(ReadingMode::Default, &body, &kvar("x"), &kvar("x")),
            Ok((BuiltinResult::Value(body.clone()), vec![VARIABLE_LAST]))
        );
        // A replacement holding the bound variable only bound, or a middle where the target
        // does not occur free, is no capture.
        let body = let_in("y", exp_var("x"), exp_var("y"));
        let closed = Term::injection(val_sort(), exp_sort(), lambda("y", exp_var("y")));
        assert_eq!(
            in_mode(ReadingMode::Default, &body, &closed, &kvar("x")),
            Ok((
                BuiltinResult::Value(let_in("y", closed.clone(), exp_var("y"))),
                vec![VARIABLE_LAST, POSITION_VARIABLE_LAST]
            ))
        );
    }
}

#[cfg(test)]
#[path = "substitution_properties.rs"]
mod properties;
