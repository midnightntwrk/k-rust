//! Sound guarded incremental critical-pair checking (`CheckScope::All`) and `GroundInstance`
//! reuse across a baseline definition and a mutant definition derived from it.
//!
//! # Soundness contract
//!
//! [`BaselineConfluenceCache`] is built only from a baseline [`CheckScope::All`] run that:
//! - ran without cache bypass hooks (`!is_cache_bypassed()`),
//! - encountered zero condition stack stops and zero host stops,
//! - proposed zero witness equations (`WitnessPass::NotProposed`),
//! - emitted zero [`crate::path_facts::PathFact`]s into the load run record, and
//! - has no `Variable`- or `And`-indexed equations in `function_theory`, `simplification_theory`,
//!   or `ceil_theory`.
//!
//! On a mutant definition, [`BaselineConfluenceCache::prepare_reuse`] verifies global invariants
//! (identical `sorts`, `sort_graph`, `overloads`, `symbols::Sorts::of`, `conditions::memberships`,
//! `predicate_simplification_theory`, evaluated hooks, non-symbol theory buckets, and immutable
//! symbol signatures/roles/hooks/collections/constructors). Any mismatch returns `None` and the
//! caller falls back to full [`CheckScope::All`].
//!
//! When global invariants hold, a reverse-reachability fixpoint over
//! `function_theory ∪ simplification_theory ∪ ceil_theory ∪ overload_families ∪
//! predicate_simplification_theory` computes `dirty_symbols` from:
//! - every symbol whose `SymbolAttributes`, `value_production` flag, or `non_executable` status
//!   differs from the baseline, and
//! - every symbol whose bucket in `function_theory` (executable or symbolic),
//!   `simplification_theory`, or `ceil_theory` differs from the baseline.
//!
//! Any executable equation mentioning no symbol in `dirty_symbols` is *clean*: its own rule and
//! every rule, symbol attribute, and overload member reachable from it are byte-for-byte
//! identical to the baseline. Consequently:
//! 1. **Clean pair verdicts**: any pair `(first, second)` where both equations are clean reuses
//!    the baseline's exact outcome (including tallies and canonicalized `UnjoinedPair`, with
//!    `first`/`second` remapped to the mutant's `Arc<RewriteRule>` pointers).
//! 2. **LHS-only `NoOverlap` fast-path**: even for dirty pairs (for example when a core utility
//!    function is mutated or `total`/`functional` claims are withdrawn), unification reads only
//!    `(lhs1, lhs2, position, lifting, sort_graph, overloads, families, head_role)`. Under the
//!    global invariants and verified identical stage-1 `Families`, a structural LHS key that had
//!    zero unifiers and zero deferred shapes on the baseline is guaranteed to have no overlap on
//!    the mutant.
//! 3. **`GroundInstance` reuse**: in `data_term`, clean unjoined pairs reuse the baseline's
//!    `Option<GroundInstance>` whenever every symbol whose `value_claims().admit` changed is
//!    inside `dirty_symbols` and non-symbol tainted indexes are unchanged.
//!
//! If stage 1 changes any overload family's confluence flag, or any live stage-2 dirty pair
//! proposes a witness equation, the incremental pass aborts and falls back to full
//! [`CheckScope::All`].

use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    sync::{Arc, OnceLock},
};

use k_rust_kore::kore::ast::{KoreString, Pattern as KorePattern};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::{
    condition::Condition,
    data_term::GroundInstance,
    definition::{BackendDefinition, FiniteConstructorDomain, OverloadGraph, SortInfo},
    matching::SortGraph,
    rule::{
        ClassifiedAxiom, Predicate, PredicateRewriteRule, PredicateTheory, RewriteRule, RuleRhs,
        TermIndex, Theory,
    },
    term::{HeadRole, Name, Sort, Sorts, Symbol, Term, TermKind, Variable},
};

use super::{
    Checked, UnjoinedPair, WitnessPass, conditions, is_cache_bypassed, symbols, unify::Families,
};

/// Structural representation of a `Term` ignoring `SymbolAttributes` (which may change when
/// `total`/`functional` claims are withdrawn, while `head_role`, signature, hooks, collections,
/// `sort_graph`, `overloads`, and `Families` are held globally invariant).
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum LhsKey {
    Variable(Variable),
    DomainValue {
        sort: Sort,
        value: KoreString,
    },
    Injection {
        source: Sort,
        target: Sort,
        term: Box<LhsKey>,
    },
    Application {
        symbol: Name,
        sort_arguments: Sorts,
        arguments: Vec<LhsKey>,
    },
    And(Box<LhsKey>, Box<LhsKey>),
    Map {
        sort: Name,
        element: Name,
        concat: Name,
        unit: Name,
        entries: Vec<(LhsKey, LhsKey)>,
        rest: Option<Box<LhsKey>>,
    },
    List {
        sort: Name,
        element: Name,
        concat: Name,
        unit: Name,
        heads: Vec<LhsKey>,
        rest: Option<(Box<LhsKey>, Vec<LhsKey>)>,
    },
    Set {
        sort: Name,
        element: Name,
        concat: Name,
        unit: Name,
        elements: Vec<LhsKey>,
        rest: Option<Box<LhsKey>>,
    },
}

impl LhsKey {
    pub(crate) fn of(term: &Term) -> Self {
        match term.kind() {
            TermKind::Variable(variable) => Self::Variable(variable.clone()),
            TermKind::DomainValue { sort, value } => Self::DomainValue {
                sort: *sort,
                value: value.clone(),
            },
            TermKind::Injection {
                source,
                target,
                term,
            } => Self::Injection {
                source: *source,
                target: *target,
                term: Box::new(Self::of(term)),
            },
            TermKind::Application {
                symbol,
                sort_arguments,
                arguments,
            } => Self::Application {
                symbol: symbol.name.clone(),
                sort_arguments: *sort_arguments,
                arguments: arguments.iter().map(Self::of).collect(),
            },
            TermKind::And(left, right) => {
                Self::And(Box::new(Self::of(left)), Box::new(Self::of(right)))
            }
            TermKind::Map {
                definition,
                entries,
                rest,
            } => Self::Map {
                sort: definition.map_sort.clone(),
                element: definition.symbols.element.clone(),
                concat: definition.symbols.concat.clone(),
                unit: definition.symbols.unit.clone(),
                entries: entries
                    .iter()
                    .map(|(k, v)| (Self::of(k), Self::of(v)))
                    .collect(),
                rest: rest.as_ref().map(|r| Box::new(Self::of(r))),
            },
            TermKind::List {
                definition,
                heads,
                rest,
            } => Self::List {
                sort: definition.list_sort.clone(),
                element: definition.symbols.element.clone(),
                concat: definition.symbols.concat.clone(),
                unit: definition.symbols.unit.clone(),
                heads: heads.iter().map(Self::of).collect(),
                rest: rest.as_ref().map(|(mid, tails)| {
                    (Box::new(Self::of(mid)), tails.iter().map(Self::of).collect())
                }),
            },
            TermKind::Set {
                definition,
                elements,
                rest,
            } => Self::Set {
                sort: definition.list_sort.clone(),
                element: definition.symbols.element.clone(),
                concat: definition.symbols.concat.clone(),
                unit: definition.symbols.unit.clone(),
                elements: elements.iter().map(Self::of).collect(),
                rest: rest.as_ref().map(|r| Box::new(Self::of(r))),
            },
        }
    }
}

/// Key for the LHS-only `NoOverlap` fast-path cache.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct NoOverlapKey {
    pub(crate) first_lhs: LhsKey,
    pub(crate) second_lhs: LhsKey,
    pub(crate) position: Vec<usize>,
    pub(crate) lifting: bool,
}

impl NoOverlapKey {
    pub(crate) fn of(first_lhs: &Term, second_lhs: &Term, position: &[usize], lifting: bool) -> Self {
        Self {
            first_lhs: LhsKey::of(first_lhs),
            second_lhs: LhsKey::of(second_lhs),
            position: position.to_vec(),
            lifting,
        }
    }
}

/// Key for a cached group (root or inner) pair verdict.
pub(crate) type GroupPairKey = (u32, u32, Vec<usize>, bool);

/// Key for a cached hook pair verdict: `(baseline_rule_id, hook_name, meaning_index)`.
pub(crate) type HookPairKey = (u32, Name, usize);

/// Key for a cached baseline `Option<GroundInstance>` of an unjoined pair.
pub(crate) type GroundPairKey = (u32, u32, Vec<usize>);

/// One cached `GroundInstance` entry, matched on `(overlap, sides, conditions)` so collisions on
/// `(id1, id2, position)` or differing unifiers never return a wrong instance.
#[derive(Clone, Debug)]
pub(crate) struct CachedGroundEntry {
    pub(crate) overlap: Term,
    pub(crate) sides: Option<(Option<Term>, Option<Term>)>,
    pub(crate) conditions: Option<Predicate>,
    pub(crate) instance: Option<GroundInstance>,
}

/// Lookup bucket key for matching a mutant rule to its baseline rule ID.
pub(crate) type RuleBucketKey = (TermIndex, u64, String, Option<usize>);

/// Recorded verdict of classifying one candidate pair during a baseline `CheckScope::All` pass.
#[derive(Clone, Debug)]
pub(crate) struct CachedPairVerdict {
    pub(crate) overlaps: usize,
    pub(crate) uninhabited: usize,
    pub(crate) refuted: usize,
    pub(crate) joined: usize,
    pub(crate) condition_budget_stops: usize,
    pub(crate) unjoined: Option<Box<UnjoinedPair>>,
    /// Whether classifying this pair on the baseline emitted any `PathFact` while suppressed
    /// (`!gate_classified`). If a mutant promotes this pair to `gate_classified`, it must re-run
    /// live so those facts enter `load_record`.
    pub(crate) had_suppressed_facts: bool,
    /// Whether this pair was `gate_classified` on the baseline. If a mutant promotes a previously
    /// non-gate pair with an uninhabited overlap to `gate_classified`, it must re-run live so
    /// pass 1 can propose witness equations.
    pub(crate) was_gate_classified: bool,
}

/// Mutable recorder filled during a baseline `CheckScope::All` pass 1.
pub(crate) struct CacheRecorder {
    pub(crate) rule_ids: FxHashMap<*const RewriteRule, u32>,
    pub(crate) baseline_rules: Vec<Arc<RewriteRule>>,
    pub(crate) rule_lookup: FxHashMap<RuleBucketKey, Vec<u32>>,
    pub(crate) pair_verdicts: FxHashMap<GroupPairKey, CachedPairVerdict>,
    pub(crate) hook_pair_verdicts: FxHashMap<HookPairKey, (Arc<RewriteRule>, CachedPairVerdict)>,
    pub(crate) no_overlap_pairs: FxHashSet<NoOverlapKey>,
    pub(crate) families: Families,
    pub(crate) symbol_sorts: symbols::Sorts,
    pub(crate) memberships: conditions::Memberships,
}

impl CacheRecorder {
    pub(super) fn new(
        equations: &[super::Equation],
        symbol_sorts: symbols::Sorts,
        memberships: conditions::Memberships,
    ) -> Self {
        let mut rule_ids = FxHashMap::default();
        let mut baseline_rules = Vec::with_capacity(equations.len());
        let mut rule_lookup = FxHashMap::<RuleBucketKey, Vec<u32>>::default();
        for equation in equations {
            let id = baseline_rules.len() as u32;
            rule_ids.insert(Arc::as_ptr(&equation.rule), id);
            baseline_rules.push(Arc::clone(&equation.rule));
            let key = (
                equation.group.index.clone(),
                equation.group.priority,
                equation.rule.attributes.unique_id.clone(),
                equation.rule.lhs_alternative,
            );
            rule_lookup.entry(key).or_default().push(id);
        }
        Self {
            rule_ids,
            baseline_rules,
            rule_lookup,
            pair_verdicts: FxHashMap::default(),
            hook_pair_verdicts: FxHashMap::default(),
            no_overlap_pairs: FxHashSet::default(),
            families: Families::default(),
            symbol_sorts,
            memberships,
        }
    }

    pub(crate) fn record_group_pair(
        &mut self,
        first: &Arc<RewriteRule>,
        second: &Arc<RewriteRule>,
        position: &[usize],
        lifting: bool,
        no_overlap: bool,
        verdict: CachedPairVerdict,
    ) {
        if no_overlap {
            self.no_overlap_pairs
                .insert(NoOverlapKey::of(&first.lhs, &second.lhs, position, lifting));
        }
        if let (Some(&first_id), Some(&second_id)) = (
            self.rule_ids.get(&Arc::as_ptr(first)),
            self.rule_ids.get(&Arc::as_ptr(second)),
        ) {
            self.pair_verdicts.insert(
                (first_id, second_id, position.to_vec(), lifting),
                verdict,
            );
        }
    }

    pub(crate) fn record_hook_pair(
        &mut self,
        first: &Arc<RewriteRule>,
        hook: &Name,
        meaning_index: usize,
        meaning: &Arc<RewriteRule>,
        no_overlap: bool,
        verdict: CachedPairVerdict,
    ) {
        if no_overlap {
            self.no_overlap_pairs
                .insert(NoOverlapKey::of(&first.lhs, &meaning.lhs, &[], true));
        }
        if let Some(&first_id) = self.rule_ids.get(&Arc::as_ptr(first)) {
            self.hook_pair_verdicts.insert(
                (first_id, hook.clone(), meaning_index),
                (Arc::clone(meaning), verdict),
            );
        }
    }

    pub(super) fn finish(
        self,
        definition: &BackendDefinition,
        checked: &Checked,
    ) -> Option<BaselineConfluenceCache> {
        if is_cache_bypassed()
            || checked.counts.condition_stack_stops != 0
            || checked.counts.witness_pass != WitnessPass::NotProposed
            || has_catchall_theory_equations(definition)
        {
            return None;
        }
        let evaluated_hooks = collect_evaluated_hooks(definition);
        let value_productions = definition
            .symbols()
            .keys()
            .filter(|name| definition.is_value_production(name))
            .cloned()
            .collect();
        let non_executable_heads = collect_non_executable_heads(definition);
        let console_reach = definition.console_reach();
        Some(BaselineConfluenceCache {
            sorts: definition.sorts().clone(),
            sort_graph: definition.sort_graph().clone(),
            overloads: definition.overloads().clone(),
            finite_sort_constructors: definition.finite_sort_constructors().clone(),
            anywhere_steps: definition.anywhere_steps().clone(),
            symbol_labels: definition.symbol_labels().clone(),
            order_point_heads: definition.order_point_heads().clone(),
            impure_symbols: definition.impure_symbols().clone(),
            console_reach_unindexed: console_reach.is_unindexed(),
            console_reach_symbols: console_reach.symbols().iter().cloned().collect(),
            hook_host: definition.hook_host().clone(),
            families: self.families,
            symbol_sorts: self.symbol_sorts,
            memberships: self.memberships,
            predicate_simplification_theory: definition.predicate_simplification_theory().clone(),
            symbols: definition.symbols().clone(),
            value_productions,
            non_executable_heads,
            evaluated_hooks,
            function_theory: definition.function_theory().clone(),
            simplification_theory: definition.simplification_theory().clone(),
            ceil_theory: definition.ceil_theory().clone(),
            baseline_rules: self.baseline_rules,
            rule_lookup: self.rule_lookup,
            pair_verdicts: self.pair_verdicts,
            hook_pair_verdicts: self.hook_pair_verdicts,
            no_overlap_pairs: self.no_overlap_pairs,
            baseline_tainted_symbols: checked.tainted_symbols.clone(),
            baseline_tainted_indexes: checked.tainted_indexes.clone(),
            ground_instances: OnceLock::new(),
        })
    }
}

/// Immutable baseline snapshot for incremental `CheckScope::All` and `GroundInstance` reuse.
pub struct BaselineConfluenceCache {
    sorts: BTreeMap<Name, SortInfo>,
    sort_graph: SortGraph,
    overloads: OverloadGraph,
    finite_sort_constructors: BTreeMap<Sort, FiniteConstructorDomain>,
    anywhere_steps: crate::term::head::AnywhereSteps,
    symbol_labels: BTreeMap<String, Option<Name>>,
    order_point_heads: BTreeSet<Name>,
    impure_symbols: BTreeSet<Name>,
    console_reach_unindexed: bool,
    console_reach_symbols: BTreeSet<Name>,
    hook_host: crate::hook_table::HookHost,
    pub(crate) families: Families,
    symbol_sorts: symbols::Sorts,
    memberships: conditions::Memberships,
    predicate_simplification_theory: PredicateTheory,
    symbols: BTreeMap<Name, Arc<Symbol>>,
    value_productions: BTreeSet<Name>,
    non_executable_heads: BTreeSet<Name>,
    evaluated_hooks: BTreeSet<Name>,
    function_theory: Theory,
    simplification_theory: Theory,
    ceil_theory: Theory,
    baseline_rules: Vec<Arc<RewriteRule>>,
    rule_lookup: FxHashMap<RuleBucketKey, Vec<u32>>,
    pub(crate) pair_verdicts: FxHashMap<GroupPairKey, CachedPairVerdict>,
    pub(crate) hook_pair_verdicts: FxHashMap<HookPairKey, (Arc<RewriteRule>, CachedPairVerdict)>,
    pub(crate) no_overlap_pairs: FxHashSet<NoOverlapKey>,
    baseline_tainted_symbols: BTreeSet<Name>,
    baseline_tainted_indexes: FxHashSet<TermIndex>,
    ground_instances: OnceLock<FxHashMap<GroundPairKey, Vec<CachedGroundEntry>>>,
}

impl std::fmt::Debug for BaselineConfluenceCache {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("BaselineConfluenceCache")
            .field("rules", &self.baseline_rules.len())
            .field("pair_verdicts", &self.pair_verdicts.len())
            .field("hook_pair_verdicts", &self.hook_pair_verdicts.len())
            .field("no_overlap_pairs", &self.no_overlap_pairs.len())
            .field("ground_instances_seeded", &self.ground_instances.get().is_some())
            .finish()
    }
}

/// Per-mutant analysis computed once from [`BaselineConfluenceCache::prepare_reuse`].
pub(crate) struct ReuseContext<'c> {
    pub(crate) cache: &'c BaselineConfluenceCache,
    pub(crate) dirty_symbols: FxHashSet<Name>,
    /// Mutant executable rule pointer -> baseline rule ID, present **only** for clean rules
    /// (zero dirty symbols mentioned anywhere in the rule, and structurally equal to that baseline
    /// rule).
    clean_rule_ids: FxHashMap<*const RewriteRule, u32>,
}

impl<'c> ReuseContext<'c> {
    /// Returns the baseline rule ID of `rule` if and only if `rule` is provably clean and
    /// semantically identical to that baseline rule.
    #[inline]
    pub(crate) fn clean_rule_id(&self, rule: &Arc<RewriteRule>) -> Option<u32> {
        self.clean_rule_ids.get(&Arc::as_ptr(rule)).copied()
    }

    /// Maps an executable rule of `mutant` (looked up by structure, not pointer) to its baseline
    /// rule ID when `rule` is clean. Used by `data_term` after internalization.
    pub(crate) fn clean_rule_id_by_value(&self, rule: &RewriteRule) -> Option<u32> {
        if rule_mentions_dirty(rule, &self.dirty_symbols) {
            return None;
        }
        let index = crate::rule::term_index(&rule.lhs);
        self.cache
            .find_matching_baseline_rule(&index, rule.rank(), rule)
    }

    /// Whether any `FreeConstructor` symbol is in `dirty_symbols`. `data_term::instance::Search`
    /// can synthesize any free constructor of a variable's sort regardless of whether the pair
    /// mentions it, so a dirty free constructor invalidates `GroundInstance` reuse.
    pub(crate) fn any_free_constructor_dirty(&self) -> bool {
        self.dirty_symbols.iter().any(|name| {
            self.cache
                .symbols
                .get(name)
                .is_some_and(|sym| sym.attributes.head_role() == HeadRole::FreeConstructor)
        })
    }

    /// Whether `mutant`'s `value_claims()` has the exact same `admit` answer as the baseline on
    /// every clean symbol and every non-symbol index (collection / variable / injection).
    pub(crate) fn taint_preserves_clean(&self, mutant: &BackendDefinition) -> bool {
        let mutant_claims = mutant.value_claims();
        let mutant_tainted: BTreeSet<Name> =
            mutant_claims.tainted_symbols().into_iter().collect();
        for sym in mutant_tainted
            .symmetric_difference(&self.cache.baseline_tainted_symbols)
        {
            if !self.dirty_symbols.contains(sym) {
                return false;
            }
        }
        for index in [
            TermIndex::Map,
            TermIndex::List,
            TermIndex::Set,
            TermIndex::Variable,
            TermIndex::Injection,
            TermIndex::DomainValue,
            TermIndex::And,
        ] {
            let baseline_tainted = self.cache.baseline_tainted_indexes.contains(&index);
            let mutant_is_tainted = mutant_claims.admit(&index).is_none();
            if baseline_tainted != mutant_is_tainted {
                return false;
            }
        }
        true
    }
}

impl BaselineConfluenceCache {
    /// Records the baseline's `Option<GroundInstance>` map for every pair finding with an overlap.
    /// Idempotent (`OnceLock`): first call wins.
    pub(crate) fn seed_ground_instances(&self, findings: &[crate::data_term::Finding]) {
        if self.ground_instances.get().is_some() {
            return;
        }
        let mut map = FxHashMap::<GroundPairKey, Vec<CachedGroundEntry>>::default();
        for finding in findings {
            if let crate::data_term::Finding::Pair { pair, instance } = finding
                && let Some(overlap) = &pair.overlap
            {
                let first_index = crate::rule::term_index(&pair.first.lhs);
                let second_index = crate::rule::term_index(&pair.second.lhs);
                if let (Some(id1), Some(id2)) = (
                    self.find_matching_baseline_rule(&first_index, pair.first.rank(), &pair.first),
                    self.find_matching_baseline_rule(
                        &second_index,
                        pair.second.rank(),
                        &pair.second,
                    ),
                ) {
                    map.entry((id1, id2, pair.position.clone()))
                        .or_default()
                        .push(CachedGroundEntry {
                            overlap: overlap.clone(),
                            sides: pair.sides.clone(),
                            conditions: pair.conditions.clone(),
                            instance: instance.clone(),
                        });
                }
            }
        }
        let _ = self.ground_instances.set(map);
    }

    pub(crate) fn ground_instances(
        &self,
    ) -> Option<&FxHashMap<GroundPairKey, Vec<CachedGroundEntry>>> {
        self.ground_instances.get()
    }

    /// [`Self::prepare_reuse`] for `data_term` after internalization (no equation slice needed).
    pub(crate) fn prepare_reuse_for_data<'c>(
        &'c self,
        mutant: &BackendDefinition,
    ) -> Option<ReuseContext<'c>> {
        self.prepare_reuse(mutant, None, None, None)
    }

    /// Checks all global invariants against `mutant` and computes the conservative reverse-reach
    /// `dirty_symbols` set and clean-rule map. Returns `None` if ANY global invariant does not
    /// hold, signaling the caller to fall back to full `CheckScope::All`.
    pub(super) fn prepare_reuse<'c>(
        &'c self,
        mutant: &BackendDefinition,
        mutant_equations: Option<&[super::Equation]>,
        mutant_sorts: Option<&symbols::Sorts>,
        mutant_memberships: Option<&conditions::Memberships>,
    ) -> Option<ReuseContext<'c>> {
        if is_cache_bypassed() || has_catchall_theory_equations(mutant) {
            return None;
        }
        // 1. Global structural invariants: sorts, sort_graph, overloads, anywhere_steps,
        //    symbol_labels, console_reach.unindexed, hook_host, evaluated hooks,
        //    predicate_simplification_theory, non-symbol theory buckets.
        if mutant.sorts() != &self.sorts
            || mutant.sort_graph() != &self.sort_graph
            || mutant.overloads() != &self.overloads
            || mutant.finite_sort_constructors() != &self.finite_sort_constructors
            || mutant.anywhere_steps() != &self.anywhere_steps
            || mutant.symbol_labels() != &self.symbol_labels
            || mutant.console_reach().is_unindexed() != self.console_reach_unindexed
            || !mutant.hook_host().same_as(&self.hook_host)
            || collect_evaluated_hooks(mutant) != self.evaluated_hooks
            || !predicate_theories_equal(
                mutant.predicate_simplification_theory(),
                &self.predicate_simplification_theory,
            )
            || !non_symbol_buckets_equal(mutant.function_theory(), &self.function_theory)
            || !non_symbol_buckets_equal(
                mutant.simplification_theory(),
                &self.simplification_theory,
            )
            || !non_symbol_buckets_equal(mutant.ceil_theory(), &self.ceil_theory)
        {
            return None;
        }
        // 2. Global symbols check: exact same symbol names, signatures, head roles, hooks,
        //    collections, constructors, algebraic axioms, injectivity-stated; attribute changes
        //    on non-hook/non-collection/non-constructor symbols (e.g. `total`/`functional`
        //    withdrawal) seed `dirty_symbols`.
        if mutant.symbols().len() != self.symbols.len() {
            return None;
        }
        let mut dirty_symbols = FxHashSet::<Name>::default();
        for (name, base_sym) in &self.symbols {
            let mut_sym = mutant.symbols().get(name)?;
            if mut_sym.sort_variables != base_sym.sort_variables
                || mut_sym.argument_sorts != base_sym.argument_sorts
                || mut_sym.result_sort != base_sym.result_sort
                || mut_sym.attributes.head_role() != base_sym.attributes.head_role()
                || mut_sym.attributes.is_constructed() != base_sym.attributes.is_constructed()
                || mut_sym.attributes.declares_constructor()
                    != base_sym.attributes.declares_constructor()
                || mut_sym.attributes.written_function != base_sym.attributes.written_function
                || mut_sym.attributes.hook != base_sym.attributes.hook
                || mut_sym.attributes.collection != base_sym.attributes.collection
                || mut_sym.attributes.constructor_equated()
                    != base_sym.attributes.constructor_equated()
                || mut_sym.attributes.algebraic_axioms() != base_sym.attributes.algebraic_axioms()
                || mut_sym.attributes.injectivity_stated_by_attribute()
                    != base_sym.attributes.injectivity_stated_by_attribute()
            {
                return None;
            }
            let attrs_changed = mut_sym.attributes != base_sym.attributes
                || mutant.is_value_production(name) != self.value_productions.contains(name);
            if attrs_changed {
                if base_sym.attributes.hook.is_some()
                    || base_sym.attributes.collection.is_some()
                    || base_sym.attributes.head_role() == HeadRole::FreeConstructor
                {
                    return None;
                }
                dirty_symbols.insert(name.clone());
            }
        }
        // 3. Global `Sorts::of` and `Memberships` equality (cheap compared to pair check).
        let owned_sorts;
        let sorts = match mutant_sorts {
            Some(sorts) => sorts,
            None => {
                owned_sorts = symbols::Sorts::of(mutant);
                &owned_sorts
            }
        };
        if sorts != &self.symbol_sorts {
            return None;
        }
        let owned_memberships;
        let memberships = match mutant_memberships {
            Some(memberships) => memberships,
            None => {
                owned_memberships = conditions::memberships(mutant);
                &owned_memberships
            }
        };
        if memberships != &self.memberships {
            return None;
        }
        // 4. Directly dirty symbols from non-executable head changes, order_point_heads changes,
        //    impure_symbols / console_reach changes, and 3-theory changes (function_theory
        //    including symbolic, simplification_theory, ceil_theory).
        let mutant_non_exec = collect_non_executable_heads(mutant);
        for name in mutant_non_exec.symmetric_difference(&self.non_executable_heads) {
            dirty_symbols.insert(name.clone());
        }
        for name in mutant
            .order_point_heads()
            .symmetric_difference(&self.order_point_heads)
        {
            dirty_symbols.insert(name.clone());
        }
        for name in mutant
            .impure_symbols()
            .symmetric_difference(&self.impure_symbols)
        {
            dirty_symbols.insert(name.clone());
        }
        let mutant_console_symbols: BTreeSet<Name> = mutant
            .console_reach()
            .symbols()
            .iter()
            .cloned()
            .collect();
        for name in mutant_console_symbols.symmetric_difference(&self.console_reach_symbols) {
            dirty_symbols.insert(name.clone());
        }
        collect_theory_dirty_symbols(mutant.function_theory(), &self.function_theory, &mut dirty_symbols);
        collect_theory_dirty_symbols(
            mutant.simplification_theory(),
            &self.simplification_theory,
            &mut dirty_symbols,
        );
        collect_theory_dirty_symbols(mutant.ceil_theory(), &self.ceil_theory, &mut dirty_symbols);

        // 5. Reverse-reachability graph across all 3 theories (both baseline and mutant),
        //    overload families, predicate_simplification_theory, and `unique_id` collisions
        //    (`definedness::applied_beyond_axioms` / `simplification_proved` scan all theories
        //    globally by `unique_id`). Also collect symbols referenced by any non-symbol theory
        //    bucket (Map/List/Set/Injection/DomainValue).
        let mut reverse_edges = FxHashMap::<Name, Vec<Name>>::default();
        let mut non_symbol_bucket_symbols = FxHashSet::<Name>::default();
        let mut symbol_unique_ids = FxHashMap::<Name, Vec<&str>>::default();
        let mut unique_id_symbols = FxHashMap::<&str, Vec<Name>>::default();
        let mut non_symbol_unique_ids = FxHashSet::<&str>::default();
        let has_simplification_ceil = [&self.ceil_theory, mutant.ceil_theory()]
            .into_iter()
            .flat_map(Theory::values)
            .flat_map(BTreeMap::values)
            .flatten()
            .any(|rule| rule.attributes.simplification);
        for theory in [
            mutant.function_theory(),
            &self.function_theory,
            mutant.simplification_theory(),
            &self.simplification_theory,
            mutant.ceil_theory(),
            &self.ceil_theory,
        ] {
            add_theory_reverse_edges(theory, &mut reverse_edges, &mut non_symbol_bucket_symbols);
            for (index, priorities) in theory {
                for rules in priorities.values() {
                    for rule in rules {
                        let uid = rule.attributes.unique_id.as_str();
                        if uid.is_empty() && !has_simplification_ceil {
                            continue;
                        }
                        match index {
                            TermIndex::Symbol(head) => {
                                symbol_unique_ids.entry(head.clone()).or_default().push(uid);
                                unique_id_symbols.entry(uid).or_default().push(head.clone());
                            }
                            _ => {
                                non_symbol_unique_ids.insert(uid);
                            }
                        }
                    }
                }
            }
        }
        for family in 0..self.families.len() {
            let members = self.families.members(family);
            for left in members {
                for right in members {
                    if left != right {
                        reverse_edges
                            .entry(left.clone())
                            .or_default()
                            .push(right.clone());
                    }
                }
            }
        }
        let mut bare_predicate_body_symbols = FxHashSet::<Name>::default();
        let mut predicate_unique_ids = FxHashSet::<&str>::default();
        for rules in self.predicate_simplification_theory.values() {
            for rule in rules {
                let uid = rule.attributes.unique_id.as_str();
                if !uid.is_empty() || has_simplification_ceil {
                    predicate_unique_ids.insert(uid);
                }
                let mut lhs_syms = FxHashSet::<Name>::default();
                collect_predicate_symbols(&rule.lhs, &mut lhs_syms);
                let mut body_syms = FxHashSet::<Name>::default();
                for pred in &rule.rhs {
                    collect_predicate_symbols(pred, &mut body_syms);
                }
                for pred in rule.requires.iter() {
                    collect_predicate_symbols(pred, &mut body_syms);
                }
                if lhs_syms.is_empty() {
                    bare_predicate_body_symbols.extend(body_syms);
                } else {
                    for body in &body_syms {
                        let entry = reverse_edges.entry(body.clone()).or_default();
                        for lhs in &lhs_syms {
                            entry.push(lhs.clone());
                        }
                    }
                }
            }
        }

        // BFS fixpoint over `dirty_symbols` (including transitive `unique_id` collisions).
        let mut queue: VecDeque<Name> = dirty_symbols.iter().cloned().collect();
        while let Some(sym) = queue.pop_front() {
            if let Some(callers) = reverse_edges.get(&sym) {
                for caller in callers {
                    if dirty_symbols.insert(caller.clone()) {
                        queue.push_back(caller.clone());
                    }
                }
            }
            if let Some(uids) = symbol_unique_ids.get(&sym) {
                for &uid in uids {
                    if predicate_unique_ids.contains(uid) || non_symbol_unique_ids.contains(uid) {
                        return None;
                    }
                    if let Some(colliders) = unique_id_symbols.get(uid) {
                        for collider in colliders {
                            if dirty_symbols.insert(collider.clone()) {
                                queue.push_back(collider.clone());
                            }
                        }
                    }
                }
            }
        }
        // If a bare-LHS predicate simplification lemma or any non-symbol theory bucket
        // (Map/List/Set/Injection/DomainValue) references any dirty symbol, it could affect any
        // pair during simplification/ceil evaluation; fall back to full `CheckScope::All`.
        if bare_predicate_body_symbols
            .iter()
            .any(|sym| dirty_symbols.contains(sym))
            || non_symbol_bucket_symbols
                .iter()
                .any(|sym| dirty_symbols.contains(sym))
        {
            return None;
        }

        // 6. Map clean mutant executable equations to their baseline rule IDs.
        let mut clean_rule_ids = FxHashMap::default();
        if let Some(equations) = mutant_equations {
            for equation in equations {
                if rule_mentions_dirty(&equation.rule, &dirty_symbols) {
                    continue;
                }
                if let Some(id) = self.find_matching_baseline_rule(
                    &equation.group.index,
                    equation.group.priority,
                    &equation.rule,
                ) {
                    clean_rule_ids.insert(Arc::as_ptr(&equation.rule), id);
                }
            }
        }

        Some(ReuseContext {
            cache: self,
            dirty_symbols,
            clean_rule_ids,
        })
    }

    fn find_matching_baseline_rule(
        &self,
        index: &TermIndex,
        priority: u64,
        rule: &RewriteRule,
    ) -> Option<u32> {
        let key = (
            index.clone(),
            priority,
            rule.attributes.unique_id.clone(),
            rule.lhs_alternative,
        );
        let candidates = self.rule_lookup.get(&key)?;
        candidates
            .iter()
            .copied()
            .find(|&id| rule_semantically_equal(&self.baseline_rules[id as usize], rule))
    }
}

/// Exact semantic equality of two `RewriteRule`s (every field that `confluence::check_pass` or
/// `data_term::instance::Search` reads).
pub(crate) fn rule_semantically_equal(left: &RewriteRule, right: &RewriteRule) -> bool {
    left.lhs == right.lhs
        && left.lhs_alternative == right.lhs_alternative
        && left.rhs == right.rhs
        && left.requires == right.requires
        && left.ensures == right.ensures
        && left.existentials == right.existentials
        && left.attributes.priority == right.attributes.priority
        && left.attributes.unique_id == right.attributes.unique_id
        && left.attributes.numbers == right.attributes.numbers
        && left.attributes.simplification == right.attributes.simplification
        && left.attributes.concreteness == right.attributes.concreteness
        && left.attributes.executable == right.attributes.executable
        && left.attributes.overload == right.attributes.overload
        && left.attributes.frontend_readings == right.attributes.frontend_readings
        && left.computed_attributes.ranked_after_siblings
            == right.computed_attributes.ranked_after_siblings
        && left.computed_attributes.owise_premise == right.computed_attributes.owise_premise
        && left.computed_attributes.nonexecutable_siblings
            == right.computed_attributes.nonexecutable_siblings
        && left.computed_attributes.requires_reads == right.computed_attributes.requires_reads
        && left.computed_attributes.unbound_result_variables
            == right.computed_attributes.unbound_result_variables
        && left.computed_attributes.open_literals == right.computed_attributes.open_literals
        && left.computed_attributes.commutative_ac_fast_path
            == right.computed_attributes.commutative_ac_fast_path
}

fn predicate_rule_semantically_equal(
    left: &PredicateRewriteRule,
    right: &PredicateRewriteRule,
) -> bool {
    left.lhs == right.lhs
        && left.rhs == right.rhs
        && left.requires == right.requires
        && left.attributes.priority == right.attributes.priority
        && left.attributes.unique_id == right.attributes.unique_id
        && left.attributes.numbers == right.attributes.numbers
        && left.attributes.concreteness == right.attributes.concreteness
        && left.attributes.executable == right.attributes.executable
        && left.attributes.frontend_readings == right.attributes.frontend_readings
        && left.unbound_result_variables == right.unbound_result_variables
        && left.open_literals == right.open_literals
        && left.requires_reads == right.requires_reads
}

fn predicate_theories_equal(left: &PredicateTheory, right: &PredicateTheory) -> bool {
    if left.len() != right.len() {
        return false;
    }
    left.iter().zip(right.iter()).all(|((lp, lr), (rp, rr))| {
        lp == rp
            && lr.len() == rr.len()
            && lr
                .iter()
                .zip(rr.iter())
                .all(|(a, b)| predicate_rule_semantically_equal(a, b))
    })
}

fn priority_map_equal(
    left: &BTreeMap<u64, Vec<Arc<RewriteRule>>>,
    right: &BTreeMap<u64, Vec<Arc<RewriteRule>>>,
) -> bool {
    if left.len() != right.len() {
        return false;
    }
    left.iter().zip(right.iter()).all(|((lp, lr), (rp, rr))| {
        lp == rp
            && lr.len() == rr.len()
            && lr
                .iter()
                .zip(rr.iter())
                .all(|(a, b)| rule_semantically_equal(a, b))
    })
}

fn has_catchall_theory_equations(definition: &BackendDefinition) -> bool {
    for theory in [
        definition.function_theory(),
        definition.simplification_theory(),
        definition.ceil_theory(),
    ] {
        if theory.contains_key(&TermIndex::Variable) || theory.contains_key(&TermIndex::And) {
            return true;
        }
    }
    false
}

fn non_symbol_buckets_equal(left: &Theory, right: &Theory) -> bool {
    fn non_symbol<'a>(
        theory: &'a Theory,
    ) -> BTreeMap<&'a TermIndex, &'a BTreeMap<u64, Vec<Arc<RewriteRule>>>> {
        theory
            .iter()
            .filter(|(index, _)| !matches!(index, TermIndex::Symbol(_)))
            .collect()
    }
    let l = non_symbol(left);
    let r = non_symbol(right);
    l.len() == r.len()
        && l.iter()
            .zip(r.iter())
            .all(|((li, lm), (ri, rm))| li == ri && priority_map_equal(lm, rm))
}

fn collect_theory_dirty_symbols(
    mutant: &Theory,
    baseline: &Theory,
    dirty: &mut FxHashSet<Name>,
) {
    for (index, mutant_groups) in mutant {
        let TermIndex::Symbol(name) = index else {
            continue;
        };
        let same = baseline
            .get(index)
            .is_some_and(|base_groups| priority_map_equal(mutant_groups, base_groups));
        if !same {
            dirty.insert(name.clone());
        }
    }
    for index in baseline.keys() {
        if let TermIndex::Symbol(name) = index
            && !mutant.contains_key(index)
        {
            dirty.insert(name.clone());
        }
    }
}

fn collect_evaluated_hooks(definition: &BackendDefinition) -> BTreeSet<Name> {
    let mut evaluated = BTreeSet::new();
    for symbol in definition.symbols().values() {
        if let Some(hook) = symbol.attributes.hook.as_deref()
            && definition.evaluates_hook(hook)
        {
            evaluated.insert(Name::from(hook));
        }
    }
    evaluated
}

fn collect_non_executable_heads(definition: &BackendDefinition) -> BTreeSet<Name> {
    definition
        .classified_axioms()
        .iter()
        .filter(|axiom| !axiom.attributes().executable)
        .filter_map(|axiom| match axiom {
            ClassifiedAxiom::Function { lhs, .. }
            | ClassifiedAxiom::Simplification { lhs, .. } => match lhs {
                KorePattern::Application { symbol, .. } => Some(Name::from(symbol.name.as_str())),
                _ => None,
            },
            ClassifiedAxiom::Rewrite { .. } | ClassifiedAxiom::Ceil { .. } => None,
        })
        .collect()
}

fn add_theory_reverse_edges(
    theory: &Theory,
    reverse_edges: &mut FxHashMap<Name, Vec<Name>>,
    non_symbol_bucket_symbols: &mut FxHashSet<Name>,
) {
    for (index, groups) in theory {
        let mut referenced = FxHashSet::<Name>::default();
        for rules in groups.values() {
            for rule in rules {
                collect_rule_symbols(rule, &mut referenced);
            }
        }
        match index {
            TermIndex::Symbol(head) => {
                for dep in referenced {
                    if dep != *head {
                        reverse_edges.entry(dep).or_default().push(head.clone());
                    }
                }
            }
            _ => {
                non_symbol_bucket_symbols.extend(referenced);
            }
        }
    }
}

fn collect_rule_symbols(rule: &RewriteRule, into: &mut FxHashSet<Name>) {
    rule.lhs.visit_symbols(&mut |sym| {
        into.insert(sym.name.clone());
    });
    match &rule.rhs {
        RuleRhs::Term(term) => term.visit_symbols(&mut |sym| {
            into.insert(sym.name.clone());
        }),
        RuleRhs::Disjunction(alternatives) => {
            for alt in alternatives {
                alt.term.visit_symbols(&mut |sym| {
                    into.insert(sym.name.clone());
                });
                collect_condition_symbols(&alt.ensures, into);
            }
        }
        RuleRhs::Predicates(predicates) => {
            for pred in predicates {
                collect_predicate_symbols(pred, into);
            }
        }
        RuleRhs::Top | RuleRhs::Bottom => {}
    }
    collect_condition_symbols(&rule.requires, into);
    collect_condition_symbols(&rule.ensures, into);
}

fn collect_condition_symbols(condition: &Condition, into: &mut FxHashSet<Name>) {
    for pred in condition.iter() {
        collect_predicate_symbols(pred, into);
    }
}

fn collect_predicate_symbols(predicate: &Predicate, into: &mut FxHashSet<Name>) {
    predicate.visit_terms(&mut |term| {
        term.visit_symbols(&mut |sym| {
            into.insert(sym.name.clone());
        });
    });
}

fn term_mentions_dirty(term: &Term, dirty: &FxHashSet<Name>) -> bool {
    let mut hit = false;
    term.visit_symbols(&mut |sym| {
        if !hit && dirty.contains(&sym.name) {
            hit = true;
        }
    });
    hit
}

fn predicate_mentions_dirty(predicate: &Predicate, dirty: &FxHashSet<Name>) -> bool {
    let mut hit = false;
    predicate.visit_terms(&mut |term| {
        if !hit && term_mentions_dirty(term, dirty) {
            hit = true;
        }
    });
    hit
}

pub(super) fn rule_mentions_dirty(rule: &RewriteRule, dirty: &FxHashSet<Name>) -> bool {
    if dirty.is_empty() {
        return false;
    }
    if term_mentions_dirty(&rule.lhs, dirty) {
        return true;
    }
    let rhs_dirty = match &rule.rhs {
        RuleRhs::Term(term) => term_mentions_dirty(term, dirty),
        RuleRhs::Disjunction(alternatives) => alternatives.iter().any(|alt| {
            term_mentions_dirty(&alt.term, dirty)
                || alt
                    .ensures
                    .iter()
                    .any(|pred| predicate_mentions_dirty(pred, dirty))
        }),
        RuleRhs::Predicates(predicates) => predicates
            .iter()
            .any(|pred| predicate_mentions_dirty(pred, dirty)),
        RuleRhs::Top | RuleRhs::Bottom => false,
    };
    rhs_dirty
        || rule
            .requires
            .iter()
            .any(|pred| predicate_mentions_dirty(pred, dirty))
        || rule
            .ensures
            .iter()
            .any(|pred| predicate_mentions_dirty(pred, dirty))
}

/// Remaps an unjoined pair cloned from the baseline cache to point to the mutant's `Arc<RewriteRule>`
/// instances (required because `Closure::id` keys equations by `Arc::as_ptr`).
pub(crate) fn remap_unjoined_pair(
    cached: &UnjoinedPair,
    first: &Arc<RewriteRule>,
    second: &Arc<RewriteRule>,
) -> UnjoinedPair {
    let mut pair = cached.clone();
    pair.first = Arc::clone(first);
    pair.second = Arc::clone(second);
    pair.withdrawn.clear();
    pair.rewrites_argument = false;
    pair.hook = None;
    pair
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        confluence::{CheckScope, ConditionMemo},
        data_term::Finding,
        hook_table::default_table,
    };
    use k_rust_kore::kore::parser::parse_definition;

    fn assert_incremental_matches_full(baseline_kore: &str, mutant_kore: &str) {
        let base_ast = parse_definition(baseline_kore).expect("baseline parses");
        let mut_ast = parse_definition(mutant_kore).expect("mutant parses");
        let (base_def, base_cache) =
            BackendDefinition::internalize_with_hook_table_and_cache(&base_ast, "M", default_table())
                .expect("baseline internalizes");
        let cache = base_cache.expect("clean baseline produces a confluence cache");
        let _base_heads = base_def.data_heads_seeding_cache(&cache);

        let full_def = BackendDefinition::internalize_with_hook_table_and_scope(
            &mut_ast,
            "M",
            default_table(),
            CheckScope::All,
        )
        .expect("full mutant internalizes");
        let inc_def = BackendDefinition::internalize_with_hook_table_against_baseline(
            &mut_ast,
            "M",
            default_table(),
            &cache,
        )
        .expect("incremental mutant internalizes");

        let full_claims = full_def.value_claims_in_scope(CheckScope::All);
        let inc_claims = inc_def.value_claims_in_scope(CheckScope::All);
        assert_eq!(
            inc_claims.verdict_differences(&full_claims),
            Vec::<String>::new(),
            "verdict differences between incremental and full"
        );
        assert_eq!(inc_claims.counts().equations, full_claims.counts().equations);
        assert_eq!(inc_claims.counts().pairs, full_claims.counts().pairs);
        assert_eq!(inc_claims.counts().overlaps, full_claims.counts().overlaps);
        assert_eq!(inc_claims.counts().refuted, full_claims.counts().refuted);
        assert_eq!(inc_claims.counts().joined, full_claims.counts().joined);
        assert_eq!(inc_claims.counts().unjoined, full_claims.counts().unjoined);
        assert_eq!(
            inc_def.load_record().len(),
            full_def.load_record().len(),
            "load_record lengths match"
        );

        let full_heads = full_def.data_heads();
        let inc_heads = inc_def.data_heads_with_baseline(&cache);
        let inc_names: Vec<_> = inc_heads.names().collect();
        let full_names: Vec<_> = full_heads.names().collect();
        assert_eq!(inc_names, full_names);
        assert_eq!(inc_heads.findings().len(), full_heads.findings().len());
        for (inc_f, full_f) in inc_heads.findings().iter().zip(full_heads.findings()) {
            assert_eq!(inc_f.is_genuine(), full_f.is_genuine());
            assert_eq!(inc_f.is_decided(), full_f.is_decided());
            if let (
                Finding::Pair {
                    instance: inc_inst, ..
                },
                Finding::Pair {
                    instance: full_inst,
                    ..
                },
            ) = (inc_f, full_f)
            {
                assert_eq!(inc_inst.is_some(), full_inst.is_some());
                if let (Some(a), Some(b)) = (inc_inst, full_inst) {
                    assert_eq!(a.overlap, b.overlap);
                    assert_eq!(a.values, b.values);
                    assert_eq!(a.stuck, b.stuck);
                }
            }
        }
    }

    const BASE_PRELUDE: &str = r#"
[]
module M
  sort S{} []
  symbol a{}() : S{} [constructor{}(), functional{}()]
  symbol b{}() : S{} [constructor{}(), functional{}()]
  symbol c{}() : S{} [constructor{}(), functional{}()]
  symbol f{}(S{}) : S{} [function{}(), total{}()]
  symbol g{}(S{}) : S{} [function{}(), total{}()]
  symbol h{}(S{}) : S{} [function{}(), total{}()]
  symbol util{}(S{}) : S{} [function{}(), total{}()]
"#;

    fn eq_rule(id: &str, head: &str, arg: &str, rhs: &str, attrs: &str) -> String {
        format!(
            r#"  axiom{{R}} \implies{{R}}(\and{{R}}(\top{{R}}(), \and{{R}}(\in{{S{{}}, R}}(X0:S{{}}, {arg}), \top{{R}}())), \equals{{S{{}}, R}}({head}{{}}(X0:S{{}}), \and{{S{{}}}}({rhs}, \top{{S{{}}}}()))) [UNIQUE'Unds'ID{{}}("{id}"){attrs}]"#
        )
    }

    fn eq_var(id: &str, head: &str, rhs: &str, attrs: &str) -> String {
        format!(
            r#"  axiom{{R}} \implies{{R}}(\and{{R}}(\top{{R}}(), \and{{R}}(\in{{S{{}}, R}}(X0:S{{}}, Y0:S{{}}), \top{{R}}())), \equals{{S{{}}, R}}({head}{{}}(X0:S{{}}), \and{{S{{}}}}({rhs}, \top{{S{{}}}}()))) [UNIQUE'Unds'ID{{}}("{id}"){attrs}]"#
        )
    }

    #[test]
    fn leaf_edit_reuses_clean_pairs_and_matches_full() {
        let baseline = format!(
            "{BASE_PRELUDE}\n{}\n{}\n{}\n{}\n{}\nendmodule []\n",
            eq_rule("f1", "f", "a{}()", "b{}()", ""),
            eq_rule("f2", "f", "b{}()", "a{}()", ""),
            eq_rule("g1", "g", "a{}()", "b{}()", ""),
            eq_rule("g2", "g", "b{}()", "c{}()", ""),
            eq_var("h1", "h", "g{}(Y0:S{})", ""),
        );
        // Edit `f` and withdraw `total` from `f` (simulating ClaimSupport::withdraw).
        let mutant = format!(
            r#"
[]
module M
  sort S{{}} []
  symbol a{{}}() : S{{}} [constructor{{}}(), functional{{}}()]
  symbol b{{}}() : S{{}} [constructor{{}}(), functional{{}}()]
  symbol c{{}}() : S{{}} [constructor{{}}(), functional{{}}()]
  symbol f{{}}(S{{}}) : S{{}} [function{{}}()]
  symbol g{{}}(S{{}}) : S{{}} [function{{}}(), total{{}}()]
  symbol h{{}}(S{{}}) : S{{}} [function{{}}(), total{{}}()]
  symbol util{{}}(S{{}}) : S{{}} [function{{}}(), total{{}}()]
{}
{}
{}
{}
{}
endmodule []
"#,
            eq_rule("f1-mut", "f", "a{}()", "c{}()", ""),
            eq_rule("f2", "f", "b{}()", "a{}()", ""),
            eq_rule("g1", "g", "a{}()", "b{}()", ""),
            eq_rule("g2", "g", "b{}()", "c{}()", ""),
            eq_var("h1", "h", "g{}(Y0:S{})", ""),
        );
        assert_incremental_matches_full(&baseline, &mutant);

        // Verify `g` and `h` stayed clean while `f` became dirty.
        let base_ast = parse_definition(&baseline).unwrap();
        let mut_ast = parse_definition(&mutant).unwrap();
        let (_, cache) =
            BackendDefinition::internalize_with_hook_table_and_cache(&base_ast, "M", default_table())
                .unwrap();
        let cache = cache.unwrap();
        let inc_def = BackendDefinition::internalize_with_hook_table_against_baseline(
            &mut_ast,
            "M",
            default_table(),
            &cache,
        )
        .unwrap();
        let reuse = cache.prepare_reuse_for_data(&inc_def).unwrap();
        assert!(reuse.dirty_symbols.contains(&Name::from("f")));
        assert!(!reuse.dirty_symbols.contains(&Name::from("g")));
        assert!(!reuse.dirty_symbols.contains(&Name::from("h")));
    }

    #[test]
    fn core_utility_edit_propagates_to_callers_and_hits_no_overlap_cache() {
        let baseline = format!(
            "{BASE_PRELUDE}\n{}\n{}\n{}\n{}\n{}\nendmodule []\n",
            eq_rule("u1", "util", "a{}()", "b{}()", ""),
            eq_rule("u2", "util", "b{}()", "a{}()", ""),
            eq_rule("f1", "f", "a{}()", "util{}(a{}())", ""),
            eq_rule("f2", "f", "b{}()", "util{}(b{}())", ""),
            eq_var("g1", "g", "a{}()", ""),
        );
        // Edit `util` and withdraw `total` from both `util` and caller `f`.
        let mutant = format!(
            r#"
[]
module M
  sort S{{}} []
  symbol a{{}}() : S{{}} [constructor{{}}(), functional{{}}()]
  symbol b{{}}() : S{{}} [constructor{{}}(), functional{{}}()]
  symbol c{{}}() : S{{}} [constructor{{}}(), functional{{}}()]
  symbol f{{}}(S{{}}) : S{{}} [function{{}}()]
  symbol g{{}}(S{{}}) : S{{}} [function{{}}(), total{{}}()]
  symbol h{{}}(S{{}}) : S{{}} [function{{}}(), total{{}}()]
  symbol util{{}}(S{{}}) : S{{}} [function{{}}()]
{}
{}
{}
{}
{}
endmodule []
"#,
            eq_rule("u1-mut", "util", "a{}()", "c{}()", ""),
            eq_rule("u2", "util", "b{}()", "a{}()", ""),
            eq_rule("f1", "f", "a{}()", "util{}(a{}())", ""),
            eq_rule("f2", "f", "b{}()", "util{}(b{}())", ""),
            eq_var("g1", "g", "a{}()", ""),
        );
        assert_incremental_matches_full(&baseline, &mutant);

        // Verify `f` is dirty (caller of `util`), `g` is clean, and `(f(a), f(b))` is in `no_overlap_pairs`.
        let base_ast = parse_definition(&baseline).unwrap();
        let mut_ast = parse_definition(&mutant).unwrap();
        let (_, cache) =
            BackendDefinition::internalize_with_hook_table_and_cache(&base_ast, "M", default_table())
                .unwrap();
        let cache = cache.unwrap();
        assert!(!cache.no_overlap_pairs.is_empty());
        let inc_def = BackendDefinition::internalize_with_hook_table_against_baseline(
            &mut_ast,
            "M",
            default_table(),
            &cache,
        )
        .unwrap();
        let reuse = cache.prepare_reuse_for_data(&inc_def).unwrap();
        assert!(reuse.dirty_symbols.contains(&Name::from("util")));
        assert!(reuse.dirty_symbols.contains(&Name::from("f")));
        assert!(!reuse.dirty_symbols.contains(&Name::from("g")));
    }

    #[test]
    fn dirty_unjoined_pair_recomputes_ground_instance_while_clean_reuses_it() {
        let baseline = format!(
            "{BASE_PRELUDE}\n{}\n{}\n{}\n{}\nendmodule []\n",
            eq_var("g1", "g", "a{}()", ""),
            eq_rule("g2", "g", "a{}()", "b{}()", ""),
            eq_var("f1", "f", "a{}()", ""),
            eq_rule("f2", "f", "a{}()", "a{}()", ""),
        );
        // Break `f2` so `f` now has a genuine unjoined pair too!
        let mutant = format!(
            "{BASE_PRELUDE}\n{}\n{}\n{}\n{}\nendmodule []\n",
            eq_var("g1", "g", "a{}()", ""),
            eq_rule("g2", "g", "a{}()", "b{}()", ""),
            eq_var("f1", "f", "a{}()", ""),
            eq_rule("f2-mut", "f", "a{}()", "c{}()", ""),
        );
        assert_incremental_matches_full(&baseline, &mutant);
    }

    #[test]
    fn simplification_lemma_edit_marks_caller_dirty_and_matches_full() {
        let baseline = format!(
            "{BASE_PRELUDE}\n{}\n{}\n{}\nendmodule []\n",
            eq_rule("s1", "util", "a{}()", "b{}()", ", simplification{}()"),
            eq_var("f1", "f", "util{}(Y0:S{})", ""),
            eq_rule("f2", "f", "a{}()", "b{}()", ""),
        );
        let mutant = format!(
            "{BASE_PRELUDE}\n{}\n{}\n{}\nendmodule []\n",
            eq_rule("s1-mut", "util", "a{}()", "c{}()", ", simplification{}()"),
            eq_var("f1", "f", "util{}(Y0:S{})", ""),
            eq_rule("f2", "f", "a{}()", "b{}()", ""),
        );
        assert_incremental_matches_full(&baseline, &mutant);
    }

    #[test]
    fn new_symbol_falls_back_cleanly_to_full_check() {
        let baseline = format!(
            "{BASE_PRELUDE}\n{}\nendmodule []\n",
            eq_rule("f1", "f", "a{}()", "b{}()", ""),
        );
        let mutant = format!(
            "{BASE_PRELUDE}\n  symbol extra{{}}() : S{{}} [constructor{{}}(), functional{{}}()]\n{}\nendmodule []\n",
            eq_rule("f1-mut", "f", "a{}()", "extra{}()", ""),
        );
        assert_incremental_matches_full(&baseline, &mutant);
        // Also confirm `check_incremental` returned `None` (clean fallback).
        let base_ast = parse_definition(&baseline).unwrap();
        let mut_ast = parse_definition(&mutant).unwrap();
        let (_, cache) =
            BackendDefinition::internalize_with_hook_table_and_cache(&base_ast, "M", default_table())
                .unwrap();
        let cache = cache.unwrap();
        let mut_def = BackendDefinition::internalize_with_hook_table_and_scope(
            &mut_ast,
            "M",
            default_table(),
            CheckScope::All,
        )
        .unwrap();
        assert!(crate::confluence::check_incremental(&mut_def, &cache, ConditionMemo::On).is_none());
    }
}
