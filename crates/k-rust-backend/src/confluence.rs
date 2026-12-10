//! ```toml algorithm
//! id = "backend.confluence.critical_pairs"
//! name = "load-time critical-pair check by order-sorted unification and an innermost join"
//! sites = ["check", "Context::classify", "Context::conditions"]
//! variable = "e = executable equations; p = candidate pairs: the pairs of one index and priority group, and the inner positions of each left-hand side times the equations offered at its index and family (outside stage 1, under the load's scope, only those with a relevant equation or at an argument whose second equation is rooted at an equation head or overloaded symbol), and each equation at a hook the evaluator applies times the equations of the hook's written meaning (at most four per hook); b = unifier branch states of one pair (at most UNIFIER_BRANCHES, 4,096); c = cases of one join (at most JOIN_CASES, 64); s = steps of one side (at most JOIN_STEPS, 32); t = term size"
//! counters = ["ConfluencePairs", "ConfluenceUnifierBranches", "ConfluenceJoinSteps", "ConfluenceSimplifierCalls"]
//! span = "per call"
//! produces = [{ type = "k_rust_backend::confluence::ValueClaims", role = "checked value claims" }]
//!
//! [[cost]]
//! mode = "one definition (check)"
//! bound = "one pass over the e equations for the rows of the constructor and overload preconditions and for the per-equation reports, each one walk of the equation's left-hand side; nothing more when no equation head or overloaded symbol can be tainted; otherwise one relevance pass over the closure's edges, visiting each equation once and marking each symbol once, with one memoized sort-reach walk per variable sort; for the self pairs of left-hand sides that may match one subject in several ways, one fixpoint per equation over its left-hand side's positions of at most as many rounds as it has variables, then p unifications of at most b branch states each, each equation renamed apart once, every branch step one substitution of O(t); per overlap one predicate simplification of the two requires and a join of at most c cases, each normalizing two sides by at most s steps, every step one match against each equation offered at the redex and one unification per equation not shown to apply; every condition first renamed canonically in O(t) and one memo lookup, its key simplified only when no earlier condition of the check renamed to it, and simplified as written instead when that key's answer could not be renamed back (twice at the key's first occurrence, once at every later one); then one closure pass per non-joined pair and one over all of them, on the closure built for relevance, each visiting an equation once and pushing a symbol once, with one memoized sort-reach walk per variable sort; when the first pass proposes witness equations (`witness.rs`), one more join per proposing overlap and one unification per two proposals, then at most three more passes of this bound (the full check's two and the load's second)"
//! ```
//!
//! The load-time check that decides which value claims a definition may make.
//!
//! The backend makes two kinds of claim about an application of an equation head (an `anywhere`
//! production that is not a declared function), and about a collection: *free* (every instance
//! is a normal form, distinct from every other normal form) and *defined* (a `value-production`
//! application is defined wherever its arguments are). Both are claims about the normal-form
//! model `M_NF`: each sort is interpreted by the normal forms of the innermost evaluation
//! relation `->E` (a root step only on a term whose arguments are normal forms, priority decided
//! on those arguments), and each symbol by normalizing its application (`docs/compatibility.md`,
//! "Anywhere rules").
//!
//! `M_NF` is well defined and a model of the definition when evaluation terminates (assumed, as
//! every evaluation assumes: A1) and the critical pairs of the executable equations join. This
//! module checks the second precondition once, when the definition is loaded.
//!
//! A sort with no normal form is empty in `M_NF`, while every model of the definition has an
//! element of it (matching-logic carriers are nonempty). So "joined" is read in `M+`: the normal
//! forms of innermost evaluation by `R ∪ W` over the signature with one fresh free constant `*_S`
//! in each sort `S` that is not surely inhabited (`symbols.rs`), where `R` are the executable
//! equations and `W` the witness equations the check adopted ([`ValueClaims::witnesses`],
//! `witness.rs`; empty when none). No witness applies to a term free of the constants, so `M+`
//! agrees with `M_NF` on every such term. `M+` is a model of the definition when every pair of
//! `R ∪ W` joins and `R ∪ W` terminates innermost over that signature (A1+: a premise of its own,
//! derived neither from A1, which is about ground terms of the signature, nor from termination of
//! `R` on open terms, and not checked). The check:
//!
//! 1. the rows of precondition P5 (no executable equation headed by a free constructor or an
//!    injection, or indexed at a collection kind or a bare variable; overload equations of the
//!    shape `g(inj(x1), ..., inj(xn)) = inj(h(x1, ..., xn))`; a unique least common overload for
//!    any two members of a family with a common upper bound), one lookup per equation or family;
//! 2. self pairs: an equation whose left-hand side may match one subject in several ways (a map
//!    or set pattern with a key or element the rest of the left-hand side does not fix,
//!    `undetermined_variables`) is a root pair with itself; it joins when its right-hand side
//!    and `ensures` read only variables every matching binds alike, and is otherwise reported
//!    (`UnresolvedShape::SeveralMatches`);
//! 3. stage 1: the root pairs of the equations rooted at the members of each overload family,
//!    unified without the overload axioms (complete without any premise, since an overload
//!    left-hand side holds only injections of variables below its root). A family all of whose
//!    stage-1 pairs join is confluent: lowering terminates (it descends in the finite overload
//!    order) and is locally confluent, so every term has one lowest form;
//! 4. stage 2: every other root pair (two equations at one index and priority) and every inner
//!    pair (an equation `e1`, a non-variable position `q` strictly below the root of its
//!    left-hand side, and an equation `e2` offered at the head of `l1|q`, at a member of its
//!    overload family, or at a bare variable), unified over normal-form instances with the
//!    overload axioms of confluent families (`unify.rs`). Under the load's scope
//!    ([`CheckScope::Gate`]) only the pairs with a *relevant* equation, one whose closure alone
//!    reaches a symbol some gate site can be asked about, are classified: the others change no
//!    claim, whether they join or not. An inner pair at an argument of `e1` whose `e2` is rooted
//!    at an equation head or an overloaded symbol is classified under every scope: not joined,
//!    it states that `e1` is not shown consistent with `e2`, a finding the load reports whatever
//!    claims it withdraws ([`UnjoinedPair::in_argument`]);
//! 5. hook pairs: each executable equation rooted at a symbol whose hook the evaluator applies
//!    before any equation (`builtin::evaluates`) is a root pair, whatever its priority group, with
//!    each equation of the hook's written meaning, a fixed table of identities of the builtin
//!    (`hooks.rs`), counted apart ([`CheckCounts::hook`]) and seeding only the equation into the
//!    closure; an equation at such a hook without a written meaning is reported on its own
//!    ([`UnjoinedReason::UnmodelledHook`]), and one at a hook no builtin implements is an
//!    ordinary equation. Under the load's scope only a relevant equation is paired;
//! 6. each overlap is refuted (the conjunction of both `requires` simplifies to `\bottom` with
//!    every claim withheld), joined (both sides reach one term by steps valid on every instance,
//!    `join.rs`), or not joined. An overlap over a sort with no normal form is not set aside:
//!    it has no instance whose arguments are normal forms, but every model has an element of
//!    that sort, where both equations hold (`Context::uninhabited_sort`). It is classified like
//!    any other; a pair all of whose non-joined overlaps are over such sorts names the sort
//!    ([`UnjoinedReason::UninhabitedSort`], a label only) and withdraws claims and is reported
//!    like any other pair, since the claims too are read in models with nonempty carriers
//!    (`closure.rs`, the model `M'`). Where such an overlap does not join,
//!    in a pair the load's scope classifies, the first pass proposes witness equations from a
//!    join that reads a stuck partial application at such an element as an open atom, and a
//!    second pass checks every pair again on `R ∪ W`; the full check adopts it only when it
//!    loses nothing, joins more and taints no witness head, and the load's scope reads that
//!    decision and runs its own second pass (`witness.rs`);
//! 7. the taint closure of the non-joined pairs (`closure.rs`) names the symbols whose
//!    applications get no claim.
//!
//! Root pairs give uniqueness of normal forms: two innermost steps at one position both apply to
//! one subject whose arguments are normal forms, so their substitutions are an instance of a
//! root unifier when the equations differ, and differ only on undetermined variables when they
//! are one equation (matching modulo the map and set axioms is not unitary). Inner pairs make `M_NF` satisfy each equation at the valuations where one of its
//! subpatterns reduces. Variable positions need no pair: a variable binds a normal form, so no
//! step ever happens inside a variable's value.
//!
//! The answer is a [`ValueClaims`], stored in the definition. While it is computed the
//! definition holds `ValueClaims::withheld`, which admits no claim, so that no claim the check
//! is about to withdraw can contribute to its own verdict (a `requires` refuted through a claim,
//! a join step through a certified root). Every place that mints a claim asks
//! `ValueClaims::admit` for the index of the term it vouches for.
//!
//! Once the verdict is stored, the load adds to it the instance-normal tokens of the
//! equation-head applications written in the executable left-hand sides that denote one ground
//! term (`BackendDefinition::record_pattern_tokens`, read through `ValueClaims::pattern_token`),
//! so that equation matching reads such an application as the value it denotes, as it reads an
//! equal subject. The withheld verdict holds no token, so the check never reads one.

pub(crate) mod ac_self_pairs;
mod closure;
pub mod conditions;
pub(crate) mod hooks;
pub(crate) mod incremental;
mod join;
mod memo;
pub(crate) mod switches;
pub(crate) mod symbols;
#[cfg(test)]
mod tests;
mod unify;
mod witness;

pub use incremental::BaselineConfluenceCache;

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use rustc_hash::{FxHashMap, FxHashSet};

use k_rust_kore::measure::{self, Counter};

pub(crate) use join::SettledRoot;
pub use unify::UnresolvedShape;

use crate::{
    condition::Condition,
    definition::BackendDefinition,
    instance_normal::InstanceNormal,
    rule::{
        ApartScope, Concreteness, ConstraintKind, Predicate, RewriteRule, RuleRhs, TermIndex,
        rename_apart, term_index,
    },
    simplify::{SimplificationOptions, simplify_predicate_with_solver},
    smt::NoSolver,
    stop::PollBudgetRecord,
    substitution::{Substitution, substitute},
    term::{
        HeadRole, Name, SortNode, Symbol, Term, TermKind, Variable,
        names::{FreshMarker, with_fresh_marker},
    },
};
use unify::{Families, Unifier, computed};

/// The verdict of the load-time check: which term indexes may carry value claims, and the pairs
/// that withdrew the others. Cheap to clone.
#[derive(Clone, Debug)]
pub struct ValueClaims(Arc<Verdict>);

impl ValueClaims {
    /// Whether `self` and `other` produce identical runtime gate answers (same `tainted_symbols`,
    /// `tainted_indexes`, and `pattern_tokens`).
    pub(crate) fn same_gate_as(&self, other: &Self) -> bool {
        match (self.0.as_ref(), other.0.as_ref()) {
            (Verdict::Withheld, Verdict::Withheld) => true,
            (Verdict::Checked(a), Verdict::Checked(b)) => {
                a.tainted_symbols == b.tainted_symbols
                    && a.tainted_indexes == b.tainted_indexes
                    && a.pattern_tokens == b.pattern_tokens
            }
            _ => false,
        }
    }
}

#[derive(Clone, Debug)]
enum Verdict {
    /// The check has not run, or is running: no claim is admitted.
    Withheld,
    Checked(Box<Checked>),
}

#[derive(Clone, Debug, Default)]
struct Checked {
    tainted_symbols: BTreeSet<Name>,
    tainted_indexes: FxHashSet<TermIndex>,
    unjoined: Vec<UnjoinedPair>,
    violations: Vec<Violation>,
    counts: CheckCounts,
    /// The counts of each index and priority group ([`ValueClaims::group_counts`]).
    group_counts: BTreeMap<GroupKey, GroupCounts>,
    /// The instance-normal tokens of the equation-head applications of executable left-hand
    /// sides that denote one ground term, recorded after the check
    /// (`BackendDefinition::record_pattern_tokens`).
    pattern_tokens: FxHashMap<Term, InstanceNormal>,
    /// The witness equations of the verdict (`witness.rs`): those pass 2 read, when the full
    /// check adopted it; empty otherwise.
    witnesses: Vec<Arc<RewriteRule>>,
    /// Test builds: the overload families, with stage 1's verdicts.
    #[cfg(test)]
    families: Option<Families>,
}

/// The constructions of a value claim that ask the gate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum GateSite {
    /// The instance-normal scan of an equation-head application, and the equation heads it reads
    /// by their root in the left-hand sides of the equations it scans
    /// (`term::head::ScannedPatterns`).
    EquationHead,
    /// The instance-normal scan of a collection.
    Collection,
    /// The simplifier's normal-form certificate.
    Certificate,
}

impl GateSite {
    const ALL: [Self; 3] = [Self::EquationHead, Self::Collection, Self::Certificate];

    /// Whether this site can be asked about `index`: the class of indexes it vouches for. The
    /// union over the sites is the set `G` of the relevance filter ([`CheckScope::Gate`]): the
    /// gate's answers are a function of the tainted indexes in `G`, so a pair whose closure
    /// reaches no symbol of `G` changes no answer. [`ValueClaims::admit_at`] asserts in debug
    /// builds that each site asks only within its class, so a site that starts asking about
    /// another class fails until this function, and with it the filter, includes that class.
    pub(crate) fn asks_about(self, definition: &BackendDefinition, index: &TermIndex) -> bool {
        match (self, index) {
            (Self::EquationHead, TermIndex::Symbol(name)) => definition
                .symbols()
                .get(name)
                .is_some_and(|symbol| symbol.attributes.head_role() == HeadRole::EquationHead),
            (Self::Certificate, TermIndex::Symbol(name)) => definition
                .symbols()
                .get(name)
                .is_some_and(|symbol| certified_root(definition, symbol)),
            (Self::Collection, TermIndex::Map | TermIndex::List | TermIndex::Set) => true,
            _ => false,
        }
    }
}

/// Whether the simplifier's normal-form certificate can be asked for an application rooted at
/// `symbol` (`simplify::cacheable_equation_head`): an equation head, or an overloaded symbol.
pub(crate) fn certified_root(definition: &BackendDefinition, symbol: &Symbol) -> bool {
    symbol.attributes.head_role() == HeadRole::EquationHead
        || definition.overloads().is_overloaded(&symbol.name)
}

/// Whether some gate site can be asked about the index of `name`: the symbols of `G`. The other
/// indexes of `G` (collections) are tainted only by the precondition rows, never by the closure.
fn gate_symbol(definition: &BackendDefinition, name: &Name) -> bool {
    let index = TermIndex::Symbol(name.clone());
    GateSite::ALL
        .iter()
        .any(|site| site.asks_about(definition, &index))
}

/// Which candidate pairs stage 2 classifies.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CheckScope {
    /// Only the pairs one of whose equations is *relevant*: the taint closure seeded by that
    /// equation alone reaches a symbol some gate site can be asked about. Each claim this scope
    /// admits is sound on its own classification: the closure's rules have one premise each, so
    /// the closure of a union of seeds is the union of their closures, and a skipped pair's
    /// closure holds no symbol the gate is asked about whether or not the pair joins
    /// (`docs/compatibility.md`, "Anywhere rules"). When both scopes classify each pair this one
    /// classifies alike, every value claim, the taint of every such symbol and every warned pair
    /// are those of [`Self::All`]; classification reads counters that earlier pairs advance (the
    /// spelling of renamed variables) and a per-condition budget of polls, so that equality is tested
    /// (V9), not derived. What differs is the work counted and the non-joined pairs of equations
    /// that are not relevant, which are not computed. The scope of every load.
    ///
    /// Among the pairs it classifies, this scope reads an overlap over a sort with no normal form
    /// as [`Self::All`] does: a pair all of whose non-joined overlaps are over such sorts is
    /// listed ([`UnjoinedReason::UninhabitedSort`]) and withdraws claims and is reported like any
    /// other pair, in both scopes, at the root and in argument position, so the two admit the
    /// same claims and warn alike (`Context::uninhabited_sort` gives the reading).
    ///
    /// Witness equations are decided once, by [`Self::All`] (`witness.rs`): when this scope's
    /// first pass proposes one, the check runs the full check's two passes, takes from them only
    /// the witnesses, the adoption and its condition that no witness head is tainted, and runs
    /// this scope's own second pass with those witnesses. Its counts, pairs and claims are its
    /// own, and each claim it admits rests on its own classification of `R ∪ W`. That no witness
    /// head is tainted in its second pass is checked again there, not assumed (its closure is
    /// contained in the full check's only where the scopes classify alike, which is tested, not
    /// derived): a tainted witness head keeps this scope's first pass. Where the two scopes
    /// classify the relevant pairs alike, they read the same witnesses (tested, V9); where this
    /// scope proposes nothing that the full check would, it keeps its first pass, which only
    /// withdraws more.
    Gate,
    /// Every candidate pair: also the non-joined pairs of equations whose closure reaches no
    /// symbol the gate is asked about (a finding about the definition, independent of claims).
    ///
    /// The contract a client relies on:
    ///
    /// - every candidate pair of every definition is classified (`counts().skipped == 0`),
    ///   whatever the definition declares. Executable function and anywhere equations are
    ///   paired; `[symbolic]` function equations, simplification equations and rewrite rules are
    ///   paired by no check;
    /// - each executable equation rooted at a symbol whose hook the evaluator applies before any
    ///   equation is paired at the root with each equation of the hook's written meaning
    ///   ([`UnjoinedPair::hook`]), and one at such a hook without a written meaning is reported
    ///   ([`UnjoinedReason::UnmodelledHook`]), so the equations at a hooked symbol are shown to
    ///   agree with its builtin wherever the builtin gives a value;
    /// - root pairs are formed within one index and priority group: two groups of one index are
    ///   never paired at the root, since every equation is read with the priority antecedent (it
    ///   holds only where no equation of a higher group applies; the evaluator and the join read
    ///   it so too, `docs/compatibility.md`, the priority reading of `M_NF`). Inner pairs pair an
    ///   equation with the equations of every priority group offered at a subterm's index, at
    ///   the other members of its overload family and at the bare-variable index;
    /// - a client must read [`ValueClaims::violations`] too: an equation a precondition row
    ///   reports (rooted at a free constructor or an injection, indexed at a collection or a bare
    ///   variable, or a misshapen overload equation) is outside the check's reasoning, and its
    ///   overlaps with equations at other indexes are not formed. [`ValueClaims::unjoined`] also
    ///   lists per-equation reports ([`UnjoinedReason::describes_one_equation`]), which are not
    ///   pairs;
    /// - `refuted` and `joined` are sound: a refuted overlap has both `requires` holding on no
    ///   instance in any model of the axioms read as true (the last point); a joined one has
    ///   both reducts reaching one term by innermost steps of `R ∪ W` valid on every instance,
    ///   over the signature with one added constant in each sort that is not surely inhabited
    ///   (`M+`, module documentation), where `W` are the adopted witness equations
    ///   ([`ValueClaims::witnesses`]; empty unless [`ValueClaims::witness_pass_adopted`]). No
    ///   overlap is set aside because a variable of it ranges over a sort with no normal form:
    ///   carriers are nonempty, so every model has an element of that sort, where both
    ///   equations hold. Such an overlap is counted in
    ///   [`CheckCounts::uninhabited`] and classified like any other, and when it does not join
    ///   it is listed with a reason that names the sort ([`UnjoinedReason::UninhabitedSort`])
    ///   and withdraws value claims like any other pair. The witnesses
    ///   are adopted only when their pass loses no pair the first pass joined or refuted. When
    ///   no pair is reported, `M+` is a model of the definition's equations, read with the
    ///   priority antecedent, provided `R ∪ W` terminates innermost over that signature (A1+, a
    ///   premise of its own, not checked; with `W` empty it is termination of evaluation on the
    ///   terms with the added constants);
    /// - a non-joined pair is not shown to join, and may be spurious, for example: its
    ///   conditions are undecided by the solver-free condition reader
    ///   ([`UnjoinedReason::ConditionOpen`]), a simplification stopped on its budget of polls,
    ///   the join ran out of its steps ([`UnjoinedReason::JoinBudget`]), the join refused a step whose definedness it could not
    ///   show ([`UnjoinedReason::JoinRefused`]), the unifier met a shape it does not solve
    ///   ([`UnjoinedReason::Unresolved`]), the two `ensures` differ syntactically
    ///   ([`UnjoinedReason::EnsuresDiffer`]), a right-hand side is not read
    ///   ([`UnjoinedReason::UnsupportedRightHandSide`]), or the reducts are equal in every model
    ///   without the join showing it;
    /// - the verdicts rest on the definition's declarations and axioms, read as true: the
    ///   `total` and `functional` declarations and the simplification and ceil lemmas (they
    ///   decide which terms are `ceil_free` and what `condition_definedness` states), the
    ///   constructor and `injective` declarations (the unifier separates distinct constructor
    ///   roots), the hooks' semantics (a refutation of `X >Int 0` beside `X <=Int 0` reads the
    ///   `INT` hooks), and the subsort and overload axioms; and two axioms of the matching theory
    ///   that are no KORE axioms, injection composition (`inj{B, A}(inj{C, B}(x)) = inj{C, A}(x)`)
    ///   and no confusion between injections (`inj{A, K}(x) = inj{B, K}(y)` only through a common
    ///   subsort of `A` and `B`): the unifier separates injections from incomparable sorts, and the
    ///   condition reader's membership literals read both (`conditions.rs`). The evaluator
    ///   matches modulo both, and the normal-form model satisfies them. Only the backend's value
    ///   claims are withheld while the check runs (`ValueClaims::withheld`).
    All,
}

/// Whether the check reuses the simplification of a condition for every later condition that is
/// the same predicate up to a renaming of its free variables (`memo.rs`). The verdict is the same
/// either way; only the work differs. Every load runs [`Self::On`]; [`Self::Off`] is for the tests
/// that show the two agree.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ConditionMemo {
    On,
    Off,
}

/// Evidence that an index may carry value claims: minted only by [`ValueClaims::admit`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct UntaintedIndex(());

impl ValueClaims {
    /// The verdict that admits no claim: a definition's state before and while its check runs.
    pub(crate) fn withheld() -> Self {
        Self(Arc::new(Verdict::Withheld))
    }

    /// Whether applications or collections at `index` may carry value claims: `Some` exactly
    /// when the check has run and did not taint `index`.
    #[must_use]
    pub(crate) fn admit(&self, index: &TermIndex) -> Option<UntaintedIndex> {
        match &*self.0 {
            Verdict::Withheld => None,
            Verdict::Checked(checked) => {
                (!checked.tainted_indexes.contains(index)).then_some(UntaintedIndex(()))
            }
        }
    }

    /// [`Self::admit`] at one of the gate's sites, unless a test switch admits every index there.
    /// `definition` is the definition whose verdict this is.
    #[must_use]
    pub(crate) fn admit_at(
        &self,
        definition: &BackendDefinition,
        index: &TermIndex,
        site: GateSite,
    ) -> Option<UntaintedIndex> {
        // A symbol the definition does not declare is in none of its equations, so no closure
        // taints it, in any scope.
        debug_assert!(
            site.asks_about(definition, index)
                || matches!(index, TermIndex::Symbol(name) if !definition.symbols().contains_key(name)),
            "the gate site {site:?} is asked about {index:?}, outside its class (GateSite::asks_about)"
        );
        let switches = switches::active();
        let forced = match site {
            GateSite::EquationHead => switches.admit_equation_heads,
            GateSite::Collection => false,
            GateSite::Certificate => switches.admit_certificates,
        };
        if forced {
            return Some(UntaintedIndex(()));
        }
        self.admit(index)
    }

    /// The instance-normal token the load recorded for `pattern`, an equation-head application
    /// written in an executable equation's left-hand side that denotes one ground term, or
    /// `None`: no token was recorded for it, the check has not run, or it is running. The token
    /// is that of the ground term (`BackendDefinition::record_pattern_tokens`), its own only
    /// instance, so it says that the one value `pattern` can denote is that normal form.
    #[must_use]
    pub(crate) fn pattern_token(&self, pattern: &Term) -> Option<InstanceNormal> {
        match &*self.0 {
            Verdict::Withheld => None,
            Verdict::Checked(checked) => {
                if checked.pattern_tokens.is_empty() {
                    return None;
                }
                checked.pattern_tokens.get(pattern).copied()
            }
        }
    }

    /// Record `token`, the instance-normal token of the ground term the equation-head application
    /// `pattern` denotes, after the check (`BackendDefinition::record_pattern_tokens`). A withheld
    /// verdict records nothing: no token is minted while the check runs.
    pub(crate) fn record_pattern_token(&mut self, pattern: Term, token: InstanceNormal) {
        debug_assert!(
            collapse_conjunctions(&pattern)
                .attributes()
                .variables
                .is_empty(),
            "only an application that denotes one ground term is recorded"
        );
        if let Verdict::Checked(checked) = Arc::make_mut(&mut self.0) {
            checked.pattern_tokens.insert(pattern, token);
        }
    }

    /// Test builds: a verdict that admits every index, as if the check had found nothing.
    #[cfg(test)]
    pub(crate) fn admitting_everything() -> Self {
        Self(Arc::new(Verdict::Checked(Box::default())))
    }

    /// The pairs that do not provably join and withdrew claims, in the order they were found.
    #[must_use]
    pub fn unjoined(&self) -> &[UnjoinedPair] {
        match &*self.0 {
            Verdict::Withheld => &[],
            Verdict::Checked(checked) => &checked.unjoined,
        }
    }

    /// The precondition P5 rows the definition violates.
    #[must_use]
    pub fn violations(&self) -> &[Violation] {
        match &*self.0 {
            Verdict::Withheld => &[],
            Verdict::Checked(checked) => &checked.violations,
        }
    }

    /// The symbols whose applications get no value claim, sorted by name. Only the equation
    /// heads among them change what the backend claims; the others are named because the
    /// closure passes through them.
    #[must_use]
    pub fn tainted_symbols(&self) -> Vec<Name> {
        match &*self.0 {
            Verdict::Withheld => Vec::new(),
            Verdict::Checked(checked) => checked.tainted_symbols.iter().cloned().collect(),
        }
    }

    /// The witness equations `W` the verdict was computed with (`docs/compatibility.md`,
    /// "Anywhere rules"): each `p => t` interprets a stuck application of a declared partial
    /// function at an element of a sort with no normal form, in the model `M+`. The full check
    /// proposes them in a first pass, validates them by checking every pair again with them, and
    /// adopts them only when that pass loses nothing, joins more and taints no witness head;
    /// the load's scope reads the full check's decision. Empty when no witness was adopted
    /// ([`Self::witness_pass_adopted`]). Each is an executable equation of the lowest priority
    /// at its index, which no evaluation reads: it never applies to a term free of the added
    /// constants.
    #[must_use]
    pub fn witnesses(&self) -> &[Arc<RewriteRule>] {
        match &*self.0 {
            Verdict::Withheld => &[],
            Verdict::Checked(checked) => &checked.witnesses,
        }
    }

    /// Whether the verdict is that of the pass with witness equations ([`Self::witnesses`]):
    /// `false` when no witness was proposed or the full check kept the first pass
    /// ([`CheckCounts::witness_pass`]).
    #[must_use]
    pub fn witness_pass_adopted(&self) -> bool {
        self.counts().witness_pass == WitnessPass::Adopted
    }

    /// The work the check did.
    #[must_use]
    pub fn counts(&self) -> CheckCounts {
        match &*self.0 {
            Verdict::Withheld => CheckCounts::default(),
            Verdict::Checked(checked) => checked.counts,
        }
    }

    /// The work the check did in each index and priority group of executable equations
    /// ([`GroupKey`]), within which root pairs are formed; a group that holds only `[symbolic]`
    /// function equations is listed too. Empty for a withheld verdict: nothing was classified.
    ///
    /// A verdict with witness equations ([`ValueClaims::witnesses`]) also lists the witness
    /// group of each index that has one. Summed over the groups, `equations` is
    /// [`CheckCounts::equations`] plus [`CheckCounts::witnesses`], `root_pairs +
    /// inner_pairs` is [`CheckCounts::pairs`], `self_pairs` is [`CheckCounts::several_matches`],
    /// `skipped`, `overlaps`, `uninhabited`, `refuted` and `joined` are their totals (overlaps and
    /// joins of self pairs included), and `not_joined` is the number of pairs in
    /// [`Self::unjoined`] that are not per-equation reports
    /// ([`UnjoinedReason::describes_one_equation`]); debug builds assert it on every check.
    /// Under [`CheckScope::All`] each group of `n` executable equations has `n(n-1)/2`
    /// `root_pairs` and no `skipped` pair by construction: that scope forms and classifies every
    /// root pair of every group. The identity is therefore no evidence that an overlap was
    /// classified; checking it guards only against reading a [`CheckScope::Gate`] verdict. The
    /// overlaps no group counts are those the [`CheckScope::All`] contract leaves unformed or
    /// unpaired: an equation a precondition row of [`Self::violations`] reports (a bare-variable
    /// equation is offered beside every index, and its root overlaps with other indexes are not
    /// formed); `[symbolic]` function equations, simplification equations and rewrite rules,
    /// which no check pairs; and root overlaps across the priority groups of one index, which
    /// are not overlaps under the priority reading. A pair is counted only in its first
    /// equation's group ([`GroupCounts`]), so the non-joined pairs touching one equation are
    /// [`Self::unjoined`] filtered by [`UnjoinedPair::first`] and [`UnjoinedPair::second`].
    /// The load's shortcut ([`CheckScope::Gate`] on a definition where no pair can change a
    /// claim or be named) classifies and skips no pair, so its groups count only their
    /// equations.
    #[must_use]
    pub fn group_counts(&self) -> &BTreeMap<GroupKey, GroupCounts> {
        static NONE: BTreeMap<GroupKey, GroupCounts> = BTreeMap::new();
        match &*self.0 {
            Verdict::Withheld => &NONE,
            Verdict::Checked(checked) => &checked.group_counts,
        }
    }

    /// Where this verdict and `other`, two verdicts of `definition` (in two scopes), would make
    /// different value claims or warn about different pairs: the tainted symbols some gate site
    /// can be asked about, the tainted indexes that are not symbols (the precondition rows), the
    /// gate's answer at every site for every symbol of the definition and every collection
    /// index, and the pairs that withdraw a claim (equations, position, reason, overlapped term as
    /// spelled canonically, withdrawn symbols).
    /// Empty when they agree.
    #[must_use]
    pub fn claim_differences(
        &self,
        other: &ValueClaims,
        definition: &BackendDefinition,
    ) -> Vec<String> {
        let (Verdict::Checked(left), Verdict::Checked(right)) = (&*self.0, &*other.0) else {
            return vec!["a verdict is withheld".into()];
        };
        let mut differences = Vec::new();
        let gate_tainted = |checked: &Checked| {
            checked
                .tainted_symbols
                .iter()
                .filter(|name| gate_symbol(definition, name))
                .cloned()
                .collect::<BTreeSet<_>>()
        };
        let (left_gate, right_gate) = (gate_tainted(left), gate_tainted(right));
        if left_gate != right_gate {
            differences.push(format!(
                "tainted symbols the gate is asked about: {left_gate:?} against {right_gate:?}"
            ));
        }
        let rows = |checked: &Checked| {
            checked
                .tainted_indexes
                .iter()
                .filter(|index| !matches!(index, TermIndex::Symbol(_)))
                .cloned()
                .collect::<BTreeSet<_>>()
        };
        let (left_rows, right_rows) = (rows(left), rows(right));
        if left_rows != right_rows {
            differences.push(format!(
                "tainted indexes of the rows: {left_rows:?} against {right_rows:?}"
            ));
        }
        let indexes = definition
            .symbols()
            .keys()
            .map(|name| TermIndex::Symbol(name.clone()))
            .chain([TermIndex::Map, TermIndex::List, TermIndex::Set]);
        for index in indexes {
            for site in GateSite::ALL {
                if site.asks_about(definition, &index)
                    && self.admit(&index).is_some() != other.admit(&index).is_some()
                {
                    differences.push(format!("the gate's answer at {site:?} for {index:?}"));
                }
            }
        }
        let warned = |checked: &Checked| {
            checked
                .unjoined
                .iter()
                .filter(|pair| pair.reported())
                .map(|pair| {
                    (
                        format!("{:?}", pair.first),
                        format!("{:?}", pair.second),
                        pair.position.clone(),
                        pair.reason.to_string(),
                        pair.overlap.clone(),
                        pair.withdrawn.clone(),
                    )
                })
                .collect::<BTreeSet<_>>()
        };
        let witnesses = |checked: &Checked| {
            checked
                .witnesses
                .iter()
                .map(|rule| rule.attributes.unique_id.clone())
                .collect::<Vec<_>>()
        };
        if witnesses(left) != witnesses(right) {
            differences.push(format!(
                "witness equations: {:?} against {:?}",
                witnesses(left),
                witnesses(right)
            ));
        }
        let (left_warned, right_warned) = (warned(left), warned(right));
        if left_warned != right_warned {
            differences.push(format!(
                "warned pairs: {} against {}, differing in {:?}",
                left_warned.len(),
                right_warned.len(),
                left_warned
                    .symmetric_difference(&right_warned)
                    .map(|(first, second, position, reason, overlap, withdrawn)| format!(
                        "{first} / {second} at {position:?} on {overlap:?} ({reason}) withdrawing {withdrawn:?}"
                    ))
                    .collect::<Vec<_>>()
            ));
        }
        differences
    }

    /// Where this verdict and `other`, two verdicts of one definition in one scope, differ: the
    /// tainted symbols and indexes, the precondition rows (equation and kind), and every
    /// non-joined pair (equations by unique id, position, reason, overlapped term as spelled
    /// canonically, withdrawn symbols, and whether it withdraws a claim). Empty when they agree;
    /// the counts are compared by the caller ([`Self::counts`]).
    #[must_use]
    pub fn verdict_differences(&self, other: &ValueClaims) -> Vec<String> {
        let (Verdict::Checked(left), Verdict::Checked(right)) = (&*self.0, &*other.0) else {
            return vec!["a verdict is withheld".into()];
        };
        let mut differences = Vec::new();
        if left.tainted_symbols != right.tainted_symbols {
            differences.push(format!(
                "tainted symbols: {:?} against {:?}",
                left.tainted_symbols, right.tainted_symbols
            ));
        }
        let indexes = |checked: &Checked| {
            checked
                .tainted_indexes
                .iter()
                .cloned()
                .collect::<BTreeSet<_>>()
        };
        if indexes(left) != indexes(right) {
            differences.push(format!(
                "tainted indexes: {:?} against {:?}",
                indexes(left),
                indexes(right)
            ));
        }
        let unique_id = |rule: &RewriteRule| rule.attributes.unique_id.clone();
        let rows = |checked: &Checked| {
            checked
                .violations
                .iter()
                .map(|violation| {
                    (
                        violation.rule.as_deref().map(unique_id),
                        violation.kind.to_string(),
                    )
                })
                .collect::<Vec<_>>()
        };
        if rows(left) != rows(right) {
            differences.push(format!(
                "precondition rows: {:?} against {:?}",
                rows(left),
                rows(right)
            ));
        }
        let pairs = |checked: &Checked| {
            let mut pairs = checked
                .unjoined
                .iter()
                .map(|pair| {
                    (
                        unique_id(&pair.first),
                        unique_id(&pair.second),
                        pair.position.clone(),
                        pair.reason.to_string(),
                        pair.overlap.clone(),
                        pair.withdrawn.clone(),
                        pair.relevant(),
                    )
                })
                .collect::<Vec<_>>();
            pairs.sort();
            pairs
        };
        if pairs(left) != pairs(right) {
            differences.push(format!(
                "non-joined pairs: {:?} against {:?}",
                pairs(left),
                pairs(right)
            ));
        }
        let witnesses = |checked: &Checked| {
            checked
                .witnesses
                .iter()
                .map(|rule| rule.attributes.unique_id.clone())
                .collect::<Vec<_>>()
        };
        if witnesses(left) != witnesses(right) {
            differences.push(format!(
                "witness equations: {:?} against {:?}",
                witnesses(left),
                witnesses(right)
            ));
        }
        differences
    }
}

/// What the check counted.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CheckCounts {
    /// Executable equations checked.
    pub equations: usize,
    /// Candidate pairs unified (root and inner).
    pub pairs: usize,
    /// Overlaps found (unifiers of candidate pairs).
    pub overlaps: usize,
    /// Of the overlaps, those over a sort with no normal form (a variable of the overlap ranges
    /// over one): they have no instance whose arguments are normal forms, but they are not set
    /// aside, since every model has an element of that sort; each is also counted as refuted,
    /// joined or not joined, and a pair whose only non-joined overlaps are over such sorts names
    /// the sort ([`UnjoinedReason::UninhabitedSort`]) and withdraws claims like any other.
    pub uninhabited: usize,
    /// Overlaps refuted by their conditions.
    pub refuted: usize,
    /// Overlaps joined.
    pub joined: usize,
    /// Pairs not joined (including unresolved and per-equation reports).
    pub unjoined: usize,
    /// Branch states the unifier explored.
    pub unifier_branches: usize,
    /// Steps the join took.
    pub join_steps: usize,
    /// Conditions given to the predicate simplifier (to be refuted or decided), including those
    /// the memo answered. Each is answered in exactly one way, so this is the sum of
    /// `condition_memo_hits`, `key_simplifications` and `as_written_simplifications`.
    pub simplifier_calls: usize,
    /// Of those, the conditions answered from the memo of condition simplifications
    /// ([`ConditionMemo`]), with no simplification; zero with the memo off.
    pub condition_memo_hits: usize,
    /// Of those, the conditions whose memo key (the condition with its free variables renamed
    /// canonically, `memo.rs`) was simplified: one per key with the memo on, none with it off.
    pub key_simplifications: usize,
    /// Of those, the conditions simplified as written and not through their key: every
    /// condition with the memo off, and with it on each condition whose key's answer the memo
    /// refused earlier in the check.
    pub as_written_simplifications: usize,
    /// Of the key simplifications, those whose answer the memo refused (renaming it back could
    /// capture or share a variable): the condition is then simplified as written too. The
    /// simplifications run are `key_simplifications + as_written_simplifications` plus these.
    pub condition_memo_refusals: usize,
    /// Equations whose left-hand side may match one subject in several ways (a map or set
    /// pattern with an entry the rest of the left-hand side does not fix): each is a root pair
    /// with itself, counted among the overlaps and as joined or not joined.
    pub several_matches: usize,
    /// Overload families, and those found confluent by stage 1.
    pub families: usize,
    pub confluent_families: usize,
    /// Executable equations whose taint closure alone reaches a symbol some gate site can be
    /// asked about ([`CheckScope::Gate`]).
    pub relevant_equations: usize,
    /// Stage-2 candidate pairs not classified because neither equation is relevant (zero under
    /// [`CheckScope::All`]); `pairs` does not count them.
    pub skipped: usize,
    /// Simplifications of the check that spent their budget of polls for a stop (the bound on
    /// the work of one simplification, `docs/backend-port.md`), each of which decided nothing:
    /// one per condition answered (a memo hit counts its key's), per definedness of an
    /// instance's conditions, and per hooked application the join evaluated. Where the budget
    /// stops a simplification is a function of the definition, so these stops are part of the
    /// verdict and the same on every load, with the memo or without it.
    pub condition_budget_stops: usize,
    /// Simplifications of the check, counted as for `condition_budget_stops`, during which the
    /// simplifier ran out of native stack (a
    /// [`StopCause::StackExhausted`](crate::stop::StopCause::StackExhausted) stop was minted,
    /// whether or not a site dismissed it), each of which decided nothing. Unlike the poll
    /// budget, the stack the simplifier may use depends on the loading thread's stack, on the
    /// stack other threads of the process hold at the time (`nesting`), and on the build profile,
    /// so the verdict is a function of the definition only when this is zero.
    pub condition_stack_stops: usize,
    /// The executable equations at hooked symbols and their pairs with the written meanings of
    /// the hooks ([`HookCounts`]), counted apart from `pairs`, `overlaps`, `uninhabited`,
    /// `refuted`, `joined` and the group counts; `unjoined` counts the hook pairs not joined.
    pub hook: HookCounts,
    /// The witness equations the verdict was computed with ([`ValueClaims::witnesses`]), which
    /// `equations` does not count; their pairs are counted with the others.
    pub witnesses: usize,
    /// Whether the check proposed witness equations, and whether the full check adopted the
    /// pass that reads them ([`WitnessPass`]). The other counts are those of the pass whose
    /// verdict this is.
    pub witness_pass: WitnessPass,
}

/// What the check did with witness equations ([`CheckCounts::witness_pass`]).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum WitnessPass {
    /// No overlap the load's relevance filter classifies proposed a witness: one pass.
    #[default]
    NotProposed,
    /// Witnesses were proposed, and the full check adopted its pass with them
    /// ([`ValueClaims::witnesses`]).
    Adopted,
    /// Witnesses were proposed, and the first pass, without witnesses, was kept: none survived
    /// the conflicts, the full check proposed none, or its pass with them lost a pair, joined
    /// nothing more or tainted a witness head.
    Kept,
}

/// What the check counted of the executable equations rooted at a hooked symbol
/// ([`CheckCounts::hook`]). An equation at a hook the evaluator applies before any equation
/// (`builtin::evaluates`) is paired at the root with each equation of the hook's written meaning
/// ([`UnjoinedPair::hook`]), or reported when the hook has none in this definition
/// ([`UnjoinedReason::UnmodelledHook`]); an equation at a hook the evaluator never applies is an
/// ordinary equation, read as the hook's meaning, and gets no hook pair.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct HookCounts {
    /// Executable equations rooted at a symbol that carries a hook.
    pub equations: usize,
    /// Of those, the equations at a hook the evaluator never applies.
    pub unevaluated: usize,
    /// Of those, the equations at an evaluated hook without a written meaning here, each
    /// reported ([`UnjoinedReason::UnmodelledHook`]).
    pub unmodelled: usize,
    /// Hook pairs classified: an equation and one equation of its hook's written meaning.
    pub pairs: usize,
    /// Hook pairs not classified because the equation is not relevant ([`CheckScope::Gate`];
    /// zero under [`CheckScope::All`]).
    pub skipped: usize,
    /// Overlaps of hook pairs found, and of them those over a sort with no normal form, those
    /// refuted and those joined. No overlap is separated by an uninhabited sort: it is refuted,
    /// joined or not joined like any other ([`CheckCounts::uninhabited`]).
    pub overlaps: usize,
    pub uninhabited: usize,
    pub refuted: usize,
    pub joined: usize,
    /// Hook pairs not shown to join, each in [`ValueClaims::unjoined`].
    pub not_joined: usize,
}

impl CheckCounts {
    /// The counts that do not depend on the memo of condition simplifications: these, with
    /// the memo's own work (its hits, key simplifications, as-written simplifications and
    /// refusals) zeroed. The check with and without the memo agrees on them.
    #[must_use]
    pub fn without_memo_work(self) -> Self {
        Self {
            condition_memo_hits: 0,
            key_simplifications: 0,
            as_written_simplifications: 0,
            condition_memo_refusals: 0,
            ..self
        }
    }
}

/// An index and priority group of the function theory: the executable equations indexed at
/// `index` with priority `priority`. Equation selection offers them, at a term with that index,
/// together with the equations of the [`TermIndex::Variable`] group of the same priority, which
/// the check does not root-pair with them (a precondition row reports each Variable-indexed
/// equation, [`ValueClaims::violations`]). It is the lookup key of
/// [`ValueClaims::group_counts`], so a client builds one to read a group.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct GroupKey {
    /// The index of the group's left-hand sides.
    pub index: TermIndex,
    /// The group's priority (a lower number is tried first).
    pub priority: u64,
}

/// What the check counted in one index and priority group ([`ValueClaims::group_counts`]).
/// A pair is counted in the group of its first equation: a root pair in the group of its two
/// equations (an overload family's stage-1 pairs in their member's group), an inner pair in the
/// group of the equation whose left-hand side holds the position (whatever group the second
/// equation is in), a self pair in its equation's group. The precondition rows and the
/// per-equation reports are not pairs and are not counted here. Fields may be added, so a client
/// outside this crate reads one and cannot build or exhaustively destructure it.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
#[non_exhaustive]
pub struct GroupCounts {
    /// The group's executable equations.
    pub equations: usize,
    /// The group's `[symbolic]` function equations, which are not executable equations: no check
    /// pairs them, so an edit to one is outside every verdict.
    pub symbolic_equations: usize,
    /// Root pairs of two of the group's equations classified.
    pub root_pairs: usize,
    /// Self pairs: the group's equations whose left-hand side may match one subject in several
    /// ways ([`CheckCounts::several_matches`]).
    pub self_pairs: usize,
    /// Inner pairs classified whose first equation is in the group.
    pub inner_pairs: usize,
    /// Root and inner pairs not classified because neither equation is relevant
    /// ([`CheckCounts::skipped`]; zero under [`CheckScope::All`]).
    pub skipped: usize,
    /// Overlaps found (unifiers of the group's pairs), self pairs included.
    pub overlaps: usize,
    /// Of those, the overlaps over a sort with no normal form ([`CheckCounts::uninhabited`]).
    pub uninhabited: usize,
    /// Of those, the overlaps refuted by their conditions.
    pub refuted: usize,
    /// Of those, the overlaps joined, self pairs included.
    pub joined: usize,
    /// Pairs (root, inner and self) not shown to join, one per pair: the check stops a pair at
    /// its first overlap that does not join, and counts a pair whose unification it does not
    /// decide here too.
    pub not_joined: usize,
}

/// Where the per-group counts, summed over the groups, differ from the totals `counts` and the
/// non-joined pairs `unjoined` (the relations [`ValueClaims::group_counts`] states); empty when
/// they agree.
fn group_sums_differ(
    counts: &CheckCounts,
    groups: &BTreeMap<GroupKey, GroupCounts>,
    unjoined: &[UnjoinedPair],
) -> Vec<String> {
    let sum = |field: fn(&GroupCounts) -> usize| groups.values().map(field).sum::<usize>();
    let pairs = unjoined
        .iter()
        .filter(|pair| !pair.reason.describes_one_equation() && pair.hook.is_none())
        .count();
    [
        (
            "equations",
            sum(|group| group.equations),
            counts.equations + counts.witnesses,
        ),
        (
            "root and inner pairs",
            sum(|group| group.root_pairs + group.inner_pairs),
            counts.pairs,
        ),
        (
            "self pairs",
            sum(|group| group.self_pairs),
            counts.several_matches,
        ),
        ("skipped", sum(|group| group.skipped), counts.skipped),
        ("overlaps", sum(|group| group.overlaps), counts.overlaps),
        (
            "uninhabited",
            sum(|group| group.uninhabited),
            counts.uninhabited,
        ),
        ("refuted", sum(|group| group.refuted), counts.refuted),
        ("joined", sum(|group| group.joined), counts.joined),
        ("not joined", sum(|group| group.not_joined), pairs),
    ]
    .into_iter()
    .filter(|(_, summed, total)| summed != total)
    .map(|(name, summed, total)| format!("{name}: {summed} over the groups, {total} in all"))
    .collect()
}

/// A critical pair that does not provably join, or an executable equation that the evaluator
/// never applies as written, with what the check found.
#[derive(Clone, Debug)]
pub struct UnjoinedPair {
    /// The equation whose left-hand side holds the overlap position.
    pub first: Arc<RewriteRule>,
    /// The equation applied at the position (the first one again for a per-equation report).
    pub second: Arc<RewriteRule>,
    /// The position in `first`'s left-hand side, as argument indexes (`\and` conjuncts count as
    /// arguments 0 and 1); empty for the root.
    pub position: Vec<usize>,
    /// The overlapped term, `first`'s left-hand side under the unifier, when there is one.
    pub overlap: Option<Term>,
    /// The two one-step reducts of the overlap (`None` for `\bottom`).
    pub sides: Option<(Option<Term>, Option<Term>)>,
    /// What the join reached from each side (`None` for `\bottom`).
    pub reached: Option<(Option<Term>, Option<Term>)>,
    /// The subterm at which the join refused a step, if it refused one.
    pub refused: Option<Term>,
    /// The conjunction of both equations' `requires` at the overlap (each term's definedness
    /// stated), simplified as the check simplified it: with no assumption, no solver and every
    /// claim withheld, so that it holds exactly where the conjunction holds, in every model.
    /// [`Predicate::True`] when the pair has no `requires` or the conjunction simplified to
    /// `\top` (then [`UnjoinedReason::DifferentResults`] is kept: the reducts differ wherever
    /// the overlap is defined; unless a `requires` reads a row, whose `\top` holds only as the
    /// load reads its encoding, `Context::conditions`). `None` when the check reached no condition (no overlap, or a
    /// per-equation report), could not simplify it (a failure or a stop), or refuted it only as
    /// the load reads a `requires` encoding in a position that is not positive
    /// (`Context::conditions`).
    pub conditions: Option<Predicate>,
    pub reason: UnjoinedReason,
    /// The symbols some gate site is asked about (equation heads and overloaded symbols) that the
    /// taint closure of this pair alone withdraws, sorted: empty when the pair changes no claim.
    pub withdrawn: Vec<Name>,
    /// Whether `position` is in an argument of `first`'s left-hand side and `second` is rooted at
    /// an equation head or an overloaded symbol ([`Self::in_argument`]).
    pub rewrites_argument: bool,
    /// For a hook pair, the hook of `first`'s root symbol: `second` is then an equation of that
    /// hook's written meaning (labelled `{hook} meaning {i}`), not an equation of the definition,
    /// and the pair states that `first` is not shown to agree with the hook's builtin where the
    /// builtin gives a value.
    pub hook: Option<Name>,
}

impl UnjoinedPair {
    /// Whether the pair withdraws a value claim: the pairs the backend reports.
    #[must_use]
    pub fn relevant(&self) -> bool {
        !self.withdrawn.is_empty()
    }

    /// Whether the backend reports the pair: it withdraws a value claim, it is a report on one
    /// equation the evaluator never applies as written ([`UnjoinedReason::describes_one_equation`]),
    /// or it is an inner pair at an argument of `first` ([`Self::in_argument`]); the last two
    /// hold whether or not the definition makes claims. An equation holding an open literal
    /// ([`UnjoinedReason::OpenLiteral`]) is reported only where it withdraws a claim, like a pair:
    /// an execution applies it as written (and marks the run), so it is no equation the evaluator
    /// never applies, and the evaluations that withhold it say so where they meet it. A pair over
    /// a sort with no normal form ([`Self::over_uninhabited_sort`]) is reported by the same rule.
    /// A hook pair ([`Self::hook`]) is reported at load only when it withdraws a claim: the load
    /// classifies the hook pairs of relevant equations only, by the owner's gate decision on
    /// FZ-CONFLUENCE (2026-10-24: "hook disagreements are not named at load; `UnmodelledHook`
    /// always is"); the full check lists every one in [`ValueClaims::unjoined`].
    #[must_use]
    pub fn reported(&self) -> bool {
        self.relevant()
            || (self.reason.describes_one_equation()
                && !matches!(
                    self.reason,
                    UnjoinedReason::OpenLiteral(_) | UnjoinedReason::AxiomReading(_)
                ))
            || self.in_argument()
    }

    /// Whether the pair's overlap ranges over a sort with no normal form
    /// ([`UnjoinedReason::UninhabitedSort`]): a label on a pair that withdraws and is reported
    /// like any other, since every model has an element of that sort (`Context::uninhabited_sort`).
    #[must_use]
    pub fn over_uninhabited_sort(&self) -> bool {
        matches!(self.reason, UnjoinedReason::UninhabitedSort { .. })
    }

    /// The pair with its reason wrapped in [`UnjoinedReason::UninhabitedSort`] when `sort` is
    /// the sort with no normal form its overlap ranges over.
    fn over_uninhabited(self, sort: Option<Name>) -> Self {
        match sort {
            Some(sort) => Self {
                reason: UnjoinedReason::UninhabitedSort {
                    sort,
                    reason: Box::new(self.reason),
                },
                ..self
            },
            None => self,
        }
    }

    /// Whether the pair is an inner pair at an argument of `first`'s left-hand side whose
    /// `second` is rooted at an equation head or an overloaded symbol: `second` rewrites some
    /// instance of an argument pattern of `first`. Both equations are axioms, so at
    /// such an instance the application `first` rewrites equals both `first`'s right-hand side
    /// and the application with the rewritten argument. Not joined, the two are not shown equal,
    /// so `first` is not shown consistent with `second` there: the condition that keeps an
    /// equation with an anywhere head in an argument consistent (its argument pattern is normal
    /// on every instance, or every such pair joins) is not shown to hold
    /// (`docs/compatibility.md`, "Anywhere heads in equation arguments").
    #[must_use]
    pub fn in_argument(&self) -> bool {
        self.rewrites_argument
    }

    /// The pair's terms, in order: the overlap, the two reducts, what the join reached from
    /// each, the refused subterm.
    fn terms(&self) -> impl Iterator<Item = &Term> {
        fn both(terms: &Option<(Option<Term>, Option<Term>)>) -> [Option<&Term>; 2] {
            terms.as_ref().map_or([None, None], |(left, right)| {
                [left.as_ref(), right.as_ref()]
            })
        }
        [self.overlap.as_ref()]
            .into_iter()
            .chain(both(&self.sides))
            .chain(both(&self.reached))
            .chain([self.refused.as_ref()])
            .flatten()
    }

    /// Renames every variable the check minted in the pair's terms (a name with `!`, which no
    /// KORE identifier has: the second equation renamed apart, the unifier's and the join's
    /// fresh variables, all spelled `{base}!{marker}{counter}`, `FreshMarker`) to its base name,
    /// its marker and a counter from 0 in order of first occurrence over [`Self::terms`]. Those
    /// names otherwise carry the thread's counters, which every pair classified before this one
    /// advanced, so the same pair would be spelled differently in the two scopes or after any
    /// change to what the check classifies first.
    /// The renaming is injective (one counter for all), its names meet no variable it keeps
    /// (those have no `!`), and terms have no binders, so the terms mean what they meant.
    fn spell_canonically(&mut self) {
        let mut seen = FxHashSet::default();
        let mut order = Vec::new();
        for term in self.terms() {
            memo::first_occurrences(term, &mut seen, &mut order);
        }
        if let Some(conditions) = &self.conditions {
            conditions
                .visit_terms(&mut |term| memo::first_occurrences(term, &mut seen, &mut order));
        }
        let renaming = order
            .into_iter()
            .filter(|variable| variable.name.contains('!'))
            .enumerate()
            .map(|(counter, variable)| {
                let (base, minted) = variable
                    .name
                    .split_once('!')
                    .expect("the filter keeps names with `!`");
                let marker = minted
                    .split(|character: char| !character.is_ascii_alphabetic())
                    .next()
                    .unwrap_or_default();
                let name = format!("{base}!{marker}{counter}");
                let renamed = Term::variable(variable.with_name(name));
                (variable, renamed)
            })
            .collect::<Substitution>();
        if renaming.is_empty() {
            return;
        }
        let rename = |term: &mut Option<Term>| {
            if let Some(term) = term {
                *term = substitute(term, &renaming);
            }
        };
        rename(&mut self.overlap);
        for terms in [&mut self.sides, &mut self.reached].into_iter().flatten() {
            rename(&mut terms.0);
            rename(&mut terms.1);
        }
        rename(&mut self.refused);
        if let Some(conditions) = &mut self.conditions {
            let renamed =
                Condition::new(vec![conditions.clone()]).rename(|variable| {
                    match renaming.get(variable).map(Term::kind) {
                        Some(TermKind::Variable(renamed)) => renamed.clone(),
                        _ => variable.clone(),
                    }
                });
            if let Some(predicate) = renamed.iter().next() {
                *conditions = predicate.clone();
            }
        }
    }
}

/// Why a pair does not provably join.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UnjoinedReason {
    /// The join ended in two different terms.
    DifferentResults,
    /// The join ran out of steps or term size.
    JoinBudget,
    /// The join refused a step that would bind or erase a subterm it could not show defined.
    JoinRefused,
    /// The sides differ and a `requires` of the pair is neither refuted nor shown to hold.
    ConditionOpen,
    /// The two equations' `ensures` differ at the overlap.
    EnsuresDiffer,
    /// The unifier met a shape it does not decide.
    Unresolved(UnresolvedShape),
    /// The equation's right-hand side or `ensures` has variables its left-hand side does not
    /// bind: the evaluator never applies it, yet it is an axiom.
    UnboundResultVariables,
    /// The equation's left-hand side holds an application of a declared function, a macro or an
    /// uninterpreted symbol below its root: the evaluator applies it only where the subject
    /// spells that application, never where the argument holds the value the application
    /// computes, yet it is an axiom.
    ComputedBelowRoot(Name),
    /// A right-hand side the join does not read (a disjunction, `\top` or predicates).
    UnsupportedRightHandSide,
    /// The overlap ranges over `sort`, a sort with no normal form, and does not join there for
    /// `reason`; every other overlap of the pair joins, is refuted, or is over such a sort too.
    /// Such an overlap has no instance whose arguments are normal forms, yet every model of the
    /// definition has an element of `sort` (matching-logic carriers are nonempty), at which both
    /// equations hold: a pair whose reducts differ there identifies them in every model. Such a
    /// pair withdraws value claims and is reported at load like any other; the reason only names
    /// the sort ([`UnjoinedPair::over_uninhabited_sort`]).
    UninhabitedSort {
        /// The sort, by its KORE name: the least by name when several apply.
        sort: Name,
        /// Why the overlap does not join; never itself `UninhabitedSort`.
        reason: Box<UnjoinedReason>,
    },
    /// The equation is rooted at a symbol whose hook the evaluator applies before any equation,
    /// and the check has no written meaning for that hook in this definition (none is written, or
    /// a hook, sort or literal it names is not declared at the needed signature), so the equation
    /// is not shown to agree with the hook where the hook gives a value; yet it is an axiom.
    UnmodelledHook(Name),
    /// The equation holds this literal, as written, whose element the definition leaves open
    /// (`crate::literal`, class `literal`): no overlap of the equation is refuted or joined on
    /// that element, so it is paired with no equation; yet it is an axiom. Only an equation the
    /// evaluator applies as written has this reason: one that also holds an application below
    /// its root or an unbound right-hand side variable is reported by that reason instead.
    OpenLiteral(String),
    /// The equation rests on a reading of this registry parameter, which the frontend took of its
    /// K text and lists on it (`rule::RuleAttributes::frontend_readings`): what it states, and
    /// so every overlap's verdict, holds under that reading only, and the check takes no reading,
    /// so it is paired with no equation, as an open literal's is; yet it is an axiom. Reported,
    /// and given precedence, as [`Self::OpenLiteral`] is.
    AxiomReading(&'static str),
}

impl UnjoinedReason {
    /// Whether the reason is about one equation alone, not a pair: an equation the evaluator does
    /// not apply to every subject it describes, although the definition states it as an axiom.
    #[must_use]
    pub fn describes_one_equation(&self) -> bool {
        matches!(
            self,
            Self::UnboundResultVariables
                | Self::ComputedBelowRoot(_)
                | Self::UnmodelledHook(_)
                | Self::OpenLiteral(_)
                | Self::AxiomReading(_)
        )
    }
}

impl std::fmt::Display for UnjoinedReason {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::DifferentResults => formatter.write_str("the two reducts reach different terms"),
            Self::JoinBudget => formatter.write_str("the join ran out of steps or cases"),
            Self::JoinRefused => formatter.write_str(
                "a join step would bind or erase a subterm not shown defined on every instance",
            ),
            Self::ConditionOpen => {
                formatter.write_str("the conditions are neither refuted nor enough to join")
            }
            Self::EnsuresDiffer => formatter.write_str("the two equations' ensures differ"),
            Self::Unresolved(shape) => write!(formatter, "the overlap has {shape}"),
            Self::UnboundResultVariables => formatter
                .write_str("the right-hand side has variables the left-hand side does not bind"),
            Self::ComputedBelowRoot(symbol) => write!(
                formatter,
                "the left-hand side holds an application of `{symbol}` below its root, which the evaluator never rewrites to it"
            ),
            Self::UnsupportedRightHandSide => {
                formatter.write_str("the right-hand side is not a term")
            }
            Self::UninhabitedSort { sort, reason } => write!(
                formatter,
                "{reason}, at an overlap over `{sort}`, a sort with no normal form: it has no instance whose arguments are normal forms (evaluation reaches it only at an argument that is not one, under that argument's definedness), but every model has an element of `{sort}`, where both equations hold"
            ),
            Self::UnmodelledHook(hook) => write!(
                formatter,
                "the equation is at a symbol hooked to `{hook}`, which the evaluator applies before any equation, and the check has no written meaning for `{hook}` to pair it with"
            ),
            Self::OpenLiteral(literal) => write!(
                formatter,
                "the equation holds the literal `{literal}`, whose element the definition leaves open, so no overlap is decided on it"
            ),
            Self::AxiomReading(parameter) => write!(
                formatter,
                "the equation states its K text only under a reading of `{parameter}`, which the check takes none of, so no overlap is decided on it"
            ),
        }
    }
}

impl std::fmt::Display for ViolationKind {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ConstructorHeaded(symbol) => {
                write!(
                    formatter,
                    "an executable equation is headed by the constructor `{symbol}`"
                )
            }
            Self::InjectionHeaded => {
                formatter.write_str("an executable equation is headed by a sort injection")
            }
            Self::IndexedAt(index) => {
                write!(formatter, "an executable equation is indexed at {index:?}")
            }
            Self::OverloadShape(symbol) => write!(
                formatter,
                "an overload equation of `{symbol}` does not have the shape g(inj(x1), ..., inj(xn)) = inj(h(x1, ..., xn))"
            ),
            Self::NoLeastCommonOverload(left, right) => write!(
                formatter,
                "the overloads `{left}` and `{right}` have no unique least common overload"
            ),
            Self::PinnedByInjectiveTotal(symbol) => write!(
                formatter,
                "`{symbol}` is total into a hooked sort, and no interpretation of it at new arguments is known to be a model in every reading, so the equation heads its arguments can hold get no claim"
            ),
        }
    }
}

/// A violated row of precondition P5.
#[derive(Clone, Debug)]
pub struct Violation {
    pub rule: Option<Arc<RewriteRule>>,
    pub kind: ViolationKind,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ViolationKind {
    /// An executable equation headed by a free constructor (its name).
    ConstructorHeaded(Name),
    /// An executable equation headed by an injection.
    InjectionHeaded,
    /// An executable equation indexed at a collection kind or a bare variable.
    IndexedAt(TermIndex),
    /// An overload equation of the family of this symbol that does not have the shape
    /// `g(inj(x1), ..., inj(xn)) = inj(h(x1, ..., xn))`.
    OverloadShape(Name),
    /// Two members of one family with a common upper bound and no unique least one.
    NoLeastCommonOverload(Name, Name),
    /// A total symbol into a hooked sort whose argument sorts can hold equation heads, which the
    /// model of the construction may not collapse in every reading: an algebraic or residual
    /// one, which no reading lets collapse, or one whose collapse the readings of its
    /// `injective{}()` decide differently (kk:t493's and kk:t801's default
    /// `injectivity-unless-equated` states its injectivity where no equation heads it, and their
    /// other readings do not; `symbols::Collapse::Undecided`). No interpretation of it on new
    /// elements is known to be a model in every reading, so those heads get no value claims (the
    /// symbol table, `symbols.rs`). The row is undecided: it concludes neither that the symbol
    /// collapses nor that it does not, and a client may assume it met. The name is historical.
    PinnedByInjectiveTotal(Name),
}

impl ViolationKind {
    /// Whether the row withdraws value claims (taints) rather than only reporting a premise the
    /// claims rest on.
    #[must_use]
    pub fn withdraws(&self) -> bool {
        match self {
            Self::ConstructorHeaded(_)
            | Self::InjectionHeaded
            | Self::IndexedAt(_)
            | Self::PinnedByInjectiveTotal(_) => true,
            Self::OverloadShape(_) | Self::NoLeastCommonOverload(..) => false,
        }
    }
}

/// An executable equation of the check.
struct Equation {
    rule: Arc<RewriteRule>,
    /// Its index and priority group.
    group: GroupKey,
    /// Whether it is a witness equation (`witness.rs`), not an equation of the definition.
    witness: bool,
}

/// Whether `rule` is restricted to symbolic instances: such an equation is never a step on a
/// ground term, so it is not a step of `->E` (precondition P4 states it as a theorem).
fn symbolic(rule: &RewriteRule) -> bool {
    match &rule.attributes.concreteness {
        Concreteness::Unconstrained => false,
        Concreteness::All(kind) => *kind == ConstraintKind::Symbolic,
        Concreteness::Some(constraints) => constraints
            .values()
            .any(|kind| *kind == ConstraintKind::Symbolic),
    }
}

/// The left-hand side's non-variable proper subterms, each with its position: argument indexes
/// through applications and collections (in `every_immediate_subterm` order), 0 for an
/// injection's operand, and 0 or 1 for the conjuncts of an `\and`.
fn inner_positions(lhs: &Term) -> Vec<(Vec<usize>, Term)> {
    let mut positions = Vec::new();
    let mut stack = vec![(Vec::new(), lhs.clone())];
    while let Some((path, term)) = stack.pop() {
        if !path.is_empty() && !matches!(term.kind(), TermKind::Variable(_) | TermKind::And(..)) {
            positions.push((path.clone(), term.clone()));
        }
        for (index, child) in children(&term).into_iter().enumerate().rev() {
            let mut child_path = path.clone();
            child_path.push(index);
            stack.push((child_path, child));
        }
    }
    positions
}

/// Whether `path` (an [`inner_positions`] position) leads into an argument of `lhs`: it passes
/// below some term that is not an `\and`. A path through `\and` conjuncts alone reaches a
/// conjunct, which is the left-hand side's root, not one of its arguments.
fn argument_position(lhs: &Term, path: &[usize]) -> bool {
    let mut term = lhs.clone();
    for index in path {
        if !matches!(term.kind(), TermKind::And(..)) {
            return true;
        }
        term = children(&term)[*index].clone();
    }
    false
}

/// The immediate subterms of `term`, in the order positions count them.
fn children(term: &Term) -> Vec<Term> {
    match term.kind() {
        TermKind::Application { arguments, .. } => arguments.clone(),
        TermKind::Injection { term, .. } => vec![term.clone()],
        TermKind::And(left, right) => vec![left.clone(), right.clone()],
        TermKind::Map { entries, rest, .. } => entries
            .iter()
            .flat_map(|(key, value)| [key.clone(), value.clone()])
            .chain(rest.clone())
            .collect(),
        TermKind::List { heads, rest, .. } => heads
            .iter()
            .cloned()
            .chain(rest.iter().flat_map(|(middle, tails)| {
                std::iter::once(middle.clone()).chain(tails.iter().cloned())
            }))
            .collect(),
        TermKind::Set { elements, rest, .. } => {
            elements.iter().cloned().chain(rest.clone()).collect()
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => Vec::new(),
    }
}

/// `term` with its children replaced by `children`, in [`children`] order.
fn with_children(term: &Term, mut new: Vec<Term>) -> Term {
    match term.kind() {
        TermKind::Application {
            symbol,
            sort_arguments,
            ..
        } => Term::application(symbol.clone(), *sort_arguments, new),
        TermKind::Injection { source, target, .. } => {
            Term::injection(*source, *target, new.remove(0))
        }
        TermKind::And(..) => {
            let right = new.remove(1);
            Term::and(new.remove(0), right)
        }
        TermKind::Map {
            definition,
            entries,
            rest,
        } => {
            let rest = rest.as_ref().map(|_| new.pop().expect("the rest"));
            let mut new = new.into_iter();
            let entries = (0..entries.len())
                .map(|_| {
                    let key = new.next().expect("a key");
                    (key, new.next().expect("a value"))
                })
                .collect();
            Term::map(definition.clone(), entries, rest)
        }
        TermKind::List {
            definition,
            heads,
            rest,
        } => {
            let mut new = new.into_iter();
            let new_heads = (0..heads.len())
                .map(|_| new.next().expect("a head"))
                .collect();
            let rest = rest.as_ref().map(|(_, tails)| {
                let middle = new.next().expect("the middle");
                (
                    middle,
                    (0..tails.len())
                        .map(|_| new.next().expect("a tail"))
                        .collect(),
                )
            });
            Term::list(definition.clone(), new_heads, rest)
        }
        TermKind::Set {
            definition,
            elements,
            rest,
        } => {
            let rest = rest.as_ref().map(|_| new.pop().expect("the rest"));
            new.truncate(elements.len());
            Term::set(definition.clone(), new, rest)
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => term.clone(),
    }
}

/// The subterm of `term` at `path`.
fn subterm_at(term: &Term, path: &[usize]) -> Term {
    path.iter()
        .fold(term.clone(), |term, index| children(&term)[*index].clone())
}

/// `term` with the subterm at `path` replaced by `replacement`; an `\and` the path enters is
/// replaced by the conjunct the path enters, since after the step at `path` the term there is no
/// longer an instance of the other conjunct.
fn replace_at(term: &Term, path: &[usize], replacement: Term) -> Term {
    let Some((first, rest)) = path.split_first() else {
        return replacement;
    };
    let mut new = children(term);
    let replaced = replace_at(&new[*first], rest, replacement);
    if matches!(term.kind(), TermKind::And(..)) {
        return replaced;
    }
    new[*first] = replaced;
    with_children(term, new)
}

/// `pattern` with every `\and` replaced by one conjunct: the structured one when the other is a
/// variable (an alias, whose value under a unifier is the structured one's), else the left one.
/// Under a unifier of the pattern the two conjuncts denote one term, so the instance of the
/// result is the instance of the pattern.
pub(crate) fn collapse_conjunctions(pattern: &Term) -> Term {
    match pattern.kind() {
        TermKind::And(left, right) => {
            if matches!(left.kind(), TermKind::Variable(_)) {
                collapse_conjunctions(right)
            } else {
                collapse_conjunctions(left)
            }
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => pattern.clone(),
        _ => with_children(
            pattern,
            children(pattern)
                .iter()
                .map(collapse_conjunctions)
                .collect(),
        ),
    }
}

/// Whether a term holds an application of a declared function, a macro or alias, or an
/// uninterpreted symbol strictly below its root; the first such symbol.
fn computed_below_root(term: &Term) -> Option<Name> {
    let mut found = None;
    for child in children(term) {
        child.visit_symbols(&mut |symbol| {
            if found.is_none() && computed(symbol) {
                found = Some(symbol.name.clone());
            }
        });
    }
    found
}

/// The variables of the left-hand side `lhs` that a matching against a subject may bind to
/// different values (R2.2): matching modulo the map and set axioms is finitary, not unitary.
///
/// A position of `lhs` is *fixed* when the subject's subterm there is a function of the subject
/// and of the variables already known to be determined: the root; the children of a fixed
/// application, injection, `\and` or list (a list holds at most one rest, so its length fixes
/// every element's offset); an entry of a fixed map or set whose key's (element's) variables are
/// all determined, since a map binds each key once and a set holds each element once
/// (concatenation is nilpotent), or which is the only entry not fixed in a collection without a
/// rest; and the rest of a fixed map or set whose entries are all fixed. The variables at fixed
/// positions are determined. The operator is monotone on the finite set of `lhs`'s variables, so
/// iterating it from the empty set reaches its least fixpoint in at most that many rounds. Every
/// two matchings of `lhs` against one subject agree on the determined variables (by induction on
/// the rounds: at each fixed position both see the same subterm of the subject), so an empty
/// result means that `lhs` matches in at most one way.
pub(crate) fn undetermined_variables(lhs: &Term) -> BTreeSet<Variable> {
    fn visit(term: &Term, determined: &mut BTreeSet<Variable>) {
        let fixed_key = |key: &Term, determined: &BTreeSet<Variable>| {
            key.attributes().variables.is_subset(determined)
        };
        match term.kind() {
            TermKind::Variable(variable) => {
                determined.insert(variable.clone());
            }
            TermKind::DomainValue { .. } => {}
            TermKind::Application { .. }
            | TermKind::Injection { .. }
            | TermKind::And(..)
            | TermKind::List { .. } => {
                for child in children(term) {
                    visit(&child, determined);
                }
            }
            TermKind::Map { entries, rest, .. } => {
                let open = entries
                    .iter()
                    .filter(|(key, _)| !fixed_key(key, determined))
                    .count();
                let sole = open == 1 && rest.is_none();
                for (key, value) in entries {
                    if sole || fixed_key(key, determined) {
                        visit(key, determined);
                        visit(value, determined);
                    }
                }
                if let Some(rest) = rest
                    && open == 0
                {
                    visit(rest, determined);
                }
            }
            TermKind::Set { elements, rest, .. } => {
                let open = elements
                    .iter()
                    .filter(|element| !fixed_key(element, determined))
                    .count();
                let sole = open == 1 && rest.is_none();
                for element in elements {
                    if sole || fixed_key(element, determined) {
                        visit(element, determined);
                    }
                }
                if let Some(rest) = rest
                    && open == 0
                {
                    visit(rest, determined);
                }
            }
        }
    }
    let mut determined = BTreeSet::new();
    loop {
        let before = determined.len();
        visit(lhs, &mut determined);
        if determined.len() == before {
            break;
        }
    }
    lhs.attributes()
        .variables
        .iter()
        .filter(|variable| !determined.contains(*variable))
        .cloned()
        .collect()
}

/// The term a right-hand side denotes, `None` for `\bottom`; `Err` for a right-hand side the
/// join does not read.
fn right_hand_side(rule: &RewriteRule) -> Result<Option<Term>, ()> {
    match &rule.rhs {
        RuleRhs::Term(term) => Ok(Some(term.clone())),
        RuleRhs::Bottom => Ok(None),
        RuleRhs::Disjunction(_) | RuleRhs::Top | RuleRhs::Predicates(_) => Err(()),
    }
}

/// Executable equations by index and priority.
type Groups = BTreeMap<TermIndex, BTreeMap<u64, Vec<Arc<RewriteRule>>>>;

/// The state of one check.
pub(crate) struct Context<'d> {
    definition: &'d BackendDefinition,
    families: Families,
    /// The sorts that may have a normal form, and those with an element in every model
    /// (`symbols.rs`).
    sorts: symbols::Sorts,
    /// The executable equations, by index and priority, as equation selection offers them.
    groups: Groups,
    /// Each executable equation renamed apart, every variable to a fresh `!apart` name, made on
    /// its first use as a pair's second equation and shared by all its pairs (keyed by the
    /// equation's address; the equations live in `groups` for the whole check).
    renamed: FxHashMap<*const RewriteRule, Arc<RewriteRule>>,
    /// The simplified conditions, keyed up to a renaming of their free variables; `None` with
    /// [`ConditionMemo::Off`].
    memo: Option<memo::Memo>,
    /// The definition's membership predicates, read once for every condition
    /// (`conditions::memberships`).
    memberships: Arc<conditions::Memberships>,
    fresh: u64,
    counts: CheckCounts,
    /// The counts of each group, one entry for every group of `executable_equations`.
    group_counts: BTreeMap<GroupKey, GroupCounts>,
    /// Pass 1: the witness equations proposed so far (`witness.rs`); `None` in a pass that
    /// proposes none.
    proposals: Option<Vec<witness::Proposal>>,
}

impl<'d> Context<'d> {
    /// The counts of `group`, a group of an executable equation.
    fn group(&mut self, group: &GroupKey) -> &mut GroupCounts {
        self.group_counts
            .get_mut(group)
            .expect("every group of an executable equation has its counts")
    }

    fn unifier<'a>(
        &'a mut self,
        lifting: bool,
        known_normal: &'a dyn Fn(&Term) -> bool,
    ) -> Unifier<'a> {
        Unifier {
            definition: self.definition,
            families: &self.families,
            lifting,
            known_normal,
            fresh: &mut self.fresh,
            branches: 0,
            defer: false,
        }
    }

    /// Unify, counting the branches.
    fn unify(
        &mut self,
        lifting: bool,
        known_normal: &dyn Fn(&Term) -> bool,
        left: &Term,
        right: &Term,
    ) -> Result<Vec<Substitution>, UnresolvedShape> {
        let mut unifier = self.unifier(lifting, known_normal);
        let result = unifier.unify(left, right);
        let branches = unifier.branches;
        self.counts.unifier_branches += branches;
        measure::add(Counter::ConfluenceUnifierBranches, branches as u64);
        result
    }

    /// Unify with deferral ([`Unifier::unify_all_relaxed`]), counting the branches: each
    /// solution with the shape of an equation it dropped, if any.
    fn unify_relaxed(
        &mut self,
        lifting: bool,
        known_normal: &dyn Fn(&Term) -> bool,
        left: &Term,
        right: &Term,
    ) -> Result<Vec<(Substitution, Option<UnresolvedShape>)>, UnresolvedShape> {
        let mut unifier = self.unifier(lifting, known_normal);
        unifier.defer = true;
        let result = unifier.unify_all_relaxed(vec![(left.clone(), right.clone())]);
        let branches = unifier.branches;
        self.counts.unifier_branches += branches;
        measure::add(Counter::ConfluenceUnifierBranches, branches as u64);
        result
    }

    /// The executable equations equation selection offers a term at `index` (those indexed
    /// there or at a bare variable), every priority.
    fn offered(&self, index: &TermIndex) -> Vec<Arc<RewriteRule>> {
        let mut indexes = vec![index.clone()];
        if index != &TermIndex::Variable {
            indexes.push(TermIndex::Variable);
        }
        indexes
            .iter()
            .filter_map(|index| self.groups.get(index))
            .flat_map(|groups| groups.values().flatten().cloned())
            .collect()
    }

    /// The candidates of an inner position whose subterm is at `index`: the executable equations
    /// offered there, and those offered at the other members of `index`'s overload family.
    fn candidates(&self, index: &TermIndex) -> Vec<Arc<RewriteRule>> {
        let mut indexes = vec![index.clone()];
        if let TermIndex::Symbol(name) = index
            && let Some(family) = self.families.family(name)
        {
            indexes.extend(
                self.families
                    .members(family)
                    .iter()
                    .filter(|member| *member != name)
                    .map(|member| TermIndex::Symbol(member.clone())),
            );
        }
        if index != &TermIndex::Variable {
            indexes.push(TermIndex::Variable);
        }
        indexes
            .iter()
            .filter_map(|index| self.groups.get(index))
            .flat_map(|groups| groups.values().flatten().cloned())
            .collect()
    }

    /// Whether the conjunction of `requires` instantiated by `substitution` holds on no instance.
    fn refuted(&mut self, rules: &[&RewriteRule], substitution: &Substitution) -> bool {
        matches!(self.conditions(rules, substitution), Conditions::Refuted)
    }

    /// What the conjunction of the `requires` of `rules` instantiated by `substitution` says
    /// ([`Self::slot_conditions`]), keeping only what holds of the `requires` as written.
    ///
    /// The load reads a `requires` encoding `\equals{Bool, S}(P, true)`, `P` not a term, as "`P`
    /// holds", `true` among the values `P` denotes, where the written equality states that `P`
    /// denotes `true` alone (`rule::RequiresReads`). For an encoding in a positive position the
    /// instances where the written `requires` holds are among those where the slot's reading
    /// does, so a refutation, and an equality every instance of the reading has, hold of the
    /// written `requires` too. For one in a position that is not positive
    /// (`RequiresReads::negative`) they need not be: `\not(\equals(\top, true))` is refuted by
    /// the reading and holds everywhere as written. A pair one of whose `requires` holds such an
    /// encoding is then left open with no equality, which draws no conclusion from the reading;
    /// the check runs with every reading withheld, so it takes none. Decided here, per pair and
    /// after the memo, which keys the predicate the load read and not the encoding it came from.
    ///
    /// That the conjunction holds on every instance rests on the reading wherever a `requires`
    /// reads a row, whatever its position: `\equals(\top, true)` holds by the reading and nowhere
    /// as written. A pair shown to hold so is left open too (its conjunction `\top`), so that a
    /// non-joined pair is reported [`UnjoinedReason::ConditionOpen`], not
    /// [`UnjoinedReason::DifferentResults`], which states that the reducts differ wherever the
    /// overlap is defined (kink's consistency check reads it as shown to differ).
    fn conditions(&mut self, rules: &[&RewriteRule], substitution: &Substitution) -> Conditions {
        let conditions = self.slot_conditions(rules, substitution);
        let reads = || {
            rules
                .iter()
                .map(|rule| rule.computed_attributes.requires_reads)
        };
        let negative = reads().any(|reads| reads.negative);
        match conditions {
            Conditions::Refuted if negative => Conditions::Open(Substitution::new(), None),
            Conditions::Open(_, conjunction) if negative => {
                Conditions::Open(Substitution::new(), conjunction)
            }
            // A pair of an equation resting on a reading of its K text (`rule::RuleAttributes::
            // frontend_readings`) is held open likewise: no reducts' difference is concluded
            // from it (its equation is also seeded alone, `UnjoinedReason::AxiomReading`).
            Conditions::Holds
                if reads().any(crate::rule::RequiresReads::any)
                    || rules.iter().any(|rule| rule.attributes.rests_on_readings()) =>
            {
                Conditions::Open(Substitution::new(), Some(Predicate::True))
            }
            conditions => conditions,
        }
    }

    /// What the conjunction of `requires` instantiated by `substitution` says as the load reads
    /// it, simplified with no
    /// assumption, no solver and every claim withheld (the definition holds
    /// [`ValueClaims::withheld`]): refuted when it simplifies to `\bottom`, its conjuncts are
    /// contradictory (`conditions.rs`), or, where it would otherwise stay open, the conditions as
    /// written hold complementary guards (`conditions.rs`, "guards as written"), else the
    /// equalities between a variable and a term that
    /// every instance satisfying it has. Each simplification step is an axiom instance that
    /// carries its bindings' definedness, so a `\bottom` holds in every model.
    fn slot_conditions(
        &mut self,
        rules: &[&RewriteRule],
        substitution: &Substitution,
    ) -> Conditions {
        let mut predicates = Vec::new();
        for rule in rules {
            // A condition whose definedness depends on an impure application in an operand a
            // conditional never evaluates says nothing this analysis can use; nor does one whose
            // definedness, which may simplify a ceil equation's instance, met a stop.
            let instance = rule.requires.instantiate(substitution);
            let (instance, stops) = budgeted(|| instance.with_definedness(self.definition, &[]));
            self.count_stops(stops);
            let Ok(instance) = instance else {
                return Conditions::Open(Substitution::new(), None);
            };
            if stops.any() {
                return Conditions::Open(Substitution::new(), None);
            }
            predicates.extend(instance);
        }
        if predicates.is_empty() {
            return Conditions::Holds;
        }
        if switches::active().refute_every_condition {
            return Conditions::Refuted;
        }
        // The conditions as written, before the simplifier rewrites their conjunction: two that
        // require one term true and false refute it whatever the term unfolds to
        // (`conditions.rs`, "guards as written"). Read only where the simplified conjunction
        // would leave the pair open, so every other answer is the one the simplification gives.
        let mut written = BTreeSet::new();
        flatten(Predicate::And(predicates.clone().into()), &mut written);
        let written = written.into_iter().collect::<Vec<_>>();
        let definition = self.definition;
        let open = |equalities: Substitution, conjunction: Option<Predicate>| {
            if conditions::complementary_as_written(definition, &written) {
                Conditions::Refuted
            } else {
                Conditions::Open(equalities, conjunction)
            }
        };
        let Some(simplified) = self.simplify(Predicate::And(predicates.into())) else {
            return open(Substitution::new(), None);
        };
        let mut conjuncts = BTreeSet::new();
        flatten(simplified, &mut conjuncts);
        let conjuncts = conjuncts.into_iter().collect::<Vec<_>>();
        if conjuncts.contains(&Predicate::False)
            || conditions::contradictory_in(self.definition, &self.memberships, &conjuncts)
        {
            return Conditions::Refuted;
        }
        if conjuncts.is_empty() {
            // Every conjunct simplified to `\top` (`flatten` drops it): each simplification step
            // is an axiom instance, so the conjunction holds on every instance in every model.
            return Conditions::Holds;
        }
        // A term the conjuncts require equal to a literal has that value on every instance where
        // they hold, so each conjunct with the term replaced by the literal holds there too
        // (congruence); simplified again, the conjunction may be refuted (`conditions.rs`,
        // "equality classes").
        let memberships = Arc::clone(&self.memberships);
        if conditions::refuted_by_literals(definition, &memberships, &conjuncts, &mut |predicate| {
            self.simplify(predicate)
        }) {
            return Conditions::Refuted;
        }
        let equalities = conditions::equalities_with_bounds(self.definition, &conjuncts);
        let conjunction = match <[Predicate; 1]>::try_from(conjuncts) {
            Ok([conjunct]) => conjunct,
            Err(conjuncts) => Predicate::And(conjuncts.into()),
        };
        open(equalities, Some(conjunction))
    }

    /// The predicate simplified with no assumption and no solver, `None` on a failure or stop:
    /// from the memo when a predicate that renames to the same key was simplified before
    /// (`memo.rs`); else by [`Self::simplify_now`], of the predicate as written when the memo is
    /// off or refused that key's answer before, and otherwise of the key, then of the predicate
    /// as written if the memo refuses the key's answer.
    ///
    /// The stops counted ([`Self::count_stops`]) are those of the simplification whose answer is
    /// used, read from the memo with the answer on a hit, so that the counts are the same with
    /// the memo and without it.
    fn simplify(&mut self, predicate: Predicate) -> Option<Predicate> {
        self.counts.simplifier_calls += 1;
        measure::bump(Counter::ConfluenceSimplifierCalls);
        let (answer, stops) = self.simplify_counted(predicate);
        self.count_stops(stops);
        answer
    }

    /// [`Self::simplify`] without counting stops: the answer and the stops its simplification met.
    fn simplify_counted(&mut self, predicate: Predicate) -> (Option<Predicate>, PollBudgetRecord) {
        let Some(memo) = &self.memo else {
            self.counts.as_written_simplifications += 1;
            return self.simplify_now(predicate);
        };
        let canonical = match memo.lookup(&predicate) {
            memo::Lookup::Hit(answer, stops, facts) => {
                self.counts.condition_memo_hits += 1;
                crate::path_facts::merge_run_record(facts);
                return (answer, stops);
            }
            memo::Lookup::AsWritten => {
                self.counts.as_written_simplifications += 1;
                return self.simplify_now(predicate);
            }
            memo::Lookup::Miss(canonical) => canonical,
        };
        self.counts.key_simplifications += 1;
        let ((answer, stops), facts) =
            crate::path_facts::capture_run_record(|| self.simplify_now(canonical.key.clone()));
        let memo = self.memo.as_mut().expect("the memo is on");
        match memo.store(canonical, answer, stops, facts.clone()) {
            Ok(answer) => {
                crate::path_facts::merge_run_record(facts);
                (answer, stops)
            }
            Err(()) => {
                self.counts.condition_memo_refusals += 1;
                self.simplify_now(predicate)
            }
        }
    }

    /// Count the stops one simplification of the check met.
    pub(super) fn count_stops(&mut self, stops: PollBudgetRecord) {
        self.counts.condition_budget_stops += usize::from(stops.budget_exhausted);
        self.counts.condition_stack_stops += usize::from(stops.stack_exhausted);
    }

    /// The predicate simplified with no assumption and no solver, `None` on a failure or stop,
    /// with the stops the simplification met.
    ///
    /// A condition of a definition whose evaluation does not end (outside precondition P0), or
    /// ends only after very long, can keep the simplifier evaluating without bound, so each call
    /// runs under the check's budget of polls ([`budgeted`]). The check runs detached from the
    /// loading request ([`check`]), so the budget, and a stack-exhaustion stop, are the only stops
    /// it can meet; a simplification that met either decides nothing, even when a site dismissed
    /// the stop and the simplification returned a partial answer, and each is counted
    /// ([`CheckCounts::condition_budget_stops`], [`CheckCounts::condition_stack_stops`]).
    fn simplify_now(&mut self, predicate: Predicate) -> (Option<Predicate>, PollBudgetRecord) {
        let (simplified, stops) = budgeted(|| {
            simplify_predicate_with_solver(
                self.definition,
                &predicate,
                &[],
                SimplificationOptions {
                    max_iterations: CONDITION_ITERATIONS,
                    ..SimplificationOptions::default()
                },
                &NoSolver,
            )
        });
        let answer = match simplified {
            Ok(Ok(simplified)) if !stops.any() => Some(simplified),
            Ok(_) => None,
            Err(stop) => {
                stop.into_cause();
                None
            }
        };
        (answer, stops)
    }
}

/// Test builds: unify `left` and `right` over normal-form instances of `definition` as stage 2
/// does: with the overload axioms of the families stage 1 found confluent.
#[cfg(test)]
pub(crate) fn unify_for_tests(
    definition: &BackendDefinition,
    left: &Term,
    right: &Term,
) -> Result<Vec<Substitution>, UnresolvedShape> {
    let families = match &*definition.value_claims().0 {
        Verdict::Checked(checked) => checked
            .families
            .clone()
            .unwrap_or_else(|| Families::of(definition)),
        Verdict::Withheld => Families::of(definition),
    };
    let mut fresh = 0;
    let nothing_normal = |_: &Term| false;
    Unifier {
        definition,
        families: &families,
        lifting: true,
        known_normal: &nothing_normal,
        fresh: &mut fresh,
        branches: 0,
        defer: false,
    }
    .unify(left, right)
}

/// Test builds: relevance computed by the backward pass (`Closure::relevant`) against its
/// definition, the closure seeded by each executable equation alone meeting `G`
/// (`Closure::taint`), under the switches in force: the number of equations, the number found
/// relevant, and a description of each equation on which the two differ.
#[cfg(test)]
pub(crate) fn relevance_disagreements(
    definition: &BackendDefinition,
) -> (usize, usize, Vec<String>) {
    let (_, equations, _) = executable_equations(definition, &[]);
    let sorts = symbols::Sorts::of(definition);
    let mut closure = closure::Closure::new(definition, &sorts, &equations);
    let gate = |symbol: &Name| gate_symbol(definition, symbol);
    let relevant = closure.relevant(&gate);
    let mut disagreements = Vec::new();
    for (equation, relevant) in equations.iter().zip(&relevant) {
        let tainted = closure.taint([&equation.rule], []);
        let expected = tainted.iter().any(gate);
        if expected != *relevant {
            disagreements.push(format!(
                "{:?}: relevant {relevant}, its closure {tainted:?}",
                equation.rule.lhs
            ));
        }
    }
    let found = relevant.iter().filter(|relevant| **relevant).count();
    (equations.len(), found, disagreements)
}

/// Test builds: one candidate pair's unification, as [`recording_overlaps`] records it.
#[cfg(test)]
#[derive(Clone, Debug)]
pub(crate) struct RecordedOverlap {
    pub(crate) first: Arc<RewriteRule>,
    /// The second equation, renamed apart from the first.
    pub(crate) second: Arc<RewriteRule>,
    pub(crate) position: Vec<usize>,
    pub(crate) unifiers: Result<Vec<Substitution>, UnresolvedShape>,
}

#[cfg(test)]
thread_local! {
    static RECORDED: std::cell::RefCell<Option<Vec<RecordedOverlap>>> =
        const { std::cell::RefCell::new(None) };
}

/// Test builds: runs `run` and returns, beside its result, every candidate pair the checks it
/// ran on this thread unified, with the unifiers.
#[cfg(test)]
pub(crate) fn recording_overlaps<R>(run: impl FnOnce() -> R) -> (R, Vec<RecordedOverlap>) {
    let previous = RECORDED.replace(Some(Vec::new()));
    let result = run();
    let recorded = RECORDED.replace(previous).unwrap_or_default();
    (result, recorded)
}

/// The polls for a stop (`stop::check`) one simplification of the check may make
/// ([`budgeted`]). The simplifier polls at every round of a term's simplification, at every
/// predicate simplification and in the loops of hooks, so the budget bounds the rounds, ground
/// function steps included, that one simplification may take; one that needs more decides
/// nothing. A walk a round makes over its whole term without polling, the path condition's
/// search for and replacement of the terms a sibling equality states equal to a value, is
/// charged to the budget by the nodes it visits (`stop::charge`), so that the budget bounds the
/// simplification's work also where each round walks a term that grows per round: a budget of
/// `n` then bounds the rounds of such a term to about `√(2n)`, where polls alone would let them
/// walk about `n²/2` nodes. Any fixed number makes the verdict a function of the definition; the
/// number is a choice between the cost of a load and the conditions it decides.
///
/// Measured on 2026-10-15 (release build, `KINK-06/3`): no condition of the 205 compiled
/// definitions of the conformance corpus, of the definitions of the light reference gates (the
/// compile corpus, the execution, RPC and proof cases, IMP and its verification module), of
/// `tests/fixtures`, or of this crate's own tests takes more than 29 polls (counted before the
/// walks were charged, which adds the nodes they visit). A ground step of a recursive function
/// such as `slow(N) = slow(N -Int 1) requires N >Int 0` takes 14 polls, and on that workload a
/// release build makes about 2.0 million polls a second on a 32-CPU workstation at half load.
/// The budget is about two seconds of that workload, far above the corpus. The time a poll
/// stands for depends on the site: a traversal that polls or is charged at every node of a term
/// reaches the budget sooner, and a heavy hook that polls rarely later.
const CONDITION_POLLS: u64 = 4_000_000;

/// Run `work`, a simplification inside the check, under the budget of [`CONDITION_POLLS`] polls,
/// and return its value with the stops it met. Every simplifier entry of the check runs under it:
/// the simplification of a condition (`Context::simplify_now`), the definedness of an instance's
/// conditions (`Context::conditions` and the join's steps), and the join's evaluation of a hooked
/// application (`Join::hook`), which may apply the hooked symbol's equations. The load's
/// discharge of rewrite-rule definedness runs each rule under it too
/// (`BackendDefinition::discharge_rewrite_definedness`).
pub(crate) fn budgeted<T>(work: impl FnOnce() -> T) -> (T, PollBudgetRecord) {
    crate::stop::with_poll_budget(CONDITION_POLLS, CONDITION_BUDGET_SPENT, work)
}

/// The cause the spent budget of [`CONDITION_POLLS`] raises inside the simplifier: a step
/// deadline, so that every site it crosses treats it as the step deadline it replaced (of one
/// second). It is a budget of polls, not a clock, and it never leaves the check:
/// `Context::simplify_now` consumes every stop.
const CONDITION_BUDGET_SPENT: crate::timeout::StepTimeoutMode =
    crate::timeout::StepTimeoutMode::Manual(std::time::Duration::from_secs(1));

/// The equation iterations a condition of the check may take to simplify. A condition the
/// simplifier does not decide within it is neither refuted nor shown to hold, which loses
/// precision only.
const CONDITION_ITERATIONS: usize = 64;

/// What a pair's conditions say at a unifier.
enum Conditions {
    /// They hold on no instance.
    Refuted,
    /// They hold on every instance: the pair has no `requires`, or their conjunction simplified
    /// to `\top`.
    Holds,
    /// They may hold; every instance where they do satisfies these equalities. The simplified
    /// conjunction, when it was simplified ([`UnjoinedPair::conditions`]).
    Open(Substitution, Option<Predicate>),
}

/// One candidate pair: `first`'s left-hand side at `position` against `second`'s.
struct Candidate<'r> {
    first: &'r Arc<RewriteRule>,
    second: &'r Arc<RewriteRule>,
    position: Vec<usize>,
    lifting: bool,
    /// The group of `first`, which counts the pair unless it is a hook pair.
    group: &'r GroupKey,
    /// Where the pair and its overlaps are counted.
    counted: Counted,
    /// Whether the load's scope classifies the pair ([`CheckScope::Gate`]): only such a pair
    /// proposes witness equations, in either scope (`witness.rs`).
    gate_classified: bool,
    /// For a hook pair, the executable equations of `first`'s symbol of a smaller number. By
    /// kk:t12-eq-priority-owise [ruling.kore] (the priority restriction of equations) `first`
    /// enters the theory as `P ∧ ¬A_p → l = r`, `A_p` the disjunction over those equations of
    /// "it applies under some matching", so its sentence states nothing at an instance where one
    /// of them applies. An overlap at every instance of which one of them surely applies (its
    /// left-hand side matches the overlap, and it has no `requires` and no kept premise, so its
    /// written premise holds at every matching) is outside the restricted sentence: it is
    /// refuted ([`Context::outside_restriction`]). Empty for every other pair: two equations of
    /// one group are paired only at one number, and the hook's written meaning carries no
    /// number.
    restricted_by: &'r [Arc<RewriteRule>],
}

/// Where a candidate pair is counted: in the totals and its first equation's group, or, for a
/// hook pair (an equation against its hook's written meaning), in [`CheckCounts::hook`] only.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Counted {
    Group,
    Hook,
}

/// One overlap outcome to count.
#[derive(Clone, Copy)]
enum Tally {
    /// An overlap over a sort with no normal form (counted besides [`Tally::Overlap`]).
    Uninhabited,
    Overlap,
    Refuted,
    Joined,
}

/// What classifying one candidate pair found.
enum Classified {
    /// No overlap, or every overlap refuted or joined.
    Fine,
    NotJoined(Box<UnjoinedPair>),
}

impl Context<'_> {
    /// Classify `candidate` ([`Self::classify`]), counting it in its group as a root or an inner
    /// pair, and as not joined when it is.
    fn classify_in_group(&mut self, candidate: &Candidate<'_>) -> Classified {
        self.classify_in_group_detailed(candidate).0
    }

    fn classify_in_group_detailed(&mut self, candidate: &Candidate<'_>) -> (Classified, bool) {
        let group = self.group(candidate.group);
        if candidate.position.is_empty() {
            group.root_pairs += 1;
        } else {
            group.inner_pairs += 1;
        }
        let (classified, no_overlap) = self.classify_detailed(candidate);
        if matches!(classified, Classified::NotJoined(_)) {
            self.group(candidate.group).not_joined += 1;
        }
        (classified, no_overlap)
    }

    fn classify_group_incremental(
        &mut self,
        candidate: &Candidate<'_>,
        scope: CheckScope,
        incremental: &mut Option<IncrementalMode<'_>>,
    ) -> Classified {
        match incremental {
            Some(IncrementalMode::Reuse(reuse)) => {
                if let (Some(id1), Some(id2)) = (
                    reuse.clean_rule_id(candidate.first),
                    reuse.clean_rule_id(candidate.second),
                ) && let Some(cached) = reuse.cache.pair_verdicts.get(&(
                    id1,
                    id2,
                    candidate.position.clone(),
                    candidate.lifting,
                )) && !(candidate.gate_classified
                    && (cached.had_suppressed_facts
                        || (!cached.was_gate_classified && cached.uninhabited > 0)))
                {
                    self.counts.pairs += 1;
                    self.counts.overlaps += cached.overlaps;
                    self.counts.uninhabited += cached.uninhabited;
                    self.counts.refuted += cached.refuted;
                    self.counts.joined += cached.joined;
                    self.counts.condition_budget_stops += cached.condition_budget_stops;
                    let group = self.group(candidate.group);
                    if candidate.position.is_empty() {
                        group.root_pairs += 1;
                    } else {
                        group.inner_pairs += 1;
                    }
                    group.overlaps += cached.overlaps;
                    group.uninhabited += cached.uninhabited;
                    group.refuted += cached.refuted;
                    group.joined += cached.joined;
                    return match &cached.unjoined {
                        Some(pair) => {
                            group.not_joined += 1;
                            Classified::NotJoined(Box::new(incremental::remap_unjoined_pair(
                                pair,
                                candidate.first,
                                candidate.second,
                            )))
                        }
                        None => Classified::Fine,
                    };
                }
                if reuse
                    .cache
                    .no_overlap_pairs
                    .contains(&incremental::NoOverlapKey::of(
                        &candidate.first.lhs,
                        &candidate.second.lhs,
                        &candidate.position,
                        candidate.lifting,
                    ))
                {
                    self.counts.pairs += 1;
                    let group = self.group(candidate.group);
                    if candidate.position.is_empty() {
                        group.root_pairs += 1;
                    } else {
                        group.inner_pairs += 1;
                    }
                    return Classified::Fine;
                }
                if scope == CheckScope::All && !candidate.gate_classified {
                    crate::path_facts::without_run_record(|| self.classify_in_group(candidate))
                } else {
                    self.classify_in_group(candidate)
                }
            }
            Some(IncrementalMode::Record(recorder)) => {
                let before_overlaps = self.counts.overlaps;
                let before_uninhabited = self.counts.uninhabited;
                let before_refuted = self.counts.refuted;
                let before_joined = self.counts.joined;
                let before_budget = self.counts.condition_budget_stops;
                let ((classified, no_overlap), had_suppressed_facts) =
                    if scope == CheckScope::All && !candidate.gate_classified {
                        let (outcome, suppressed) = crate::path_facts::capture_run_record(|| {
                            self.classify_in_group_detailed(candidate)
                        });
                        (outcome, !suppressed.is_empty())
                    } else {
                        (self.classify_in_group_detailed(candidate), false)
                    };
                let unjoined = match &classified {
                    Classified::Fine => None,
                    Classified::NotJoined(pair) => {
                        let mut stored = pair.clone();
                        stored.spell_canonically();
                        Some(stored)
                    }
                };
                recorder.record_group_pair(
                    candidate.first,
                    candidate.second,
                    &candidate.position,
                    candidate.lifting,
                    no_overlap,
                    incremental::CachedPairVerdict {
                        overlaps: self.counts.overlaps - before_overlaps,
                        uninhabited: self.counts.uninhabited - before_uninhabited,
                        refuted: self.counts.refuted - before_refuted,
                        joined: self.counts.joined - before_joined,
                        condition_budget_stops: self.counts.condition_budget_stops - before_budget,
                        unjoined,
                        had_suppressed_facts,
                        was_gate_classified: candidate.gate_classified,
                    },
                );
                classified
            }
            None => {
                if scope == CheckScope::All && !candidate.gate_classified {
                    crate::path_facts::without_run_record(|| self.classify_in_group(candidate))
                } else {
                    self.classify_in_group(candidate)
                }
            }
        }
    }

    fn classify_hook_incremental(
        &mut self,
        candidate: &Candidate<'_>,
        hook: &Name,
        meaning_index: usize,
        scope: CheckScope,
        incremental: &mut Option<IncrementalMode<'_>>,
    ) -> Classified {
        match incremental {
            Some(IncrementalMode::Reuse(reuse)) => {
                if let Some(id1) = reuse.clean_rule_id(candidate.first)
                    && let Some((cached_meaning, cached)) = reuse
                        .cache
                        .hook_pair_verdicts
                        .get(&(id1, hook.clone(), meaning_index))
                    && incremental::rule_semantically_equal(cached_meaning, candidate.second)
                    && !incremental::rule_mentions_dirty(candidate.second, &reuse.dirty_symbols)
                    && !(candidate.gate_classified
                        && (cached.had_suppressed_facts
                            || (!cached.was_gate_classified && cached.uninhabited > 0)))
                {
                    self.counts.hook.pairs += 1;
                    self.counts.hook.overlaps += cached.overlaps;
                    self.counts.hook.uninhabited += cached.uninhabited;
                    self.counts.hook.refuted += cached.refuted;
                    self.counts.hook.joined += cached.joined;
                    self.counts.condition_budget_stops += cached.condition_budget_stops;
                    return match &cached.unjoined {
                        Some(pair) => Classified::NotJoined(Box::new(
                            incremental::remap_unjoined_pair(
                                pair,
                                candidate.first,
                                candidate.second,
                            ),
                        )),
                        None => Classified::Fine,
                    };
                }
                if reuse
                    .cache
                    .no_overlap_pairs
                    .contains(&incremental::NoOverlapKey::of(
                        &candidate.first.lhs,
                        &candidate.second.lhs,
                        &[],
                        true,
                    ))
                {
                    self.counts.hook.pairs += 1;
                    return Classified::Fine;
                }
                if scope == CheckScope::All && !candidate.gate_classified {
                    crate::path_facts::without_run_record(|| self.classify(candidate))
                } else {
                    self.classify(candidate)
                }
            }
            Some(IncrementalMode::Record(recorder)) => {
                let before_overlaps = self.counts.hook.overlaps;
                let before_uninhabited = self.counts.hook.uninhabited;
                let before_refuted = self.counts.hook.refuted;
                let before_joined = self.counts.hook.joined;
                let before_budget = self.counts.condition_budget_stops;
                let ((classified, no_overlap), had_suppressed_facts) =
                    if scope == CheckScope::All && !candidate.gate_classified {
                        let (outcome, suppressed) = crate::path_facts::capture_run_record(|| {
                            self.classify_detailed(candidate)
                        });
                        (outcome, !suppressed.is_empty())
                    } else {
                        (self.classify_detailed(candidate), false)
                    };
                let unjoined = match &classified {
                    Classified::Fine => None,
                    Classified::NotJoined(pair) => {
                        let mut stored = pair.clone();
                        stored.spell_canonically();
                        Some(stored)
                    }
                };
                recorder.record_hook_pair(
                    candidate.first,
                    hook,
                    meaning_index,
                    candidate.second,
                    no_overlap,
                    incremental::CachedPairVerdict {
                        overlaps: self.counts.hook.overlaps - before_overlaps,
                        uninhabited: self.counts.hook.uninhabited - before_uninhabited,
                        refuted: self.counts.hook.refuted - before_refuted,
                        joined: self.counts.hook.joined - before_joined,
                        condition_budget_stops: self.counts.condition_budget_stops - before_budget,
                        unjoined,
                        had_suppressed_facts,
                        was_gate_classified: candidate.gate_classified,
                    },
                );
                classified
            }
            None => {
                if scope == CheckScope::All && !candidate.gate_classified {
                    crate::path_facts::without_run_record(|| self.classify(candidate))
                } else {
                    self.classify(candidate)
                }
            }
        }
    }

    /// Whether the overlap of `candidate` that `unifier` gives lies outside the priority-restricted
    /// sentence of its first equation ([`Candidate::restricted_by`]): an equation of the same
    /// symbol of a smaller number, with no `requires` and no kept premise, whose left-hand side
    /// matches the overlap. A match is a valuation of the sibling's variables under which its
    /// arguments are the overlap's, at every instance of the overlap (one-way matching
    /// instantiates the pattern alone), and its written premise holds there, being only its
    /// argument memberships: so at every instance `A_p` holds, `P ∧ ¬A_p` fails, and the
    /// restricted sentence states nothing that could disagree with the other equation. Any
    /// other answer of the matcher leaves the overlap to be classified as before, so the check
    /// stays sufficient: a sibling that applies only at some instances restricts nothing here.
    fn outside_restriction(&mut self, candidate: &Candidate<'_>, unifier: &Substitution) -> bool {
        if candidate.restricted_by.is_empty() || !candidate.position.is_empty() {
            return false;
        }
        let overlap = substitute(&collapse_conjunctions(&candidate.first.lhs), unifier);
        candidate.restricted_by.iter().any(|sibling| {
            if !sibling.requires.is_empty() || sibling.computed_attributes.owise_premise {
                return false;
            }
            let sibling = self.renamed_apart(candidate.first, sibling);
            matches!(
                crate::matching::match_terms_in_definition(
                    crate::matching::MatchMode::Evaluate,
                    self.definition,
                    &collapse_conjunctions(&sibling.lhs),
                    &overlap,
                ),
                crate::matching::MatchResult::Success(_)
            )
        })
    }

    /// Classify every overlap of `candidate`, counting the pair in the totals and each overlap in
    /// the totals and in its group; [`Self::classify_in_group`] counts the pair in its group.
    fn classify(&mut self, candidate: &Candidate<'_>) -> Classified {
        self.classify_detailed(candidate).0
    }

    /// [`Self::classify`], also reporting `no_overlap == true` when unification proved zero
    /// unifiers and zero deferred/unresolved shapes solely from the left-hand sides.
    fn classify_detailed(&mut self, candidate: &Candidate<'_>) -> (Classified, bool) {
        match candidate.counted {
            Counted::Group => self.counts.pairs += 1,
            Counted::Hook => self.counts.hook.pairs += 1,
        }
        measure::bump(Counter::ConfluencePairs);
        let first = candidate.first;
        let second = if switches::active().no_rename_apart {
            Arc::clone(candidate.second)
        } else {
            self.renamed_apart(first, candidate.second)
        };
        let not_joined = |reason: UnjoinedReason| {
            (
                Classified::NotJoined(Box::new(unjoined_report(candidate, reason))),
                false,
            )
        };
        let inner = subterm_at(&first.lhs, &candidate.position);
        // `second` rewrites a term of its own sort: at a position of a greater sort it applies
        // under an injection, and at a position of any other sort never.
        let (inner_sort, second_sort) = (inner.sort(), second.lhs.sort());
        let injected = inner_sort != second_sort;
        if injected {
            if switches::active().drop_injected_inner {
                return (Classified::Fine, false);
            }
            match self
                .definition
                .sort_graph()
                .check_subsort(&second_sort, &inner_sort)
            {
                Ok(true) => {}
                Ok(false) => return (Classified::Fine, true),
                // Whether `second` applies under an injection at this position depends on a
                // sort variable: some instance may overlap, so the pair is not shown fine.
                Err(_) => {
                    return not_joined(UnjoinedReason::Unresolved(UnresolvedShape::SortVariable));
                }
            }
        }
        let nothing_normal = |_: &Term| false;
        // The overlap must also be an instance of the rest of `first`'s left-hand side: each
        // alias `\and(a, b)` in it denotes one term, which unifying the subterm at a position
        // below it does not constrain.
        let mut equations = vec![(inner, second.lhs.clone())];
        aliases(&first.lhs, &mut equations);
        let unifiers = {
            let mut unifier = self.unifier(candidate.lifting, &nothing_normal);
            unifier.defer = true;
            let result = unifier.unify_all_relaxed(equations);
            let branches = unifier.branches;
            self.counts.unifier_branches += branches;
            measure::add(Counter::ConfluenceUnifierBranches, branches as u64);
            #[cfg(test)]
            RECORDED.with_borrow_mut(|recorded| {
                if let Some(recorded) = recorded {
                    // A relaxed solution is no unifier: the overlap is recorded undecided.
                    let unifiers = result.clone().and_then(|solutions| {
                        match solutions.iter().find_map(|(_, deferred)| deferred.clone()) {
                            Some(shape) => Err(shape),
                            None => Ok(solutions.into_iter().map(|(unifier, _)| unifier).collect()),
                        }
                    });
                    recorded.push(RecordedOverlap {
                        first: Arc::clone(first),
                        second: Arc::clone(&second),
                        position: candidate.position.clone(),
                        unifiers,
                    });
                }
            });
            match result {
                Ok(unifiers) => unifiers,
                Err(shape) => {
                    if candidate.position.is_empty()
                        && shape == UnresolvedShape::Collection
                        && ac_self_pairs::is_commutative_ac_cross_pair(
                            self.definition,
                            self,
                            first,
                            &second,
                        )
                    {
                        self.tally(candidate, Tally::Overlap);
                        self.tally(candidate, Tally::Joined);
                        return (Classified::Fine, false);
                    }
                    return not_joined(UnjoinedReason::Unresolved(shape));
                }
            }
        };
        if unifiers.is_empty() {
            return (Classified::Fine, true);
        }
        // A relaxed solution (the unifier dropped an equation it does not decide) covers every
        // instance of the overlap it stands for: when the conditions hold on none of its
        // instances they hold on none of the overlap's; otherwise the pair is undecided.
        let mut decided = Vec::new();
        let single_deferred = unifiers.len() == 1;
        for (unifier, deferred) in unifiers {
            let Some(shape) = deferred else {
                decided.push(unifier);
                continue;
            };
            if switches::active().defer_without_refutation {
                continue;
            }
            if self.refuted(&[first.as_ref(), second.as_ref()], &unifier) {
                self.tally(candidate, Tally::Overlap);
                self.tally(candidate, Tally::Refuted);
                continue;
            }
            if single_deferred
                && candidate.position.is_empty()
                && shape == UnresolvedShape::Collection
                && ac_self_pairs::is_commutative_ac_cross_pair(
                    self.definition,
                    self,
                    first,
                    &second,
                )
            {
                self.tally(candidate, Tally::Overlap);
                self.tally(candidate, Tally::Joined);
                return (Classified::Fine, false);
            }
            return not_joined(UnjoinedReason::Unresolved(shape));
        }
        // The first non-joined overlap over a sort with no normal form, kept while the later
        // overlaps are classified: the pair is reported over that sort only when no overlap over
        // inhabited sorts fails to join, whatever the order of the unifiers.
        let mut over_uninhabited = None;
        'unifiers: for unifier in decided {
            self.tally(candidate, Tally::Overlap);
            // An overlap over a sort with no normal form has no instance whose arguments are
            // normal forms, but it is not separated: every model has an element of that sort, at
            // which both equations hold (`Self::uninhabited_sort`). It is refuted, joined or not
            // joined like any other overlap.
            let uninhabited = self.uninhabited_sort(first, &second, &unifier);
            if uninhabited.is_some() {
                self.tally(candidate, Tally::Uninhabited);
                if switches::active().separate_uninhabited {
                    continue 'unifiers;
                }
            }
            if self.outside_restriction(candidate, &unifier) {
                self.tally(candidate, Tally::Refuted);
                continue 'unifiers;
            }
            let unjoined: UnjoinedPair = 'classified: {
                let (equalities, conjunction, open) = match self
                    .conditions(&[first.as_ref(), second.as_ref()], &unifier)
                {
                    Conditions::Refuted => {
                        self.tally(candidate, Tally::Refuted);
                        continue 'unifiers;
                    }
                    Conditions::Holds => (Substitution::new(), Some(Predicate::True), false),
                    Conditions::Open(equalities, conjunction) => (equalities, conjunction, true),
                };
                let instantiate = |term: &Term| substitute(&collapse_conjunctions(term), &unifier);
                let ensures = |rule: &RewriteRule| -> BTreeSet<Predicate> {
                    let mut conjuncts = BTreeSet::new();
                    flatten(rule.ensures.instantiate(&unifier).report(), &mut conjuncts);
                    conjuncts
                };
                let overlap = instantiate(&first.lhs);
                if ensures(first) != ensures(&second) && !switches::active().ignore_ensures {
                    break 'classified UnjoinedPair {
                        overlap: Some(overlap),
                        conditions: conjunction,
                        ..unjoined_report(candidate, UnjoinedReason::EnsuresDiffer)
                    };
                }
                let (Ok(first_rhs), Ok(second_rhs)) =
                    (right_hand_side(first), right_hand_side(&second))
                else {
                    break 'classified UnjoinedPair {
                        overlap: Some(overlap),
                        conditions: conjunction,
                        ..unjoined_report(candidate, UnjoinedReason::UnsupportedRightHandSide)
                    };
                };
                let first_side = first_rhs.map(|rhs| instantiate(&rhs));
                let second_side = if candidate.position.is_empty() {
                    second_rhs.map(|rhs| instantiate(&rhs))
                } else {
                    // The step of `second` at the position, inside `first`'s left-hand side.
                    second_rhs.map(|rhs| {
                        let marker = Variable::new(
                            with_fresh_marker("VarOverlapStep", FreshMarker::Unify, self.fresh),
                            inner_sort,
                        );
                        self.fresh += 1;
                        let stepped = replace_at(
                            &first.lhs,
                            &candidate.position,
                            Term::variable(marker.clone()),
                        );
                        let mut reduct = substitute(&rhs, &unifier);
                        if injected {
                            reduct = Term::injection(second_sort, inner_sort, reduct);
                        }
                        let mut with_step = unifier.clone();
                        with_step.insert(marker, reduct);
                        substitute(&collapse_conjunctions(&stepped), &with_step)
                    })
                };
                // The values the unifier gives the variables of either left-hand side are normal
                // forms on every instance the pair speaks about: they are subterms of an innermost
                // redex's normal-form arguments, or of an outer equation's valuation by elements.
                let values = first
                    .lhs
                    .attributes()
                    .variables
                    .iter()
                    .chain(second.lhs.attributes().variables.iter())
                    .map(|variable| {
                        unifier
                            .get(variable)
                            .cloned()
                            .unwrap_or_else(|| Term::variable(variable.clone()))
                    })
                    .collect::<Vec<_>>();
                // Only the instances where both conditions hold are peaks, and each of them
                // satisfies the conditions' equalities.
                // The values stay as the unifier built them: they are instances of patterns, which
                // the join reads as normal forms, while an equality may give a variable the value of
                // any term.
                let under =
                    |term: &Option<Term>| term.as_ref().map(|term| substitute(term, &equalities));
                let (first_side, second_side) = (under(&first_side), under(&second_side));
                // The join re-reads the pair's conditions in each case it splits off (F1).
                let pair = join::PairConditions {
                    rules: [first.as_ref(), second.as_ref()],
                    unifier: &unifier,
                };
                match join::join(
                    self,
                    candidate.lifting,
                    (first_side.clone(), second_side.clone()),
                    &values,
                    join::Mode::Verdict,
                    &pair,
                ) {
                    join::Outcome::Joined => {
                        self.tally(candidate, Tally::Joined);
                        continue 'unifiers;
                    }
                    join::Outcome::NotJoined {
                        reached,
                        refused,
                        reason,
                        ..
                    } => {
                        if uninhabited.is_some()
                            || switches::active().witness_without_empty_variable
                        {
                            self.propose(candidate, (&first_side, &second_side), &values, &pair);
                        }
                        // Different results under conditions the check neither refuted nor showed
                        // to hold may be an artifact of the condition reader; under conditions
                        // that hold on every instance they are what the join found.
                        let reason = match reason {
                            UnjoinedReason::DifferentResults if open => {
                                UnjoinedReason::ConditionOpen
                            }
                            reason => reason,
                        };
                        break 'classified UnjoinedPair {
                            overlap: Some(overlap),
                            sides: Some((first_side, second_side)),
                            reached: Some(reached),
                            refused,
                            conditions: conjunction,
                            ..unjoined_report(candidate, reason)
                        };
                    }
                }
            };
            match uninhabited {
                None => return (Classified::NotJoined(Box::new(unjoined)), false),
                Some(sort) => {
                    over_uninhabited.get_or_insert_with(|| unjoined.over_uninhabited(Some(sort)));
                }
            }
        }
        match over_uninhabited {
            Some(pair) => (Classified::NotJoined(Box::new(pair)), false),
            None => (Classified::Fine, false),
        }
    }
}

impl Context<'_> {
    /// Count one overlap outcome of `candidate` where its pair is counted ([`Counted`]).
    fn tally(&mut self, candidate: &Candidate<'_>, tally: Tally) {
        match candidate.counted {
            Counted::Group => {
                let (total, group) = (&mut self.counts, self.group_counts.get_mut(candidate.group));
                let group = group.expect("every group of an executable equation has its counts");
                let (total, group) = match tally {
                    Tally::Uninhabited => (&mut total.uninhabited, &mut group.uninhabited),
                    Tally::Overlap => (&mut total.overlaps, &mut group.overlaps),
                    Tally::Refuted => (&mut total.refuted, &mut group.refuted),
                    Tally::Joined => (&mut total.joined, &mut group.joined),
                };
                *total += 1;
                *group += 1;
            }
            Counted::Hook => {
                let hook = &mut self.counts.hook;
                *match tally {
                    Tally::Uninhabited => &mut hook.uninhabited,
                    Tally::Overlap => &mut hook.overlaps,
                    Tally::Refuted => &mut hook.refuted,
                    Tally::Joined => &mut hook.joined,
                } += 1;
            }
        }
    }

    /// Pass 1: propose the witness equations that would join a non-joined overlap over a sort
    /// with no normal form of `candidate`, a pair the load's scope classifies (`witness.rs`):
    /// the join of its `sides` again in open mode. The open-mode join is not part of the
    /// verdict, so its work is not counted.
    fn propose(
        &mut self,
        candidate: &Candidate<'_>,
        sides: (&Option<Term>, &Option<Term>),
        values: &[Term],
        pair: &join::PairConditions<'_>,
    ) {
        if self.proposals.is_none() || !candidate.gate_classified {
            return;
        }
        let counts = self.counts;
        let outcome = join::join(
            self,
            candidate.lifting,
            (sides.0.clone(), sides.1.clone()),
            values,
            join::Mode::Open,
            pair,
        );
        let stack_stops = self.counts.condition_stack_stops;
        self.counts = counts;
        self.counts.condition_stack_stops = stack_stops;
        let join::Outcome::NotJoined {
            reached,
            open_atoms,
            ..
        } = outcome
        else {
            return;
        };
        let Some(found) = witness::differences(self, &reached, &open_atoms) else {
            return;
        };
        let pair = (
            candidate.first.attributes.unique_id.clone(),
            candidate.second.attributes.unique_id.clone(),
            candidate.position.clone(),
            candidate.counted == Counted::Hook,
            false,
        );
        let proposals = self.proposals.as_mut().expect("checked above");
        for (lhs, rhs) in found {
            proposals.push(witness::Proposal {
                lhs,
                rhs,
                pair: pair.clone(),
                origins: candidate.first.attributes.origins.clone(),
            });
        }
    }

    /// `second` with variables disjoint from `first`'s: its shared copy with every variable
    /// renamed to a fresh `!apart` name ([`rename_apart`] against its own variables), made once
    /// per equation. A renaming of an equation's variables is the same equation, and the first
    /// equation of a pair is an equation of the definition, whose variables no `!apart` renaming
    /// minted, so the copy is apart from it; the disjointness is still tested (two sorted sets),
    /// and on a clash the equation is renamed apart from `first` alone, as for one pair.
    fn renamed_apart(
        &mut self,
        first: &Arc<RewriteRule>,
        second: &Arc<RewriteRule>,
    ) -> Arc<RewriteRule> {
        let shared =
            self.renamed.entry(Arc::as_ptr(second)).or_insert_with(|| {
                match rename_apart(second, &second.computed_attributes.variables, &[]) {
                    Some((renamed, _)) => Arc::new(renamed),
                    None => Arc::clone(second),
                }
            });
        if shared
            .computed_attributes
            .variables
            .is_disjoint(&first.computed_attributes.variables)
        {
            return Arc::clone(shared);
        }
        match rename_apart(second, &first.computed_attributes.variables, &[]) {
            Some((renamed, _)) => Arc::new(renamed),
            None => Arc::clone(second),
        }
    }
}

/// The pairs of conjuncts of every `\and` in `pattern`.
fn aliases(pattern: &Term, into: &mut Vec<(Term, Term)>) {
    if let TermKind::And(left, right) = pattern.kind() {
        into.push((left.clone(), right.clone()));
    }
    for child in children(pattern) {
        aliases(&child, into);
    }
}

impl Context<'_> {
    /// The least (by name) sort with no normal form that a variable of the overlap ranges over,
    /// if there is one. Such an overlap has no instance whose arguments are normal forms; it is
    /// still not separated, under either scope. Evaluation can meet an instance of it only at an
    /// argument that is not a normal form, a stuck application of a partial function (`h(g(1))`
    /// with `g` partial and no equation of `g`): the step then applies under that argument's
    /// definedness, and its result holds in every model where the argument is defined.
    ///
    /// Matching-logic carriers are nonempty, so every model of the definition has an element of
    /// the sort, and both equations hold at that element: `f(_:S) = a` beside `f(_:S) = bb`
    /// equates `a` with `bb` in every model although `S` has no normal form. A pair that does not
    /// join there is listed (its reason names the sort), so a client that reads the equations in
    /// every model ([`CheckScope::All`]: `data_term`, kink's mutant consistency) sees it.
    ///
    /// Such a pair withdraws value claims and is reported like any other pair, in both scopes and
    /// in argument position: the claims are read in the closure's model `M'` (`closure.rs`),
    /// which starts from any model of the definition, so from one with an element of the sort,
    /// at which a pair whose reducts differ may leave no model of the claims. The prover's
    /// symbolic uses of claims (it decomposes and refutes equation-head applications by their
    /// instance-normal tokens when it unifies a claim or a rule with a symbolic state,
    /// `unification.rs`, `proof.rs`, `rewrite/recover.rs`, and discharges `\ceil` of an
    /// irreducible application, `definedness.rs`) range over such models. Withdrawing costs
    /// evaluation where the pair holds in every model but the join does not show it: on WASM,
    /// `#t2aStmt`'s `Defn` and `Instr` equations overlap over the empty `EmptyStmt`, and only the
    /// witness equation `#t2aInstr<C>(inj X) => inj X` (`witness.rs`) joins them; without it the
    /// pair withdraws 91 symbols at load (95 under the full check) and halts `krun` at depth 3.
    /// The reason that names the sort is a label: it changes no claim and no report.
    fn uninhabited_sort(
        &self,
        first: &RewriteRule,
        second: &RewriteRule,
        unifier: &Substitution,
    ) -> Option<Name> {
        let uninhabited = |variable: &Variable| self.empty_sort(variable);
        first
            .lhs
            .attributes()
            .variables
            .iter()
            .chain(second.lhs.attributes().variables.iter())
            .flat_map(|variable| match unifier.get(variable) {
                Some(value) => value
                    .attributes()
                    .variables
                    .iter()
                    .filter_map(uninhabited)
                    .collect::<Vec<_>>(),
                None => uninhabited(variable).into_iter().collect(),
            })
            .min()
    }
}

impl Context<'_> {
    /// The sort of `variable` when it has no normal form: only a declared sort without
    /// parameters is judged, and any other is counted inhabited.
    pub(super) fn empty_sort(&self, variable: &Variable) -> Option<Name> {
        match variable.sort.node() {
            SortNode::Application { name, arguments }
                if arguments.is_empty()
                    && self
                        .definition
                        .sorts()
                        .get(name)
                        .is_some_and(|info| info.parameters.is_empty())
                    && !self.sorts.has_normal_form(&variable.sort) =>
            {
                Some(name.clone())
            }
            SortNode::Application { .. } | SortNode::Variable(_) => None,
        }
    }

    /// Whether `term` holds a variable of a sort with no normal form ([`Self::empty_sort`]).
    pub(super) fn holds_empty_variable(&self, term: &Term) -> bool {
        term.attributes().variables.iter().any(|variable| {
            switches::active().witness_without_empty_variable || self.empty_sort(variable).is_some()
        })
    }
}

fn unjoined_report(candidate: &Candidate<'_>, reason: UnjoinedReason) -> UnjoinedPair {
    UnjoinedPair {
        first: Arc::clone(candidate.first),
        second: Arc::clone(candidate.second),
        position: candidate.position.clone(),
        overlap: None,
        sides: None,
        reached: None,
        refused: None,
        conditions: None,
        reason,
        withdrawn: Vec::new(),
        rewrites_argument: false,
        hook: None,
    }
}

fn flatten(predicate: Predicate, into: &mut BTreeSet<Predicate>) {
    match predicate {
        Predicate::True => {}
        Predicate::And(conjuncts) => {
            for conjunct in conjuncts.iter().cloned() {
                flatten(conjunct, into);
            }
        }
        predicate => {
            into.insert(predicate);
        }
    }
}

/// Whether a thread-local test hook (choice sampling seed, overlap recording, non-default
/// mutation switches, or `without_replace_lemma`) requires running the critical-pair check live
/// instead of reusing or populating a cached [`ValueClaims`] verdict.
#[inline]
pub(crate) fn is_cache_bypassed() -> bool {
    if crate::choice_sampling::seed().is_some() {
        return true;
    }
    #[cfg(test)]
    {
        RECORDED.with(|recorded| recorded.borrow().is_some())
            || switches::active() != switches::Switches::default()
            || hooks::is_without_replace_lemma()
    }
    #[cfg(not(test))]
    {
        false
    }
}

/// Run the check on `definition`, which must hold [`ValueClaims::withheld`], classifying the
/// stage-2 pairs `scope` names.
pub(crate) fn check(
    definition: &BackendDefinition,
    scope: CheckScope,
    memo: ConditionMemo,
) -> ValueClaims {
    check_with_all(definition, scope, memo).0
}

/// [`check`], also returning the full [`CheckScope::All`] verdict whenever one was computed
/// (always when `scope == CheckScope::All`, and also when `scope == CheckScope::Gate` ran
/// witness adoption under `CheckScope::All`).
pub(crate) fn check_with_all(
    definition: &BackendDefinition,
    scope: CheckScope,
    memo: ConditionMemo,
) -> (ValueClaims, Option<ValueClaims>) {
    // The verdict is cached with the definition, so it must not depend on the request that loads
    // it: the check reads no request cancellation and no outer step deadline, only the budget of
    // polls it installs for each condition, whose stops depend on the definition alone.
    crate::stop::detached(|| check_detached(definition, scope, memo))
}

/// Runs [`CheckScope::All`] while recording a [`BaselineConfluenceCache`] if pass 1 proposed no
/// witnesses and met no stack stops or catch-all equations.
pub(crate) fn check_recording_cache(
    definition: &BackendDefinition,
    memo: ConditionMemo,
) -> (ValueClaims, Option<BaselineConfluenceCache>) {
    crate::stop::detached(|| check_detached_recording(definition, memo))
}

/// Attempts an incremental [`CheckScope::All`] check against `baseline`, returning `None` if any
/// global invariant fails, stage 1 changes any family's confluence flag, or any live dirty pair
/// proposes a witness (signaling the caller to fall back to [`check_with_all`]).
pub(crate) fn check_incremental(
    definition: &BackendDefinition,
    baseline: &BaselineConfluenceCache,
    memo: ConditionMemo,
) -> Option<(ValueClaims, Option<ValueClaims>)> {
    crate::stop::detached(|| {
        let _span = measure::algorithm_span(measure::Algorithm::BackendConfluenceCheck);
        let _apart = ApartScope::enter();
        let _domain = crate::term::domain::DomainScope::enter(definition);
        let mut aborted = false;
        let (checked, proposed) = crate::rule::with_apart_names_restored(|| {
            check_pass(
                definition,
                CheckScope::All,
                memo,
                &[],
                true,
                IncrementalPlan::Reuse {
                    cache: baseline,
                    aborted: &mut aborted,
                },
            )
        });
        if aborted || proposed.proposed != 0 {
            return None;
        }
        let claims = ValueClaims(Arc::new(Verdict::Checked(Box::new(checked))));
        Some((claims.clone(), Some(claims)))
    })
}

enum IncrementalPlan<'a> {
    None,
    Record(&'a mut Option<incremental::CacheRecorder>),
    Reuse {
        cache: &'a BaselineConfluenceCache,
        aborted: &'a mut bool,
    },
}

enum IncrementalMode<'a> {
    Record(&'a mut incremental::CacheRecorder),
    Reuse(incremental::ReuseContext<'a>),
}

/// Fast pass-1 check classifying only hook pairs (and reporting `UnmodelledHook` equations) on
/// `definition`, which must hold [`ValueClaims::withheld`].
///
/// Soundness of the fast path: if every hook pair joins or is refuted in pass 1 (no pair with
/// `pair.hook.is_some()` in `unjoined`) and `condition_stack_stops == 0`, then pass 2 of
/// [`CheckScope::All`] cannot turn any joined or refuted hook pair into an unjoined pair because
/// witness adoption (`witness::adopted`) requires that nothing pass 1 joined or refuted is lost.
/// If any hook pair stays unjoined or a stack stop occurs, callers fall back to `CheckScope::All`.
pub(crate) fn check_hooks_only(
    definition: &BackendDefinition,
    memo: ConditionMemo,
) -> ValueClaims {
    crate::stop::detached(|| check_hooks_detached(definition, memo))
}

fn check_hooks_detached(definition: &BackendDefinition, memo: ConditionMemo) -> ValueClaims {
    let _span = measure::algorithm_span(measure::Algorithm::BackendConfluenceCheck);
    let _apart = ApartScope::enter();
    let _domain = crate::term::domain::DomainScope::enter(definition);
    crate::rule::with_apart_names_restored(|| {
        let (groups, equations, group_counts) = executable_equations(definition, &[]);
        let mut checked = Checked::default();
        checked.counts.equations = equations.len();
        checked.group_counts = group_counts.clone();
        let hook_symbols = hooks::HookSymbols::of(definition);
        let mut hook_census = HookCounts::default();
        let mut meanings = Vec::<(usize, Name, Vec<Arc<RewriteRule>>)>::new();
        let mut unjoined = Vec::<UnjoinedPair>::new();
        for (position, equation) in equations.iter().enumerate() {
            let Some(hook) = hooks::root_hook(&equation.rule.lhs) else {
                continue;
            };
            if !matches!(equation.group.index, TermIndex::Symbol(_)) {
                continue;
            }
            hook_census.equations += 1;
            if !definition.evaluates_hook(&hook) {
                hook_census.unevaluated += 1;
                continue;
            }
            let rhs = match &equation.rule.rhs {
                RuleRhs::Term(term) => Some(term),
                _ => None,
            };
            match hooks::meaning(
                &hook_symbols,
                &hook,
                &equation.rule.lhs,
                rhs,
                equation.rule.requires.iter(),
            ) {
                hooks::Meaning::Built(rules) => meanings.push((position, hook, rules)),
                hooks::Meaning::Unwritten | hooks::Meaning::Unbuildable => {
                    hook_census.unmodelled += 1;
                    unjoined.push(UnjoinedPair {
                        first: Arc::clone(&equation.rule),
                        second: Arc::clone(&equation.rule),
                        position: Vec::new(),
                        overlap: None,
                        sides: None,
                        reached: None,
                        refused: None,
                        conditions: None,
                        reason: UnjoinedReason::UnmodelledHook(hook),
                        withdrawn: Vec::new(),
                        rewrites_argument: false,
                        hook: None,
                    });
                }
            }
        }
        checked.counts.hook = hook_census;
        if meanings.is_empty() || switches::active().skip_hook_pairs {
            for pair in &mut unjoined {
                pair.spell_canonically();
            }
            checked.counts.unjoined = unjoined.len();
            checked.unjoined = unjoined;
            return ValueClaims(Arc::new(Verdict::Checked(Box::new(checked))));
        }
        let families = Families::of(definition);
        let mut family_violations = vec![false; families.len()];
        if families.len() > 0 {
            for equation in &equations {
                let TermIndex::Symbol(name) = &equation.group.index else {
                    continue;
                };
                let Some(family) = families.family(name) else {
                    continue;
                };
                if definition.overloads().overloaded_by(name).is_empty() {
                    continue;
                }
                if overload_equation(definition, &equation.rule).is_none()
                    && is_overload_like(definition, &equation.rule)
                {
                    family_violations[family] = true;
                }
            }
            for (family, violated) in family_violations.iter_mut().enumerate() {
                let members = families.members(family).to_vec();
                for (index, left) in members.iter().enumerate() {
                    for right in &members[index + 1..] {
                        let common = definition.overloads().common_overloads(left, right);
                        if common.is_empty()
                            || definition.overloads().is_overloading(left, right)
                            || definition.overloads().is_overloading(right, left)
                        {
                            continue;
                        }
                        let minimal = common
                            .iter()
                            .filter(|candidate| {
                                !common.iter().any(|other| {
                                    other != *candidate
                                        && definition.overloads().is_overloading(candidate, other)
                                })
                            })
                            .count();
                        if minimal != 1 {
                            *violated = true;
                        }
                    }
                }
            }
        }
        let mut context = Context {
            definition,
            families,
            sorts: symbols::Sorts::of(definition),
            groups,
            renamed: FxHashMap::default(),
            memo: (memo == ConditionMemo::On && !switches::active().no_condition_memo)
                .then(memo::Memo::default),
            memberships: Arc::new(conditions::memberships(definition)),
            fresh: 0,
            counts: CheckCounts::default(),
            group_counts,
            proposals: None,
        };
        context.counts.equations = checked.counts.equations;
        context.counts.hook = hook_census;
        context.counts.families = context.families.len();
        // Stage 1: mark confluent overload families identically to `check_pass` so `may_lift`
        // during hook-pair unification and joining agrees with `CheckScope::All`.
        if context.families.len() > 0 {
            let mut stage_one = vec![true; context.families.len()];
            let family_groups: Vec<(usize, GroupKey, Vec<Arc<RewriteRule>>)> = context
                .groups
                .iter()
                .filter_map(|(index, priorities)| {
                    let TermIndex::Symbol(name) = index else {
                        return None;
                    };
                    let family = context.families.family(name)?;
                    Some(priorities.iter().map(move |(priority, rules)| {
                        (
                            family,
                            GroupKey {
                                index: index.clone(),
                                priority: *priority,
                            },
                            rules.clone(),
                        )
                    }))
                })
                .flatten()
                .collect();
            for (family, group, rules) in &family_groups {
                for (position, first) in rules.iter().enumerate() {
                    for second in &rules[position + 1..] {
                        let candidate = Candidate {
                            first,
                            second,
                            position: Vec::new(),
                            lifting: false,
                            group,
                            counted: Counted::Group,
                            gate_classified: true,
                            restricted_by: &[],
                        };
                        if let Classified::NotJoined(_) = context.classify_in_group(&candidate) {
                            stage_one[*family] = false;
                        }
                    }
                }
            }
            for (family, (joined, violated)) in
                stage_one.iter().zip(&family_violations).enumerate()
            {
                if *joined && !violated {
                    context.families.set_confluent(family);
                    context.counts.confluent_families += 1;
                }
            }
        }
        for (position, hook, rules) in &meanings {
            let equation = &equations[*position];
            // Match `check_pass`'s exact priority-number restriction (`attributes.priority`, NOT
            // `group.priority` / `rank()`, since `AFTER_SIBLINGS_RANK` sits above peer `owise`
            // and higher-priority siblings).
            let restricted_by: Vec<Arc<RewriteRule>> = context
                .groups
                .get(&equation.group.index)
                .map(|priorities| {
                    priorities
                        .values()
                        .flatten()
                        .filter(|sibling| {
                            sibling.attributes.priority < equation.rule.attributes.priority
                        })
                        .cloned()
                        .collect()
                })
                .unwrap_or_default();
            for meaning in rules {
                let candidate = Candidate {
                    first: &equation.rule,
                    second: meaning,
                    position: Vec::new(),
                    lifting: true,
                    group: &equation.group,
                    counted: Counted::Hook,
                    gate_classified: false,
                    restricted_by: &restricted_by,
                };
                if let Classified::NotJoined(mut pair) = context.classify(&candidate) {
                    context.counts.hook.not_joined += 1;
                    pair.hook = Some(hook.clone());
                    unjoined.push(*pair);
                }
            }
        }
        for pair in &mut unjoined {
            pair.spell_canonically();
        }
        checked.counts = context.counts;
        checked.counts.unjoined = unjoined.len();
        checked.group_counts = std::mem::take(&mut context.group_counts);
        checked.unjoined = unjoined;
        ValueClaims(Arc::new(Verdict::Checked(Box::new(checked))))
    })
}

/// The executable equations the check reads (every equation of the function theory but the
/// `symbolic` ones), by index and priority as equation selection offers them, and in one list;
/// and the counts of every group of the function theory, with its executable and its `symbolic`
/// equations counted.
///
/// The `witnesses` (pass 2, `witness.rs`) are added, each to the group of its index and its
/// priority, [`witness::WITNESS_PRIORITY`], below every group of that index.
fn executable_equations(
    definition: &BackendDefinition,
    witnesses: &[Arc<RewriteRule>],
) -> (Groups, Vec<Equation>, BTreeMap<GroupKey, GroupCounts>) {
    let mut groups = Groups::new();
    let mut equations = Vec::new();
    let mut group_counts = BTreeMap::new();
    for (index, priorities) in definition.function_theory() {
        for (priority, rules) in priorities {
            let group = GroupKey {
                index: index.clone(),
                priority: *priority,
            };
            let counts: &mut GroupCounts = group_counts.entry(group.clone()).or_default();
            for rule in rules {
                if symbolic(rule) && !switches::active().join_with_symbolic {
                    counts.symbolic_equations += 1;
                    continue;
                }
                counts.equations += 1;
                groups
                    .entry(index.clone())
                    .or_default()
                    .entry(*priority)
                    .or_default()
                    .push(Arc::clone(rule));
                equations.push(Equation {
                    rule: Arc::clone(rule),
                    group: group.clone(),
                    witness: false,
                });
            }
        }
    }
    for rule in witnesses {
        let group = GroupKey {
            index: term_index(&rule.lhs),
            priority: rule.attributes.priority,
        };
        group_counts.entry(group.clone()).or_default().equations += 1;
        groups
            .entry(group.index.clone())
            .or_default()
            .entry(group.priority)
            .or_default()
            .push(Arc::clone(rule));
        equations.push(Equation {
            rule: Arc::clone(rule),
            group,
            witness: true,
        });
    }
    (groups, equations, group_counts)
}

fn check_detached(
    definition: &BackendDefinition,
    scope: CheckScope,
    memo: ConditionMemo,
) -> (ValueClaims, Option<ValueClaims>) {
    let _span = measure::algorithm_span(measure::Algorithm::BackendConfluenceCheck);
    let _apart = ApartScope::enter();
    let _domain = crate::term::domain::DomainScope::enter(definition);
    // Each pass starts from the same renaming counter, so that it is a function of the
    // definition, its scope and its witnesses, whatever pass ran before it.
    let pass = |scope: CheckScope, witnesses: &[Arc<RewriteRule>], propose: bool| {
        crate::rule::with_apart_names_restored(|| {
            check_pass(
                definition,
                scope,
                memo,
                witnesses,
                propose,
                IncrementalPlan::None,
            )
        })
    };
    let verdict = |mut checked: Checked, stack_stops: usize| {
        checked.counts.condition_stack_stops =
            checked.counts.condition_stack_stops.max(stack_stops);
        ValueClaims(Arc::new(Verdict::Checked(Box::new(checked))))
    };
    let (first, proposed) = pass(scope, &[], true);
    let mut total_stack_stops = first.counts.condition_stack_stops;
    if proposed.proposed == 0 {
        let claims = verdict(first, total_stack_stops);
        let all = (scope == CheckScope::All).then(|| claims.clone());
        return (claims, all);
    }
    // Witnesses were proposed (`witness.rs`). `W`, the adoption and condition 4 are decided once,
    // by the full check (design B2): the load's scope does not classify every pair, so its own
    // conditions 2 and 3 could adopt a pass the full check refuses, and two scopes would read
    // two models. The load's scope then runs its own pass 2 with that `W`, and condition 4 is
    // checked on it again, not assumed: its closure is contained in the full check's only where
    // the two scopes classify alike, which is tested, not derived (compat, "Anywhere rules"). A
    // witness head tainted in it keeps its pass 1.
    // Test switches `adopt_unvalidated_witnesses` (each proposing pair joined by its own
    // proposal, no pass 2) and `witnesses_only_at_their_pair` (`witness::only_at_their_pairs`).
    if switches::active().adopt_unvalidated_witnesses && !switches::active().adopt_pass_1 {
        let full_first = (scope == CheckScope::Gate).then(|| {
            crate::path_facts::without_run_record(|| pass(CheckScope::All, &[], true))
        });
        if let Some((checked, _)) = &full_first {
            total_stack_stops = total_stack_stops.saturating_add(checked.counts.condition_stack_stops);
        }
        let witnesses = full_first
            .as_ref()
            .map_or(&proposed, |(_, witnesses)| witnesses);
        let mut chosen = witness::adopted_unvalidated(first, witnesses);
        chosen.counts.witness_pass = if witnesses.rules.is_empty() {
            WitnessPass::Kept
        } else {
            WitnessPass::Adopted
        };
        let claims = verdict(chosen, total_stack_stops);
        let all = (scope == CheckScope::All).then(|| claims.clone());
        return (claims, all);
    }
    let mut full_kept: Option<(Checked, usize)> = None;
    let adopted = (!switches::active().adopt_pass_1)
        .then(|| {
            let full_first = (scope == CheckScope::Gate).then(|| {
                crate::path_facts::without_run_record(|| pass(CheckScope::All, &[], true))
            });
            let full_first_stops = full_first
                .as_ref()
                .map_or(first.counts.condition_stack_stops, |(checked, _)| {
                    checked.counts.condition_stack_stops
                });
            if let Some((checked, _)) = &full_first {
                total_stack_stops =
                    total_stack_stops.saturating_add(checked.counts.condition_stack_stops);
            }
            let (decision, witnesses) = full_first
                .as_ref()
                .map_or((&first, &proposed), |(checked, witnesses)| {
                    (checked, witnesses)
                });
            if witnesses.rules.is_empty() {
                if let Some((mut checked, _)) = full_first {
                    checked.counts.witness_pass = WitnessPass::Kept;
                    full_kept = Some((checked, full_first_stops));
                }
                return None;
            }
            let ((mut full_second, _), second_facts) = if scope == CheckScope::Gate {
                (
                    crate::path_facts::without_run_record(|| {
                        pass(CheckScope::All, &witnesses.rules, false)
                    }),
                    Vec::new(),
                )
            } else {
                crate::path_facts::capture_run_record(|| {
                    pass(CheckScope::All, &witnesses.rules, false)
                })
            };
            let full_stops =
                full_first_stops.saturating_add(full_second.counts.condition_stack_stops);
            total_stack_stops =
                total_stack_stops.saturating_add(full_second.counts.condition_stack_stops);
            witness::only_at_their_pairs(&mut full_second, decision, &witnesses.proposing);
            if witness::adopted(decision, &full_second, witnesses) {
                crate::path_facts::merge_run_record(second_facts);
                Some((
                    witnesses.rules.clone(),
                    witnesses.proposing.clone(),
                    full_second,
                    full_stops,
                ))
            } else {
                if let Some((mut checked, _)) = full_first {
                    checked.counts.witness_pass = WitnessPass::Kept;
                    full_kept = Some((checked, full_stops));
                }
                None
            }
        })
        .flatten();
    let Some((witnesses, proposing, mut full_second, full_stops)) = adopted else {
        let mut kept = first;
        kept.counts.witness_pass = WitnessPass::Kept;
        let claims = verdict(kept, total_stack_stops);
        let all = if scope == CheckScope::All {
            Some(claims.clone())
        } else {
            full_kept.map(|(checked, stops)| verdict(checked, stops))
        };
        return (claims, all);
    };
    full_second.counts.witness_pass = WitnessPass::Adopted;
    full_second.witnesses = witnesses.clone();
    if scope == CheckScope::All {
        let claims = verdict(full_second, total_stack_stops);
        return (claims.clone(), Some(claims));
    }
    let all_claims = verdict(full_second, full_stops);
    let mut second = pass(scope, &witnesses, false).0;
    total_stack_stops = total_stack_stops.saturating_add(second.counts.condition_stack_stops);
    if !witness::heads_untainted(&second, &witnesses) {
        let mut kept = first;
        kept.counts.witness_pass = WitnessPass::Kept;
        return (verdict(kept, total_stack_stops), Some(all_claims));
    }
    witness::only_at_their_pairs(&mut second, &first, &proposing);
    second.counts.witness_pass = WitnessPass::Adopted;
    second.witnesses = witnesses;
    (verdict(second, total_stack_stops), Some(all_claims))
}

fn check_detached_recording(
    definition: &BackendDefinition,
    memo: ConditionMemo,
) -> (ValueClaims, Option<BaselineConfluenceCache>) {
    let _span = measure::algorithm_span(measure::Algorithm::BackendConfluenceCheck);
    let _apart = ApartScope::enter();
    let _domain = crate::term::domain::DomainScope::enter(definition);
    let mut recorder = None;
    let (first, proposed) = crate::rule::with_apart_names_restored(|| {
        check_pass(
            definition,
            CheckScope::All,
            memo,
            &[],
            true,
            IncrementalPlan::Record(&mut recorder),
        )
    });
    if proposed.proposed == 0 {
        let cache = recorder.and_then(|rec| rec.finish(definition, &first));
        let claims = ValueClaims(Arc::new(Verdict::Checked(Box::new(first))));
        return (claims, cache);
    }
    // Witnesses were proposed: fall back to the full witness-adoption path with no cache.
    let (claims, _) = check_detached(definition, CheckScope::All, memo);
    (claims, None)
}

/// One pass of the check in `scope`, on the definition's executable equations and `witnesses`
/// (`witness.rs`); with `propose`, the witnesses its non-joined overlaps over sorts with no
/// normal form propose, settled.
#[allow(
    clippy::too_many_lines,
    reason = "the check's stages in their order, each a short loop"
)]
fn check_pass(
    definition: &BackendDefinition,
    scope: CheckScope,
    memo: ConditionMemo,
    witnesses: &[Arc<RewriteRule>],
    propose: bool,
    incremental: IncrementalPlan<'_>,
) -> (Checked, witness::Witnesses) {
    let mut checked = Checked::default();
    let (groups, equations, group_counts) = executable_equations(definition, witnesses);
    checked.counts.equations = equations.len() - witnesses.len();
    checked.counts.witnesses = witnesses.len();

    // P5: one lookup per equation.
    let mut row_seeds = Vec::new();
    for equation in &equations {
        let violation = match &equation.group.index {
            TermIndex::Symbol(name) => definition.symbols().get(name).and_then(|symbol| {
                // A constructor that heads an equation is no free constructor
                // (`SymbolAttributes::constructor_equated`), and its equations stay outside the
                // check's reasoning, as every constructor's.
                (symbol.attributes.head_role() == HeadRole::FreeConstructor
                    || symbol.attributes.constructor_equated())
                .then(|| ViolationKind::ConstructorHeaded(name.clone()))
            }),
            TermIndex::Injection => Some(ViolationKind::InjectionHeaded),
            index @ (TermIndex::Map | TermIndex::List | TermIndex::Set | TermIndex::Variable) => {
                checked.tainted_indexes.insert(index.clone());
                Some(ViolationKind::IndexedAt(index.clone()))
            }
            TermIndex::DomainValue | TermIndex::And => None,
        };
        if let Some(kind) = violation {
            if kind.withdraws() {
                // An equation outside the check's reasoning: its overlaps are never classified,
                // so it is seeded into the closure like a pair that does not join (R1.5).
                row_seeds.push(Arc::clone(&equation.rule));
            }
            checked.violations.push(Violation {
                rule: Some(Arc::clone(&equation.rule)),
                kind,
            });
        }
    }
    // Per-equation reports: equations the evaluator never applies as written. Each describes one
    // axiom against the evaluator, whatever claims the definition makes, so the walk runs before
    // the check decides whether any claim can be withdrawn; where claims exist, the reported
    // equations are also seeded into the closure like pairs that do not join.
    let mut unjoined = equations
        .iter()
        .filter_map(|equation| {
            // An equation the evaluator never applies as written is reported as such first,
            // whether or not it also holds an open literal: no execution applies it either, so
            // `OpenLiteral` (reported only where it withdraws a claim, as one an execution
            // applies) would hide it. Seeding does not depend on the reason: every pair listed
            // here seeds its equation, and the joins and the overload branch below read
            // `open_literals` directly.
            let never_applied = if equation
                .rule
                .computed_attributes
                .unbound_result_variables
                .is_empty()
            {
                computed_below_root(&equation.rule.lhs).map(UnjoinedReason::ComputedBelowRoot)
            } else {
                Some(UnjoinedReason::UnboundResultVariables)
            };
            let reason = if let Some(reason) = never_applied {
                reason
            } else if let Some(reading) = equation.rule.attributes.frontend_readings.first()
                && equation.rule.computed_attributes.open_literals.is_empty()
            {
                // An equation resting on a reading of its K text is seeded alone, as one holding
                // an open literal is below, by the same closure argument: no overlap of it is
                // decided, since what it states holds under that reading only.
                UnjoinedReason::AxiomReading(reading.parameter)
            } else {
                let literal = equation.rule.computed_attributes.open_literals.first()?;
                // The literal is not apart from any value, so no overlap of the equation is
                // refuted or joined on its element: the equation is joined with nothing.
                //
                // Seeding it alone taints every equation it could overlap in some model, so the
                // pairs whose overlap the literal's element hides (a unifier that fails only on
                // k-rust's element, `f(h(256p8))` against `h(255p8)`) need no seed of their own:
                // an overlap of two equations puts the head of one at a non-variable position of
                // the other's left-hand side (the root included), and the closure's T-sym taints
                // every symbol this equation mentions, its own head and its left-hand side's
                // symbols, each an equation head where the other equation is rooted (taintable);
                // T1 then taints the other equation, whose left-hand side mentions its own head
                // or this equation's head. An equation indexed at a collection or a bare variable
                // is seeded by its precondition row, and one rooted at another member of an
                // overload family below. So the closure is what seeding both equations of every
                // such pair would give
                // (`an_open_literal_taints_the_equations_its_element_may_overlap`).
                UnjoinedReason::OpenLiteral(literal.to_string())
            };
            Some(UnjoinedPair {
                first: Arc::clone(&equation.rule),
                second: Arc::clone(&equation.rule),
                position: Vec::new(),
                overlap: None,
                sides: None,
                reached: None,
                refused: None,
                conditions: None,
                reason,
                withdrawn: Vec::new(),
                rewrites_argument: false,
                hook: None,
            })
        })
        .collect::<Vec<_>>();

    // The overload axioms identify an application of one member of a family with an injection of
    // another's, so an equation rooted at another member may overlap an equation holding an open
    // literal without mentioning a symbol that equation taints. Where such an equation's
    // left-hand side mentions an overloaded symbol, every equation rooted at an overloaded symbol
    // is seeded with it (more than its pairs would seed; the case is rare).
    let overloaded = |name: &Name| definition.overloads().is_overloaded(name);
    let mentions_overloaded = |term: &Term| {
        let mut found = false;
        term.visit_symbols(&mut |symbol| found |= overloaded(&symbol.name));
        found
    };
    if equations.iter().any(|equation| {
        (!equation.rule.computed_attributes.open_literals.is_empty()
            || equation.rule.attributes.rests_on_readings())
            && mentions_overloaded(&equation.rule.lhs)
    }) {
        row_seeds.extend(
            equations
                .iter()
                .filter(|equation| {
                    matches!(&equation.group.index, TermIndex::Symbol(name) if overloaded(name))
                })
                .map(|equation| Arc::clone(&equation.rule)),
        );
    }

    // The equations at hooked symbols: each at a hook the evaluator applies is paired with the
    // hook's written meaning below, or reported here, whatever the scope, when the hook has none
    // in this definition (`hooks.rs`). The written meanings live for the whole check, which keys
    // its renamed copies of second equations by address.
    let hook_symbols = hooks::HookSymbols::of(definition);
    let mut hook_census = HookCounts::default();
    let mut meanings = Vec::<(usize, Name, Vec<Arc<RewriteRule>>)>::new();
    for (position, equation) in equations.iter().enumerate() {
        let Some(hook) = hooks::root_hook(&equation.rule.lhs) else {
            continue;
        };
        if !matches!(equation.group.index, TermIndex::Symbol(_)) {
            continue;
        }
        hook_census.equations += 1;
        if !definition.evaluates_hook(&hook) {
            hook_census.unevaluated += 1;
            continue;
        }
        let rhs = match &equation.rule.rhs {
            RuleRhs::Term(term) => Some(term),
            _ => None,
        };
        match hooks::meaning(
            &hook_symbols,
            &hook,
            &equation.rule.lhs,
            rhs,
            equation.rule.requires.iter(),
        ) {
            hooks::Meaning::Built(rules) => meanings.push((position, hook, rules)),
            hooks::Meaning::Unwritten | hooks::Meaning::Unbuildable => {
                hook_census.unmodelled += 1;
                unjoined.push(UnjoinedPair {
                    first: Arc::clone(&equation.rule),
                    second: Arc::clone(&equation.rule),
                    position: Vec::new(),
                    overlap: None,
                    sides: None,
                    reached: None,
                    refused: None,
                    conditions: None,
                    reason: UnjoinedReason::UnmodelledHook(hook),
                    withdrawn: Vec::new(),
                    rewrites_argument: false,
                    hook: None,
                });
            }
        }
    }
    checked.counts.hook = hook_census;

    let families = Families::of(definition);
    // P5 rows of the overload families. They read no pair, so every scope computes them, the
    // load's shortcut below included.
    let mut family_violations = vec![false; families.len()];
    for equation in &equations {
        let TermIndex::Symbol(name) = &equation.group.index else {
            continue;
        };
        let Some(family) = families.family(name) else {
            continue;
        };
        if definition.overloads().overloaded_by(name).is_empty() {
            continue;
        }
        if overload_equation(definition, &equation.rule).is_none()
            && is_overload_like(definition, &equation.rule)
        {
            family_violations[family] = true;
            checked.violations.push(Violation {
                rule: Some(Arc::clone(&equation.rule)),
                kind: ViolationKind::OverloadShape(name.clone()),
            });
        }
    }
    for (family, violated) in family_violations.iter_mut().enumerate() {
        let members = families.members(family).to_vec();
        for (index, left) in members.iter().enumerate() {
            for right in &members[index + 1..] {
                let common = definition.overloads().common_overloads(left, right);
                if common.is_empty()
                    || definition.overloads().is_overloading(left, right)
                    || definition.overloads().is_overloading(right, left)
                {
                    continue;
                }
                let minimal = common
                    .iter()
                    .filter(|candidate| {
                        !common.iter().any(|other| {
                            other != *candidate
                                && definition.overloads().is_overloading(candidate, other)
                        })
                    })
                    .count();
                if minimal != 1 {
                    *violated = true;
                    checked.violations.push(Violation {
                        rule: None,
                        kind: ViolationKind::NoLeastCommonOverload(left.clone(), right.clone()),
                    });
                }
            }
        }
    }

    let withdrawable = definition
        .symbols()
        .values()
        .any(|symbol| closure::taintable(symbol) && certified_root(definition, symbol));
    let rooted_at_gate_symbol = equations.iter().any(|equation| {
        matches!(&equation.group.index, TermIndex::Symbol(name) if gate_symbol(definition, name))
    });
    if scope == CheckScope::Gate && !withdrawable && !rooted_at_gate_symbol {
        // The load's shortcut, valid only where no pair it would classify can change a claim or
        // be named. No symbol the gate is asked about (`certified_root`, the union of the sites'
        // symbol classes) can be tainted by any closure (`closure::taintable`): there is no
        // equation head, hooked or not, and every overloaded symbol is a free constructor or
        // hooked. So no pair changes a claim, and the collection claims read only equations
        // indexed at a collection or a bare variable, which the rows above taint. No executable
        // equation is rooted at a gate symbol either, so no inner pair rewrites an argument
        // (`UnjoinedPair::in_argument`), the one kind of pair the load names whatever it
        // withdraws; `rooted_at_gate_symbol` over-approximates "some inner pair can rewrite an
        // argument at a gate symbol". The precondition rows are computed above, whatever the
        // scope. Classifying a pair reads neither the gate nor relevance, so `CheckScope::All`
        // classifies every pair of such a definition all the same.
        checked.counts.unjoined = unjoined.len();
        checked.group_counts = group_counts;
        debug_assert_eq!(
            group_sums_differ(&checked.counts, &checked.group_counts, &unjoined),
            Vec::<String>::new(),
            "the per-group counts sum to the totals"
        );
        checked.unjoined = unjoined;
        return (checked, witness::Witnesses::default());
    }

    let mut context = Context {
        definition,
        families,
        sorts: symbols::Sorts::of(definition),
        groups,
        renamed: FxHashMap::default(),
        memo: (memo == ConditionMemo::On && !switches::active().no_condition_memo)
            .then(memo::Memo::default),
        memberships: Arc::new(conditions::memberships(definition)),
        fresh: 0,
        counts: CheckCounts::default(),
        group_counts,
        proposals: propose.then(Vec::new),
    };
    context.counts.equations = checked.counts.equations;
    context.counts.witnesses = checked.counts.witnesses;
    context.counts.hook = hook_census;
    context.counts.families = context.families.len();

    let mut aborted_flag: Option<&mut bool> = None;
    let mut mode: Option<IncrementalMode<'_>> = match incremental {
        IncrementalPlan::None => None,
        IncrementalPlan::Record(slot) => {
            *slot = Some(incremental::CacheRecorder::new(
                &equations,
                context.sorts.clone(),
                (*context.memberships).clone(),
            ));
            slot.as_mut().map(IncrementalMode::Record)
        }
        IncrementalPlan::Reuse { cache, aborted } => {
            match cache.prepare_reuse(
                definition,
                Some(&equations),
                Some(&context.sorts),
                Some(&context.memberships),
            ) {
                Some(reuse) => {
                    aborted_flag = Some(aborted);
                    Some(IncrementalMode::Reuse(reuse))
                }
                None => {
                    *aborted = true;
                    return (Checked::default(), witness::Witnesses::default());
                }
            }
        }
    };

    // Self pairs: an equation whose left-hand side matches one subject in several ways is a
    // root peak with itself (R2.2). It joins when its right-hand side and `ensures` read only
    // variables every matching gives the same value; otherwise it is not shown to join.
    for equation in &equations {
        if switches::active().drop_several_matches {
            break;
        }
        let undetermined = undetermined_variables(&equation.rule.lhs);
        if undetermined.is_empty() {
            continue;
        }
        context.counts.several_matches += 1;
        context.counts.overlaps += 1;
        let group = context.group(&equation.group);
        group.self_pairs += 1;
        group.overlaps += 1;
        let read = match &equation.rule.rhs {
            RuleRhs::Term(term) => Some(term.attributes().variables.to_btree_set()),
            RuleRhs::Bottom => Some(BTreeSet::new()),
            RuleRhs::Disjunction(_) | RuleRhs::Top | RuleRhs::Predicates(_)
                if switches::active().self_pair_reads_opaque_rhs_as_nothing =>
            {
                Some(BTreeSet::new())
            }
            // A right-hand side the check does not read: count it as reading every variable.
            RuleRhs::Disjunction(_) | RuleRhs::Top | RuleRhs::Predicates(_) => None,
        }
        .map(|mut read| {
            if !switches::active().self_pair_ignores_ensures {
                for predicate in equation.rule.ensures.iter() {
                    read.extend(predicate.free_variables());
                }
            }
            read
        });
        if read.is_some_and(|read| read.is_disjoint(&undetermined))
            || ac_self_pairs::is_commutative_ac_self_pair(
                definition,
                &context,
                &equation.rule,
                &undetermined,
            )
            || ac_self_pairs::is_asymmetric_guard_self_pair(
                definition,
                &context,
                &equation.rule,
                &undetermined,
            )
        {
            context.counts.joined += 1;
            context.group(&equation.group).joined += 1;
            continue;
        }
        context.group(&equation.group).not_joined += 1;
        unjoined.push(UnjoinedPair {
            first: Arc::clone(&equation.rule),
            second: Arc::clone(&equation.rule),
            position: Vec::new(),
            overlap: None,
            sides: None,
            reached: None,
            refused: None,
            conditions: None,
            reason: UnjoinedReason::Unresolved(UnresolvedShape::SeveralMatches),
            withdrawn: Vec::new(),
            rewrites_argument: false,
            hook: None,
        });
    }

    // Stage 1: the root pairs at the members of each family, without lifting.
    let mut stage_one = vec![true; context.families.len()];
    let root_groups = context
        .groups
        .iter()
        .flat_map(|(index, priorities)| {
            let family = match index {
                TermIndex::Symbol(name) => context.families.family(name),
                _ => None,
            };
            priorities.iter().map(move |(priority, rules)| {
                let group = GroupKey {
                    index: index.clone(),
                    priority: *priority,
                };
                (family, group, rules.clone())
            })
        })
        .collect::<Vec<_>>();
    for (family, group, rules) in &root_groups {
        let Some(family) = *family else {
            continue;
        };
        for (position, first) in rules.iter().enumerate() {
            for second in &rules[position + 1..] {
                let candidate = Candidate {
                    first,
                    second,
                    position: Vec::new(),
                    lifting: false,
                    group,
                    counted: Counted::Group,
                    gate_classified: true,
                    restricted_by: &[],
                };
                if let Classified::NotJoined(pair) =
                    context.classify_group_incremental(&candidate, scope, &mut mode)
                {
                    stage_one[family] = false;
                    unjoined.push(*pair);
                }
            }
        }
    }
    for (family, (joined, violated)) in stage_one.iter().zip(&family_violations).enumerate() {
        if *joined && !violated {
            context.families.set_confluent(family);
            context.counts.confluent_families += 1;
        }
    }
    match &mut mode {
        Some(IncrementalMode::Record(recorder)) => {
            recorder.families = context.families.clone();
        }
        Some(IncrementalMode::Reuse(reuse)) if context.families != reuse.cache.families => {
            if let Some(flag) = aborted_flag {
                *flag = true;
            }
            return (Checked::default(), witness::Witnesses::default());
        }
        _ => {}
    }

    // Stage 2: every other root pair, and every inner pair, of which `Gate` classifies those
    // with a relevant equation (`CheckScope::Gate`).
    let mut closure = closure::Closure::new(definition, &context.sorts, &equations);
    let relevant = closure.relevant(&|symbol| gate_symbol(definition, symbol));
    context.counts.relevant_equations = equations
        .iter()
        .zip(&relevant)
        .filter(|(equation, relevant)| **relevant && !equation.witness)
        .count();
    let needs_both = switches::active().relevance_needs_both;
    // Whether the load's scope classifies a pair (the pairs that propose witnesses, in either
    // scope), and whether this scope does.
    let gate_classifies = |first: &Arc<RewriteRule>, second: &Arc<RewriteRule>| {
        let relevant = |rule| relevant[closure.id(rule)];
        if needs_both {
            relevant(first) && relevant(second)
        } else {
            relevant(first) || relevant(second)
        }
    };
    let classified = |first: &Arc<RewriteRule>, second: &Arc<RewriteRule>| {
        scope == CheckScope::All || gate_classifies(first, second)
    };
    for (family, group, rules) in &root_groups {
        if family.is_some() {
            continue;
        }
        for (position, first) in rules.iter().enumerate() {
            for second in &rules[position + 1..] {
                if !classified(first, second) {
                    context.counts.skipped += 1;
                    context.group(group).skipped += 1;
                    continue;
                }
                let candidate = Candidate {
                    first,
                    second,
                    position: Vec::new(),
                    lifting: true,
                    group,
                    counted: Counted::Group,
                    gate_classified: gate_classifies(first, second),
                    restricted_by: &[],
                };
                let result = context.classify_group_incremental(&candidate, scope, &mut mode);
                if let Classified::NotJoined(pair) = result {
                    unjoined.push(*pair);
                }
            }
        }
    }
    let switches = switches::active();
    for equation in &equations {
        if switches.drop_inner_positions {
            break;
        }
        for (position, subterm) in inner_positions(&equation.rule.lhs) {
            let index = term_index(&subterm);
            for second in context.candidates(&index) {
                if switches.separate_inner_by_priority && second.rank() != equation.rule.rank() {
                    continue;
                }
                // A pair at an argument whose second equation is rooted at a symbol a gate site
                // is asked about (an equation head or an overloaded symbol) is reported whatever
                // its relevance (`UnjoinedPair::in_argument`), so it is classified under every
                // scope. When that root is taintable, its closure reaches it and the pair is
                // relevant too; a hooked or free-constructor root is not taintable, which is why
                // the disjunct is needed.
                let rewrites_argument = argument_position(&equation.rule.lhs, &position)
                    && matches!(
                        term_index(&second.lhs),
                        TermIndex::Symbol(name) if gate_symbol(definition, &name)
                    );
                if !classified(&equation.rule, &second) && !rewrites_argument {
                    context.counts.skipped += 1;
                    context.group(&equation.group).skipped += 1;
                    continue;
                }
                let candidate = Candidate {
                    first: &equation.rule,
                    second: &second,
                    position: position.clone(),
                    lifting: true,
                    group: &equation.group,
                    counted: Counted::Group,
                    gate_classified: gate_classifies(&equation.rule, &second) || rewrites_argument,
                    restricted_by: &[],
                };
                let result = context.classify_group_incremental(&candidate, scope, &mut mode);
                if let Classified::NotJoined(mut pair) = result {
                    pair.rewrites_argument = rewrites_argument;
                    unjoined.push(*pair);
                }
            }
        }
    }

    // Hook pairs: each equation at a hook the evaluator applies before any equation, at the
    // root, against each equation of the hook's written meaning, whatever its priority group (its
    // axiom carries no antecedent about the builtin). Under `Gate`, only for a relevant equation:
    // a hook pair seeds only its definition equation into the closure.
    for (position, hook, rules) in &meanings {
        let equation = &equations[*position];
        if switches.skip_hook_pairs {
            break;
        }
        if scope == CheckScope::Gate && !relevant[closure.id(&equation.rule)] {
            context.counts.hook.skipped += rules.len();
            continue;
        }
        // The equations of the same symbol of a smaller number: the equation's sentence holds
        // only where none of them applies (kk:t12-eq-priority-owise [ruling.kore], the priority
        // restriction of equations), and the hook pair reads that restricted sentence
        // ([`Candidate::restricted_by`]).
        let restricted_by: Vec<Arc<RewriteRule>> = equations
            .iter()
            .filter(|sibling| {
                sibling.group.index == equation.group.index
                    && sibling.rule.attributes.priority < equation.rule.attributes.priority
            })
            .map(|sibling| Arc::clone(&sibling.rule))
            .collect();
        for (meaning_index, meaning) in rules.iter().enumerate() {
            let candidate = Candidate {
                first: &equation.rule,
                second: meaning,
                position: Vec::new(),
                lifting: true,
                group: &equation.group,
                counted: Counted::Hook,
                gate_classified: relevant[closure.id(&equation.rule)],
                restricted_by: &restricted_by,
            };
            let result = context.classify_hook_incremental(
                &candidate,
                hook,
                meaning_index,
                scope,
                &mut mode,
            );
            if let Classified::NotJoined(mut pair) = result {
                context.counts.hook.not_joined += 1;
                pair.hook = Some(hook.clone());
                unjoined.push(*pair);
            }
        }
    }

    // Settling the proposals unifies their left-hand sides; that work is no part of the verdict.
    let proposals = context.proposals.take().unwrap_or_default();
    if matches!(mode, Some(IncrementalMode::Reuse(_))) && !proposals.is_empty() {
        if let Some(flag) = aborted_flag {
            *flag = true;
        }
        return (Checked::default(), witness::Witnesses::default());
    }
    let counts = context.counts;
    let settled = witness::settle(&mut context, proposals);
    let stack_stops = context.counts.condition_stack_stops;
    context.counts = counts;
    context.counts.condition_stack_stops = stack_stops;
    checked.counts = context.counts;
    checked.counts.unjoined = unjoined.len();
    checked.group_counts = std::mem::take(&mut context.group_counts);
    debug_assert_eq!(
        group_sums_differ(&checked.counts, &checked.group_counts, &unjoined),
        Vec::<String>::new(),
        "the per-group counts sum to the totals"
    );
    debug_assert_eq!(
        checked.counts.simplifier_calls,
        checked.counts.condition_memo_hits
            + checked.counts.key_simplifications
            + checked.counts.as_written_simplifications,
        "every condition is answered from the memo, through its key or as written"
    );
    #[cfg(test)]
    {
        checked.families = Some(context.families.clone());
    }
    let mut pinned_heads = BTreeSet::new();
    for (symbol, heads) in closure.pinned_heads() {
        checked.violations.push(Violation {
            rule: None,
            kind: ViolationKind::PinnedByInjectiveTotal(symbol),
        });
        pinned_heads.extend(heads);
    }
    // A hook pair's second equation is a written meaning, which is no equation of the closure:
    // the pair says that the axiom `first` may be violated, and seeds it alone (the builtin's
    // interpretation is fixed in every model, which is why hooked symbols are not taintable).
    fn seeds(pair: &UnjoinedPair) -> Vec<&Arc<RewriteRule>> {
        if pair.hook.is_some() {
            vec![&pair.first]
        } else {
            vec![&pair.first, &pair.second]
        }
    }
    // A pair over a sort with no normal form seeds like any other: every model has an element
    // of that sort, at which both equations hold (`Context::uninhabited_sort`).
    for pair in &mut unjoined {
        pair.spell_canonically();
        pair.withdrawn = closure
            .taint(seeds(pair), [])
            .into_iter()
            .filter(|symbol| gate_symbol(definition, symbol))
            .collect();
    }
    let divergent = scope == CheckScope::Gate && switches::active().gate_taints_witnesses;
    let tainted = closure.taint(
        unjoined.iter().flat_map(seeds).chain(&row_seeds).chain(
            equations
                .iter()
                .filter(|equation| divergent && equation.witness)
                .map(|equation| &equation.rule),
        ),
        pinned_heads,
    );
    debug_assert!(
        switches::active().seed_heads_only
            || tainted.iter().all(|name| definition
                .symbols()
                .get(name)
                .is_some_and(|symbol| closure::taintable(symbol))),
        "the closure tainted a symbol outside `taintable`, which the shortcut reads: {tainted:?}"
    );
    for symbol in &tainted {
        checked
            .tainted_indexes
            .insert(TermIndex::Symbol(symbol.clone()));
    }
    checked.tainted_symbols = tainted;
    checked.unjoined = unjoined;
    (checked, settled)
}

/// The lesser production an overload equation of `rule`'s greater root lowers to, when `rule`
/// has the shape `g(inj(x1), ..., inj(xn)) = inj(h(x1, ..., xn))` (each injection possibly the
/// identity) with `h` a lesser production of `g`.
fn overload_equation(definition: &BackendDefinition, rule: &RewriteRule) -> Option<Name> {
    let TermKind::Application {
        symbol: greater,
        arguments,
        ..
    } = rule.lhs.kind()
    else {
        return None;
    };
    let RuleRhs::Term(rhs) = &rule.rhs else {
        return None;
    };
    let application = match rhs.kind() {
        TermKind::Injection { term, .. } => term,
        _ => rhs,
    };
    let TermKind::Application {
        symbol: lesser,
        arguments: lesser_arguments,
        ..
    } = application.kind()
    else {
        return None;
    };
    if !definition
        .overloads()
        .is_overloading(&greater.name, &lesser.name)
        || arguments.len() != lesser_arguments.len()
        || !rule.requires.is_empty()
    {
        return None;
    }
    let operand = |term: &Term| match term.kind() {
        TermKind::Injection { term, .. } => term.clone(),
        _ => term.clone(),
    };
    arguments
        .iter()
        .zip(lesser_arguments)
        .all(|(argument, lesser_argument)| {
            matches!(operand(argument).kind(), TermKind::Variable(_))
                && operand(argument) == *lesser_argument
        })
        .then(|| lesser.name.clone())
}

/// Whether `rule` lowers its greater root to a lesser production of it, whatever its shape: the
/// equations P5's shape row is about.
fn is_overload_like(definition: &BackendDefinition, rule: &RewriteRule) -> bool {
    let (
        TermKind::Application {
            symbol: greater, ..
        },
        RuleRhs::Term(rhs),
    ) = (rule.lhs.kind(), &rule.rhs)
    else {
        return false;
    };
    let application = match rhs.kind() {
        TermKind::Injection { term, .. } => term,
        _ => rhs,
    };
    matches!(application.kind(), TermKind::Application { symbol, .. }
        if definition.overloads().is_overloading(&greater.name, &symbol.name))
}
