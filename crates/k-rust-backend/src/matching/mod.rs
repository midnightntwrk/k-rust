//! ```toml algorithm
//! id = "backend.matching.syntactic"
//! name = "sort-aware one-way first-order matching by pair decomposition"
//! sites = ["match_terms_with_context", "match_terms", "match_terms_in_definition", "match_term_pairs_in_definition", "Matcher::run", "Matcher::match_one", "Matcher::match_maps", "Matcher::match_sets", "Matcher::match_lists", "SubjectNormalForms"]
//! variable = "p = pairs popped, bounded by |pattern| plus subject-side And duplications and one map_queue postponement per map pair; a = pair arity; s = bindings in the substitution; t = size of a bound term; k = items a collection pattern names; n = items of the subject collection"
//! counters = ["MatchingProblems", "MatchingPairs"]
//! span = "per problem"
//! consumes = [{ type = "k_rust_backend::matching::collections::CollectionSolution", role = "collection solution" }, { type = "k_rust_backend::instance_normal::token::InstanceNormal", role = "instance-normal evidence" }]
//! produces = [{ type = "k_rust_backend::matching::MatchResult", role = "match result" }]
//!
//! [[cost]]
//! mode = "one matching problem"
//! bound = "O(p x a) decomposition work plus the substitution operations at bindings (backend.substitution.apply), structural/sort comparisons and backend.normality.scan for equation-head evidence; SubjectNormalForms remembers each term's normality answer within this matching problem, while the scan's own memo lasts for its outer scope. Collection modes below count item searches/cuts separately."
//!
//! [[cost]]
//! mode = "a map or set pattern against a subject without rest (match_maps, match_sets): its items found and its rest bound"
//! bound = "O(k log n): one search per pattern item and one removal per found item, the rest sharing the subject's other nodes; a ground item missing from a ground subject fails without a removal"
//!
//! [[cost]]
//! mode = "a list pattern's items at either end (match_lists)"
//! bound = "O(k + log n): k item pairs and one cut of the longer side"
//! ```
//!
//! ```toml algorithm
//! id = "backend.matching.relation_query"
//! name = "subsort and overload membership queries"
//! sites = ["SortGraph::check_subsort"]
//! variable = "S = nodes of the subsort order or overloaded symbols; c = nodes of the two compared sort terms; C = overload closure pairs"
//! counters = []
//! no_counter = "relation queries have no dedicated counter"
//! span = "none"
//!
//! [[cost]]
//! mode = "SortGraph::check_subsort, SortGraph::known_overlap"
//! bound = "O(1) when the supersort (for known_overlap, both sorts) is a node of the closure: array reads and one bit of DenseBelow (known_overlap: an AND of two rows of |S|/64 words); otherwise O(c x log |S|)"
//!
//! [[cost]]
//! mode = "OverloadGraph::is_overloading, OverloadGraph::overloaded_by"
//! bound = "O(log |S|) plus the size of the returned set"
//!
//! [[cost]]
//! mode = "OverloadGraph::common_overloads"
//! bound = "O(|C|)"
//! ```
//!
//! Sort-aware one-way first-order matching by pair decomposition (a Martelli-Montanari work
//! queue without unification: pattern variables bind, subject variables defer), O(p) pair pops per
//! problem for p bounded by |pattern| plus subject-side `And` duplications and one `map_queue`
//! postponement per map pair, each pop O(arity) plus an eager composition of the substitution per
//! binding and the card's structural and instance-normality scan costs;
//! `Counter::MatchingProblems`, `Counter::MatchingPairs`. Subsort membership queries read the
//! closure `definition.rs` builds as bit rows indexed by dense sort ids (`DenseBelow`) when the
//! supersort is a node of it, and otherwise search it, O(log |S|) sort comparisons each linear in
//! the compared sorts; overload membership queries search their closure, with a linear scan of it
//! for `common_overloads`.
//! AC and A collection matching is `collections`, re-exported here so every entry
//! point of `crate::matching` keeps its path.

mod collections;
mod contents;
mod left_side_key;

pub use contents::ContentsClash;
pub use left_side_key::LeftSideKey;

pub use collections::MAX_LIST_PLACEMENTS;
pub(crate) use collections::{
    CollectionMatchHint, CollectionMatches, CollectionSolution, CollectionWays, DecidedSolutions,
    Narrowing, expand_implication_remainders, is_collection_term,
    match_collection_remainders_with_hint, match_collection_ways_in_definition, merge_free_parts,
    solve_collection_pairs_in_definition,
};
#[cfg(test)]
pub(crate) use collections::match_collection_remainders_all_in_definition;
// Named only by `src/tests/matching_oracle.rs`.
#[cfg(test)]
pub(crate) use collections::cancel_common_opaque_chunks;
use collections::{
    CommonKeys, MapRemainder, PairRemainder, PatternMapRemainder, binds_each_key_once,
    element_held_by_no_subject_element, find_common_elements, find_common_keys, is_opaque_concat,
    list_update_cannot_match, match_collection_part, pair_prefix, pair_suffix, prepend,
    set_elements_pairwise_apart, set_side_may_repeat,
};

use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    fmt,
    sync::Arc,
};

use rustc_hash::FxHashMap;

use k_rust_kore::kore::silence::Silence;
use k_rust_kore::measure::{self, Algorithm, Counter};

use crate::{
    definition::BackendDefinition,
    instance_normal::InstanceNormal,
    substitution::{Substitution, substitute},
    term::{
        HeadRole, Items, ListDefinition, MapDefinition, Name, Sort, SortNode, Sorts, Term,
        TermKind, Variable,
        head::{
            ConstructorGround, Fixed, FixedRoot, Head, HeadClash, NormalEvidence, NormalForms,
            Open, PatternReading, ReadingPair, RecordedPatterns, ReleasedRoots, RigidCycle,
            RootComparison, Shape, classify_pattern, classify_value, compare_roots,
            rigid_occurrence,
        },
    },
};

/// What a caller does with a match: apply a rewrite rule (`Rewrite`), apply an equation to the
/// term it is tried on (`Evaluate`), or check that a pattern holds of the instances of a state
/// (`Implies`).
///
/// The mode chooses how a pattern's roots are read (as written, or up to equations), how a
/// conjunction in the subject is taken, which variables the two sides may share, and what the
/// caller does with a pair the matcher leaves open: a rewrite may narrow a subject frame in the
/// collection solver, an equation leaves the pair undecided, and an implication states it as an
/// obligation. It never changes what a subject denotes, so in every mode
/// [`MatchResult::Failed`] states the same thing: no instance of the subject is an instance of
/// the pattern. A closed collection pattern against a subject whose opaque part may hold the
/// pattern's leftover items, or nothing, is left open in every mode ([`ContentsClash`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MatchMode {
    Rewrite,
    Evaluate,
    Implies,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MatchResult {
    Success(Substitution),
    /// No instance of the subject is an instance of the pattern.
    Failed(FailReason),
    Indeterminate {
        substitution: Substitution,
        remainder: Vec<(Term, Term)>,
    },
    /// The matcher could not decide the problem and refuted none of its pairs: a pair asks a
    /// question one-way matching does not answer, and some answer to it may make the pattern
    /// match. Unlike [`MatchResult::Indeterminate`], the problem is not reduced to a remainder
    /// of term pairs, so a caller has nothing to resolve: it reads the match as undecided.
    Undecided(UndecidedReason),
}

impl MatchResult {
    /// The refutation this result states: `Some` exactly for [`MatchResult::Failed`], where no
    /// instance of the subject is an instance of the pattern. A match that succeeded, one left
    /// open, and one the matcher could not decide refute nothing:
    ///
    /// ```
    /// use k_rust_backend::{
    ///     matching::{MatchResult, SortError, UndecidedReason},
    ///     substitution::Substitution,
    /// };
    /// assert!(MatchResult::Success(Substitution::new()).refutation().is_none());
    /// let open = UndecidedReason::Subsorting(SortError::FoundSortVariable("S".into()));
    /// assert!(MatchResult::Undecided(open).refutation().is_none());
    /// ```
    #[must_use]
    pub fn refutation(&self) -> Option<MatchFailed> {
        match self {
            Self::Failed(_) => Some(MatchFailed(())),
            Self::Success(_) | Self::Indeterminate { .. } | Self::Undecided(_) => None,
        }
    }
}

/// A token that the left-hand side of a pattern failed to match a subject: no instance of the
/// subject is an instance of the pattern.
///
/// It is minted only from a failed match, by [`MatchResult::refutation`] or by the collection
/// matcher when the deferred collection pairs of a match have no solution, and by the key of an
/// equation's left-hand side where the roots of the subject's arguments decide the same
/// ([`LeftSideKey::refutes`]). A caller outside this module can name the type but not build a
/// value:
///
/// ```compile_fail
/// use k_rust_backend::matching::{MatchFailed, MatchResult};
/// fn refute(r: &MatchResult) {
///     let _: Option<MatchFailed> = Some(MatchFailed(()));
/// }
/// ```
///
/// ```
/// use k_rust_backend::matching::{MatchFailed, MatchResult};
/// fn refute(r: &MatchResult) {
///     let _: Option<MatchFailed> = r.refutation();
/// }
/// ```
#[derive(Debug)]
pub struct MatchFailed(());

/// Why no instance of a subject is an instance of a pattern.
///
/// A clash of roots carries a [`HeadClash`], and a variable that would be bound to a term built
/// around itself a [`RigidCycle`]. The backend builds both only from roots that are the roots of
/// every value their terms denote, so neither refutation can be stated about two bare terms:
///
/// ```compile_fail
/// use k_rust_backend::{matching::FailReason, term::Term};
/// fn refute(t: Term) -> FailReason {
///     FailReason::DifferentSymbols(t.clone(), t)
/// }
/// ```
///
/// ```
/// use k_rust_backend::{matching::FailReason, term::Term};
/// fn refute(t: Term) -> FailReason {
///     FailReason::DifferentValues(t.clone(), t)
/// }
/// ```
///
/// Nor can two collections be stated to differ in their contents, which a subject's opaque part
/// may complete:
///
/// ```compile_fail
/// use k_rust_backend::{matching::FailReason, term::Term};
/// fn refute(t: Term) -> FailReason {
///     FailReason::DifferentContents(t.clone(), t)
/// }
/// ```
///
/// A question the matcher does not answer is no refutation, so it has no reason here but an
/// [`UndecidedReason`]: neither shared variables nor an undecided subsort question can be
/// stated as a failure.
///
/// ```compile_fail
/// use k_rust_backend::matching::{FailReason, SortError};
/// fn refute(error: SortError) -> FailReason {
///     FailReason::Subsorting(error)
/// }
/// ```
///
/// ```compile_fail
/// use std::collections::BTreeSet;
/// use k_rust_backend::{matching::FailReason, term::Variable};
/// fn refute(shared: BTreeSet<Variable>) -> FailReason {
///     FailReason::SharedVariables(shared)
/// }
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FailReason {
    DifferentValues(Term, Term),
    /// Two roots that no one value has.
    DifferentSymbols(HeadClash),
    /// Two collections whose elements or entries cannot be paired: their contents differ, not
    /// their roots. A [`ContentsClash`] is built only from item counts that exclude each other
    /// on every valuation, never against a subject whose opaque part could complete the match.
    DifferentContents(ContentsClash),
    DifferentSorts(Term, Term),
    /// A variable that would be bound to a term built around it by free constructors and
    /// injections.
    VariableRecursion(RigidCycle),
    VariableConflict(Variable, Term, Term),
    /// A constructor-like map key or set element of the pattern that the subject, whose keys or
    /// elements are all constructor-like and which has no rest, does not contain.
    KeyNotFound(Term),
    /// A map key or a set element that occurs twice, and the collection: `\bottom`.
    DuplicateKeys(Term, Term),
    ArgumentLengthsDiffer(Term, Term),
}

/// Why the matcher could not decide whether some instance of a subject is an instance of a
/// pattern. Each names a question one-way matching does not answer, and some answer to it may
/// make the pattern match, so none is a refutation ([`MatchResult::Undecided`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UndecidedReason {
    /// The pattern and the subject share these variables. Matching binds the pattern's
    /// variables only, so a variable on both sides needs unification; the pattern renamed apart
    /// has the same instances, and may match.
    SharedVariables(BTreeSet<Variable>),
    /// A subsort question the match needs answered depends on a sort variable, or names a sort
    /// the order does not know ([`SortGraph::check_subsort`]).
    Subsorting(SortError),
    /// Two sorts the match needs to be one sort, the sort arguments of two applications of one
    /// symbol, the targets of two injections or the sorts of two domain values, are one sort on
    /// some instances of their sort variables and not on others (`SortRelation::Open`); or
    /// two injections from sorts neither of which is below the other, whose having a common
    /// subsort depends on a sort variable.
    OpenSorts(Term, Term),
    /// The match rests on what a hookless literal denotes (kk:t440-hookless-token-dv), and the
    /// work took no reading of it: it fails only at two literals of different texts (sentence
    /// (a)), or it binds a variable twice to one term holding such a literal (at most one
    /// element), and the scope stopped there or withholds the point (`crate::hookless`).
    HooklessLiteral,
    /// The match fails only at a pair whose separation rests on the reading of this point, and
    /// the work took none: the scope stopped there or withholds the point, or no reading
    /// separates the pair. The pair is two Float values (`head::ReadingPair`: two zero tokens of
    /// one format, or an above-range side), or a free constructor's application against the
    /// normal form of a production kk:t818-kore-anywhere-apart speaks of
    /// (`OpenPoint::KORE_ANYWHERE_APART`, `head::anywhere_production_clash`).
    ReadingPair(crate::open_point::OpenPoint),
    /// The match fails only through the no confusion of a free constructor that
    /// `constructor{}()` alone states, no written sentence (`head::ConstructorGround::AttributeOnly`:
    /// a hand-written text without kompile's no-confusion sentences, or a constructor whose
    /// written one is an erratum), and the work took no reading of kk:t396-ctor-attribute-alone:
    /// the scope stopped there or withholds the point. The same where the match succeeds, or
    /// leaves a remainder, only past a decomposition of a free constructor whose injectivity
    /// rests on such a reading (`head::ConstructorGround::AttributeOnly`, or
    /// `DefaultStatesNothing`, of which the default states no injectivity): the bindings, or the
    /// remainder, are the only ones only by that injectivity.
    ConstructorAttribute,
    /// The match fails only at a free constructor's application against a root no sentence
    /// states apart from it and no reading of kk:t396-ctor-attribute-alone reaches
    /// (`head::ConstructorGround::Unstated`): a domain value or a collection (t396 (13)), an
    /// application of a symbol that does not carry `constructor{}()` (t396 (6)), or a term of
    /// another sort (t396 (6), nothing across sorts). The two may share an element, so the pair
    /// refutes nothing, and nothing is asked. The same where the match succeeds, or leaves a
    /// remainder, only past a decomposition of a free constructor whose injectivity no sentence
    /// and no reading states (a member of an overload family no reading of
    /// kk:t407-overload-uncovered rules, without a written sentence of its injectivity): its
    /// bindings, or its remainder, need not be the only ones.
    UnstatedApartness,
    /// A range map's writing in the pattern against one in the subject (`.RangeMap`, `R r|-> V`
    /// and their concatenation), not the same ground term, whose maps are neither shown one nor
    /// shown different ([`crate::builtin::same_range_map`]): a writing with a variable, or one
    /// not read as a ground range map, or a comparison that rests on an undecided value or
    /// reading. Two writings may denote one map in another order or split, so the pattern may
    /// match where the writings differ as terms.
    RangeMapWriting(Term, Term),
    /// The match needs a fact of a symbol that no sentence of the definition states: the named
    /// silence [`Silence::UNSTATED_SYMBOL_FACT`] ([`MissingFact::silence`]). The theory decides
    /// neither the fact nor its negation, so the match is neither established nor refuted.
    UnstatedFact(MissingFact),
}

/// A fact of a plain symbol ([`crate::term::SymbolAttributes::is_plain`]) that a decision needs
/// and no sentence of the definition states (`k_rust_kore::kore::stated_facts`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MissingFact {
    /// The symbol has at most one value at every argument (form F1 states exactly one). A
    /// variable written twice in a pattern binds one element, so the subject must give one
    /// element at both places: two occurrences of one term `t` give one element only where `t`
    /// denotes at most one, since `f(t, t)` is the union of `f(a, b)` over every `a` and `b` of
    /// `t`, `a` and `b` chosen independently.
    OneValue(Name),
    /// The symbol is injective: equal applications of it have equal arguments, so a match of
    /// `f(X)` against `f(t)` by the instance `X = t` is the only one. No sentence states it of
    /// a non-free symbol: krust reads no injectivity from `injective{}()` (kk:t493's
    /// unique-output states one value per application where the row reaches the attribute, and
    /// it does not reach a function without `anywhere`), and a function's equations do not
    /// state it. A step by such an instance
    /// exists, but a refutation by its conditions and the completeness of its successors need
    /// the fact (`rewrite::step::with_instance_alternative`).
    Injectivity(Name),
    /// The value of an application of `head`, a function or an `anywhere{}()` symbol at which
    /// no equation applies, is not an application of the free constructor `constructor`: no
    /// sentence states it, and `ground` names the entry that governs the head's value there
    /// ([`crate::term::head::UnvaluedHead`], ruling a8 on rigid heads). The absence of an
    /// applicable equation states nothing, and kk:t396 speaks of constructors only, so the
    /// pair is neither refuted nor matched, and no reading is recorded.
    Apartness {
        head: Name,
        ground: crate::term::head::UnvaluedHead,
        constructor: Name,
    },
}

impl MissingFact {
    /// The named silence a step meets where it needs this fact.
    #[must_use]
    pub fn silence(&self) -> Silence {
        match self {
            Self::OneValue(_) | Self::Injectivity(_) | Self::Apartness { .. } => {
                Silence::UNSTATED_SYMBOL_FACT
            }
        }
    }
}

/// The first application in `term`, in pre-order, whose symbol a step may not conclude denotes
/// at most one element wherever its arguments do
/// ([`crate::term::SymbolAttributes::has_one_value`] at [`crate::term::OneValue::AtMost`]): the
/// fact a decision that needs `term` to denote at most one element is missing. That is a plain
/// symbol with no stated bound, and a symbol whose bound rests on `functional{}()` alone where
/// the work takes no reading of it (the accessor records the reading where a run takes it), and
/// a constructor no written sentence states one value of (form F1), whose at most one value is
/// kk:t400-ctor-functional's `one-value` alone where the work takes no reading of it.
///
/// A term whose definedness owes nothing ([`crate::term::TermAttributes::ceil_free`]) has a
/// value at every application, and at most one at each but such a constructor: its value is
/// given in both readings of kk:t400, its count only under `one-value`. So of a ceil-free term
/// only those constructors are asked ([`Term::constructor_resting_on_one_value`]).
fn missing_one_value(term: &Term) -> Option<MissingFact> {
    match missing_one_value_owing(term) {
        Err(fact) => Some(fact),
        Ok(resting) => missing_constructor_one_value(&resting),
    }
}

/// [`missing_one_value`] asking no constructor reading: the fact missing whatever those
/// readings say, else the constructors whose readings the term owes, one per reading, in
/// pre-order. Such a constructor is asked only once every other application is known to have
/// at most one value ([`missing_constructor_one_value`]): a fact missing elsewhere decides the
/// answer whatever its reading says, and that answer relies on no reading, so it records none
/// (ruling a8, which sites ask t400 (3)).
fn missing_one_value_owing(
    term: &Term,
) -> Result<Vec<std::sync::Arc<crate::term::Symbol>>, MissingFact> {
    let ceil_free = term.ceil_free();
    let mut resting: Vec<std::sync::Arc<crate::term::Symbol>> = Vec::new();
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if let TermKind::Application { symbol, .. } = term.kind() {
            if symbol.attributes.one_value_rests_on_constructor_reading() {
                // One symbol per ask: a reading asked alone and the same reading's pair are
                // two asks (`SymbolAttributes::value_count_ask`).
                let ask = symbol.attributes.value_count_ask();
                if !resting
                    .iter()
                    .any(|seen| seen.attributes.value_count_ask() == ask)
                {
                    resting.push(std::sync::Arc::clone(symbol));
                }
            } else if !ceil_free {
                if symbol
                    .attributes
                    .has_one_value(crate::term::OneValue::AtMost)
                {
                    symbol.note_definedness_trusted();
                } else {
                    return Err(MissingFact::OneValue(symbol.name.clone()));
                }
            }
        }
        let children = crate::term::immediate_children(term.kind());
        pending.extend(children.into_iter().rev());
    }
    Ok(resting)
}

/// The first of `resting`, constructors a decision owes the readings of
/// ([`missing_one_value_owing`]), whose reading the work does not take, asking each until one
/// is not taken; asked only where the decision takes the answer that rests on one value.
pub(crate) fn missing_constructor_one_value(
    resting: &[std::sync::Arc<crate::term::Symbol>],
) -> Option<MissingFact> {
    resting
        .iter()
        .find(|symbol| !symbol.attributes.constructor_one_value_read())
        .map(|symbol| MissingFact::OneValue(symbol.name.clone()))
}

/// The fact the instance of `rule` under `substitution`, a match of its left side, needs where
/// it is used in place of the rule's variables and no sentence states
/// ([`missing_one_value`]).
///
/// An element variable `X` matched against a pattern `P` denotes one element of `P`: the
/// instance is the union, over every element `x` of `P`, of the rule's instance at `X = x`
/// (the binding's definedness, that `P` has an element, is the caller's obligation). Writing
/// `P` for `X` gives that union only where `X` occurs once, below symbol applications alone,
/// since an application denotes the union of its values at every element of its arguments.
/// Where `X` occurs twice (`pair(X, X)`), `pair(P, P)` also holds `pair(x, y)` for two elements
/// of `P`; and a predicate is no such union (`\equals(p(P), a)` states every element of `p(P)`
/// is `a`, not some). Both agree with the instance only where `P` denotes at most one element.
/// So a binding used twice outside the left side
/// ([`crate::rule::ComputedRuleAttributes::hookless_repeated`]), or used in a predicate of the
/// rule (a `requires`, an `ensures`, a right-hand side of predicates), needs `P`'s one value; a
/// left side that writes `X` twice is the matcher's ([`Matcher::bind`]). Only those bindings
/// ask for the fact, so a reading is taken only where the instance rests on it.
pub(crate) fn instance_missing_one_value(
    rule: &crate::rule::RewriteRule,
    substitution: &Substitution,
) -> Option<MissingFact> {
    match instance_one_value_owing(rule, substitution) {
        Err(fact) => Some(fact),
        Ok(resting) => missing_constructor_one_value(&resting),
    }
}

/// [`instance_missing_one_value`] asking no constructor reading: the fact some binding misses
/// whatever those readings say, else the constructors every such binding owes, one per
/// reading. A fact missing at one binding decides the answer whatever another binding's
/// constructor reading says, so the readings are asked ([`missing_constructor_one_value`])
/// only once no binding misses one otherwise (ruling a8, which sites ask t400 (3)).
pub(crate) fn instance_one_value_owing(
    rule: &crate::rule::RewriteRule,
    substitution: &Substitution,
) -> Result<Vec<std::sync::Arc<crate::term::Symbol>>, MissingFact> {
    instance_one_value_owing_at(rule, substitution).map(|(resting, _)| resting)
}

/// The variables `rule`'s right side writes more than once in its terms and that no predicate
/// of the rule uses ([`crate::rule::ComputedRuleAttributes::hookless_repeated`] less the
/// variables of its predicates).
///
/// At a rewrite step the instance with `P` written for such an `X` (`pair(P, P)`) holds the
/// instance (`pair(x, x)` at each element `x` of `P`) in every reading of `P`'s count: a step
/// `a => b` states that each element of `a` has a successor among the elements of `b`, which
/// a larger `b` still states. So the step owes nothing on `P`'s count; what rests on it is a
/// claim that each element of the built term is reached, or a count of states, where the run
/// asks it ([`repeated_binding_count`], `rewrite::step::OwedCount`; ruling a8, which sites ask
/// t400: the end, not the step). A predicate's use is no such union (`\equals(p(P), a)`), and
/// an equation's instance is an equality, not a step, so neither is here.
pub(crate) fn repeated_in_right_side_alone(rule: &crate::rule::RewriteRule) -> BTreeSet<Variable> {
    let repeated = &rule.computed_attributes.hookless_repeated;
    if repeated.is_empty() {
        return BTreeSet::new();
    }
    let in_predicates = predicate_variables(rule);
    repeated
        .iter()
        .filter(|variable| !in_predicates.contains(*variable))
        .cloned()
        .collect()
}

/// [`instance_one_value_owing`] at a rewrite step of `rule`: a binding of a variable the right
/// side writes more than once and no predicate uses ([`repeated_in_right_side_alone`]) still
/// misses a fact no constructor reading gives, but owes the step none of its constructors'
/// readings: the run carries them ([`repeated_binding_count`]).
pub(crate) fn step_instance_one_value_owing(
    rule: &crate::rule::RewriteRule,
    substitution: &Substitution,
) -> Result<Vec<std::sync::Arc<crate::term::Symbol>>, MissingFact> {
    instance_one_value_owing_carrying(rule, substitution, &repeated_in_right_side_alone(rule))
        .map(|(resting, _)| resting)
}

/// What a rewrite step of `rule` under `substitution` adds to the count its successor owes
/// through the bindings of the variables its right side writes more than once and no predicate
/// uses ([`repeated_in_right_side_alone`]), asking nothing: the readings of the constructors
/// those bindings hold whose at most one value rests on one
/// (`term::ConstructorCountAsks::of_symbol`). Under `at-least-one` the copies of such a binding
/// may name different elements, so the built term may hold elements no step reaches; the claim
/// that each one is reached rests on the count, asked where the run makes it
/// (`rewrite::step::carry_owed_count`). `None` where nothing is owed.
pub(crate) fn repeated_binding_count(
    rule: &crate::rule::RewriteRule,
    substitution: &Substitution,
) -> Option<crate::term::WrittenSelectedCount> {
    let carried = repeated_in_right_side_alone(rule);
    let mut asks = crate::term::ConstructorCountAsks::default();
    for (variable, value) in substitution.iter() {
        if !carried.contains(variable) || variable.kind != crate::term::VariableKind::Element {
            continue;
        }
        let mut pending = vec![value];
        while let Some(term) = pending.pop() {
            if let TermKind::Application { symbol, .. } = term.kind()
                && symbol.attributes.one_value_rests_on_constructor_reading()
            {
                asks = asks.join(crate::term::ConstructorCountAsks::of_symbol(
                    &symbol.attributes,
                ));
            }
            pending.extend(crate::term::immediate_children(term.kind()));
        }
    }
    asks.owed_count()
}

/// What an instance of an equation owes of the constructor counts its bindings rest on
/// ([`instance_one_value_owing`]), for an attempt that asks them only where its outcome rests on
/// them (`simplify::apply_equation_instance`).
pub(crate) struct OwedCounts {
    /// The constructors whose readings the instance owes, one per reading.
    pub(crate) resting: Vec<std::sync::Arc<crate::term::Symbol>>,
    /// Whether a variable bound to a term owing one of them stands in a position of the
    /// `requires` that is not positive ([`occurs_not_positive`]).
    pub(crate) refutation_rests: bool,
}

impl OwedCounts {
    /// Nothing owed.
    pub(crate) fn none() -> Self {
        Self {
            resting: Vec::new(),
            refutation_rests: false,
        }
    }
}

/// [`OwedCounts`] of the instance of `rule` under `substitution`, or the fact some binding misses
/// whatever a constructor reading says ([`instance_one_value_owing`]).
///
/// The instance at a binding `X ↦ P` is the union over the elements `x` of `P` of the instance
/// at `X = x`: it carries `X ∈ P` beside `X`, membership, not equality, where `P`'s one value is
/// not established. Its `requires` is decided with `P` written in place of `X`, which is that
/// instance where `P` denotes one element. Held, the instance is used, and that rests on `P`'s
/// one value: the counts are asked there. Refuted, the refutation carries to every element of
/// `P` where no such `X` stands in a position that is not positive: an atom at a positive
/// position is false of `P` by the apartness or the emptiness of what it compares, which each
/// element of `P` inherits, so the instance is refuted in every reading of the counts and asks
/// none. An atom at a negative position is false where what it compares is the same pattern,
/// `\equals(P, a)` true at `P = a`, which an element `x` of a `P` of several elements need not
/// be (`\equals(x, a)` states `a` is `x` alone); there the refutation rests on the counts too.
pub(crate) fn instance_counts_owed(
    rule: &crate::rule::RewriteRule,
    substitution: &Substitution,
) -> Result<OwedCounts, MissingFact> {
    let (resting, owing) = instance_one_value_owing_at(rule, substitution)?;
    let refutation_rests = !owing.is_empty()
        && rule
            .requires
            .iter()
            .any(|predicate| occurs_not_positive(predicate, true, &owing));
    Ok(OwedCounts {
        resting,
        refutation_rests,
    })
}

/// Whether one of `variables` occurs in `predicate`, read at a position of polarity `positive`,
/// at a position that is not positive: under a `\not`, in an `\implies`' premise, under an
/// `\iff`, or in a `\floor` or an absence (each the negation of a membership).
fn occurs_not_positive(
    predicate: &crate::rule::Predicate,
    positive: bool,
    variables: &[&Variable],
) -> bool {
    use crate::rule::Predicate;
    let in_term = |term: &Term| {
        variables
            .iter()
            .any(|variable| term.attributes().variables.contains(variable))
    };
    match predicate {
        Predicate::True | Predicate::False => false,
        Predicate::Term(term) | Predicate::Ceil(term) | Predicate::Defined(term) => {
            !positive && in_term(term)
        }
        Predicate::Equals(left, right) | Predicate::In(left, right) => {
            !positive && (in_term(left) || in_term(right))
        }
        Predicate::Floor(term) => in_term(term),
        Predicate::Absent(absence) => in_term(absence.key()) || in_term(absence.rest()),
        Predicate::Not(inner) => occurs_not_positive(inner, !positive, variables),
        Predicate::Exists(_, inner) | Predicate::Forall(_, inner) => {
            occurs_not_positive(inner, positive, variables)
        }
        Predicate::And(inner) | Predicate::Or(inner) => inner
            .iter()
            .any(|predicate| occurs_not_positive(predicate, positive, variables)),
        Predicate::Implies(premise, conclusion) => {
            occurs_not_positive(premise, !positive, variables)
                || occurs_not_positive(conclusion, positive, variables)
        }
        Predicate::Iff(left, right) => [left, right].into_iter().any(|side| {
            occurs_not_positive(side, true, variables)
                || occurs_not_positive(side, false, variables)
        }),
    }
}

/// [`instance_one_value_owing`], with the variables whose bindings owe a reading.
fn instance_one_value_owing_at<'s>(
    rule: &crate::rule::RewriteRule,
    substitution: &'s Substitution,
) -> Result<(Vec<std::sync::Arc<crate::term::Symbol>>, Vec<&'s Variable>), MissingFact> {
    instance_one_value_owing_carrying(rule, substitution, &BTreeSet::new())
}

/// [`instance_one_value_owing_at`], where the bindings of `carried` are checked for a fact no
/// constructor reading gives but owe none of their constructors' readings
/// ([`step_instance_one_value_owing`]).
fn instance_one_value_owing_carrying<'s>(
    rule: &crate::rule::RewriteRule,
    substitution: &'s Substitution,
    carried: &BTreeSet<Variable>,
) -> Result<(Vec<std::sync::Arc<crate::term::Symbol>>, Vec<&'s Variable>), MissingFact> {
    let mut in_predicates = None::<BTreeSet<Variable>>;
    let mut resting: Vec<std::sync::Arc<crate::term::Symbol>> = Vec::new();
    let mut owing = Vec::new();
    for (variable, value) in substitution.iter() {
        if variable.kind != crate::term::VariableKind::Element
            || matches!(value.kind(), TermKind::Variable(_))
            || !(rule
                .computed_attributes
                .hookless_repeated
                .contains(variable)
                || in_predicates
                    .get_or_insert_with(|| predicate_variables(rule))
                    .contains(variable))
        {
            continue;
        }
        let owed = missing_one_value_owing(value)?;
        if carried.contains(variable) {
            continue;
        }
        if !owed.is_empty() {
            owing.push(variable);
        }
        for symbol in owed {
            let ask = symbol.attributes.value_count_ask();
            if !resting
                .iter()
                .any(|seen| seen.attributes.value_count_ask() == ask)
            {
                resting.push(symbol);
            }
        }
    }
    Ok((resting, owing))
}

/// The variables of `rule`'s predicates: its `requires`, its `ensures`, the `ensures` of each
/// right-hand side alternative, and a right-hand side of predicates.
fn predicate_variables(rule: &crate::rule::RewriteRule) -> BTreeSet<Variable> {
    let mut variables = BTreeSet::new();
    let mut visit = |predicate: &crate::rule::Predicate| {
        predicate.visit_terms(&mut |term| {
            variables.extend(term.attributes().variables.iter().cloned());
        });
    };
    rule.requires.iter().for_each(&mut visit);
    rule.ensures.iter().for_each(&mut visit);
    match &rule.rhs {
        crate::rule::RuleRhs::Disjunction(alternatives) => alternatives
            .iter()
            .for_each(|alternative| alternative.ensures.iter().for_each(&mut visit)),
        crate::rule::RuleRhs::Predicates(predicates) => predicates.iter().for_each(&mut visit),
        crate::rule::RuleRhs::Term(_)
        | crate::rule::RuleRhs::Top
        | crate::rule::RuleRhs::Bottom => {}
    }
    variables
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SortError {
    FoundSortVariable(Name),
    FoundUnknownSort(Sort),
}

/// A sort in which no sort variable occurs: a sort of the theory and a node of its order.
/// The derived order is the inner sort's, which `Borrow<Sort>` lookups rely on.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct ClosedSort(Sort);

impl ClosedSort {
    pub(crate) fn new(sort: Sort) -> Result<Self, Sort> {
        if first_sort_variable(&sort).is_some() {
            Err(sort)
        } else {
            Ok(Self(sort))
        }
    }

    pub(crate) fn simple(name: impl Into<Name>) -> Self {
        Self(Sort::simple(name))
    }

    pub(crate) fn sort(&self) -> &Sort {
        &self.0
    }

    pub(crate) fn head(&self) -> &Name {
        let SortNode::Application { name, .. } = self.0.node() else {
            unreachable!("a closed sort has an application root")
        };
        name
    }
}

impl std::borrow::Borrow<Sort> for ClosedSort {
    fn borrow(&self) -> &Sort {
        self.sort()
    }
}

fn first_sort_variable(sort: &Sort) -> Option<&Name> {
    match sort.node() {
        SortNode::Variable(name) => Some(name),
        SortNode::Application { arguments, .. } => arguments.iter().find_map(first_sort_variable),
    }
}

/// Whether two sorts are one sort, on the instances of their sort variables.
///
/// A sort with a sort variable stands for each of its closed instances, as the sort of a
/// sort-parametric axiom does. Two sorts whose spellings differ only where a variable occurs
/// are one sort on the instances that make them so, and only there.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[must_use]
pub(crate) enum SortRelation {
    /// The two sorts are spelled alike: one sort.
    Equal,
    /// No instance of their sort variables makes them one sort: they differ at a position
    /// where no sort variable occurs, a head or a number of arguments.
    Distinct,
    /// A sort variable occurs where they differ, so some instance may make them one sort.
    Open,
}

/// The [`SortRelation`] of two sorts. Two different sort variables, or a variable and another
/// sort, are [`SortRelation::Open`]: an instance may make them one. A variable occurring twice
/// is read as two occurrences, which may make a relation `Open` that no instance makes
/// `Equal`; that is undecided, never wrong.
pub(crate) fn sort_relation(left: &Sort, right: &Sort) -> SortRelation {
    if left == right {
        return SortRelation::Equal;
    }
    match (left.node(), right.node()) {
        (SortNode::Variable(_), _) | (_, SortNode::Variable(_)) => SortRelation::Open,
        (
            SortNode::Application {
                name: left_head,
                arguments: left_arguments,
            },
            SortNode::Application {
                name: right_head,
                arguments: right_arguments,
            },
        ) => {
            if left_head != right_head {
                SortRelation::Distinct
            } else {
                sort_list_relation(left_arguments, right_arguments)
            }
        }
    }
}

/// The [`SortRelation`] of two lists of sorts, position by position: `Distinct` when their
/// lengths differ or some position is, `Open` when some position is and none is `Distinct`.
pub(crate) fn sort_list_relation(left: &[Sort], right: &[Sort]) -> SortRelation {
    if left.len() != right.len() {
        return SortRelation::Distinct;
    }
    let mut relation = SortRelation::Equal;
    for (left, right) in left.iter().zip(right) {
        match sort_relation(left, right) {
            SortRelation::Distinct => return SortRelation::Distinct,
            SortRelation::Open => relation = SortRelation::Open,
            SortRelation::Equal => {}
        }
    }
    relation
}

/// Where two different sorts stand in the subsort order, on every instance of their sort
/// variables, as far as the order decides it ([`SortGraph::order`]).
#[derive(Clone, Debug, Eq, PartialEq)]
#[must_use]
pub(crate) enum SortOrder {
    /// The left sort is below the right one.
    Below,
    /// The right sort is below the left one.
    Above,
    /// Neither sort is below the other, on any instance of their sort variables.
    Incomparable,
    /// The order does not decide it: the answer depends on a sort variable, or a sort is not
    /// declared.
    Undecided(SortError),
}

/// The reflexive-transitive closure of declared pairs over whole closed sorts.
/// Closed-sort membership is answered only from that closure: a declared instance is below
/// its supersort regardless of arity, other instances gain no edge, and constructors gain no
/// covariance from their arguments. The head relation is only the closure's projection: it
/// over-approximates whether some instance of one head may be below another.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SortGraph {
    /// Every node and the nodes below it, itself included: the closure of the subsort axioms.
    below: BTreeMap<ClosedSort, BTreeSet<ClosedSort>>,
    /// The declared sort constructors; a closed sort of one that is no node is below only itself.
    constructors: BTreeSet<Name>,
    /// Head projection of `below` (I2), reflexive on every constructor.
    heads_below: BTreeMap<Name, BTreeSet<Name>>,
    /// `below` as bit rows over dense indices, rebuilt whenever `below` changes.
    dense: DenseBelow,
    /// The builtin-named sorts (`SortInt`, `SortBool`, `SortString`, `SortBytes`, `SortFloat`)
    /// the definition gives their builtins' kinds by their hooks, each with that kind
    /// (`BackendDefinition::reads_as`); empty for a graph built without a definition, which
    /// hooks nothing.
    builtin_readings: Vec<(Sort, crate::term::DomainKind)>,
    /// The pairs `(C, Y)` of a cell collection's instance sort and its sort, at which the
    /// registry row `cell-below-its-collection` (decided `one-cell-collection`) makes `inj{C, Y}(c)`
    /// the collection of the one instance `c` ([`SortGraph::meets_cell_collection`]).
    cell_collections: BTreeSet<(Sort, Sort)>,
    /// Whether the definition declares more than one symbol with `sortInjection{}()`
    /// ([`SortGraph::several_sort_injections`]).
    several_sort_injections: bool,
}

/// The closure `below` of a [`SortGraph`] as one bit row per node over dense indices of the
/// sorts it names, so that "is `sub` in the down-set of `sup`" is one bit read instead of two
/// ordered-tree searches. A function of `below` alone, so it takes no part in equality.
#[derive(Clone, Default)]
struct DenseBelow {
    /// For a sort's [`Sort::id`], its index among the sorts `below` names, or [`DenseBelow::NONE`].
    index: Vec<u32>,
    /// For an index, the row of its down-set when that sort is a node of `below`, or `NONE`.
    row: Vec<u32>,
    /// The `u64` words of one row.
    words: usize,
    bits: Vec<u64>,
}

impl DenseBelow {
    const NONE: u32 = u32::MAX;

    fn of(below: &BTreeMap<ClosedSort, BTreeSet<ClosedSort>>) -> Self {
        let mut index = Vec::new();
        let mut count = 0_u32;
        let mut assign = |sort: &Sort| {
            let id = sort.id() as usize;
            if index.len() <= id {
                index.resize(id + 1, Self::NONE);
            }
            if index[id] == Self::NONE {
                index[id] = count;
                count += 1;
            }
        };
        for (sup, subs) in below {
            assign(sup.sort());
            subs.iter().for_each(|sub| assign(sub.sort()));
        }
        let words = (count as usize).div_ceil(64);
        let mut row = vec![Self::NONE; count as usize];
        let mut bits = vec![0_u64; below.len() * words];
        for (position, (sup, subs)) in below.iter().enumerate() {
            row[index[sup.sort().id() as usize] as usize] =
                u32::try_from(position).expect("fewer than u32::MAX sorts");
            for sub in subs {
                let bit = index[sub.sort().id() as usize] as usize;
                bits[position * words + bit / 64] |= 1 << (bit % 64);
            }
        }
        Self {
            index,
            row,
            words,
            bits,
        }
    }

    /// The dense index of `sort`, when `below` names it.
    #[inline]
    fn index(&self, sort: &Sort) -> Option<usize> {
        match self.index.get(sort.id() as usize) {
            Some(&index) if index != Self::NONE => Some(index as usize),
            _ => None,
        }
    }

    /// The down-set row of `sort`: `Some` exactly when `below` has `sort` as a node.
    #[inline]
    fn row(&self, sort: &Sort) -> Option<&[u64]> {
        let row = self.row[self.index(sort)?];
        (row != Self::NONE).then(|| {
            let start = row as usize * self.words;
            &self.bits[start..start + self.words]
        })
    }

    /// Whether `sort` is in the down-set `row`: the down-set's `contains`.
    #[inline]
    fn holds(&self, row: &[u64], sort: &Sort) -> bool {
        self.index(sort)
            .is_some_and(|bit| row[bit / 64] >> (bit % 64) & 1 == 1)
    }
}

impl PartialEq for DenseBelow {
    /// Always equal: the table is a function of the `below` its graph compares.
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for DenseBelow {}

impl fmt::Debug for DenseBelow {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("DenseBelow")
    }
}

impl SortGraph {
    /// Derives `heads_below` from the closure: for each node, the heads of its set plus its own
    /// head; each declared constructor maps at least to itself.
    pub(crate) fn from_closure(
        constructors: impl IntoIterator<Item = Name>,
        below: BTreeMap<ClosedSort, BTreeSet<ClosedSort>>,
    ) -> Self {
        let constructors = constructors.into_iter().collect::<BTreeSet<_>>();
        let mut heads_below = constructors
            .iter()
            .map(|name| (name.clone(), BTreeSet::from([name.clone()])))
            .collect::<BTreeMap<_, _>>();
        for (sup, subs) in &below {
            let heads = heads_below.entry(sup.head().clone()).or_default();
            heads.insert(sup.head().clone());
            heads.extend(subs.iter().map(|sub| sub.head().clone()));
        }
        let dense = DenseBelow::of(&below);
        Self {
            below,
            constructors,
            heads_below,
            dense,
            builtin_readings: Vec::new(),
            cell_collections: BTreeSet::new(),
            several_sort_injections: false,
        }
    }

    /// Records that the graph's definition declares more than one symbol with
    /// `sortInjection{}()` ([`Self::several_sort_injections`]).
    pub(crate) fn mark_several_sort_injections(&mut self) {
        self.several_sort_injections = true;
    }

    /// Whether the graph's definition declares more than one symbol with `sortInjection{}()`.
    /// Then which of them K's account of subsorts is about, the injection whose image of an Int
    /// is that Int as a `KItem` for the hooks that read one, is unstated
    /// (kk:t841-several-sort-injections [ruling] (4)): the attribute states no sentence of its
    /// own, and no sentence says which. It has no reading ([ruling.kore] (2)), so a hook that
    /// would read a builtin value through an injection reads none there and leaves the
    /// application unevaluated; a sentence written with `inj` still states its fact of `inj`'s
    /// terms ([ruling] (2), (5)).
    pub(crate) fn several_sort_injections(&self) -> bool {
        self.several_sort_injections
    }

    /// This graph, with `readings` the builtin-named sorts its definition hooks
    /// ([`Self::reads_as`]).
    pub(crate) fn with_builtin_readings(
        mut self,
        readings: impl IntoIterator<Item = (Sort, crate::term::DomainKind)>,
    ) -> Self {
        self.builtin_readings = readings.into_iter().collect();
        self
    }

    /// `BackendDefinition::reads_as` of the graph's definition: whether `sort` is the builtin
    /// domain `kind` under the builtin's own name, declared with its hook
    /// (kk:t405-hook-attribute D). A sort hooked with the domain under another name is declined
    /// here, though the hook evaluators read it (`BackendDefinition::has_domain`): the callers
    /// compare with values built at the builtin's name.
    pub(crate) fn reads_as(&self, sort: &Sort, kind: crate::term::DomainKind) -> bool {
        self.builtin_readings
            .iter()
            .any(|(read, read_kind)| read == sort && *read_kind == kind)
    }

    /// Records that `collection` is the sort of a cell collection whose instance sort is
    /// `instance` ([`SortGraph::meets_cell_collection`]).
    pub(crate) fn mark_cell_collection(&mut self, instance: Sort, collection: Sort) {
        self.cell_collections.insert((instance, collection));
    }

    /// Whether two injections into one sort, from `left` and from `right`, are compared where
    /// the registry row `cell-below-its-collection` equates what the sort order alone would
    /// split or separate: one source is a cell collection's instance sort `C`, and the other is
    /// the collection's sort `Y` or a sort that shares a value with it. There `inj{C, T}(c)` is
    /// `inj{Y, T}` of the one-instance collection of `c`, which only the definition builds
    /// (`BackendDefinition::canonical_injection`); an injection that keeps its source `C` is one
    /// whose collection the definition does not build, and the order cannot tell whether it is
    /// the other operand.
    pub(crate) fn meets_cell_collection(&self, left: &Sort, right: &Sort) -> bool {
        let meets = |instance: &Sort, other: &Sort| {
            self.cell_collections.iter().any(|(cell, collection)| {
                cell == instance
                    && (collection == other || self.known_overlap(collection, other) != Some(false))
            })
        };
        !self.cell_collections.is_empty() && (meets(left, right) || meets(right, left))
    }

    /// Whether `sort` is a cell collection's instance sort, whose injection into the collection's
    /// sort is the one-instance collection (registry row `cell-below-its-collection`).
    pub(crate) fn is_cell_collection_instance(&self, sort: &Sort) -> bool {
        self.cell_collections.iter().any(|(cell, _)| cell == sort)
    }

    pub fn insert(&mut self, supersort: impl Into<Name>, subsorts: impl IntoIterator<Item = Name>) {
        let supersort = supersort.into();
        let mut heads = subsorts.into_iter().collect::<BTreeSet<_>>();
        heads.insert(supersort.clone());
        let below = heads.iter().cloned().map(ClosedSort::simple).collect();
        self.below
            .insert(ClosedSort::simple(supersort.clone()), below);
        self.heads_below.insert(supersort.clone(), heads);
        self.constructors.insert(supersort);
        self.dense = DenseBelow::of(&self.below);
    }

    pub fn check_subsort(&self, sub: &Sort, sup: &Sort) -> Result<bool, SortError> {
        // Reflexivity holds even before resolving a sort; distinct root variables are open.
        if sub == sup {
            return Ok(true);
        }
        let SortNode::Application { name: sub_head, .. } = sub.node() else {
            let SortNode::Variable(name) = sub.node() else {
                unreachable!()
            };
            return Err(SortError::FoundSortVariable(name.clone()));
        };
        let SortNode::Application { name: sup_head, .. } = sup.node() else {
            let SortNode::Variable(name) = sup.node() else {
                unreachable!()
            };
            return Err(SortError::FoundSortVariable(name.clone()));
        };
        // A node's down-set states every declared path to that whole sort, without covariance.
        // A closed sub absent from that complete set has no path to sup, so the answer is false.
        if let Some(row) = self.dense.row(sup) {
            if self.dense.holds(row, sub) {
                return Ok(true);
            }
            if !sub.has_variable() {
                return Ok(false);
            }
        }
        // A closed instance absent from the axioms is below only itself; its head must be known.
        // The declared-sort check keeps an undeclared head an error.
        if !self.constructors.contains(sup_head) && !self.heads_below.contains_key(sup_head) {
            return Err(SortError::FoundUnknownSort(*sup));
        }
        let variable = first_sort_variable(sub).or_else(|| first_sort_variable(sup));
        let Some(variable) = variable else {
            return Ok(false);
        };
        // Open sorts stand for all instances. Only absence in the head projection refutes all.
        if sub_head != sup_head
            && !self
                .heads_below
                .get(sup_head)
                .is_some_and(|heads| heads.contains(sub_head))
        {
            return Ok(false);
        }
        Err(SortError::FoundSortVariable(variable.clone()))
    }

    /// The [`SortOrder`] of two sorts: [`SortGraph::check_subsort`] asked both ways, so that an
    /// answer that depends on a sort variable is never read as "not below".
    pub(crate) fn order(&self, left: &Sort, right: &Sort) -> SortOrder {
        let below = self.check_subsort(left, right);
        if below == Ok(true) {
            return SortOrder::Below;
        }
        match (below, self.check_subsort(right, left)) {
            (_, Ok(true)) => SortOrder::Above,
            (Ok(false), Ok(false)) => SortOrder::Incomparable,
            (Err(error), _) | (_, Err(error)) => SortOrder::Undecided(error),
            (Ok(true), _) => unreachable!("a sort below the other returned first"),
        }
    }

    fn overlap(&self, left: &Sort, right: &Sort) -> bool {
        self.known_overlap(left, right).unwrap_or(true)
    }

    /// Whether two closed sorts with known heads have a common subsort in the exact order.
    /// A closed sort absent from the axioms has the singleton down-set containing itself.
    pub(crate) fn known_overlap(&self, left: &Sort, right: &Sort) -> Option<bool> {
        // Two nodes of `below` are closed and have known heads (every node's head is a key of
        // `heads_below`), so the checks below pass and the answer is their rows' intersection.
        if let (Some(a), Some(b)) = (self.dense.row(left), self.dense.row(right)) {
            return Some(a.iter().zip(b).any(|(a, b)| a & b != 0));
        }
        let (
            SortNode::Application {
                name: left_head, ..
            },
            SortNode::Application {
                name: right_head, ..
            },
        ) = (left.node(), right.node())
        else {
            return None;
        };
        if first_sort_variable(left).is_some()
            || first_sort_variable(right).is_some()
            || (!self.constructors.contains(left_head) && !self.heads_below.contains_key(left_head))
            || (!self.constructors.contains(right_head)
                && !self.heads_below.contains_key(right_head))
        {
            return None;
        }
        Some(match (self.dense.row(left), self.dense.row(right)) {
            (Some(a), Some(b)) => a.iter().zip(b).any(|(a, b)| a & b != 0),
            (Some(a), None) => self.dense.holds(a, right),
            (None, Some(b)) => self.dense.holds(b, left),
            (None, None) => left == right,
        })
    }

    pub(crate) fn closures(&self) -> impl Iterator<Item = (&ClosedSort, &BTreeSet<ClosedSort>)> {
        self.below.iter()
    }

    /// The maximal sorts below both `left` and `right` in the exact order: every common subsort
    /// is below one of them, and none of them is strictly below another. `None` when either
    /// sort has a sort variable or an unknown head, so that the order does not decide the
    /// question; an empty list when the two sorts have no common subsort. A closed sort absent
    /// from the axioms has the singleton down-set containing itself.
    pub(crate) fn maximal_common_subsorts(&self, left: &Sort, right: &Sort) -> Option<Vec<Sort>> {
        self.known_overlap(left, right)?;
        let down = |sort: &Sort| -> BTreeSet<Sort> {
            match self.below.get(sort) {
                Some(below) => below.iter().map(|sort| *sort.sort()).collect(),
                None => BTreeSet::from([*sort]),
            }
        };
        let (left_down, right_down) = (down(left), down(right));
        let common = left_down
            .intersection(&right_down)
            .cloned()
            .collect::<Vec<_>>();
        Some(
            common
                .iter()
                .filter(|candidate| {
                    !common.iter().any(|other| {
                        other != *candidate && self.check_subsort(candidate, other) == Ok(true)
                    })
                })
                .cloned()
                .collect(),
        )
    }

    /// An over-approximation over heads; must never answer a question about one closed sort.
    pub(crate) fn heads_possibly_below(&self, head: &str) -> Option<&BTreeSet<Name>> {
        self.heads_below.get(head)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum InjectionEquality {
    Direct(Term, Term),
    Split(Term, Term),
    Distinct,
    Unknown,
    /// The two injections meet at a cell collection ([`SortGraph::meets_cell_collection`]):
    /// neither split nor separated by the order, and not to be compared through their operands
    /// either, since an operand of the instance sort and one of the collection's sort may be one
    /// value under the registry row `cell-below-its-collection`. Every caller leaves the pair
    /// undecided.
    Withheld,
}

pub(crate) fn match_injection_equality(
    sorts: Option<&SortGraph>,
    left: &Term,
    right: &Term,
) -> Option<InjectionEquality> {
    let (
        TermKind::Injection {
            source: left_source,
            target: left_target,
            term: left,
        },
        TermKind::Injection {
            source: right_source,
            target: right_target,
            term: right,
        },
    ) = (left.kind(), right.kind())
    else {
        return None;
    };
    match sort_relation(left_target, right_target) {
        SortRelation::Equal => {}
        SortRelation::Distinct => return Some(InjectionEquality::Distinct),
        SortRelation::Open => return Some(InjectionEquality::Unknown),
    }
    if left_source == right_source {
        return Some(InjectionEquality::Direct(left.clone(), right.clone()));
    }
    // Without the subsort order nothing is known of the two sources: a constructor-like operand
    // of one source may be the injection of the other operand when one source is below the
    // other, so neither a split nor a separation is established.
    let Some(sorts) = sorts else {
        return Some(InjectionEquality::Unknown);
    };
    if sorts.meets_cell_collection(left_source, right_source) {
        return Some(InjectionEquality::Withheld);
    }
    match sorts.order(left_source, right_source) {
        // `inj{A,C}(a) = inj{B,C}(inj{A,B}(a))` for `A < B`, and `inj{B,C}` is injective.
        SortOrder::Below => Some(InjectionEquality::Split(
            Term::injection(*left_source, *right_source, left.clone()),
            right.clone(),
        )),
        SortOrder::Above => Some(InjectionEquality::Split(
            left.clone(),
            Term::injection(*right_source, *left_source, right.clone()),
        )),
        // Where the text declares several `sortInjection{}()` symbols, which of them the
        // conventions of kk:t399-inj-coherence-convention and kk:t401-inj-ctor-distinct are
        // about is unstated, with no reading (kk:t841-several-sort-injections [ruling] (4);
        // t399 [ruling.kore] (4) leaves such a text unruled): no sentence parts the two images,
        // nor makes a common value the injection of a common subsort's value.
        SortOrder::Incomparable if sorts.several_sort_injections() => {
            Some(InjectionEquality::Unknown)
        }
        // Neither source is below the other: a common value is the injection of a value of a
        // common subsort, which a constructor-like operand, built by a constructor of its own
        // sort, is not; and without a common subsort there is no common value.
        SortOrder::Incomparable => Some(
            if has_constructor_like_top(left)
                || has_constructor_like_top(right)
                || sorts.known_overlap(left_source, right_source) == Some(false)
            {
                InjectionEquality::Distinct
            } else {
                InjectionEquality::Unknown
            },
        ),
        // Whether one source is below the other depends on a sort variable, or on a sort the
        // order does not know.
        SortOrder::Undecided(_) => Some(InjectionEquality::Unknown),
    }
}

/// Whether `term`'s root is built by a constructor of its own sort, so that its value, where it
/// has one, is no injection from another sort. Read as the shape: a common value of two
/// injections from incomparable sources is a value of a common subsort, which a term written
/// at its own sort's constructor does not denote whether or not it is defined or has one
/// value, so the answer rests on no claim of the term's value.
fn has_constructor_like_top(term: &Term) -> bool {
    term.attributes().constructor_shape()
        || term.shape() == Shape::Application(HeadRole::FreeConstructor)
        || matches!(
            term.kind(),
            TermKind::Injection { .. }
                | TermKind::Map { .. }
                | TermKind::List { .. }
                | TermKind::Set { .. }
        )
}

/// Match `pattern` against `subject` without a definition. With no equations to consult, an
/// `anywhere` application of the subject is never taken as a normal form (see
/// [`match_terms_in_definition`]).
pub fn match_terms(
    mode: MatchMode,
    sorts: &SortGraph,
    pattern: &Term,
    subject: &Term,
) -> MatchResult {
    match_terms_with_context(
        mode,
        sorts,
        None,
        pattern,
        subject,
        mode == MatchMode::Evaluate,
    )
}

/// Match `pattern` against `subject`: `Failed` means that no instance of `subject` is an
/// instance of `pattern`, `Success` that `subject` is the given instance of `pattern`.
///
/// In `Evaluate` mode `pattern` is the left-hand side of an equation and `subject` the term the
/// equation is tried on. The equation rewrites the application `subject` itself, so its root is
/// compared by its head and arguments as it stands; only the subterms below it are compared as
/// the values they denote.
///
/// An application of an `anywhere` production that is not a declared function denotes the
/// value of its normal form under the equations, and distinct normal forms are distinct values.
/// Such a subject application (other than the `Evaluate` root) is compared by its head and
/// arguments, and refuted against a different head, only when it is instance-normal
/// (`BackendDefinition::instance_normal`): an equation may rewrite some instance of any other
/// one to a term with other arguments or another head (`wrap(s(z)) = wrap(z)` for `wrap(s(X))`
/// at `X = z`). Such a pair is left in the remainder. The pattern side keeps its reading: the
/// left-hand side of a rule or equation is matched as written.
pub fn match_terms_in_definition(
    mode: MatchMode,
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
) -> MatchResult {
    match_terms_with_context(
        mode,
        definition.sort_graph(),
        Some(definition),
        pattern,
        subject,
        mode == MatchMode::Evaluate,
    )
}

/// [`match_terms_in_definition`] in `Evaluate` mode for an equation's left-hand side `pattern`,
/// whose map frames in `unread_frames` nothing else in the equation reads
/// (`rule::unread_map_frames`). Such a frame is left unbound where the subject map is
/// `ceil_free` and the pattern's keys are all found in it, instead of being bound to a copy of
/// the subject's other entries ([`Matcher::match_maps`]).
///
/// Also returns the [`Bindings`] of a successful match.
pub(crate) fn match_equation_in_definition(
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
    unread_frames: &BTreeSet<Variable>,
) -> (MatchResult, Bindings) {
    match_terms_reporting_bindings(
        MatchMode::Evaluate,
        definition.sort_graph(),
        Some(definition),
        pattern,
        subject,
        true,
        unread_frames,
        Scopes::Apart,
        Instances::Taken,
    )
}

/// [`match_terms_in_definition`] in `Rewrite` mode for a rewrite rule's left-hand side `pattern`
/// whose variables are apart from `subject`'s, as `rule::rename_apart` leaves a rule it is
/// given with the subject's variables (renamed, or found apart already): the match does not
/// look for shared variables again.
pub(crate) fn match_rule_in_definition(
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
) -> MatchResult {
    match_terms_with_context_and_frames(
        MatchMode::Rewrite,
        definition.sort_graph(),
        Some(definition),
        pattern,
        subject,
        false,
        &NO_FRAMES,
        Scopes::Apart,
    )
}

pub(crate) fn match_term_pairs_in_definition(
    mode: MatchMode,
    definition: &BackendDefinition,
    pairs: impl IntoIterator<Item = (Term, Term)>,
) -> MatchResult {
    let _span = measure::algorithm_span(Algorithm::BackendMatchingSyntactic);
    measure::bump(Counter::MatchingProblems);
    let pairs = pairs
        .into_iter()
        .filter(|(pattern, subject)| pattern != subject)
        .collect::<Vec<_>>();
    if pairs.is_empty() {
        return MatchResult::Success(Substitution::new());
    }
    // A variable is on both sides when some pattern's variable set meets some subject's: each
    // pair of sets is tested by looking the smaller one's variables up in the larger, so a
    // subject that holds a large configuration's variables is not copied. The pairs are few
    // (a predicate's terms), and the shared variables themselves are gathered only to report
    // them.
    if mode != MatchMode::Implies
        && pairs.iter().any(|(pattern, _)| {
            pairs.iter().any(|(_, subject)| {
                !pattern
                    .attributes()
                    .variables
                    .is_disjoint(&subject.attributes().variables)
            })
        })
    {
        return match mode {
            // Matching binds pattern variables only; a variable on both sides needs
            // unification. The pairs themselves are the remainder, so that the caller can
            // unify them or solve them as collections.
            MatchMode::Rewrite => MatchResult::Indeterminate {
                substitution: Substitution::new(),
                remainder: pairs,
            },
            MatchMode::Evaluate => {
                let shared_variables = pairs
                    .iter()
                    .flat_map(|(pattern, _)| {
                        pairs.iter().flat_map(move |(_, subject)| {
                            pattern
                                .attributes()
                                .variables
                                .intersection(&subject.attributes().variables)
                        })
                    })
                    .collect::<BTreeSet<_>>();
                MatchResult::Undecided(UndecidedReason::SharedVariables(shared_variables))
            }
            MatchMode::Implies => unreachable!(),
        };
    }

    let matcher = Matcher::new(
        mode,
        definition.sort_graph(),
        Some(definition),
        pairs.iter().cloned(),
    );
    matcher.finish(|| pairs)
}

/// Match an equation's left-hand side `pattern` against `subject` in `Evaluate` mode, as the
/// critical-pair join of the load-time check does (`confluence::join`): the root of `subject` is
/// the term the equation is tried on, and an equation-head application below it is read as a
/// value only with the evidence `settled` gives, never with the simplifier's certificate or the
/// instance-normal scan, which are the claims the check decides.
pub(crate) fn match_with_settled_evidence(
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
    settled: &SettledEvidence<'_>,
) -> MatchResult {
    let _span = measure::algorithm_span(Algorithm::BackendMatchingSyntactic);
    measure::bump(Counter::MatchingProblems);
    if pattern == subject {
        return MatchResult::Success(Substitution::new());
    }
    if !pattern
        .attributes()
        .variables
        .is_disjoint(&subject.attributes().variables)
    {
        let shared = pattern
            .attributes()
            .variables
            .intersection(&subject.attributes().variables);
        return MatchResult::Undecided(UndecidedReason::SharedVariables(shared));
    }
    let mut matcher = Matcher::new(
        MatchMode::Evaluate,
        definition.sort_graph(),
        Some(definition),
        [(pattern.clone(), subject.clone())],
    );
    matcher.normal_forms.settled = Some(settled);
    matcher.normal_forms.given.equation_root(subject.clone());
    matcher.finish(|| vec![(pattern.clone(), subject.clone())])
}

/// `equation_root`: `subject` is the term an equation with left-hand side `pattern` is tried on,
/// so its own head is taken as it stands (see [`match_terms_in_definition`]).
fn match_terms_with_context(
    mode: MatchMode,
    sorts: &SortGraph,
    definition: Option<&BackendDefinition>,
    pattern: &Term,
    subject: &Term,
    equation_root: bool,
) -> MatchResult {
    match_terms_reporting_bindings(
        mode,
        sorts,
        definition,
        pattern,
        subject,
        equation_root,
        &NO_FRAMES,
        Scopes::Unknown,
        Instances::Withheld,
    )
    .0
}

/// Whether the `Implies` match of `pattern` against `subject` is refuted: no instance of the
/// pattern is the subject. For a caller that reads nothing else of the match (a collection probe
/// of whether a pattern item may be a subject item), so the free constructors' injectivity a
/// success or a remainder rests on, which only parts those from an undecided match, is not asked
/// ([`Matcher::refutation_only`]); a reading a refutation rests on still is.
pub(crate) fn refuted_in_every_instance(
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
) -> bool {
    let _span = measure::algorithm_span(Algorithm::BackendMatchingSyntactic);
    measure::bump(Counter::MatchingProblems);
    if pattern == subject {
        return false;
    }
    let mut matcher = Matcher::new(
        MatchMode::Implies,
        definition.sort_graph(),
        Some(definition),
        [(pattern.clone(), subject.clone())],
    );
    matcher.refutation_only = true;
    matches!(
        matcher.finish(|| vec![(pattern.clone(), subject.clone())]),
        MatchResult::Failed(_)
    )
}

/// [`match_terms_with_context`], taking a match by one instance at a non-free head
/// ([`Matcher::instance_application`]) where `instances` allows it, with the [`Bindings`] of a
/// successful match and the instance it was found by (`None` where its bindings are forced, and
/// for every `Sufficient` match of an equation's algebraic decomposition, which no instance pair
/// gives). The collection solver is the one caller: each of its solutions carries both
/// (`collections::CollectionSolution`), so an equation's instances and a rule's or a claim's
/// collection solutions (`rewrite::apply`, `rewrite::recover`, `proof::apply_claim`) read them,
/// as a rule's initial match does (`match_rule_reporting_instance`), each by
/// [`TakenInstance::read_head`]. The solver withholds the instance where its narrowing may
/// answer the pair exactly, and takes it only where no exact answer is found
/// (`collections::solve_term_pair_as_bound`).
fn match_terms_with_context_reporting_bindings(
    mode: MatchMode,
    sorts: &SortGraph,
    definition: Option<&BackendDefinition>,
    pattern: &Term,
    subject: &Term,
    equation_root: bool,
    instances: Instances,
) -> (MatchResult, Bindings, Unforced) {
    match_terms_reporting_instance(
        mode,
        sorts,
        definition,
        pattern,
        subject,
        equation_root,
        &NO_FRAMES,
        Scopes::Unknown,
        instances,
    )
}

/// Whether a match may succeed by one instance of a pair of applications of one non-free
/// symbol, its bindings sufficient and not forced ([`Matcher::instance_application`]). Only a
/// caller that reads the [`Bindings`] it is given, and the instance's head where it has to name
/// the missing fact, takes such an instance; one that reads a [`MatchResult::Success`] alone as
/// forced withholds it, and sees the pair open. A caller that may answer the open pair exactly
/// (the collection solver's narrowing, which keeps it as a condition equivalent to the pair and
/// so decomposes nothing) withholds the instance first, since its bindings only suffice, and
/// takes it only where no exact answer is found.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Instances {
    Taken,
    Withheld,
}

/// How a nested match compares an overload lift's pair ([`Matcher::compare_lifted`]).
enum LiftedComparison {
    /// Refuted outside a tentative decomposition, with the steps of the decompositions of ruled
    /// overload productions the refutation rests on and that asked nothing in the nested run
    /// ([`Matcher::overloaded_decomposition`], asked only where a match concludes, which the
    /// nested run does not).
    Refuted(FailReason, Option<crate::open_point::OverloadSteps>),
    /// Nothing refuted, some pair left deferred or undecided.
    Undecided,
    /// Matched, or refuted only past a tentative decomposition.
    Other,
}

/// How the written route through two overload lifts decides their pair
/// ([`Matcher::written_lifts_apart`]), ordered from most apart to least, so that the lifts are
/// as apart as their most apart argument pair.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum WrittenLifts {
    /// Apart in every reading, through written sentences, settled conventions, and what every
    /// reading of kk:t396-ctor-attribute-alone states.
    Apart,
    /// Apart only under kk:t396's `constructors-unless-equated`, which the refutation rests on.
    ByConstructorReading,
    /// The route decides nothing.
    Open,
}

/// How the bindings of a successful match relate to its subject.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum Bindings {
    /// Each binding is forced: the pattern is an instance of the subject only under these
    /// bindings, as the matcher reads both sides (a failed match refutes the pattern under the
    /// same reading).
    Forced,
    /// Some binding comes from decomposing an application of a function that an algebraic axiom
    /// lets equal an application with other arguments: the bindings make the pattern equal the
    /// subject, but another assignment may as well ([`Matcher::tentative_arguments`]). So nothing
    /// that fails under them is refuted: neither a later pair of the collection solver nor an
    /// equation's `requires`.
    Sufficient,
}

/// What the caller knows of the variables of a pattern and its subject.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Scopes {
    /// The pattern's variables are apart from the subject's: the pattern is a rule's or an
    /// equation's left-hand side that `rule::rename_apart` returned (or found apart) for this
    /// subject.
    Apart,
    /// Nothing is known; the two sides may share a variable.
    Unknown,
}

#[allow(clippy::too_many_arguments)]
fn match_terms_with_context_and_frames(
    mode: MatchMode,
    sorts: &SortGraph,
    definition: Option<&BackendDefinition>,
    pattern: &Term,
    subject: &Term,
    equation_root: bool,
    unread_frames: &BTreeSet<Variable>,
    scopes: Scopes,
) -> MatchResult {
    match_terms_reporting_bindings(
        mode,
        sorts,
        definition,
        pattern,
        subject,
        equation_root,
        unread_frames,
        scopes,
        Instances::Withheld,
    )
    .0
}

/// [`match_terms_with_context_and_frames`], with the [`Bindings`] of a successful match.
#[allow(clippy::too_many_arguments)]
fn match_terms_reporting_bindings(
    mode: MatchMode,
    sorts: &SortGraph,
    definition: Option<&BackendDefinition>,
    pattern: &Term,
    subject: &Term,
    equation_root: bool,
    unread_frames: &BTreeSet<Variable>,
    scopes: Scopes,
    instances: Instances,
) -> (MatchResult, Bindings) {
    let (result, bindings, _) = match_terms_reporting_instance(
        mode,
        sorts,
        definition,
        pattern,
        subject,
        equation_root,
        unread_frames,
        scopes,
        instances,
    );
    (result, bindings)
}

/// [`match_rule_in_definition`], taking a match by one instance at a non-free head
/// ([`Matcher::instance_application`]), and returning that head, the symbol whose injectivity
/// would make the instance's bindings the only ones (`None` for a match whose bindings are
/// forced). A rule step by such a match exists, but another instance of the left-hand side may
/// match the same subject, so the attempt withholds every claim that rests on the bindings being
/// forced: a refutation by its conditions (`rewrite::apply`) and the completeness of its
/// successors (`rewrite::step::with_instance_alternative`).
///
/// Another instance differs from this one only in the variables it may bind otherwise
/// ([`TakenInstance::open`]); every other binding is forced. Where the rule reads none of them
/// (each is among `unread`, the rule's `ComputedRuleAttributes::unread_variables`: its value
/// reaches no `requires`, `ensures` or right-hand side), every instance gives the same
/// conditions and the same successor, so this instance decides the attempt as a forced match
/// does: the head is `None`.
///
/// Also returns, where the match decomposed two applications of one production of a ruled
/// overload family and the rule reads one of that decomposition's open variables, whether every
/// family so decomposed is closed under meets ([`OverloadedDecomposition::read_family`]): the
/// bindings are then the only ones only by the production's injectivity at uncovered arguments,
/// whose row the attempt asks (`rewrite::apply`). And, for a match undecided only at an anywhere
/// pair, the instances the congruence may relate there ([`AnywhereRelated`]).
pub(crate) fn match_rule_reporting_instance(
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
    unread: &BTreeSet<Variable>,
) -> (
    MatchResult,
    Option<Name>,
    Option<crate::open_point::OverloadSteps>,
    Option<AnywhereRelated>,
) {
    let (result, _, unforced) = match_terms_reporting_instance(
        MatchMode::Rewrite,
        definition.sort_graph(),
        Some(definition),
        pattern,
        subject,
        false,
        &NO_FRAMES,
        Scopes::Apart,
        Instances::Taken,
    );
    let head = unforced
        .instance
        .and_then(|instance| instance.read_head(unread));
    let overloaded = OverloadedDecomposition::read_family(unforced.overloaded.as_ref(), unread);
    (result, head, overloaded, unforced.anywhere_related)
}

/// [`match_rule_in_definition`], with the overloaded decomposition a success rests on
/// ([`OverloadedDecomposition`]), for a caller that reads the success's bindings as the only
/// ones.
pub(crate) fn match_rule_noting_overloads(
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
) -> (MatchResult, Option<OverloadedDecomposition>) {
    let (result, _, unforced) = match_terms_reporting_instance(
        MatchMode::Rewrite,
        definition.sort_graph(),
        Some(definition),
        pattern,
        subject,
        false,
        &NO_FRAMES,
        Scopes::Apart,
        Instances::Withheld,
    );
    (result, unforced.overloaded)
}

/// [`match_terms_in_definition`], merging into `noted` the overloaded decomposition a success
/// rests on ([`OverloadedDecomposition::merge`]): for a caller that builds on the success's
/// bindings as the only ones (a rule's or a claim's match recovered pair by pair,
/// `rewrite::recover`), which asks the row once its match is decided.
pub(crate) fn match_terms_noting_overloads(
    mode: MatchMode,
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
    noted: &mut Option<OverloadedDecomposition>,
) -> MatchResult {
    let (result, _, unforced) = match_terms_reporting_instance(
        mode,
        definition.sort_graph(),
        Some(definition),
        pattern,
        subject,
        mode == MatchMode::Evaluate,
        &NO_FRAMES,
        Scopes::Unknown,
        Instances::Withheld,
    );
    OverloadedDecomposition::merge(noted, unforced.overloaded);
    result
}

/// The instance a `Sufficient` match took at a non-free head ([`Matcher::instance_application`]).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct TakenInstance {
    /// The head of the first pair compared as an instance ([`Matcher::instance_head`]).
    pub(crate) head: Name,
    /// The variables another instance may bind otherwise ([`Matcher::instance_open`]).
    pub(crate) open: BTreeSet<Variable>,
}

impl TakenInstance {
    /// The head, where the sentence applied by this instance reads one of its open variables:
    /// some open variable is not among `unread`, the variables whose binding no part of the
    /// sentence reads (a rule's `ComputedRuleAttributes::unread_variables`). Another instance
    /// differs from this one only in its open variables, so where the sentence reads none of
    /// them every instance gives the same conditions and the same result, and this one decides
    /// the attempt as a forced match does: `None`, no head and no missing fact.
    pub(crate) fn read_head(&self, unread: &BTreeSet<Variable>) -> Option<Name> {
        self.open
            .iter()
            .any(|variable| !unread.contains(variable))
            .then(|| self.head.clone())
    }

    /// Merge a later part's instance into `taken`, the instance of the parts before it: the
    /// first head an instance was taken at, and the open variables of both, since another
    /// instance of the whole may bind any of them otherwise.
    pub(crate) fn merge(taken: &mut Option<Self>, later: Option<Self>) {
        match (taken.as_mut(), later) {
            (_, None) => {}
            (None, later) => *taken = later,
            (Some(taken), Some(later)) => taken.open.extend(later.open),
        }
    }
}

/// The decomposition a successful match made of two applications of one production of a ruled
/// overload family (kk:t407-overload-uncovered, [`Matcher::overloaded_decomposition`]): the
/// match binds the arguments of the pattern's application to those of the subject's, which
/// makes the two equal, so its bindings suffice; they are the only ones only by the
/// production's injectivity at uncovered arguments, which is `overload-equal`'s and which the
/// family's reading may not give. A caller that reads the bindings as every way the pattern
/// holds, refuting by a condition false under them or claiming its successors complete, asks
/// the row ([`crate::open_point::separates_overload_family`]); one that reads none of
/// [`OverloadedDecomposition::open`] gets the same conditions and result under every
/// assignment of those arguments.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct OverloadedDecomposition {
    /// Whether every family decomposed through is closed under meets, and every overload step
    /// the decompositions crossed is written ([`crate::open_point::OverloadSteps`]).
    pub(crate) steps: crate::open_point::OverloadSteps,
    /// The variables of the decomposed pattern applications, which another assignment of their
    /// arguments may bind otherwise ([`Matcher::overloaded_open`]).
    pub(crate) open: BTreeSet<Variable>,
}

impl OverloadedDecomposition {
    /// Whether the sentence applied by these bindings reads one of the open variables: some
    /// open variable is not among `unread` (as [`TakenInstance::read_head`]).
    pub(crate) fn read(&self, unread: &BTreeSet<Variable>) -> bool {
        self.open.iter().any(|variable| !unread.contains(variable))
    }

    /// Where `decomposition` is one whose open variables the sentence applied by its bindings
    /// reads ([`Self::read`]), whether every family it decomposed through is closed under meets:
    /// the closure the row is asked at (`open_point::separates_overload_family`). `None` where
    /// there is none or the sentence reads none of its open variables, so every assignment of
    /// those arguments gives the same conditions and result.
    pub(crate) fn read_family(
        decomposition: Option<&Self>,
        unread: &BTreeSet<Variable>,
    ) -> Option<crate::open_point::OverloadSteps> {
        decomposition
            .filter(|decomposition| decomposition.read(unread))
            .map(|decomposition| decomposition.steps)
    }

    /// Merge a later read family ([`Self::read_family`]) into `taken`: closed under meets only
    /// where both are, written only where both are.
    pub(crate) fn merge_read(
        taken: &mut Option<crate::open_point::OverloadSteps>,
        later: Option<crate::open_point::OverloadSteps>,
    ) {
        if let Some(steps) = later {
            *taken = Some(taken.map_or(steps, |taken| taken & steps));
        }
    }

    /// Merge a later part's decomposition into `taken`, that of the parts before it: closed
    /// under meets only where both families are, and the open variables of both.
    pub(crate) fn merge(taken: &mut Option<Self>, later: Option<Self>) {
        match (taken.as_mut(), later) {
            (_, None) => {}
            (None, later) => *taken = later,
            (Some(taken), Some(later)) => {
                taken.steps &= later.steps;
                taken.open.extend(later.open);
            }
        }
    }
}

/// What a successful match's bindings that are not forced rest on: the instance it took at a
/// non-free head ([`TakenInstance`]) and the overloaded decomposition it made
/// ([`OverloadedDecomposition`]); both `None` where its bindings are forced or rest only on an
/// equation's algebraic decomposition.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Unforced {
    pub(crate) instance: Option<TakenInstance>,
    pub(crate) overloaded: Option<OverloadedDecomposition>,
    /// For a match undecided only at an anywhere pair, the instances of its pattern side the
    /// congruence may relate to its subject side ([`AnywhereRelated`]).
    pub(crate) anywhere_related: Option<AnywhereRelated>,
}

/// A rewrite match undecided at one pair alone, a free constructor's application against an
/// anywhere production's in one bounded class of anywhere side roots whose root forms meet
/// (`head::anywhere_related_forms`), every other pair matched with no reading: the bindings of
/// the other pairs, the pair's pattern side, and the argument roots of each root form an
/// instance of it the anywhere equations' congruence relates to the subject side may have. A rule
/// whose `requires` is false at every instance of these forms does not apply at the subject
/// under the row's `congruence-apart` (k-rust-a8's ruling Q1, 2026-12-02, restated 2026-12-03;
/// `rewrite::apply`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct AnywhereRelated {
    pub(crate) substitution: Substitution,
    pub(crate) pattern: Term,
    pub(crate) forms: Vec<Vec<crate::term::head::ArgumentRoots>>,
    /// The forms the readings leave ([`crate::term::head::anywhere_related_forms`] with
    /// readings), with the readings their narrowing used, where it used any: a rule whose
    /// `requires` excludes only these does not apply where those readings are taken beside
    /// `congruence-apart`.
    pub(crate) narrowed: Option<(
        Vec<Vec<crate::term::head::ArgumentRoots>>,
        crate::term::ValueReadings,
    )>,
    /// The variables the left side writes twice, each bound twice to one term holding
    /// constructors whose at most one value rests on a reading (`Matcher::bind`): a decision
    /// that reads such a variable asks their reading ([`missing_constructor_one_value`]), as a
    /// success does; one that does not read it holds whether or not the two occurrences are
    /// one element.
    pub(crate) shared: Vec<SharedVariable>,
}

/// A variable the left side writes twice, bound twice to one term, and the constructors in that
/// term whose at most one value rests on kk:t400-ctor-functional's `one-value`
/// (`missing_one_value_owing`): both occurrences name one element only where they have it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SharedVariable {
    pub(crate) variable: Variable,
    pub(crate) constructors: Vec<std::sync::Arc<crate::term::Symbol>>,
}

/// A concluded match ([`Matcher::conclude`]) with the overloaded decomposition a success rests
/// on ([`Matcher::conclude_noting_overloads`]).
type Concluded = ((MatchResult, Bindings), Option<OverloadedDecomposition>);

/// [`match_terms_reporting_bindings`], and what a `Sufficient` match rests on: the instance it
/// was found by and the overloaded decomposition it made ([`Unforced`]).
#[allow(clippy::too_many_arguments)]
fn match_terms_reporting_instance(
    mode: MatchMode,
    sorts: &SortGraph,
    definition: Option<&BackendDefinition>,
    pattern: &Term,
    subject: &Term,
    equation_root: bool,
    unread_frames: &BTreeSet<Variable>,
    scopes: Scopes,
    instances: Instances,
) -> (MatchResult, Bindings, Unforced) {
    let _span = measure::algorithm_span(Algorithm::BackendMatchingSyntactic);
    measure::bump(Counter::MatchingProblems);
    if pattern == subject {
        return (
            MatchResult::Success(Substitution::new()),
            Bindings::Forced,
            Unforced::default(),
        );
    }
    debug_assert!(
        scopes == Scopes::Unknown
            || pattern
                .attributes()
                .variables
                .is_disjoint(&subject.attributes().variables),
        "a pattern renamed apart shares a variable with its subject"
    );
    // A variable on both sides of a pair whose sides share one scope is one variable and needs
    // unification, which matching does not do. Rule application renames a rule's variables
    // apart from the subject before matching (`rule::rename_apart`) and says so (`Scopes::Apart`),
    // so the lookups only run for callers whose two sides may share a scope. The shared
    // variables are gathered only to report them.
    if mode != MatchMode::Implies
        && scopes == Scopes::Unknown
        && !pattern
            .attributes()
            .variables
            .is_disjoint(&subject.attributes().variables)
    {
        let result = match mode {
            // As in `match_term_pairs_in_definition`: the pair is the remainder, not a
            // placeholder over the shared variables, which would drop the pair.
            MatchMode::Rewrite => MatchResult::Indeterminate {
                substitution: Substitution::new(),
                remainder: vec![(pattern.clone(), subject.clone())],
            },
            MatchMode::Evaluate => MatchResult::Undecided(UndecidedReason::SharedVariables(
                pattern
                    .attributes()
                    .variables
                    .intersection(&subject.attributes().variables),
            )),
            MatchMode::Implies => unreachable!(),
        };
        return (result, Bindings::Forced, Unforced::default());
    }

    let matcher = |instance_arm: bool| {
        let mut matcher = Matcher::new(
            mode,
            sorts,
            definition,
            [(pattern.clone(), subject.clone())],
        );
        matcher.unread_frames = unread_frames;
        matcher.instance_arm = instance_arm;
        if equation_root {
            matcher.normal_forms.given.equation_root(subject.clone());
        }
        matcher
    };
    let original = || vec![(pattern.clone(), subject.clone())];
    let ((first, overloaded), candidate, anywhere_related) =
        matcher(false).finish_noting_instances(original);
    let first_unforced = || Unforced {
        instance: None,
        overloaded: overloaded.clone(),
        anywhere_related: anywhere_related.clone(),
    };
    // A pair of applications of one non-free symbol left the problem open. An equation holds
    // at every instance of its left-hand side, and a rule's left-hand side written as `f(X)`
    // has `f(t)` among its instances, so binding `X = t` gives an instance whatever `f` is: no
    // injectivity is needed to apply by it. Equal applications of `f` need not have equal
    // arguments, though, so other bindings may match the same subject: the instance is taken
    // only as a whole success, reported `Sufficient`, and nothing that fails under it is a
    // refutation, so every other outcome of the second run gives way to the first.
    if instances == Instances::Withheld
        || !candidate
        || matches!(first.0, MatchResult::Success(_) | MatchResult::Failed(_))
    {
        return (first.0, first.1, first_unforced());
    }
    match matcher(true).finish_noting_instance(original) {
        (((MatchResult::Success(substitution), _), overloaded), instance) => (
            MatchResult::Success(substitution),
            Bindings::Sufficient,
            Unforced {
                instance,
                overloaded,
                anywhere_related: None,
            },
        ),
        _ => (first.0, first.1, first_unforced()),
    }
}

/// Add to `open` the variables of `pattern`, compared as one instance, that another instance of
/// it may bind otherwise: every variable of it except one conjoined with a variable-free term
/// that denotes at most one value (`\and(t, X)`, as `minimize_term_construction` shares a
/// constant of a rule; [`missing_one_value`]). Every instance that matches binds such an `X` to
/// `t`'s value: an instance binding it to another value gives the conjunction no value, and the
/// pattern then none either, so it matches no subject. A `t` that may denote several values
/// leaves `X` open, as each of them is a binding.
fn collect_open_instance_variables(pattern: &Term, open: &mut BTreeSet<Variable>) {
    if pattern.attributes().variables.is_empty() {
        return;
    }
    match pattern.kind() {
        TermKind::Variable(variable) => {
            open.insert(variable.clone());
        }
        TermKind::And(left, right) => {
            let pinned = |conjunct: &Term, other: &Term| {
                matches!(conjunct.kind(), TermKind::Variable(_))
                    && other.attributes().variables.is_empty()
                    && missing_one_value(other).is_none()
            };
            if !pinned(left, right) && !pinned(right, left) {
                collect_open_instance_variables(left, open);
                collect_open_instance_variables(right, open);
            }
        }
        kind => {
            for child in crate::term::immediate_children(kind) {
                collect_open_instance_variables(child, open);
            }
        }
    }
}

static NO_FRAMES: BTreeSet<Variable> = BTreeSet::new();

/// A matcher's queue of pairs to solve, taken from a small per-thread pool of empty queues and
/// returned to it empty, so that a match reuses a buffer an earlier match grew instead of
/// allocating and growing one of its own. The pool is only a store of spare capacity: a queue
/// is empty when taken and when returned (its pairs are dropped on return, when an unpooled
/// queue would have dropped them), so no match sees another's pairs. Matches nest (overload
/// resolution and equation evidence match inside a match), and each takes its own queue.
struct PairQueue(VecDeque<(Term, Term)>);

/// The spare queues one thread keeps, and the largest capacity it keeps: a queue grown past it
/// by an exceptional match is freed rather than held for the rest of the thread.
const POOLED_QUEUES: usize = 8;
const POOLED_QUEUE_CAPACITY: usize = 1024;

thread_local! {
    static PAIR_QUEUES: std::cell::RefCell<Vec<VecDeque<(Term, Term)>>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

impl PairQueue {
    fn take() -> Self {
        let spare = PAIR_QUEUES
            .try_with(|pool| pool.borrow_mut().pop())
            .ok()
            .flatten();
        Self(spare.unwrap_or_default())
    }
}

impl Drop for PairQueue {
    fn drop(&mut self) {
        // The pairs are dropped here, before the pool is borrowed: dropping a term never matches,
        // but this keeps the borrow free of any work the drops do.
        self.0.clear();
        if self.0.capacity() == 0 || self.0.capacity() > POOLED_QUEUE_CAPACITY {
            return;
        }
        let queue = std::mem::take(&mut self.0);
        let _ = PAIR_QUEUES.try_with(|pool| {
            let mut pool = pool.borrow_mut();
            if pool.len() < POOLED_QUEUES {
                pool.push(queue);
            }
        });
    }
}

/// Two terms a refutation kept for the end of the match rests on, apart only by the reading of
/// the pair whose route is given, met below their own free constructor decompositions: the end
/// lifts each with its reading taken, so that the refutation rests on those decompositions'
/// grounds as well (`Matcher::refuted_below_decompositions`).
type ReadingLifts = Vec<(Term, Term, ReadingPair)>;

struct Matcher<'a> {
    mode: MatchMode,
    sorts: &'a SortGraph,
    definition: Option<&'a BackendDefinition>,
    substitution: Substitution,
    /// Some value of `substitution` has a variable. Only [`Matcher::bind`] changes the
    /// substitution: it sets this when it binds a value with a variable and never clears it, so
    /// while it is false every value is ground and no value can mention a variable being bound.
    symbolic_values: bool,
    queue: PairQueue,
    map_queue: VecDeque<(Term, Term)>,
    indeterminate: Vec<(Term, Term)>,
    /// The first pair the matcher could not decide ([`Matcher::undecided`]). Matching goes on
    /// past it, as a refutation of another pair still refutes the problem; without one, the
    /// problem is undecided.
    undecided: Option<UndecidedReason>,
    /// Algebraic function decomposition gives a sufficient instance only. Its bindings must
    /// not justify refutation elsewhere in this problem or escape an unresolved match.
    tentative_arguments: bool,
    /// The rows of the overload equations the lifts of this match compared through
    /// ([`Matcher::resolve_overloads`]): a success rests on their reading `overload-equal`, taken
    /// when the match concludes ([`Matcher::conclude`]); a refutation holds under `distinct` too.
    overload_lifts: Vec<crate::open_point::OpenPoint>,
    /// Whether this match decomposed two applications of one production of a ruled overload
    /// family, and if so whether every such family is closed under meets: a refutation, and the
    /// bindings being the only ones, rest on its injectivity at uncovered arguments
    /// (kk:t407-overload-uncovered), asked when the match concludes ([`Matcher::conclude`]),
    /// and for a refutation only where it does not hold without them
    /// ([`Matcher::refuted_without_overload_readings`]).
    overloaded_decomposition: Option<crate::open_point::OverloadSteps>,
    /// The variables of the pattern applications of every such decomposition: another
    /// assignment of their arguments may bind them otherwise ([`OverloadedDecomposition::open`]).
    overloaded_open: BTreeSet<Variable>,
    /// Whether such a pair is left undecided rather than decomposed: set on the matcher
    /// [`Matcher::refuted_without_overload_readings`] runs, which asks whether a refutation
    /// holds without that injectivity.
    defers_overloaded_decomposition: bool,
    /// The first pair the matcher refuted only at hookless literals of different texts, which
    /// refutes the problem under kk:t440-hookless-token-dv's sentence (a) alone. Matching goes on
    /// past it, as a refutation of another pair refutes the problem in every reading
    /// ([`crate::hookless`]). With it, the terms it rests on apart only by a reading below
    /// their own free constructor decompositions ([`ReadingLifts`]).
    hookless_clash: Option<(FailReason, ReadingLifts)>,
    /// The first pair the matcher refuted only at two Float values whose separation rests on a
    /// reading (`head::ReadingPair`: the two zero tokens of a format, or an above-range side),
    /// with its route; one a reading may separate is kept over one none does. Matching goes on
    /// past it, as past `hookless_clash`. With it, as with `hookless_clash`, the terms it rests
    /// on apart only by a reading ([`ReadingLifts`]).
    float_clash: Option<(FailReason, ReadingPair, ReadingLifts)>,
    /// The first pair the matcher refuted only through the no confusion of a free constructor
    /// that `constructor{}()` alone states, no written sentence
    /// (`head::ConstructorGround::AttributeOnly`): a clash at that ground, or any refutation once
    /// such a constructor was decomposed. It refutes the problem only under
    /// kk:t396-ctor-attribute-alone's `constructors-unless-equated`, asked when the match
    /// concludes; matching goes on past it, as past `hookless_clash`.
    attribute_clash: Option<FailReason>,
    /// The first pair the matcher refuted only on the claim that two constructor-like terms
    /// denote different values (`TermAttributes::constructor_claimed`) where one holds a set
    /// whose value rests on the reading `hook-carries` of hook-at-declared-sort: under another
    /// reading the two may denote one value. Asked when the match concludes, as a step that
    /// depends on the point asks it (`definedness::element_value_at_step`); matching goes on
    /// past it, as past `hookless_clash`.
    element_clash: Option<FailReason>,
    /// Some pair would refute the problem only through a no confusion the default
    /// `constructors-unless-equated` states nothing of
    /// (`head::ConstructorGround::DefaultStatesNothing`: a constructor carrying `unit{}()`, or
    /// heading an equation's left side). It refutes nothing in any scope, but `no-confusion`
    /// would refute there, so where no other pair refutes the match is undecided after asking
    /// kk:t396 (recorded in default mode, a stop in strict mode); matching goes on past it.
    default_silent_clash: bool,
    /// The first pair whose roots are a free constructor's application and an application of a
    /// function or an `anywhere{}()` symbol at which no equation applies
    /// ([`crate::term::head::UnvaluedHead`]): no sentence states the two apart, so it refutes
    /// nothing. Matching goes on past it, and a later refutation that rests on no such pair
    /// wins; otherwise the match is undecided and names the fact ([`MissingFact::Apartness`]).
    unvalued_clash: Option<MissingFact>,
    /// Every pair held as an unvalued clash, as (pattern, subject): where it is the match's one
    /// open pair, an anywhere pair's related instances ([`AnywhereRelated`]) are read from it.
    unvalued_pairs: Vec<(Term, Term)>,
    /// Some pair would refute the problem only through a free constructor's clash with a root
    /// no sentence states apart from it and no reading of kk:t396 reaches
    /// (`head::ConstructorGround::Unstated`): it refutes nothing in any scope and asks nothing.
    /// Matching goes on past it, as past `unvalued_clash`; otherwise the match is undecided
    /// ([`UndecidedReason::UnstatedApartness`]).
    unstated_clash: bool,
    /// The first refutation that is a clash of a free constructor's application with the normal
    /// form of a production kk:t818-kore-anywhere-apart speaks of
    /// ([`crate::term::head::anywhere_production_clash`]). It refutes the problem only under
    /// the row's `congruence-apart`, asked when the match concludes; matching goes on past it,
    /// as past `attribute_clash`. With it, the value readings the refutation rests on beside
    /// (`term::ValueReadings`, `head::anywhere_forms_apart`).
    anywhere_clash: Option<(FailReason, crate::term::ValueReadings)>,
    /// The weakest ground of the free-constructor decompositions the match has made
    /// ([`ConstructorGround::of_decomposition`]). A refutation below a decomposition rests on that
    /// constructor's injectivity; the matcher keeps no path per pair, so every refutation after a
    /// decomposition is taken to rest on the weakest made so far: over-asking, in a text where
    /// some constructor's injectivity is unwritten, never a refutation without the reading.
    constructor_decomposed: Option<ConstructorGround>,
    /// [`Matcher::constructor_decomposed`] without the decompositions of a ruled overload
    /// family's production ([`Matcher::overloaded_decomposition`]), whose injectivity is that
    /// family's row's and is asked by the caller that reads the bindings as the only ones: the
    /// grounds a success past such a decomposition asks itself ([`Matcher::conclude`]).
    decomposed_outside_overloads: Option<ConstructorGround>,
    /// The caller reads only whether the match is refuted (a probe of whether two terms may be
    /// one, [`refuted_in_every_instance`]): a success or a remainder is the same answer to it as
    /// an undecided match, so the free constructors' injectivity a success or a remainder rests
    /// on is not asked ([`Matcher::conclude_past_overloads`]). Nor are the other asks that part
    /// only those outcomes and that no refutation can follow (an overload lift's
    /// `overload-equal`, a shared binding's one value, and a binding shared at a hookless
    /// literal where no split writing is left to refute the match); an ask a refutation may
    /// rest on still runs.
    refutation_only: bool,
    /// The first pair of range map writings that split one binding into ranges differently
    /// ([`crate::builtin::MapComparison::SplitApart`]): matched only under
    /// rangemap-contiguous-split-writing's `merged`, asked when the match concludes, so that a
    /// refutation of another pair, which holds in every reading, takes none.
    split_writings: Option<(Term, Term)>,
    /// Whether a variable was bound twice to one term holding a hookless literal: both bindings
    /// name one element only where the literal denotes at most one.
    hookless_shared: bool,
    /// The constructors, one per reading, whose at most one value rests on a reading in a term
    /// a variable was bound to twice ([`missing_one_value_owing`]): both bindings name one
    /// element only where that term denotes at most one, and the readings are asked once the
    /// match succeeds otherwise, never on a decline (ruling a8, which sites ask t400 (3)).
    constructor_shared: Vec<std::sync::Arc<crate::term::Symbol>>,
    /// Each variable bound twice to one term whose constructors' at most one value rests on a
    /// reading, with those constructors (`constructor_shared` by variable): a decision that
    /// reads the variable rests on that term's one value ([`AnywhereRelated::shared`]).
    shared_variables: Vec<SharedVariable>,
    /// Whether a pair of applications of one non-free symbol ([`Matcher::instance_application`])
    /// is compared by its arguments as an instance only, its bindings sufficient
    /// ([`Bindings::Sufficient`]): set on the second run of [`match_terms_reporting_bindings`].
    instance_arm: bool,
    /// Whether such a pair was left open while `instance_arm` was off, so that a second run
    /// with it on may find an instance.
    instance_candidate: bool,
    /// The symbol of the first pair `instance_arm` compared as an instance: the head whose
    /// injectivity a caller of a match by it withholds the consequences of.
    instance_head: Option<Name>,
    /// The variables of every pattern `instance_arm` compared as an instance that another
    /// instance may bind otherwise ([`collect_open_instance_variables`]).
    instance_open: BTreeSet<Variable>,
    /// The oracle that classifies subject terms as the values they denote.
    normal_forms: SubjectNormalForms<'a>,
    /// Map frames of the pattern whose binding nothing reads ([`match_equation_in_definition`]).
    unread_frames: &'a BTreeSet<Variable>,
}

/// Subject applications (these handles, not equal terms) whose root is taken as it stands: the
/// root an equation is tried on, which the equation rewrites as written, and a subject that
/// overload resolution lifted from an application whose root is fixed, which an overload
/// equation rewrites by construction ([`Matcher::resolve_overloads`]). The two insertion
/// methods are the only ones.
#[derive(Default)]
struct GivenHeads(Vec<Term>);

impl GivenHeads {
    /// The term an equation is tried on.
    fn equation_root(&mut self, subject: Term) {
        self.0.push(subject);
    }

    /// The lifted form of a subject application whose root is fixed.
    fn overload_lift(&mut self, lifted: Term) {
        self.0.push(lifted);
    }

    fn contains(&self, term: &Term) -> bool {
        self.0.iter().any(|given| given.ptr_eq(term))
    }
}

/// The evidence the critical-pair join gives the matcher for an equation-head application.
type SettledEvidence<'a> = dyn Fn(&Term) -> Option<NormalEvidence> + 'a;

/// The matcher's evidence that an equation-head subject application is a normal form on every
/// instance, so that its root is the root of every value it denotes: its root is given
/// ([`GivenHeads`]), the simplifier certified it ([`NormalEvidence::certified`]), or it is
/// instance-normal ([`BackendDefinition::instance_normal`]), which is asked once per term.
struct SubjectNormalForms<'a> {
    definition: Option<&'a BackendDefinition>,
    given: GivenHeads,
    /// For the critical-pair join (`confluence::join`): the only evidence besides the given
    /// heads, in place of the certificate and the instance-normal scan, which the join must not
    /// read (`match_with_settled_evidence`).
    settled: Option<&'a SettledEvidence<'a>>,
    /// Instance normality of the subject terms asked about or implied so far: every argument of
    /// an instance-normal constructor or equation-head application, and the operand of an
    /// instance-normal injection, is instance-normal, so one scan covers the whole subterm.
    instance_normal: FxHashMap<Term, Option<InstanceNormal>>,
}

impl NormalForms for SubjectNormalForms<'_> {
    fn evidence(&mut self, application: &Term) -> Option<NormalEvidence> {
        if self.given.contains(application) {
            return Some(NormalEvidence::given());
        }
        if let Some(settled) = self.settled {
            return settled(application);
        }
        // Certified by the simplifier: no equation applies to it on any path, so no scan.
        if let Some(certified) = NormalEvidence::certified(application) {
            return Some(certified);
        }
        let token = match self.instance_normal.get(application) {
            Some(known) => *known,
            None => {
                let token = self
                    .definition
                    .and_then(|definition| definition.instance_normal(application));
                self.instance_normal.insert(application.clone(), token);
                token
            }
        };
        token.map(NormalEvidence::instance_normal)
    }
}

impl SubjectNormalForms<'_> {
    /// Record the immediate subterms of an instance-normal `subject` that the matcher is about
    /// to compare as instance-normal too: a subterm of a normal form is a normal form, on every
    /// instance.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn inherit(&mut self, subject: &Term) {
        let Some(Some(token)) = self.instance_normal.get(subject).copied() else {
            return;
        };
        let subterm = Some(token.argument());
        match subject.kind() {
            TermKind::Application {
                symbol, arguments, ..
            } => match symbol.attributes.head_role() {
                HeadRole::FreeConstructor | HeadRole::EquationHead => {
                    for argument in arguments {
                        self.instance_normal.insert(argument.clone(), subterm);
                    }
                }
                HeadRole::Function { .. }
                | HeadRole::Uninterpreted
                | HeadRole::Plain
                | HeadRole::Residual => {}
            },
            TermKind::Injection { term, .. } => {
                self.instance_normal.insert(term.clone(), subterm);
            }
            TermKind::Variable(_)
            | TermKind::And(..)
            | TermKind::DomainValue { .. }
            | TermKind::Map { .. }
            | TermKind::List { .. }
            | TermKind::Set { .. } => {}
        }
    }
}

impl<'a> Matcher<'a> {
    fn new(
        mode: MatchMode,
        sorts: &'a SortGraph,
        definition: Option<&'a BackendDefinition>,
        pairs: impl IntoIterator<Item = (Term, Term)>,
    ) -> Self {
        let mut queue = PairQueue::take();
        queue.0.extend(pairs);
        Self {
            mode,
            sorts,
            definition,
            substitution: Substitution::new(),
            symbolic_values: false,
            queue,
            map_queue: VecDeque::new(),
            indeterminate: Vec::new(),
            undecided: None,
            hookless_clash: None,
            float_clash: None,
            attribute_clash: None,
            element_clash: None,
            default_silent_clash: false,
            unvalued_clash: None,
            unvalued_pairs: Vec::new(),
            unstated_clash: false,
            anywhere_clash: None,
            constructor_decomposed: None,
            decomposed_outside_overloads: None,
            refutation_only: false,
            split_writings: None,
            hookless_shared: false,
            constructor_shared: Vec::new(),
            shared_variables: Vec::new(),
            tentative_arguments: false,
            overload_lifts: Vec::new(),
            overloaded_decomposition: None,
            overloaded_open: BTreeSet::new(),
            defers_overloaded_decomposition: false,
            instance_arm: false,
            instance_candidate: false,
            instance_head: None,
            instance_open: BTreeSet::new(),
            normal_forms: SubjectNormalForms {
                definition,
                given: GivenHeads::default(),
                settled: None,
                instance_normal: FxHashMap::default(),
            },
            unread_frames: &NO_FRAMES,
        }
    }

    fn finish(self, original: impl FnOnce() -> Vec<(Term, Term)>) -> MatchResult {
        self.finish_reporting_bindings(original).0
    }

    /// The match, and the [`Bindings`] of a successful one: [`Bindings::Sufficient`] exactly
    /// when it rests on a tentative decomposition. Every other outcome is reported
    /// [`Bindings::Forced`]: a tentative decomposition never leaves a failure or a partial
    /// substitution.
    ///
    /// A refuted pair refutes the problem even where another pair was left undecided: the
    /// undecided pair bound nothing, so the refutation rests on the bindings of decided pairs
    /// only. Without a refutation, an undecided pair leaves the problem undecided, never
    /// reduced to the remainder of the pairs the matcher deferred, which does not hold it.
    fn finish_reporting_bindings(
        self,
        original: impl FnOnce() -> Vec<(Term, Term)>,
    ) -> (MatchResult, Bindings) {
        self.finish_noting_instances(original).0.0
    }

    /// [`Matcher::finish_reporting_bindings`], with the overloaded decomposition a success rests
    /// on ([`Matcher::conclude_noting_overloads`]), and whether the run left open a pair that an
    /// instance may decide ([`Matcher::instance_candidate`]).
    fn finish_noting_instances(
        mut self,
        original: impl FnOnce() -> Vec<(Term, Term)>,
    ) -> (Concluded, bool, Option<AnywhereRelated>) {
        let result = self.run();
        let candidate = self.instance_candidate;
        let related = self.anywhere_related(&result);
        let concluded = self.conclude_noting_overloads(result, original);
        let related = related.filter(|_| {
            matches!(
                concluded.0.0,
                MatchResult::Undecided(UndecidedReason::UnstatedFact(_))
            )
        });
        (concluded, candidate, related)
    }

    /// The instances related to the subject of the match's one open pair ([`AnywhereRelated`]),
    /// where every other pair is settled and the run took nothing the pair's decision would rest
    /// on beside the anywhere equations' congruence: a rewrite match, its other pairs matched
    /// with no reading, no tentative, overloaded or instance decomposition, and every
    /// free-constructor decomposition above the pair on a written or reading-free ground. `None`
    /// anywhere else, and where the pair is not an anywhere pair in one bounded class whose
    /// closure is known (`head::anywhere_related_forms`).
    ///
    /// A variable the pattern writes twice, bound twice to one term whose constructors' at most
    /// one value rests on kk:t400-ctor-functional's `one-value` (`shared_variables`), does not
    /// keep the related instances from being read: the instances are built from those bindings,
    /// so a decision that reads that variable rests on that one value too, and the variables
    /// are carried along with their constructors for the decision to ask
    /// (`AnywhereRelated::shared`), as a success asks them once the match is otherwise settled
    /// (ruling a8, which sites ask t400 (3)).
    fn anywhere_related(&self, result: &Result<(), FailReason>) -> Option<AnywhereRelated> {
        let [(pattern, subject)] = self.unvalued_pairs.as_slice() else {
            return None;
        };
        let settled = result.is_ok()
            && self.mode == MatchMode::Rewrite
            && !self.instance_arm
            && !self.tentative_arguments
            && self.overloaded_decomposition.is_none()
            && self.overload_lifts.is_empty()
            && self.constructor_decomposed != Some(ConstructorGround::AttributeOnly)
            && self.undecided.is_none()
            && self.indeterminate.is_empty()
            && self.hookless_clash.is_none()
            && self.float_clash.is_none()
            && self.attribute_clash.is_none()
            && self.element_clash.is_none()
            && !self.default_silent_clash
            && !self.unstated_clash
            && self.anywhere_clash.is_none()
            && self.split_writings.is_none()
            && !self.hookless_shared;
        if !settled {
            return None;
        }
        let definition = self.definition?;
        let forms = crate::term::head::anywhere_related_forms(
            pattern,
            subject,
            definition.anywhere_steps(),
            self.sorts,
            None,
        )?;
        let taken = std::cell::Cell::new(crate::term::ValueReadings::default());
        let narrowed = crate::term::head::anywhere_related_forms(
            pattern,
            subject,
            definition.anywhere_steps(),
            self.sorts,
            Some(&taken),
        )
        .filter(|_| !taken.get().is_empty())
        .map(|narrowed| (narrowed, taken.get()));
        Some(AnywhereRelated {
            substitution: self.substitution.clone(),
            pattern: pattern.clone(),
            forms,
            narrowed,
            shared: self.shared_variables.clone(),
        })
    }

    /// [`Matcher::finish_reporting_bindings`], with the overloaded decomposition a success rests
    /// on, and the instance the pairs compared as instances took: the head of the first
    /// ([`Matcher::instance_head`]) and the variables of all of them another instance may bind
    /// otherwise ([`Matcher::instance_open`]).
    fn finish_noting_instance(
        mut self,
        original: impl FnOnce() -> Vec<(Term, Term)>,
    ) -> (Concluded, Option<TakenInstance>) {
        let result = self.run();
        let instance = self.instance_head.take().map(|head| TakenInstance {
            head,
            open: std::mem::take(&mut self.instance_open),
        });
        (self.conclude_noting_overloads(result, original), instance)
    }

    /// [`Matcher::conclude`], and, for a success, the decomposition of applications of one
    /// production of a ruled overload family it made ([`Matcher::overloaded_decomposition`]),
    /// whose bindings suffice and are the only ones only by the production's injectivity at
    /// uncovered arguments. It is reported whether or not another cause (an instance) already
    /// left the bindings sufficient, so that a caller that reads the instance's bindings as
    /// forced (none of its open variables read) still asks the row for these.
    fn conclude_noting_overloads(
        mut self,
        result: Result<(), FailReason>,
        original: impl FnOnce() -> Vec<(Term, Term)>,
    ) -> Concluded {
        let overloaded = self
            .overloaded_decomposition
            .map(|steps| OverloadedDecomposition {
                steps,
                open: std::mem::take(&mut self.overloaded_open),
            });
        let concluded = self.conclude(result, original);
        let overloaded = overloaded.filter(|_| matches!(concluded.0, MatchResult::Success(_)));
        (concluded, overloaded)
    }

    fn conclude(
        mut self,
        result: Result<(), FailReason>,
        original: impl FnOnce() -> Vec<(Term, Term)>,
    ) -> (MatchResult, Bindings) {
        // A decomposition of an overloaded production read its injectivity at uncovered
        // arguments (kk:t407-overload-uncovered): where the family's reading does not give it, a
        // refutation refutes nothing and the bindings only suffice, as past a tentative
        // decomposition.
        // A success is not asked here: its bindings are given as sufficient only, which holds in
        // every reading, and the decomposition goes with them to a caller that would read them
        // as the only ones, which asks ([`Matcher::conclude_noting_overloads`]); the other
        // free-constructor decompositions it made ask their own grounds when the match concludes
        // ([`Matcher::conclude_past_overloads`]). Nor is a refutation that holds with no such pair decomposed and no
        // overload reading taken, which is one in every reading.
        // A refutation the run held back to ask its own reading here (a free constructor against
        // an anywhere production's normal form, kk:t818-kore-anywhere-apart; a free
        // constructor's no confusion that `constructor{}()` alone states,
        // kk:t396-ctor-attribute-alone) is a refutation too: below the decomposition it rests on
        // the family's injectivity and on that reading both. So it is treated as a returned
        // refutation is: where the family's reading gives the injectivity, or the refutation
        // holds without it (a nested run with no such pair decomposed holds one back too), the
        // decomposition is no tentative one and the held-back refutation asks its own reading
        // below; otherwise the problem is left open. Without this the decomposition would read
        // as tentative and hand the refutation, decided by two decided defaults, to a solver.
        if let Some(steps) = self.overloaded_decomposition
            && !self.tentative_arguments
        {
            let held_back = self.anywhere_clash.is_some()
                || self.attribute_clash.is_some()
                || self.element_clash.is_some();
            if result.is_err() || held_back {
                let pairs = original();
                if !self.refuted_without_overload_readings(pairs.clone(), result.is_ok())
                    && !crate::open_point::separates_overload_family(steps)
                {
                    return (
                        MatchResult::Indeterminate {
                            substitution: Substitution::new(),
                            remainder: pairs,
                        },
                        Bindings::Forced,
                    );
                }
                if let Err(reason) = result {
                    return (MatchResult::Failed(reason), Bindings::Forced);
                }
                return self.conclude_past_overloads(Ok(()), move || pairs, false);
            }
            // A free constructor against a function or `anywhere{}()` application at which no
            // equation applies, outside kk:t818-kore-anywhere-apart's scope (its (7)), is apart
            // by no sentence (`unvalued_head_clash`). Below the decomposition the problem is
            // undecided in every reading of the family: where its reading gives the injectivity
            // the match rests on that unstated apartness, and where it does not the two
            // applications may meet at other arguments, which nothing decides either. So no
            // reading is asked or recorded, and the problem is not handed to a solver as a
            // tentative remainder: it names the fact no sentence states.
            if let Some(fact) = self.unvalued_clash.take() {
                return (
                    MatchResult::Undecided(UndecidedReason::UnstatedFact(fact)),
                    Bindings::Forced,
                );
            }
            self.tentative_arguments = true;
            return self.conclude_past_overloads(result, original, true);
        }
        self.conclude_past_overloads(result, original, false)
    }

    /// [`Matcher::conclude`] once the overloaded decompositions are answered: either none was
    /// made, or the bindings stand as sufficient only (`tentative_arguments`), or the
    /// family's reading was taken for a refutation the run held back. `by_overloads` says the
    /// bindings stand as sufficient only because of the overloaded decompositions, which go to
    /// the caller with a success ([`Matcher::conclude_noting_overloads`]).
    fn conclude_past_overloads(
        mut self,
        result: Result<(), FailReason>,
        original: impl FnOnce() -> Vec<(Term, Term)>,
        by_overloads: bool,
    ) -> (MatchResult, Bindings) {
        let tentative = || {
            (
                MatchResult::Indeterminate {
                    substitution: Substitution::new(),
                    remainder: original(),
                },
                Bindings::Forced,
            )
        };
        if let Err(reason) = result {
            if self.tentative_arguments {
                return tentative();
            }
            return (MatchResult::Failed(reason), Bindings::Forced);
        }
        // A refutation only on the claim that two constructor-like terms denote different
        // values, where one holds a set whose value rests on `hook-carries` of
        // hook-at-declared-sort (kk:t207-hook-result-sort; a8 Q50, Q54): under another reading
        // the two may denote one value, so whether the problem is refuted depends on the point.
        // Asked here, after every other pair had its chance to refute it in every reading
        // (`definedness::element_value_at_step`): taken (a default-mode run, which records it),
        // the refutation stands, unless another held-back refutation below asks its own
        // reading as well; withheld, the match is undecided, a strict run's scope having
        // stopped at the point, and work that takes no reading carrying the undecided match.
        if let Some(reason) = self.element_clash.take() {
            if self.tentative_arguments {
                return tentative();
            }
            if !crate::definedness::element_value_at_step() {
                return (
                    MatchResult::Undecided(UndecidedReason::ReadingPair(
                        crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT,
                    )),
                    Bindings::Forced,
                );
            }
            if self.hookless_clash.is_none()
                && self.float_clash.is_none()
                && self.attribute_clash.is_none()
                && self.anywhere_clash.is_none()
                && !self.default_silent_clash
                && !self.unstated_clash
            {
                return (MatchResult::Failed(reason), Bindings::Forced);
            }
        }
        // A refutation only at hookless literals, or a success that binds a variable twice to a
        // term holding one, rests on kk:t440-hookless-token-dv: answered here, after every other
        // pair had its chance to refute the problem in every reading.
        if let Some((reason, lifts)) = self.hookless_clash.take() {
            if self.tentative_arguments {
                return tentative();
            }
            return match crate::hookless::decides() {
                Some(_) => self.refuted_below_decompositions(reason, &lifts),
                None => (
                    MatchResult::Undecided(UndecidedReason::HooklessLiteral),
                    Bindings::Forced,
                ),
            };
        }
        // The same of a refutation only at Float values whose separation rests on a reading
        // ([`ReadingPair::separates`]).
        if let Some((reason, pair, lifts)) = self.float_clash.take() {
            if self.tentative_arguments {
                return tentative();
            }
            return match pair.separates() {
                Some(_) => self.refuted_below_decompositions(reason, &lifts),
                None => (
                    MatchResult::Undecided(UndecidedReason::ReadingPair(pair.point())),
                    Bindings::Forced,
                ),
            };
        }
        // The same of a refutation only through a free constructor's no confusion that
        // `constructor{}()` alone states (kk:t396-ctor-attribute-alone).
        if let Some(reason) = self.attribute_clash.take() {
            if self.tentative_arguments {
                return tentative();
            }
            return if crate::open_point::rests_on_constructors_unless_equated() {
                (MatchResult::Failed(reason), Bindings::Forced)
            } else {
                (
                    MatchResult::Undecided(UndecidedReason::ConstructorAttribute),
                    Bindings::Forced,
                )
            };
        }
        // A constructor against the normal form of a production kk:t818-kore-anywhere-apart
        // speaks of refutes the problem under its row's `congruence-apart` (the decided default;
        // kk:t816-anywhere-production-apart settles the K text's case): default mode records it,
        // strict mode stops there, and work no run answers with leaves the pair open, as under
        // `written-only` the two may share an element. The refutation rests also on every
        // free-constructor decomposition above the pair.
        // Where the clash is an injection's against a class whose members' values rest on
        // readings (kk:t491-anywhere-production-value's `is-value`,
        // kk:t397-functional-attribute-alone's `functional-axiom`), the refutation rests on them
        // too (`term::ClassApartness`), and a strict stop names the point of a reading not taken.
        if let Some((reason, values)) = self.anywhere_clash.take() {
            if self.tentative_arguments {
                return tentative();
            }
            return if crate::open_point::rests_on_anywhere_apart(values) {
                self.refuted_below_decompositions(reason, &[])
            } else {
                (
                    MatchResult::Undecided(UndecidedReason::ReadingPair(
                        crate::open_point::anywhere_apart_halt_point(values),
                    )),
                    Bindings::Forced,
                )
            };
        }
        // A refutation only through a no confusion the default states nothing of refutes
        // nothing; `no-confusion` would refute, so the undecided match rests on the default,
        // which is asked (`ConstructorGround::separates`).
        if self.default_silent_clash {
            if self.tentative_arguments {
                return tentative();
            }
            ConstructorGround::separates(Some(ConstructorGround::DefaultStatesNothing));
            return (
                MatchResult::Undecided(UndecidedReason::ConstructorAttribute),
                Bindings::Forced,
            );
        }
        // A constructor against a function or `anywhere{}()` application at which no equation
        // applies refutes nothing (ruling a8 on rigid heads): the match is undecided and names
        // the entry that governs the head's value there.
        if let Some(fact) = self.unvalued_clash.take() {
            if self.tentative_arguments {
                return tentative();
            }
            return (
                MatchResult::Undecided(UndecidedReason::UnstatedFact(fact)),
                Bindings::Forced,
            );
        }
        // So does a constructor against a root no reading of kk:t396 speaks of
        // (`ConstructorGround::Unstated`), asking nothing.
        if self.unstated_clash {
            if self.tentative_arguments {
                return tentative();
            }
            return (
                MatchResult::Undecided(UndecidedReason::UnstatedApartness),
                Bindings::Forced,
            );
        }
        // A caller that reads only whether the match is refuted (`refutation_only`) gets the same
        // answer from the success this ask parts from an undecided match, so it is asked for it
        // only where a refutation may still follow (`split_writings`, below): past this point
        // nothing else returns one.
        if self.hookless_shared
            && self.undecided.is_none()
            && !(self.refutation_only && self.split_writings.is_none())
            && crate::hookless::decides().is_none()
        {
            return (
                MatchResult::Undecided(UndecidedReason::HooklessLiteral),
                Bindings::Forced,
            );
        }
        if let Some(reason) = self.undecided {
            return (MatchResult::Undecided(reason), Bindings::Forced);
        }
        // Two writings that split one binding differently match only under
        // rangemap-contiguous-split-writing's `merged`, asked here, where every other pair has
        // had its chance to refute the problem in every reading. Past a tentative decomposition
        // a refutation refutes nothing, so the pair is left undecided there.
        if let Some((pattern, subject)) = self.split_writings.take() {
            let undecided = || {
                (
                    MatchResult::Undecided(UndecidedReason::RangeMapWriting(
                        pattern.clone(),
                        subject.clone(),
                    )),
                    Bindings::Forced,
                )
            };
            if self.tentative_arguments {
                return undecided();
            }
            match crate::builtin::split_writings_are_one() {
                Some(true) => {}
                Some(false) => {
                    return (
                        MatchResult::Failed(FailReason::DifferentValues(pattern, subject)),
                        Bindings::Forced,
                    );
                }
                None => return undecided(),
            }
        }
        if self.tentative_arguments && !self.indeterminate.is_empty() {
            return tentative();
        }
        // A success compared lifted terms through overload equations at covered arguments,
        // which `distinct` denies of a constructor production (kk:t197-overload-ctor,
        // kk:t330-ovl-fun-ctor): it stands only where their reading `overload-equal` is taken.
        // From here on no path returns a refutation, so a caller that reads only whether the
        // match is refuted (`refutation_only`) gets the same answer whatever this ask and the
        // one-value ask below answer: neither is asked for it (k-rust-a8's ruling 1: a record
        // holds exactly the readings the answer rests on).
        if self.indeterminate.is_empty()
            && !self.refutation_only
            && !self.takes_overload_equations(&self.overload_lifts)
        {
            return tentative();
        }
        // So does a match that binds a variable twice to a term holding a constructor whose at
        // most one value only kk:t400-ctor-functional's `one-value` gives: asked last, where the
        // match is otherwise settled and rests on it (ruling a8, which sites ask t400 (3)): a
        // refutation or an undecided pair above relies on no reading. Not read, the term may
        // denote several elements and the two bindings need not name one.
        if !self.refutation_only
            && let Some(fact) = missing_constructor_one_value(&self.constructor_shared)
        {
            return (
                MatchResult::Undecided(UndecidedReason::UnstatedFact(fact)),
                Bindings::Forced,
            );
        }
        // A success whose bindings are the only ones, or a remainder whose pairs are the only
        // condition, past a decomposition of a free constructor rests on that constructor's
        // injectivity: without it `c(s̄)` may equal `c(t̄)` where `s̄` and `t̄` differ, so other
        // bindings, or the remainder's failure, may still meet the subject. Where no written
        // sentence states it and not every reading of kk:t396-ctor-attribute-alone gives it
        // (t396 (4): every reading gives it where no sentence equates two `c`-terms), it is asked
        // as a refutation below the decomposition asks it (`ConstructorGround::separates`), the
        // unifier's ask at a solution (`unification::unify_term_pairs`): taken, the result
        // stands; not taken, or where no reading states it (`ConstructorGround::Unstated`), the
        // match is undecided, which holds in every reading. A success in `Implies` mode is a
        // witness that one instance of the pattern is the subject, which every reading gives,
        // and bindings that only suffice (`tentative_arguments`) claim no injectivity, so
        // neither asks.
        // Bindings that suffice only past an overloaded decomposition (`by_overloads`) go with
        // it to a caller that reads them as the only ones once it asks the family's row
        // ([`OverloadedDecomposition`]), and one that reads none of its open variables reads them
        // as forced without asking: so the decompositions outside it ask here, as a forced
        // success's do, the overloaded production's own injectivity being the row's
        // (`decomposed_outside_overloads`). A caller that reads only whether the match is
        // refuted (`refutation_only`) gets the same answer from a success, a remainder and an
        // undecided match, so nothing is asked for it.
        let decomposed = if by_overloads {
            Some(self.decomposed_outside_overloads)
        } else {
            (!self.tentative_arguments).then_some(self.constructor_decomposed)
        };
        if let Some(decomposed) = decomposed
            && !self.refutation_only
            && !(self.mode == MatchMode::Implies && self.indeterminate.is_empty())
            && !ConstructorGround::every_reading(decomposed)
            && !ConstructorGround::separates(decomposed)
        {
            let reason = if decomposed == Some(ConstructorGround::Unstated) {
                UndecidedReason::UnstatedApartness
            } else {
                UndecidedReason::ConstructorAttribute
            };
            return (MatchResult::Undecided(reason), Bindings::Forced);
        }
        if self.indeterminate.is_empty() {
            let bindings = if self.tentative_arguments {
                Bindings::Sufficient
            } else {
                Bindings::Forced
            };
            (MatchResult::Success(self.substitution), bindings)
        } else {
            self.indeterminate.reverse();
            (
                MatchResult::Indeterminate {
                    substitution: self.substitution,
                    remainder: self.indeterminate,
                },
                Bindings::Forced,
            )
        }
    }

    fn run(&mut self) -> Result<(), FailReason> {
        // Map pairs wait until `queue` is empty so that map keys are bound before map problems are
        // solved; a pop enqueues only proper subterms or re-enqueues a deferred pair at most once,
        // so the loop terminates; `indeterminate` collects pairs neither solved nor refuted.
        // Invariant: `substitution` matches every popped pair; queued pairs are still unchecked.
        while let Some((pattern, subject)) = self
            .queue
            .0
            .pop_front()
            .or_else(|| self.map_queue.pop_front())
        {
            if let Err(reason) = self.match_one(pattern, subject) {
                let overload_row = self.separated_by_overload_row(&reason);
                let anywhere_production = match &reason {
                    FailReason::DifferentSymbols(clash) if !overload_row => {
                        self.anywhere_apart(clash.left(), clash.right())
                    }
                    _ => None,
                };
                if let Some(values) = anywhere_production {
                    self.anywhere_clash.get_or_insert((reason, values));
                } else if let Some(fact) = unvalued_head_clash(&reason).filter(|_| !overload_row) {
                    self.unvalued_clash.get_or_insert(fact);
                    if let FailReason::DifferentSymbols(clash) = &reason {
                        self.unvalued_pairs
                            .push((clash.left().clone(), clash.right().clone()));
                    }
                } else {
                    let ground = self.refutation_ground(&reason, overload_row);
                    self.hold_back(reason, ground)?;
                }
            }
        }
        Ok(())
    }

    /// The refutation `reason`, resting on the no confusion of free constructors at `ground`
    /// (its leaf's and every decomposition's above it, the weakest), returned where every
    /// reading of kk:t396 gives it, and otherwise kept for the end of the match, which asks its
    /// reading after every other pair had its chance to refute the problem in every reading:
    /// `constructors-unless-equated` at [`ConstructorGround::AttributeOnly`], kk:t818's
    /// `congruence-apart` at [`ConstructorGround::AnywhereCongruence`], the same ask for an
    /// undecided answer at [`ConstructorGround::DefaultStatesNothing`]; at
    /// [`ConstructorGround::Unstated`] it refutes nothing and asks nothing.
    fn hold_back(
        &mut self,
        reason: FailReason,
        ground: Option<ConstructorGround>,
    ) -> Result<(), FailReason> {
        match ground {
            Some(ConstructorGround::AttributeOnly) => {
                self.attribute_clash.get_or_insert(reason);
            }
            Some(ConstructorGround::DefaultStatesNothing) => {
                self.default_silent_clash = true;
            }
            // Only a root clash gives kk:t818's ground, and a clash of a production it speaks
            // of is held back by the run before it is grounded.
            Some(ConstructorGround::AnywhereCongruence) => {
                self.anywhere_clash
                    .get_or_insert((reason, crate::term::ValueReadings::default()));
            }
            // A clash with a member root of a ruled overload family is separated by that row
            // before it is grounded ([`Self::separated_by_overload_row`], whose leaf is `None`),
            // and no decomposition grounds on it. Were one held here, it would refute nothing
            // and ask nothing, which holds in every reading.
            Some(ConstructorGround::Unstated | ConstructorGround::OverloadMember { .. }) => {
                self.unstated_clash = true;
            }
            None | Some(ConstructorGround::WrittenAxiom | ConstructorGround::ReadingFree) => {
                return Err(reason);
            }
        }
        Ok(())
    }

    /// The refutation `reason` that the constructor-like `term` is none of the constructor-like
    /// `others`, from none of which it is syntactically equal: it rests on `term` being apart
    /// from each of them, the weakest of their grounds (`Term::constructor_like_ground`, which
    /// passes over a position apart only by a reading), and on
    /// every decomposition made above the pair, and is held back where that is short of every
    /// reading ([`Self::hold_back`]). A pair apart only by a reading (`absent_only_by_reading`)
    /// is not among `others`: the end of the match lifts it with its own ground.
    ///
    /// Where the subject's members all share one key header and hold no value whose separation
    /// rests on a reading (`one_header`), and `term` has that header, `term` is apart from each
    /// of them in every reading (`crate::term::has_key_header`: the header takes no
    /// decomposition short of every reading), so they are not walked.
    fn absent_from<'k>(
        &mut self,
        reason: FailReason,
        term: &Term,
        others: impl Iterator<Item = &'k Term>,
        one_header: bool,
    ) -> Result<(), FailReason> {
        let mut others = others.peekable();
        if one_header
            && !term.holds_reading_pair_value()
            && crate::term::has_key_header(term)
            && others
                .peek()
                .is_none_or(|other| crate::term::same_apart_skeleton(term, other))
        {
            return Err(reason);
        }
        let mut leaf = None;
        for other in others {
            leaf = ConstructorGround::weakest(leaf, term.constructor_like_ground(other));
            if leaf == Some(ConstructorGround::Unstated) {
                break;
            }
        }
        let ground = ConstructorGround::weakest(leaf, self.constructor_decomposed);
        self.hold_back(reason, ground)
    }

    /// The weakest ground of the free constructors' no confusion the refutation `reason` rests
    /// on (`head::ConstructorGround`): its clash of two roots
    /// (`ConstructorGround::of_differing_roots`), and every decomposition made before it
    /// (`constructor_decomposed`). Written no-confusion sentences, free constructors no
    /// sentence equates, and a constructor against an injection read nothing of kk:t396; nor
    /// does a clash an overload row separated (`overload_row`,
    /// [`Self::separated_by_overload_row`]), whose leaf rests on that row alone, though a
    /// decomposition above it still may. An absent key or element and a variable bound to two
    /// constructor-like terms are grounded where they are found ([`Self::absent_from`],
    /// [`Self::bind`]), which returns them only where their leaf holds in every reading.
    fn refutation_ground(
        &self,
        reason: &FailReason,
        overload_row: bool,
    ) -> Option<ConstructorGround> {
        let leaf = match reason {
            FailReason::DifferentSymbols(clash) if !overload_row => {
                ConstructorGround::of_differing_roots(clash.left(), clash.right())
            }
            _ => None,
        };
        ConstructorGround::weakest(leaf, self.constructor_decomposed)
    }

    /// Whether `subject`, an application whose root is not fixed, has a value that a written
    /// sentence states (it owes no definedness: no reading) or that a reading the decision then
    /// records gives: kk:t397-functional-attribute-alone's `functional-axiom` (a head whose one
    /// value rests on `functional{}()` alone, k-rust-a8's ruling Q2 of 2026-12-03), or else
    /// kk:t491-anywhere-production-value's `is-value` (a `value-production` head), so that the
    /// matcher asks its root forms against a free constructor's
    /// (`head::HeadClash::anywhere_forms`); `Some` of the readings it rests on. A plain anywhere
    /// head states no value (kk:t490, e1's application of a8's Q3 of 2026-12-03) and is
    /// deferred as before (`None`): whether the forms' apartness reaches a term that may denote
    /// nothing is asked of a8, not decided here (a precision gap, not a silent pick).
    fn open_production_valued(&self, subject: &Term) -> Option<crate::term::ValueReadings> {
        let TermKind::Application { symbol, .. } = subject.kind() else {
            return None;
        };
        let definition = self.definition?;
        let attributes = &symbol.attributes;
        if !attributes.owes_definedness() {
            symbol.note_definedness_trusted();
            Some(crate::term::ValueReadings::default())
        } else if attributes.one_value_rests_on_functional_axiom() {
            symbol.note_definedness_trusted();
            Some(crate::term::ValueReadings {
                functional_axiom: true,
                ..crate::term::ValueReadings::default()
            })
        } else if definition.is_value_production(&symbol.name) {
            Some(crate::term::ValueReadings {
                production_value: true,
                ..crate::term::ValueReadings::default()
            })
        } else {
            None
        }
    }

    /// Whether `left` and `right`, roots that differ, are a free constructor's application and
    /// an anywhere production's that kk:t818-kore-anywhere-apart (7) separates under
    /// `congruence-apart`: by disjoint classes of side roots
    /// (`head::anywhere_production_clash`, resting on nothing more) or, in one bounded class, by
    /// root forms ([`Self::anywhere_forms_apart`]). `Some(readings)` where they are apart,
    /// `readings` being the value readings the apartness rests on beside `congruence-apart`.
    fn anywhere_apart(&self, left: &Term, right: &Term) -> Option<crate::term::ValueReadings> {
        if crate::term::head::anywhere_production_clash(left, right) {
            Some(crate::term::ValueReadings::default())
        } else {
            self.anywhere_forms_apart(left, right)
        }
    }

    /// Whether the clash of `left` and `right` is a free constructor's application against an
    /// anywhere production's in the constructor's own class of side roots whose root forms are
    /// apart (`head::anywhere_forms_apart`; k-rust-a8's ruling of 2026-12-03 on
    /// kk:t818-kore-anywhere-apart (7), congruence-apart-one-level): the pair rests on the row's
    /// `congruence-apart` as one whose classes are disjoint does, and is held as that clash is.
    /// Read only with the definition, whose anywhere equations give the steps. `Some(readings)`
    /// where they are apart, `readings` being the value readings the apartness rests on beside
    /// `congruence-apart` (`term::ValueReadings`).
    fn anywhere_forms_apart(
        &self,
        left: &Term,
        right: &Term,
    ) -> Option<crate::term::ValueReadings> {
        self.definition.and_then(|definition| {
            crate::term::head::anywhere_forms_apart(
                left,
                right,
                definition.anywhere_steps(),
                self.sorts,
            )
        })
    }

    /// Whether `reason` is a clash of roots that an overload row separated (ruling a8, case (d)):
    /// one side an application, directly or under one injection, of a production of an overload
    /// family kk:t407-overload-uncovered rules, or of a constructor production overloading a
    /// function production (kk:t330-ovl-fun-ctor, [`Self::overloads_function`]). Such a
    /// `DifferentSymbols` clash is built past [`Self::separates_overloaded_roots`], or for two
    /// least productions past [`crate::open_point::separates_overload_family`]
    /// (`HeadClash::least_members`), each of which separates the pair only where the row's
    /// reading gives it (recording it, or under strict naming the point and deferring), so the
    /// refutation already rests on that row; or before the row, by a written no-confusion
    /// sentence of the two members (`HeadClash::stated_symbols`) or through their written lifts
    /// (`HeadClash::written_lifts`). Those rest on no reading of the row; a written-lifts clash
    /// that rests on kk:t396's reading is held back by match_one itself, with that ground, and
    /// never reaches here. Either way the leaf asks nothing more: the
    /// family's own sentences govern the production's value at uncovered arguments (at covered
    /// ones its overload equation evaluates it first, kk:t197-overload-ctor), and neither
    /// kk:t396 nor [`crate::term::head::UnvaluedHead`] is asked. A member of a family no row
    /// rules, separated with nothing read, is not one; nor is an overloaded constructor against
    /// an `anywhere{}()` symbol's application, a clash built without asking the family's row
    /// (`head::overloaded_constructor_against_anywhere_symbol`).
    fn separated_by_overload_row(&self, reason: &FailReason) -> bool {
        let FailReason::DifferentSymbols(clash) = reason else {
            return false;
        };
        let (left, right) = (clash.left(), clash.right());
        if crate::term::head::overloaded_constructor_against_anywhere_symbol(left, right) {
            return false;
        }
        ruled_overload_family(&[left, right]).is_some()
            || self.overloads_function(left)
            || self.overloads_function(right)
    }

    /// The end of a match refuted by `reason` under a reading taken (a hookless clash, a Float
    /// pair): the refutation rests also on every free-constructor decomposition made, so where
    /// one rests on `constructor{}()` alone it holds only under kk:t396's
    /// `constructors-unless-equated` (`constructor_decomposed`), and is otherwise undecided;
    /// where one rests on a no confusion that default states nothing of, it is undecided after
    /// the same ask (`ConstructorGround::separates`). It rests also on the decompositions within
    /// the terms of `lifts`, apart only by a reading below them: each is lifted to its terms
    /// with the reading taken, and the refutation holds only where every lifted route separates
    /// at its own ground (`definedness::reading_pair_apart_read`); a pair below a decomposition
    /// is apart on no more than the decomposition's ground gives.
    fn refuted_below_decompositions(
        &self,
        reason: FailReason,
        lifts: &[(Term, Term, ReadingPair)],
    ) -> (MatchResult, Bindings) {
        if !ConstructorGround::separates(self.constructor_decomposed)
            || !lifts.iter().all(|(left, right, pair)| {
                crate::definedness::reading_pair_apart_read(Some(self.sorts), left, right, *pair)
            })
        {
            return (
                MatchResult::Undecided(UndecidedReason::ConstructorAttribute),
                Bindings::Forced,
            );
        }
        (MatchResult::Failed(reason), Bindings::Forced)
    }

    /// A cell's injection `inj{C, Y}(c)` at its collection's sort `Y` against a collection
    /// (registry row `cell-below-its-collection`, decided `one-cell-collection`): the injection
    /// is the collection of the one instance `c`, so it is compared as that collection where the
    /// definition builds it, a kept pattern instance (its collection not built: a Map instance
    /// whose key the definition's key equation does not compute) matches a subject that is the
    /// one-instance collection of some instance at that instance, and every other such pair is
    /// left open. The roots alone, an injection's and a collection's, would refute it in every
    /// mode but `Evaluate`. `None` for every other pair.
    fn match_cell_injection_with_collection(
        &mut self,
        pattern: &Term,
        subject: &Term,
    ) -> Option<Result<(), FailReason>> {
        let definition = self.definition?;
        match (pattern.kind(), subject.kind()) {
            (
                TermKind::Injection {
                    source,
                    target,
                    term,
                },
                collection,
            ) if is_collection(collection) && definition.is_cell_collection_of(target, source) => {
                Some(match definition.one_instance_collection(target, term) {
                    Some(lifted) => {
                        self.enqueue(lifted, subject.clone());
                        Ok(())
                    }
                    None => match definition.sole_instance(target, subject) {
                        Some(instance) => {
                            self.enqueue(term.clone(), instance);
                            Ok(())
                        }
                        None => self.defer(pattern.clone(), subject.clone()),
                    },
                })
            }
            (
                collection,
                TermKind::Injection {
                    source,
                    target,
                    term,
                },
            ) if is_collection(collection) && definition.is_cell_collection_of(target, source) => {
                Some(match definition.one_instance_collection(target, term) {
                    Some(lifted) => {
                        self.enqueue(pattern.clone(), lifted);
                        Ok(())
                    }
                    None => self.defer(pattern.clone(), subject.clone()),
                })
            }
            _ => None,
        }
    }

    /// A range map's writing in the pattern against one in the subject
    /// ([`crate::builtin::range_map_writing`]): `.RangeMap`, `R r|-> V` and their concatenation,
    /// the terms a range map has. A writing denotes the map its parts describe, and two writings
    /// in another order or split may denote one map, so the pair is compared by the maps the two
    /// denote, never by the writings as terms: matched where the two are one ground term or
    /// denote one map, refuted where they denote different maps
    /// ([`crate::builtin::compare_range_maps`]). Two writings that split one binding into ranges
    /// differently are one map only under rangemap-contiguous-split-writing's `merged`: the pair
    /// is taken as matched and the reading asked when the match concludes
    /// ([`Matcher::split_writings`]). Neither shown, the pattern may match: a rule's
    /// left-hand side leaves the pair undecided ([`UndecidedReason::RangeMapWriting`]), so the
    /// step is indeterminate there and no state is taken as one no rule rewrites. Comparing the
    /// writings by their roots and arguments, or leaving the pair to a path condition, would
    /// split the step on an equation the solver reads with the writing's symbols uninterpreted,
    /// and keep a successor where the two maps differ although they do not. An equation's
    /// left-hand side and an implication's pattern go on to the arms below, which never refute
    /// such a pair (a function's application is no fixed root), and leave it to the equation
    /// scan or an obligation. `None` for every other pair.
    fn match_range_map_writings(
        &mut self,
        pattern: &Term,
        subject: &Term,
    ) -> Option<Result<(), FailReason>> {
        use crate::builtin::MapComparison;
        if !(crate::builtin::range_map_writing(pattern)
            && crate::builtin::range_map_writing(subject))
        {
            return None;
        }
        if pattern == subject && pattern.attributes().variables.is_empty() {
            return Some(Ok(()));
        }
        // A ground range map read here has no variable, so a match binds nothing.
        match crate::builtin::compare_range_maps(pattern, subject, Some(self.sorts)) {
            MapComparison::Same => Some(Ok(())),
            MapComparison::SplitApart => {
                self.split_writings
                    .get_or_insert_with(|| (pattern.clone(), subject.clone()));
                Some(Ok(()))
            }
            MapComparison::Different => Some(Err(FailReason::DifferentValues(
                pattern.clone(),
                subject.clone(),
            ))),
            MapComparison::Undecided if self.mode == MatchMode::Rewrite => Some(self.undecided(
                UndecidedReason::RangeMapWriting(pattern.clone(), subject.clone()),
            )),
            MapComparison::Undecided => None,
        }
    }

    fn match_one(&mut self, pattern: Term, subject: Term) -> Result<(), FailReason> {
        measure::bump(Counter::MatchingPairs);
        if self.mode == MatchMode::Implies && pattern == subject {
            return Ok(());
        }
        if self.mode == MatchMode::Evaluate && matches!(subject.kind(), TermKind::And(..)) {
            return self.defer(pattern, subject);
        }
        if self.mode == MatchMode::Evaluate
            && matches!(pattern.kind(), TermKind::And(..))
            && matches!(subject.kind(), TermKind::Variable(_))
        {
            return self.defer(pattern, subject);
        }
        if let TermKind::And(left, right) = pattern.kind() {
            self.enqueue(left.clone(), subject.clone());
            self.enqueue(right.clone(), subject);
            return Ok(());
        }
        if let TermKind::And(left, right) = subject.kind() {
            self.enqueue(pattern.clone(), left.clone());
            self.enqueue(pattern, right.clone());
            return Ok(());
        }
        // A written no-confusion sentence of two applications' symbols (form F2) is the text's
        // theory and decides the pair by itself, in every reading
        // (kk:t197-overload-ctor [ruling.kore] (3)): of an overload family's member, too, it is
        // read before any lift or kk:t407-overload-uncovered separation, which would ask a
        // reading the answer does not rest on (k-rust-a8's ruling of 2026-12-04 on OVERREC-8).
        if (self.overloaded_application(&pattern) || self.overloaded_application(&subject))
            && let Some(witness) = crate::term::head::Apart::of_stated_symbols(&pattern, &subject)
        {
            return Err(FailReason::DifferentSymbols(HeadClash::stated_symbols(
                witness, pattern, subject,
            )));
        }
        if let Some((lifted_pattern, lifted_subject, covered, lifts_written)) =
            self.resolve_overloads(&pattern, &subject)
        {
            // Two injections into one sort from sources with no common lower sort are apart by
            // kk:t401-inj-ctor-distinct (settled), its (2) as [ruling.kore] (6) reads it: no
            // element is in both, whatever their operands, so the pair is refuted by its sorts
            // alone, as [`Self::match_differing_injections`] refutes it, before the lift is
            // matched: neither the lift's match nor its refutation, nor any reading either would
            // ask, bears on it ([`Self::injections_apart_by_sorts`]). Past a tentative
            // decomposition a refutation refutes nothing ([`Matcher::tentative_arguments`]), and
            // the pair is left to the lift as before.
            if !self.tentative_arguments && self.injections_apart_by_sorts(&pattern, &subject) {
                return Err(FailReason::DifferentSorts(pattern, subject));
            }
            // The route through written sentences comes before any reading of the family's
            // separation: where each lift is a written overload axiom's instance and the common
            // production's one way is written (form F3), the two sides are apart wherever a pair
            // of the lifts' arguments is apart ([`Self::written_lifts_apart`]). Where some pair
            // is apart in every reading (the settled kk:t401-inj-ctor-distinct (1) or (2), a
            // written no-confusion sentence, or two free constructors no sentence equates), the
            // answer rests on no reading, so none is asked or recorded, in every scope
            // (k-rust-a8's rulings Q-O2 and Q-O3 (a) of 2026-12-04). Where the most apart pair is
            // apart only by kk:t396's `constructors-unless-equated`, the refutation rests on
            // that reading alone and is held back to the end of the match, which asks it
            // ([`Self::hold_back`]: recorded in a default scope, one stop in a strict one). The
            // weakest ground among the free-constructor decompositions above this pair counts
            // too (k-rust-a8's ruling Q-O3 (b)). Where the route leaves the pair undecided,
            // kk:t407-overload-uncovered's separation below is the fallback. Past a tentative
            // decomposition a refutation refutes nothing ([`Matcher::tentative_arguments`]).
            if !self.tentative_arguments && lifts_written {
                match self.written_lifts_apart(&lifted_pattern, &lifted_subject) {
                    WrittenLifts::Apart => {
                        return Err(FailReason::DifferentSymbols(HeadClash::written_lifts(
                            pattern, subject,
                        )));
                    }
                    WrittenLifts::ByConstructorReading => {
                        // Only this route's reading is recorded, not kk:t407-overload-uncovered's
                        // beside it, because t407 never decides this pair under another reading
                        // ([`Self::written_lifts_apart`]; k-rust-a8 accepted the argument on
                        // 2026-12-04). Where the two members share no covered argument,
                        // kk:t401-inj-ctor-distinct (2) settles the route first
                        // ([`WrittenLifts::Apart`] above). Where they share one, t407 needs the
                        // same t396 fact. If a change ever lets two routes decide one pair under
                        // DIFFERENT readings, they must be recorded as alternatives
                        // (`open_point::answer_either`), never just one: recording one alone
                        // would be a silent pick of the other route's parameter.
                        let ground = ConstructorGround::weakest(
                            Some(ConstructorGround::AttributeOnly),
                            self.constructor_decomposed,
                        );
                        return self.hold_back(
                            FailReason::DifferentSymbols(HeadClash::written_lifts(
                                pattern, subject,
                            )),
                            ground,
                        );
                    }
                    WrittenLifts::Open => {}
                }
            }
            // The lift is the overload equations' own statement, so a match of the lifted pair is
            // one in every reading of kk:t407-overload-uncovered. Its refutation separates two
            // productions of the family at the arguments the subject reduces to, which the more
            // specific side does not cover (kk:t407-overload-uncovered): it is made only where
            // the family's reading separates them, and the pair is left undecided elsewhere. Past
            // a tentative decomposition a refutation refutes nothing
            // ([`Matcher::tentative_arguments`]), so no answer rests on the separation and the
            // reading is not consulted.
            // The steps crossed are the two lifts alone: each side is its lift by those steps,
            // and the lifted pair's own refutation asked whatever it rests on (its decomposition
            // of the common production, its arguments' separations). Where both lifts are
            // written equations they change only which terms are compared: the refutation is the
            // nested one's, which asked every reading of apartness it rests on, and asks nothing
            // more (k-rust-a8's rulings Q43c, Q57 of 2026-12-04).
            if let Some(steps) = ruled_overload_family(&[&pattern, &subject]) {
                match self.compare_lifted(&lifted_pattern, &lifted_subject) {
                    LiftedComparison::Refuted(reason, decomposed) => {
                        // Where the nested refutation decomposed a ruled production no written
                        // sentence states one way, it rests on that production's injectivity
                        // too, which the nested run did not ask: the refutation asks the row for
                        // both, written lifts or not (k-rust-a8's ruling of 2026-12-04,
                        // OVLCLEAN-3: an equation states no injectivity).
                        let steps = match decomposed {
                            Some(decomposed) => crate::open_point::OverloadSteps {
                                written_decomposition: false,
                                ..steps & decomposed
                            },
                            None => crate::open_point::OverloadSteps {
                                written_decomposition: lifts_written,
                                ..steps
                            },
                        };
                        return if !self.tentative_arguments
                            && crate::open_point::separates_overload_family(steps)
                        {
                            Err(reason)
                        } else {
                            self.defer(pattern, subject)
                        };
                    }
                    // Two different least productions of one family, whose lifts the nested
                    // match leaves undecided (their common greater production is not
                    // decomposed): kk:t407-overload-uncovered governs every member of a family,
                    // least ones included, and separates the two by `overload-equal`'s
                    // distinctness, the family's reading asked as at any root separation (its
                    // closure under meets read from the family's classification). In a family
                    // closed under meets two least productions' argument sorts share no lower
                    // bound (a production at their meet would be below both), so no covered
                    // argument is common to them; elsewhere their terms may meet at arguments no
                    // production covers, and the policy leaves the pair undecided at the point
                    // (k-rust-a8's rulings of 2026-12-04 on OVERREC-8 and OVERREC-9).
                    LiftedComparison::Undecided
                        if self.least_members_of_one_family(&pattern, &subject) =>
                    {
                        let steps = crate::open_point::OverloadSteps {
                            written_decomposition: false,
                            ..steps
                        };
                        return if !self.tentative_arguments
                            && crate::open_point::separates_overload_family(steps)
                        {
                            Err(FailReason::DifferentSymbols(HeadClash::least_members(
                                pattern, subject,
                            )))
                        } else {
                            self.defer(pattern, subject)
                        };
                    }
                    LiftedComparison::Undecided | LiftedComparison::Other => {}
                }
            }
            // Comparing the lifted pair equates each lifted side with its own term through the
            // overload equation at covered arguments, which `distinct` denies of a constructor
            // production (kk:t197-overload-ctor, kk:t330-ovl-fun-ctor): a success rests on
            // those rows' reading `overload-equal`, taken when the match concludes. A lift
            // through a written step is its sentence's instance and gives no row.
            self.overload_lifts.extend(covered);
            self.enqueue(lifted_pattern, lifted_subject);
            return Ok(());
        }
        // A production against one it overloads, left unlifted because one side's role forbids
        // the lift (an uninterpreted general production, which heads the overload axioms): at
        // covered arguments the overload axiom makes the general's term the lesser's, so no
        // separation of the two productions refutes the pair, and it is left undecided
        // (k-rust-a8's ruling of 2026-12-04 on OVERREC-8: a general member with no lift is never
        // refuted by the family's separation alone).
        if self.related_by_overload_unlifted(&pattern, &subject) {
            return self.defer(pattern, subject);
        }
        if let TermKind::Variable(variable) = pattern.kind() {
            return self.match_variable(variable.clone(), pattern, subject);
        }
        if matches!(subject.kind(), TermKind::Variable(_)) {
            return self.defer(pattern, subject);
        }
        if let Some(result) = self.match_range_map_writings(&pattern, &subject) {
            return result;
        }
        if let Some(result) = self.match_cell_injection_with_collection(&pattern, &subject) {
            return result;
        }
        // Every arm below either compares the subject's root and arguments or refutes the pair
        // by the subject's root, so the subject is classified here as the value it denotes, and
        // not earlier: its oracle may run the instance-normal scan, which the pairs decided above
        // never need. For an equation-head subject application whose root is not fixed, an
        // equation may give some instance other arguments or another root. An uninterpreted
        // symbol likewise does not individuate its arguments or separate itself from other
        // roots. Each pair is left to the caller unless it is syntactically solved.
        let subject_head = classify_value(&subject, &mut self.normal_forms);
        if self.instance_application(&pattern, &subject, subject_head) {
            if self.instance_arm {
                return self.match_instance_arguments(&pattern, &subject, subject_head);
            }
            self.instance_candidate = true;
        }
        if let Head::Open(Open::EquationHead | Open::Uninterpreted) = subject_head {
            if pattern == subject {
                return Ok(());
            }
            // An open anywhere production against a free constructor of its bounded class: the
            // root forms close over every step an equation may take of any instance
            // (`head::HeadClash::anywhere_forms`), so where they are apart the pair is held as
            // a clash of fixed roots in that class is, deciding nothing until the match asks
            // `congruence-apart`. Only where the production's value is stated or given by a
            // reading the decision records ([`Matcher::open_production_valued`]), beside the
            // readings the forms' apartness rests on.
            if matches!(subject_head, Head::Open(Open::EquationHead))
                && let Some(own) = self.open_production_valued(&subject)
                && let Some(forms) = self.anywhere_forms_apart(&pattern, &subject)
            {
                self.anywhere_clash.get_or_insert((
                    FailReason::DifferentSymbols(crate::term::head::HeadClash::anywhere_forms(
                        pattern, subject,
                    )),
                    own.union(forms),
                ));
                return Ok(());
            }
            return self.defer(pattern, subject);
        }
        // An implication's subject whose root is fixed as an anywhere production's normal form,
        // against a free constructor's application: the root policy compares no such subject's
        // root there (Q7), but the pair is the one kk:t818-kore-anywhere-apart (7) decides, as it
        // does for a rule's pattern against a fixed root ([`Matcher::run`]) and for a subject whose
        // root is not fixed (above). Where the two are apart by root classes or by root forms
        // ([`Matcher::anywhere_apart`]), the pair is held as that clash is, deciding nothing until
        // the match asks `congruence-apart` (with the value readings the apartness rests on). The
        // forms close over every step an anywhere equation may take of any instance, so the
        // apartness relies on nothing the normal-form evidence states. Two sorts no instance
        // makes one are left to the policy, whose refutation rests on no reading.
        if self.mode == MatchMode::Implies
            && is_equation_head(subject_head)
            && sort_relation(&pattern.sort(), &subject.sort()) != SortRelation::Distinct
            && let Some(values) = self.anywhere_apart(&pattern, &subject)
        {
            self.anywhere_clash.get_or_insert((
                FailReason::DifferentSymbols(crate::term::head::HeadClash::anywhere_forms(
                    pattern, subject,
                )),
                values,
            ));
            return Ok(());
        }
        let facts = MatchedPair {
            definition: self.definition,
            pattern: &pattern,
            subject: &subject,
        };
        // A rule's pattern rooted in a ruled overload family, against a subject its roots may be
        // refuted from: the refutation is one step that needs both the pattern root's
        // classification (its rigidity may rest on kk:t397's `functional-axiom`) and the
        // separation of the two roots (kk:t407-overload-uncovered). The classification is done
        // provisionally, and its asks are put to the scope where the step is reached
        // ([`Matcher::refutes_roots_jointly`]), or before any other arm.
        let joint_route = self.mode == MatchMode::Rewrite
            && !self.tentative_arguments
            && matches!(pattern.kind(), TermKind::Application { .. })
            && ruled_overload_family(&[&pattern, &subject]).is_some();
        let (head, head_asks) = if joint_route {
            let (head, asks) = crate::open_point::provisionally(|| {
                pattern_head(self.mode, self.definition, &mut self.normal_forms, &pattern)
            });
            (head, Some(asks).filter(|asks| !asks.is_empty()))
        } else {
            (
                pattern_head(self.mode, self.definition, &mut self.normal_forms, &pattern),
                None,
            )
        };
        let mut policy = matcher_root_policy(self.mode, head, subject_head, &facts);
        // Only a refutation of an application pattern reaches the separation, past the arms for
        // `can_narrow_overload` and for distinct sorts, which settle the asks as here.
        let mut joint_head = None;
        if let Some(asks) = head_asks {
            // A refutation the pattern root read without its rigidity also gives (an
            // overloaded root against a rigid one, `Clash::OverloadFamily`) does not rest on that
            // rigidity: the refutation is the root read so, it asks nothing of the
            // classification, and only the separation is asked, in the scope, by
            // [`Matcher::conclude_roots`]. Recording the rigidity's reading there, or naming its
            // point in a strict stop, would name a point the answer does not use (k-rust-a8's
            // ruling (1) of 2026-12-04 on OVERREC-6). Only where the rigidity enters the
            // refutation (the root read without it is not refuted) is the step joint.
            // The same holds of every other answer of the roots: where the root read without
            // the rigidity gives the same policy (a decomposition of two applications of the
            // pattern's own symbol, or roots that decide nothing), the answer does not rest on
            // the classification, and its asks are dropped unrecorded (k-rust-a8's ruling (1)
            // of 2026-12-04 on OVERREC-7: a record holds exactly the readings the answer rests
            // on, everywhere).
            let unfixed = matcher_root_policy(
                self.mode,
                classify_pattern(PatternReading::UpToEquations, &pattern),
                subject_head,
                &facts,
            );
            let unfixed = match (policy, unfixed) {
                (RootPolicy::Refute(_), RootPolicy::Refute(_))
                | (RootPolicy::Decompose, RootPolicy::Decompose)
                | (RootPolicy::Undecided, RootPolicy::Undecided) => Some(unfixed),
                _ => None,
            };
            if let Some(unfixed) = unfixed {
                drop(asks);
                policy = unfixed;
            } else if matches!(policy, RootPolicy::Refute(_)) {
                joint_head = Some(asks);
            } else if !asks.record() {
                let head =
                    pattern_head(self.mode, self.definition, &mut self.normal_forms, &pattern);
                policy = matcher_root_policy(self.mode, head, subject_head, &facts);
            }
        }

        match (pattern.kind(), subject.kind()) {
            (
                TermKind::DomainValue {
                    sort: pattern_sort,
                    value: pattern_value,
                },
                TermKind::DomainValue {
                    sort: subject_sort,
                    value: subject_value,
                },
            ) => {
                if pattern_value != subject_value {
                    // Values whose separation rests on a reading (`head::ReadingPair`) are
                    // apart only under it, unless their sorts already are: hookless literals
                    // of different texts under sentence (a) of kk:t440-hookless-token-dv, the
                    // two zero tokens of a Float format under `written-sign`, and a pair with
                    // an above-range Float side under krust's pick `overflow-to-infinity` where
                    // it reads the two as different values (an above-range left-hand side
                    // against another subject), and under none where it reads them as one
                    // infinity.
                    let route = ReadingPair::of_domain_values(&pattern, &subject).filter(|_| {
                        sort_relation(pattern_sort, subject_sort) != SortRelation::Distinct
                    });
                    match route {
                        Some(pair) => {
                            self.reading_clash(
                                FailReason::DifferentValues(pattern, subject),
                                pair,
                                Vec::new(),
                            );
                            Ok(())
                        }
                        None => Err(FailReason::DifferentValues(pattern, subject)),
                    }
                } else {
                    match sort_relation(pattern_sort, subject_sort) {
                        SortRelation::Equal => Ok(()),
                        SortRelation::Distinct => Err(FailReason::DifferentSorts(pattern, subject)),
                        SortRelation::Open => {
                            self.undecided(UndecidedReason::OpenSorts(pattern, subject))
                        }
                    }
                }
            }
            (
                TermKind::Injection {
                    source: pattern_source,
                    target: pattern_target,
                    term: pattern_term,
                },
                TermKind::Injection {
                    source: subject_source,
                    target: subject_target,
                    ..
                },
            ) => {
                match sort_relation(pattern_target, subject_target) {
                    SortRelation::Equal => {}
                    SortRelation::Distinct => {
                        return Err(FailReason::DifferentSorts(pattern, subject));
                    }
                    SortRelation::Open => {
                        return self.undecided(UndecidedReason::OpenSorts(pattern, subject));
                    }
                }
                if pattern_source == subject_source {
                    self.match_subterms(
                        std::slice::from_ref(pattern_term),
                        ComparedSubject::of(subject_head, &subject),
                        false,
                    );
                    return Ok(());
                }
                self.match_differing_injections(pattern, subject)
            }
            (
                TermKind::Application {
                    sort_arguments: pattern_sorts,
                    arguments: pattern_arguments,
                    ..
                },
                TermKind::Application {
                    sort_arguments: subject_sorts,
                    arguments: subject_arguments,
                    ..
                },
            ) if matches!(policy, RootPolicy::Decompose) => {
                // A complete as-written instance suffices to apply an equation, preserving
                // simplifications over algebraic functions. Failure of this candidate, even
                // at a later binding conflict, says nothing about other algebraic instances.
                if self.mode == MatchMode::Evaluate
                    && matches!(
                        subject_head,
                        Head::Open(Open::Function {
                            refutable_arguments: false,
                            ..
                        })
                    )
                {
                    self.tentative_arguments = true;
                }
                // kk:t764-array-sort's pair, `arr(.List, 2, 0)` against `arr(ListItem(0), 2, 0)`:
                // apart only under `representations`, which the decided `rest` is not
                // (`open_point::separates_array_pair`). The refutation the decomposition would
                // make is kept for the end of the match, as one at two values apart only by a
                // reading is, which asks the point there.
                if crate::term::array_pair(&pattern, &subject) {
                    self.reading_clash(
                        FailReason::DifferentValues(pattern.clone(), subject.clone()),
                        ReadingPair::ArrayRepresentations,
                        Vec::new(),
                    );
                    return Ok(());
                }
                if pattern_arguments.len() != subject_arguments.len() {
                    return Err(FailReason::ArgumentLengthsDiffer(pattern, subject));
                }
                // A sort-parametric pattern `f{S}(..)` denotes its instances: against `f{T}(..)` it
                // is refuted only where no instance of `S` makes the symbols one.
                match sort_list_relation(pattern_sorts, subject_sorts) {
                    SortRelation::Equal => {}
                    SortRelation::Distinct => {
                        return Err(FailReason::DifferentSorts(pattern, subject));
                    }
                    SortRelation::Open => {
                        return self.undecided(UndecidedReason::OpenSorts(pattern, subject));
                    }
                }
                // Two applications of one production of a ruled overload family share an element
                // only at equal arguments by its injectivity at uncovered arguments
                // (kk:t407-overload-uncovered). Where the family's reading does not give it, the
                // arguments' match is a sufficient instance only: it binds what suffices, and a
                // refutation of the arguments refutes nothing. The reading is asked when the
                // match concludes ([`Matcher::conclude`]), so a nested refutation of a lift
                // ([`Matcher::compare_lifted`]) asks nothing of its own.
                // Where a written sentence states the production one way (form F3), the
                // decomposition asks nothing (`open_point::OverloadSteps::written_decomposition`):
                // the pair is decomposed as a free constructor's, and the bindings are forced.
                // Written overload steps alone do not give it (k-rust-a8's ruling of 2026-12-04,
                // OVLCLEAN-3).
                let mut overloaded = false;
                if pattern != subject
                    && let Some(steps) = ruled_overload_family(&[&pattern, &subject])
                    && !steps.written_decomposition
                {
                    if self.defers_overloaded_decomposition {
                        return self.defer(pattern, subject);
                    }
                    self.overloaded_decomposition = Some(
                        self.overloaded_decomposition
                            .map_or(steps, |earlier| earlier & steps),
                    );
                    self.overloaded_open
                        .extend(pattern.attributes().variables.iter().cloned());
                    overloaded = true;
                }
                self.match_subterms(
                    pattern_arguments,
                    ComparedSubject::of(subject_head, &subject),
                    overloaded,
                );
                Ok(())
            }
            (
                TermKind::List {
                    definition: left,
                    heads: left_heads,
                    rest: left_rest,
                },
                TermKind::List {
                    definition: right,
                    heads: right_heads,
                    rest: right_rest,
                },
            ) if left == right => self.match_lists(
                left.clone(),
                left_heads,
                left_rest.clone(),
                right_heads,
                right_rest.clone(),
            ),
            (
                TermKind::Set {
                    definition: left,
                    elements: left_elements,
                    rest: left_rest,
                },
                TermKind::Set {
                    definition: right,
                    elements: right_elements,
                    rest: right_rest,
                },
            ) if left == right => self.match_sets(
                left.clone(),
                left_elements,
                left_rest.clone(),
                right_elements,
                right_rest.clone(),
            ),
            (
                TermKind::Map {
                    definition: left,
                    entries: left_entries,
                    rest: left_rest,
                },
                TermKind::Map {
                    definition: right,
                    entries: right_entries,
                    rest: right_rest,
                },
            ) if left == right => {
                if !self.queue.0.is_empty() {
                    self.map_queue.push_back((pattern, subject));
                    Ok(())
                } else {
                    self.match_maps(
                        left.clone(),
                        left_entries,
                        left_rest.clone(),
                        &subject,
                        right_entries,
                        right_rest.clone(),
                    )
                }
            }
            (left, right) if same_collection_category(left, right) => {
                if collection_definition_matches(left, right) {
                    self.defer(pattern, subject)
                } else {
                    Err(FailReason::DifferentSorts(pattern, subject))
                }
            }
            (TermKind::Injection { .. }, right)
                if self.mode == MatchMode::Evaluate && is_collection(right) =>
            {
                self.defer(pattern, subject)
            }
            (left, TermKind::Injection { .. })
                if self.mode == MatchMode::Evaluate && is_collection(left) =>
            {
                self.defer(pattern, subject)
            }
            // The pair is left undecided whatever the roots' policy, so the answer rests on no
            // classification of the pattern root, and its asks are dropped unrecorded (k-rust-a8's
            // ruling (1) of 2026-12-04 on OVERREC-7).
            (_, _) if self.can_narrow_overload(&pattern, &subject) => {
                drop(joint_head.take());
                self.defer(pattern, subject)
            }
            _ => {
                if let Some(asks) = joint_head.take() {
                    match self.refutes_roots_jointly(asks, &policy, &pattern, &subject) {
                        JointRefutation::Refuted(clash) => {
                            return Err(FailReason::DifferentSymbols(
                                clash.between(pattern, subject),
                            ));
                        }
                        JointRefutation::Deferred => return self.defer(pattern, subject),
                        JointRefutation::Settled => {}
                        JointRefutation::Unsettled => {
                            let head = pattern_head(
                                self.mode,
                                self.definition,
                                &mut self.normal_forms,
                                &pattern,
                            );
                            policy = matcher_root_policy(
                                self.mode,
                                head,
                                subject_head,
                                &MatchedPair {
                                    definition: self.definition,
                                    pattern: &pattern,
                                    subject: &subject,
                                },
                            );
                        }
                    }
                }
                self.conclude_roots(policy, pattern, subject)
            }
        }
    }

    /// The pair's answer by the root policy `policy`, past every arm that compares the pair by
    /// its kind.
    fn conclude_roots(
        &mut self,
        policy: RootPolicy,
        pattern: Term,
        subject: Term,
    ) -> Result<(), FailReason> {
        match policy {
            // Two roots of distinct sorts (no sort variable lets them be one): a
            // substitution keeps every term's sort, so no instance of the pattern is the
            // subject, whatever the roots are. The failure rests on the sorts alone, as at
            // two domain values or two injections of distinct sorts, and on no reading:
            // kk:t396-ctor-attribute-alone states nothing across sorts (t396 (6)), and does
            // not need to.
            RootPolicy::Refute(_)
                if sort_relation(&pattern.sort(), &subject.sort()) == SortRelation::Distinct =>
            {
                Err(FailReason::DifferentSorts(pattern, subject))
            }
            // Separating an application of an overloaded production from another root is
            // `overload-equal`'s distinctness at uncovered arguments
            // (kk:t407-overload-uncovered), made only where the family's reading separates them.
            // No reading of it separates an overloaded constructor from an `anywhere{}()`
            // symbol's application: that clash is built without asking the family's row, and
            // `run` holds it as an unstated apartness.
            RootPolicy::Refute(_)
                if !crate::term::head::overloaded_constructor_against_anywhere_symbol(
                    &pattern, &subject,
                ) && !self.separates_overloaded_roots(&pattern, &subject) =>
            {
                self.defer(pattern, subject)
            }
            RootPolicy::Refute(clash) => Err(FailReason::DifferentSymbols(
                clash.between(pattern, subject),
            )),
            RootPolicy::Decompose | RootPolicy::Undecided => {
                if list_update_cannot_match(&pattern, &subject) {
                    Err(FailReason::DifferentValues(pattern, subject))
                } else {
                    self.defer(pattern, subject)
                }
            }
        }
    }

    /// The root refutation of `pattern` against `subject` under `policy`, a refutation computed
    /// from the pattern root classified provisionally, whose asks are `head`: one step that
    /// needs every point the classification and the separation of the two roots asked
    /// ([`Matcher::separates_overloaded_roots`], also done provisionally). A point a later step
    /// asks is no ask of this one. Reached only where the refutation rests on the root's
    /// classification: the root read without what the classification asked is not refuted
    /// (`match_one`); elsewhere the classification is no ask of the step.
    ///
    /// - Where the scope takes every reading both asked (a default-mode run), they are recorded,
    ///   and the pair is refuted where the separation holds and left undecided where not.
    /// - In a strict run the step stops once, at the joint set of the points it asked: it needs
    ///   a reading of each, not of any one ([`crate::open_point::PendingReads::stop_jointly`]).
    ///   The pair is left undecided.
    /// - Where the refutation is the distinct sorts', it rests on the sorts alone: nothing is
    ///   asked, and the classification's asks are dropped.
    /// - Where it is that of an overloaded constructor against an `anywhere{}()` symbol's
    ///   application, no separation is asked; the classification's asks are put to the scope as
    ///   any other arm puts them.
    /// - Elsewhere (an ask the work left undecided, a withholding scope) nothing is asked, and
    ///   the caller classifies the root again in the scope, which asks each point as it meets it.
    fn refutes_roots_jointly(
        &self,
        head: crate::open_point::PendingReads,
        policy: &RootPolicy,
        pattern: &Term,
        subject: &Term,
    ) -> JointRefutation {
        let RootPolicy::Refute(clash) = policy else {
            return Self::settled(head);
        };
        // Two roots of distinct sorts are refuted by the sorts alone, whatever the roots are
        // ([`Matcher::conclude_roots`]): the refutation does not rest on the classification,
        // whose asks are dropped unrecorded (k-rust-a8's ruling (1) of 2026-12-04 on OVERREC-7).
        if sort_relation(&pattern.sort(), &subject.sort()) == SortRelation::Distinct {
            drop(head);
            return JointRefutation::Settled;
        }
        if crate::term::head::overloaded_constructor_against_anywhere_symbol(pattern, subject) {
            return Self::settled(head);
        }
        let (separates, separation) =
            crate::open_point::provisionally(|| self.separates_overloaded_roots(pattern, subject));
        let asks = head.join(separation);
        if asks.stop_jointly() {
            JointRefutation::Deferred
        } else if asks.record() {
            if separates {
                JointRefutation::Refuted(*clash)
            } else {
                JointRefutation::Deferred
            }
        } else {
            JointRefutation::Unsettled
        }
    }

    /// The classification's asks `head` put to the scope where no separation is asked.
    fn settled(head: crate::open_point::PendingReads) -> JointRefutation {
        if head.record() {
            JointRefutation::Settled
        } else {
            JointRefutation::Unsettled
        }
    }

    /// Whether `pattern` and `subject` are applications of one symbol that the root policy
    /// leaves open, so that only an instance of the pattern may be found by their arguments: in
    /// `Rewrite` mode a function (or a function-typed symbol without `function{}()`, such as a
    /// kompile overload production, declared `functional` and `injective`), whose left-hand
    /// side is otherwise not compared by its root; in `Evaluate` mode the latter alone, since an
    /// equation's left-hand side is already compared by arguments with an application of a
    /// declared function. Neither is free, so the arguments are those of one instance, never of
    /// every value the subject denotes: krust reads no injectivity from `injective{}()`
    /// (kk:t493 does not reach a function without `anywhere`; elsewhere its unique-output
    /// states one value per application, not that equal applications have equal arguments).
    /// An `Implies`
    /// pattern is left as it is.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn instance_application(&self, pattern: &Term, subject: &Term, subject_head: Head<'_>) -> bool {
        let same_symbol = matches!(
            (pattern.kind(), subject.kind()),
            (
                TermKind::Application { symbol: left, .. },
                TermKind::Application { symbol: right, .. },
            ) if left.name == right.name
        );
        same_symbol
            && match self.mode {
                MatchMode::Rewrite => matches!(
                    subject_head,
                    Head::Open(Open::Function { .. } | Open::Uninterpreted)
                ),
                MatchMode::Evaluate => matches!(subject_head, Head::Open(Open::Uninterpreted)),
                MatchMode::Implies => false,
            }
    }

    /// Compare an [`Matcher::instance_application`] pair by its arguments, as one instance of
    /// the pattern: the bindings suffice and are not forced ([`Matcher::tentative_arguments`]),
    /// so a clash under them refutes nothing.
    fn match_instance_arguments(
        &mut self,
        pattern: &Term,
        subject: &Term,
        subject_head: Head<'_>,
    ) -> Result<(), FailReason> {
        self.tentative_arguments = true;
        let (
            TermKind::Application {
                sort_arguments: pattern_sorts,
                arguments: pattern_arguments,
                ..
            },
            TermKind::Application {
                sort_arguments: subject_sorts,
                arguments: subject_arguments,
                ..
            },
        ) = (pattern.kind(), subject.kind())
        else {
            unreachable!("an instance pair is a pair of applications")
        };
        if self.instance_head.is_none()
            && let TermKind::Application { symbol, .. } = subject.kind()
        {
            self.instance_head = Some(symbol.name.clone());
        }
        collect_open_instance_variables(pattern, &mut self.instance_open);
        if pattern_arguments.len() != subject_arguments.len()
            || sort_list_relation(pattern_sorts, subject_sorts) != SortRelation::Equal
        {
            return self.defer(pattern.clone(), subject.clone());
        }
        self.match_subterms(
            pattern_arguments,
            ComparedSubject::of(subject_head, subject),
            false,
        );
        Ok(())
    }

    /// Pair the immediate subterms of a pattern with those of a subject with the same root,
    /// the one place the matcher replaces a pair by pairs of subterms: the arguments of two
    /// applications of one symbol that the root policy decomposes, or the operands of two
    /// injections with the same sorts. `subject` says why the subject's subterms are the ones
    /// to compare. An instance-normal subject passes its normality on to its subterms.
    /// `overloaded` says the two are applications of one production of a ruled overload family
    /// whose injectivity the family's row gives ([`Matcher::overloaded_decomposition`]).
    fn match_subterms(
        &mut self,
        pattern_subterms: &[Term],
        subject: ComparedSubject<'_>,
        overloaded: bool,
    ) {
        if let ComparedSubject::Fixed(_) = subject
            && let TermKind::Application {
                symbol, arguments, ..
            } = subject.term().kind()
            && !arguments.is_empty()
            && symbol.attributes.head_role() == HeadRole::FreeConstructor
        {
            let ground = Some(ConstructorGround::of_decomposition(symbol));
            self.constructor_decomposed = self.constructor_decomposed.max(ground);
            if !overloaded {
                self.decomposed_outside_overloads = self.decomposed_outside_overloads.max(ground);
            }
        }
        let subject = subject.term();
        self.normal_forms.inherit(subject);
        let subject_subterms = match subject.kind() {
            TermKind::Application { arguments, .. } => arguments.as_slice(),
            TermKind::Injection { term, .. } => std::slice::from_ref(term),
            _ => unreachable!("only applications and injections are compared by their subterms"),
        };
        for (pattern, subject) in pattern_subterms.iter().zip(subject_subterms) {
            self.enqueue(pattern.clone(), subject.clone());
        }
    }

    /// Whether `pattern` and `subject` are injections into one sort from different sources with
    /// no common lower sort in the text's subsort order, neither below the other: then no
    /// element is in both (kk:t401-inj-ctor-distinct (2), settled, as its [ruling.kore] (6)
    /// reads it), whatever their operands denote. The test [`Self::match_differing_injections`]
    /// refutes such a pair by. Never where the text declares several `sortInjection{}()`
    /// symbols: which of them t401's convention is about is unstated, with no reading
    /// (kk:t841-several-sort-injections [ruling] (4)), so nothing holds the two apart.
    fn injections_apart_by_sorts(&self, pattern: &Term, subject: &Term) -> bool {
        if self.sorts.several_sort_injections() {
            return false;
        }
        let (
            TermKind::Injection {
                source: pattern_source,
                target: pattern_target,
                ..
            },
            TermKind::Injection {
                source: subject_source,
                target: subject_target,
                ..
            },
        ) = (pattern.kind(), subject.kind())
        else {
            return false;
        };
        pattern_source != subject_source
            && matches!(
                sort_relation(pattern_target, subject_target),
                SortRelation::Equal
            )
            && matches!(
                self.sorts.order(pattern_source, subject_source),
                SortOrder::Incomparable
            )
            && !self
                .sorts
                .meets_cell_collection(pattern_source, subject_source)
            && self.sorts.known_overlap(pattern_source, subject_source) == Some(false)
    }

    /// How two overload lifts, each the instance of a written overload axiom
    /// ([`Matcher::resolve_overloads`]), are apart through written sentences: both must be
    /// applications of one production that a written sentence states one way (form F3,
    /// [`crate::term::head::SameApplication::of_stated_one_way`]: its applications are disjoint
    /// wherever a pair of their arguments is), and then they are as apart as their most apart
    /// argument pair ([`Self::lift_arguments_apart`]). Each lift equals its side by its written
    /// axiom, so the sides are as disjoint as the lifts.
    ///
    /// Only a written one way counts: `constructor{}()` states nothing of a production that
    /// heads an overload axiom's left side, and `injective{}()` there is kk:t493's reading, so
    /// neither is read here (k-rust-a8's ruling Q-O2 of 2026-12-04). A written F3 beside the
    /// overload axioms may leave the text with no model (kk:t836-written-facts-no-denotation
    /// (g)); that is the whole text's check, not this one.
    ///
    /// Where the route is apart only by kk:t396's reading ([`WrittenLifts::ByConstructorReading`]),
    /// the answer rests on that reading alone, and kk:t407-overload-uncovered's separation is no
    /// alternative to it, because t407 never decides such a pair without the same reading
    /// (krs/semantics/kore/texts/t407-overload-uncovered/entry.toml:64, `overload-equal`). The
    /// two lifted members are different productions P and Q of one family:
    ///
    /// - Where their argument sorts share no lower bound, which is the only case where t407
    ///   separates them at every argument (no argument is covered by both), some position has
    ///   two argument sorts with no common lower sort. Neither of those sorts is the common
    ///   production's sort at that position, which is above both, so both lifted arguments there
    ///   are injections from sources with no common lower sort. kk:t401-inj-ctor-distinct (2)
    ///   (settled) holds them apart, the route is [`WrittenLifts::Apart`], and no reading is
    ///   asked.
    /// - Where their argument sorts share a lower bound (the family then has a production R at
    ///   their meet if it is closed under meets), at arguments both cover the two sides are R's
    ///   terms. `overload-equal` says nothing of R against R ("P = Q is out"), so separating them
    ///   there rests on R's injectivity and on the argument pair's own distinctness. For a pair
    ///   of free roots that distinctness is kk:t396's reading, the route's own.
    ///
    /// So either t396 is not needed at all, or t407 needs it too, and the reading is recorded
    /// alone (k-rust-a8's ruling Q-O3 (b) of 2026-12-04: one route deciding records that one
    /// alone; k-rust-a8 accepted this argument the same day, superseding Q-O3 (b)'s
    /// alternatives).
    fn written_lifts_apart(&self, pattern: &Term, subject: &Term) -> WrittenLifts {
        let Some(same) = crate::term::head::SameApplication::of_stated_one_way(pattern, subject)
        else {
            return WrittenLifts::Open;
        };
        same.pairs()
            .map(|(left, right)| self.lift_arguments_apart(left, right))
            .min()
            .unwrap_or(WrittenLifts::Open)
    }

    /// How a pair of two overload lifts' arguments, `left` and `right`, is apart for
    /// [`Self::written_lifts_apart`]. The pair is [`WrittenLifts::Apart`], in every reading,
    /// when one of these holds:
    ///
    /// - kk:t401-inj-ctor-distinct (2), settled
    ///   (krs/semantics/kore/texts/t401-inj-ctor-distinct/entry.toml:15): two injections from
    ///   sources with no common lower sort ([`Self::injections_apart_by_sorts`]);
    /// - t401 (1), settled (entry.toml:14): an application of a constructor production its scope
    ///   selects, which carries no overload, against an injection into its result sort
    ///   ([`crate::term::head::Apart::of_convention_injection`]);
    /// - a written no-confusion sentence of the two roots' symbols, form F2
    ///   ([`crate::term::head::Apart::of_stated_symbols`]), which the text states in every
    ///   reading (k-rust-a8's ruling Q-O3 (a) of 2026-12-04);
    /// - two different free constructors that every reading of kk:t396-ctor-attribute-alone
    ///   holds apart (`ConstructorGround::ReadingFree`;
    ///   krs/semantics/kore/texts/t396-ctor-attribute-alone/entry.toml:24, "Where no sentence
    ///   stands against it, it holds"). That takes three things, each checked: both carry
    ///   `constructor{}()` and their terms are of one sort (`ConstructorGround::of_clash`'s
    ///   `carries`, `of_constructor_clash`'s sort test; a bare `assoc{}()`/`comm{}()` production
    ///   carries none, t396 (6)); neither is a member of an overload family (the
    ///   `overloaded_application` test here); and no equation of the theory, written or added by
    ///   a convention, heads either or equates it with a variable of its sort
    ///   (`SymbolAttributes::constructor_equated`, `unit_law` for kk:t100-ctor-unit's unit law,
    ///   `equated_with_variable`; a simplification equates nothing, kk:t217-simp-ens).
    ///
    /// Two such roots that only t396's `constructors-unless-equated` holds apart
    /// (`ConstructorGround::AttributeOnly`: a written sentence equates one of them with a
    /// variable of its sort) are [`WrittenLifts::ByConstructorReading`]. When the injections'
    /// sources share a lower sort (t401 (3)), the images meet. A member of an overload family is
    /// governed by kk:t407-overload-uncovered, not by kk:t396. Any other root t396 says nothing
    /// of, or says nothing of under its default (`ConstructorGround::DefaultStatesNothing`,
    /// `Unstated`, `AnywhereCongruence`), decides nothing. Those pairs are [`WrittenLifts::Open`].
    fn lift_arguments_apart(&self, left: &Term, right: &Term) -> WrittenLifts {
        use crate::term::head::{Apart, ConstructorGround};
        if self.injections_apart_by_sorts(left, right)
            || Apart::of_convention_injection(left, right).is_some()
            || Apart::of_stated_symbols(left, right).is_some()
        {
            return WrittenLifts::Apart;
        }
        let (
            TermKind::Application {
                symbol: left_symbol,
                ..
            },
            TermKind::Application {
                symbol: right_symbol,
                ..
            },
        ) = (left.kind(), right.kind())
        else {
            return WrittenLifts::Open;
        };
        if left_symbol.name == right_symbol.name
            || self.overloaded_application(left)
            || self.overloaded_application(right)
        {
            return WrittenLifts::Open;
        }
        match ConstructorGround::of_differing_roots(left, right) {
            Some(ConstructorGround::WrittenAxiom | ConstructorGround::ReadingFree) => {
                WrittenLifts::Apart
            }
            Some(ConstructorGround::AttributeOnly) => WrittenLifts::ByConstructorReading,
            _ => WrittenLifts::Open,
        }
    }

    fn match_differing_injections(
        &mut self,
        pattern: Term,
        subject: Term,
    ) -> Result<(), FailReason> {
        let (
            TermKind::Injection {
                source: pattern_source,
                term: pattern_term,
                ..
            },
            TermKind::Injection {
                source: subject_source,
                term: subject_term,
                ..
            },
        ) = (pattern.kind(), subject.kind())
        else {
            unreachable!()
        };
        let (pattern_is_subsort, subject_is_subsort) =
            match self.sorts.order(pattern_source, subject_source) {
                SortOrder::Below => (true, false),
                SortOrder::Above => (false, true),
                SortOrder::Incomparable => (false, false),
                SortOrder::Undecided(error) => {
                    return self.undecided(UndecidedReason::Subsorting(error));
                }
            };
        if !pattern_is_subsort && !subject_is_subsort {
            // Where the text declares several `sortInjection{}()` symbols, which of them the
            // conventions of kk:t399-inj-coherence-convention and kk:t401-inj-ctor-distinct are
            // about is unstated, with no reading (kk:t841-several-sort-injections [ruling] (4)):
            // no sentence parts the two injections, nor makes a common value the injection of a
            // common subsort's value, so the pair may share an element and is left open, asking
            // nothing ([`SortGraph::several_sort_injections`]).
            if self.sorts.several_sort_injections() {
                return self.defer(pattern, subject);
            }
            let overlap = self.sorts.known_overlap(pattern_source, subject_source);
            if self.mode == MatchMode::Evaluate && overlap == Some(true) {
                match self.lower_normalized_overload_to_sort(subject_term, pattern_source) {
                    OverloadLowering::Lowered(lowered) => {
                        self.enqueue(pattern_term.clone(), lowered);
                        return Ok(());
                    }
                    OverloadLowering::Impossible => {
                        return Err(FailReason::DifferentSorts(
                            pattern_term.clone(),
                            subject_term.clone(),
                        ));
                    }
                    OverloadLowering::Indeterminate => {}
                }
            }
            // A cell collection's instance against a sort sharing a value with the collection:
            // under the registry row `cell-below-its-collection` the instance's injection is the
            // collection's injection of its one-instance collection, which may be the other
            // operand's value whatever its root ([`SortGraph::meets_cell_collection`]).
            if self
                .sorts
                .meets_cell_collection(pattern_source, subject_source)
            {
                return self.defer(pattern, subject);
            }
            // Neither source is below the other on any instance of their sort variables, so a
            // common value is the injection of a value of a common subsort. A constructor-like
            // operand, built by a constructor of its own sort, is no such injection.
            let constructor_like =
                has_constructor_like_top(pattern_term) || has_constructor_like_top(subject_term);
            return match overlap {
                Some(true) if !constructor_like => self.defer(pattern, subject),
                Some(_) => Err(FailReason::DifferentSorts(
                    pattern_term.clone(),
                    subject_term.clone(),
                )),
                None if constructor_like => Err(FailReason::DifferentSorts(
                    pattern_term.clone(),
                    subject_term.clone(),
                )),
                // Whether the sources have a common subsort depends on a sort variable, or on a
                // sort the order does not know: `known_overlap` does not decide it.
                None => self.undecided(UndecidedReason::OpenSorts(pattern, subject)),
            };
        }
        // A cell below its collection (registry row `cell-below-its-collection`, decided
        // `one-cell-collection`, kk:t260-cell-collection-subsort): `inj{C, Y}(c)` is the collection
        // of the one instance `c`, so the operand at the instance sort is compared, as that
        // collection, with the other at the collection's sort. Where the collection is not built
        // (a Map instance whose key no constructor shows) the pair is left open, not refuted.
        if let Some(definition) = self.definition {
            if pattern_is_subsort
                && definition.is_cell_collection_of(subject_source, pattern_source)
            {
                return match definition.one_instance_collection(subject_source, pattern_term) {
                    Some(lifted) => {
                        self.enqueue(lifted, subject_term.clone());
                        Ok(())
                    }
                    // The pattern's instance builds no collection (a Map instance whose key no
                    // constructor shows): it matches a subject that is the one-instance
                    // collection of some instance at that instance.
                    None => match definition.sole_instance(subject_source, subject_term) {
                        Some(instance) => {
                            self.enqueue(pattern_term.clone(), instance);
                            Ok(())
                        }
                        None => self.defer(pattern, subject),
                    },
                };
            }
            if subject_is_subsort
                && definition.is_cell_collection_of(pattern_source, subject_source)
            {
                return match definition.one_instance_collection(pattern_source, subject_term) {
                    Some(lifted) => {
                        self.enqueue(pattern_term.clone(), lifted);
                        Ok(())
                    }
                    None => self.defer(pattern, subject),
                };
            }
        }
        if pattern_is_subsort && self.may_be_injected_from(subject_term, pattern_source) {
            let pattern_term =
                Term::injection(*pattern_source, *subject_source, pattern_term.clone());
            debug_assert_eq!(pattern_term.sort(), subject_term.sort());
            // A rewrite rule's pattern is compared as written with an operand whose root is
            // fixed, or residual as in `matcher_root_policy`.
            if self.mode == MatchMode::Rewrite
                && matches!(
                    classify_value(subject_term, &mut self.normal_forms),
                    Head::Fixed(_) | Head::Residual
                )
            {
                self.enqueue(pattern_term, subject_term.clone());
                return Ok(());
            }
            return self.defer(pattern_term, subject_term.clone());
        }
        if subject_is_subsort {
            if let TermKind::Variable(variable) = pattern_term.kind() {
                return self.bind(
                    variable.clone(),
                    Term::injection(*subject_source, *pattern_source, subject_term.clone()),
                );
            }
            if self.may_be_injected_from(pattern_term, subject_source) {
                let subject_term =
                    Term::injection(*subject_source, *pattern_source, subject_term.clone());
                debug_assert_eq!(pattern_term.sort(), subject_term.sort());
                if self.mode == MatchMode::Rewrite
                    && matches!(
                        classify_pattern(PatternReading::AsWritten, pattern_term),
                        Head::Fixed(_) | Head::Residual
                    )
                {
                    self.enqueue(pattern_term.clone(), subject_term);
                    return Ok(());
                }
                return self.defer(pattern_term.clone(), subject_term);
            }
            // A conjunction (an `as` pattern `\and(P, A)`) matches the lifted subject when each
            // conjunct does, which `match_one` decomposes: `inj{S,T}(s)` is `inj{P,T}(inj{S,P}(s))`.
            if matches!(pattern_term.kind(), TermKind::And(..)) {
                self.enqueue(
                    pattern_term.clone(),
                    Term::injection(*subject_source, *pattern_source, subject_term.clone()),
                );
                return Ok(());
            }
        }
        Err(FailReason::DifferentSorts(pattern, subject))
    }

    /// Lower a normalized overloaded application to a requested overlapping sort.
    ///
    /// This is the inverse of [`OverloadView::lift`]. It is deliberately restricted to terms
    /// which are concrete after normalization: variables and ordinary functions keep the result
    /// indeterminate instead of being guessed into a lesser overload.
    fn lower_normalized_overload_to_sort(
        &mut self,
        term: &Term,
        target: &Sort,
    ) -> OverloadLowering {
        let source = term.sort();
        if &source == target {
            return OverloadLowering::Lowered(term.clone());
        }
        match self.sorts.check_subsort(&source, target) {
            Ok(true) => {
                return OverloadLowering::Lowered(Term::injection(source, *target, term.clone()));
            }
            Err(_) => return OverloadLowering::Indeterminate,
            Ok(false) => {}
        }
        if let TermKind::Injection {
            source: inner_source,
            term: inner,
            ..
        } = term.kind()
        {
            if inner_source == target {
                return OverloadLowering::Lowered(inner.clone());
            }
            return self.lower_normalized_overload_to_sort(inner, target);
        }

        let Some(definition) = self.definition else {
            return OverloadLowering::Indeterminate;
        };
        let TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } = term.kind()
        else {
            // A domain value or a collection: no equation changes the sort of its value, so a
            // concrete one is not an injection from `target`.
            return self.no_lowering(term);
        };

        // A lower production would replace this root with one whose arguments can
        // be compared. An uninterpreted application supplies no such decomposition.
        if matches!(
            symbol.attributes.head_role(),
            HeadRole::Uninterpreted | HeadRole::Plain
        ) {
            return OverloadLowering::Indeterminate;
        }

        let candidates = definition.overloads().overloaded_by(&symbol.name);
        let mut lowered = Vec::new();
        let mut indeterminate = Vec::new();
        for candidate_name in candidates {
            let Some(candidate) = definition.symbols().get(&candidate_name) else {
                indeterminate.push(candidate_name);
                continue;
            };
            let Some(result_sort) = instantiated_symbol_sort(candidate, sort_arguments) else {
                indeterminate.push(candidate.name.clone());
                continue;
            };
            match self.sorts.check_subsort(&result_sort, target) {
                Ok(false) if &result_sort != target => continue,
                Err(_) => {
                    indeterminate.push(candidate.name.clone());
                    continue;
                }
                Ok(_) => {}
            }
            if candidate.argument_sorts.len() != arguments.len() {
                indeterminate.push(candidate.name.clone());
                continue;
            }
            let Some(parameters) = symbol_parameters(candidate, sort_arguments) else {
                indeterminate.push(candidate.name.clone());
                continue;
            };
            let mut candidate_arguments = Vec::with_capacity(arguments.len());
            let mut candidate_impossible = false;
            let mut candidate_indeterminate = false;
            for (argument, expected) in arguments.iter().zip(&candidate.argument_sorts) {
                let expected = substitute_sort_parameters(expected, &parameters);
                match self.lower_normalized_overload_to_sort(argument, &expected) {
                    OverloadLowering::Lowered(argument) => candidate_arguments.push(argument),
                    OverloadLowering::Impossible => {
                        candidate_impossible = true;
                        break;
                    }
                    OverloadLowering::Indeterminate => {
                        candidate_indeterminate = true;
                        candidate_impossible = true;
                        break;
                    }
                }
            }
            if candidate_indeterminate {
                indeterminate.push(candidate.name.clone());
            }
            if candidate_impossible {
                continue;
            }
            let application =
                Term::application(candidate.clone(), *sort_arguments, candidate_arguments);
            let candidate_sort = application.sort();
            let application = if &candidate_sort == target {
                application
            } else {
                Term::injection(candidate_sort, *target, application)
            };
            lowered.push((candidate.name.clone(), application));
        }
        let minimal = lowered
            .iter()
            .filter(|(candidate, _)| {
                !lowered.iter().any(|(lesser, _)| {
                    candidate != lesser && definition.overloads().is_overloading(candidate, lesser)
                })
            })
            .collect::<Vec<_>>();
        if let Some((_, first)) = minimal.first()
            && minimal.iter().all(|(_, term)| term == first)
            && indeterminate.iter().all(|candidate| {
                minimal
                    .iter()
                    .any(|(name, _)| definition.overloads().is_overloading(candidate, name))
            })
        {
            // The lowered term is `term` through the overload equation of `symbol` over the
            // least production, at arguments it covers: a reading of the rows
            // `covered_overload_point` names (kk:t197-overload-ctor, kk:t330-ovl-fun-ctor).
            let covered = minimal
                .iter()
                .filter_map(|(name, _)| definition.symbols().get(name))
                .filter_map(|lesser| crate::open_point::covered_overload_point(symbol, lesser))
                .collect::<Vec<_>>();
            if !self.takes_overload_equations(&covered) {
                return OverloadLowering::Indeterminate;
            }
            return OverloadLowering::Lowered(first.clone());
        }
        if minimal.is_empty() && indeterminate.is_empty() {
            self.no_lowering(term)
        } else {
            OverloadLowering::Indeterminate
        }
    }

    /// No production of the overload family represents `term` in the requested sort. That
    /// refutes only when `term` is concrete and its root is the root of every value it denotes:
    /// an equation may rewrite an equation-head application that is not a normal form on every
    /// instance to one that lowers, and a macro or alias application denotes its expansion. For
    /// an application of an overloaded production it is also a separation by its root, made only
    /// where the family's reading gives it ([`Matcher::separates_overloaded_subject`]).
    fn no_lowering(&mut self, term: &Term) -> OverloadLowering {
        if !term.concrete_after_normalization() {
            return OverloadLowering::Indeterminate;
        }
        match classify_value(term, &mut self.normal_forms) {
            Head::Fixed(_) if self.separates_overloaded_subject(term) => {
                OverloadLowering::Impossible
            }
            Head::Fixed(_) | Head::Open(_) | Head::Residual => OverloadLowering::Indeterminate,
        }
    }

    /// Whether the subject's term `term` may be separated by its root from a term of another
    /// root, as far as overloads go: at a production of a family kk:t407-overload-uncovered
    /// rules, where the family's reading separates it
    /// ([`crate::open_point::separates_overload_family`]); at a constructor production
    /// overloading a function, where `constructor-overloading-function`'s `overload-equal`, its
    /// constructor sentences at uncovered arguments, is taken
    /// ([`Matcher::separates_overloading_constructor`]). Past a tentative decomposition no answer
    /// rests on it and nothing is consulted.
    fn separates_overloaded_subject(&self, term: &Term) -> bool {
        match ruled_overload_family(&[term]) {
            Some(_) if self.tentative_arguments => false,
            Some(steps) => crate::open_point::separates_overload_family(steps),
            None if !self.overloads_function(term) => true,
            None if self.tentative_arguments => false,
            None => self.takes_overload_equations(&[
                crate::open_point::OpenPoint::CONSTRUCTOR_OVERLOADING_FUNCTION,
            ]),
        }
    }

    /// [`crate::open_point::takes_overload_equations`] over this matcher's definition: outside
    /// a run's own scope it answers by a reading the definition's load records
    /// ([`crate::definition::BackendDefinition::load_readings`]).
    fn takes_overload_equations(&self, points: &[crate::open_point::OpenPoint]) -> bool {
        crate::open_point::takes_overload_equations(
            points,
            self.definition
                .map_or(&[], |definition| definition.load_readings()),
        )
    }

    /// Lift a pair of distinct heads of one overload family to their least common production.
    /// Lifting the subject to `common(inj(arguments))` asserts that the pair is equivalent to
    /// comparing arguments under `common`. That holds when the subject's own head is fixed: then
    /// the lifted term denotes the subject's value through the overload equation, and a value
    /// with head `common` is an instance of the lifted pattern exactly when the arguments match.
    /// A subject whose head is not fixed is not lifted, and its lifted form, which an overload
    /// equation rewrites by construction, is given its head ([`GivenHeads::overload_lift`]).
    /// Beside the lifted pair it gives the rows whose reading each lift is
    /// ([`crate::open_point::covered_overload_point`]), one per side lifted through a step the
    /// text does not write, and whether every
    /// lift is a written step ([`crate::definition::OverloadGraph::step_written`]).
    fn resolve_overloads(
        &mut self,
        pattern: &Term,
        subject: &Term,
    ) -> Option<(Term, Term, Vec<crate::open_point::OpenPoint>, bool)> {
        let definition = self.definition?;
        let pattern_symbol = overload_head(pattern)?;
        let subject_symbol = overload_head(subject)?;
        let pattern_name = &pattern_symbol.name;
        let subject_name = &subject_symbol.name;
        // A symbol outside every overload relation neither overloads the other head nor shares
        // an overload with it, so no common production exists: most pairs of distinct heads
        // end here, before a view of either side is built.
        if pattern_name == subject_name
            || !definition.overloads().is_overloaded(pattern_name)
            || !definition.overloads().is_overloaded(subject_name)
        {
            return None;
        }
        // Lifting to a common free head must not give an uninterpreted application
        // argument bindings that its own role forbids.
        if matches!(
            pattern_symbol.attributes.head_role(),
            HeadRole::Uninterpreted | HeadRole::Plain
        ) || matches!(
            subject_symbol.attributes.head_role(),
            HeadRole::Uninterpreted | HeadRole::Plain
        ) {
            return None;
        }
        let pattern_view = OverloadView::new(pattern)?;
        let subject_view = OverloadView::new(subject)?;
        let common_name = if definition
            .overloads()
            .is_overloading(&pattern_view.symbol.name, &subject_view.symbol.name)
        {
            pattern_view.symbol.name.clone()
        } else if definition
            .overloads()
            .is_overloading(&subject_view.symbol.name, &pattern_view.symbol.name)
        {
            subject_view.symbol.name.clone()
        } else {
            let common = definition
                .overloads()
                .common_overloads(&pattern_view.symbol.name, &subject_view.symbol.name);
            let minimal = common
                .iter()
                .filter(|candidate| {
                    !common.iter().any(|other| {
                        candidate != &other
                            && definition.overloads().is_overloading(candidate, other)
                    })
                })
                .cloned()
                .collect::<Vec<_>>();
            let [common] = minimal.as_slice() else {
                return None;
            };
            common.clone()
        };
        let common = definition.symbols().get(&common_name)?.clone();
        let sort_arguments = if pattern_view.symbol.name == common_name {
            pattern_view.sort_arguments
        } else if subject_view.symbol.name == common_name {
            subject_view.sort_arguments
        } else if common.sort_variables.is_empty() {
            Sorts::EMPTY
        } else {
            return None;
        };
        let subject_application = overload_application(subject)?;
        if let Head::Open(Open::EquationHead | Open::Uninterpreted) =
            classify_value(subject_application, &mut self.normal_forms)
        {
            return None;
        }
        // A written step's sentence quantifies over the lesser's declared argument sorts
        // (`written_overload_equation`: each of its arguments a variable, at the argument's own
        // sort in a well-sorted pattern), so a lift through it, at an application of the lesser,
        // is at arguments the sentence states, and the lift is that sentence's instance: it asks
        // no covered-arguments row (k-rust-a8's ruling Q48 (b) of 2026-12-04). Only a lift
        // through a step the attribute alone names gives its row.
        let lifted_by = |lesser: &&Arc<crate::term::Symbol>| {
            lesser.name != common.name
                && !definition
                    .overloads()
                    .step_written(&common.name, &lesser.name)
        };
        let covered = [&pattern_view.symbol, &subject_view.symbol]
            .into_iter()
            .filter(lifted_by)
            .filter_map(|lesser| crate::open_point::covered_overload_point(&common, lesser))
            .collect();
        let written = ![&pattern_view.symbol, &subject_view.symbol]
            .into_iter()
            .any(|lesser| lifted_by(&lesser));
        let pattern = pattern_view.lift(common.clone(), sort_arguments, self.sorts)?;
        let subject = subject_view.lift(common, sort_arguments, self.sorts)?;
        if let Some(lifted) = overload_application(&subject) {
            self.normal_forms.given.overload_lift(lifted.clone());
        }
        Some((pattern, subject, covered, written))
    }

    /// Whether `term` is an application of a symbol some `symbol-overload{}()` attribute names.
    fn overloaded_application(&self, term: &Term) -> bool {
        match (self.definition, term.kind()) {
            (Some(definition), TermKind::Application { symbol, .. }) => {
                definition.overloads().is_overloaded(&symbol.name)
            }
            _ => false,
        }
    }

    /// Whether `pattern` and `subject` are applications, directly or under one injection, of two
    /// productions one of which overloads the other, and [`Matcher::resolve_overloads`] leaves
    /// them unlifted because one side is uninterpreted or plain.
    fn related_by_overload_unlifted(&self, pattern: &Term, subject: &Term) -> bool {
        let (Some(definition), Some(left), Some(right)) = (
            self.definition,
            overload_head(pattern),
            overload_head(subject),
        ) else {
            return false;
        };
        let unliftable = |symbol: &crate::term::Symbol| {
            matches!(
                symbol.attributes.head_role(),
                HeadRole::Uninterpreted | HeadRole::Plain
            )
        };
        left.name != right.name
            && (unliftable(left) || unliftable(right))
            && (definition
                .overloads()
                .is_overloading(&left.name, &right.name)
                || definition
                    .overloads()
                    .is_overloading(&right.name, &left.name))
    }

    /// [`crate::open_point::separates_overloaded`] for a pair this matcher meets: past a
    /// tentative decomposition a refutation refutes nothing ([`Matcher::tentative_arguments`]),
    /// so no answer rests on separating an overloaded production there, and the reading is not
    /// consulted: the pair is left undecided, and nothing is recorded or stopped at.
    ///
    /// Outside the families kk:t407-overload-uncovered rules, the pair is `pattern` and
    /// `subject` in that order ([`Matcher::separates_overloading_constructor`]).
    fn separates_overloaded_roots(&self, left: &Term, right: &Term) -> bool {
        match ruled_overload_family(&[left, right]) {
            None => self.separates_overloading_constructor(left, right),
            Some(_) if self.tentative_arguments => false,
            Some(steps) => crate::open_point::separates_overload_family(steps),
        }
    }

    /// Whether the root refutation of `pattern` against `subject` may separate an application
    /// of a constructor production that overloads a function production (kk:t330-ovl-fun-ctor,
    /// [`Matcher::overloads_function`]) from a term of another root. On the pattern's side it
    /// never may: whether the left side's application is that term turns on elements of its
    /// arguments' sorts the text leaves unconfined (kk:t332-ovl-fun-lhs-int), and under the
    /// default `terms-only`, which confines them to its terms, on whether the function takes
    /// some covered argument to the subject, an inversion krust does not compute; a root
    /// refutation would answer `no` where `terms-only` answers `yes`, so the pair is left
    /// undecided and the point named
    /// ([`crate::open_point::separates_overloading_constructor_pattern`]). On the subject's
    /// side alone, the subject is a term of the constructor, and separating it is its
    /// constructor sentences at the arguments the function does not cover, the reading
    /// `overload-equal` of `constructor-overloading-function`
    /// ([`crate::open_point::takes_overload_equations`]). Past a tentative decomposition no
    /// answer rests on the separation and nothing is consulted.
    fn separates_overloading_constructor(&self, pattern: &Term, subject: &Term) -> bool {
        let pattern_side = self.overloads_function(pattern);
        if !pattern_side && !self.overloads_function(subject) {
            return true;
        }
        if self.tentative_arguments {
            return false;
        }
        if pattern_side {
            crate::open_point::separates_overloading_constructor_pattern()
        } else {
            self.takes_overload_equations(&[
                crate::open_point::OpenPoint::CONSTRUCTOR_OVERLOADING_FUNCTION,
            ])
        }
    }

    /// Whether `term` is an application, directly or under one injection, of a constructor
    /// production (one not declared `function{}()`) of an overload family that a function
    /// production overloads.
    fn overloads_function(&self, term: &Term) -> bool {
        let (Some(definition), Some(symbol)) = (self.definition, overload_head(term)) else {
            return false;
        };
        matches!(
            symbol.attributes.overload_family,
            Some(crate::definition::FamilyClosure::Unruled)
        ) && !crate::open_point::declared_function(symbol)
            && definition
                .overloads()
                .overloaded_by(&symbol.name)
                .iter()
                .filter_map(|lesser| definition.symbols().get(lesser))
                .any(|lesser| crate::open_point::declared_function(lesser))
    }

    /// Whether the problem `pairs`, this matcher's own, is refuted with no pair of applications
    /// of one overloaded production decomposed ([`Matcher::defers_overloaded_decomposition`]) and
    /// in a scope that takes no reading: a refutation in every reading of the family, which
    /// [`Matcher::conclude`] gives without asking the family's. It is run only where this
    /// matcher decomposed such a pair and was refuted, with its mode and evidence. With
    /// `held_back`, a refutation the nested run holds back to ask its own reading
    /// (`anywhere_clash`, `attribute_clash`) counts too: it rests on that reading, not on the
    /// family's.
    fn refuted_without_overload_readings(&self, pairs: Vec<(Term, Term)>, held_back: bool) -> bool {
        let _withheld = crate::open_point::ReadingScope::withholding();
        let mut nested = Matcher::new(self.mode, self.sorts, self.definition, pairs);
        nested.normal_forms.settled = self.normal_forms.settled;
        nested
            .normal_forms
            .given
            .0
            .clone_from(&self.normal_forms.given.0);
        nested.unread_frames = self.unread_frames;
        nested.instance_arm = self.instance_arm;
        nested.defers_overloaded_decomposition = true;
        let refuted = nested.run().is_err()
            || (held_back
                && (nested.anywhere_clash.is_some()
                    || nested.attribute_clash.is_some()
                    || nested.element_clash.is_some()));
        refuted && !nested.tentative_arguments
    }

    /// The comparison of the lifted pair ([`Matcher::resolve_overloads`]) taken on its own, with
    /// this matcher's mode and evidence and none of its bindings: its refutation, outside a
    /// tentative decomposition; left undecided, nothing refuted and some pair deferred or
    /// undecided; or otherwise (matched, or refuted only past a tentative decomposition, which
    /// refutes nothing). A refutation the lifted pair meets once the other pairs' bindings apply
    /// is not this one.
    fn compare_lifted(&self, pattern: &Term, subject: &Term) -> LiftedComparison {
        let mut nested = Matcher::new(
            self.mode,
            self.sorts,
            self.definition,
            [(pattern.clone(), subject.clone())],
        );
        nested.normal_forms.settled = self.normal_forms.settled;
        nested
            .normal_forms
            .given
            .0
            .clone_from(&self.normal_forms.given.0);
        nested.unread_frames = self.unread_frames;
        match nested.run() {
            Err(reason) if !nested.tentative_arguments => {
                LiftedComparison::Refuted(reason, nested.overloaded_decomposition)
            }
            Ok(()) if !nested.indeterminate.is_empty() || nested.undecided.is_some() => {
                LiftedComparison::Undecided
            }
            Err(_) | Ok(()) => LiftedComparison::Other,
        }
    }

    /// Whether `pattern` and `subject` are applications, directly or under one injection, of two
    /// different least productions of one overload family: each overloads no production.
    fn least_members_of_one_family(&self, pattern: &Term, subject: &Term) -> bool {
        let (Some(definition), Some(left), Some(right)) = (
            self.definition,
            overload_head(pattern),
            overload_head(subject),
        ) else {
            return false;
        };
        let overloads = definition.overloads();
        left.name != right.name
            && overloads.family_index(&left.name).is_some()
            && overloads.family_index(&left.name) == overloads.family_index(&right.name)
            && overloads.overloaded_by(&left.name).is_empty()
            && overloads.overloaded_by(&right.name).is_empty()
    }

    /// Whether some production of the overload family of `pattern`'s head may build a value of
    /// the sort of the variable `subject` injects, so that the pair is left to narrowing rather
    /// than refuted by its roots. A subsort question that depends on a sort variable may have a
    /// positive answer, so it counts.
    fn can_narrow_overload(&self, pattern: &Term, subject: &Term) -> bool {
        let Some(definition) = self.definition else {
            return false;
        };
        let Some(pattern) = overload_head(pattern) else {
            return false;
        };
        let TermKind::Injection { term, .. } = subject.kind() else {
            return false;
        };
        let TermKind::Variable(variable) = term.kind() else {
            return false;
        };
        definition
            .overloads()
            .overloaded_by(&pattern.name)
            .into_iter()
            .filter_map(|name| definition.symbols().get(&name))
            .any(|symbol| {
                symbol.sort_variables.is_empty()
                    && self
                        .sorts
                        .check_subsort(&symbol.result_sort, &variable.sort)
                        != Ok(false)
            })
    }

    /// Match the list `pattern_heads` with `pattern_rest` against the list `subject_heads` with
    /// `subject_rest`, items at the same position from either end paired.
    ///
    /// The pairs are as many as the shorter side has at that end, and what the longer side holds
    /// beyond them is its tree cut there (`pair_prefix`, `pair_suffix`), so a pattern that names
    /// `k` items at the ends of an `n`-item subject beside a rest variable binds the rest to a
    /// list sharing the subject's nodes, `O(k + log n)`, whatever `n` is.
    fn match_lists(
        &mut self,
        definition: Arc<ListDefinition>,
        pattern_heads: &Items<Term>,
        pattern_rest: Option<(Term, Items<Term>)>,
        subject_heads: &Items<Term>,
        subject_rest: Option<(Term, Items<Term>)>,
    ) -> Result<(), FailReason> {
        let (mut problems, head_remainder) = pair_prefix(pattern_heads, subject_heads);
        let empty = || Term::list_of_items(definition.clone(), Items::new(), None);
        let list = |heads, rest| Term::list_of_items(definition.clone(), heads, rest);

        let mut rest_problems = match (pattern_rest, subject_rest, head_remainder) {
            (None, None, None) => Vec::new(),
            (None, None, Some(PairRemainder::Left(heads))) => {
                self.refute_contents_or_defer(list(heads, None), empty())?;
                Vec::new()
            }
            (None, None, Some(PairRemainder::Right(heads))) => {
                self.refute_contents_or_defer(empty(), list(heads, None))?;
                Vec::new()
            }
            // A closed pattern against a subject with a middle: the pattern's items the subject's
            // heads did not take must be the middle's items followed by the subject's tails. The
            // subject fixes too many items for that when it has heads left over or more tails
            // than the pattern has items left; otherwise the tails are paired with the pattern's
            // last items, and the middle, whatever it is, may be exactly the items before them,
            // which is the collection solver's question in every mode.
            (None, Some((middle, tails)), remainder) => {
                let (pattern_items, subject_heads) = match remainder {
                    Some(PairRemainder::Left(heads)) => (heads, Items::new()),
                    Some(PairRemainder::Right(heads)) => (Items::new(), heads),
                    None => (Items::new(), Items::new()),
                };
                let pattern = list(pattern_items.clone(), None);
                let subject = list(subject_heads, Some((middle.clone(), tails.clone())));
                match ContentsClash::between(pattern, subject) {
                    Ok(clash) => return Err(FailReason::DifferentContents(clash)),
                    Err((pattern, subject)) => match pair_suffix(&pattern_items, &tails) {
                        (tail_pairs, None) => {
                            self.defer(empty(), list(Items::new(), Some((middle, Items::new()))))?;
                            tail_pairs
                        }
                        (tail_pairs, Some(PairRemainder::Left(extra))) => {
                            self.defer(
                                list(extra, None),
                                list(Items::new(), Some((middle, Items::new()))),
                            )?;
                            tail_pairs
                        }
                        // More tails than items left: the counts exclude that above.
                        (_, Some(PairRemainder::Right(_))) => {
                            self.defer(pattern, subject)?;
                            Vec::new()
                        }
                    },
                }
            }
            (Some((middle, tails)), None, None) if tails.is_empty() => {
                vec![(middle, empty())]
            }
            (Some(rest), None, None) => {
                self.refute_contents_or_defer(list(Items::new(), Some(rest)), empty())?;
                Vec::new()
            }
            (Some(rest), None, Some(PairRemainder::Left(heads))) => {
                self.refute_contents_or_defer(list(heads, Some(rest)), empty())?;
                Vec::new()
            }
            (Some((middle, tails)), None, Some(PairRemainder::Right(heads))) => {
                let (tail_pairs, tail_remainder) = pair_suffix(&tails, &heads);
                match tail_remainder {
                    None => prepend((middle, empty()), tail_pairs),
                    Some(PairRemainder::Left(extra)) => {
                        self.refute_contents_or_defer(
                            list(Items::new(), Some((middle, extra))),
                            empty(),
                        )?;
                        Vec::new()
                    }
                    Some(PairRemainder::Right(extra)) => {
                        prepend((middle, list(extra, None)), tail_pairs)
                    }
                }
            }
            (Some((pattern_middle, pattern_tails)), Some(subject_rest), remainder) => {
                let (subject_middle, subject_tails) = subject_rest;
                match remainder {
                    Some(PairRemainder::Left(heads)) => {
                        self.defer(
                            list(heads, Some((pattern_middle, pattern_tails))),
                            list(Items::new(), Some((subject_middle, subject_tails))),
                        )?;
                        Vec::new()
                    }
                    remainder => {
                        let subject_heads = match remainder {
                            Some(PairRemainder::Right(heads)) => heads,
                            _ => Items::new(),
                        };
                        let (tail_pairs, tail_remainder) =
                            pair_suffix(&pattern_tails, &subject_tails);
                        match tail_remainder {
                            None => prepend(
                                (
                                    pattern_middle,
                                    list(subject_heads, Some((subject_middle, Items::new()))),
                                ),
                                tail_pairs,
                            ),
                            Some(PairRemainder::Left(extra)) => {
                                self.defer(
                                    list(Items::new(), Some((pattern_middle, extra))),
                                    list(subject_heads, Some((subject_middle, Items::new()))),
                                )?;
                                Vec::new()
                            }
                            Some(PairRemainder::Right(extra)) => prepend(
                                (
                                    pattern_middle,
                                    list(subject_heads, Some((subject_middle, extra))),
                                ),
                                tail_pairs,
                            ),
                        }
                    }
                }
            }
        };
        problems.append(&mut rest_problems);
        self.queue.0.extend(problems);
        Ok(())
    }

    /// Match the map `pattern_entries` with `pattern_rest` against `subject`, whose entries and
    /// rest are `subject_entries` and `subject_rest`.
    ///
    /// The pattern's keys are taken under the substitution so far, which may reorder them or
    /// make two of them equal; the subject's entries are as `Term::map` stores them, a tree in
    /// key order, so its keys are found by search (`find_common_keys`), and its entries outside
    /// the common keys are its tree with the found entries removed by path copy
    /// (`FoundKeys::split`): a match that binds `k` keys of an `n`-entry subject builds
    /// `O(k log n)` nodes and shares the others. Whether the subject repeats a key is read from
    /// its tree's summary.
    ///
    /// A key `\and(P, V)`, the alias `P #as V` (a `multiplicity="*"` instance's key cell aliased
    /// in its pattern), is the key `P` matches with `V` bound to it, so it is sought as `P` and
    /// `V` is bound to `P` ([`Self::unalias`]): the subject has the key `P` denotes exactly when
    /// it has an entry `P` matches, and `V` then denotes that entry's key. The values stay whole
    /// while they are matched here against found entries (`match_one` takes an alias apart, binding
    /// its variable to the subject value itself); the values handed to the collection solver are
    /// read through [`Self::unalias`] as well.
    fn match_maps(
        &mut self,
        definition: Arc<MapDefinition>,
        pattern_entries_written: &Items<(Term, Term)>,
        pattern_rest: Option<Term>,
        subject: &Term,
        subject_entries: &Items<(Term, Term)>,
        subject_rest: Option<Term>,
    ) -> Result<(), FailReason> {
        let mut pattern_entries = Vec::with_capacity(pattern_entries_written.len());
        for (key, value) in pattern_entries_written.iter() {
            pattern_entries.push((self.unalias(key, true)?, value.clone()));
        }
        if let Err(reason) = check_duplicate_keys(&definition, &pattern_entries, &pattern_rest) {
            return self.repeated_key(reason);
        }
        let subject_binds_each_key_once = binds_each_key_once(subject);
        if !subject_binds_each_key_once
            && let Err(reason) =
                check_stored_duplicate_keys(&definition, subject_entries, &subject_rest)
        {
            return self.repeated_key(reason);
        }

        // More pattern entries than subject entries, against a subject without a rest that binds
        // each key once, match nothing. Such a subject (constructor-like, or `ceil_free`, which a
        // map is only without a rest and with keys apart for every valuation of its variables)
        // denotes, for every valuation, a defined map with exactly as many keys as it has entries.
        // An instance of the pattern is the concatenation of one binding per pattern entry and of
        // the rest's instance, defined only when the bindings' keys are pairwise distinct values
        // none of which is a key of the rest (`TermKind::Map`): a defined instance has at least as
        // many keys as the pattern has entries, more than the subject has, and an undefined one is
        // `\bottom`, which no defined subject equals. So no substitution makes the two equal,
        // whichever keys are concrete or symbolic, whatever the rest is (an opaque concatenation
        // too: its instance is a map). That refutes the pair in every mode: each succeeds only
        // on such an equality, and the other modes fail where some instance of the subject does
        // not match, a fortiori where none does. Without these guarantees on the subject (a rest,
        // or keys that may denote one value) the entries are paired below and the remainders left
        // to the collection solver.
        if subject_rest.is_none()
            && subject_binds_each_key_once
            && pattern_entries.len() > subject_entries.len()
        {
            let pattern = Term::map(definition, pattern_entries, pattern_rest);
            return self.refute_contents_or_defer(pattern, subject.clone());
        }

        if pattern_rest
            .as_ref()
            .is_some_and(|rest| is_opaque_concat(rest, &definition.symbols.concat))
            || subject_rest
                .as_ref()
                .is_some_and(|rest| is_opaque_concat(rest, &definition.symbols.concat))
        {
            let pattern = self.unaliased_map(&definition, pattern_entries.iter(), pattern_rest)?;
            return self.defer(
                pattern,
                Term::map_of_items(definition, subject_entries.clone(), subject_rest),
            );
        }

        // The pattern's keys are pairwise different now, so ordering its entries by key alone
        // gives them the stored order of a map's entries.
        pattern_entries.sort_by(|left, right| left.0.cmp(&right.0));
        let found = find_common_keys(&pattern_entries, subject_entries);
        // The subject binds every key the pattern names, so the pattern's rest would be bound to
        // the subject's other entries, a map of the rest's sort. When nothing in the equation
        // reads that binding (`rule::unread_map_frames`), the instance is the same without it:
        // its one other use, the binding's definedness obligation (`ceil_term` of the bound
        // term, `condition::EquationInstance::new`), is empty, since a sub-map of a `ceil_free`
        // map is `ceil_free` (its entries are a subset, its keys still strictly increase, its
        // rest is the same). So the rest is not built.
        if found.pattern_only.is_empty()
            && subject.ceil_free()
            && pattern_rest.as_ref().is_some_and(|rest| {
                matches!(rest.kind(), TermKind::Variable(variable)
                    if self.unread_frames.contains(variable))
            })
        {
            self.queue.0.extend(found.values);
            return Ok(());
        }
        // A constructor-like pattern key that no subject entry binds syntactically, while the
        // subject has no rest (which could bind it) and every other key of the subject is
        // constructor-like too, is bound by no subject entry at all:
        // distinct constructor-like terms denote distinct values. The match fails on that key,
        // decided from key attributes alone, before the subject's other entries are taken apart
        // from the found ones: the failure names the key and nothing else, since no reader of a
        // failed match needs the subject's remainder. A constructor-like map has constructor-like
        // keys; otherwise the subject's summary counts the keys that are not.
        if let Some((key, _)) = found
            .pattern_only
            .iter()
            .find(|(key, _)| key.attributes().constructor_like)
            && subject_rest.is_none()
            && (subject.attributes().constructor_like
                || found.others_constructor_like(subject_entries))
        {
            let keys = || subject_entries.iter().map(|(key, _)| key);
            let reason = FailReason::KeyNotFound(key.clone());
            if let Some((pair, lifts)) = self.absent_only_by_reading(key, keys()) {
                return self.absent_by_reading(reason, key, keys(), pair, lifts);
            }
            let summary = subject_entries.summary();
            let one_header =
                summary.extra.keys_share_one_header() && !summary.extra.holds_reading_pair_key();
            return self.absent_from(reason, key, keys(), one_header);
        }
        let CommonKeys {
            mut values,
            pattern_only,
            subject_only,
        } = found.split(subject_entries);

        // The pattern's other entries are in key order (sorted above), the stored order.
        let pattern = PatternMapRemainder::new(pattern_only, pattern_rest);
        let subject = MapRemainder::new(subject_only, subject_rest);
        let mut rest = self.match_map_remainders(&definition, pattern, subject)?;
        values.append(&mut rest);
        self.queue.0.extend(values);
        Ok(())
    }

    /// The pattern's elements are taken under the substitution so far, which may reorder them
    /// or make two of them equal; the subject's are as `Term::set` stores them, a tree in the
    /// set's order, so each pattern element is sought in it (`find_common_elements`), and the
    /// subject's elements outside the common ones are its tree with the found ones removed by
    /// path copy: a match that finds `k` elements of an `n`-element subject builds
    /// `O(k log n)` nodes and shares the others. Whether the subject repeats an element, and
    /// whether its other elements are all constructor-like, is read from its tree's summary.
    ///
    /// An element `\and(P, V)` with `V` a variable, the alias `P #as V`, is the element `P`
    /// matches, with `V` bound to it; so is an alias inside an element (a `multiplicity="*"`
    /// instance's key cell aliased in its pattern). An alias whose `V` is already bound is its
    /// value, which `P` must match. Otherwise the alias stays whole while the element is matched
    /// here (one pattern element against one subject element binds `V` to the subject element
    /// itself), and the elements handed to the collection solver are read through
    /// [`Self::unalias_elements`].
    fn match_sets(
        &mut self,
        definition: Arc<crate::term::SetDefinition>,
        pattern_elements_written: &Items<Term>,
        pattern_rest: Option<Term>,
        subject_elements: &Items<Term>,
        subject_rest: Option<Term>,
    ) -> Result<(), FailReason> {
        let mut pattern_elements = Vec::with_capacity(pattern_elements_written.len());
        for element in pattern_elements_written.iter() {
            pattern_elements.push(self.unalias(element, false)?);
        }
        if pattern_rest
            .as_ref()
            .is_some_and(|rest| is_opaque_concat(rest, &definition.symbols.concat))
            || subject_rest
                .as_ref()
                .is_some_and(|rest| is_opaque_concat(rest, &definition.symbols.concat))
        {
            let pattern_elements = self.unalias_elements(pattern_elements)?;
            return self.defer(
                Term::set(definition.clone(), pattern_elements, pattern_rest),
                Term::set_of_items(definition, subject_elements.clone(), subject_rest),
            );
        }
        if let Err(repeat) = check_duplicate_elements(&definition, &pattern_elements, &pattern_rest)
            .and_then(|()| {
                check_stored_duplicate_elements(&definition, subject_elements, &subject_rest)
            })
        {
            // The repeat refutes the match where the set's sort makes a repeated element
            // `\bottom` ([`elements_read_distinct`]), and there only where the repeated element
            // is one element: at a hookless literal, that rests on sentence (b)
            // ([`Self::repeated_key`]).
            if elements_read_distinct(&definition) {
                return self.repeated_key(repeat);
            }
            // The collection solver claims no solution for a set holding an element twice
            // (`collections::solve_set_pair`): the pair stays undecided.
            let pattern_elements = self.unalias_elements(pattern_elements)?;
            return self.defer(
                Term::set(definition.clone(), pattern_elements, pattern_rest),
                Term::set_of_items(definition, subject_elements.clone(), subject_rest),
            );
        }
        // The pattern's elements are pairwise different now, so sorting them gives the set's
        // order, in which the subject's are stored.
        pattern_elements.sort();
        let found = find_common_elements(&pattern_elements, subject_elements);

        // Every answer below reads each side's fixed elements as distinct elements, none of them
        // in its rest: the elements both sides hold cancel, an exhausted pattern's rest takes
        // the subject's other elements only, the pattern's other elements take distinct subject
        // elements, and the item counts left refute (`ContentsClash`). That is the reading
        // `hook-carries` at a Set sort other than the library's ([`elements_read_distinct`]):
        // under `dedup`, `{X} REST` also matches `{a}` with `REST` holding `a`, and `{a}` matches
        // `{a, B}` where `B = a`. Where no instance of either side may hold an element twice
        // (`collections::set_side_may_repeat`) every reading agrees, and so it does where the
        // pattern fixes no element and has a rest, which takes the whole subject, and where the
        // two sides are the same closed set. Where the subject may hold no element twice and the
        // pattern has no rest and pairwise apart elements
        // (`collections::set_elements_pairwise_apart`), so that no instance of either side does,
        // a pattern element held by no subject element refutes the match in every reading
        // (`collections::element_held_by_no_subject_element`), and is asked first; the pairs are
        // tried apart from this problem, under its bindings so far, unless those are a
        // sufficient instance only (`tentative_arguments`). Elsewhere, unless `hook-carries` is
        // read, the pair stays undecided, which the collection solver answers alike.
        let concat = &definition.symbols.concat;
        let pattern_symbolic = pattern_elements
            .iter()
            .filter(|element| !element.attributes().constructor_like)
            .count();
        let same_closed_set = pattern_rest.is_none()
            && subject_rest.is_none()
            && found.pattern_only.is_empty()
            && pattern_elements.len() == subject_elements.len();
        let subject_may_repeat = set_side_may_repeat(
            subject_elements.iter(),
            subject_elements.symbolic_keys(),
            subject_rest.as_ref(),
            concat,
        );
        let may_overlap = !(pattern_elements.is_empty() && pattern_rest.is_some())
            && !same_closed_set
            && (subject_may_repeat
                || set_side_may_repeat(
                    pattern_elements.iter(),
                    pattern_symbolic,
                    pattern_rest.as_ref(),
                    concat,
                ));
        if may_overlap
            && !subject_may_repeat
            && subject_rest.is_none()
            && pattern_rest.is_none()
            && !self.tentative_arguments
            && definition.set_kind.repeat_open_point().is_some()
            && set_elements_pairwise_apart(&pattern_elements, self.sorts)
            && let Some(element) = element_held_by_no_subject_element(
                &found.pattern_only,
                subject_elements,
                |element, candidate| {
                    self.definition.is_some_and(|backend| {
                        matches!(
                            match_collection_part(
                                self.mode,
                                backend,
                                element,
                                candidate,
                                Instances::Withheld,
                            )
                            .0,
                            MatchResult::Failed(_)
                        )
                    })
                },
            )
        {
            return Err(FailReason::KeyNotFound(element.clone()));
        }
        if may_overlap && !elements_read_distinct(&definition) {
            let pattern_elements = self.unalias_elements(pattern_elements)?;
            return self.defer(
                Term::set(definition.clone(), pattern_elements, pattern_rest),
                Term::set_of_items(definition, subject_elements.clone(), subject_rest),
            );
        }
        let set = |elements, rest| Term::set(definition.clone(), elements, rest);

        // A constructor-like pattern element that the subject does not hold syntactically,
        // while the subject has no rest and every other element of it is constructor-like, is
        // held by no subject element at all: distinct constructor-like terms denote distinct
        // values. The match fails on that element (the least such), decided from the subject's
        // summary before its other elements are taken apart from the found ones. Otherwise a
        // symbolic subject element or the subject's rest may hold it, which the collection
        // solver decides.
        if let Some(element) = found
            .pattern_only
            .iter()
            .find(|element| element.attributes().constructor_like)
        {
            if subject_rest.is_none() && found.others_constructor_like(subject_elements) {
                let reason = FailReason::KeyNotFound(element.clone());
                if let Some((pair, lifts)) =
                    self.absent_only_by_reading(element, subject_elements.iter())
                {
                    return self.absent_by_reading(
                        reason,
                        element,
                        subject_elements.iter(),
                        pair,
                        lifts,
                    );
                }
                let summary = subject_elements.summary();
                let one_header = summary.extra.keys_share_one_header()
                    && !summary.extra.holds_reading_pair_key();
                return self.absent_from(reason, element, subject_elements.iter(), one_header);
            }
            let subject_only = found.subject_only(subject_elements);
            let pattern_only = self.unalias_elements(found.pattern_only)?;
            return self.defer(
                set(pattern_only, pattern_rest),
                Term::set_of_items(definition.clone(), subject_only, subject_rest),
            );
        }

        let subject_only = found.subject_only(subject_elements);
        let pattern_only = found.pattern_only;
        let subject_set = |elements, rest| Term::set_of_items(definition.clone(), elements, rest);
        if pattern_only.is_empty() {
            let subject_is_empty = subject_only.is_empty() && subject_rest.is_none();
            let subject = subject_set(subject_only, subject_rest);
            if let Some(rest) = pattern_rest {
                self.enqueue(rest, subject);
                return Ok(());
            }
            if subject_is_empty {
                return Ok(());
            }
            // The exhausted closed pattern holds no item the subject fixes; with none left, the
            // subject's rest may be the unit.
            return self.refute_contents_or_defer(set(Vec::new(), None), subject);
        }

        // Every pattern element left is symbolic (the constructor-like ones returned above).
        if pattern_only.len() == 1 && subject_only.len() == 1 && subject_rest.is_none() {
            self.enqueue(
                pattern_only.into_iter().next().unwrap(),
                subject_only.first().expect("one element").clone(),
            );
            if let Some(rest) = pattern_rest {
                self.enqueue(rest, set(Vec::new(), None));
            }
            return Ok(());
        }

        if subject_only.is_empty() && subject_rest.is_none() {
            return self
                .refute_contents_or_defer(set(pattern_only, pattern_rest), set(Vec::new(), None));
        }
        let pattern_only = self.unalias_elements(pattern_only)?;
        self.defer(
            set(pattern_only, pattern_rest),
            subject_set(subject_only, subject_rest),
        )
    }

    /// Set elements as the collection solver receives them: each alias `\and(P, V)` in an element
    /// whose `V` is unbound becomes `P`, with `V` bound to `P` ([`Self::unalias`]). The alias
    /// denotes the element `P` matches, and `P` matches an element exactly when the solver binds
    /// `P`'s variables so that `P` denotes it; the bindings the solver adds are composed into
    /// `V`'s, so `V` denotes the same element. Left whole, the conjunction would reach the
    /// solver's remainder, and every condition stated on that remainder (the definedness of the
    /// set it builds) would carry a conjunction of two terms, which is not a formula.
    fn unalias_elements(&mut self, elements: Vec<Term>) -> Result<Vec<Term>, FailReason> {
        elements
            .into_iter()
            .map(|element| self.unalias(&element, true))
            .collect()
    }

    /// The map of `entries` and `rest` as the collection solver receives it: each value read
    /// through [`Self::unalias`], for the reason [`Self::unalias_elements`] gives for set
    /// elements. The keys are read so already (`match_maps`).
    fn unaliased_map<'e>(
        &mut self,
        definition: &Arc<MapDefinition>,
        entries: impl IntoIterator<Item = &'e (Term, Term)>,
        rest: Option<Term>,
    ) -> Result<Term, FailReason> {
        let mut unaliased = Vec::new();
        for (key, value) in entries {
            unaliased.push((key.clone(), self.unalias(value, true)?));
        }
        Ok(Term::map(definition.clone(), unaliased, rest))
    }

    /// `term` under the substitution, with each alias `\and(P, V)` (`P #as V`) in it read as what
    /// it denotes, the term `P` matches with `V` bound to it. An alias whose `V` is bound is `V`'s
    /// value, which `P` must match, so that pair is enqueued (unless `P` is that value already,
    /// as when `V` was bound to `P` here earlier, from another occurrence of the alias). An alias
    /// whose `V` is unbound is `P` with `V` bound to `P` when `unbound` holds, and stays whole
    /// otherwise. `P` is read first, so an alias inside it binds its variable before `V` is bound
    /// to `P`, and `V`'s value holds no alias. Aliases are sought through conjunctions,
    /// applications and injections, which a cell instance is built of; a collection inside the
    /// term is kept as it is, its own aliases read when it is matched.
    fn unalias(&mut self, term: &Term, unbound: bool) -> Result<Term, FailReason> {
        let unaliased = self.unalias_written(term, unbound)?;
        Ok(substitute(&unaliased, &self.substitution))
    }

    /// [`Self::unalias`] before the substitution is applied: the bound aliases are replaced by
    /// their values and the others as `unbound` says, every other variable is kept.
    fn unalias_written(&mut self, term: &Term, unbound: bool) -> Result<Term, FailReason> {
        if term.attributes().variables.is_empty() {
            return Ok(term.clone());
        }
        if let Some((aliased, variable)) = alias_parts(term) {
            let pattern = self.unalias_written(aliased, unbound)?;
            if let Some(value) = self.substitution.get(variable).cloned() {
                if substitute(&pattern, &self.substitution) != value {
                    self.enqueue(pattern, value.clone());
                }
                return Ok(value);
            }
            if unbound {
                self.bind(variable.clone(), pattern.clone())?;
                return Ok(pattern);
            }
            if pattern.ptr_eq(aliased) {
                return Ok(term.clone());
            }
            return Ok(Term::and(pattern, Term::variable(variable.clone())));
        }
        Ok(match term.kind() {
            TermKind::And(left, right) => {
                let (new_left, new_right) = (
                    self.unalias_written(left, unbound)?,
                    self.unalias_written(right, unbound)?,
                );
                if new_left.ptr_eq(left) && new_right.ptr_eq(right) {
                    term.clone()
                } else {
                    Term::and(new_left, new_right)
                }
            }
            TermKind::Application {
                symbol,
                sort_arguments,
                arguments,
            } => {
                let mut new_arguments = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    new_arguments.push(self.unalias_written(argument, unbound)?);
                }
                if new_arguments
                    .iter()
                    .zip(arguments)
                    .all(|(new, old)| new.ptr_eq(old))
                {
                    term.clone()
                } else {
                    Term::application(symbol.clone(), *sort_arguments, new_arguments)
                }
            }
            TermKind::Injection {
                source,
                target,
                term: inner,
            } => {
                let new_inner = self.unalias_written(inner, unbound)?;
                if new_inner.ptr_eq(inner) {
                    term.clone()
                } else {
                    Term::injection(*source, *target, new_inner)
                }
            }
            _ => term.clone(),
        })
    }

    fn match_map_remainders(
        &mut self,
        definition: &Arc<MapDefinition>,
        pattern: PatternMapRemainder,
        subject: MapRemainder,
    ) -> Result<Vec<(Term, Term)>, FailReason> {
        if pattern.concrete() > 0 {
            // `match_maps` refutes a pattern key that a subject without a rest and with
            // constructor-like keys only lacks.
            debug_assert!(subject.symbolic() > 0 || subject.rest.is_some());
            let pattern_map =
                self.unaliased_map(definition, pattern.entries.iter(), pattern.rest.clone())?;
            self.defer(pattern_map, subject.to_term(definition.clone()))?;
            return Ok(Vec::new());
        }
        if pattern.symbolic() == 0 && pattern.rest.is_none() {
            if subject.is_empty() {
                return Ok(Vec::new());
            }
            // The exhausted closed pattern holds no entry the subject fixes; with none left, the
            // subject's rest may be the unit.
            let pattern_map =
                self.unaliased_map(definition, pattern.entries.iter(), pattern.rest.clone())?;
            self.refute_contents_or_defer(pattern_map, subject.to_term(definition.clone()))?;
            return Ok(Vec::new());
        }
        if pattern.symbolic() == 1 && subject.entries.len() == 1 && subject.rest.is_none() {
            let (pattern_key, pattern_value) = pattern
                .first_symbolic()
                .expect("one symbolic entry")
                .clone();
            let (subject_key, subject_value) = subject.entries.first().expect("one entry").clone();
            let mut problems = vec![(pattern_key, subject_key), (pattern_value, subject_value)];
            if let Some(rest) = pattern.rest {
                problems.push((
                    rest,
                    Term::map(definition.clone(), Vec::new(), subject.rest),
                ));
            }
            return Ok(problems);
        }
        if pattern.symbolic() > 0 {
            // Symbolic entries left: refuted by an empty subject only. A subject rest, a frame
            // variable or any other term, may bind keys apart from the subject's other keys, so
            // whether it holds exactly the pattern's entries is the collection solver's question.
            if subject.is_empty() {
                self.refute_contents_or_defer(
                    pattern.to_term(definition.clone()),
                    subject.to_term(definition.clone()),
                )?;
                return Ok(Vec::new());
            }
            let pattern_map =
                self.unaliased_map(definition, pattern.entries.iter(), pattern.rest.clone())?;
            self.defer(pattern_map, subject.to_term(definition.clone()))?;
            return Ok(Vec::new());
        }
        let rest = pattern.rest.expect("non-empty remainder map");
        Ok(vec![(rest, subject.to_term(definition.clone()))])
    }

    fn match_variable(
        &mut self,
        variable: Variable,
        pattern: Term,
        subject: Term,
    ) -> Result<(), FailReason> {
        if let TermKind::Variable(subject_variable) = subject.kind()
            && variable.name == subject_variable.name
            && variable.sort != subject_variable.sort
        {
            return Err(FailReason::VariableConflict(
                variable.clone(),
                Term::variable(variable),
                subject,
            ));
        }
        let subject_sort = subject.sort();
        match self.sorts.check_subsort(&subject_sort, &variable.sort) {
            Ok(true) => {
                let subject = if subject_sort == variable.sort {
                    subject
                } else if let Some(definition) = self.definition {
                    // A cell bound at its collection's sort is the one-instance collection
                    // (`cell-below-its-collection`, `BackendDefinition::canonical_injection`).
                    definition.canonical_injection(subject_sort, variable.sort, subject)
                } else {
                    Term::injection(subject_sort, variable.sort, subject)
                };
                self.bind(variable, subject)
            }
            Ok(false)
                if self.may_be_injected_from(&subject, &variable.sort)
                    && self.sorts.overlap(&subject_sort, &variable.sort) =>
            {
                self.defer(pattern, subject)
            }
            Ok(false) => Err(FailReason::DifferentSorts(pattern, subject)),
            // `X:S` against a subject of a closed sort: some instance of `S` may be a supersort.
            Err(error) => self.undecided(UndecidedReason::Subsorting(error)),
        }
    }

    /// The refutation `reason` of a collection pair by a repeated key or element
    /// (`FailReason::DuplicateKeys`). A repeated key holding a hookless literal makes the
    /// collection `\bottom` only where the literal denotes at most one element
    /// (kk:t440-hookless-token-dv, sentence (b)): the refutation is kept for the end of the match,
    /// which reads the point, and the pair is not matched further.
    fn repeated_key(&mut self, reason: FailReason) -> Result<(), FailReason> {
        if let FailReason::DuplicateKeys(key, _) = &reason
            && key.holds_hookless_literal()
        {
            self.hookless_clash.get_or_insert((reason, Vec::new()));
            return Ok(());
        }
        Err(reason)
    }

    /// The route of the pair, if any, through which the constructor-like `key`, which none of
    /// the constructor-like `keys` is syntactically, is apart from some of them only by a
    /// reading (`head::ReadingPair`: hookless literals under sentence (a) of
    /// kk:t440-hookless-token-dv, the two zero tokens of a Float format under `written-sign`):
    /// its absence then rests on that reading. Of several, the one a search keeps
    /// (`ReadingPair`'s order). With it, every such pair of `key` and another key with its own
    /// route ([`ReadingLifts`]): the absence rests also on the free constructor decompositions
    /// above each, which the end of the match asks.
    fn absent_only_by_reading<'k>(
        &self,
        key: &Term,
        keys: impl Iterator<Item = &'k Term>,
    ) -> Option<(ReadingPair, ReadingLifts)> {
        if !key.holds_reading_pair_value() {
            return None;
        }
        let lifts: ReadingLifts = keys
            .filter(|other| other.holds_reading_pair_value())
            .filter_map(|other| {
                crate::definedness::terms_apart_reading_free_or_pair(Some(self.sorts), key, other)
                    .err()
                    .flatten()
                    .map(|pair| (key.clone(), other.clone(), pair))
            })
            .collect();
        let pair = lifts.iter().map(|(_, _, pair)| *pair).min()?;
        Some((pair, lifts))
    }

    /// Keep `reason`, a refutation that holds only where the work takes the reading separating
    /// `pair`, for the end of the match, which answers it after every other pair had its chance
    /// to refute the problem in every reading, and lifts the terms of `lifts`.
    fn reading_clash(&mut self, reason: FailReason, pair: ReadingPair, lifts: ReadingLifts) {
        match pair {
            ReadingPair::HooklessTexts => {
                self.hookless_clash.get_or_insert((reason, lifts));
            }
            pair => {
                if self
                    .float_clash
                    .as_ref()
                    .is_none_or(|(_, met, _)| pair < *met)
                {
                    self.float_clash = Some((reason, pair, lifts));
                }
            }
        }
    }

    /// The refutation `reason` that the constructor-like `term` is none of the constructor-like
    /// `others`, from some of which it is apart only by the reading of `pair`, lifted through
    /// `lifts` ([`Self::absent_only_by_reading`]). It rests also on `term` being apart from
    /// each other one (`Term::constructor_like_ground`). Where that holds in every reading the
    /// refutation is kept for the end of the match, which asks the reading and lifts its pairs
    /// ([`Self::reading_clash`]). Otherwise it rests on the pair's reading and on a reading of
    /// kk:t396 both, which one held-back refutation cannot ask, so it is left undecided, which
    /// holds in every reading ([`ConstructorGround::weakest`] reads two rows' readings so):
    /// `constructors-unless-equated` is not asked, while a ground the default states nothing of
    /// is asked for that undecided answer, and an unstated one asks nothing
    /// ([`Self::hold_back`]).
    fn absent_by_reading<'k>(
        &mut self,
        reason: FailReason,
        term: &Term,
        others: impl Iterator<Item = &'k Term>,
        pair: ReadingPair,
        lifts: ReadingLifts,
    ) -> Result<(), FailReason> {
        let lifted = |other: &Term| lifts.iter().any(|(_, lifted, _)| lifted == other);
        let leaf = others
            .filter(|other| !lifted(other))
            .fold(None, |leaf, other| {
                ConstructorGround::weakest(leaf, term.constructor_like_ground(other))
            });
        if ConstructorGround::every_reading(leaf) {
            self.reading_clash(reason, pair, lifts);
            return Ok(());
        }
        let ground = match ConstructorGround::weakest(leaf, self.constructor_decomposed) {
            Some(ConstructorGround::AttributeOnly) => Some(ConstructorGround::Unstated),
            ground => ground,
        };
        self.hold_back(reason, ground)
    }

    fn bind(&mut self, variable: Variable, term: Term) -> Result<(), FailReason> {
        if let Some(old) = self.substitution.get(&variable) {
            if *old == term {
                // The variable binds one element at both places only where the term denotes at
                // most one: where its literals do ([`crate::hookless`]), and where each plain
                // application in it has at most one value ([`MissingFact::OneValue`]).
                // A constructor's reading is owed here and asked once the match succeeds
                // otherwise (`finish`), so that a later pair that refutes it records nothing.
                self.hookless_shared |= term.holds_hookless_literal();
                return match missing_one_value_owing(&term) {
                    Err(fact) => self.undecided(UndecidedReason::UnstatedFact(fact)),
                    Ok(resting) => {
                        if !resting.is_empty()
                            && !self
                                .shared_variables
                                .iter()
                                .any(|shared| shared.variable == variable)
                        {
                            self.shared_variables.push(SharedVariable {
                                variable: variable.clone(),
                                constructors: resting.clone(),
                            });
                        }
                        for symbol in resting {
                            let ask = symbol.attributes.value_count_ask();
                            if !self
                                .constructor_shared
                                .iter()
                                .any(|seen| seen.attributes.value_count_ask() == ask)
                            {
                                self.constructor_shared.push(symbol);
                            }
                        }
                        Ok(())
                    }
                };
            }
            let old = old.clone();
            // The shape guards the arm; the refutation it makes claims the two different
            // values, which is asked where the claim rests on a reading (`element_clash`).
            if old.attributes().constructor_shape() && term.attributes().constructor_shape() {
                // Two bindings apart only by a reading met below their own free constructor
                // decompositions (`c("a")` against `c("b")`) are apart on those decompositions'
                // grounds too, which the end of the match asks of the lifted pair.
                if (old.holds_hookless_literal() || term.holds_hookless_literal())
                    && let Err(pair) = crate::definedness::terms_apart_reading_free_or_pair(
                        Some(self.sorts),
                        &old,
                        &term,
                    )
                {
                    let lifts = pair
                        .map(|pair| (old.clone(), term.clone(), pair))
                        .into_iter()
                        .collect();
                    self.hookless_clash
                        .get_or_insert((FailReason::VariableConflict(variable, old, term), lifts));
                    return Ok(());
                }
                // Two bindings that differ, where they differ in every reading, only at Float
                // values whose separation rests on a reading: the predicate layer decides
                // their equation through the pair-level route (`definedness::terms_apart`).
                if (old.holds_reading_float() || term.holds_reading_float())
                    && crate::definedness::terms_apart_reading_free(Some(self.sorts), &old, &term)
                        .is_none()
                {
                    return self.defer(old, term);
                }
                // The two bindings name different values on the ground their difference rests
                // on, which is asked where it is short of every reading; a position apart only
                // by a reading separates nothing there (`Term::constructor_like_ground`).
                let leaf = old.constructor_like_ground(&term);
                let ground = ConstructorGround::weakest(leaf, self.constructor_decomposed);
                // Where either binding holds a set whose value rests on `hook-carries`, the two
                // denote different values only under that reading
                // (`TermAttributes::constructor_claimed`): the refutation is held back and asked
                // when the match concludes, beside the ground's own reading where that is short
                // of every reading too. A ground that refutes nothing in any scope
                // (`Unstated`, `DefaultStatesNothing`) makes no refutation to rest on it, so
                // nothing is asked of the point there.
                let reason = FailReason::VariableConflict(variable, old.clone(), term.clone());
                if old.attributes().rests_on_element_value_reading()
                    || term.attributes().rests_on_element_value_reading()
                {
                    match ground {
                        None
                        | Some(ConstructorGround::WrittenAxiom | ConstructorGround::ReadingFree) => {
                            self.element_clash.get_or_insert(reason);
                            return Ok(());
                        }
                        Some(
                            ConstructorGround::AttributeOnly
                            | ConstructorGround::AnywhereCongruence,
                        ) => {
                            self.element_clash.get_or_insert(reason.clone());
                        }
                        Some(
                            ConstructorGround::Unstated
                            | ConstructorGround::DefaultStatesNothing
                            | ConstructorGround::OverloadMember { .. },
                        ) => {}
                    }
                }
                return self.hold_back(reason, ground);
            }
            return self.defer(old, term);
        }

        let term = substitute(&term, &self.substitution);
        if term.attributes().variables.contains(&variable) {
            // `variable = term` has no solution when `variable` occurs in `term` below free
            // constructors only. Below any other root the occurrence may vanish when that root is
            // evaluated, and `variable` itself is no cycle, so the pair is left to the caller; an
            // occurrence below an injection is left so too, withheld pending KRS's entry on it
            // (`rigid_occurrence`). The two sides share variables in `Implies` mode, and in the
            // other modes once a pattern variable bound to a subject variable is substituted into
            // a map key or set element. Every rigid cycle refutes only where the step reads the
            // finiteness it rests on (`RigidCycle::refutes`): `k-sequence-freeness` through
            // `kseq` alone, `constructor-terms-finite` through any other free constructor (beside
            // `k-sequence-freeness` where the path also passes a `kseq`); otherwise the pair is
            // left so.
            return match rigid_occurrence(&variable, &term) {
                Some(cycle) if cycle.refutes(self.definition) => {
                    Err(FailReason::VariableRecursion(cycle))
                }
                Some(_) | None => self.defer(Term::variable(variable), term),
            };
        }
        // Only a value that mentions `variable` changes under the singleton substitution;
        // every other value is kept as it is instead of being rebuilt into an equal handle. A
        // ground value mentions no variable, so while every value is ground (a ground subject)
        // none is looked at.
        if self.symbolic_values {
            let mut singleton = None;
            for value in self.substitution.values_mut() {
                if value.attributes().variables.contains(&variable) {
                    let singleton = singleton.get_or_insert_with(|| {
                        Substitution::from([(variable.clone(), term.clone())])
                    });
                    *value = substitute(value, singleton);
                }
            }
        }
        self.symbolic_values |= !term.attributes().variables.is_empty();
        self.substitution.insert(variable, term);
        Ok(())
    }

    fn enqueue(&mut self, pattern: Term, subject: Term) {
        self.queue.0.push_back((pattern, subject));
    }

    /// Whether `term` may denote the injection of a value of `lower`, a sort below or beside its
    /// own, so that a subsort arm defers it rather than refuting it. A domain value denotes a
    /// value of its own sort only: it is no such injection. A variable, and an application of
    /// any head other than a free constructor (a function, an `anywhere` head, a plain or
    /// uninterpreted symbol, a macro), may denote one, since no fact read of its head excludes
    /// it. Injections and collections are refuted as before, by their own sorts and kind.
    ///
    /// A free constructor builds a value of its own sort distinct from every injection into it,
    /// except as its `symbol-overload` axioms state: each equates an application of the greater
    /// symbol with the injection of an application of a lesser one, `f(inj(x)) = inj(g(x))`,
    /// and the relation is closed transitively. An application of `f` is therefore an injection
    /// from `lower` only through a lesser overload `g` whose result sort is at or below `lower`
    /// (were it above or beside `lower`, `g(x)` would itself have to be an injection from below,
    /// which again only a lesser overload of `g`, also one of `f`, provides). A constructor that
    /// is only ever the lesser side, or whose lesser overloads all have sorts outside `lower`, is
    /// refuted. A lesser overload whose sort cannot be computed, or whose order with `lower` is
    /// undecided, keeps the pair open.
    fn may_be_injected_from(&self, term: &Term, lower: &Sort) -> bool {
        match term.kind() {
            TermKind::Variable(_) => true,
            TermKind::Application {
                symbol,
                sort_arguments,
                ..
            } => {
                if term.shape() != Shape::Application(HeadRole::FreeConstructor) {
                    return true;
                }
                let Some(definition) = self.definition else {
                    return false;
                };
                let through_lesser = definition
                    .overloads()
                    .overloaded_by(&symbol.name)
                    .iter()
                    .any(|lesser| {
                        let Some(result) = definition
                            .symbols()
                            .get(lesser)
                            .and_then(|lesser| instantiated_symbol_sort(lesser, sort_arguments))
                        else {
                            return true;
                        };
                        &result == lower
                            || !matches!(self.sorts.check_subsort(&result, lower), Ok(false))
                    });
                // Refuting an application of an overloaded production as an injection is its
                // distinctness at the arguments no lesser production covers: at a family
                // kk:t407-overload-uncovered rules, made only where the family's reading
                // separates it, and never at a constructor overloading a function, whose side
                // this test does not know (kk:t332-ovl-fun-lhs-int on a left side).
                through_lesser
                    || match ruled_overload_family(&[term]) {
                        Some(_) if self.tentative_arguments => true,
                        Some(steps) => !crate::open_point::separates_overload_family(steps),
                        None => self.overloads_function(term),
                    }
            }
            _ => false,
        }
    }

    fn defer(&mut self, pattern: Term, subject: Term) -> Result<(), FailReason> {
        self.indeterminate.push((pattern, subject));
        Ok(())
    }

    /// Refute the unpaired collection parts `pattern` and `subject` where their item counts
    /// exclude each other ([`ContentsClash`]), and otherwise leave them to the collection solver.
    /// The one way a collection is refuted by its contents, in every mode alike.
    fn refute_contents_or_defer(&mut self, pattern: Term, subject: Term) -> Result<(), FailReason> {
        match ContentsClash::between(pattern, subject) {
            Ok(clash) => Err(FailReason::DifferentContents(clash)),
            Err((pattern, subject)) => self.defer(pattern, subject),
        }
    }

    /// Leave the pair being matched undecided, for `reason`: it binds nothing, and the problem
    /// is undecided unless another pair refutes it ([`Matcher::finish_reporting_bindings`]).
    /// The one way a pair reports a question the matcher does not answer: [`FailReason`] has
    /// no variant for one, so it cannot be returned as a refutation.
    #[allow(clippy::unnecessary_wraps)]
    fn undecided(&mut self, reason: UndecidedReason) -> Result<(), FailReason> {
        self.undecided.get_or_insert(reason);
        Ok(())
    }
}

/// The aliased pattern and the variable of an alias `P #as V`, which is `\and(P, V)` (or
/// `\and(V, P)`) in a pattern.
fn alias_parts(term: &Term) -> Option<(&Term, &Variable)> {
    let TermKind::And(left, right) = term.kind() else {
        return None;
    };
    match (left.kind(), right.kind()) {
        (_, TermKind::Variable(variable)) => Some((left, variable)),
        (TermKind::Variable(variable), _) => Some((right, variable)),
        _ => None,
    }
}

/// How a mode reads a pattern's root: a rewrite rule's left-hand side is matched as written,
/// and an equation's left-hand side or an implication pattern denotes, at an equation-head
/// subterm, the value of its normal form.
fn pattern_reading(mode: MatchMode) -> PatternReading {
    match mode {
        MatchMode::Rewrite => PatternReading::AsWritten,
        MatchMode::Evaluate | MatchMode::Implies => PatternReading::UpToEquations,
    }
}

/// The classification of a pattern's root that [`matcher_root_policy`] reads. `Evaluate` reads an
/// equation's left-hand side as the values it denotes: an equation-head application that denotes
/// one ground term, whose instance-normal token the load recorded or which the matcher's evidence
/// for an equal subject shows normal, is that normal form, fixed by the evidence an equal subject
/// carries ([`GroundPatterns`]); every other root is read up to equations. The other modes read
/// the pattern as [`pattern_reading`] says.
fn pattern_head<'t>(
    mode: MatchMode,
    definition: Option<&BackendDefinition>,
    subject_forms: &mut SubjectNormalForms<'_>,
    pattern: &'t Term,
) -> Head<'t> {
    match (mode, definition) {
        (MatchMode::Evaluate, Some(definition)) => classify_value(
            pattern,
            &mut GroundPatterns {
                recorded: RecordedPatterns(definition),
                subject: subject_forms,
            },
        ),
        _ => classify_pattern(pattern_reading(mode), pattern),
    }
}

/// The evidence for an equation-head application written in an equation's left-hand side:
/// the load's record ([`RecordedPatterns`]), and past it, for a ground application the record
/// holds no token of, the matcher's own evidence for an equal subject ([`SubjectNormalForms`]).
/// A ground term is its own only instance, so what the instance-normal scan shows of an equal
/// subject is a fact of the one value the pattern denotes, and the two sides of a match read one
/// ground term alike. The load records tokens taking no reading, so a ground normal form whose
/// scan rests on one has no token: `seq(b, a)`, where an anywhere side `seq(seq(S1, a), S3)` is
/// refuted only by the constructor `b` against the production `seq`, kk:t818-kore-anywhere-apart's
/// `congruence-apart` (its (7)). The run's scan asks that reading in the run's mode (recorded in
/// default mode, a stop in strict mode, withheld outside a run), as it does for the equal subject.
/// The critical-pair join (`settled` evidence) reads the record alone.
struct GroundPatterns<'d, 's, 'a> {
    recorded: RecordedPatterns<'d>,
    subject: &'s mut SubjectNormalForms<'a>,
}

impl NormalForms for GroundPatterns<'_, '_, '_> {
    fn evidence(&mut self, application: &Term) -> Option<NormalEvidence> {
        self.recorded.evidence(application).or_else(|| {
            if self.subject.settled.is_none() && application.attributes().variables.is_empty() {
                self.subject.evidence(application)
            } else {
                None
            }
        })
    }
}

/// What [`matcher_root_policy`] reads about a pattern and a subject besides the classification
/// of their roots. Each fact is computed when the policy asks for it, so that a pair pays only
/// for the facts its arm reads (an overload fact is a set lookup).
trait PairFacts {
    /// Both roots are applications of symbols with one name.
    fn same_name(&self) -> bool;
    /// The pattern's root is an application of a function-typed symbol (`SymbolType::Function`),
    /// which covers equation heads and function-typed macros as well as functions.
    fn pattern_function_typed(&self) -> bool;
    /// The subject's root is an application of a function-typed symbol.
    fn subject_function_typed(&self) -> bool;
    /// The pattern's root is an application of a production of an overload family.
    fn pattern_overloaded(&self) -> bool;
    /// The subject's root is an application of a production of an overload family.
    fn subject_overloaded(&self) -> bool;
    /// The subject is concrete after normalization: ground, with roots a normal form can have.
    /// A shape, not evidence.
    fn subject_concrete(&self) -> bool;
}

/// The facts of a pair the matcher met.
struct MatchedPair<'p> {
    definition: Option<&'p BackendDefinition>,
    pattern: &'p Term,
    subject: &'p Term,
}

impl PairFacts for MatchedPair<'_> {
    fn same_name(&self) -> bool {
        matches!(
            (self.pattern.kind(), self.subject.kind()),
            (
                TermKind::Application { symbol: pattern, .. },
                TermKind::Application { symbol: subject, .. },
            ) if pattern.name == subject.name
        )
    }

    fn pattern_function_typed(&self) -> bool {
        is_function(self.pattern)
    }

    fn subject_function_typed(&self) -> bool {
        is_function(self.subject)
    }

    fn pattern_overloaded(&self) -> bool {
        is_overload_head(self.definition, self.pattern.kind())
    }

    fn subject_overloaded(&self) -> bool {
        is_overload_head(self.definition, self.subject.kind())
    }

    fn subject_concrete(&self) -> bool {
        self.subject.concrete_after_normalization()
    }
}

/// What a root refutation computed from a provisionally classified pattern root gives
/// ([`Matcher::refutes_roots_jointly`]).
enum JointRefutation {
    /// The scope took every point the step asked: the pair is refuted by this clash.
    Refuted(Clash),
    /// The pair is left undecided: the scope took every point and the separation does not hold,
    /// or a strict run stopped once at the joint set of the points.
    Deferred,
    /// No separation was asked, and the classification's asks were put to the scope: the policy
    /// stands.
    Settled,
    /// Nothing was asked: the pattern root is to be classified again in the scope.
    Unsettled,
}

/// What the roots of a pattern and a subject decide ([`matcher_root_policy`]).
#[derive(Clone, Copy, Debug)]
enum RootPolicy {
    /// Two applications of one symbol, compared by their sort arguments, their arity, the
    /// symbol's algebraic axioms, and then argument by argument.
    Decompose,
    /// No value of the subject has the pattern's root; the clash is built as `Clash` says.
    Refute(Clash),
    /// The roots decide nothing.
    Undecided,
}

/// How the [`HeadClash`] of a refutation is built.
#[derive(Clone, Copy, Debug)]
enum Clash {
    /// Two fixed roots that `compare_roots` found distinct.
    Roots(ReleasedRoots),
    /// An overloaded root that is not fixed under its reading, refuted because the productions of
    /// an overload family have no equations besides their overload equations (open question Q2
    /// of the classifier's design).
    OverloadFamily,
    /// A macro or alias root, refuted as if fixed because the executable boundary rejects
    /// such terms first (open question Q3).
    ResidualRoot,
}

impl Clash {
    /// The clash between the owned pattern and subject the policy classified.
    fn between(self, pattern: Term, subject: Term) -> HeadClash {
        match self {
            Clash::Roots(witness) => HeadClash::new(witness, pattern, subject),
            Clash::OverloadFamily => HeadClash::overload_family(pattern, subject),
            Clash::ResidualRoot => HeadClash::residual_root(pattern, subject),
        }
    }
}

/// A subject whose immediate subterms the matcher pairs with those of a pattern with the same
/// root ([`Matcher::match_subterms`]), and why they are the subterms to compare.
#[derive(Clone, Copy, Debug)]
enum ComparedSubject<'t> {
    /// Its root is fixed, so its subterms are those of every value it denotes.
    Fixed(Fixed<'t>),
    /// Its root is not fixed, and an arm of [`matcher_root_policy`] compares it as written: an
    /// application of a function-typed symbol in `Evaluate` mode, whose root is the one an
    /// equation is tried on, or of a macro or alias in `Rewrite` mode (Q3).
    AsWritten(&'t Term),
}

impl<'t> ComparedSubject<'t> {
    fn of(head: Head<'t>, subject: &'t Term) -> Self {
        match head {
            Head::Fixed(fixed) => Self::Fixed(fixed),
            Head::Open(_) | Head::Residual => Self::AsWritten(subject),
        }
    }

    fn term(self) -> &'t Term {
        match self {
            Self::Fixed(fixed) => fixed.term(),
            Self::AsWritten(term) => term,
        }
    }
}

/// The fact a refutation `reason` would need where it is a clash of a free constructor's
/// application with an application of a function or an `anywhere{}()` symbol at which no
/// equation applies ([`crate::term::head::UnvaluedHead`]): that the two are apart, which no
/// sentence states. `None` for every other refutation.
fn unvalued_head_clash(reason: &FailReason) -> Option<MissingFact> {
    let FailReason::DifferentSymbols(clash) = reason else {
        return None;
    };
    let (head, ground, constructor) =
        crate::term::head::UnvaluedHead::of_differing_roots(clash.left(), clash.right())?;
    Some(MissingFact::Apartness {
        head,
        ground,
        constructor,
    })
}

/// The matcher's root policy: what the root of `pattern`, classified under the reading of
/// `mode` ([`pattern_reading`]), and the root of `subject`, classified as the value it denotes
/// and not an equation head without evidence (the gate of `Matcher::match_one`), decide.
/// Pure: the classifications and `facts` are its only inputs.
///
/// The three modes read the roots differently (`matcher_root_policy` of the classifier's
/// design). `Rewrite` matches a rule's left-hand side as written, so every fixed or residual
/// root is compared by its symbol. `Evaluate` matches an equation's left-hand side against the
/// term the equation is tried on, and refutes an equation-head subject with evidence by its
/// root only when the subject is concrete (open question Q7). `Evaluate` also reads an
/// equation-head pattern with evidence ([`pattern_head`]) as the one normal form it denotes, and
/// refutes it by its root in the two cases that mirror that one: against a rigid subject, and
/// against a concrete equation-head subject with evidence of another symbol; so whether two
/// ground normal forms are one value does not depend on which side wrote which. `Implies` never
/// refutes an equation-head subject by its root (Q7), and reads no evidence for a pattern. In
/// every mode an equation-head pattern, read up to equations outside `Rewrite`, is compared by
/// arguments with an application of its own symbol (Q1), a function declared `injective` is
/// compared as any other function is (krust reads no injectivity from it, kk:t493), and an
/// overloaded root is refuted
/// against a rigid one (Q2).
#[must_use]
#[deny(clippy::wildcard_enum_match_arm)]
fn matcher_root_policy(
    mode: MatchMode,
    pattern: Head<'_>,
    subject: Head<'_>,
    facts: &impl PairFacts,
) -> RootPolicy {
    let applications = is_application(pattern) && is_application(subject);
    if applications && compares_applications(mode, pattern, subject, facts) {
        return if facts.same_name() {
            RootPolicy::Decompose
        } else if refutes_another_symbol(mode, pattern, subject, facts) {
            refutation(pattern, subject)
        } else {
            RootPolicy::Undecided
        };
    }
    // Two applications of one macro or alias symbol that are not compared by arguments: the
    // symbol is not free, so its applications may denote one value with different arguments,
    // and one symbol is no clash of roots.
    if applications && is_residual(pattern) && facts.same_name() {
        return RootPolicy::Undecided;
    }
    if refutes_roots(mode, pattern, subject, facts) {
        refutation(pattern, subject)
    } else {
        RootPolicy::Undecided
    }
}

/// Whether two applications are compared by symbol and then by arguments.
#[deny(clippy::wildcard_enum_match_arm)]
fn compares_applications(
    mode: MatchMode,
    pattern: Head<'_>,
    subject: Head<'_>,
    facts: &impl PairFacts,
) -> bool {
    if matches!(pattern, Head::Open(Open::Uninterpreted))
        || matches!(subject, Head::Open(Open::Uninterpreted))
    {
        return false;
    }
    // Two free-constructor applications are equal exactly when their symbols and arguments are
    // (kk:t396 constructors-unless-equated, kk:t400 one-value).
    (is_free_constructor(pattern) && is_free_constructor(subject))
        // An equation-head pattern against an application of its own symbol, whose root is fixed
        // (the gate), so that its arguments are those of the normal form it denotes; the pattern
        // is read as written, although its instances need not be normal forms (Q1). A function
        // declared `injective` is not compared by its arguments here: kk:t493 does not reach a
        // function without `anywhere`, and the one way its default states at an injective
        // symbol of its scope no equation heads is read by apartness and the unifier only; the
        // matcher, reading none, keeps the weaker answer.
        || (is_equation_head(pattern) && facts.same_name())
        || match mode {
            // A rule's left-hand side is matched as written: its fixed or residual root against
            // the subject's.
            MatchMode::Rewrite => is_fixed_or_residual(pattern) && is_fixed_or_residual(subject),
            // An equation's left-hand side against the term it is tried on: two applications of
            // function-typed symbols are compared as written.
            MatchMode::Evaluate => {
                facts.pattern_function_typed() && facts.subject_function_typed()
            }
            MatchMode::Implies => false,
        }
}

/// Whether two applications of different symbols that `compares_applications` compares are
/// refuted.
#[deny(clippy::wildcard_enum_match_arm)]
fn refutes_another_symbol(
    mode: MatchMode,
    pattern: Head<'_>,
    subject: Head<'_>,
    facts: &impl PairFacts,
) -> bool {
    (is_free_constructor(pattern) && is_free_constructor(subject))
        || match mode {
            MatchMode::Rewrite => true,
            // Q2: an equation's left-hand side headed by an overloaded production against a
            // concrete subject whose root is fixed. An equation-head pattern with evidence (one
            // ground normal form, whose token the load recorded) against a concrete subject whose
            // root is fixed, here an equation-head application with evidence of another symbol:
            // each side's evidence states that it is a normal form, the freeness claim states
            // that distinct normal forms are distinct values, and two applications of different
            // symbols are distinct terms, so the subject is not the pattern's one value. The
            // refutation therefore rests on the two sides' own claims and adds none. Leaving the
            // pair undecided would also be symmetric (the exchanged pair reaches this arm too),
            // but a certified normal form would then not be read as its own value on the pattern
            // side, which is what reading a ground normal form as a value means.
            MatchMode::Evaluate => {
                (facts.pattern_overloaded() || is_equation_head_value(pattern))
                    && facts.subject_concrete()
            }
            MatchMode::Implies => false,
        }
}

/// Whether the roots of a pair that no arm compares by arguments are refuted.
#[deny(clippy::wildcard_enum_match_arm)]
fn refutes_roots(
    mode: MatchMode,
    pattern: Head<'_>,
    subject: Head<'_>,
    facts: &impl PairFacts,
) -> bool {
    // Q2: an overloaded root against a rigid one, in either orientation.
    (facts.pattern_overloaded() && is_rigid_root(subject))
        || (is_rigid_root(pattern) && facts.subject_overloaded())
        || (is_rigid_root(pattern) && is_rigid_root(subject))
        || match mode {
            MatchMode::Rewrite => is_fixed_or_residual(pattern) && is_fixed_or_residual(subject),
            // Q7: an equation-head subject with evidence is refuted by its root only when it is
            // concrete. A function application, the other root that is neither rigid nor a
            // gated equation head, is never concrete after normalization. The mirror: an
            // equation-head pattern with evidence (one ground normal form) is refuted by a rigid
            // subject root.
            MatchMode::Evaluate => {
                (is_rigid_root(pattern) && facts.subject_concrete())
                    || (is_equation_head_value(pattern) && is_rigid_root(subject))
            }
            // Q7: never an equation-head subject.
            MatchMode::Implies => false,
        }
}

/// The refutation of a pair whose roots the policy separates. Two fixed roots clash through
/// `compare_roots`; otherwise the refutation rests on an open question, and the clash is built
/// by its named mint: a residual root against a fixed or residual one (Q3), and an overloaded
/// root that is not fixed under its reading (Q2), the only refutation the policy makes with an
/// open side.
#[deny(clippy::wildcard_enum_match_arm)]
fn refutation(pattern: Head<'_>, subject: Head<'_>) -> RootPolicy {
    RootPolicy::Refute(match pattern {
        Head::Fixed(pattern) => match subject {
            Head::Fixed(subject) => match compare_roots(pattern, subject) {
                RootComparison::Distinct(witness) => Clash::Roots(witness.release()),
                // Two roots `compare_roots` does not separate are compared by an arm of their own
                // kind in `Matcher::match_one`, before any refutation.
                RootComparison::SameApplication(_)
                | RootComparison::OpenSortArguments
                | RootComparison::ArityMismatch
                | RootComparison::DomainValues
                | RootComparison::Injections
                | RootComparison::Collections(_) => return RootPolicy::Undecided,
            },
            Head::Residual => Clash::ResidualRoot,
            Head::Open(_) => Clash::OverloadFamily,
        },
        Head::Residual => match subject {
            Head::Fixed(_) | Head::Residual => Clash::ResidualRoot,
            Head::Open(_) => Clash::OverloadFamily,
        },
        Head::Open(_) => Clash::OverloadFamily,
    })
}

/// An application root: a free constructor, an equation head, a function, an uninterpreted
/// symbol, a macro or an alias.
#[deny(clippy::wildcard_enum_match_arm)]
fn is_application(head: Head<'_>) -> bool {
    match head {
        Head::Fixed(fixed) => match fixed.root() {
            FixedRoot::FreeConstructor | FixedRoot::EquationHead(_) => true,
            FixedRoot::DomainValue | FixedRoot::Injection | FixedRoot::Collection(_) => false,
        },
        Head::Open(open) => match open {
            Open::Function { .. } | Open::Uninterpreted | Open::EquationHead => true,
            Open::Variable | Open::And => false,
        },
        Head::Residual => true,
    }
}

/// A fixed root other than an equation head's, or a residual root: the roots the matcher
/// refutes by in every mode.
#[deny(clippy::wildcard_enum_match_arm)]
fn is_rigid_root(head: Head<'_>) -> bool {
    match head {
        Head::Fixed(fixed) => match fixed.root() {
            FixedRoot::DomainValue
            | FixedRoot::Injection
            | FixedRoot::Collection(_)
            | FixedRoot::FreeConstructor => true,
            FixedRoot::EquationHead(_) => false,
        },
        Head::Residual => true,
        Head::Open(_) => false,
    }
}

/// A fixed or residual root: every root a rule's left-hand side read as written compares by its
/// symbol.
#[deny(clippy::wildcard_enum_match_arm)]
fn is_fixed_or_residual(head: Head<'_>) -> bool {
    match head {
        Head::Fixed(_) | Head::Residual => true,
        Head::Open(_) => false,
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn is_free_constructor(head: Head<'_>) -> bool {
    match head {
        Head::Fixed(fixed) => match fixed.root() {
            FixedRoot::FreeConstructor => true,
            FixedRoot::DomainValue
            | FixedRoot::Injection
            | FixedRoot::Collection(_)
            | FixedRoot::EquationHead(_) => false,
        },
        Head::Open(_) | Head::Residual => false,
    }
}

/// An equation-head application fixed by evidence about its value: in `Evaluate` mode, a pattern
/// that denotes one ground term with a recorded token ([`pattern_head`]); never a pattern read as
/// written.
#[deny(clippy::wildcard_enum_match_arm)]
fn is_equation_head_value(head: Head<'_>) -> bool {
    match head {
        Head::Fixed(fixed) => match fixed.root() {
            FixedRoot::EquationHead(evidence) => evidence.of_a_value(),
            FixedRoot::DomainValue
            | FixedRoot::Injection
            | FixedRoot::Collection(_)
            | FixedRoot::FreeConstructor => false,
        },
        Head::Open(_) | Head::Residual => false,
    }
}

/// An application of an equation head, fixed as written or open up to equations.
#[deny(clippy::wildcard_enum_match_arm)]
fn is_equation_head(head: Head<'_>) -> bool {
    match head {
        Head::Fixed(fixed) => match fixed.root() {
            FixedRoot::EquationHead(_) => true,
            FixedRoot::DomainValue
            | FixedRoot::Injection
            | FixedRoot::Collection(_)
            | FixedRoot::FreeConstructor => false,
        },
        Head::Open(open) => match open {
            Open::EquationHead => true,
            Open::Variable | Open::And | Open::Function { .. } | Open::Uninterpreted => false,
        },
        Head::Residual => false,
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn is_residual(head: Head<'_>) -> bool {
    match head {
        Head::Residual => true,
        Head::Fixed(_) | Head::Open(_) => false,
    }
}

struct OverloadView {
    original_sort: Sort,
    symbol: Arc<crate::term::Symbol>,
    sort_arguments: Sorts,
    arguments: Vec<Term>,
}

enum OverloadLowering {
    Lowered(Term),
    Impossible,
    Indeterminate,
}

fn symbol_parameters(
    symbol: &crate::term::Symbol,
    sort_arguments: &[Sort],
) -> Option<BTreeMap<Name, Sort>> {
    (symbol.sort_variables.len() == sort_arguments.len()).then(|| {
        symbol
            .sort_variables
            .iter()
            .cloned()
            .zip(sort_arguments.iter().cloned())
            .collect()
    })
}

fn instantiated_symbol_sort(symbol: &crate::term::Symbol, sort_arguments: &[Sort]) -> Option<Sort> {
    let parameters = symbol_parameters(symbol, sort_arguments)?;
    Some(substitute_sort_parameters(&symbol.result_sort, &parameters))
}

/// The symbol of the application `term` is, directly or under one injection: the head an
/// [`OverloadView`] of `term` has.
fn overload_head(term: &Term) -> Option<&Arc<crate::term::Symbol>> {
    match overload_application(term)?.kind() {
        TermKind::Application { symbol, .. } => Some(symbol),
        _ => None,
    }
}

/// The application `term` is, directly or under one injection.
fn overload_application(term: &Term) -> Option<&Term> {
    let application = match term.kind() {
        TermKind::Injection { term, .. } => term,
        _ => term,
    };
    matches!(application.kind(), TermKind::Application { .. }).then_some(application)
}

impl OverloadView {
    fn new(term: &Term) -> Option<Self> {
        let original_sort = term.sort();
        let application = match term.kind() {
            TermKind::Application { .. } => term,
            TermKind::Injection { term, .. } => term,
            _ => return None,
        };
        let TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } = application.kind()
        else {
            return None;
        };
        Some(Self {
            original_sort,
            symbol: symbol.clone(),
            sort_arguments: *sort_arguments,
            arguments: arguments.clone(),
        })
    }

    fn lift(
        &self,
        common: Arc<crate::term::Symbol>,
        sort_arguments: Sorts,
        sorts: &SortGraph,
    ) -> Option<Term> {
        if self.arguments.len() != common.argument_sorts.len()
            || sort_arguments.len() != common.sort_variables.len()
        {
            return None;
        }
        let parameters = common
            .sort_variables
            .iter()
            .cloned()
            .zip(sort_arguments.iter().cloned())
            .collect::<BTreeMap<_, _>>();
        let arguments = self
            .arguments
            .iter()
            .zip(&common.argument_sorts)
            .map(|(argument, expected)| {
                let expected = substitute_sort_parameters(expected, &parameters);
                inject_to_sort(argument.clone(), expected, sorts)
            })
            .collect::<Option<Vec<_>>>()?;
        let application = Term::application(common, sort_arguments, arguments);
        inject_to_sort(application, self.original_sort, sorts)
    }
}

/// `term`, an application or an injection of one, lifted to the overload `common` with
/// `sort_arguments`, as overload resolution lifts it ([`Matcher::resolve_overloads`]): each
/// argument injected into `common`'s argument sort, and the application injected back into
/// `term`'s sort. `None` when a sort does not fit. The overload equation of `common` over the
/// application's symbol rewrites the lifted term to `term`, so the two are equal modulo the
/// overload axioms. For the critical-pair unifier (`confluence::unify`), which reads the
/// overload axioms as the matcher does.
pub(crate) fn lift_to_overload(
    term: &Term,
    common: Arc<crate::term::Symbol>,
    sort_arguments: &[Sort],
    sorts: &SortGraph,
) -> Option<Term> {
    OverloadView::new(term)?.lift(common, Sorts::new(sort_arguments), sorts)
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

fn substitute_sort_parameters(sort: &Sort, parameters: &BTreeMap<Name, Sort>) -> Sort {
    match sort.node() {
        SortNode::Variable(name) => parameters.get(name).copied().unwrap_or(*sort),
        SortNode::Application { name, arguments } => Sort::application_of(
            name.clone(),
            arguments
                .iter()
                .map(|argument| substitute_sort_parameters(argument, parameters))
                .collect(),
        ),
    }
}

fn check_duplicate_keys<'a>(
    definition: &Arc<MapDefinition>,
    entries: impl IntoIterator<Item = &'a (Term, Term), IntoIter: Clone>,
    rest: &Option<Term>,
) -> Result<(), FailReason> {
    let entries = entries.into_iter();
    let keys = entries.clone().map(|(key, _)| key);
    // The least key that occurs twice. In entries sorted by key, as `Term::map` stores them,
    // equal keys are adjacent, so one pass over neighbours finds it without copying a key;
    // entries in another order (a pattern's, after its keys were substituted) are counted.
    let duplicate = if keys.clone().is_sorted() {
        keys.clone()
            .zip(keys.skip(1))
            .find(|(left, right)| left == right)
            .map(|(key, _)| key.clone())
    } else {
        let mut counts = BTreeMap::new();
        for (key, _) in entries.clone() {
            *counts.entry(key).or_insert(0usize) += 1;
        }
        counts
            .into_iter()
            .find(|(_, count)| *count > 1)
            .map(|(key, _)| key.clone())
    };
    if let Some(key) = duplicate {
        return Err(FailReason::DuplicateKeys(
            key,
            Term::map(definition.clone(), entries.cloned().collect(), rest.clone()),
        ));
    }
    Ok(())
}

/// [`check_duplicate_keys`] for the entries of a map term, a tree in their stored order, whose
/// repeated keys are adjacent: the summary's adjacent-key flag (`collision`) says whether there
/// is one, so the entries are read only to name the least repeated key of a map that has one.
fn check_stored_duplicate_keys(
    definition: &Arc<MapDefinition>,
    entries: &Items<(Term, Term)>,
    rest: &Option<Term>,
) -> Result<(), FailReason> {
    if !entries.summary().collision {
        return Ok(());
    }
    let key = entries
        .iter()
        .zip(entries.iter().skip(1))
        .find(|(left, right)| left.0 == right.0)
        .map(|(left, _)| left.0.clone())
        .expect("a collision is a pair of adjacent entries of one key");
    Err(FailReason::DuplicateKeys(
        key,
        Term::map_of_items(definition.clone(), entries.clone(), rest.clone()),
    ))
}

/// Whether matching reads a set of `definition`'s sort as holding no element twice: a set that
/// holds one twice matches nothing and is matched by nothing, so that the repeat refutes the
/// match, and a defined instance of a set term holds the elements it fixes as distinct
/// elements, none of them in its rest.
///
/// At the library's Set sort a set holding an element twice is `\bottom`
/// (kk:t35-set-concat-overlap: the concatenation of sets with an element in common has no
/// value), whatever the reading mode. At any other `SET.Set` sort that is the reading
/// `hook-carries` of hook-at-declared-sort (`SetSortKind`); under `dedup` the set is the one
/// holding the element once, which may match, and `rest` names no value for it. So a match that
/// rests on it, a refutation or the claim that its solutions are all the solutions, is made
/// only where a step takes `hook-carries`, a default-mode run, which records it
/// (`open_point::answer_readings`). A strict run stops there, the `open(<parameter>)` halt
/// minted by the caller's poll (`rewrite::apply`, `open_point::stopped_since`), as a match has
/// no opaque atom to carry the split; work that takes no reading leaves the match undecided. A caller asks only where its answer depends on it (a repeat it found,
/// or a side that [`collections::set_side_may_repeat`]), so that a match no reading changes
/// takes none, and reads `false` as the match left undecided, never as another answer.
///
/// Under `rest` the set's value at such an instance is "an element of the declared sort the
/// interpretation chooses, or nothing" (kk:t207-hook-result-sort): whether it matches differs
/// between the interpretations, so the pair left undecided, which states only what holds under
/// every interpretation, is `rest`'s answer. The reading is taken and recorded, as default mode
/// records a `rest`. Under `dedup` the set is the union of its elements, one value the match
/// could decide, which the matcher does not compute.
pub(super) fn elements_read_distinct(definition: &crate::term::SetDefinition) -> bool {
    let Some(point) = definition.set_kind.repeat_open_point() else {
        return true;
    };
    let reading = crate::open_point::chosen_reading(point, false);
    if reading == Some(crate::open_point::REST) {
        crate::open_point::answer_readings(point, &[reading]);
        return false;
    }
    if reading != Some(crate::open_point::HOOK_CARRIES) {
        return false;
    }
    crate::open_point::answer_readings(point, &[reading]) == crate::open_point::Answer::Read
}

/// A set that holds an element twice: at the library's Set sort it is `\bottom`, so it matches
/// nothing and nothing matches it ([`elements_read_distinct`] says where it is so at other
/// sorts). The pattern's elements are checked after the substitution so far, which can make two
/// of them equal. The failure reuses `FailReason::DuplicateKeys`: a set's elements are its keys.
fn check_duplicate_elements(
    definition: &Arc<crate::term::SetDefinition>,
    elements: &[Term],
    rest: &Option<Term>,
) -> Result<(), FailReason> {
    let mut seen = BTreeSet::new();
    let mut duplicates = elements
        .iter()
        .filter(|element| !seen.insert(*element))
        .collect::<Vec<_>>();
    duplicates.sort();
    if let Some(element) = duplicates.first() {
        return Err(FailReason::DuplicateKeys(
            (*element).clone(),
            Term::set(definition.clone(), elements.to_vec(), rest.clone()),
        ));
    }
    Ok(())
}

/// [`check_duplicate_elements`] for a subject's elements, which are stored in the set's order, so
/// a repeat is a pair of neighbours and the tree's summary says whether there is one: no element
/// is read unless there is.
fn check_stored_duplicate_elements(
    definition: &Arc<crate::term::SetDefinition>,
    elements: &Items<Term>,
    rest: &Option<Term>,
) -> Result<(), FailReason> {
    if !elements.summary().collision {
        return Ok(());
    }
    let element = elements
        .iter()
        .zip(elements.iter().skip(1))
        .find(|(left, right)| left == right)
        .map(|(left, _)| left.clone())
        .expect("a collision is a pair of adjacent equal elements");
    Err(FailReason::DuplicateKeys(
        element,
        Term::set_of_items(definition.clone(), elements.clone(), rest.clone()),
    ))
}

/// Whether `term` is an application of a function-typed symbol (`SymbolType::Function`). This is
/// a declaration read, not a role: it covers equation heads and function-typed macros and
/// aliases as well as functions, which is what the matcher's `Evaluate` comparison of two
/// function-typed applications tests.
fn is_function(term: &Term) -> bool {
    matches!(
        term.kind(),
        TermKind::Application { symbol, .. }
            if symbol.attributes.is_computed()
    )
}

fn is_collection(kind: &TermKind) -> bool {
    matches!(
        kind,
        TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. }
    )
}

/// [`crate::open_point::ruled_overload_family`], the one structural test of the row's scope.
fn ruled_overload_family(terms: &[&Term]) -> Option<crate::open_point::OverloadSteps> {
    crate::open_point::ruled_overload_family(terms)
}

fn is_overload_head(definition: Option<&BackendDefinition>, kind: &TermKind) -> bool {
    let (Some(definition), TermKind::Application { symbol, .. }) = (definition, kind) else {
        return false;
    };
    definition.overloads().is_overloaded(&symbol.name)
}

fn same_collection_category(left: &TermKind, right: &TermKind) -> bool {
    matches!(
        (left, right),
        (TermKind::Map { .. }, TermKind::Map { .. })
            | (TermKind::List { .. }, TermKind::List { .. })
            | (TermKind::Set { .. }, TermKind::Set { .. })
    )
}

fn collection_definition_matches(left: &TermKind, right: &TermKind) -> bool {
    match (left, right) {
        (
            TermKind::Map {
                definition: left, ..
            },
            TermKind::Map {
                definition: right, ..
            },
        ) => left == right,
        (
            TermKind::List {
                definition: left, ..
            },
            TermKind::List {
                definition: right, ..
            },
        )
        | (
            TermKind::Set {
                definition: left, ..
            },
            TermKind::Set {
                definition: right, ..
            },
        ) => left == right,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    //! The root policy against the guards it replaced.

    use std::{
        cell::RefCell,
        collections::{BTreeMap, BTreeSet},
    };

    use k_rust_kore::names::WellKnownSymbol;
    use proptest::{
        prelude::*,
        test_runner::{Config, TestRng, TestRunner},
    };

    use super::*;
    use crate::{term::Symbol, tests::generators};

    /// How a transcription of `Matcher::match_one` reads a symbol's role.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    enum Flags {
        /// The declared flags, as `eea634ce` read them before the roles existed.
        Declared,
        /// The roles, as the integration base read them (`c11e4adb`).
        Roles,
    }

    /// What an arm of `Matcher::match_one` decides about the roots of a pair.
    #[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
    enum Arm {
        /// The subject is an equation-head application without evidence, or an uninterpreted
        /// application (the gate).
        Gate,
        /// An arm of its own kind: two domain values, two injections, two collections of one
        /// category, or in `Evaluate` an injection against a collection.
        Kind,
        /// Two applications of one symbol compared by their arguments.
        Decompose,
        /// Refuted by the roots.
        Refute,
        /// Left undecided by the roots.
        Undecided,
    }

    fn symbol(term: &Term) -> Option<&Symbol> {
        match term.kind() {
            TermKind::Application { symbol, .. } => Some(symbol),
            _ => None,
        }
    }

    /// `is_constructor` of the transcribed commit.
    fn head_is_constructor(flags: Flags, term: &Term) -> bool {
        symbol(term).is_some_and(|symbol| match flags {
            Flags::Declared => symbol.attributes.is_constructed(),
            Flags::Roles => symbol.attributes.head_role() == HeadRole::FreeConstructor,
        })
    }

    /// `is_function` of both commits.
    fn head_is_function(term: &Term) -> bool {
        matches!(
            term.kind(),
            TermKind::Application { symbol, .. }
                if symbol.attributes.is_computed()
        )
    }

    /// `is_anywhere_application` of the transcribed commit.
    fn head_is_anywhere_application(flags: Flags, term: &Term) -> bool {
        symbol(term).is_some_and(|symbol| match flags {
            Flags::Declared => {
                let declared = symbol.attributes.declaration();
                declared.anywhere && !declared.declared_function
            }
            Flags::Roles => symbol.attributes.head_role() == HeadRole::EquationHead,
        })
    }

    /// The `injective` read of the decomposition guard of the transcribed commit.
    fn head_is_injective(flags: Flags, symbol: &Symbol) -> bool {
        match flags {
            Flags::Declared => symbol.attributes.declaration().injective,
            // No role carries injectivity (krust reads none from `injective`, kk:t493).
            Flags::Roles => false,
        }
    }

    /// `is_rigid` of the transcribed commit.
    fn head_is_rigid(flags: Flags, term: &Term) -> bool {
        matches!(
            term.kind(),
            TermKind::DomainValue { .. }
                | TermKind::Injection { .. }
                | TermKind::Map { .. }
                | TermKind::List { .. }
                | TermKind::Set { .. }
        ) || symbol(term).is_some_and(|symbol| match flags {
            Flags::Declared => {
                symbol.attributes.is_constructed() || symbol.attributes.macro_or_alias
            }
            Flags::Roles => matches!(
                symbol.attributes.head_role(),
                HeadRole::FreeConstructor | HeadRole::Residual
            ),
        })
    }

    /// `is_rewrite_rigid` of the transcribed commit.
    fn head_is_rewrite_rigid(flags: Flags, term: &Term) -> bool {
        head_is_rigid(flags, term) || head_is_anywhere_application(flags, term)
    }

    /// `is_overload_head`, over the overloaded names of the generated case.
    fn head_is_overload_head(overloaded: &BTreeSet<Name>, term: &Term) -> bool {
        symbol(term).is_some_and(|symbol| overloaded.contains(&symbol.name))
    }

    /// The arms of `Matcher::match_one` from the subject gate to the end
    /// (`git show eea634ce:crates/k-rust-backend/src/matching/mod.rs`, lines 598-803), with
    /// every guard as written there, over the predicates above. `fixed` is the answer of
    /// `subject_head_is_fixed` for an equation-head subject; `can_narrow_overload` is false,
    /// since no overload family of the generated cases has a lesser production. With
    /// [`Flags::Roles`] it transcribes the integration base, where the roles replaced the
    /// declared flags and a pair of applications of one macro or alias symbol that the
    /// decomposition guard does not take is deferred.
    fn transcribed_arm(
        flags: Flags,
        mode: MatchMode,
        pattern: &Term,
        subject: &Term,
        fixed: bool,
        overloaded: &BTreeSet<Name>,
    ) -> Arm {
        let is_constructor = |term| head_is_constructor(flags, term);
        let is_function = head_is_function;
        let is_rigid = |term| head_is_rigid(flags, term);
        let is_rewrite_rigid = |term| head_is_rewrite_rigid(flags, term);
        let is_anywhere_application = |term| head_is_anywhere_application(flags, term);
        let is_overload_head = |term| head_is_overload_head(overloaded, term);
        let subject_head_is_fixed = !is_anywhere_application(subject) || fixed;
        if !subject_head_is_fixed {
            return Arm::Gate;
        }
        match (pattern.kind(), subject.kind()) {
            (TermKind::DomainValue { .. }, TermKind::DomainValue { .. })
            | (TermKind::Injection { .. }, TermKind::Injection { .. }) => Arm::Kind,
            (
                TermKind::Application {
                    symbol: pattern_symbol,
                    ..
                },
                TermKind::Application {
                    symbol: subject_symbol,
                    ..
                },
            ) if (is_constructor(pattern) && is_constructor(subject))
                || (mode == MatchMode::Rewrite
                    && is_rewrite_rigid(pattern)
                    && is_rewrite_rigid(subject))
                || ((head_is_injective(flags, pattern_symbol)
                    || is_anywhere_application(pattern))
                    && pattern_symbol.name == subject_symbol.name)
                || (mode == MatchMode::Evaluate
                    && is_function(pattern)
                    && is_function(subject)) =>
            {
                if pattern_symbol.name != subject_symbol.name {
                    if mode == MatchMode::Rewrite
                        || (is_constructor(pattern) && is_constructor(subject))
                        || (mode == MatchMode::Evaluate
                            && is_overload_head(pattern)
                            && subject.concrete_after_normalization())
                    {
                        return Arm::Refute;
                    }
                    return Arm::Undecided;
                }
                Arm::Decompose
            }
            (left, right) if same_collection_category(left, right) => Arm::Kind,
            (TermKind::Injection { .. }, right)
                if mode == MatchMode::Evaluate && is_collection(right) =>
            {
                Arm::Kind
            }
            (left, TermKind::Injection { .. })
                if mode == MatchMode::Evaluate && is_collection(left) =>
            {
                Arm::Kind
            }
            (
                TermKind::Application {
                    symbol: pattern_symbol,
                    ..
                },
                TermKind::Application {
                    symbol: subject_symbol,
                    ..
                },
            ) if flags == Flags::Roles
                && pattern_symbol.name == subject_symbol.name
                && pattern_symbol.attributes.head_role() == HeadRole::Residual =>
            {
                Arm::Undecided
            }
            _ if (is_overload_head(pattern) && is_rigid(subject))
                || (is_rigid(pattern) && is_overload_head(subject)) =>
            {
                Arm::Refute
            }
            _ if (mode == MatchMode::Rewrite
                && is_rewrite_rigid(pattern)
                && is_rewrite_rigid(subject))
                || (is_rigid(pattern) && is_rigid(subject))
                || (mode == MatchMode::Evaluate
                    && is_rigid(pattern)
                    && subject.concrete_after_normalization()) =>
            {
                Arm::Refute
            }
            // `list_update_cannot_match`, then the deferral: neither reads a root's rigidity.
            _ => Arm::Undecided,
        }
    }

    /// Evidence for every equation-head subject, or for none.
    struct Evidence(bool);

    impl NormalForms for Evidence {
        fn evidence(&mut self, _application: &Term) -> Option<NormalEvidence> {
            self.0.then(NormalEvidence::given)
        }
    }

    /// The facts of a generated pair, whose overloaded productions are given by name.
    struct GeneratedPair<'p> {
        pattern: &'p Term,
        subject: &'p Term,
        overloaded: &'p BTreeSet<Name>,
    }

    impl PairFacts for GeneratedPair<'_> {
        fn same_name(&self) -> bool {
            symbol(self.pattern)
                .zip(symbol(self.subject))
                .is_some_and(|(pattern, subject)| pattern.name == subject.name)
        }

        fn pattern_function_typed(&self) -> bool {
            is_function(self.pattern)
        }

        fn subject_function_typed(&self) -> bool {
            is_function(self.subject)
        }

        fn pattern_overloaded(&self) -> bool {
            head_is_overload_head(self.overloaded, self.pattern)
        }

        fn subject_overloaded(&self) -> bool {
            head_is_overload_head(self.overloaded, self.subject)
        }

        fn subject_concrete(&self) -> bool {
            self.subject.concrete_after_normalization()
        }
    }

    /// The arm the policy selects, in the arm order of `Matcher::match_one`, after checking
    /// that its clash is built from what the refutation rests on.
    fn policy_arm(
        mode: MatchMode,
        pattern: &Term,
        subject: &Term,
        fixed: bool,
        overloaded: &BTreeSet<Name>,
    ) -> Arm {
        let subject_head = classify_value(subject, &mut Evidence(fixed));
        if let Head::Open(Open::EquationHead | Open::Uninterpreted) = subject_head {
            return Arm::Gate;
        }
        let pattern_head = classify_pattern(pattern_reading(mode), pattern);
        let facts = GeneratedPair {
            pattern,
            subject,
            overloaded,
        };
        let policy = matcher_root_policy(mode, pattern_head, subject_head, &facts);
        match (pattern.kind(), subject.kind()) {
            (TermKind::DomainValue { .. }, TermKind::DomainValue { .. })
            | (TermKind::Injection { .. }, TermKind::Injection { .. }) => Arm::Kind,
            (TermKind::Application { .. }, TermKind::Application { .. })
                if matches!(policy, RootPolicy::Decompose) =>
            {
                Arm::Decompose
            }
            (left, right) if same_collection_category(left, right) => Arm::Kind,
            (TermKind::Injection { .. }, right)
                if mode == MatchMode::Evaluate && is_collection(right) =>
            {
                Arm::Kind
            }
            (left, TermKind::Injection { .. })
                if mode == MatchMode::Evaluate && is_collection(left) =>
            {
                Arm::Kind
            }
            _ => match policy {
                RootPolicy::Refute(clash) => {
                    match clash {
                        Clash::Roots(_) => assert!(
                            matches!(
                                (pattern_head, subject_head),
                                (Head::Fixed(_), Head::Fixed(_))
                            ),
                            "two fixed roots"
                        ),
                        Clash::ResidualRoot => assert!(
                            matches!(pattern_head, Head::Residual)
                                || matches!(subject_head, Head::Residual)
                        ),
                        Clash::OverloadFamily => {
                            assert!(facts.pattern_overloaded() || facts.subject_overloaded())
                        }
                    }
                    let built = clash.between(pattern.clone(), subject.clone());
                    assert_eq!(built.into_terms(), (pattern.clone(), subject.clone()));
                    Arm::Refute
                }
                RootPolicy::Decompose | RootPolicy::Undecided => Arm::Undecided,
            },
        }
    }

    /// Whether the root of `term` is an application of a symbol whose role CBC-02-T2 changed
    /// (B1: `constructor` and `anywhere`; B2: a macro or alias; B3: `anywhere`, `function` and
    /// `injective`), or FU-20-T1 changed (B4: uninterpreted), or the kk:t493 ruling changed (a
    /// declared function with `injective`, with or without `anywhere`: krust reads no
    /// injectivity from the attribute, so the role no longer decomposes it), so that the
    /// declared flags and the role disagree.
    fn changed_role(term: &Term) -> bool {
        symbol(term).is_some_and(|symbol| {
            let declared = symbol.attributes.declaration();
            matches!(
                symbol.attributes.head_role(),
                HeadRole::Uninterpreted | HeadRole::Plain
            ) || declared.macro_or_alias
                || (declared.anywhere
                    && !declared.declared_function
                    && declared.symbol_type == crate::term::SymbolType::Constructor)
                || (declared.declared_function
                    && declared.injective
                    && symbol.attributes.is_computed())
        })
    }

    /// One symbol per name, as in a definition: a subject application whose symbol has the
    /// pattern root's name is rebuilt with the pattern's symbol, and `share` rebuilds any
    /// subject application with it, so that pairs of one symbol are frequent.
    fn consistent(pattern: &Term, subject: Term, share: bool) -> Term {
        match (pattern.kind(), subject.kind()) {
            (
                TermKind::Application {
                    symbol: pattern_symbol,
                    ..
                },
                TermKind::Application {
                    symbol: subject_symbol,
                    sort_arguments,
                    arguments,
                },
            ) if share || pattern_symbol.name == subject_symbol.name => {
                Term::application(pattern_symbol.clone(), *sort_arguments, arguments.clone())
            }
            _ => subject,
        }
    }

    /// Acceptance of CBC-02-T4: over the terms of the shared term generators, in every mode,
    /// with and without evidence for an equation-head subject and with every set of overloaded
    /// names, `matcher_root_policy` selects the arm the guards of `eea634ce` selected, except
    /// for a root symbol whose role CBC-02-T2 changed (B1-B3), and the arm the integration
    /// base selected except for uninterpreted roots (B4), whose applications never decompose
    /// and whose subjects always reach the gate.
    #[test]
    fn the_root_policy_selects_the_arms_of_the_guards_it_replaced() {
        let names = [WellKnownSymbol::KCell.as_str(), "LblA", "LblB", "kseq"];
        let strategy = (
            prop_oneof![
                Just(MatchMode::Rewrite),
                Just(MatchMode::Evaluate),
                Just(MatchMode::Implies)
            ],
            generators::term(),
            generators::term(),
            any::<bool>(),
            any::<bool>(),
            prop::sample::subsequence(names.to_vec(), 0..=names.len()),
        );
        let counts = RefCell::new(BTreeMap::<(String, Arm), usize>::new());
        let mut runner = TestRunner::new(Config {
            cases: 8192,
            ..Config::default()
        });
        runner
            .run(
                &strategy,
                |(mode, pattern, subject, share, fixed, overloaded)| {
                    let subject = consistent(&pattern, subject, share);
                    // Pairs decided before the gate: a variable or a conjunction on either
                    // side, and in `Implies` two equal sides.
                    let before_gate = |term: &Term| {
                        matches!(term.kind(), TermKind::Variable(_) | TermKind::And(..))
                    };
                    if before_gate(&pattern)
                        || before_gate(&subject)
                        || (mode == MatchMode::Implies && pattern == subject)
                    {
                        return Ok(());
                    }
                    let overloaded = overloaded.into_iter().map(Name::from).collect();
                    let arm = policy_arm(mode, &pattern, &subject, fixed, &overloaded);
                    let uninterpreted = |term: &Term| {
                        symbol(term).is_some_and(|symbol| {
                            matches!(
                                symbol.attributes.head_role(),
                                HeadRole::Uninterpreted | HeadRole::Plain
                            )
                        })
                    };
                    let reading = if uninterpreted(&pattern) || uninterpreted(&subject) {
                        prop_assert_ne!(arm, Arm::Decompose);
                        if arm == Arm::Refute {
                            let pattern_head = classify_pattern(pattern_reading(mode), &pattern);
                            let subject_head = classify_value(&subject, &mut Evidence(fixed));
                            prop_assert!(
                                (head_is_overload_head(&overloaded, &pattern)
                                    && is_rigid_root(subject_head))
                                    || (is_rigid_root(pattern_head)
                                        && head_is_overload_head(&overloaded, &subject)),
                                "an uninterpreted pair is refuted only by the overload arm (Q2)"
                            );
                        }
                        if uninterpreted(&subject) {
                            prop_assert_eq!(arm, Arm::Gate);
                        }
                        "uninterpreted"
                    } else {
                        let base = transcribed_arm(
                            Flags::Roles,
                            mode,
                            &pattern,
                            &subject,
                            fixed,
                            &overloaded,
                        );
                        prop_assert_eq!(arm, base, "integration base, {:?}", mode);
                        if changed_role(&pattern) || changed_role(&subject) {
                            "changed role"
                        } else {
                            let head = transcribed_arm(
                                Flags::Declared,
                                mode,
                                &pattern,
                                &subject,
                                fixed,
                                &overloaded,
                            );
                            prop_assert_eq!(arm, head, "eea634ce, {:?}", mode);
                            "declared"
                        }
                    };
                    *counts
                        .borrow_mut()
                        .entry((format!("{mode:?} {reading}"), arm))
                        .or_default() += 1;
                    Ok(())
                },
            )
            .unwrap();
        let counts = counts.into_inner();
        for mode in ["Rewrite", "Evaluate", "Implies"] {
            for arm in [
                Arm::Gate,
                Arm::Kind,
                Arm::Decompose,
                Arm::Refute,
                Arm::Undecided,
            ] {
                assert!(
                    counts.contains_key(&(format!("{mode} declared"), arm)),
                    "no {mode} case compared with eea634ce reached {arm:?}: {counts:?}"
                );
            }
        }
    }

    /// The root class of a term in [`the_evaluate_policy_refutes_two_normal_forms_in_either_orientation`]:
    /// a free constructor, a domain value, an injection or an equation-head application, each
    /// ground and concrete after normalization; `None` for any other term.
    fn normal_form_class(term: &Term) -> Option<&'static str> {
        if !term.attributes().variables.is_empty() || !term.concrete_after_normalization() {
            return None;
        }
        match term.kind() {
            TermKind::DomainValue { .. } => Some("domain value"),
            TermKind::Injection { .. } => Some("injection"),
            TermKind::Application { symbol, .. } => match symbol.attributes.head_role() {
                HeadRole::FreeConstructor => Some("free constructor"),
                HeadRole::EquationHead => Some("equation head"),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether two ground normal forms the backend certifies are one value or two does not
    /// depend on which side of a match writes which (K12). A recorded pattern is an equation-head
    /// application read with the evidence an equal subject carries, so in `Evaluate`, with every
    /// equation-head application read with evidence on either side, the policy refutes a pair of
    /// such terms exactly when it refutes the pair exchanged. The other modes read no pattern
    /// evidence and are not symmetric by design (`Rewrite` reads the left-hand side as written,
    /// `Implies` never refutes an equation-head subject by its root).
    #[test]
    fn the_evaluate_policy_refutes_two_normal_forms_in_either_orientation() {
        let counts = RefCell::new(BTreeMap::<(&str, &str, bool), usize>::new());
        // A fixed seed: the reach assertions below read the sample, which a random seed would
        // make vary from run to run.
        let config = Config {
            cases: 8192,
            ..Config::default()
        };
        let rng = TestRng::deterministic_rng(config.rng_algorithm);
        let mut runner = TestRunner::new_with_rng(config, rng);
        runner
            .run(
                &(generators::term(), generators::term(), any::<bool>()),
                |(left, right, share)| {
                    let right = consistent(&left, right, share);
                    let (Some(left_class), Some(right_class)) =
                        (normal_form_class(&left), normal_form_class(&right))
                    else {
                        return Ok(());
                    };
                    let overloaded = BTreeSet::new();
                    let refutes = |pattern: &Term, subject: &Term| {
                        let facts = GeneratedPair {
                            pattern,
                            subject,
                            overloaded: &overloaded,
                        };
                        matches!(
                            matcher_root_policy(
                                MatchMode::Evaluate,
                                classify_value(pattern, &mut Evidence(true)),
                                classify_value(subject, &mut Evidence(true)),
                                &facts,
                            ),
                            RootPolicy::Refute(_)
                        )
                    };
                    let forward = refutes(&left, &right);
                    prop_assert_eq!(
                        forward,
                        refutes(&right, &left),
                        "pattern {:?}, subject {:?}",
                        left,
                        right
                    );
                    let (first, second) = if left_class <= right_class {
                        (left_class, right_class)
                    } else {
                        (right_class, left_class)
                    };
                    *counts
                        .borrow_mut()
                        .entry((first, second, forward))
                        .or_default() += 1;
                    Ok(())
                },
            )
            .unwrap();
        let counts = counts.into_inner();
        // The arms the recorded patterns added are reached: an equation head against each rigid
        // class, and against an equation head (of another symbol, refuted; of its own symbol,
        // compared by arguments).
        for class in ["domain value", "free constructor", "injection"] {
            let pair = if class < "equation head" {
                (class, "equation head", true)
            } else {
                ("equation head", class, true)
            };
            assert!(
                counts.contains_key(&pair),
                "{pair:?} not reached: {counts:?}"
            );
        }
        for refuted in [true, false] {
            let pair = ("equation head", "equation head", refuted);
            assert!(
                counts.contains_key(&pair),
                "{pair:?} not reached: {counts:?}"
            );
        }
    }
}

#[cfg(test)]
mod dense_below_tests {
    //! `DenseBelow` against the ordered-tree reading of the closure it replaced.

    use std::collections::{BTreeMap, BTreeSet};

    use proptest::prelude::*;

    use super::*;

    /// `SortGraph::check_subsort` as it read `below` before `DenseBelow`.
    fn check_subsort_by_closure(
        graph: &SortGraph,
        sub: &Sort,
        sup: &Sort,
    ) -> Result<bool, SortError> {
        if sub == sup {
            return Ok(true);
        }
        let SortNode::Application { name: sub_head, .. } = sub.node() else {
            let SortNode::Variable(name) = sub.node() else {
                unreachable!()
            };
            return Err(SortError::FoundSortVariable(name.clone()));
        };
        let SortNode::Application { name: sup_head, .. } = sup.node() else {
            let SortNode::Variable(name) = sup.node() else {
                unreachable!()
            };
            return Err(SortError::FoundSortVariable(name.clone()));
        };
        if let Some(set) = graph.below.get(sup) {
            if set.contains(sub) {
                return Ok(true);
            }
            if first_sort_variable(sub).is_none() {
                return Ok(false);
            }
        }
        if !graph.constructors.contains(sup_head) && !graph.heads_below.contains_key(sup_head) {
            return Err(SortError::FoundUnknownSort(*sup));
        }
        let variable = first_sort_variable(sub).or_else(|| first_sort_variable(sup));
        let Some(variable) = variable else {
            return Ok(false);
        };
        if sub_head != sup_head
            && !graph
                .heads_below
                .get(sup_head)
                .is_some_and(|heads| heads.contains(sub_head))
        {
            return Ok(false);
        }
        Err(SortError::FoundSortVariable(variable.clone()))
    }

    /// `SortGraph::known_overlap` as it read `below` before `DenseBelow`.
    fn known_overlap_by_closure(graph: &SortGraph, left: &Sort, right: &Sort) -> Option<bool> {
        let (
            SortNode::Application {
                name: left_head, ..
            },
            SortNode::Application {
                name: right_head, ..
            },
        ) = (left.node(), right.node())
        else {
            return None;
        };
        if first_sort_variable(left).is_some()
            || first_sort_variable(right).is_some()
            || (!graph.constructors.contains(left_head)
                && !graph.heads_below.contains_key(left_head))
            || (!graph.constructors.contains(right_head)
                && !graph.heads_below.contains_key(right_head))
        {
            return None;
        }
        Some(match (graph.below.get(left), graph.below.get(right)) {
            (Some(a), Some(b)) => !a.is_disjoint(b),
            (Some(a), None) => a.contains(right),
            (None, Some(b)) => b.contains(left),
            (None, None) => left == right,
        })
    }

    /// Every pair of `queries` answers as the closure does, both questions.
    fn assert_agrees(graph: &SortGraph, queries: &[Sort]) {
        for left in queries {
            for right in queries {
                assert_eq!(
                    graph.check_subsort(left, right),
                    check_subsort_by_closure(graph, left, right),
                    "check_subsort({left:?}, {right:?})"
                );
                assert_eq!(
                    graph.known_overlap(left, right),
                    known_overlap_by_closure(graph, left, right),
                    "known_overlap({left:?}, {right:?})"
                );
            }
        }
    }

    /// The sorts of `graph` plus sorts it does not name: a declared constructor of no node, an
    /// undeclared head, a closed instance of a node's head that is no node, and open sorts.
    fn queries(graph: &SortGraph) -> Vec<Sort> {
        let mut queries = graph
            .below
            .iter()
            .flat_map(|(sup, subs)| std::iter::once(sup).chain(subs))
            .map(|sort| *sort.sort())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        let parameter = Sort::variable("S");
        queries.extend([
            Sort::simple("SortLoose"),
            Sort::simple("SortUndeclared"),
            Sort::application("SortBox", vec![Sort::simple("SortLoose")]),
            parameter,
            Sort::application("SortBox", vec![parameter]),
            Sort::application("SortS0", vec![parameter]),
        ]);
        queries
    }

    /// The closure of `edges` (sub, sup) over `nodes`, each node below itself.
    fn closure(
        nodes: &[Sort],
        edges: &[(usize, usize)],
    ) -> BTreeMap<ClosedSort, BTreeSet<ClosedSort>> {
        let mut below = (0..nodes.len())
            .map(|node| BTreeSet::from([node]))
            .collect::<Vec<_>>();
        // Edges go from a lower to a higher index, so one pass in index order closes them.
        let mut sorted = edges.to_vec();
        sorted.sort_by_key(|&(_, sup)| sup);
        for sup in 0..nodes.len() {
            for &(sub, _) in sorted.iter().filter(|&&(_, edge_sup)| edge_sup == sup) {
                let reached = below[sub].clone();
                below[sup].extend(reached);
            }
        }
        below
            .into_iter()
            .enumerate()
            .map(|(sup, subs)| {
                let closed = |node: usize| ClosedSort::new(nodes[node]).expect("closed node");
                (closed(sup), subs.into_iter().map(closed).collect())
            })
            .collect()
    }

    fn graph_of(nodes: &[Sort], edges: &[(usize, usize)]) -> SortGraph {
        let constructors = nodes
            .iter()
            .map(|sort| sort.name().clone())
            .chain([Name::from("SortLoose"), Name::from("SortBox")])
            .collect::<Vec<_>>();
        SortGraph::from_closure(constructors, closure(nodes, edges))
    }

    #[test]
    fn a_diamond_with_parametric_nodes_answers_as_the_closure() {
        let int = Sort::simple("SortInt");
        let nodes = [
            int,
            Sort::simple("SortExp"),
            Sort::simple("SortKResult"),
            Sort::simple("SortKItem"),
            Sort::application("SortBox", vec![int]),
        ];
        let graph = graph_of(&nodes, &[(0, 1), (0, 2), (1, 3), (2, 3), (4, 3)]);
        assert_agrees(&graph, &queries(&graph));
    }

    #[test]
    fn inserted_nodes_answer_as_the_closure() {
        let mut graph = SortGraph::default();
        graph.insert("SomeSort", [Name::from("ASubsort")]);
        graph.insert("ASubsort", []);
        graph.insert("Other", []);
        let mut queries = queries(&graph);
        queries.push(Sort::simple("Other"));
        assert_agrees(&graph, &queries);
    }

    proptest! {
        /// Random orders of up to 80 sorts, more than one 64-bit word of a row.
        #[test]
        fn random_orders_answer_as_the_closure(
            count in 1_usize..80,
            edges in proptest::collection::vec((0_usize..80, 0_usize..80), 0..240),
        ) {
            let nodes = (0..count)
                .map(|node| Sort::simple(format!("SortS{node}")))
                .collect::<Vec<_>>();
            let edges = edges
                .into_iter()
                .map(|(a, b)| (a % count, b % count))
                .filter(|(a, b)| a < b)
                .collect::<Vec<_>>();
            let graph = graph_of(&nodes, &edges);
            assert_agrees(&graph, &queries(&graph));
        }
    }
}
