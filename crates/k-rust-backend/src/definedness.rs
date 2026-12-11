//! ```toml algorithm
//! id = "backend.definedness.discharge"
//! name = "structural definedness constraint generation and discharge"
//! sites = ["rule_is_defined", "ceil_term", "ceil_predicate", "deduplicate", "ceil_term_walk", "ceil_term_without_attribute", "ceil_term_node", "KeyGroups", "elements_are_apart", "terms_apart", "condition_definedness", "condition_atom_term", "hoist_condition_definedness", "nested_condition_definedness", "beside_members", "request_definedness", "stated_definedness_of", "faithful_conditions", "faithful_equalities"]
//! variable = "t = term size, not counting subterms whose stored ceil_free attribute is true; m = entries of one map or elements of one set; k = nodes of the keys (elements) of one map (set); g = groups of those keys by apartness skeleton; v = variables of one term; y = symbols in the definition; q = ceil equations under one partial function head; R = rewrite rules in the definition; l = definedness predicates of one rule"
//! counters = []
//! no_counter = "definedness has no dedicated counter; MatchingProblems, MatchingPairs and SimplifyInvocations count the matching and predicate simplification it calls"
//! span = "per call"
//! consumes = [{ type = "k_rust_backend::matching::MatchResult", role = "match result" }]
//!
//! [[cost]]
//! mode = "one term (ceil_term)"
//! bound = "O(1) when the term's stored ceil_free attribute is true (term.rs ceil_free); otherwise O(t) visits of one loop over a work list of at most O(t) entries, on a native stack that does not grow with the term, a visit of a ceil_free subterm returning at once and the items of a collection that are not ceil_free reached through its summaries, O(log m) each, and one deduplication clone per obligation emitted, plus, per map or set of at least four keys other than one without rest whose keys share one header and repeat none (read from its summary, no key obligation), O(k) to group its keys by apartness skeleton (term.rs rigid_apart_skeleton_hash, O(1) for a key whose stored may_be_rigid is false, and same_apart_skeleton against each group of the same hash) and, per key, the later keys to check: O(m) to scan them when fewer later keys of its group are skipped than checked, otherwise O(g log m + c log c) to gather and sort the c later keys of other groups and of equal keys; then one apartness check per pair of keys that are not both rigid with one skeleton and per pair of equal keys (at most m^2 / 2, none for distinct keys of one skeleton), each a walk of the two elements' shared fixed-root spine that stops at the first open root, by recursion for eight levels and on a work list below them, with up to two matching problems for a pair of certified ground normal forms, plus O(y) per entry beside a rest and, when the definition declares no membership function at the entry's sorts, one absence atom (rule.rs Absence::new): a single-entry collection built over that rest and, for a map, a binder named apart from the O(v) variables of the key and the rest, plus q matches and one predicate simplification per partial application, and, for an application of a value-production symbol that no ceil equation decides and the simplifier has not certified, one instance-normality scan of it (instance_normal.rs)"
//!
//! [[cost]]
//! mode = "one rule or equation condition (condition_definedness)"
//! bound = "one ceil_term call per Boolean atom and per atom side tested for provable definedness, each bounded as above, plus O(c + k) hashing of the c conditions, the members of their conjunctions and the k known predicates when an obligation is hoisted, and, per obligation stated in place, a scan of the k known predicates and of the conjuncts beside the atom in the conjunctions on its path (Vec::contains), without copying them"
//!
//! [[cost]]
//! mode = "one request's predicates or a summary body's obligations (request_definedness, stated_definedness_of)"
//! bound = "O(1) per term when every term's stored ceil_free attribute is true; otherwise one recursive walk of each predicate, with, per equality, up to two ceil_term calls and, per obligation, a scan of the conjuncts beside the equality in the conjunctions on its path (term_is_provably_defined), and per equality with no side shown defined, two more ceil_term calls and one deduplication of their obligations; then one condition_definedness call as above on the result"
//!
//! [[cost]]
//! mode = "one definition (BackendDefinition::discharge_rewrite_definedness)"
//! bound = "R rule_is_defined calls, each two ceil_term calls, one ceil_predicate over the requires clause, and O(l^2) Vec::contains comparisons, each under a coverage collection (crate::coverage) that keeps the ids of the equations it applies, at most one per equation, and stores them on a rule it discharges"
//! ```
//!
//! Structural definedness (ceil) constraint generation and rewrite-rule definedness discharge, one
//! pass over the term, a loop over an explicit work list that skips subterms whose
//! construction-time `ceil_free` attribute is true, plus apartness checks over the pairs of map
//! keys and set elements that grouping them by apartness skeleton does not decide, with one
//! `FxHashSet` deduplication of the whole list; no counter.

use std::sync::Arc;
use std::{borrow::Cow, collections::HashSet};

use k_rust_kore::measure::{self, Algorithm};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::{
    deferred::DeferredOutcome,
    definition::BackendDefinition,
    matching::{
        InjectionEquality, MatchMode, MatchResult, SortGraph, match_injection_equality,
        match_terms_in_definition,
    },
    rewrite::{Pattern, Truth, predicates_truth, substitute_predicates},
    rule::{
        Absence, ClassifiedAxiom, KeyedCollection, Predicate, RewriteRule, RuleRhs,
        applicable_groups, term_index,
    },
    simplify::{
        EquationInstances, Instance, SimplificationOptions, equation_instances,
        simplify_predicates_with_solver, term_is_provably_defined,
    },
    smt::{NoSolver, SmtSolver},
    stop::Stoppable,
    substitution::substitute,
    term::{
        InjectionComparison, Name, Sort, SortNode, Term, TermKind, Variable, VariableKind,
        head::{Apart, ConstructorGround, certified_ground_normal_form},
        rigid_apart_skeleton_hash, same_apart_skeleton,
    },
};

mod claim_validation;

pub(crate) fn rule_is_defined(definition: &BackendDefinition, rule: &RewriteRule) -> bool {
    if rule.computed_attributes.undefined_symbols.is_empty() {
        return true;
    }
    let RuleRhs::Term(rhs) = &rule.rhs else {
        return false;
    };
    right_side_owes_nothing(definition, rule, rhs, Requires::OwesNothing)
}

/// What [`right_side_owes_nothing`] takes of a rule's `requires`.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Requires {
    /// The requires owes no obligation itself, and its atoms are not assumed: the load's
    /// discharge of a rewrite rule's definedness ([`rule_is_defined`]).
    OwesNothing,
    /// The requires holds: its atoms and its own obligations are known (an atom
    /// `\equals(c, true)` holds only where `c` denotes, so each obligation of `c` holds there too).
    Holds,
}

/// Whether every definedness obligation of `rhs`, the right side of `rule`, is one the rule's
/// instance already has: an obligation of its left side (an instance where the rule applies is
/// one where the left side denotes), or, where `requires` is [`Requires::Holds`], one of the
/// requires' atoms (flattened through `\and`) or of their obligations. A rule whose definedness
/// depends on an impure application in an operand a conditional never evaluates is not shown
/// defined.
fn right_side_owes_nothing(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    rhs: &Term,
    requires: Requires,
) -> bool {
    right_side_left_owing(definition, rule, rhs, requires).is_ok_and(|left| left.is_empty())
}

/// The obligations [`right_side_owes_nothing`] finds the instance does not have, empty exactly
/// where it holds: where `requires` is [`Requires::OwesNothing`] and the requires owes an
/// obligation itself, those obligations; otherwise the obligations of `rhs` that neither the left
/// side nor the requires discharges, in the walk's order. The walk's [`DeferredOutcome`] where it
/// gives one.
fn right_side_left_owing(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    rhs: &Term,
    requires: Requires,
) -> Result<Vec<Predicate>, DeferredOutcome> {
    let lhs = ceil_term(definition, &rule.lhs)?;
    let mut owed = Vec::new();
    for predicate in rule.requires.iter() {
        owed.extend(ceil_predicate(definition, predicate)?);
    }
    if requires == Requires::OwesNothing && !owed.is_empty() {
        return Ok(owed);
    }
    // The requires' atoms as written, and as the simplification a ceil equation's condition
    // takes (`simplified_ceil_condition`) states them, so that an obligation an instance of
    // one states is compared with the atom in the same form.
    let mut atoms: Vec<Predicate> = Vec::new();
    if requires == Requires::Holds {
        let mut written = Vec::new();
        for predicate in rule.requires.iter() {
            conjuncts(predicate, &mut written);
        }
        let written: Vec<Predicate> = written.into_iter().cloned().collect();
        for predicate in simplified_ceil_condition(definition, written.clone()) {
            let mut simplified = Vec::new();
            conjuncts(&predicate, &mut simplified);
            atoms.extend(simplified.into_iter().cloned());
        }
        atoms.extend(written);
    }
    // A disjoint set concatenation is read by SET.concat's host-domain row inside `ceil_term`
    // (kk:t35), in every walk, so it needs no case here.
    let discharged = |predicate: &Predicate| {
        (requires == Requires::Holds && *predicate == Predicate::True)
            || lhs.contains(predicate)
            || owed.contains(predicate)
            || atoms.contains(predicate)
    };
    let mut rhs = ceil_term(definition, rhs)?;
    rhs.retain(|predicate| !discharged(predicate));
    // The existence check reads the text; it executes nothing, so no operand is kept from
    // evaluation here, and a deferred atom is decided by what it means (`\ceil(t)`).
    if requires == Requires::Holds {
        rhs = deferred_atoms_walked(definition, rhs, &discharged);
        rhs.retain(|predicate| !literals_apart(definition, predicate));
    }
    // An obligation the instance's facts imply in another form (`0 <=Int E` for `E >=Int 0`):
    // the integer readers refute the facts beside its negation, asking nothing
    // (`confluence::conditions::implied_by_integers`). With no fact, an obligation the readers'
    // range facts make true alone (`Y -Int minInt(Y, X) >=Int 0`, `maxInt(Y, 0) >=Int 0`).
    if requires == Requires::Holds && !rhs.is_empty() {
        let known: Vec<Predicate> = atoms
            .iter()
            .chain(&lhs)
            .chain(&owed)
            .filter(|predicate| **predicate != Predicate::True)
            .cloned()
            .collect();
        rhs.retain(|predicate| {
            !crate::confluence::conditions::implied_by_integers(definition, &known, predicate)
                && !implied_by_hook_domain(definition, &known, predicate)
        });
    }
    Ok(rhs)
}

/// `obligations`, each deferred atom `Defined(t)` replaced by the obligations of `t`'s own
/// definedness walk ([`ceil_term`]) that `discharged` leaves, in the walk's order and
/// deduplicated; for the existence check ([`right_side_left_owing`] under [`Requires::Holds`]).
///
/// `Defined(t)` means `\ceil(t)` (`Predicate::Defined`); it differs only in how an execution
/// decides it: an operand a short-circuiting reading skips is never evaluated there. The
/// existence check is a reading of the text, not an execution: it performs nothing, and an atom
/// is never over an impure application (`deferred_obligations` gives its outcome instead). So
/// the walk's obligations, which together imply `\ceil(t)` as they do for any term, stand in for
/// the atom: a set of one element with no rest owes only its element's definedness (one element
/// has no other to share a value with) at the library's sort, and at a cell-collection or other
/// `SET.Set` sort where the text writes its element symbol's F1 sentence; elsewhere at such a
/// sort a set with an element, and anywhere there a set of two, keeps the set's one opaque
/// `\ceil` in this walk, which takes no reading (`SetSortKind`). The walk's own deferred atoms (of the conditionals' operands inside `t`)
/// are walked in turn, each subject at most once. An atom whose walk gives its outcome stays
/// owed as it is.
fn deferred_atoms_walked(
    definition: &BackendDefinition,
    obligations: Vec<Predicate>,
    discharged: &dyn Fn(&Predicate) -> bool,
) -> Vec<Predicate> {
    let mut left: Vec<Predicate> = Vec::with_capacity(obligations.len());
    let mut walked: Vec<Term> = Vec::new();
    let mut pending: Vec<Predicate> = obligations.into_iter().rev().collect();
    while let Some(obligation) = pending.pop() {
        if let Predicate::Defined(subject) = &obligation {
            if walked.contains(subject) {
                continue;
            }
            if let Ok(walk) = ceil_term(definition, subject) {
                walked.push(subject.clone());
                pending.extend(walk.into_iter().filter(|p| !discharged(p)).rev());
                continue;
            }
        }
        if !left.contains(&obligation) {
            left.push(obligation);
        }
    }
    left
}

/// Whether `predicate` is a disequality `\not(l = r)` of two ground terms whose values every
/// model gives are distinct literals ([`model_literal`]); for the existence check.
///
/// Two set elements (map keys) that are applications of equation heads are not apart by their
/// shape (`elements_are_apart`), so the walk owes their disequality. Where the definition's own
/// equations and hooks evaluate each to a literal, applying no claim, each step is an axiom of
/// the text or a hook's value (kk:t405-hook-attribute A), so in every model each side denotes
/// its literal; two different literals of one hooked sort (or one sort injection of such) are
/// different values, and the disequality holds in every model.
fn literals_apart(definition: &BackendDefinition, predicate: &Predicate) -> bool {
    let Predicate::Not(inner) = predicate else {
        return false;
    };
    let Predicate::Equals(left, right) = inner.as_ref() else {
        return false;
    };
    if !left.attributes().variables.is_empty() || !right.attributes().variables.is_empty() {
        return false;
    }
    let (Some(left), Some(right)) = (
        model_literal(definition, left),
        model_literal(definition, right),
    ) else {
        return false;
    };
    let literal = |term: &Term| match term.kind() {
        TermKind::Injection { source, term, .. } => (Some(*source), term.clone()),
        _ => (None, term.clone()),
    };
    let ((left_from, left), (right_from, right)) = (literal(&left), literal(&right));
    left_from == right_from && left.sort() == right.sort() && left != right
}

/// The literal every model gives the ground `term`: the result of its evaluation by the
/// definition's equations and hooks ([`BackendDefinition::ground_evaluation`], taking no reading
/// and noting no fact) where it is a domain value of a sort the definition gives the Bool, Int
/// or String domain by its hook (one text per value), or one sort injection of one, and the
/// evaluation applied no claim (a `simplification` or a ceil equation, kk:t217-simp-ens). The
/// evaluation runs with coverage suspended: it is not part of the walk whose applied equations
/// the caller reads.
fn model_literal(definition: &BackendDefinition, term: &Term) -> Option<Term> {
    let (res, _, _) = crate::coverage::collect_tie(|| definition.ground_evaluation(term));
    let (value, applied) = res?;
    let literal = match value.kind() {
        TermKind::Injection { term, .. } => term,
        _ => &value,
    };
    let TermKind::DomainValue { sort, .. } = literal.kind() else {
        return None;
    };
    let hooked = [
        crate::term::DomainKind::Bool,
        crate::term::DomainKind::Int,
        crate::term::DomainKind::String,
    ]
    .into_iter()
    .any(|kind| definition.has_domain(sort, kind));
    let claims = definition
        .classified_axioms()
        .iter()
        .filter_map(|axiom| match axiom {
            ClassifiedAxiom::Simplification { attributes, .. }
            | ClassifiedAxiom::Ceil { attributes, .. } => Some(attributes.unique_id.as_str()),
            ClassifiedAxiom::Rewrite { .. } | ClassifiedAxiom::Function { .. } => None,
        })
        .collect::<FxHashSet<&str>>();
    (hooked && applied.iter().all(|id| !claims.contains(id.as_str()))).then_some(value)
}

/// Whether `term` is a concatenation of the library's Set (`SET.concat`, kk:t405-hook-attribute
/// [ruling.kore] (2)) of a set `X` and of a difference `Y -Set X` (`SET.difference`) whose
/// subtrahend is that same `X`, in either order: a shape whose own definedness holds wherever
/// its operands denote, whatever they are.
///
/// `Y -Set X` is the set of the items of `Y` that are not items of `X`, a value at every two
/// sets (kk:t503-set-difference-intersection, settled), so it shares no item with `X`; the
/// concatenation of two sets with no item in common has a value
/// (kk:t35-set-concat-overlap, settled). The operands' own obligations are not this shape's: the
/// walk states them separately ([`ceil_term_node`] walks an application's arguments), so they
/// stay owed. At another `SET.Set` sort than the library's K's text does not state
/// `SET.difference` ([`crate::term::SetSortKind`]), and the shape is not taken.
///
/// It is the evaluator of `SET.concat`'s row of `builtin::HOST_HOOK_DOMAINS`
/// (`builtin::DomainEvaluator::DisjointSetOperands`), so every reader of the table takes the shape
/// as defined at defined operands: the existence walk under every `Requires`, the simplifier and
/// the solver's domain plan ([`apply_ceil_equation`]).
///
/// The concatenation of two sets that list their elements, every element of one apart from every
/// element of the other, is shown too ([`keys_disjoint`]): the sets share no item. This alone is
/// taken at a Set cell collection's sort, where kk:t405-hook-attribute [ruling] A states the
/// concatenation of two collections with no instance in common (the collection of the
/// instances of both); a shared or undecided instance is not shown, and stays open
/// (kk:t207-hook-result-sort (5)). At another sort (t207 (7)) nothing is taken.
pub(crate) fn disjoint_set_concatenation(definition: &BackendDefinition, term: &Term) -> bool {
    let hooked =
        |symbol: &crate::term::Symbol, hook: &str| symbol.attributes.hook.as_deref() == Some(hook);
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return false;
    };
    let Some(crate::term::CollectionMetadata::Set(set)) = &symbol.attributes.collection else {
        return false;
    };
    if !hooked(symbol, "SET.concat") || arguments.len() != 2 {
        return false;
    }
    match set.set_kind {
        crate::term::SetSortKind::Library => {}
        crate::term::SetSortKind::CellCollection => {
            return keys_disjoint(definition, &arguments[0], &arguments[1]);
        }
        crate::term::SetSortKind::Other { .. } => return false,
    }
    let subtracts = |difference: &Term, subtrahend: &Term| {
        matches!(
            difference.kind(),
            TermKind::Application { symbol, arguments, .. }
                if hooked(symbol, "SET.difference")
                    && arguments.len() == 2
                    && arguments[1] == *subtrahend
        )
    };
    subtracts(&arguments[1], &arguments[0])
        || subtracts(&arguments[0], &arguments[1])
        || keys_disjoint(definition, &arguments[0], &arguments[1])
}

/// Whether `term` is a concatenation of maps (`MAP.concat`) of two operands with no key in
/// common, shown by [`keys_disjoint`]: such a concatenation has a value at defined operands
/// (kk:t36-map-concat [ruling.kore] (3), settled; at a Map cell collection's sort
/// kk:t405-hook-attribute [ruling] A, the collection of both). It is the evaluator of
/// `MAP.concat`'s row of `builtin::HOST_HOOK_DOMAINS` (`builtin::DomainEvaluator::DisjointMapKeys`),
/// which reads it only at the library's Map sort and a Map cell collection's
/// (`builtin::HostSort::Map`), never at another Map sort (kk:t207-hook-result-sort (7)). The
/// operands' own obligations stay owed, as at [`disjoint_set_concatenation`].
pub(crate) fn disjoint_map_concatenation(definition: &BackendDefinition, term: &Term) -> bool {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return false;
    };
    let Some(crate::term::CollectionMetadata::Map(map)) = &symbol.attributes.collection else {
        return false;
    };
    symbol.attributes.hook.as_deref() == Some("MAP.concat")
        && symbol.name == map.symbols.concat
        && matches!(arguments.as_slice(), [left, right] if keys_disjoint(definition, left, right))
}

/// The keys of `operand` where it lists them all: a map's keys or a set's elements, where it has
/// no rest. `None` for every other term, whose keys are unknown (a variable, an application, a
/// collection with a rest).
fn listed_keys(operand: &Term) -> Option<Vec<&Term>> {
    match operand.kind() {
        TermKind::Map {
            entries,
            rest: None,
            ..
        } => Some(entries.iter().map(|(key, _)| key).collect()),
        TermKind::Set {
            elements,
            rest: None,
            ..
        } => Some(elements.iter().collect()),
        _ => None,
    }
}

/// Whether two operands of a concatenation of maps or of sets share no key (element): both list
/// their keys ([`listed_keys`]), and every key of one is apart from every key of the other, each
/// pair decided by the apartness the definedness walk reads of a collection's own keys
/// ([`elements_are_apart_read`]: a separation that rests on a reading is taken only where the
/// work takes that reading). Where a pair is not shown apart, or an operand's keys are unknown,
/// the answer is no: disjointness is never assumed, and the caller leaves the concatenation's
/// definedness open (never false). One function for both rows, `SET.concat`'s and `MAP.concat`'s
/// (kk:t35-set-concat-overlap, kk:t36-map-concat), whose conditions are one: no key in common.
///
/// The term builder merges a concatenation with an operand of listed keys into one collection
/// (`Term::collection_application`), so an application built by it never holds such an operand;
/// this decides the applications built otherwise, and an operand of unlisted keys stays
/// undecided.
pub(crate) fn keys_disjoint(definition: &BackendDefinition, left: &Term, right: &Term) -> bool {
    let (Some(left), Some(right)) = (listed_keys(left), listed_keys(right)) else {
        return false;
    };
    left.iter().all(|one| {
        right
            .iter()
            .all(|other| elements_are_apart_read(definition, one, other))
    })
}

/// The conjuncts of `predicate`, flattened through `\and`, pushed onto `output`.
fn conjuncts<'a>(predicate: &'a Predicate, output: &mut Vec<&'a Predicate>) {
    match predicate {
        Predicate::And(members) => {
            for member in members.iter() {
                conjuncts(member, output);
            }
        }
        _ => output.push(predicate),
    }
}

/// The definedness obligations of `term`, deduplicated: the ceil of every partial application
/// (or the instance of its ceil equation), the ceil of every set variable, the disequalities
/// and not-in atoms of every map and set, and the equality of the first conjuncts of the sides
/// of every term-level `\and` whose first conjuncts differ (`and_side`), in the order
/// `ceil_term_walk` gives.
///
/// An operand of `#if`, `andThenBool` or `orElseBool` that is not evaluated states its
/// definedness as deferred atoms (`crate::deferred`); when that definedness depends on an impure
/// application the result is the [`DeferredOutcome`], which the caller turns into its step's
/// unsupported-hook stop: no constraint states it.
pub fn ceil_term(
    definition: &BackendDefinition,
    term: &Term,
) -> Result<Vec<Predicate>, DeferredOutcome> {
    let _span = measure::algorithm_span(Algorithm::BackendDefinedness);
    ceil_term_walk(definition, term, AtCeilFree::Skip)
}

impl BackendDefinition {
    /// Whether the term `term` is shown to exist in this definition: it is ground (no variable
    /// of either kind) and its definedness walk ([`ceil_term`]) states no obligation other than
    /// `\top`, with no deferred operand left undecided. This is the one existence predicate a
    /// client reads on an execution leaf, a reached state or a matched state; a search match
    /// states the same walk of each binding.
    ///
    /// A ground term denotes at most one element, and exactly one when every obligation of its
    /// walk holds: the `\ceil` of each application of a partial function, unless
    /// `apply_ceil_equation` states it otherwise by the first of these that applies: the
    /// source-checked observation catalog (`crate::observation`, below), whose domain is then the
    /// obligation; an unconditional ceil equation of this definition that matches it with a usable
    /// instance (its condition, simplified, is then the obligation); or, for an application of a
    /// `value-production` symbol that no equation reduces on any instance (that declaration makes
    /// such an application a value of its sort, [`Self::irreducible_application_is_defined`]),
    /// nothing, unless a ceil equation decides otherwise (one whose matching, instance or
    /// condition is left undecided keeps the `\ceil` owed); the disequality of each pair of map
    /// keys or set elements not shown apart
    /// (`elements_are_apart`, which does not separate two applications of an equation head, even
    /// of one shape such as `a[4]` and `a[5]`); and, for a term-level `\and`, the equality of its
    /// sides' first conjuncts. So the term exists when every obligation is `\top`.
    ///
    /// The catalog reads only source axioms it has checked, at a head where no other ceil or
    /// value row could state the domain differently, and is built once per loaded definition. It
    /// gives a domain for four shapes:
    /// - a sort projection `project:S(X)` whose one ceil equation is the unconditional
    ///   image-domain `\ceil(project:S(X)) = \exists V. X = E[V]` (`E` a spine of injections and
    ///   `kseq(_, dotk)` around `V`), with its one unconditional forward equation and its guarded
    ///   inverse: it owes nothing on an input that matching shows an instance `E[v]` (the witness
    ///   `v` is a subterm of the input, whose definedness the walk owes anyway), `\bot` on an
    ///   input that matching decides off the image, and the catalog gives nothing otherwise;
    /// - a hooked map lookup owes its key's `MAP.in_keys` membership in the map;
    /// - a hooked list access at a fixed index `i`, or a removal of `n` items from the front,
    ///   owes the length bound `size >= i + 1` or `size >= n`; the map and list domains are
    ///   `Bool` terms, never `\top`, so this judgement does not discharge them;
    /// - a field `f(p)`, with `p` of a sort whose complete no-junk axiom (no equation head can
    ///   build the sort) lists one head, a free constructor `c` with no row of its own, owes
    ///   nothing when `f` is a declared, unhooked, pure function whose one row at these sort
    ///   arguments, across the function, simplification and ceil theories, is the unconditional
    ///   `f(c(X1, ..., Xn)) = Xi` with distinct variables: every element of the sort is some
    ///   `c(a1, ..., an)`, so `f(p)` is `ai`.
    ///
    /// The walk runs in [`EvaluationMode::Proof`](crate::evaluation::EvaluationMode::Proof)
    /// whatever scope the caller has open, so a ceil equation's condition never reads a value the
    /// definition leaves to the implementation (`Set2List`'s order, say): the answer is a function
    /// of the term and the definition, the same on a leaf read back as anywhere else. A stop of the caller's request inside a ceil condition's simplification leaves that
    /// condition owed, so the answer is then `false`, never a wrong `true`.
    ///
    /// An application of a hooked `value-production` symbol whose hook k-rust does not evaluate
    /// is discharged like any other irreducible one: the walk reads the definition's
    /// declarations, not whether the hook ran. A client that must not rest on such a value reads
    /// the run's unsupported-hook records (k-rust-fuzz does, at run level).
    ///
    /// It accepts every ground term whose stored `ceil_free` attribute is true at once (the walk
    /// would skip it: such a term owes nothing under every definition, term.rs `ceil_free`), and
    /// beyond those, among others, a term holding an irreducible `value-production` application
    /// (SIMPLE's stored `a[4]`), a partial application whose unconditional ceil equation's
    /// condition simplifies to `\top`, a sort projection on an instance of its exact image, a
    /// field of a one-constructor sort as above (`f(h(3))` included, `h` a total function with no
    /// equation at `3`), or a map or set whose keys k-rust shows apart. Solver-free, with one memo
    /// of instance normality per call.
    ///
    /// It takes no reading of KCore's parameters, whatever scope the caller has open
    /// (`open_point::reading_free`): a step of the walk resting on one is left owed, so the answer
    /// holds in every reading. [`Self::ground_defined_in_scope`] is the same walk under the
    /// readings of the caller's scope.
    #[must_use]
    pub fn ground_defined(&self, term: &Term) -> bool {
        crate::open_point::reading_free(|| self.ground_defined_in_scope(term))
    }

    /// Whether the ground `term` is shown to exist under the readings of the innermost open
    /// reading scope: the walk of [`Self::ground_defined`], whose steps answer KCore's parameters
    /// as that scope's work does (`crate::open_point`). In a default-mode scope a step resting on
    /// a decided parameter takes its reading, which the scope records (two literals of a
    /// hookless sort as keys of one map are apart under `distinct-elements` of
    /// `hookless-token-literal`); in a strict scope that step stops, the scope records the point,
    /// and its obligation stays owed, so the term is not shown to exist; with no scope open, or
    /// in a withholding one, the answer is [`Self::ground_defined`]'s. Work whose answer is about
    /// a run (a state match inside it) asks this, inside the run's mode.
    #[must_use]
    pub fn ground_defined_in_scope(&self, term: &Term) -> bool {
        let attributes = term.attributes();
        if !attributes.variables.is_empty() {
            return false;
        }
        if term.ceil_free() {
            return true;
        }
        crate::evaluation::with_evaluation(crate::evaluation::EvaluationMode::Proof, || {
            crate::instance_normal::with_scan_memo(|| ceil_term(self, term))
        })
        .is_ok_and(|obligations| only_top(&obligations))
    }

    /// The `total` claims that the evaluation of the ground `term` refutes at a ground input
    /// ([`crate::path_facts::ContradictedClaim::ground`]), in the order found: each an
    /// application of a symbol declared `total` (or `functional`) that the definition's own
    /// equations or hooks give no value. Empty where `term` is not ground, where the evaluation
    /// refutes none, or where it took a reading of KCore's parameters or met any other fact a
    /// model may choose: the answer holds of every model, whatever a run's scope.
    ///
    /// The evaluation is the simplifier's, in `Proof` mode (only values that are consequences of
    /// the definition), in a strict scope that takes no reading, under the load's poll budget,
    /// and with the thread's notes set aside, so that it decides nothing in an enclosing run and
    /// reads nothing of one. A record found before the budget ends is a refutation all the same:
    /// it rests on no assumption.
    #[must_use]
    pub fn ground_total_refutations(&self, term: &Term) -> Vec<crate::simplify::ContradictedTotal> {
        crate::open_point::reading_free(|| self.total_refutations_in_scope(term, false))
    }

    /// [`Self::ground_total_refutations`], with the evaluation reading KCore's parameters as a
    /// default-mode run under the named readings `named` reads them: at a point `named` names by
    /// its reading, elsewhere by the registry's decided default, recorded. The refutations found,
    /// with the readings the evaluation took (sorted, each once): each refutation holds of every
    /// model under those readings, and where they are none, of every model
    /// ([`Self::ground_total_refutations`] finds it too). Empty where the evaluation stopped at a
    /// point no default reads, or met any fact a model may choose but a reading.
    ///
    /// A run in strict mode asks this too: the readings say where a strict run stops, since the
    /// refutation it would rest on is one only under them.
    #[must_use]
    pub fn total_refutations_by_default(
        &self,
        term: &Term,
        named: crate::open_point::NamedReadings,
    ) -> (
        Vec<crate::simplify::ContradictedTotal>,
        Vec<crate::open_point::ParameterReading>,
    ) {
        let scope = crate::open_point::ReadingScope::enter_named(
            crate::open_point::ReadingMode::Default,
            named,
        );
        let refutations = self.total_refutations_in_scope(term, true);
        let readings = scope.readings();
        if scope.opened().is_some() {
            return (Vec::new(), Vec::new());
        }
        (refutations, readings)
    }

    /// The refutations of [`Self::ground_total_refutations`], the evaluation reading in the
    /// caller's scope: a reading it takes is a path fact the answer may rest on where
    /// `readings_taken` (the caller records the scope's readings), and makes it empty otherwise.
    fn total_refutations_in_scope(
        &self,
        term: &Term,
        readings_taken: bool,
    ) -> Vec<crate::simplify::ContradictedTotal> {
        if !term.attributes().variables.is_empty() {
            return Vec::new();
        }
        let ((), facts) = crate::path_facts::discarded(|| {
            crate::path_facts::collect(|| {
                crate::stop::detached(|| {
                    crate::confluence::budgeted(|| {
                        crate::evaluation::with_evaluation(
                            crate::evaluation::EvaluationMode::Proof,
                            || {
                                if let Err(stop) = crate::simplify::simplify(
                                    self,
                                    term,
                                    crate::simplify::SimplificationOptions::default(),
                                ) {
                                    // The answer is the records collected, not the simplified
                                    // term: a record found before the stop rests on no
                                    // assumption, and the stop only cut the search for more
                                    // short.
                                    stop.forgo_refinement();
                                }
                            },
                        );
                    });
                });
            })
        });
        let facts = facts.all();
        // A value a model may choose, a reading the caller does not record or a hook left
        // unevaluated makes the work rest on something besides the definition's sentences.
        if facts.iter().any(|fact| match fact {
            crate::path_facts::PathFact::ContradictedClaim(claim) => !claim.ground,
            crate::path_facts::PathFact::ParameterReading(_) => !readings_taken,
            _ => true,
        }) {
            return Vec::new();
        }
        facts
            .iter()
            .filter_map(|fact| match fact {
                crate::path_facts::PathFact::ContradictedClaim(claim) => claim.total().cloned(),
                _ => None,
            })
            .collect()
    }

    /// Whether the equation `rule` (a function's or an `anywhere` one) is shown to give every
    /// instance where it applies a value, in every model and under every reading but those the
    /// caller's scope takes where the decision rests on one (an instance of a ceil claim,
    /// [`check_ceil_claim_instance`], and kk:t397's `functional-axiom` at an application the walk
    /// meets, [`functional_axiom_asked`]; with no run's scope open, none is taken): its right side
    /// is a term that denotes wherever its `requires` holds, and its `ensures` holds there.
    ///
    /// The right side denotes where each obligation its definedness walk states ([`ceil_term`])
    /// is one the instance has: an obligation of the left side, an atom of the `requires`, or an
    /// obligation of one (`Requires::Holds`). So a right side of constructors and symbols with
    /// one value at every argument owes nothing; an application of a hook whose domain the text
    /// states by a ceil equation at the hooked symbol owes that equation's condition, which the
    /// `requires` may state (`X /Int Y` under `requires Y =/=Int 0`). A concatenation of the
    /// library's Set of a set `X` and of `Y -Set X`, in either order, owes nothing of its own
    /// (`SET.concat`'s row of `builtin::HOST_HOOK_DOMAINS`, shown by
    /// `disjoint_set_concatenation`: the difference shares no item with `X`,
    /// kk:t503-set-difference-intersection, and the concatenation of sets with no item in common
    /// has a value, kk:t35-set-concat-overlap); its operands owe what they owe. So
    /// `S1 |Set S2 = S1 (S2 -Set S1)` gives every instance a value, and `S1 S2` is not shown. A
    /// deferred atom (an operand `#if` does not evaluate) is read as the `\ceil` it means, by its
    /// subject's own walk ([`deferred_atoms_walked`]), so `#if B #then SetItem(X) #else .Set #fi`
    /// owes nothing. A disequality of two ground set elements (map keys) whose values the text's
    /// equations and hooks give as different literals is discharged ([`literals_apart`]). The
    /// `ensures` holds where each of its atoms is one of the `requires`' atoms; any other
    /// `ensures` is not decided.
    ///
    /// A decision that rests on a ceil equation the text states at a hooked symbol, as an axiom
    /// (no `simplification`), is conditional on that equation: it holds of the models of the
    /// text's own sentences, and whether the sentence agrees with the hook's meaning is the
    /// hook-never-paired form's question (`k_rust::whole_text`), which this does not answer. A
    /// text is not consistent on this decision alone. A ceil equation at a hooked symbol that
    /// carries `simplification` is a claim (kk:t217), and a decision never rests on it: it is
    /// shown only where a row of `builtin::HOST_HOOK_DOMAINS` gives the claim's condition
    /// ([`Self::ceil_claim_row`]), and then rests on that row. The disjoint concatenation rests
    /// on the hooks' values as K's text states them in those two entries, likewise.
    ///
    /// The walk runs as the load's discharge does (detached, under the check's budget), and in
    /// `Proof` mode with no reading. It shows nothing where any step answered an open point, or
    /// rested on a reading of the load (kk:t491's production value), except the readings the
    /// decision asks in the caller's scope after the walk: an instance of a ceil claim whose set
    /// variables' one element rests on a reading ([`check_ceil_claim_instance`]), and kk:t397's
    /// `functional-axiom` at an application whose one value rests on `functional{}()` alone
    /// ([`functional_axiom_asked`]), each taken provisionally inside the walk; nor where
    /// it met a budget or stack stop, or where it applied a ceil equation at a symbol that is not
    /// hooked: such an equation is a lemma about the equations' models, true in some and false in
    /// others, and a definedness it gives would rest on it. So with a simplification equation, a
    /// claim and not a sentence of the theory (kk:t217). A function equation of the text the walk
    /// applied is an axiom, and the decision rests on nothing beyond the text by it, where its
    /// unfolding is well founded (`applied_beyond_axioms`). A rule declared
    /// `preserves-definedness` is judged by its terms, not by the declaration, and one holding an
    /// open literal or resting on a reading of its K text is not shown.
    ///
    /// [`Self::equation_value_not_shown`] says why, where it is not shown.
    #[must_use]
    pub fn equation_gives_a_value(&self, rule: &RewriteRule) -> bool {
        self.equation_not_shown(rule, false).is_none()
    }

    /// Why [`Self::equation_gives_a_value`] does not show that `rule` gives every instance where
    /// it applies a value: `None` exactly where it shows it, otherwise the first cause in the
    /// order that function checks them, a report of what is left undischarged, which decides
    /// nothing. Where only obligations are left ([`ValueNotShown::Owed`]), each is named with the
    /// application of the right side whose own definedness states it and with what the
    /// `requires` states of it ([`OwedObligation`]); where a step answered an open point, the
    /// readings a default-mode walk takes name the points. Those are further walks, after the
    /// decision and apart from it (their path facts and coverage discarded), so they cannot
    /// change it; [`Self::equation_gives_a_value`] runs none of them. For a measure or a report.
    #[must_use]
    pub fn equation_value_not_shown(&self, rule: &RewriteRule) -> Option<ValueNotShown> {
        self.equation_not_shown(rule, true)
    }

    /// [`Self::equation_value_not_shown`], with the further walks that name the obligations and
    /// the readings only where `detail` holds; otherwise their lists are empty.
    fn equation_not_shown(&self, rule: &RewriteRule, detail: bool) -> Option<ValueNotShown> {
        self.equation_walk(rule, detail).0
    }

    /// [`Self::equation_value_not_shown`], with the ids of the equations the decision's walk
    /// applied (its coverage, which [`Self::applied_beyond_axioms`] judges where nothing earlier
    /// stops the decision; empty where no walk ran). A report for a diagnostic, which decides
    /// nothing.
    #[doc(hidden)]
    #[must_use]
    pub fn equation_value_not_shown_with_applied(
        &self,
        rule: &RewriteRule,
    ) -> (Option<ValueNotShown>, std::collections::BTreeSet<String>) {
        self.equation_walk(rule, true)
    }

    /// The instances at which the walk of [`Self::equation_gives_a_value`]'s decision applied a
    /// ceil claim at a hooked symbol, each beside the row of `builtin::HOST_HOOK_DOMAINS` that
    /// decides the claim there ([`Self::ceil_claim_row`], `None` where none does): where the
    /// decision rests on a claim, it rests on that row at these instances, never on the claim as
    /// written (false at a set variable bound to several elements). Empty where the walk left an
    /// obligation owed, deferred an atom or stopped: such an answer holds at no instance (a8
    /// Q-I1), whatever claims its attempts applied. Where the walk discharged every obligation
    /// and the verdict withholds only on a reading or on a claim beyond the text, the instances
    /// are listed: the discharge rests on them. A report, which decides nothing.
    #[doc(hidden)]
    #[must_use]
    pub fn equation_claim_instances(
        &self,
        rule: &RewriteRule,
    ) -> Vec<(
        CeilClaimInstance,
        Option<&'static crate::builtin::HookDomainRow>,
    )> {
        let (_, instances) = collecting_claim_instances(|| self.equation_walk(rule, false));
        instances
            .into_iter()
            .map(|instance| {
                let row = self.ceil_claim_row(&instance.id);
                (instance, row)
            })
            .collect()
    }

    /// [`Self::equation_not_shown`], with the decision walk's applied ids.
    fn equation_walk(
        &self,
        rule: &RewriteRule,
        detail: bool,
    ) -> (Option<ValueNotShown>, std::collections::BTreeSet<String>) {
        let none = std::collections::BTreeSet::new;
        let RuleRhs::Term(rhs) = &rule.rhs else {
            return (Some(ValueNotShown::RightSideNotATerm), none());
        };
        if !rule.computed_attributes.open_literals.is_empty() {
            return (Some(ValueNotShown::OpenLiterals), none());
        }
        if rule.attributes.rests_on_readings() {
            return (Some(ValueNotShown::RestsOnReadings), none());
        }
        let mut atoms = Vec::new();
        for predicate in rule.requires.iter() {
            conjuncts(predicate, &mut atoms);
        }
        let mut ensured = Vec::new();
        for predicate in rule.ensures.iter() {
            conjuncts(predicate, &mut ensured);
        }
        if !ensured
            .iter()
            .all(|atom| **atom == Predicate::True || atoms.contains(atom))
        {
            return (Some(ValueNotShown::EnsuresNotAmongRequires), none());
        }
        let mut answered = crate::open_point::rested_mark();
        // What the answers of split attempts no outcome rests on added to the counters, passed
        // over by `answered` (`split_discharges`).
        let discarded = std::cell::RefCell::new(Vec::new());
        // Whether a split that discharged an obligation rests on the no junk `constructor{}()`
        // states (kk:t396-ctor-attribute-alone, `constructors_cover`): asked in the caller's
        // scope once the decision stands on it alone.
        let attribute_no_junk = std::cell::Cell::new(false);
        // The readings a split's left-side aliases owe, a constructor representative's at most
        // one element (`left_side_aliases`): asked likewise once the decision stands on them.
        let alias_count = std::cell::Cell::new(crate::term::ConstructorCountAsks::default());
        // The claims' instances are checked and collected for the decision's own walk alone
        // ([`check_ceil_claim_instance`]); [`Self::equation_claim_instances`] reads them, and an
        // enclosing collection receives them.
        let collect_outer = CLAIM_INSTANCES.with_borrow(Option::is_some);
        let (((left, coverage), stops), claims) = collecting_claims(|| {
            crate::stop::detached(|| {
                crate::confluence::budgeted(|| {
                    crate::coverage::collect(|| {
                        crate::open_point::reading_free(|| {
                            crate::evaluation::with_evaluation(
                                crate::evaluation::EvaluationMode::Proof,
                                || {
                                    right_side_left_owing(self, rule, rhs, Requires::Holds).map(
                                        |left| {
                                            left.into_iter()
                                                .filter(|owed| {
                                                    match self.split_discharges(
                                                        rule,
                                                        owed,
                                                        &mut discarded.borrow_mut(),
                                                    ) {
                                                        Some(rests) => {
                                                            attribute_no_junk.set(
                                                                attribute_no_junk.get()
                                                                    || rests.attribute_no_junk,
                                                            );
                                                            alias_count.set(
                                                                alias_count
                                                                    .get()
                                                                    .join(rests.alias_count),
                                                            );
                                                            false
                                                        }
                                                        None => true,
                                                    }
                                                })
                                                .collect::<Vec<_>>()
                                        },
                                    )
                                },
                            )
                        })
                    })
                })
            })
        });
        // The enclosing walk receives the instances; their points are this decision's, asked
        // below in its caller's scope.
        let ClaimCollection {
            instances,
            reading: claims_reading,
            pending: claims_pending,
            answered: claims_answered,
            functional_axiom,
        } = claims;
        // The instances are a basis only of a walk that discharged every obligation: what is
        // left owed, a deferred atom or a stop holds at no instance, and a failed attempt's
        // instances, kept or not, are the basis of nothing (a8 Q-I1). A walk that discharged
        // everything but whose verdict then withholds on a reading or on a claim beyond the
        // text keeps them: they are what that discharge rests on, beside the reading or the
        // claim the verdict names.
        let discharged = !stops.any() && matches!(&left, Ok(left) if left.is_empty());
        if collect_outer && discharged {
            for instance in instances {
                ClaimInstanceCheck::Admitted(instance, crate::open_point::PendingReads::none())
                    .note();
            }
        }
        for counts in discarded.into_inner() {
            answered.pass_over(counts);
        }
        // The decision on what the walk left; the applied ids are returned beside it.
        let verdict = 'verdict: {
            if stops.any() {
                break 'verdict Some(ValueNotShown::Stopped);
            }
            // The readings a default-mode walk takes, apart and after the decision: the points the
            // walk met, for the report.
            let readings = || {
                if !detail {
                    return Vec::new();
                }
                reported_apart(|| {
                    crate::open_point::read_apart(crate::open_point::ReadingMode::Default, || {
                        crate::evaluation::with_evaluation(
                            crate::evaluation::EvaluationMode::Proof,
                            || right_side_left_owing(self, rule, rhs, Requires::Holds),
                        )
                    })
                    .1
                })
            };
            if answered.answered_otherwise_besides(claims_answered) {
                break 'verdict Some(ValueNotShown::AnsweredOpenPoint(readings()));
            }
            if answered.rested() {
                break 'verdict Some(ValueNotShown::RestedOnReading(readings()));
            }
            if answered.rested_on_functional_axiom() {
                break 'verdict Some(ValueNotShown::RestedOnFunctionalAxiom);
            }
            let left = match left {
                Ok(left) => left,
                Err(_) => break 'verdict Some(ValueNotShown::Deferred),
            };
            if !left.is_empty() {
                if !detail {
                    break 'verdict Some(ValueNotShown::Owed(Vec::new()));
                }
                // The naming walk runs as the decision's did, after it: nothing it meets changes the
                // decision above.
                let named = reported_apart(|| {
                    crate::open_point::reading_free(|| {
                        crate::evaluation::with_evaluation(
                            crate::evaluation::EvaluationMode::Proof,
                            || {
                                left.into_iter()
                                    .map(|obligation| {
                                        OwedObligation::named(self, rhs, &atoms, obligation)
                                    })
                                    .collect()
                            },
                        )
                    })
                });
                break 'verdict Some(ValueNotShown::Owed(named));
            }
            if let Some(beyond) = self.applied_beyond_axioms(rule, &coverage.applied) {
                break 'verdict Some(beyond);
            }
            // The instances of ceil claims whose admission rests on a reading (kk:t397's
            // `functional-axiom`, kk:t400's `one-value`), and the walk's own definedness of an
            // application whose one value rests on `functional{}()` alone (kk:t397): asked here,
            // in the caller's scope, the one step the decision depends on them
            // ([`check_ceil_claim_instance`], [`functional_axiom_asked`]).
            if !claims_pending.is_empty() {
                let asked = claim_readings_asked(&claims_reading, functional_axiom, claims_pending);
                if !asked {
                    let named = if detail {
                        reported_apart(|| {
                            crate::open_point::read_apart(
                                crate::open_point::ReadingMode::Default,
                                || {
                                    claim_instances_admitted(&claims_reading)
                                        && (!functional_axiom
                                            || crate::open_point::rests_on_functional_axiom())
                                },
                            )
                            .1
                        })
                    } else {
                        Vec::new()
                    };
                    break 'verdict Some(ValueNotShown::AnsweredOpenPoint(named));
                }
            }
            // A split covered by one case per constructor of a variable's sort, where no written
            // sentence states the sort's no junk, shows the value only where `constructor{}()`
            // states it: kk:t396-ctor-attribute-alone's default `constructors-unless-equated`
            // (its (11), (13); ruling a8 2026-12-04, Q64). Asked here, the one step the decision
            // depends on it. A default-mode run takes and records it, a strict run stops there,
            // and work no run answers with withholds: not shown.
            if attribute_no_junk.get()
                && crate::open_point::answer(
                    crate::open_point::OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING,
                    &[crate::open_point::CONSTRUCTORS_UNLESS_EQUATED],
                ) != crate::open_point::Answer::Read
            {
                break 'verdict Some(ValueNotShown::AnsweredOpenPoint(vec![
                    crate::open_point::CONSTRUCTORS_UNLESS_EQUATED,
                ]));
            }
            // A split taken at a left side's alias whose representative is a constructor
            // application shows the value only where that application denotes at most one
            // element (`left_side_aliases`): kk:t400-ctor-functional's `one-value`, or the pair
            // with kk:t397's `functional-axiom`. Asked here, as the no junk above: a default-mode
            // run takes and records it, a strict run stops there, and work no run answers with
            // withholds.
            if let Some(owed) = alias_count.get().owed_count()
                && !alias_count.get().read()
            {
                break 'verdict Some(ValueNotShown::AnsweredOpenPoint(
                    owed.asks().map(|(reading, _)| reading.reading()).collect(),
                ));
            }
            None
        };
        (verdict, coverage.applied)
    }

    /// Why the equations the walk of `rule` applied (`applied`, their ids) leave its decision
    /// resting on more than the text's sentences, or `None` where each is one of these:
    ///
    /// - a ceil equation at an application of a hooked symbol that is no claim, on which the
    ///   decision is conditional as [`Self::equation_gives_a_value`] says;
    /// - a ceil equation at an application of a hooked symbol carrying `simplification`, a claim
    ///   (kk:t217), where a row of `builtin::HOST_HOOK_DOMAINS` decides it true
    ///   ([`Self::ceil_claim_row`]): the row states the hook's whole domain at the symbol's
    ///   signature, from the catalogue entry it cites, and the claim's condition is the row's, so
    ///   the decision rests on the row and not on the claim;
    /// - a function equation of the text, with no `ensures`. It is an axiom: where it applies,
    ///   its left side equals its right side in every model, so a definedness read off the right
    ///   side rests on nothing beyond the text. It applies where the walk applied it: the
    ///   simplifier uses an instance only where its `requires` is shown
    ///   (`simplify::apply_prepared_equation_instance` uses only a `Satisfied` condition), and an
    ///   undecided or set-aside function equation blocks the lower priority groups, `owise` ones
    ///   included (`simplify::scan::FunctionTheory`'s `IndeterminateEquation::Block`); a deferred
    ///   atom's single step takes the first group whose left side matches, only with one instance,
    ///   only where hooks fold its `requires` to true, and gives up beside a non-executable sibling
    ///   of an `owise` equation (`deferred::select_single_step`, `selected_instance_applies`).
    ///
    /// The unfolding must also be well founded ([`unfolding_loop`]): an unfolding that comes back
    /// to `rule`'s own head or to a head already on its path rests the decision on what it is
    /// deciding, which the budgets catch only where the unfolding does not end; a deferred
    /// atom's step that owes nothing establishes the atom at once
    /// (`deferred::single_step`), whatever head its right side names.
    ///
    /// Withheld otherwise: a ceil equation at a symbol that is not hooked (it states the
    /// existence fact itself, a lemma about the equations' models, true in some and false in
    /// others); a simplification equation (a claim, not a sentence of the theory, kk:t217: a
    /// definedness resting on it rests on the claim), a ceil claim at a hooked symbol whose
    /// condition no row gives among them; a function equation with an `ensures`
    /// (the walk takes its `ensures` as an assumption of the result); and an id this definition
    /// names in no theory, or in two, since nothing says what it rests on.
    fn applied_beyond_axioms(
        &self,
        rule: &RewriteRule,
        applied: &std::collections::BTreeSet<String>,
    ) -> Option<ValueNotShown> {
        let theory_rules = |theory: &crate::rule::Theory, id: &str| -> Vec<Arc<RewriteRule>> {
            theory
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .filter(|rule| rule.attributes.unique_id == id)
                .cloned()
                .collect()
        };
        let mut unfolded: Vec<Arc<RewriteRule>> = Vec::new();
        for id in applied {
            let ceil = theory_rules(self.ceil_theory(), id);
            let function = theory_rules(self.function_theory(), id);
            let simplification = !theory_rules(self.simplification_theory(), id).is_empty()
                || self
                    .predicate_simplification_theory()
                    .values()
                    .flatten()
                    .any(|rule| rule.attributes.unique_id == *id);
            let held = usize::from(!ceil.is_empty())
                + usize::from(!function.is_empty())
                + usize::from(simplification);
            if held != 1 {
                return Some(ValueNotShown::UnclassifiedAxiom(id.clone()));
            }
            if simplification {
                // A claim an existing decider proves valid at every instance rests on that
                // decider's entries, not on the claim (ruling a8 Q49).
                if self.simplification_proved(id).is_some() {
                    continue;
                }
                return Some(ValueNotShown::SimplificationClaim(id.clone()));
            }
            if !ceil.is_empty() {
                let hooked = ceil.iter().all(|rule| {
                    matches!(
                        rule.lhs.kind(),
                        TermKind::Application { symbol, .. } if symbol.attributes.hook.is_some()
                    )
                });
                // A claim at a head no hook carries that its head's equations prove
                // (`CeilClaimGate::Validated`) rests on those equations, axioms of the text; the
                // site that applied it asked what its induction rests on there.
                if !hooked
                    && !ceil.iter().all(|rule| {
                        matches!(ceil_claim_gate(self, rule), CeilClaimGate::Validated(_))
                    })
                {
                    return Some(ValueNotShown::UnhookedCeilEquation(id.clone()));
                }
                if !hooked {
                    continue;
                }
                if ceil.iter().any(|rule| rule.attributes.simplification)
                    && self.ceil_claim_row(id).is_none()
                {
                    return Some(ValueNotShown::SimplificationClaim(id.clone()));
                }
                continue;
            }
            if function.iter().any(|rule| {
                rule.ensures
                    .iter()
                    .any(|ensured| *ensured != Predicate::True)
            }) {
                return Some(ValueNotShown::FunctionEquationEnsures(id.clone()));
            }
            unfolded.extend(function);
        }
        unfolding_loop(rule, &unfolded).map(ValueNotShown::UnfoldingLoop)
    }

    /// The catalogue entries on which an existing decider proves the simplification equations by
    /// the id `id` (claims, kk:t217) valid at every instance, where it does; `None` where the
    /// definition holds no simplification by `id`, or one it does not prove (ruling a8 Q49: no
    /// new law form, the claim itself is validated). A decision whose walk applied such a claim
    /// rests on these entries, not on the claim ([`Self::applied_beyond_axioms`]). Two forms:
    ///
    /// - a term simplification `L = R requires C`, with no `ensures`, where the integer readers
    ///   prove `L = R` under `C` (`confluence::conditions::implied_by_integers`, asking
    ///   nothing): they read `INT.add` and `INT.sub` as the operations of the unbounded integers,
    ///   total and exact (kk:t398-hooked-algebraic-attribute (3): a hooked operation's algebra is
    ///   its hook's; kk:t193-hook-eq-user), and refute `\not(L = R)` only where both sides denote
    ///   one element. So `A -Int I = A +Int (0 -Int I)` is proved, and `A -Int I = A +Int I` is
    ///   not;
    /// - a predicate simplification `{K1 ==K K2 #Equals true} = {K1 #Equals K2}`, with no
    ///   `requires`, where `K1` and `K2` are element variables in the loaded sentence: `==K` is
    ///   the equality of K's elements (kk:t32-keq-ite), `true` exactly where its operands are one
    ///   element, and an element variable denotes exactly one element, so each side holds exactly
    ///   where `K1` and `K2` are equal. Over set variables it is false (two equal two-element
    ///   sets make the right side hold and `==K` give both Booleans), and it is not proved.
    #[doc(hidden)]
    #[must_use]
    pub fn simplification_proved(&self, id: &str) -> Option<&'static str> {
        let terms: Vec<&Arc<RewriteRule>> = self
            .simplification_theory()
            .values()
            .flat_map(std::collections::BTreeMap::values)
            .flatten()
            .filter(|rule| rule.attributes.unique_id == id)
            .collect();
        let predicates: Vec<&Arc<crate::rule::PredicateRewriteRule>> = self
            .predicate_simplification_theory()
            .values()
            .flatten()
            .filter(|rule| rule.attributes.unique_id == id)
            .collect();
        match (terms.is_empty(), predicates.is_empty()) {
            (false, true) => terms
                .iter()
                .all(|rule| integer_identity_proved(self, rule))
                .then_some("kk:t398-hooked-algebraic-attribute (3), kk:t193-hook-eq-user"),
            (true, false) => predicates
                .iter()
                .all(|rule| k_equality_reflection_proved(self, rule))
                .then_some("kk:t32-keq-ite"),
            _ => None,
        }
    }

    /// The row of `builtin::HOST_HOOK_DOMAINS` that decides true the ceil equations by the id
    /// `id` that carry `simplification`, claims at hooked symbols (kk:t217): `None` where the
    /// ceil theory holds no such equation by `id`, or where the row of one of them does not give
    /// its condition ([`ceil_equation_row`]), or where two of them are decided by two rows. A
    /// decision of [`Self::equation_gives_a_value`] whose walk applied such a claim rests on this
    /// row, which is what a report of it names.
    #[must_use]
    pub fn ceil_claim_row(&self, id: &str) -> Option<&'static crate::builtin::HookDomainRow> {
        let mut found: Option<&'static crate::builtin::HookDomainRow> = None;
        for rule in self
            .ceil_theory()
            .values()
            .flat_map(std::collections::BTreeMap::values)
            .flatten()
            .filter(|rule| rule.attributes.unique_id == id && rule.attributes.simplification)
        {
            let CeilClaimGate::DecidedBy(row) = ceil_claim_gate(self, rule) else {
                return None;
            };
            if found.is_some_and(|found| found.hook != row.hook) {
                return None;
            }
            found = Some(row);
        }
        found
    }

    /// Whether every site that applies ceil equations leaves the ceil equation `rule` unapplied:
    /// a claim at a hooked head that no row of `builtin::HOST_HOOK_DOMAINS` decides, or a claim
    /// at a head no hook carries ([`ceil_claim_gate`]).
    #[must_use]
    pub fn ceil_claim_withheld(&self, rule: &RewriteRule) -> bool {
        ceil_claim_gate(self, rule).withheld()
    }

    /// Whether the obligation `owed`, left by the existence walk of `rule`, is shown by a case
    /// split over the function equations of the application it is the definedness of.
    ///
    /// `owed` is `\ceil(f(..))` at a function `f` the text defines by equations. Where an argument
    /// of `f` holds an application `g(..)` of another such function (innermost first), the split
    /// is over `g`'s equations ([`Self::equation_cases`]): in each case `g`'s left side is unified
    /// with the application, its `requires` holds, and `g(..)` is replaced by its right side.
    /// Once no argument holds one, the split is over `f`'s own equations, and in each case the
    /// obligation is the definedness of `f`'s right side, which the walk decides under the
    /// instance's facts (the rule's `requires` and each case's), a further split included. The
    /// obligation holds where every case does.
    ///
    /// Each case is an instance of an equation of the text, an axiom: where its left side matches
    /// and its `requires` holds, its two sides are equal. The cases cover every instance: the
    /// split is taken only over a function with an equation that applies wherever every
    /// equation of a higher priority group does not (no `requires`, distinct variables as its
    /// arguments: a written `owise` equation, as the load keeps it), and an instance where
    /// several equations apply lies in each of their cases, so the equation that gives the
    /// application's value at it has its case. That catch-all equation's case has, besides, the
    /// facts that no equation of a higher group applies, read once the instance is fixed: the
    /// negation of the `requires` of each one whose left side matches the instance by one
    /// matching (an equation whose matching is not decided gives no fact, which states less).
    /// The cases cover every instance too where one equation's left side matches the
    /// application (its unifier binds none of the case's variables) and the case's facts imply
    /// its `requires`: that equation applies at each instance (the outer function's unfolding at
    /// a value an inner case gave). They cover every instance too where the `requires` of the
    /// equations that match the application, guards over hooked sorts only, are shown by the
    /// integer readers to hold together at every instance of the case's facts: at each, one of
    /// them holds and its equation applies (`guards_cover`; no reading enters, the hooked sorts'
    /// elements being the hook's values). And they cover every instance where, at a variable of
    /// the case of a sort built from constructors alone, there is one case per constructor, each
    /// binding the variable to that constructor at distinct fresh variables (`constructors_cover`):
    /// that rests on the sort's one-step no junk, stated by a written sentence or else by the
    /// attribute `constructor{}()` under kk:t396-ctor-attribute-alone's default, which the caller
    /// asks where its decision depends on it (the `Some(true)` returned, the attribute's case
    /// only); a ground instance needs no such cover, one equation
    /// matching it outright. A function with none of these is not split, nor
    /// one whose equations' order rests on a reading, whose equation has an `ensures`, a result
    /// variable its left side does not bind, an open literal or a withheld reading, or whose
    /// unification with the application is not decided: the obligation stays owed. A case whose
    /// right side has no value is not discharged: its obligation stays, and with it `owed`.
    ///
    /// The equations the split used are noted applied (`crate::coverage::note_applied`), so the
    /// decision rests on them as on any equation the walk applied (`applied_beyond_axioms`:
    /// function equations without `ensures`, unfolded in a well-founded way). `None` where the
    /// obligation is not discharged; `Some(rests)` where it is, `rests` holding the readings the
    /// discharge rests on, which the caller asks once the decision stands on them
    /// ([`SplitRests`]).
    fn split_discharges(
        &self,
        rule: &RewriteRule,
        owed: &Predicate,
        discarded: &mut Vec<crate::open_point::AnswerCounts>,
    ) -> Option<SplitRests> {
        let Predicate::Ceil(subject) = owed else {
            return None;
        };
        // The aliases of the rule's left side hold at every instance the rule applies at: the
        // subject and the facts are taken there (`left_side_aliases`). The subject as written
        // is split too where the aliased one is not decided, or where its decision rests on a
        // reading (a constructor representative's at most one element): a decision at every
        // instance of the written subject covers the aliases' instances as well and rests on
        // no reading of theirs, so the aliases never make a subject less decidable.
        //
        // Only the attempt the outcome rests on leaves a trace: the equations its walk applied,
        // the points it answered, and the ceil claims' instances it admitted with the points
        // their admissions met. The aliased attempt is the rule's own obligation, at the
        // instances it applies at; the written one is a means to a decision resting on less,
        // and where it does not decide, what it met (at instances the rule does not apply at
        // as well) says nothing of the rule. So a failed written attempt's trace is discarded,
        // and so is the aliased attempt's where the written one decides instead: its coverage
        // is not handed on, its answers are passed over by the decision's mark (pushed onto
        // `discarded`), and its claims' collection is dropped ([`held_claims`]). The answers
        // its provisional asks gave are thereby passed over once, by the mark alone: had the
        // collection been handed on too, the decision would also take them off as the
        // collection's (`answered_otherwise_besides`), twice in all.
        let (aliases, alias_count) = left_side_aliases(&rule.lhs);
        let attempt = |aliases: &crate::substitution::Substitution| {
            #[expect(
                clippy::disallowed_methods,
                reason = "the rule's requires at its left side's aliases, which hold wherever the rule applies"
            )]
            let facts =
                substitute_predicates(&rule.requires.iter().cloned().collect::<Vec<_>>(), aliases);
            let start = SplitCase {
                lhs: rule.lhs.clone(),
                subject: substitute(subject, aliases),
                facts,
                passed_over: Vec::new(),
            };
            let mark = crate::open_point::answer_mark();
            let ((used, coverage), claims) = held_claims(|| {
                crate::coverage::suspend(|| {
                    crate::coverage::collect(|| {
                        let mut used = SplitUse::default();
                        self.split_case_defined(rule, start, SPLIT_DEPTH, &mut used)
                            .then_some(used)
                    })
                })
            });
            SplitAttempt {
                used,
                coverage,
                counts: mark.counts(),
                claims,
            }
        };
        let none = crate::term::ConstructorCountAsks::default;
        let written = || attempt(&crate::substitution::Substitution::new());
        let aliased = attempt(&aliases);
        let (kept, discard, count) =
            if aliases.is_empty() || (aliased.used.is_some() && alias_count.owes_nothing()) {
                (aliased, None, none())
            } else {
                let plain = written();
                if plain.used.is_some() {
                    (plain, Some(aliased), none())
                } else {
                    (aliased, Some(plain), alias_count)
                }
            };
        if let Some(discard) = discard {
            discarded.push(discard.counts);
        }
        crate::coverage::replay(&kept.coverage);
        if let Some(claims) = kept.claims {
            claims.hand_on();
        }
        let used = kept.used?;
        for id in &used.ids {
            crate::coverage::note_applied(id);
        }
        Some(SplitRests {
            attribute_no_junk: used.attribute_no_junk,
            alias_count: count,
        })
    }

    /// [`Self::split_discharges`] at one case: whether `case.subject` is defined at every instance
    /// of the case, collecting the ids of the equations the split used, and whether a cover rests
    /// on the no junk of the attribute `constructor{}()` (kk:t396-ctor-attribute-alone), in
    /// `used`.
    fn split_case_defined(
        &self,
        rule: &RewriteRule,
        case: SplitCase,
        depth: usize,
        used: &mut SplitUse,
    ) -> bool {
        if depth == 0 {
            return false;
        }
        let TermKind::Application { arguments, .. } = case.subject.kind() else {
            return false;
        };
        let inner = arguments.iter().find_map(innermost_equation_application);
        let split = inner.as_ref().unwrap_or(&case.subject);
        let Some((cases, attribute_no_junk)) =
            self.equation_cases(split, &case.scope(), &case.facts)
        else {
            return false;
        };
        used.attribute_no_junk |= attribute_no_junk;
        cases.into_iter().all(|equation| {
            used.ids.insert(equation.id.clone());
            let subject = match &inner {
                Some(inner) => substitute(
                    &replace_subterm(&case.subject, inner, &equation.value),
                    &equation.substitution,
                ),
                None => equation.value.clone(),
            };
            let next = case.refined(split, subject, &equation);
            if inner.is_some() {
                self.split_case_defined(rule, next, depth - 1, used)
            } else {
                self.split_leaf_defined(rule, &next, depth - 1, used)
            }
        })
    }

    /// Whether the right side `case.subject` of an equation of the outer function denotes at
    /// every instance of `case`: the existence walk of a rule standing for the case (its left
    /// side `rule`'s at the instance, its `requires` the case's facts and the catch-all
    /// equations' passed-over facts, its right side the subject) leaves nothing, or leaves only
    /// obligations a further split shows.
    fn split_leaf_defined(
        &self,
        rule: &RewriteRule,
        case: &SplitCase,
        depth: usize,
        used: &mut SplitUse,
    ) -> bool {
        let mut facts = case.facts.clone();
        for (application, higher) in &case.passed_over {
            facts.extend(self.passed_over_facts(application, higher));
        }
        let leaf = RewriteRule {
            lhs: case.lhs.clone(),
            rhs: RuleRhs::Term(case.subject.clone()),
            requires: crate::condition::Condition::new(facts.clone()),
            ensures: crate::condition::Condition::default(),
            ..rule.clone()
        };
        let Ok(left) = right_side_left_owing(self, &leaf, &case.subject, Requires::Holds) else {
            return false;
        };
        left.into_iter().all(|owed| {
            let Predicate::Ceil(subject) = owed else {
                return false;
            };
            let nested = SplitCase {
                lhs: case.lhs.clone(),
                subject,
                facts: facts.clone(),
                passed_over: Vec::new(),
            };
            self.split_case_defined(rule, nested, depth, used)
        })
    }

    /// The facts that no equation of `higher` (the equations of the groups above a catch-all
    /// equation of `application`'s function) applies at `application`: for each one whose left
    /// side matches `application` by one usable matching, its instantiated `requires` does not
    /// hold. A `requires` of one Boolean conjunct `c = true` whose `c` owes nothing is stated as
    /// `c = false` (the form the integer readers read); any other as its negation. An equation
    /// whose matching is not decided gives no fact.
    fn passed_over_facts(&self, application: &Term, higher: &[Arc<RewriteRule>]) -> Vec<Predicate> {
        let mut facts = Vec::new();
        for equation in higher {
            let (renamed, instances) = equation_instances(self, equation, application, &[]);
            let EquationInstances::Matched(mut instances) = instances else {
                continue;
            };
            if instances.len() != 1 {
                continue;
            }
            let Some(Instance::Usable(substitution)) = instances.pop() else {
                continue;
            };
            #[expect(
                clippy::disallowed_methods,
                reason = "a passed-over equation's requires, negated as a fact of the catch-all case; the definedness of its terms is checked before it is stated as a literal"
            )]
            let requires = substitute_predicates(
                &renamed.requires.iter().cloned().collect::<Vec<_>>(),
                &substitution,
            );
            if let Some(negated) = self.negated_requires(&requires) {
                facts.push(negated);
            }
        }
        facts
    }

    /// A predicate that holds wherever the instantiated `requires` does not: `\bottom` for none;
    /// for one Boolean conjunct `c = true` whose `c` owes nothing (it has a value, `true` or
    /// `false`, at every instance), `c = false`, the form the integer readers read; for any other,
    /// its negation. `None` where the Boolean sort gives no `false` literal.
    fn negated_requires(&self, requires: &[Predicate]) -> Option<Predicate> {
        Some(match requires {
            [] => Predicate::False,
            [Predicate::Equals(condition, truth)]
                if condition.ceil_free()
                    && self.domain_value(condition.sort(), "true").ok().as_ref() == Some(truth) =>
            {
                Predicate::Equals(
                    condition.clone(),
                    self.domain_value(condition.sort(), "false").ok()?,
                )
            }
            [single] => Predicate::Not(Arc::new(single.clone())),
            _ => Predicate::Not(Arc::new(Predicate::And(requires.to_vec().into()))),
        })
    }

    /// The cases of the function equations of `application`'s head ([`Self::split_discharges`]),
    /// each its left side unified with `application` (the equation renamed apart from `scope`),
    /// or `None` where the split is not taken: the head is no function of the text defined by
    /// equations, its order rests on a reading, an equation is one the split does not take, a
    /// unification is not decided, or the cases are not shown to cover every instance. They
    /// cover it where there is a catch-all equation, an equation that matches `application` with
    /// a `requires` that `facts` imply, guards over hooked sorts of equations that match it whose
    /// disjunction `facts` imply ([`Self::guards_cover`]), or, beside the cases' `true`, one case
    /// per constructor of a variable's sort ([`Self::constructors_cover`]), which rests on the
    /// sort's one-step no junk: the cases are returned with `true` where that rests on the
    /// attribute `constructor{}()` alone (kk:t396-ctor-attribute-alone), and `false` otherwise.
    fn equation_cases(
        &self,
        application: &Term,
        scope: &crate::term::Variables,
        facts: &[Predicate],
    ) -> Option<(Vec<EquationCase>, bool)> {
        self.equation_cases_covered(application, scope, facts)
            .map(|(cases, cover)| (cases, cover.attribute_no_junk()))
    }

    /// [`Self::equation_cases`], with how the cases cover every instance ([`CaseCover`]). Beside
    /// the covers that function names, the cases cover every instance where, at a variable of
    /// the case of a library list sort, one case binds it to the empty list and one to a list of
    /// one fresh element followed by a fresh list ([`list_narrowing`], [`list_shapes_cover`]):
    /// every list is the empty one or an element followed by a list, which rests on the list
    /// sort's values being the finite sequences of its elements (kk:t405-hook-attribute (D),
    /// kk:t34-collection-values), and on no reading.
    fn equation_cases_covered(
        &self,
        application: &Term,
        scope: &crate::term::Variables,
        facts: &[Predicate],
    ) -> Option<(Vec<EquationCase>, CaseCover)> {
        let TermKind::Application {
            symbol, arguments, ..
        } = application.kind()
        else {
            return None;
        };
        if !symbol.attributes.is_computed()
            || symbol.attributes.hook.is_some()
            || self.has_equation_order_point(&symbol.name)
        {
            return None;
        }
        let groups = applicable_groups(self.function_theory(), &term_index(application));
        // Every equation at the head is a case of the split, whether or not the split is taken:
        // each is offered (`crate::coverage::offer_all`); those a taken split uses are noted
        // applied by `split_discharges`.
        crate::coverage::offer_all(
            crate::coverage::by_priority(&groups),
            crate::coverage::every,
            crate::simplify::scan::equation_probe(self, application),
        );
        let mut cases = Vec::new();
        let mut higher: Vec<Arc<RewriteRule>> = Vec::new();
        let mut covered = false;
        // The `requires` of the equations that match outright but are not implied, and the
        // constructor narrowings of the cases that bind variables of the case; whether a case
        // binds them otherwise.
        let mut guards: Vec<Vec<Predicate>> = Vec::new();
        let mut narrowed: Vec<(Variable, crate::definition::ConstructorHead)> = Vec::new();
        let mut listed: Vec<(Variable, ListShape)> = Vec::new();
        let mut narrowed_elsewhere = false;
        for rules in groups.values() {
            let rules: Vec<Arc<RewriteRule>> = rules
                .iter()
                .filter(|rule| {
                    matches!(rule.lhs.kind(), TermKind::Application { symbol: head, .. } if head.name == symbol.name)
                })
                .cloned()
                .collect();
            for rule in &rules {
                crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                if rule
                    .ensures
                    .iter()
                    .any(|ensured| *ensured != Predicate::True)
                    || !rule.computed_attributes.unbound_result_variables.is_empty()
                    || !rule.computed_attributes.open_literals.is_empty()
                    || rule.attributes.readings_withheld()
                {
                    return None;
                }
                let renamed = crate::rule::rename_apart(rule, scope, &[])
                    .map_or_else(|| rule.as_ref().clone(), |(renamed, _)| renamed);
                let TermKind::Application {
                    arguments: patterns,
                    ..
                } = renamed.lhs.kind()
                else {
                    return None;
                };
                let RuleRhs::Term(rhs) = &renamed.rhs else {
                    return None;
                };
                let catch_all = renamed.requires.is_empty() && distinct_element_variables(patterns);
                // A catch-all `owise` equation beside a non-executable sibling its premise does
                // not exclude: whether it states its value here rests on
                // equation-nonexecutable-beside-owise (kk:t214-eq-nonexec-owise).
                if catch_all
                    && let Some(siblings) = rule.computed_attributes.nonexecutable_siblings.as_ref()
                    && siblings.may_match(self, application)
                {
                    for sibling in &siblings.rules {
                        crate::coverage::note_tie_matched(&sibling.attributes.unique_id);
                    }
                    return None;
                }
                let pairs = arguments.iter().cloned().zip(patterns.iter().cloned());
                match crate::unification::unify_term_pairs(self, Default::default(), pairs) {
                    crate::unification::UnificationResult::Unified(unified)
                        if unified.constraints.is_empty() =>
                    {
                        let mut unified = unified;
                        unified.substitution = toward_case(&unified.substitution, scope);
                        #[expect(
                            clippy::disallowed_methods,
                            reason = "an equation's requires at the case's unifier, a fact of the case: where it holds the equation applies"
                        )]
                        let requires = substitute_predicates(
                            &renamed.requires.iter().cloned().collect::<Vec<_>>(),
                            &unified.substitution,
                        );
                        // An equation whose left side matches the application (its unifier binds
                        // none of the case's variables) and whose `requires` the case's facts
                        // imply applies at every instance of the case: its case is every one.
                        let matches = unified
                            .substitution
                            .keys()
                            .all(|variable| !scope.contains(variable));
                        let implied = requires.iter().all(|required| {
                            *required == Predicate::True
                                || facts.contains(required)
                                || crate::confluence::conditions::implied_by_integers(
                                    self, facts, required,
                                )
                        });
                        covered |= catch_all || (matches && implied);
                        if matches && !implied {
                            guards.push(requires.clone());
                        }
                        if !matches
                            && implied
                            && let Some((variable, constructor)) =
                                constructor_narrowing(&unified.substitution, scope)
                        {
                            narrowed.push((variable, constructor));
                        } else if !matches
                            && implied
                            && let Some(shape) = list_narrowing(&unified.substitution, scope)
                        {
                            listed.push(shape);
                        } else if !matches {
                            narrowed_elsewhere = true;
                        }
                        cases.push(EquationCase {
                            value: substitute(rhs, &unified.substitution),
                            requires,
                            passed_over: catch_all.then(|| higher.clone()),
                            id: rule.attributes.unique_id.clone(),
                            substitution: unified.substitution,
                        });
                    }
                    crate::unification::UnificationResult::Bottom(_) => {}
                    _ => return None,
                }
            }
            higher.extend(rules);
        }
        if covered || self.guards_cover(facts, &guards) {
            return Some((cases, CaseCover::Applies));
        }
        if narrowed_elsewhere {
            return None;
        }
        if narrowed.is_empty() {
            return list_shapes_cover(&listed).then_some((cases, CaseCover::ListShapes));
        }
        if !listed.is_empty() {
            return None;
        }
        let attribute_no_junk = self.constructors_cover(&narrowed)?;
        Some((cases, CaseCover::Constructors { attribute_no_junk }))
    }

    /// Whether the `requires` of the equations whose left sides match an application outright
    /// (`guards`, each instantiated at its case) cover every instance where `facts` hold, by the
    /// integer readers: their disjunction is valid there. That is shown as: `facts` with every
    /// guard but one negated imply the remaining one (`confluence::conditions::implied_by_integers`,
    /// which reads a disjunction obligation one disjunct at a time, so the disjunction is not
    /// passed whole). Each negation is [`Self::negated_requires`]'s, which holds wherever the
    /// guard does not. Only guards over hooked sorts count (ruling a8 2026-12-04): every variable
    /// of each is of a sort with a hook, whose elements are the hook's values, so no reading of
    /// the text's own sorts enters. Where the readers show it, at every instance some guard holds,
    /// and its equation, whose left side matches every instance, applies there.
    ///
    /// Where that does not show it, the guards' Boolean structure is read
    /// ([`Self::guard_cases_cover`]): the instances are split on the leaves of the guards'
    /// `andBool`, `orBool` and `notBool` until some guard holds in every case.
    fn guards_cover(&self, facts: &[Predicate], guards: &[Vec<Predicate>]) -> bool {
        if guards.is_empty()
            || !guards.iter().flatten().all(|guard| {
                guard
                    .free_variables()
                    .iter()
                    .all(|variable| crate::confluence::symbols::fixed_carrier(self, &variable.sort))
            })
        {
            return false;
        }
        let kept_one = guards.len() >= 2
            && guards
                .iter()
                .map(|guard| self.negated_requires(guard))
                .collect::<Option<Vec<_>>>()
                .is_some_and(|negations| {
                    (0..guards.len()).any(|kept| {
                        let mut known = facts.to_vec();
                        known.extend(
                            negations
                                .iter()
                                .enumerate()
                                .filter(|(index, _)| *index != kept)
                                .map(|(_, negation)| negation.clone()),
                        );
                        guards[kept].iter().all(|guard| {
                            crate::confluence::conditions::implied_by_integers(self, &known, guard)
                        })
                    })
                });
        if kept_one {
            return true;
        }
        let shapes = guards
            .iter()
            .map(|guard| GuardShape::of(self, guard))
            .collect::<Vec<_>>();
        let mut known = facts.to_vec();
        let mut budget = GUARD_CASE_NODES;
        self.guard_cases_cover(&mut known, &shapes, &mut budget)
    }

    /// Whether some guard (each read as its Boolean structure, [`GuardShape`]) holds at every
    /// instance where `known` holds, by a split on the guards' leaves. In a case:
    /// - where the integer readers refute `known`, no instance is in it;
    /// - each leaf's value is read where it is shown: from a literal `known` states of its atom
    ///   ([`crate::confluence::conditions::literal_value_of`]: `=/=Int` false gives `==Int`
    ///   true, `S =/=String ""` is `S ==String ""` false), from its atom alone where the leaf is
    ///   defined (`ceil_free`; [`crate::confluence::conditions::ground_value_of`]: a ground
    ///   comparison of two literals), or from the integer readers, which show `\equals(leaf, b)`
    ///   implied ([`crate::confluence::conditions::implied_by_integers`]). Each of these states
    ///   the leaf defined with that value;
    /// - a guard every leaf of which has a value holds where its connectives give `true`:
    ///   `BOOL.and`, `BOOL.or` and `BOOL.not` are conjunction, disjunction and negation on two
    ///   Bool values (kk:t405-hook-attribute (A), the meaning being K's by its (2); K's text,
    ///   crates/k-rust/builtin/domains.md:1104-1124), and `andThenBool`, `orElseBool` reach the
    ///   same value where both operands have one. Then the case is covered;
    /// - otherwise the case is split on a leaf of a guard that may still hold, into the leaf
    ///   `true` and the leaf `false`. That is a split of every instance of the case only where
    ///   the leaf has exactly one value, `true` or `false`, there: it denotes at most one element
    ///   asking nothing ([`crate::confluence::conditions::one_element_without_reading`]) and is
    ///   defined, `ceil_free` or every obligation of its definedness walk ([`ceil_term`]) implied
    ///   by `known` (as the existence check discharges one: the integer readers, or a host hook's
    ///   domain row). Where no leaf can be split so, or every guard is shown false, the case is
    ///   not covered.
    ///
    /// Every leaf here is over hooked sorts ([`Self::guards_cover`]'s admission), whose elements
    /// are the hook's values, so no reading of the text's own sorts enters, and none is asked.
    /// The split visits at most [`GUARD_CASE_NODES`] cases in all (`budget`); past that it gives
    /// up, and the guards are not shown to cover.
    fn guard_cases_cover(
        &self,
        known: &mut Vec<Predicate>,
        shapes: &[GuardShape],
        budget: &mut usize,
    ) -> bool {
        if crate::confluence::conditions::refuted_by_integers(self, known) {
            return true;
        }
        let Some(rest) = budget.checked_sub(1) else {
            return false;
        };
        *budget = rest;
        let required = |leaf: &Term, value: bool| -> Option<Predicate> {
            let literal = self
                .domain_value(leaf.sort(), if value { "true" } else { "false" })
                .ok()?;
            Some(Predicate::Equals(leaf.clone(), literal))
        };
        let mut leaves = Vec::new();
        for shape in shapes {
            shape.leaves(&mut leaves);
        }
        let values = leaves
            .iter()
            .map(|leaf| {
                let value = known
                    .iter()
                    .find_map(|assumed| {
                        crate::confluence::conditions::literal_value_of(self, assumed, leaf)
                    })
                    .or_else(|| {
                        leaf.ceil_free()
                            .then(|| crate::confluence::conditions::ground_value_of(self, leaf))
                            .flatten()
                    })
                    .or_else(|| {
                        [true, false].into_iter().find(|value| {
                            required(leaf, *value).is_some_and(|literal| {
                                crate::confluence::conditions::implied_by_integers(
                                    self, known, &literal,
                                )
                            })
                        })
                    });
                ((*leaf).clone(), value)
            })
            .collect::<Vec<_>>();
        let value_of = |leaf: &Term| {
            values
                .iter()
                .find(|(known_leaf, _)| known_leaf == leaf)
                .and_then(|(_, value)| *value)
        };
        if shapes
            .iter()
            .any(|shape| shape.value(&value_of) == Some(true))
        {
            return true;
        }
        let split = shapes
            .iter()
            .filter(|shape| shape.may_be(true, &value_of))
            .flat_map(|shape| {
                let mut leaves = Vec::new();
                shape.leaves(&mut leaves);
                leaves
            })
            .find(|leaf| value_of(leaf).is_none() && self.splittable_leaf(known, leaf))
            .cloned();
        let Some(leaf) = split else {
            return false;
        };
        [true, false].into_iter().all(|value| {
            let Some(literal) = required(&leaf, value) else {
                return false;
            };
            known.push(literal);
            let covered = self.guard_cases_cover(known, shapes, budget);
            known.pop();
            covered
        })
    }

    /// Whether the Boolean `leaf` has exactly one value, `true` or `false`, at every instance
    /// where `known` holds, so that a split on it covers them ([`Self::guard_cases_cover`]): it
    /// denotes at most one element asking nothing, and it is `ceil_free` or every obligation of
    /// its definedness walk ([`ceil_term`]) is implied by `known`, by the integer readers or a
    /// host hook's domain row (as the existence check discharges an obligation). A Bool sort has
    /// the two values `true` and `false` and no other (kk:t405-hook-attribute (12), D at Bool).
    fn splittable_leaf(&self, known: &[Predicate], leaf: &Term) -> bool {
        crate::confluence::conditions::one_element_without_reading(leaf)
            && (leaf.ceil_free()
                || ceil_term(self, leaf).is_ok_and(|obligations| {
                    obligations.iter().all(|obligation| {
                        *obligation == Predicate::True
                            || crate::confluence::conditions::implied_by_integers(
                                self, known, obligation,
                            )
                            || implied_by_hook_domain(self, known, obligation)
                    })
                }))
    }

    /// Whether the constructor narrowings `narrowed` (each a case's one binding of a variable of
    /// the case to a constructor applied to distinct fresh variables, [`constructor_narrowing`])
    /// bind one variable to every constructor of its sort, so that the cases cover every
    /// instance. That needs only the sort's one-step no junk: every element of the sort is the
    /// value of one of those constructors at some arguments. It does not need every element to
    /// be a finite term of them (kk:t710-ctor-terms-finite's `generated`): what that rules out,
    /// an element `e = c(..., e, ...)`, is still some constructor's value, which a case binding
    /// the variable to that constructor at fresh variables covers (ruling a8 2026-12-04, Q64).
    ///
    /// `Some(false)` where a written no-junk sentence of the sort states it: a complete
    /// `\or` of its constructors marked `constructor{}()` ([`BackendDefinition::finite_constructor_heads`])
    /// every head of which has a case. `Some(true)` where none does and the cases are one per
    /// declared constructor of the sort ([`Self::sort_constructors`]): the no junk then rests on
    /// the attribute `constructor{}()` alone, which the default `constructors-unless-equated` of
    /// kk:t396-ctor-attribute-alone states at every symbol that carries it, equated or not (its
    /// (4), (11), (13)); the caller asks that reading where its decision rests on it. `None`
    /// where the narrowings do not cover the sort.
    fn constructors_cover(
        &self,
        narrowed: &[(Variable, crate::definition::ConstructorHead)],
    ) -> Option<bool> {
        let (variable, _) = narrowed.first()?;
        if narrowed.iter().any(|(other, _)| other != variable) {
            return None;
        }
        let heads: std::collections::BTreeSet<_> =
            narrowed.iter().map(|(_, head)| head.clone()).collect();
        if self
            .finite_constructor_heads(&variable.sort)
            .is_some_and(|written| written.is_covered_by(&heads))
        {
            return Some(false);
        }
        let constructors = self.sort_constructors(&variable.sort)?;
        constructors
            .iter()
            .all(|constructor| {
                heads.iter().any(|head| {
                    matches!(head, crate::definition::ConstructorHead::Symbol { name, .. }
                        if name == constructor)
                })
            })
            .then_some(true)
    }

    /// The constructors of `sort`, where its elements are built from them alone: a sort without
    /// parameters, hook or domain values and with no proper subsort (an element injected from a
    /// subsort, or a domain value, is a generator of the sort beside its constructors,
    /// kk:t396-ctor-attribute-alone (13)), and its declared constructors
    /// (`constructor{}()`, no sort variables, no injection) with `sort` as result sort; `None`
    /// where the sort is not such or has none.
    ///
    /// The list is the whole generator set of the no junk kk:t396-ctor-attribute-alone's default
    /// states (its (14)): every symbol of the sort that carries `constructor{}()`, those heading
    /// an equation included. So a constructor with sort variables whose result sort is `sort`, or
    /// a sort variable, which builds elements of `sort` at its instances (`c{S}(S) : E`), makes
    /// it `None`: leaving it out would read a cover as complete while `c{S}(x)` is uncovered
    /// (AUDIT396, a8's ruling from KCore: no decision uses a reduced generator set). The overload
    /// members of result `sort` that carry neither `function{}()` nor `hook{}(..)` are generators
    /// of that no junk too, with or without `constructor{}()` (t396 [ruling.kore], members
    /// bullet: "The no junk, where a reading states it, still counts members among the sort's
    /// generators"; (14), narrowed by KCore 2026-12-05: a function member's values are elements
    /// the generators build, and kompile's written no junk lists none), so they are listed after
    /// the constructors, and one with sort variables makes it `None` alike. The members are the
    /// symbols the load's overload relation names ([`crate::definition::OverloadGraph`]); members
    /// alone state no no junk, so a sort with no constructor is `None` still.
    fn sort_constructors(&self, sort: &Sort) -> Option<Vec<Name>> {
        let SortNode::Application { name, arguments } = sort.node() else {
            return None;
        };
        let info = self.sorts().get(name)?;
        if !arguments.is_empty()
            || !info.parameters.is_empty()
            || info.hook.is_some()
            || info.has_domain_values
            || self.sort_graph().closures().any(|(supersort, below)| {
                supersort.sort() == sort && below.iter().any(|sub| sub.sort() != sort)
            })
        {
            return None;
        }
        // A generator member: one carrying neither `function{}()` nor `hook{}(..)` (t396 (14),
        // KCore's narrowing of 2026-12-05; `k_rust_kore::kore::no_base::generator_member`).
        let member = |symbol: &crate::term::Symbol| {
            self.overloads().is_overloaded(&symbol.name)
                && !symbol.attributes.written_function
                && symbol.attributes.hook.is_none()
        };
        if self.symbols().values().any(|symbol| {
            (symbol.attributes.declares_constructor() || member(symbol))
                && !symbol.is(k_rust_kore::names::WellKnownSymbol::Inj)
                && !symbol.sort_variables.is_empty()
                && (symbol.result_sort == *sort
                    || matches!(symbol.result_sort.node(), SortNode::Variable(_)))
        }) {
            return None;
        }
        let at_sort = |symbol: &&Arc<crate::term::Symbol>| {
            !symbol.is(k_rust_kore::names::WellKnownSymbol::Inj)
                && symbol.sort_variables.is_empty()
                && symbol.result_sort == *sort
        };
        let mut constructors: Vec<Name> = self
            .symbols()
            .values()
            .filter(|symbol| at_sort(symbol) && symbol.attributes.declares_constructor())
            .map(|symbol| symbol.name.clone())
            .collect();
        if constructors.is_empty() {
            return None;
        }
        constructors.extend(
            self.symbols()
                .values()
                .filter(|symbol| {
                    at_sort(symbol) && !symbol.attributes.declares_constructor() && member(symbol)
                })
                .map(|symbol| symbol.name.clone()),
        );
        Some(constructors)
    }

    /// The term the evaluation of the ground `term` reaches from the definition's sentences and
    /// hooks alone, with the ids of the equations it applied, in order: `None` where `term` is
    /// not ground, where the evaluation stops, ends at its budget, conjoins a condition or finds
    /// `\bottom`, or where it took a reading of KCore's parameters or met any other fact a model
    /// may choose. The evaluation is [`Self::ground_total_refutations`]'s (the simplifier's, in
    /// `Proof` mode, taking no reading, under the load's poll budget, with the thread's notes set
    /// aside), so where it gives a term, each step it took is an axiom or a hook's value: a step
    /// by an equation is one of the ids returned, and a caller that reads the result as what
    /// every model gives `term` checks that none of them is a claim (a `simplification`).
    #[must_use]
    pub fn ground_evaluation(&self, term: &Term) -> Option<(Term, Vec<String>)> {
        if !term.attributes().variables.is_empty() {
            return None;
        }
        let (result, facts) = crate::path_facts::discarded(|| {
            crate::path_facts::collect(|| {
                crate::stop::detached(|| {
                    crate::confluence::budgeted(|| {
                        crate::open_point::reading_free(|| {
                            crate::evaluation::with_evaluation(
                                crate::evaluation::EvaluationMode::Proof,
                                || {
                                    crate::simplify::simplify(
                                        self,
                                        term,
                                        crate::simplify::SimplificationOptions::default(),
                                    )
                                },
                            )
                        })
                    })
                    .0
                })
            })
        });
        if !facts.all().is_empty() {
            return None;
        }
        let simplification = result.ok()?.ok()?;
        if !simplification.is_unconditional()
            || simplification.exhausted.is_some()
            || simplification.undefined_term.is_some()
            || simplification.bottom.is_some()
        {
            return None;
        }
        let parts = simplification.into_parts();
        Some((parts.term, parts.applied_rules))
    }
}

/// Why [`BackendDefinition::equation_gives_a_value`] does not show an equation gives every
/// instance where it applies a value ([`BackendDefinition::equation_value_not_shown`]): a report
/// of the first cause met, in the order that function checks them. It decides nothing.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ValueNotShown {
    /// The right side is no term.
    RightSideNotATerm,
    /// The equation holds an open literal.
    OpenLiterals,
    /// The equation rests on a reading of its K text.
    RestsOnReadings,
    /// An atom of the `ensures` is not one of the `requires`' atoms.
    EnsuresNotAmongRequires,
    /// The walk met a budget or stack stop.
    Stopped,
    /// A step of the walk answered an open point otherwise than by resting on a reading of the
    /// load; with the readings a default-mode walk of the same equation takes (empty where it
    /// takes none), which name the points met.
    AnsweredOpenPoint(Vec<crate::open_point::ParameterReading>),
    /// A step of the walk rested on a reading of the load (kk:t491's production value, for one);
    /// with the readings a default-mode walk takes, as for [`Self::AnsweredOpenPoint`].
    RestedOnReading(Vec<crate::open_point::ParameterReading>),
    /// A step of the walk met an application whose one value rests on kk:t397's
    /// functional-axiom, which is not taken here.
    RestedOnFunctionalAxiom,
    /// The walk gave a [`DeferredOutcome`]: an operand never evaluated whose definedness depends
    /// on an impure application.
    Deferred,
    /// Obligations of the right side that neither the left side nor the `requires` discharges,
    /// in the walk's order.
    Owed(Vec<OwedObligation>),
    /// The walk applied a ceil equation, by this id, at a symbol that is not hooked.
    UnhookedCeilEquation(String),
    /// The walk applied a simplification equation, by this id: a claim, not a sentence of the
    /// theory (kk:t217).
    SimplificationClaim(String),
    /// The walk applied a function equation, by this id, that has an `ensures`.
    FunctionEquationEnsures(String),
    /// The function equations the walk applied unfold back to the equation's own head or to a
    /// head already on their path; the id of one equation on the loop.
    UnfoldingLoop(String),
    /// The walk applied an equation by an id that names no equation of the function,
    /// simplification or ceil theories, or names equations of two of them.
    UnclassifiedAxiom(String),
}

/// An obligation of an equation's right side left undischarged ([`ValueNotShown::Owed`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwedObligation {
    /// The obligation.
    pub obligation: Predicate,
    /// The first application of the right side, in pre-order, whose own definedness (its opaque
    /// `\ceil`, or what a ceil equation or the observation catalog states of it) holds the
    /// obligation: its symbol's name and its hook. `None` where no application's own
    /// definedness holds it (a collection's key condition, a set variable, a conjunction's
    /// sides).
    pub owed_by: Option<(String, Option<String>)>,
    /// What the `requires` states that bears on the obligation.
    pub requires: RequiresBearing,
}

/// What an equation's `requires` states that bears on an obligation left undischarged
/// ([`OwedObligation::requires`]), for a report.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RequiresBearing {
    /// The equation has no `requires` atom besides `\top`.
    None,
    /// The `requires` has an atom, and does not imply the obligation by what the walk reads: the
    /// obligation is none of its atoms, as written or simplified, nor an obligation of one, and
    /// the integer readers do not refute the `requires` beside the obligation's negation
    /// (`confluence::conditions::implied_by_integers`).
    NotImplied,
}

impl RequiresBearing {
    /// The name a report writes.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::None => "no-requires",
            Self::NotImplied => "requires-does-not-imply",
        }
    }
}

impl ValueNotShown {
    /// The cause's name a report writes, the obligations' detail apart.
    #[must_use]
    pub fn name(&self) -> &'static str {
        match self {
            Self::RightSideNotATerm => "right-side-not-a-term",
            Self::OpenLiterals => "open-literals",
            Self::RestsOnReadings => "rests-on-readings",
            Self::EnsuresNotAmongRequires => "ensures-not-among-requires",
            Self::Stopped => "stopped",
            Self::AnsweredOpenPoint(_) => "answered-open-point",
            Self::RestedOnReading(_) => "rested-on-reading",
            Self::RestedOnFunctionalAxiom => "rested-on-functional-axiom",
            Self::Deferred => "deferred",
            Self::Owed(_) => "owed",
            Self::UnhookedCeilEquation(_) => "unhooked-ceil-equation",
            Self::SimplificationClaim(_) => "simplification-claim",
            Self::FunctionEquationEnsures(_) => "function-equation-ensures",
            Self::UnfoldingLoop(_) => "unfolding-loop",
            Self::UnclassifiedAxiom(_) => "unclassified-axiom",
        }
    }

    /// The id of the equation the cause names, where it names one.
    #[must_use]
    pub fn equation_id(&self) -> Option<&str> {
        match self {
            Self::UnhookedCeilEquation(id)
            | Self::SimplificationClaim(id)
            | Self::FunctionEquationEnsures(id)
            | Self::UnfoldingLoop(id)
            | Self::UnclassifiedAxiom(id) => Some(id),
            _ => None,
        }
    }
}

/// The bound on the nested splits of [`BackendDefinition::split_discharges`]: each replaces one
/// application by an equation's right side, so the bound keeps a recursive function's split from
/// going on.
const SPLIT_DEPTH: usize = 6;

/// What a [`BackendDefinition::split_discharges`] that discharged its obligation rests on,
/// asked by its caller once the decision stands on it.
struct SplitRests {
    /// A cover rests on the no junk of the attribute `constructor{}()`
    /// (kk:t396-ctor-attribute-alone, [`BackendDefinition::constructors_cover`]).
    attribute_no_junk: bool,
    /// The subject was taken at the left side's aliases, whose representatives' at most one
    /// element owes these readings (kk:t400-ctor-functional's `one-value`, alone or paired with
    /// kk:t397's `functional-axiom`; [`left_side_aliases`]).
    alias_count: crate::term::ConstructorCountAsks,
}

/// One attempt of [`BackendDefinition::split_discharges`], at the left side's aliases or at the
/// subject as written, with its trace held apart: what it used where it discharged the
/// obligation, the coverage its walk reported (handed on only for the attempt the outcome rests
/// on), what its answers added to the thread's counters (passed over by the decision's mark
/// for an attempt discarded), and the ceil claims' instances it admitted, with the points their
/// admissions met and the answers their provisional asks gave (handed on to the decision's
/// collection only for the attempt the outcome rests on, [`held_claims`]).
struct SplitAttempt {
    used: Option<SplitUse>,
    coverage: crate::coverage::RunCoverage,
    counts: crate::open_point::AnswerCounts,
    claims: Option<ClaimCollection>,
}

/// What a [`BackendDefinition::split_discharges`] used: the ids of the equations it split over,
/// and whether a cover rests on the no junk of the attribute `constructor{}()`
/// (kk:t396-ctor-attribute-alone, [`BackendDefinition::constructors_cover`]).
#[derive(Default)]
struct SplitUse {
    ids: std::collections::BTreeSet<String>,
    attribute_no_junk: bool,
}

/// One case of [`BackendDefinition::split_discharges`]: the instance of the rule's left side,
/// the application whose definedness is owed there, the facts the case has (the rule's
/// `requires` and each equation case's, instantiated), and for each catch-all equation taken,
/// its application and the equations of the groups above it, whose not applying is read once
/// the instance is fixed.
struct SplitCase {
    lhs: Term,
    subject: Term,
    facts: Vec<Predicate>,
    passed_over: Vec<(Term, Vec<Arc<RewriteRule>>)>,
}

impl SplitCase {
    /// The variables of the case: an equation is renamed apart from them.
    fn scope(&self) -> crate::term::Variables {
        let mut variables: std::collections::BTreeSet<Variable> = std::collections::BTreeSet::new();
        let mut terms = vec![&self.lhs, &self.subject];
        terms.extend(self.passed_over.iter().map(|(application, _)| application));
        for term in terms {
            variables.extend(term.attributes().variables.iter().cloned());
        }
        for fact in &self.facts {
            variables.extend(fact.free_variables());
        }
        variables.into_iter().collect()
    }

    /// The case refined by `equation`, a case of the equations of `split` (an application of
    /// the case), with `subject` the owed application there.
    fn refined(&self, split: &Term, subject: Term, equation: &EquationCase) -> Self {
        let at = |term: &Term| substitute(term, &equation.substitution);
        #[expect(
            clippy::disallowed_methods,
            reason = "the case's facts at a narrower instance, where they hold as they did"
        )]
        let mut facts = substitute_predicates(&self.facts, &equation.substitution);
        facts.extend(equation.requires.iter().cloned());
        let mut passed_over: Vec<(Term, Vec<Arc<RewriteRule>>)> = self
            .passed_over
            .iter()
            .map(|(application, higher)| (at(application), higher.clone()))
            .collect();
        if let Some(higher) = &equation.passed_over {
            passed_over.push((at(split), higher.clone()));
        }
        Self {
            lhs: at(&self.lhs),
            subject,
            facts,
            passed_over,
        }
    }
}

/// One equation's case ([`BackendDefinition::equation_cases`]): its unifier with the
/// application, its right side and `requires` under it, and, for a catch-all equation, the
/// equations of the groups above it.
struct EquationCase {
    substitution: crate::substitution::Substitution,
    value: Term,
    requires: Vec<Predicate>,
    passed_over: Option<Vec<Arc<RewriteRule>>>,
    id: String,
}

/// How many cases [`BackendDefinition::guard_cases_cover`] visits at most for one cover: each
/// split doubles the cases below it, so the bound keeps a cover over many guards from growing
/// without end (ten guards of four conjuncts each, kore.k's `msDom`, need tens). Past it the
/// guards are not shown to cover, which only leaves a split not taken.
const GUARD_CASE_NODES: usize = 256;

/// A guard's Boolean structure ([`BackendDefinition::guard_cases_cover`]): its conjuncts, the
/// connectives `andBool`/`andThenBool` (`All`), `orBool`/`orElseBool` (`Any`) and `notBool`
/// (`Not`) of each Boolean term it requires, and their *leaves*, the Boolean terms under them
/// headed by none of those. A conjunct that requires no Boolean term (an ML `\not`, `\or`, ...)
/// is `Unread`: the guard is never shown to hold through it.
enum GuardShape {
    All(Vec<GuardShape>),
    Any(Vec<GuardShape>),
    Not(Box<GuardShape>),
    Leaf(Term),
    Unread,
}

impl GuardShape {
    /// The shape of a guard, the conjunction of the instantiated `requires` `guard`: a conjunct
    /// `\equals(c, b)` (or `c` alone, `b` true) not under `\not` holds where `c` is defined and
    /// has the value `b` ([`crate::confluence::conditions::required_boolean`]).
    fn of(definition: &BackendDefinition, guard: &[Predicate]) -> Self {
        Self::All(
            guard
                .iter()
                .filter(|conjunct| **conjunct != Predicate::True)
                .map(|conjunct| {
                    match crate::confluence::conditions::required_boolean(definition, conjunct) {
                        Some((term, true)) => Self::of_term(&term),
                        Some((term, false)) => Self::Not(Box::new(Self::of_term(&term))),
                        None => Self::Unread,
                    }
                })
                .collect(),
        )
    }

    /// The shape of the Boolean term `term`, read through the hooks `BOOL.and`, `BOOL.andThen`,
    /// `BOOL.or`, `BOOL.orElse` and `BOOL.not`.
    fn of_term(term: &Term) -> Self {
        let TermKind::Application {
            symbol, arguments, ..
        } = term.kind()
        else {
            return Self::Leaf(term.clone());
        };
        match (symbol.attributes.hook.as_deref(), arguments.as_slice()) {
            (Some("BOOL.and" | "BOOL.andThen"), [left, right]) => {
                Self::All(vec![Self::of_term(left), Self::of_term(right)])
            }
            (Some("BOOL.or" | "BOOL.orElse"), [left, right]) => {
                Self::Any(vec![Self::of_term(left), Self::of_term(right)])
            }
            (Some("BOOL.not"), [inner]) => Self::Not(Box::new(Self::of_term(inner))),
            _ => Self::Leaf(term.clone()),
        }
    }

    /// The leaves of the shape, each once, in the order written, appended to `into`.
    fn leaves<'a>(&'a self, into: &mut Vec<&'a Term>) {
        match self {
            Self::All(parts) | Self::Any(parts) => {
                for part in parts {
                    part.leaves(into);
                }
            }
            Self::Not(inner) => inner.leaves(into),
            Self::Leaf(leaf) => {
                if !into.contains(&leaf) {
                    into.push(leaf);
                }
            }
            Self::Unread => {}
        }
    }

    /// The shape's value where `value_of` gives each leaf's: `Some` only where every leaf has a
    /// value, since a connective's value is stated only on two Bool values (an operand without
    /// a value may be undefined, and the strict connectives are undefined there).
    fn value(&self, value_of: &dyn Fn(&Term) -> Option<bool>) -> Option<bool> {
        match self {
            Self::All(parts) => parts.iter().try_fold(true, |all, part| {
                part.value(value_of).map(|value| all && value)
            }),
            Self::Any(parts) => parts.iter().try_fold(false, |any, part| {
                part.value(value_of).map(|value| any || value)
            }),
            Self::Not(inner) => inner.value(value_of).map(|value| !value),
            Self::Leaf(leaf) => value_of(leaf),
            Self::Unread => None,
        }
    }

    /// Whether the shape may have the value `wanted` at some instance where the leaves have the
    /// values `value_of` gives (the others any value, or none): `false` only where the leaves
    /// with a value rule it out, as `a andBool b` with `a` false is never `true`.
    fn may_be(&self, wanted: bool, value_of: &dyn Fn(&Term) -> Option<bool>) -> bool {
        match self {
            Self::All(parts) if wanted => parts.iter().all(|part| part.may_be(true, value_of)),
            Self::All(parts) => parts.iter().any(|part| part.may_be(false, value_of)),
            Self::Any(parts) if wanted => parts.iter().any(|part| part.may_be(true, value_of)),
            Self::Any(parts) => parts.iter().all(|part| part.may_be(false, value_of)),
            Self::Not(inner) => inner.may_be(!wanted, value_of),
            Self::Leaf(leaf) => value_of(leaf).is_none_or(|value| value == wanted),
            // Never shown to hold, so it never steers a split toward its guard.
            Self::Unread => !wanted,
        }
    }
}

/// A case's unifier `substitution` with each binding of a variable of the case (`scope`) to a
/// variable of the equation (outside `scope`) turned around, the equation's variable bound to
/// the case's, where that equation variable is bound by no other such binding: the same unifier
/// up to renaming the equation's variable, which binds the case's variable to nothing, so a left
/// side that matches the application is seen to match it whichever way the unifier oriented a
/// pair of variables.
fn toward_case(
    substitution: &crate::substitution::Substitution,
    scope: &crate::term::Variables,
) -> crate::substitution::Substitution {
    let mut turned: crate::substitution::Substitution = Default::default();
    for (variable, value) in substitution {
        if let TermKind::Variable(other) = value.kind()
            && scope.contains(variable)
            && !scope.contains(other)
            && !substitution.contains_key(other)
            && !turned.contains_key(other)
        {
            turned.insert(other.clone(), Term::variable(variable.clone()));
        }
    }
    if turned.is_empty() {
        return substitution.clone();
    }
    let mut oriented: crate::substitution::Substitution = substitution
        .iter()
        .filter(|(variable, value)| {
            !matches!(value.kind(), TermKind::Variable(other)
                if turned.get(other).is_some_and(|back| matches!(back.kind(), TermKind::Variable(back) if back == *variable)))
        })
        .map(|(variable, value)| (variable.clone(), substitute(value, &turned)))
        .collect();
    oriented.extend(turned);
    oriented
}

/// The one binding a case's unifier `substitution` makes of a variable of the case (`scope`),
/// where it binds exactly one and binds it to a declared constructor applied to distinct
/// variables of its argument sorts, none of the case's and none bound by the unifier: the
/// variable and the constructor's head (its name at its sort arguments). `None` otherwise
/// ([`BackendDefinition::constructors_cover`]).
fn constructor_narrowing(
    substitution: &crate::substitution::Substitution,
    scope: &crate::term::Variables,
) -> Option<(Variable, crate::definition::ConstructorHead)> {
    let mut bound = substitution
        .iter()
        .filter(|(variable, _)| scope.contains(variable));
    let (Some((variable, value)), None) = (bound.next(), bound.next()) else {
        return None;
    };
    let TermKind::Application {
        symbol,
        sort_arguments,
        arguments,
    } = value.kind()
    else {
        return None;
    };
    if !symbol.attributes.declares_constructor()
        || symbol.is(k_rust_kore::names::WellKnownSymbol::Inj)
        || arguments.len() != symbol.argument_sorts.len()
    {
        return None;
    }
    let mut fresh = std::collections::BTreeSet::new();
    let general = arguments
        .iter()
        .zip(&symbol.argument_sorts)
        .all(|(argument, sort)| {
            matches!(argument.kind(), TermKind::Variable(argument)
                if argument.sort == *sort
                    && !scope.contains(argument)
                    && !substitution.contains_key(argument)
                    && fresh.insert(argument.clone()))
        });
    general.then(|| {
        (
            variable.clone(),
            crate::definition::ConstructorHead::Symbol {
                name: symbol.name.clone(),
                sort_arguments: *sort_arguments,
            },
        )
    })
}

/// How the cases of [`BackendDefinition::equation_cases_covered`] cover every instance.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CaseCover {
    /// An equation applies at every instance: a catch-all one, one that matches the application
    /// with an implied `requires`, or guards over hooked sorts whose disjunction the facts imply.
    Applies,
    /// One case per constructor of a variable's sort ([`BackendDefinition::constructors_cover`]),
    /// with whether that rests on the attribute `constructor{}()` alone.
    Constructors { attribute_no_junk: bool },
    /// The empty list and one element followed by a list, at a variable of a library list sort
    /// ([`list_shapes_cover`]).
    ListShapes,
}

impl CaseCover {
    /// Whether the cover rests on the one-step no junk `constructor{}()` states
    /// (kk:t396-ctor-attribute-alone).
    fn attribute_no_junk(self) -> bool {
        matches!(
            self,
            Self::Constructors {
                attribute_no_junk: true
            }
        )
    }
}

/// The shape a case's unifier binds a list variable of the case to ([`list_narrowing`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ListShape {
    /// The empty list.
    Empty,
    /// One element followed by a list, both fresh variables.
    Item,
}

/// The one binding a case's unifier `substitution` makes of a variable of the case (`scope`),
/// where it binds exactly one, the variable is of a sort hooked `LIST.List`, and it is bound to
/// the empty list or to a list of one head element followed by a rest, the head and the rest
/// distinct element variables, none of the case's and none bound by the unifier: the variable
/// and the shape. `None` otherwise ([`list_shapes_cover`]).
fn list_narrowing(
    substitution: &crate::substitution::Substitution,
    scope: &crate::term::Variables,
) -> Option<(Variable, ListShape)> {
    let mut bound = substitution
        .iter()
        .filter(|(variable, _)| scope.contains(variable));
    let (Some((variable, value)), None) = (bound.next(), bound.next()) else {
        return None;
    };
    let TermKind::List {
        definition: list,
        heads,
        rest,
    } = value.kind()
    else {
        return None;
    };
    if variable.kind != VariableKind::Element
        || !matches!(variable.sort.node(), SortNode::Application { name, .. } if *name == list.list_sort)
    {
        return None;
    }
    let fresh = |term: &Term| {
        matches!(term.kind(), TermKind::Variable(fresh)
            if fresh.kind == VariableKind::Element
                && !scope.contains(fresh)
                && !substitution.contains_key(fresh))
    };
    match (heads.len(), heads.first(), rest) {
        (0, _, None) => Some((variable.clone(), ListShape::Empty)),
        (1, Some(head), Some((rest, tails)))
            if tails.is_empty() && fresh(head) && fresh(rest) && head != rest =>
        {
            Some((variable.clone(), ListShape::Item))
        }
        _ => None,
    }
}

/// Whether the list narrowings `listed` ([`list_narrowing`]) bind one variable to the empty list
/// and to one element followed by a list. They then cover every instance: the values of a
/// library list sort are the finite sequences of its elements (kk:t405-hook-attribute (D),
/// kk:t34-collection-values), and every finite sequence is empty or an element followed by a
/// finite sequence, its first element and the rest. That rests on no reading.
fn list_shapes_cover(listed: &[(Variable, ListShape)]) -> bool {
    let Some((variable, _)) = listed.first() else {
        return false;
    };
    listed.iter().all(|(other, _)| other == variable)
        && listed.iter().any(|(_, shape)| *shape == ListShape::Empty)
        && listed.iter().any(|(_, shape)| *shape == ListShape::Item)
}

/// `term[from := to]` at every occurrence of `from` reached through application arguments.
fn replace_subterm(term: &Term, from: &Term, to: &Term) -> Term {
    if term == from {
        return to.clone();
    }
    match term.kind() {
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } => Term::application(
            symbol.clone(),
            *sort_arguments,
            arguments
                .iter()
                .map(|argument| replace_subterm(argument, from, to))
                .collect(),
        ),
        _ => term.clone(),
    }
}

/// The innermost application of a function the text defines by equations (computed, not hooked)
/// in `term`, reached through application arguments, leftmost first; `term` itself where it is
/// one and none of its arguments holds one.
fn innermost_equation_application(term: &Term) -> Option<Term> {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return None;
    };
    arguments
        .iter()
        .find_map(innermost_equation_application)
        .or_else(|| {
            (symbol.attributes.is_computed() && symbol.attributes.hook.is_none())
                .then(|| term.clone())
        })
}

/// The aliases a left side `lhs` states: for each term-level conjunction in it without a set
/// variable, each of its element-variable conjuncts bound to one other conjunct (its first that
/// is no variable, or else its first variable), where that conjunct does not hold the variable
/// and owes nothing (`ceil_free`: the substitution brings no obligation into the subject), and
/// that denotes at most one element at each valuation ([`representative_count_owing`]); with
/// what reading that at most one element owes, asked by the caller where its decision rests
/// on the aliases. Reached through applications, injections and the conjunctions' own
/// conjuncts.
///
/// `left /\ right` denotes the elements both sides denote (`and_side`), so at every valuation
/// where the left side denotes an element, which is every instance the rule applies at, a
/// conjunction in it denotes one, which each of its conjuncts denotes. An element variable `X`
/// denotes exactly its value, so `\and(r, X)` nonempty gives `X ∈ r`. That is `X = r` where `r`
/// denotes at most one element, which is not true of every term: it rests on what each symbol of
/// `r` states. A domain value, an element variable, and an injection or collection built of them
/// denote at most one; an application of a `function{}()` symbol at most one by
/// kk:t244-eq-many-valued-no-functional's bound (the settled convention, asking nothing; ruling
/// a8 Q70), wherever its arguments do; a declared constructor's at most one rests on
/// kk:t400-ctor-functional's `one-value` (or with `functional{}()` on the pair with kk:t397's
/// `functional-axiom`), owed and asked by the caller (`ConstructorCountAsks`); a symbol written
/// `functional{}()` alone rests on kk:t397's `functional-axiom`, which is not wired here: such a
/// representative gives no alias, and its obligation stays owed as without one. Anything else
/// (a set variable, a conjunction, a hookless literal, kk:t440-hookless-token-dv, a plain
/// symbol no sentence gives one value) gives no alias. A left side `f(\and("p", X), L)`,
/// kompile's premise `\in(X0, \and("p", X))`, applies exactly where `X0 = "p"` and `X0 = X`,
/// so `X = "p"` at every instance it applies at: a fact of the left side, which a case split of
/// its right side may substitute (ruling a8 Q71, 2026-12-04). One binding per variable: a later
/// conjunction that binds it again states an equality the substitution does not need.
fn left_side_aliases(
    lhs: &Term,
) -> (
    crate::substitution::Substitution,
    crate::term::ConstructorCountAsks,
) {
    let mut aliases = crate::substitution::Substitution::new();
    let mut owed = crate::term::ConstructorCountAsks::default();
    let mut pending = vec![lhs];
    while let Some(term) = pending.pop() {
        match term.kind() {
            TermKind::And(..) => {
                let mut conjuncts = Vec::new();
                let mut chain = vec![term];
                while let Some(node) = chain.pop() {
                    if let TermKind::And(left, right) = node.kind() {
                        chain.extend([right, left]);
                    } else {
                        conjuncts.push(node);
                    }
                }
                let representative = conjuncts
                    .iter()
                    .find(|conjunct| !matches!(conjunct.kind(), TermKind::Variable(_)))
                    .or_else(|| conjuncts.first())
                    .copied();
                if let Some(representative) = representative
                    && representative.ceil_free()
                    && !holds_set_variable(term)
                    && let Some(count) = representative_count_owing(representative)
                {
                    for conjunct in &conjuncts {
                        if let TermKind::Variable(variable) = conjunct.kind()
                            && variable.kind == VariableKind::Element
                            && !std::ptr::eq(*conjunct, representative)
                            && !representative.attributes().variables.contains(variable)
                            && !aliases.contains_key(variable)
                        {
                            aliases.insert(variable.clone(), representative.clone());
                            owed = owed.join(count);
                        }
                    }
                }
                pending.extend(conjuncts);
            }
            TermKind::Application { arguments, .. } => pending.extend(arguments),
            TermKind::Injection { term, .. } => pending.push(term),
            _ => {}
        }
    }
    (aliases, owed)
}

/// What reading `term`, an alias's representative, owes to denote at most one element at each
/// valuation, asking nothing; `None` where it is not shown to ([`left_side_aliases`]). A domain
/// value of a hooked sort and an element variable denote one element; an injection and a
/// collection literal (an application of its partial concatenation and element symbols)
/// denote at most one wherever their parts do; an application of a declared constructor at
/// most one under kk:t400-ctor-functional's `one-value` (with `functional{}()` the pair with
/// kk:t397's `functional-axiom`), owed here (`ConstructorCountAsks::of_symbol`); an application
/// of any other symbol whose attributes state at most one value without a reading
/// (`SymbolAttributes::at_most_one_value`, a `function{}()` symbol by kk:t244's settled bound)
/// wherever its arguments do. A symbol whose at most one rests on kk:t397's `functional-axiom`
/// alone, a hookless literal (kk:t440-hookless-token-dv), a conjunction and a set variable are
/// not shown: no ask is made for them here, and the obligation stays owed, the safe side.
/// Known gap: functional{}()-alone gives no alias; a run-mode t397 ask (Q60) is added when a row
/// needs it.
fn representative_count_owing(term: &Term) -> Option<crate::term::ConstructorCountAsks> {
    use crate::term::ConstructorCountAsks;
    fn all<'a>(terms: impl IntoIterator<Item = &'a Term>) -> Option<ConstructorCountAsks> {
        terms
            .into_iter()
            .try_fold(ConstructorCountAsks::default(), |owed, term| {
                representative_count_owing(term).map(|below| owed.join(below))
            })
    }
    match term.kind() {
        TermKind::DomainValue { .. } => {
            (!term.holds_hookless_literal()).then(ConstructorCountAsks::default)
        }
        TermKind::Variable(variable) => {
            (variable.kind == VariableKind::Element).then(ConstructorCountAsks::default)
        }
        TermKind::Injection { term, .. } => representative_count_owing(term),
        TermKind::Application {
            symbol, arguments, ..
        } => {
            let node = if symbol.attributes.one_value_rests_on_constructor_reading() {
                ConstructorCountAsks::of_symbol(&symbol.attributes)
            } else if symbol.attributes.at_most_one_value() {
                symbol.note_definedness_trusted();
                ConstructorCountAsks::default()
            } else {
                return None;
            };
            all(arguments).map(|below| node.join(below))
        }
        TermKind::Map { entries, rest, .. } => all(entries
            .iter()
            .flat_map(|(key, value)| [key, value])
            .chain(rest.as_ref())),
        TermKind::List { heads, rest, .. } => all(heads.iter().chain(
            rest.iter()
                .flat_map(|(middle, tails)| std::iter::once(middle).chain(tails.iter())),
        )),
        TermKind::Set { elements, rest, .. } => all(elements.iter().chain(rest.as_ref())),
        TermKind::And(..) => None,
    }
}

/// Whether `patterns` are distinct element variables: a left side of them matches every
/// application of its head.
fn distinct_element_variables(patterns: &[Term]) -> bool {
    let mut seen = std::collections::BTreeSet::new();
    patterns.iter().all(|pattern| {
        matches!(pattern.kind(), TermKind::Variable(variable)
            if variable.kind == VariableKind::Element && seen.insert(variable.clone()))
    })
}

/// The id of a function equation among `unfolded` (the function equations the walk of `rule`
/// applied) on a loop of their unfolding, where there is one: an equation whose head is
/// `rule`'s, or whose right side or `requires` names `rule`'s head (the unfolding comes back to
/// the head being decided); or a cycle among the equations' heads, each head leading to the heads
/// its equations' right sides and `requires` name, a head naming itself included (the unfolding
/// comes back to a head already on its path).
///
/// The applied ids record which equations were used, not the order of the unfolding, so the
/// loop is read off the equations themselves: an edge stands for a step the unfolding may have
/// taken. That reads more loops than the unfolding took (a recursive equation applied once at a
/// term whose recursive call no equation unfolded further), never fewer, so a decision it lets
/// through rests on no loop.
fn unfolding_loop(rule: &RewriteRule, unfolded: &[Arc<RewriteRule>]) -> Option<String> {
    let head = |term: &Term| match term.kind() {
        TermKind::Application { symbol, .. } => Some(symbol.name.to_string()),
        _ => None,
    };
    let own = head(&rule.lhs)?;
    let mut edges: std::collections::BTreeMap<
        String,
        (String, std::collections::BTreeSet<String>),
    > = std::collections::BTreeMap::new();
    for equation in unfolded {
        let Some(from) = head(&equation.lhs) else {
            return Some(equation.attributes.unique_id.clone());
        };
        let mut named = std::collections::BTreeSet::new();
        let mut visit = |term: &Term| {
            visit_applications(term, &mut |application| {
                if let Some(name) = head(application) {
                    named.insert(name);
                }
            });
        };
        if let RuleRhs::Term(rhs) = &equation.rhs {
            visit(rhs);
        }
        for predicate in equation.requires.iter() {
            predicate.visit_terms(&mut visit);
        }
        if from == own || named.contains(&own) {
            return Some(equation.attributes.unique_id.clone());
        }
        let entry = edges
            .entry(from)
            .or_insert_with(|| (equation.attributes.unique_id.clone(), Default::default()));
        entry.1.extend(named);
    }
    // A depth-first search over the heads of the applied equations: a head met again while it is
    // still on the path closes a cycle.
    fn on_cycle(
        edges: &std::collections::BTreeMap<String, (String, std::collections::BTreeSet<String>)>,
        node: &str,
        path: &mut Vec<String>,
        done: &mut std::collections::BTreeSet<String>,
    ) -> Option<String> {
        if path.iter().any(|seen| seen == node) {
            return edges.get(node).map(|(id, _)| id.clone());
        }
        if done.contains(node) {
            return None;
        }
        let (_, targets) = edges.get(node)?;
        path.push(node.to_owned());
        for target in targets {
            if let Some(id) = on_cycle(edges, target, path, done) {
                return Some(id);
            }
        }
        path.pop();
        done.insert(node.to_owned());
        None
    }
    let mut done = std::collections::BTreeSet::new();
    edges
        .keys()
        .find_map(|node| on_cycle(&edges, node, &mut Vec::new(), &mut done))
}

impl OwedObligation {
    /// `obligation`, left undischarged by an equation whose right side is `rhs` and whose
    /// `requires` has the atoms `atoms`, named by the application owing it and what the
    /// `requires` states of it. Run in the walk's scope ([`BackendDefinition::equation_value_not_shown`]).
    fn named(
        definition: &BackendDefinition,
        rhs: &Term,
        atoms: &[&Predicate],
        obligation: Predicate,
    ) -> Self {
        let mut owed_by = None;
        visit_applications(rhs, &mut |term| {
            if owed_by.is_some() {
                return;
            }
            let TermKind::Application {
                symbol,
                sort_arguments,
                ..
            } = term.kind()
            else {
                return;
            };
            if !symbol.attributes.owes_definedness_at(sort_arguments) {
                return;
            }
            let own = apply_ceil_equation(definition, term)
                .unwrap_or_else(|| vec![Predicate::Ceil(term.clone())]);
            if own.contains(&obligation) {
                owed_by = Some((
                    symbol.name.to_string(),
                    symbol.attributes.hook.as_deref().map(str::to_owned),
                ));
            }
        });
        // An obligation left undischarged is, by the walk, one the `requires` does not imply.
        let requires = if atoms.iter().all(|atom| **atom == Predicate::True) {
            RequiresBearing::None
        } else {
            RequiresBearing::NotImplied
        };
        Self {
            obligation,
            owed_by,
            requires,
        }
    }
}

/// `work`, a report's walk after a decision ([`BackendDefinition::equation_value_not_shown`]),
/// run detached and under the check's budget, with the path facts it notes and the equations it
/// applies collected and discarded, so that it leaves nothing on the thread an enclosing run or
/// decision reads.
fn reported_apart<T>(work: impl FnOnce() -> T) -> T {
    crate::stop::detached(|| {
        crate::confluence::budgeted(|| {
            crate::path_facts::discarded(|| {
                crate::path_facts::collect(|| crate::coverage::collect(work).0).0
            })
        })
        .0
    })
}

/// Visit the applications of `term` in pre-order, those nested in collections included.
fn visit_applications(term: &Term, visitor: &mut impl FnMut(&Term)) {
    match term.kind() {
        TermKind::Application { arguments, .. } => {
            visitor(term);
            for argument in arguments {
                visit_applications(argument, visitor);
            }
        }
        TermKind::And(left, right) => {
            visit_applications(left, visitor);
            visit_applications(right, visitor);
        }
        TermKind::Injection { term, .. } => visit_applications(term, visitor),
        TermKind::Map { entries, rest, .. } => {
            for (key, value) in entries {
                visit_applications(key, visitor);
                visit_applications(value, visitor);
            }
            if let Some(rest) = rest {
                visit_applications(rest, visitor);
            }
        }
        TermKind::List { heads, rest, .. } => {
            for head in heads {
                visit_applications(head, visitor);
            }
            if let Some((middle, tails)) = rest {
                visit_applications(middle, visitor);
                for tail in tails {
                    visit_applications(tail, visitor);
                }
            }
        }
        TermKind::Set { elements, rest, .. } => {
            for element in elements {
                visit_applications(element, visitor);
            }
            if let Some(rest) = rest {
                visit_applications(rest, visitor);
            }
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => {}
    }
}

/// Whether every obligation is `\top`.
fn only_top(obligations: &[Predicate]) -> bool {
    obligations
        .iter()
        .all(|obligation| matches!(obligation, Predicate::True))
}

/// Whether the definedness walk ([`ceil_term`]) owes nothing at the node `term` itself, beyond
/// what its arguments owe: `term` is not an application of a partial function, or it is one
/// whose own obligation `apply_ceil_equation` discharges (an observation-catalog domain that
/// owes nothing, a sort projection on its exact image or a field of a one-constructor sort; an
/// unconditional ceil equation whose condition simplifies to `\top`; or an application of a
/// `value-production` symbol that no equation reduces and no ceil equation decides otherwise;
/// [`BackendDefinition::ground_defined`] lists each). A client naming the
/// first application by which a term is not shown defined reads this;
/// [`BackendDefinition::ground_defined`] is the judgement. It runs in `Proof` mode, as that does.
#[must_use]
pub fn application_owes_nothing(definition: &BackendDefinition, term: &Term) -> bool {
    let TermKind::Application {
        symbol,
        sort_arguments,
        ..
    } = term.kind()
    else {
        return true;
    };
    if !symbol.attributes.owes_definedness_at(sort_arguments) {
        symbol.note_definedness_trusted();
        return true;
    }
    crate::evaluation::with_evaluation(crate::evaluation::EvaluationMode::Proof, || {
        crate::open_point::reading_free(|| {
            crate::instance_normal::with_scan_memo(|| apply_ceil_equation(definition, term))
        })
    })
    .is_some_and(|obligations| only_top(&obligations))
}

/// The definedness walk without the `ceil_free` shortcut at any depth: the reference the
/// shortcut is checked against (`tests::definedness`).
#[cfg(test)]
pub(crate) fn ceil_term_without_attribute(
    definition: &BackendDefinition,
    term: &Term,
) -> Result<Vec<Predicate>, DeferredOutcome> {
    ceil_term_walk(definition, term, AtCeilFree::Descend)
}

/// What [`ceil_term_walk`] does at a subterm whose stored `ceil_free` attribute is true.
#[derive(Clone, Copy, Eq, PartialEq)]
enum AtCeilFree {
    /// Skip it: it has no obligation.
    Skip,
    /// Walk it as any other subterm.
    #[cfg(any(test, debug_assertions))]
    Descend,
}

/// An entry of the work list of [`ceil_term_walk`].
enum Pending<'a> {
    /// A subterm whose obligations come next.
    Term(&'a Term),
    /// Obligations of a node that follow those of its children: the collection obligations of a
    /// map or set, the equality of a conjunction's sides.
    Obligations(Vec<Predicate>),
}

/// The definedness obligations of `term`, computed by one loop over a work list.
///
/// The list is that of every node in pre-order: first the node's own obligations (the ceil of a
/// partial application or the instance of its ceil equation, the ceil of a set variable), then
/// its children's, left to right, then its collection obligations or a conjunction's equality
/// (`and_side`); it is deduplicated once at the end, keeping the first occurrence of each
/// member. A list deduplicated at every node gives
/// the same result, since keeping first occurrences absorbs a deduplication of a part of the list
/// (a member removed inside the part has an earlier copy in it), which
/// `tests::deduplicate_absorbs_a_deduplicated_part` checks.
///
/// The pending subterms and obligations are kept on the heap, so the walk takes the same native
/// stack whatever the height of the term. It runs on instantiated right-hand sides and bound
/// values of any height, including from the simplifier close to its stack red zone
/// (`stop::STACK_RED_ZONE`), which a recursion over the term would overrun.
///
/// With [`AtCeilFree::Skip`] a subterm whose `ceil_free` attribute is true is skipped. Sound
/// because `ceil_free` (term.rs) is true only when the walk finds no obligation in the subterm
/// under every definition (term.rs `ceil_free` states why, from the constructor invariants that
/// `tests/backend/term_order.rs` checks); `tests::definedness` checks it on generated terms.
/// The attribute depends only on the term, never on the
/// definition, so one stored bit serves every definition a process holds. In debug builds
/// [`check_ceil_free`] verifies every skipped subterm, including the items of a collection that
/// the walk passes over through the collection's summaries (`check_passed_over`).
fn ceil_term_walk(
    definition: &BackendDefinition,
    term: &Term,
    at_ceil_free: AtCeilFree,
) -> Result<Vec<Predicate>, DeferredOutcome> {
    crate::stop::in_phase(crate::stop::StopPhase::Definedness, || {
        let mut predicates = Vec::new();
        let mut children = Vec::new();
        let mut seen = FxHashSet::default();
        let mut work = vec![Pending::Term(term)];
        while let Some(pending) = work.pop() {
            let term = match pending {
                Pending::Term(term) => term,
                Pending::Obligations(obligations) => {
                    predicates.extend(obligations);
                    continue;
                }
            };
            if !seen.insert(term.node_address()) {
                continue;
            }
            #[cfg(test)]
            WALKED_TERMS.set(WALKED_TERMS.get() + 1);
            if at_ceil_free == AtCeilFree::Skip && term.ceil_free() {
                #[cfg(debug_assertions)]
                check_ceil_free(definition, term);
                continue;
            }
            let after = ceil_term_node(
                definition,
                term,
                at_ceil_free,
                &mut predicates,
                &mut children,
            )?;
            if !after.is_empty() {
                work.push(Pending::Obligations(after));
            }
            // Reversed, so that the first child is the next entry taken.
            work.extend(children.drain(..).rev().map(Pending::Term));
        }
        deduplicate(&mut predicates);
        Ok(predicates)
    })
}

/// Debug builds: verify the `ceil_free` shortcut on `term`, a subterm [`ceil_term_walk`] skips.
///
/// The walk without the shortcut returns nothing for `term` exactly when no node of `term` has
/// an obligation of its own, since its result is the deduplicated list of all of them. So this
/// asserts that of every node, and once all of them passed marks them
/// (`Term::mark_ceil_free_checked`). A marked node and every node below it passed already, so the
/// check does not walk it again: each node is walked by the check once, and a descent that skips
/// the same subterm at every level (a list a recursive equation consumes) stays linear. A node is
/// not checked again under another definition: the attribute is a function of the term, and its
/// meaning holds for every definition.
///
/// A map whose keys share one header and which has no rest is checked through its entries' tree
/// (`check_map_entries`), a set likewise through its elements' (`check_set_elements`), and a list
/// through its items' trees (`check_list_items`), so that a collection edited since its last
/// check costs the paths the edits copied, not its size.
#[cfg(debug_assertions)]
fn check_ceil_free(definition: &BackendDefinition, term: &Term) {
    if term.ceil_free_checked() {
        return;
    }
    let mut obligations = Vec::new();
    let mut children = Vec::new();
    let mut unchecked = vec![term];
    let mut passed = Vec::new();
    let mut passed_entries = Vec::new();
    let mut passed_elements = Vec::new();
    let mut passed_items = Vec::new();
    while let Some(node) = unchecked.pop() {
        if node.ceil_free_checked() {
            continue;
        }
        if let Some(entries) = check_map_entries(definition, node, &mut unchecked) {
            passed_entries.push(entries);
            passed.push(node);
            continue;
        }
        if let Some(elements) = check_set_elements(definition, node, &mut unchecked) {
            passed_elements.push(elements);
            passed.push(node);
            continue;
        }
        if let Some(items) = check_list_items(node, &mut unchecked) {
            passed_items.extend(items);
            passed.push(node);
            continue;
        }
        // Every child is checked, so every child is pushed.
        let after = ceil_term_node(
            definition,
            node,
            AtCeilFree::Descend,
            &mut obligations,
            &mut children,
        )
        .expect("a ceil_free term holds no impure operand of a short-circuit hook");
        assert!(
            obligations.is_empty() && after.is_empty(),
            "a ceil_free term has definedness obligations: {term:?}"
        );
        unchecked.append(&mut children);
        passed.push(node);
    }
    for entries in passed_entries {
        entries.mark();
    }
    for elements in passed_elements.into_iter().chain(passed_items) {
        elements.mark();
    }
    for node in passed {
        node.mark_ceil_free_checked();
    }
}

/// Debug builds: [`check_ceil_free`] at a map without a rest whose keys share one header (the
/// entries' summary), which a `ceil_free` map is: asserts that the map node has no obligation
/// of its own, pushes its keys and values onto `unchecked`, and returns the tree nodes it read,
/// to be marked once they pass; `None` for any other node, which the walk checks as it is.
///
/// Without a rest, the obligations of the node are the disequalities of its pairs of keys that
/// are not apart. The keys are rigid through free roots alone, all with one header (one
/// apartness skeleton, `term::has_key_header`), so two of them are apart exactly when they
/// differ; ordered, they all differ when each differs from the next. So checking that each key is apart from the next
/// (`elements_are_apart`, the walk's own test of a pair) checks every pair, and the pairs and
/// keys the tree hands over are those of the nodes not checked before
/// (`Items::check_unchecked`): a map edited since its last check costs the copied paths.
#[cfg(debug_assertions)]
fn check_map_entries<'t>(
    definition: &BackendDefinition,
    term: &'t Term,
    unchecked: &mut Vec<&'t Term>,
) -> Option<crate::term::chunked::Unchecked<'t, (Term, Term)>> {
    let TermKind::Map {
        entries,
        rest: None,
        ..
    } = term.kind()
    else {
        return None;
    };
    if !entries.summary().extra.keys_share_one_header() {
        return None;
    }
    Some(entries.check_unchecked(
        |items| unchecked.extend(items.iter().flat_map(|(key, value)| [key, value])),
        |(left, _), (right, _)| {
            assert!(
                elements_are_apart(definition, left, right),
                "a ceil_free map binds keys that are not apart, {left:?} and {right:?}: {term:?}"
            );
        },
    ))
}

/// Debug builds: [`check_ceil_free`] at a set without a rest whose elements share one header,
/// as [`check_map_entries`] at a map, with the elements as the keys: each element apart from the
/// next checks every pair, and the elements and pairs handed over are those of the tree nodes not
/// checked before.
#[cfg(debug_assertions)]
fn check_set_elements<'t>(
    definition: &BackendDefinition,
    term: &'t Term,
    unchecked: &mut Vec<&'t Term>,
) -> Option<crate::term::chunked::Unchecked<'t, Term>> {
    let TermKind::Set {
        elements,
        rest: None,
        ..
    } = term.kind()
    else {
        return None;
    };
    if !elements.summary().extra.keys_share_one_header() {
        return None;
    }
    Some(elements.check_unchecked(
        |items| unchecked.extend(items),
        |left, right| {
            assert!(
                elements_are_apart(definition, left, right),
                "a ceil_free set holds elements that are not apart, {left:?} and {right:?}: \
                 {term:?}"
            );
        },
    ))
}

/// Debug builds: [`check_ceil_free`] at a list, which has no obligation of its own (the walk
/// only collects its items' and middle's, `ceil_term_node`): pushes its middle, and the items of
/// the tree nodes of its heads and tails not checked before, onto `unchecked`, and returns those
/// nodes, to be marked once they pass; `None` for any other node.
///
/// A list puts no condition on adjacent items, so a node this check marks has passed its items
/// only, not the pair condition a set's check adds; that holds because no set is built from a
/// list's tree nodes (`SET.list2set` sorts the items and loads a new tree).
#[cfg(debug_assertions)]
fn check_list_items<'t>(
    term: &'t Term,
    unchecked: &mut Vec<&'t Term>,
) -> Option<[crate::term::chunked::Unchecked<'t, Term>; 2]> {
    let TermKind::List { heads, rest, .. } = term.kind() else {
        return None;
    };
    let mut check = |items: &'t crate::term::Items<Term>| {
        items.check_unchecked(|items| unchecked.extend(items), |_, _| {})
    };
    let heads = check(heads);
    let tails = match rest {
        Some((middle, tails)) => {
            let tails = check(tails);
            unchecked.push(middle);
            tails
        }
        None => crate::term::chunked::Unchecked::none(),
    };
    Some([heads, tails])
}

/// Debug builds: [`check_ceil_free`] of the items of a collection that the walk passes over
/// (`Items::lacking` with `CeilFree`), when it skips `ceil_free` subterms at a collection that is
/// not `ceil_free` itself.
///
/// The walk takes such a collection's items that lack `ceil_free` and passes over the others
/// through the trees' summaries, which count the items lacking it below each node. Each item
/// passed over is asserted `ceil_free`, which checks the summary's count of every subtree the
/// walk skips against its items, and is checked as any other skipped subterm, so the shortcut is
/// verified on the items as on the subterms the walk itself skips. `key` gives the key of an
/// item of a map or set: within each skipped subtree, the pairs of adjacent keys are tested with
/// the walk's own apartness test, and the subtree's nodes are marked checked only when every
/// pair is apart, which is what the mark states to the checks of a map or set without a rest
/// (`check_map_entries`, `check_set_elements`) that may later share the nodes; a list's items
/// (`key` is `None`) have no pair condition, as for `check_list_items`. A marked subtree is not
/// handed over again, so a step that edits a large collection checks the nodes the edit built,
/// and the leaves the walk enters to reach the items lacking `ceil_free`.
#[cfg(debug_assertions)]
fn check_passed_over<T>(
    definition: &BackendDefinition,
    items: &crate::term::Items<T>,
    key: Option<for<'t> fn(&'t T) -> &'t Term>,
) where
    T: crate::term::chunked::Item<Summary = crate::term::items::ItemSummary>
        + crate::term::items::ItemTerms,
{
    // The check's own apartness tests are not the walk's, which tests count.
    #[cfg(test)]
    let walk_apartness_checks = APARTNESS_CHECKS.get();
    #[cfg(test)]
    let mut handed_over = 0;
    items
        .check_passed_over_lacking(
            crate::term::Flag::CeilFree,
            |item| {
                #[cfg(test)]
                {
                    handed_over += 1;
                }
                item.every_term(|term| {
                    assert!(
                        term.ceil_free(),
                        "the walk passes over an item that is not ceil_free: {term:?}"
                    );
                    check_ceil_free(definition, term);
                    true
                });
            },
            |left, right| {
                key.is_none_or(|key| elements_are_apart(definition, key(left), key(right)))
            },
        )
        .mark();
    #[cfg(test)]
    {
        PASSED_OVER_ITEMS.set(PASSED_OVER_ITEMS.get() + handed_over);
        APARTNESS_CHECKS.set(walk_apartness_checks);
    }
}

/// Push the items of a list segment onto `children`: those that are not `ceil_free` when
/// `skip`, all of them otherwise.
fn push_list_items<'a>(
    #[cfg_attr(not(debug_assertions), allow(unused_variables))] definition: &BackendDefinition,
    items: &'a crate::term::Items<Term>,
    skip: bool,
    children: &mut Vec<&'a Term>,
) {
    if skip {
        #[cfg(debug_assertions)]
        check_passed_over(definition, items, None);
        children.extend(items.lacking(crate::term::Flag::CeilFree));
    } else {
        children.extend(items);
    }
}

/// The obligation of a term-level conjunction `and` = `left /\ right` of its own, beside its
/// sides' obligations, which the walk collects: `None` when the sides are equal, `\ceil(and)`
/// when the conjunction holds a set variable, and otherwise the equality of the sides' first
/// conjuncts ([`Term::first_conjunct`]), or `None` when those are equal.
///
/// In matching logic `left /\ right` denotes the elements both sides denote. A term without a
/// set variable denotes at most one element: a variable or a domain value one, an application of
/// a constructor or a function one or none (its arguments' elements, if any, determine it), a
/// collection one or none, and a conjunction of two such terms the element they share, if they
/// share one. For two such terms, `⌈left /\ right⌉` is therefore `⌈left⌉ /\ ⌈right⌉ /\ left =
/// right`, exactly. The first two are the sides' obligations. Under them each side denotes one
/// element, which each of its conjuncts denotes too (a conjunct that denotes at most one element
/// and contains that one denotes exactly it), so `left = right` is there equivalent to the
/// equality of any conjunct of `left` with any conjunct of `right`: this one takes the first
/// conjuncts, which are never conjunctions, and are equal for `t /\ t`. So the obligation is
/// the equality of two terms no deeper than the sides' first conjuncts, and none at all for a
/// chain `a /\ (a /\ ...)` of one conjunct, however long; the walk does O(1) work per
/// conjunction beside that equality's comparison, in a left- or right-nested chain alike.
///
/// A set variable may denote several elements, and the intersection of a term holding one with
/// another term is not an equality, so its definedness is stated as the conjunction's own
/// `\ceil`, which is exact and opaque; `t /\ t` is `t` there too. The obligation is exact in
/// each case together with the sides' obligations, which the walk states with it, so a caller
/// may assume the walk's list (a claim's left-hand side, an initial configuration's
/// definedness) as well as require it.
///
/// So `\and{SortInt{}}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2"))` owes `1 = 2` and denotes
/// nothing. `simplify::without_term_conjunctions` reads a conjunction nested in a term the same
/// way: it replaces it by its first conjunct and states the equality of its sides' first
/// conjuncts. The attribute `ceil_free` of a conjunction requires sides without obligations
/// and equal first conjuncts (term.rs `ceil_free`).
pub(crate) fn and_side(and: &Term, left: &Term, right: &Term) -> Option<Predicate> {
    if left == right {
        return None;
    }
    if holds_set_variable(and) {
        return Some(Predicate::Ceil(and.clone()));
    }
    let (left, right) = (left.first_conjunct(), right.first_conjunct());
    (left != right).then(|| Predicate::Equals(left.clone(), right.clone()))
}

/// Whether `term` holds a set variable: `Variable` orders by kind first and a set variable is
/// the greater kind, so the greatest of the term's stored variables shows it in O(1).
pub(crate) fn holds_set_variable(term: &Term) -> bool {
    term.attributes()
        .variables
        .last()
        .is_some_and(|greatest| greatest.kind == VariableKind::Set)
}

/// One node of the definedness walk: appends the node's own obligations to `before` and its
/// children, left to right, to `children`, and returns the obligations that follow the
/// children's.
///
/// When the walk skips `ceil_free` subterms (`AtCeilFree::Skip`), a collection's children that
/// are `ceil_free` are not appended: they are reached through the trees' summaries
/// (`Items::lacking`), so a large collection with a few items that have obligations costs those
/// items, not all of them. Such a child would be skipped when taken, and has no obligation, so
/// the result is the same. In debug builds `check_passed_over` runs the check of the subterms the
/// walk skips (`check_ceil_free`) on them, reading only the tree nodes not checked before.
/// Likewise a map or set without a rest whose keys share one header and are distinct (the
/// summary's `collision`) has no obligation of its own, as for its `ceil_free` attribute: two
/// distinct keys of one header are apart, so no pair is stated.
fn ceil_term_node<'a>(
    definition: &BackendDefinition,
    term: &'a Term,
    at_ceil_free: AtCeilFree,
    before: &mut Vec<Predicate>,
    children: &mut Vec<&'a Term>,
) -> Result<Vec<Predicate>, DeferredOutcome> {
    let skip = at_ceil_free == AtCeilFree::Skip;
    match term.kind() {
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } => {
            if symbol.attributes.owes_definedness_at(sort_arguments) {
                before.extend(
                    apply_ceil_equation(definition, term)
                        .unwrap_or_else(|| vec![Predicate::Ceil(term.clone())]),
                );
            } else {
                symbol.note_definedness_trusted();
            }
            // Applications are strict in their arguments. Keep this knowledge explicit
            // even when the parent's ceil is opaque to predicate simplification and SMT.
            // An operand of `KEQUAL.ite`, `BOOL.andThen` or `BOOL.orElse` that is never
            // evaluated (`crate::deferred`) states its definedness as deferred atoms of its
            // fold by builtin hooks, whatever its deciding operand: this walk also runs on
            // unsimplified terms (an instantiated `requires`, a claim's left-hand side), where
            // the deciding operand may be a literal.
            let deferred = crate::deferred::deferred_positions(definition, term);
            if deferred.is_empty() {
                children.extend(arguments);
            } else {
                for (position, argument) in arguments.iter().enumerate() {
                    if deferred.contains(&position) {
                        let stated = deferred_operand_obligations(definition, argument)?;
                        // Builtin hooks show the operand undefined without an atom: the strict
                        // application is `\bottom` by an operand a short-circuiting reading
                        // skips (`crate::path_facts::ShortCircuitReading`).
                        if stated.contains(&Predicate::False) {
                            crate::path_facts::note_short_circuit_reading(
                                symbol.attributes.hook.as_deref(),
                                crate::path_facts::ReadingOutcome::Undefined,
                                argument,
                            );
                        }
                        before.extend(stated);
                    } else {
                        children.push(argument);
                    }
                }
            }
            Ok(Vec::new())
        }
        TermKind::And(left, right) => {
            children.extend([left, right]);
            Ok(and_side(term, left, right).into_iter().collect())
        }
        TermKind::Injection { term, .. } => {
            children.push(term);
            Ok(Vec::new())
        }
        TermKind::Map {
            definition: map,
            entries,
            rest,
        } => {
            if skip {
                #[cfg(debug_assertions)]
                check_passed_over(definition, entries, Some(|(key, _)| key));
                children.extend(
                    entries
                        .lacking(crate::term::Flag::CeilFree)
                        .flat_map(|(key, value)| [key, value]),
                );
            } else {
                children.extend(entries.iter().flat_map(|(key, value)| [key, value]));
            }
            children.extend(rest);
            // At a `MAP.Map` sort where K's text does not state the hooks
            // (kk:t207-hook-result-sort (7)) the map's value rests on the reading
            // `hook-carries`: its element symbol's where no F1 sentence is written, and its
            // concatenation's, of distinct keys as of a shared one (`term::element_open_point`).
            // As at a set below, it is stated only where a symbolic decider takes that reading
            // (`repeat_reading_stated`), under which a shared key has no value, as at the
            // library's Map (kk:t36-map-concat); otherwise the map's definedness stays one opaque
            // `\ceil`. At the library's Map and at a cell Map collection's sort K's text states
            // the binding one element and a shared key no value (kk:t405-hook-attribute [ruling]
            // A, [ruling.kore] (5)), so the disequalities below are stated with no reading.
            if let Some(point) = crate::term::element_open_point(term.kind())
                && !repeat_reading_stated(point)
            {
                before.push(Predicate::Ceil(term.clone()));
                return Ok(Vec::new());
            }
            if skip && rest.is_none() && keys_apart(&entries.summary()) {
                return Ok(Vec::new());
            }
            // A rest-free map owes only its key pairs, which a ground one keeps on its node
            // (`pair_cache`).
            if rest.is_none() {
                return pair_cache::pairs(definition, term, entries.len(), || {
                    entries.iter().map(|(key, _)| key).collect::<Vec<_>>()
                })
                .map_err(|AlgebraicPair(application)| {
                    DeferredOutcome::algebraic_pair(&application)
                });
            }
            let keys = entries.iter().map(|(key, _)| key).collect::<Vec<_>>();
            let groups = KeyGroups::new(definition.sort_graph(), &keys);
            let mut after = Vec::new();
            for (position, left) in keys.iter().enumerate() {
                // A pair the backend cannot tell apart or equal under an algebraic law: the
                // map's definedness is not decided, and the work that needs it stops
                // ([`AlgebraicPair`]).
                if let Err(AlgebraicPair(application)) =
                    groups.push_disequalities(definition, position, &mut after)
                {
                    return Err(DeferredOutcome::algebraic_pair(&application));
                }
                if let Some(rest) = rest {
                    after.push(not_in_collection(
                        definition,
                        "MAP.in_keys",
                        KeyedCollection::Map(map.clone()),
                        left,
                        rest,
                    ));
                }
            }
            Ok(after)
        }
        TermKind::List { heads, rest, .. } => {
            push_list_items(definition, heads, skip, children);
            if let Some((middle, tails)) = rest {
                children.push(middle);
                push_list_items(definition, tails, skip, children);
            }
            // At a List cell collection's sort and a text's own `LIST.List` sort whose element
            // is not at `KItem`, K's text does not state the LIST hooks
            // (kk:t207-hook-result-sort (6), (7)): the list's value rests on the reading
            // `hook-carries` (`term::element_open_point`), stated where a symbolic decider takes
            // it, and otherwise its definedness stays one opaque `\ceil`. Under that reading,
            // as at the library's List, a list owes nothing of its own.
            if let Some(point) = crate::term::element_open_point(term.kind())
                && !repeat_reading_stated(point)
            {
                before.push(Predicate::Ceil(term.clone()));
            }
            Ok(Vec::new())
        }
        TermKind::Set {
            definition: set,
            elements,
            rest,
        } => {
            if skip {
                #[cfg(debug_assertions)]
                check_passed_over(definition, elements, Some(|element| element));
                children.extend(elements.lacking(crate::term::Flag::CeilFree));
            } else {
                children.extend(elements);
            }
            children.extend(rest);
            // At a `SET.Set` sort that is neither the library's nor a cell collection's, the
            // element symbol (the sort's `SET.element` counterpart) has a value at an element
            // only where the hook carries to that sort (kk:t207-hook-result-sort (7)), or where
            // the text writes its F1 sentence `∃V. V = elem(K)`
            // (introduction-to-matching-logic.tex:960-964, kk:t397 reason (2)): otherwise it is
            // a declared symbol, and a set holding even one element may have no value. Nor is
            // the concatenation stated there, of distinct elements as of a repeated one (t207
            // (7)). Where either is so (`term::element_open_point`), the set is defined under
            // the reading `hook-carries` of hook-at-declared-sort, stated only where a symbolic
            // decider takes it (`repeat_reading_stated`); otherwise its definedness stays one
            // opaque `\ceil`, which holds in every reading. At the library's sort K's own
            // `SET.element` has a value at every element (kk:t35-set-concat-overlap), and at a
            // cell collection's sort K's text states the element the collection of one instance
            // and the concatenation of collections with no instance in common their union
            // (kk:t405-hook-attribute [ruling] A, [ruling.kore] (2), (5)).
            if let Some(point) = crate::term::element_open_point(term.kind())
                && !repeat_reading_stated(point)
            {
                before.push(Predicate::Ceil(term.clone()));
                return Ok(Vec::new());
            }
            if skip && rest.is_none() && keys_apart(&elements.summary()) {
                return Ok(Vec::new());
            }
            // A rest-free set owes only its element pairs, which a ground one keeps on its node
            // (`pair_cache`).
            let after = if rest.is_none() {
                pair_cache::pairs(definition, term, elements.len(), || {
                    elements.iter().collect::<Vec<_>>()
                })
                .map_err(|AlgebraicPair(application)| {
                    DeferredOutcome::algebraic_pair(&application)
                })?
            } else {
                let keys = elements.iter().collect::<Vec<_>>();
                let groups = KeyGroups::new(definition.sort_graph(), &keys);
                let mut after = Vec::new();
                for (position, left) in keys.iter().enumerate() {
                    // As at a map above ([`AlgebraicPair`]).
                    if let Err(AlgebraicPair(application)) =
                        groups.push_disequalities(definition, position, &mut after)
                    {
                        return Err(DeferredOutcome::algebraic_pair(&application));
                    }
                    if let Some(rest) = rest {
                        after.push(not_in_collection(
                            definition,
                            "SET.in",
                            KeyedCollection::Set(set.clone()),
                            left,
                            rest,
                        ));
                    }
                }
                after
            };
            // The disequalities and absences state that no two of the set's elements, and no
            // element and its rest, denote one element: the set's definedness where the
            // concatenation of sets with an element in common has no value. At the library's
            // Set sort that is K's text (kk:t35-set-concat-overlap). At any other `SET.Set` sort
            // it is the reading `hook-carries` of hook-at-declared-sort (`SetSortKind`), under
            // which such a set is defined at those instances too; it is stated only where a
            // symbolic decider takes that reading (`repeat_reading_stated`), and otherwise the
            // set's own definedness stays one opaque `\ceil`, which holds in every reading, as
            // a partial application's does. Elements shown apart owe nothing more in any reading
            // than the element symbol's value above.
            if !after.is_empty()
                && let Some(point) = set.set_kind.repeat_open_point()
                && !repeat_reading_stated(point)
            {
                before.push(Predicate::Ceil(term.clone()));
                return Ok(Vec::new());
            }
            Ok(after)
        }
        TermKind::DomainValue { .. } => Ok(Vec::new()),
        // KORE element variables range over elements and are therefore defined. Set variables
        // range over arbitrary patterns, so their definedness remains an explicit obligation.
        TermKind::Variable(variable) if variable.kind == VariableKind::Element => Ok(Vec::new()),
        TermKind::Variable(_) => {
            before.push(Predicate::Ceil(term.clone()));
            Ok(Vec::new())
        }
    }
}

/// Whether the definedness walk states the reading `hook-carries` of `point`
/// (hook-at-declared-sort) at a set of a sort where a repeated element is that point: the
/// disequalities of its elements and their absence from its rest, under which a set whose
/// elements denote one element has no value. A symbolic decider computed from the reading
/// ([`crate::open_point::decides_symbolically`]): a default-mode scope takes it and records it;
/// strict work and work that takes no reading take none.
///
/// Under `rest` the set's value at such an instance is "an element of the declared sort the
/// interpretation chooses, or nothing" (kk:t207-hook-result-sort): its definedness is whatever
/// the interpretation gives, so the set's own `\ceil` left opaque, which states only what holds
/// under every interpretation, is `rest`'s answer. The reading is taken and recorded, as
/// default mode records a `rest`; the walk states nothing more. Under `dedup` the set is
/// defined there, the union of its elements, which the walk does not state.
pub(crate) fn repeat_reading_stated(point: crate::open_point::OpenPoint) -> bool {
    let reading = crate::open_point::chosen_reading(point, false);
    if reading == Some(crate::open_point::HOOK_CARRIES) {
        crate::open_point::decides_symbolically(point, &[reading])
    } else if reading == Some(crate::open_point::REST) {
        crate::open_point::decides_symbolically(point, &[reading]);
        false
    } else {
        crate::open_point::holds_in_every_reading();
        false
    }
}

/// Whether a value claim on a set holding an element at a sort whose element symbol has a
/// value only under the reading `hook-carries` of hook-at-declared-sort
/// (`term::SetSortKind::element_open_point`) may be taken: asked exactly as the walk above asks
/// it at such a set ([`repeat_reading_stated`]), so the claim and the walk agree in every scope.
/// A default-mode scope takes the reading and records it; strict work and work that takes no
/// reading withhold the claim (`term::TermAttributes::value_claimed`).
pub(crate) fn element_value_stated() -> bool {
    repeat_reading_stated(crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT)
}

/// Whether work whose answer rests on the claim that a term holding a set whose value rests on
/// the reading `hook-carries` of hook-at-declared-sort denotes a value apart from another
/// constructor-like term's (`term::TermAttributes::constructor_claimed`) takes that reading, as
/// a step that depends on the point asks it: a match refuted only by that claim
/// (`matching`'s `element_clash`). Under `hook-carries` the claim holds; under another reading
/// two such terms may denote one value, so the answer differs between the readings. Asked only
/// where the choice gives `hook-carries`, as [`ask_element_value_at_step`] asks it: a
/// default-mode scope takes and records it; a strict run's scope stops at the point; work that
/// takes no reading withholds it. Under any other choice the claim is withheld and the caller
/// keeps its answer undecided, which holds in every reading.
pub(crate) fn element_value_at_step() -> bool {
    let point = crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT;
    let reading = crate::open_point::chosen_reading(point, false);
    reading == Some(crate::open_point::HOOK_CARRIES)
        && crate::open_point::answer_readings(point, &[reading]) == crate::open_point::Answer::Read
}

/// Ask, as a step that depends on it asks, the reading `hook-carries` of hook-at-declared-sort
/// at a rewrite attempt whose `conditions` stay undecided while one of them is the `\ceil` of a
/// term holding a set whose value rests on that reading (`TermAttributes::value_claimed`): the
/// opaque atom [`element_value_stated`] left where it withheld the reading. The atom holds
/// exactly under that reading, so whether the rule applies there may differ between the
/// parameter's readings: the step depends on the point. A strict run's scope stops at it (the
/// attempt reads the stop, `crate::open_point::stopped_since`, and names the point and the
/// rule); a default-mode scope takes the reading the walk took there already; work that takes
/// no reading withholds and keeps the undecided outcome. Asked only where the choice gives
/// `hook-carries`, the one reading under which the walk states the set's definedness
/// ([`repeat_reading_stated`]): under `rest` the opaque atom is that reading's own answer.
///
/// An atom the conditions the step carries already imply adds no condition, so the step does
/// not depend on the point there and asks nothing ([`element_value_implied`]): `subject` is the
/// configuration the step rewrites and `carried` its constraints.
pub(crate) fn ask_element_value_at_step(
    conditions: &[Predicate],
    subject: &Term,
    carried: &[Predicate],
) {
    fn withheld(predicate: &Predicate, subject: &Term, carried: &[Predicate]) -> bool {
        match predicate {
            Predicate::Ceil(term) | Predicate::Defined(term) => {
                term.attributes().rests_on_element_value_reading()
                    && !element_value_implied(term, subject, carried)
            }
            Predicate::And(conjuncts) => conjuncts
                .iter()
                .any(|conjunct| withheld(conjunct, subject, carried)),
            _ => false,
        }
    }
    let point = crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT;
    let reading = crate::open_point::chosen_reading(point, false);
    if reading == Some(crate::open_point::HOOK_CARRIES)
        && conditions
            .iter()
            .any(|condition| withheld(condition, subject, carried))
    {
        crate::open_point::answer_readings(point, &[reading]);
    }
}

/// Whether the definedness of `term`, a term holding a set whose value rests on the reading
/// `hook-carries` of hook-at-declared-sort (`TermAttributes::rests_on_element_value_reading`),
/// is implied by what a step from `subject` with constraints `carried` already carries: `term`
/// is a subterm of `subject` or of a term whose `\ceil` (or definedness) `carried` states as a
/// conjunct of its own, reached along argument positions of symbol applications only. A symbol
/// application denotes an element only where each of its arguments does (KORE's `\ceil` of a
/// symbol application: an application with a `\bottom` argument is `\bottom`), so the
/// definedness of an application implies its arguments'. An injection and a collection (its
/// items, units and concatenations) are such applications. The walk does not descend through a
/// term `\and` (a8 Q69, 2026-12-04), and a `\ceil` carried under a predicate `\or`, `\not` or
/// `\implies` is no carried condition: `\or(\ceil(t), P)` holds where `P` does and `t` has no
/// value. `Term` has no binder (`\exists`, `\mu`, `\nu`), so no subterm sits under one and no
/// variable of it is captured. The subject's own definedness is carried by
/// the step whatever is known of it: assumed, or every part of the step restricted to the
/// instances where its obligations hold (`rewrite::SubjectDefinedness`), which a run's start
/// names by `UndefinedInitialInstances` and a later state holds among its constraints. A step
/// that only moves such a set through a variable states its definedness of a subterm of the
/// subject, so its right-hand side is defined exactly where its subject is, and the atom is
/// that carried condition again: in every reading it adds nothing. The walk is [`ceil_implied`]'s,
/// which holds of every term, not only of one resting on that reading.
pub(crate) fn element_value_implied(term: &Term, subject: &Term, carried: &[Predicate]) -> bool {
    ceil_implied(term, subject, carried)
}

/// Whether the definedness of `term` is implied by what a step from `subject` with constraints
/// `carried` already carries, for any `term`: `term` is `subject`, or a term whose `\ceil` (or
/// definedness) a conjunct of `carried` states, or reached from one of them along argument
/// positions of symbol applications only (a8 Q69, 2026-12-04, part 2). KORE's `\ceil` of a symbol
/// application is `\bottom` where an argument is `\bottom` (a symbol applied to `\bottom` is
/// `\bottom`), so `\ceil(f(.., t, ..))` implies `\ceil(t)`; an injection and a collection (its
/// items, units and concatenations) are such applications. Nothing else propagates: not a term
/// `\and` (`\ceil(\and(t, u))` is the existence of a common value, not of each side's), and not a
/// `\ceil` under a predicate `\or`, `\not`, `\implies`, `\iff`, `\exists` or `\forall`, which is
/// no carried condition (`\or(\ceil(t), P)` holds where `P` does and `t` has no value; under
/// `\exists x` the carried condition is about some value of `x`, so no subterm holding `x` is
/// implied for the free `x` of `term`). A conjunct `\and` of `carried` is read conjunct by
/// conjunct. `Term` has no binder (`\exists`, `\mu`, `\nu`), so no subterm sits under one and no
/// variable of it is captured on the path. A ceil-free subterm holds no term whose definedness is
/// open, so the walk skips it, except one holding a set whose value rests on the reading
/// `hook-carries` (`TermAttributes::rests_on_element_value_reading`), whose definedness is that
/// reading's.
pub(crate) fn ceil_implied(term: &Term, subject: &Term, carried: &[Predicate]) -> bool {
    fn holds(within: &Term, term: &Term) -> bool {
        within == term
            || (!matches!(within.kind(), TermKind::And(..))
                && (!within.ceil_free()
                    || within.attributes().rests_on_element_value_reading())
                && crate::term::immediate_children(within.kind())
                    .into_iter()
                    .any(|child| holds(child, term)))
    }
    fn stated(predicate: &Predicate, term: &Term) -> bool {
        match predicate {
            Predicate::Ceil(defined) | Predicate::Defined(defined) => holds(defined, term),
            Predicate::And(conjuncts) => conjuncts.iter().any(|conjunct| stated(conjunct, term)),
            _ => false,
        }
    }
    holds(subject, term) || carried.iter().any(|predicate| stated(predicate, term))
}

/// `conditions` without the `\ceil` (or definedness) atoms a step from `subject` with constraints
/// `carried` already carries ([`ceil_implied`]): each such atom holds on every instance the step
/// rewrites, so stating it again adds no condition and would leave an undecided atom to the
/// solver, which cannot read an opaque `\ceil`.
pub(crate) fn without_implied_ceils(
    conditions: Vec<Predicate>,
    subjects: &[&Term],
    carried: &[Predicate],
) -> Vec<Predicate> {
    // A subject's own open definedness is known to be carried by the step only where it is a
    // set resting on a withheld `hook-carries` (a8 Q62: assumed, or named by the start's
    // restriction and held by a later state's constraints). A step taken with nothing decided of
    // its subject (`rewrite::SubjectDefinedness::NOTHING_DECIDED`) carries no other open `\ceil`
    // of it, so any other atom is dropped only where `carried` implies it.
    conditions
        .into_iter()
        .filter(|condition| match condition {
            Predicate::Ceil(term) | Predicate::Defined(term) => {
                let by_subject = term.attributes().rests_on_element_value_reading()
                    && subjects
                        .iter()
                        .any(|subject| ceil_implied(term, subject, &[]));
                !(by_subject || ceil_implied_by_carried(term, carried))
            }
            _ => true,
        })
        .collect()
}

/// Whether a conjunct of `carried` states the definedness of `term` ([`ceil_implied`] without a
/// subject).
pub(crate) fn ceil_implied_by_carried(term: &Term, carried: &[Predicate]) -> bool {
    carried.iter().any(|predicate| match predicate {
        Predicate::Ceil(defined) | Predicate::Defined(defined) => ceil_implied(term, defined, &[]),
        Predicate::And(conjuncts) => ceil_implied_by_carried(term, conjuncts),
        _ => false,
    })
}

/// A collection's own canonical obligations, without walking its strict operands again.
/// Callers retain the operand domains separately and bound the footprint before this call.
#[cfg(any(feature = "z3", test))]
pub(crate) fn collection_head_domain(
    definition: &BackendDefinition,
    term: &Term,
) -> Result<Vec<Predicate>, DeferredOutcome> {
    debug_assert!(matches!(
        term.kind(),
        TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. }
    ));
    let mut before = Vec::new();
    let after = ceil_term_node(
        definition,
        term,
        AtCeilFree::Skip,
        &mut before,
        &mut Vec::new(),
    )?;
    before.extend(after);
    Ok(before)
}

/// The definedness of `operand`, a short-circuit operand that is not evaluated: `\bottom`
/// when builtin hooks show it undefined, otherwise the deferred atoms of its fold.
///
/// An operand whose definedness depends on an impure application is the [`DeferredOutcome`].
fn deferred_operand_obligations(
    definition: &BackendDefinition,
    operand: &Term,
) -> Result<Vec<Predicate>, DeferredOutcome> {
    use crate::deferred::{Folded, deferred_obligations, fold_hooks_or_keep};
    match fold_hooks_or_keep(definition, operand, true) {
        Folded::Bottom(_) => Ok(vec![Predicate::False]),
        Folded::Term(folded) => deferred_obligations(definition, &folded),
    }
}

/// Whether the keys (elements) a summary covers share one header and repeat none, so that every
/// two of them are apart. Keys holding a domain value whose separation rests on a reading
/// (`head::ReadingPair`: a hookless literal, a Float zero token) are apart only under it,
/// which the pairwise walk reads ([`elements_are_apart`]), so the summary does not decide them.
fn keys_apart<I: crate::term::chunked::Item<Summary = crate::term::items::ItemSummary>>(
    summary: &crate::term::chunked::NodeSummary<I>,
) -> bool {
    summary.extra.keys_share_one_header()
        && !summary.collision
        && !summary.extra.holds_reading_pair_key()
}

/// Fewest keys of one map or set for which [`KeyGroups`] computes skeletons: below it the keys
/// make at most three pairs, which the pairwise checks decide in no more work than the walks.
const GROUPED_KEYS: usize = 4;

/// The keys (or elements) of one map (or set) grouped by apartness skeleton, which decides most
/// of the pairs whose disequality the definedness walk states.
///
/// R-def: the walk states `\not(k_i = k_j)` for every pair `i < j` that [`elements_are_apart`]
/// does not separate. Two rigid keys with one skeleton are apart exactly when they differ
/// (`term::rigid_apart_skeleton_hash`), and then
/// `elements_are_apart` holds through its first disjunct, so such a pair needs no call. Only the
/// pairs with a key in another group or a key that is not rigid, and the pairs of equal keys,
/// are decided by `elements_are_apart`, in increasing `j`: the list is the one the walk states
/// pair by pair.
///
/// Keys holding a hookless literal (`crate::hookless`) form groups of their own, *reading
/// groups*: rigid keys of one skeleton, each holding one, none holding a Float value whose
/// identity rests on a reading, and none holding an application of a ruled overload family.
/// Two different keys of such a group differ at the texts of two domain values of one sort at
/// one position (`term::rigid_apart_skeleton_hash`): either a sort whose values are separated
/// by their texts in every reading, and then the search of `Term::apart_with` finds that pair
/// apart and asks nothing, or a hookless sort, and then the search finds no pair apart without
/// a reading, meets that pair (`head::ReadingPair::HooklessTexts`) and asks the one reading
/// `distinct-elements` of `hookless-token-literal` (sentence (a): two literals of different
/// texts share no element), which separates the keys where the work takes it. The search asks
/// no other point on its way: every node pair above the differing one is two applications of
/// one free symbol, outside every ruled overload family, or two injections of one source and
/// target, and the domain-value pairs it passes are decided by their texts. So the pair is apart
/// wherever the work takes `distinct-elements`, and its whole work is at most one more answer of
/// that same question, which adds nothing to what the work recorded once it took it.
///
/// A reading group's pairs are therefore decided by `elements_are_apart`'s own steps, in the
/// walk's order, until one of them takes the reading (`hookless_read`); from then on no pair of
/// different keys of a reading group is asked again, which states the same disequalities and
/// records the same readings, in the same first-observed order, as asking every pair. Until a
/// pair takes it, nothing changes: a strict run stops at the first pair that asks, exactly as
/// before, and work that takes no reading withholds at every pair, as before, since the
/// shortcut starts only from a reading taken.
///
/// Before the skeletons, the keys are split into text-separated keys ([`text_separated_keys`])
/// and the others. No pair of two different text-separated keys is asked: `elements_are_apart`
/// separates it reading nothing, in every scope. So a text-separated key is asked only against
/// the later keys equal to it and the later other keys (but those of its own group it differs
/// from), in increasing order, and where every key is text-separated no skeleton is computed: a
/// collection of such keys takes one pass and a pair per repeated key, whatever its skeletons.
struct KeyGroups<'a, 't> {
    keys: &'a [&'t Term],
    /// The group of each key; `None` for a key that is not rigid, or for every key of a
    /// collection with fewer than [`GROUPED_KEYS`] keys.
    group: Vec<Option<usize>>,
    /// The indices of each group's keys, increasing.
    members: Vec<Vec<usize>>,
    /// Whether each group is a reading group: its keys hold a hookless literal.
    reading: Vec<bool>,
    /// The indices of the keys without a group, increasing.
    loose: Vec<usize>,
    /// The next key equal to each grouped key, which has its group.
    next_equal: Vec<Option<usize>>,
    /// Whether a pair of this walk took the reading `distinct-elements` of
    /// `hookless-token-literal` at the pair's own search (`ReadingPair::separates` answered
    /// [`crate::open_point::Answer::Read`]): every pair of different keys of a reading group is
    /// apart from then on, and is not asked again.
    hookless_read: std::cell::Cell<bool>,
    /// Per key, once asked: the first application of an unhooked symbol with an algebraic fact
    /// it holds, if any ([`Self::algebraic`]).
    algebraic: Vec<std::cell::OnceCell<Option<Term>>>,
    /// Whether each key is a *text-separated* key ([`text_separated_keys`]): two different such
    /// keys are apart, reading nothing, so no pair of them is asked.
    separated: Vec<bool>,
    /// The indices of the keys that are not text-separated, increasing.
    unseparated: Vec<usize>,
    /// The next key equal to each text-separated key, which is text-separated too.
    next_equal_separated: Vec<Option<usize>>,
}

/// Which of a collection's keys (elements) are *text-separated*: keys of which any two that
/// differ are apart in the search of [`elements_are_apart_read`], which then asks no point and
/// records no reading, so that the walk need not ask that pair. Two equal keys are not apart
/// (the search's first test) and are still asked, as is every pair with a key outside the class.
///
/// A key is admitted, in order, where it holds no domain value whose separation rests on a
/// reading (`Term::holds_reading_pair_value`), it is of the sort of the keys admitted before it,
/// every node of it is well sorted (below), and it keeps three facts of the admitted keys:
///
/// 1. Every node of every admitted key is a domain value, an injection, or an application of a
///    symbol whose clash with another such symbol of its sort and whose decomposition separate
///    in every reading of kk:t396-ctor-attribute-alone and ask no other row
///    (`head::separates_by_text_in_every_reading`: a free constructor carrying
///    `constructor{}()` that no sentence equates, without `unit{}()`, of no overload family), and
///    no sort holds both a domain value and a built node (an application's result sort, an
///    injection's target), as the keys' joined `items::TextSeparation` states.
/// 2. Every application is of a symbol with no sort variable, no sort argument and no algebraic
///    fact, and each of its arguments, and each injection's operand, has the sort the symbol
///    (the injection's source) gives it; so two nodes at one position below the same
///    applications (injections) are of one sort.
/// 3. Every two injections into one target from different sources are separated by the sort
///    graph: no cell collection between them, neither source below the other and no common
///    subsort (`matching::match_injection_equality` answers `Distinct`).
///
/// Two different admitted keys are then apart, by induction on the pairs the search meets from
/// the roots, each pair two terms of one sort: two different domain values of one sort differ
/// in their text and hold no reading pair (`head::Apart::of_domain_values`); a domain value and
/// a built node of one sort do not occur (1); two applications of different symbols clash on a
/// written axiom or on every reading's no confusion (`ConstructorGround::of_clash`: no ground
/// that asks), two of one symbol are apart through an argument pair that differs, lifted with
/// the ground of the symbol's injectivity (`ConstructorGround::of_decomposition`, again
/// `WrittenAxiom` or `ReadingFree`) and through `term::lifts_apart_argument`, which asks nothing
/// of a free constructor outside every overload family; an application and an injection are
/// apart by the leaf `head::ApartLeaf::Injection`, which reads nothing (kk:t401-inj-ctor-distinct
/// and kk:t399, settled); two injections of one source and target are apart through their
/// operands, and two of different sources by the sort graph (3). A pair of equal subterms is
/// undecided at once and asks nothing, so the search asks nothing on its way either, and its
/// answer is `true` in every scope: strict, default, or none.
fn text_separated_keys(sorts: &SortGraph, keys: &[&Term]) -> Vec<bool> {
    use crate::term::items::TextSeparation;
    /// Whether every node of `key` is well sorted as (2) asks, with the injections' (target,
    /// source) pairs added to `injections` once each.
    fn well_sorted<'t>(
        key: &'t Term,
        pending: &mut Vec<&'t Term>,
        injections: &mut Vec<(Sort, Sort)>,
    ) -> bool {
        pending.clear();
        pending.push(key);
        while let Some(node) = pending.pop() {
            match node.kind() {
                TermKind::DomainValue { .. } => {}
                TermKind::Injection {
                    source,
                    target,
                    term,
                } => {
                    if term.sort() != *source {
                        return false;
                    }
                    if !injections.contains(&(*target, *source)) {
                        injections.push((*target, *source));
                    }
                    pending.push(term);
                }
                TermKind::Application {
                    symbol,
                    sort_arguments,
                    arguments,
                } => {
                    if !symbol.sort_variables.is_empty()
                        || !sort_arguments.is_empty()
                        || !symbol.attributes.algebraic_axioms().is_empty()
                        || symbol.argument_sorts.len() != arguments.len()
                        || arguments
                            .iter()
                            .zip(&symbol.argument_sorts)
                            .any(|(argument, sort)| argument.sort() != *sort)
                    {
                        return false;
                    }
                    pending.extend(arguments.iter());
                }
                TermKind::Variable(_)
                | TermKind::And(..)
                | TermKind::Map { .. }
                | TermKind::List { .. }
                | TermKind::Set { .. } => return false,
            }
        }
        true
    }
    // Not where the text declares several `sortInjection{}()` symbols: which of them
    // kk:t401-inj-ctor-distinct's convention is about is unstated
    // (kk:t841-several-sort-injections [ruling] (4)).
    let sources_apart = |left: &Sort, right: &Sort| {
        !sorts.several_sort_injections()
            && !sorts.meets_cell_collection(left, right)
            && matches!(
                sorts.order(left, right),
                crate::matching::SortOrder::Incomparable
            )
            && sorts.known_overlap(left, right) == Some(false)
    };
    let mut separated = vec![false; keys.len()];
    let mut joined = TextSeparation::NONE;
    let mut sort = None;
    let mut admitted = Vec::<(Sort, Sort)>::new();
    let (mut pending, mut injections) = (Vec::new(), Vec::new());
    for (index, key) in keys.iter().enumerate() {
        if key.holds_reading_pair_value() {
            continue;
        }
        let with_key = joined.with(TextSeparation::of(key));
        if !with_key.separates() || sort.is_some_and(|sort| sort != key.sort()) {
            continue;
        }
        injections.clear();
        if !well_sorted(key, &mut pending, &mut injections) {
            continue;
        }
        let injections_apart = injections.iter().all(|(target, source)| {
            admitted
                .iter()
                .chain(injections.iter())
                .all(|(other_target, other_source)| {
                    other_target != target
                        || other_source == source
                        || sources_apart(source, other_source)
                })
        });
        if !injections_apart {
            continue;
        }
        joined = with_key;
        sort = Some(key.sort());
        for injection in &injections {
            if !admitted.contains(injection) {
                admitted.push(*injection);
            }
        }
        separated[index] = true;
    }
    separated
}

/// A pair of a collection's keys (elements) that no step shows apart, one of which applies an
/// unhooked symbol with an algebraic fact (`assoc`, `comm`, `idem` or `unit`,
/// [`crate::term::SymbolAttributes::algebraic_axioms`]).
///
/// The backend decides equality at such a symbol by syntactic identity alone, so it does not
/// know whether the two keys denote one element: under the law (`SetItem(1 & 2) SetItem(2 & 1)`
/// with `&` comm) they do, and then the concatenation, of overlapping sets or of maps sharing a
/// key, has no value (kk:t35-set-concat-overlap, kk:t36-map-concat). Stating the pair's
/// disequality would condition the run on `\not(1 & 2 = 2 & 1)`, which holds in no model of the
/// law, and the answer under it would report a value the collection never has (KCore c5162).
/// Nor is the collection's definedness left one opaque `\ceil` the run is answered under: the
/// hooks read a collection's keys as distinct (`MAP.size` counts them), so a final under that
/// `\ceil` states the same value, under a condition that holds in no model of the law either.
/// The walk gives the step's [`DeferredOutcome`] instead (`DeferredOutcome::algebraic_pair`):
/// the definedness is neither stated nor conditioned on, and the work that needs it stops
/// (ACNOMODEL-2). A pair over symbols with no algebraic fact keeps its disequality.
///
/// The application held is the first application of such a symbol in either key.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct AlgebraicPair(pub(crate) Term);

/// The first application, at any depth, of a symbol with no hook that carries an algebraic fact
/// ([`crate::term::SymbolAttributes::algebraic_axioms`] not empty) in `term`: an application
/// whose identity with another rests on a law the backend reads by syntactic identity alone
/// ([`AlgebraicPair`]).
fn unhooked_algebraic_application(term: &Term) -> Option<Term> {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        match term.kind() {
            TermKind::Application {
                symbol, arguments, ..
            } => {
                if symbol.attributes.hook.is_none()
                    && !symbol.attributes.algebraic_axioms().is_empty()
                {
                    return Some(term.clone());
                }
                pending.extend(arguments.iter().rev());
            }
            TermKind::And(left, right) => pending.extend([right, left]),
            TermKind::Injection { term, .. } => pending.push(term),
            TermKind::Map { entries, rest, .. } => {
                pending.extend(rest);
                pending.extend(entries.iter().flat_map(|(key, value)| [key, value]));
            }
            TermKind::List { heads, rest, .. } => {
                if let Some((middle, tails)) = rest {
                    pending.extend(tails.iter());
                    pending.push(middle);
                }
                pending.extend(heads.iter());
            }
            TermKind::Set { elements, rest, .. } => {
                pending.extend(rest);
                pending.extend(elements.iter());
            }
            TermKind::DomainValue { .. } | TermKind::Variable(_) => {}
        }
    }
    None
}

impl<'a, 't> KeyGroups<'a, 't> {
    fn new(sorts: &SortGraph, keys: &'a [&'t Term]) -> Self {
        let mut groups = Self {
            keys,
            group: vec![None; keys.len()],
            members: Vec::new(),
            reading: Vec::new(),
            loose: Vec::new(),
            next_equal: vec![None; keys.len()],
            hookless_read: std::cell::Cell::new(false),
            algebraic: vec![std::cell::OnceCell::new(); keys.len()],
            separated: vec![false; keys.len()],
            unseparated: Vec::new(),
            next_equal_separated: vec![None; keys.len()],
        };
        if keys.len() < GROUPED_KEYS {
            groups.loose = (0..keys.len()).collect();
            groups.unseparated = (0..keys.len()).collect();
            return groups;
        }
        groups.separated = text_separated_keys(sorts, keys);
        let mut last_separated = FxHashMap::<&Term, usize>::default();
        for (index, key) in keys.iter().enumerate() {
            if !groups.separated[index] {
                groups.unseparated.push(index);
            } else if let Some(previous) = last_separated.insert(key, index) {
                groups.next_equal_separated[previous] = Some(index);
            }
        }
        // Where every key is text-separated, no pair is asked through a group: the skeletons are
        // not computed.
        if groups.unseparated.is_empty() {
            return groups;
        }
        let mut pending = Vec::new();
        // The groups of each skeleton hash, by the index of their first key.
        let mut by_hash = FxHashMap::<u64, Vec<usize>>::default();
        let mut last_of_key = FxHashMap::<&Term, usize>::default();
        for (index, key) in keys.iter().enumerate() {
            // Two keys of one skeleton that differ at a Float value whose separation rests on a
            // reading (`head::ReadingPair`) are apart only under it: such a key is decided
            // pairwise ([`elements_are_apart`]), which reads the point. So is a key holding a
            // hookless literal and an application of a ruled overload family, whose search may
            // ask that family's point beside the literal's.
            let hookless = key.holds_hookless_literal();
            if key.holds_reading_float()
                || (hookless && crate::term::holds_ruled_overload(key).is_some())
            {
                groups.loose.push(index);
                continue;
            }
            let Some(hash) = rigid_apart_skeleton_hash(key, &mut pending) else {
                groups.loose.push(index);
                continue;
            };
            // The mark is read by neither term equality nor hashing: a key equal to an earlier
            // one of the other mark is left loose, so that equal keys share their group.
            if last_of_key.get(key).is_some_and(|&previous| {
                groups.group[previous].is_some_and(|group| groups.reading[group] != hookless)
            }) {
                groups.loose.push(index);
                continue;
            }
            let candidates = by_hash.entry(hash).or_default();
            let group = match candidates.iter().copied().find(|&group| {
                groups.reading[group] == hookless
                    && same_apart_skeleton(keys[groups.members[group][0]], key)
            }) {
                Some(group) => group,
                None => {
                    groups.members.push(Vec::new());
                    groups.reading.push(hookless);
                    candidates.push(groups.members.len() - 1);
                    groups.members.len() - 1
                }
            };
            groups.members[group].push(index);
            groups.group[index] = Some(group);
            // Equal keys have one skeleton, so they share this group.
            if let Some(previous) = last_of_key.insert(key, index) {
                groups.next_equal[previous] = Some(index);
            }
        }
        groups
    }

    /// The first application of an unhooked symbol with an algebraic fact the key at `index`
    /// holds ([`unhooked_algebraic_application`]); computed once per key, and only for a key of
    /// a pair left undecided.
    fn algebraic(&self, index: usize) -> Option<&Term> {
        self.algebraic[index]
            .get_or_init(|| unhooked_algebraic_application(self.keys[index]))
            .as_ref()
    }

    /// Append to `after` the disequality of the key at `position` with every later key that
    /// [`elements_are_apart`] does not separate, in the order of the later keys.
    ///
    /// [`AlgebraicPair`] where such a pair has a key that applies an unhooked symbol with an
    /// algebraic fact: its disequality is withheld, and the caller gives the walk's
    /// [`DeferredOutcome`].
    fn push_disequalities(
        &self,
        definition: &BackendDefinition,
        position: usize,
        after: &mut Vec<Predicate>,
    ) -> Result<(), AlgebraicPair> {
        fn later_than(indices: &[usize], position: usize) -> &[usize] {
            &indices[indices.partition_point(|&index| index <= position)..]
        }
        let left = self.keys[position];
        let later = |indices| later_than(indices, position);
        // A reading group's own keys are left out only once a pair took the reading that
        // separates them; until then they are asked in order, through `reading_group_apart`.
        let reading_group = self.group[position].filter(|&own| self.reading[own]);
        let undecided = match self.group[position] {
            // A text-separated key is apart from every later text-separated key it is not
            // ([`text_separated_keys`]), and from every later key of its own group it is not
            // (a text-separated key is in no reading group): the later keys left are the others
            // of no group of its own, and the equal ones, in increasing order.
            _ if self.separated[position] => {
                let own = self.group[position];
                let mut others = later(&self.unseparated)
                    .iter()
                    .copied()
                    .filter(|&index| own.is_none() || self.group[index] != own)
                    .peekable();
                let mut equal =
                    std::iter::successors(self.next_equal_separated[position], |&index| {
                        self.next_equal_separated[index]
                    })
                    .peekable();
                let mut undecided = Vec::new();
                loop {
                    let next = match (others.peek(), equal.peek()) {
                        (Some(&other), Some(&same)) if same < other => equal.next(),
                        (Some(_), _) => others.next(),
                        (None, _) => equal.next(),
                    };
                    let Some(next) = next else { break };
                    undecided.push(next);
                }
                undecided
            }
            None => (position + 1..self.keys.len()).collect::<Vec<_>>(),
            Some(_) if reading_group.is_some() && !self.hookless_read.get() => {
                (position + 1..self.keys.len()).collect::<Vec<_>>()
            }
            Some(own) => {
                let mut equal = Vec::new();
                let mut next = self.next_equal[position];
                while let Some(index) = next {
                    equal.push(index);
                    next = self.next_equal[index];
                }
                // The later keys of the group that differ from this one need no check. When they
                // are fewer than the later keys that do, scanning every later key and leaving
                // them out costs less than gathering and sorting the other groups' keys, whose
                // cost grows with the number of groups.
                let skipped = later(&self.members[own]).len() - equal.len();
                if 2 * skipped < self.keys.len() - position - 1 {
                    let mut equal = equal.into_iter().peekable();
                    (position + 1..self.keys.len())
                        .filter(|&index| {
                            self.group[index] != Some(own) || equal.next_if_eq(&index).is_some()
                        })
                        .collect()
                } else {
                    let mut undecided = equal;
                    undecided.extend_from_slice(later(&self.loose));
                    for (group, members) in self.members.iter().enumerate() {
                        if group != own {
                            undecided.extend_from_slice(later(members));
                        }
                    }
                    undecided.sort_unstable();
                    undecided
                }
            }
        };
        for index in undecided {
            let right = self.keys[index];
            let apart = if reading_group.is_some_and(|own| self.group[index] == Some(own))
                && left != right
            {
                self.reading_group_apart(definition, left, right)
            } else {
                elements_are_apart_read(definition, left, right)
            };
            // R-def: this list states both elements' definedness obligations, so an apart
            // pair's disequality is implied wherever the list holds.
            if !apart {
                if let Some(application) = self.algebraic(position).or(self.algebraic(index)) {
                    return Err(AlgebraicPair(application.clone()));
                }
                after.push(Predicate::Not(Arc::new(Predicate::Equals(
                    left.clone(),
                    right.clone(),
                ))));
            }
        }
        Ok(())
    }

    /// [`elements_are_apart`] of two different keys of one reading group: `true` without a
    /// question once a pair of this walk took the reading `distinct-elements`
    /// (`hookless_read`, see [`KeyGroups`]); otherwise its own steps, `Term::apart_with` split
    /// into its search and the question it asks after it, so that a reading taken there is
    /// seen.
    fn reading_group_apart(
        &self,
        definition: &BackendDefinition,
        left: &Term,
        right: &Term,
    ) -> bool {
        if self.hookless_read.get() {
            return true;
        }
        #[cfg(test)]
        APARTNESS_CHECKS.set(APARTNESS_CHECKS.get() + 1);
        // `terms_apart`: the search, then the reading of the pair it met where it found no
        // pair apart without one (`Term::apart_with`).
        let apart =
            match terms_apart_reading_free_or_pair(Some(definition.sort_graph()), left, right) {
                // The route's free constructor ground is read as `elements_are_apart_read`
                // reads it: a route only a reading of kk:t396 separates asks it.
                Ok(apart) => ConstructorGround::separates(apart.constructor_ground()),
                Err(pair) => pair.is_some_and(|pair| {
                    let read = pair.separates().is_some();
                    if read && pair == crate::term::head::ReadingPair::HooklessTexts {
                        self.hookless_read.set(true);
                    }
                    read
                }),
            };
        apart || apart_by_matching(definition, left, right).is_some()
    }
}

#[cfg(test)]
thread_local! {
    /// Test builds: the subterms this thread's definedness walks have taken from their work
    /// lists.
    pub(crate) static WALKED_TERMS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(all(test, debug_assertions))]
thread_local! {
    /// Test and debug builds: the items this thread's definedness walks have passed over through
    /// collection summaries and handed to `check_passed_over`.
    pub(crate) static PASSED_OVER_ITEMS: std::cell::Cell<usize> =
        const { std::cell::Cell::new(0) };
}

#[cfg(test)]
thread_local! {
    /// Test builds: the `elements_are_apart` calls this thread has made.
    pub(crate) static APARTNESS_CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The disequalities the definedness walk states for the keys (or elements) `keys` of one map
/// (or set), in order: through [`KeyGroups`] when `grouped`, otherwise by calling
/// [`elements_are_apart`] on every pair, the reference the grouping is checked against
/// (`tests::definedness`). [`AlgebraicPair`] where the walk withholds them: a pair not shown
/// apart has a key that applies an unhooked symbol with an algebraic fact.
#[cfg(test)]
pub(crate) fn collection_disequalities(
    definition: &BackendDefinition,
    keys: &[&Term],
    grouped: bool,
) -> Result<Vec<Predicate>, AlgebraicPair> {
    let mut after = Vec::new();
    if grouped {
        let groups = KeyGroups::new(definition.sort_graph(), keys);
        for position in 0..keys.len() {
            groups.push_disequalities(definition, position, &mut after)?;
        }
    } else {
        for (position, left) in keys.iter().enumerate() {
            for right in &keys[position + 1..] {
                if !elements_are_apart_read(definition, left, right) {
                    if let Some(application) = unhooked_algebraic_application(left)
                        .or_else(|| unhooked_algebraic_application(right))
                    {
                        return Err(AlgebraicPair(application));
                    }
                    after.push(Predicate::Not(Arc::new(Predicate::Equals(
                        (*left).clone(),
                        (*right).clone(),
                    ))));
                }
            }
        }
    }
    Ok(after)
}

/// Apartness (A): no value of one term is a value of the other on any valuation.
/// `Term::apart_with` supplies the fixed-root decision; the optional sort graph separates
/// injections whose source sorts share no value, without requiring a normal-form certificate.
/// Without a sort graph the callback retains only injection facts that need no subsort lookup:
/// two injections from one source compare their operands, and two from different sources are
/// undecided, since one source may be below the other (`match_injection_equality`).
///
/// A pair of hookless literals of different texts decides only where no other pair does, and
/// then only where the work takes kk:t440-hookless-token-dv's reading (`Term::apart_with`).
pub(crate) fn terms_apart(sorts: Option<&SortGraph>, left: &Term, right: &Term) -> Option<Apart> {
    left.apart_with(right, &|left, right| {
        injection_comparison(sorts, left, right)
    })
}

/// Whether [`terms_apart`] separates the two terms in the work's scope, its route's free
/// constructor ground asked where a reading of kk:t396-ctor-attribute-alone gives it
/// ([`ConstructorGround::separates`]): a reader that keeps only the yes or no, and not the
/// route, never takes a separation that rests on `constructor{}()` alone unread, nor one the
/// default `constructors-unless-equated` states nothing of.
pub(crate) fn terms_apart_read(sorts: Option<&SortGraph>, left: &Term, right: &Term) -> bool {
    terms_apart(sorts, left, right)
        .is_some_and(|apart| ConstructorGround::separates(apart.constructor_ground()))
}

/// [`terms_apart`] without a reading: hookless literals decide nothing, and no point is answered
/// (`Term::apart_reading_free`).
pub(crate) fn terms_apart_reading_free(
    sorts: Option<&SortGraph>,
    left: &Term,
    right: &Term,
) -> Option<Apart> {
    left.apart_reading_free(right, &|left, right| {
        injection_comparison(sorts, left, right)
    })
}

/// [`terms_apart_reading_free`], and where it decides nothing, the route of the pair whose
/// reading would separate the terms (`Term::apart_reading_free_or_pair`).
pub(crate) fn terms_apart_reading_free_or_pair(
    sorts: Option<&SortGraph>,
    left: &Term,
    right: &Term,
) -> Result<Apart, Option<crate::term::head::ReadingPair>> {
    left.apart_reading_free_or_pair(right, &|left, right| {
        injection_comparison(sorts, left, right)
    })
}

/// The route of [`terms_apart`] once the caller took the reading `read` separating `pair`, the
/// pair [`terms_apart_reading_free_or_pair`] met (`Term::apart_with_reading_taken`): its free
/// constructor ground carries every decomposition above the pair, which a reader asks
/// ([`ConstructorGround::separates`]) as well as the reading.
pub(crate) fn terms_apart_reading_taken(
    sorts: Option<&SortGraph>,
    left: &Term,
    right: &Term,
    pair: crate::term::head::ReadingPair,
    read: crate::term::head::PairRead,
) -> Option<Apart> {
    left.apart_with_reading_taken(
        right,
        &|left, right| injection_comparison(sorts, left, right),
        pair,
        read,
    )
}

/// Whether `left` and `right`, which [`terms_apart_reading_free_or_pair`] met apart only by the
/// reading of `pair`, are apart in the work's scope: the pair's reading taken
/// ([`crate::term::head::ReadingPair::separates`]), and the route that lifts it to the terms
/// separating at its free constructor ground ([`terms_apart_reading_taken`]). A pair below a
/// free constructor decomposition is apart on no more than that decomposition's ground.
pub(crate) fn reading_pair_apart_read(
    sorts: Option<&SortGraph>,
    left: &Term,
    right: &Term,
    pair: crate::term::head::ReadingPair,
) -> bool {
    pair.separates().is_some_and(|read| {
        terms_apart_reading_taken(sorts, left, right, pair, read)
            .is_some_and(|apart| ConstructorGround::separates(apart.constructor_ground()))
    })
}

fn injection_comparison(
    sorts: Option<&SortGraph>,
    left: &Term,
    right: &Term,
) -> InjectionComparison {
    match match_injection_equality(sorts, left, right) {
        Some(InjectionEquality::Distinct) => InjectionComparison::Distinct,
        Some(InjectionEquality::Direct(left, right) | InjectionEquality::Split(left, right)) => {
            InjectionComparison::Compare(left, right)
        }
        Some(InjectionEquality::Unknown | InjectionEquality::Withheld) | None => {
            InjectionComparison::Undecided
        }
    }
}

/// R-def: whether two collection keys or elements need no disequality when both are defined.
///
/// The keys reach here from any term `ceil_term` walks, including instantiated right-hand sides
/// no simplification has seen, so nothing here assumes they are normal forms.
/// Apartness first separates any terms with disjoint denotations. Rewrite matching
/// additionally compares overloads and widening injections, which occur in generated cells; it
/// treats `anywhere` heads as rigid, so its failure separates two terms only when both are
/// normal forms. It is consulted only for ground terms whose every subterm is certified normal
/// by the `evaluated` bit (a constructor or injection over certified arguments, a domain value,
/// or an `anywhere` application the simplifier cached as a fixed point). Requiring failure in
/// both directions keeps the decision independent of matching orientation.
pub(crate) fn elements_are_apart(
    definition: &BackendDefinition,
    left: &Term,
    right: &Term,
) -> bool {
    elements_apart(definition, left, right).is_some()
}

/// [`elements_are_apart`] for work that states the pair's disequality only where it answers
/// no, and so uses each yes it gets: a pair whose route rests on a free constructor's clash or
/// decomposition that only `constructor{}()` states, no written sentence
/// (`head::ConstructorGround::AttributeOnly`), is apart only where the work takes
/// kk:t396-ctor-attribute-alone's `constructors-unless-equated`
/// (`open_point::rests_on_constructors_unless_equated`: recorded in default mode, a stop in
/// strict mode). Answering no states the disequality, which holds in every reading. A route
/// the default states nothing of (`head::ConstructorGround::DefaultStatesNothing`) is not
/// apart, after the same ask ([`ConstructorGround::separates`]). A route through written
/// no-confusion sentences, free constructors no sentence equates, or no constructor reads
/// nothing.
pub(crate) fn elements_are_apart_read(
    definition: &BackendDefinition,
    left: &Term,
    right: &Term,
) -> bool {
    elements_apart(definition, left, right)
        .is_some_and(|apart| ConstructorGround::separates(apart.constructor_ground()))
}

/// Which of [`elements_are_apart`]'s disjuncts separated two elements.
pub(crate) enum ElementsApart {
    /// The apartness search, with its route ([`Apart::constructor_ground`]).
    Searched(Apart),
    /// Two certified normal forms that fail to match in both directions, with the weaker of
    /// the two failures' constructor grounds ([`match_failure_ground`]).
    Matching(Option<ConstructorGround>),
}

impl ElementsApart {
    /// The weakest ground of the no confusion of free constructors the decision rests on;
    /// `None` where no step rests on it.
    pub(crate) fn constructor_ground(&self) -> Option<ConstructorGround> {
        match self {
            Self::Searched(apart) => apart.constructor_ground(),
            Self::Matching(ground) => *ground,
        }
    }
}

/// [`elements_are_apart`], saying which disjunct decided, for a reader that records what its
/// answer rests on.
pub(crate) fn elements_apart(
    definition: &BackendDefinition,
    left: &Term,
    right: &Term,
) -> Option<ElementsApart> {
    #[cfg(test)]
    APARTNESS_CHECKS.set(APARTNESS_CHECKS.get() + 1);
    if let Some(apart) = terms_apart(Some(definition.sort_graph()), left, right) {
        return Some(ElementsApart::Searched(apart));
    }
    apart_by_matching(definition, left, right).map(ElementsApart::Matching)
}

/// [`elements_are_apart`]'s second disjunct: two certified normal forms that fail to match in
/// both directions, with the weaker of the two failures' grounds ([`match_failure_ground`]),
/// since the decision uses both.
fn apart_by_matching(
    definition: &BackendDefinition,
    left: &Term,
    right: &Term,
) -> Option<Option<ConstructorGround>> {
    if !certified_ground_normal_form(left) || !certified_ground_normal_form(right) {
        return None;
    }
    let failure = |pattern: &Term, subject: &Term| match match_terms_in_definition(
        MatchMode::Rewrite,
        definition,
        pattern,
        subject,
    ) {
        MatchResult::Failed(reason) => Some(match_failure_ground(&reason, left, right)),
        _ => None,
    };
    Some(failure(left, right)?.max(failure(right, left)?))
}

/// The constructor ground of a matching failure between `left` and `right`
/// ([`ConstructorGround`]). The failure names its leaf, not the path the matcher decomposed to
/// reach it; every step of that path is a decomposition of one symbol applied at both sides, so
/// the weakest decomposition ground over the two terms' free constructors bounds it
/// ([`ConstructorGround::of_decompositions_within`]). The leaf adds:
/// - at two roots that differ, their clash's ground ([`ConstructorGround::of_differing_roots`]:
///   none against an injection, the attribute alone against a domain value or a collection);
/// - at two domain values, two sorts or two argument lists of different lengths, nothing;
/// - at a collection's contents (an element not found, unpaired items, a key twice), whose
///   element comparisons the failure does not report, the attribute alone wherever a free
///   constructor's application is in the pair, and nothing the default states where one of
///   them carries `unit{}()` ([`ConstructorGround::of_constructors_within`]): over-asking,
///   never a decision without the reading.
fn match_failure_ground(
    reason: &crate::matching::FailReason,
    left: &Term,
    right: &Term,
) -> Option<ConstructorGround> {
    use crate::matching::FailReason;
    let leaf = match reason {
        FailReason::DifferentSymbols(clash) => {
            ConstructorGround::of_differing_roots(clash.left(), clash.right())
        }
        FailReason::DifferentValues(..)
        | FailReason::DifferentSorts(..)
        | FailReason::ArgumentLengthsDiffer(..) => None,
        FailReason::DifferentContents(_)
        | FailReason::KeyNotFound(_)
        | FailReason::DuplicateKeys(..)
        | FailReason::VariableRecursion(_)
        | FailReason::VariableConflict(..) => ConstructorGround::of_constructors_within(left)
            .max(ConstructorGround::of_constructors_within(right)),
    };
    ConstructorGround::weakest(
        leaf,
        ConstructorGround::of_decompositions_within(left)
            .max(ConstructorGround::of_decompositions_within(right)),
    )
}

thread_local! {
    /// Whether this thread's definedness analysis takes ceil conditions as stated
    /// ([`with_stated_ceil_conditions`]).
    static STATED_CEIL_CONDITIONS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether this thread's definedness analysis takes ceil conditions as stated
/// ([`with_stated_ceil_conditions`]).
pub(crate) fn ceil_conditions_stated() -> bool {
    STATED_CEIL_CONDITIONS.with(std::cell::Cell::get)
}

/// Run `body` with this thread's definedness analysis taking every ceil condition as stated:
/// the instantiated right-hand side of a ceil equation, and the instantiated `requires` that
/// [`value_production_ceil_equations`] decides, are used as they are instead of simplified, so
/// that within `body` the analysis applies no equation of the definition to the terms it reads.
///
/// A stated right-hand side is the same condition as its simplified form (simplifying only
/// refines it, [`simplified_ceil_condition`]), so the analysis states the same definedness; a
/// `requires` that only simplification would decide leaves the opaque `\ceil`, which is weaker
/// and still exact. The solver's domain reading (`smt::functional`) and the admission of finite
/// summaries (`smt::summary`) run in this scope: preparing a query reads the query's terms and the
/// definition's and must not evaluate them, since among them may be an operand a conditional
/// discards (`crate::deferred`), or a guard of a function it calls, whose evaluation need not end.
#[cfg(any(feature = "z3", test))]
pub(crate) fn with_stated_ceil_conditions<R>(body: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            STATED_CEIL_CONDITIONS.with(|stated| stated.set(self.0));
        }
    }
    let _restore = Restore(STATED_CEIL_CONDITIONS.with(|stated| stated.replace(true)));
    body()
}

/// The instantiated right-hand side `predicates` of a ceil equation, simplified; as they are
/// within [`with_stated_ceil_conditions`].
///
/// Simplifying the right-hand side only refines it: the unsimplified predicates are the same
/// condition, so a failure keeps them.
///
/// Not inlined: `ceil_term_node` recurses once per level of the term, and the temporaries of this
/// nested simplification would otherwise be part of every one of those frames.
#[inline(never)]
fn simplified_ceil_condition(
    definition: &BackendDefinition,
    predicates: Vec<Predicate>,
) -> Vec<Predicate> {
    if STATED_CEIL_CONDITIONS.with(std::cell::Cell::get) {
        return predicates;
    }
    match simplify_predicates_with_solver(
        definition,
        &predicates,
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    ) {
        Ok(Ok(simplified)) => simplified,
        Ok(Err(_failure)) => predicates,
        Err(stop) => {
            // The stop interrupted only that refinement. The ceil keeps its condition, the
            // instantiated right-hand side `predicates`, unsimplified, which is sound without the
            // simplified form; a stop of the request or of the solver stays raised, so its
            // owner's next poll mints it again.
            stop.forgo_refinement();
            predicates
        }
    }
}

/// The definedness of the partial application `term` beyond that of its arguments, which
/// `ceil_term_node` adds: the domain the source-checked observation catalog gives it (a sort
/// projection's image test, a map lookup's key membership, a field of a one-constructor sort, a
/// list access's length bound; [`BackendDefinition::ground_defined`] states each and why it
/// holds); otherwise the condition of the first unconditional ceil equation that matches it;
/// otherwise, for an application of a `value-production` symbol that no equation reduces on any
/// instance, what the other ceil equations offered at it leave
/// ([`value_production_ceil_equations`]): nothing when none applies, since that marker makes such
/// an application a value (`BackendDefinition::irreducible_application_is_defined`), the
/// condition of one whose `requires` is decided true, and the opaque `\ceil` when one may apply
/// but its matching, instance or `requires` is undecided. `None` keeps the opaque `\ceil`.
///
/// A ceil equation is an equality of the definition, and `value-production` speaks only of
/// applications no equation reduces: it says such an application is a value, which is its
/// `\ceil` only where no ceil equation states that `\ceil` differently. So the marker answers
/// alone only where every ceil equation offered at the application is shown not to apply (it
/// does not match, or its `requires` is decided false on every instance).
pub(crate) fn apply_ceil_equation(
    definition: &BackendDefinition,
    term: &Term,
) -> Option<Vec<Predicate>> {
    // An application of a symbol whose one value rests on `functional{}()` alone: its
    // definedness is that one value, kk:t397-functional-attribute-alone#functional-axiom, and
    // is asked here, where it is used. Taken, the application owes nothing beyond its arguments
    // and the reading is recorded (default mode); not taken, the other routes answer, or the
    // `\ceil` stays opaque, which holds in every reading (a strict run stops here too).
    if let TermKind::Application { symbol, .. } = term.kind()
        && symbol.attributes.one_value_rests_on_functional_axiom()
        && functional_axiom_asked()
    {
        symbol.note_definedness_trusted();
        return Some(Vec::new());
    }
    if let Some(exists) = crate::observation::selector_domain(definition, term) {
        return Some(if exists {
            Vec::new()
        } else {
            vec![Predicate::False]
        });
    }
    if let Some(domain) = crate::observation::maps::lookup_domain(definition, term) {
        return Some(domain);
    }
    if let Some(domain) = crate::observation::products::field_domain(definition, term) {
        return Some(domain);
    }
    if let Some(domain) = crate::observation::lists::domain(definition, term) {
        return Some(domain);
    }
    if let Some(domain) = power_domain_in_every_reading(definition, term) {
        return Some(domain);
    }
    if let Some(condition) = ceil_theory_condition(definition, term) {
        return Some(condition);
    }
    // A backend hook's domain as its row's entry states it (`builtin::HOST_HOOK_DOMAINS`), where
    // no ceil equation of the definition states it: exactly the arguments where the condition
    // holds have a value, so the condition (simplified, as a ceil equation's is) is the
    // application's definedness beyond its arguments'. A row that states only part of the domain
    // leaves the `\ceil` opaque here; the facts of an equation's instance discharge it where they
    // imply that part (`right_side_left_owing`).
    if let Some(condition) = exact_hook_domain(definition, term) {
        return Some(condition);
    }
    if !definition.irreducible_application_is_defined(term) {
        return None;
    }
    value_production_ceil_equations(definition, term)
}

/// The condition a row of `builtin::HOST_HOOK_DOMAINS` that states the whole domain
/// ([`crate::builtin::TableDomain::Exactly`]) gives `term`, simplified as a ceil equation's
/// condition is and without `\top`: exactly where it holds the application has a value at defined
/// arguments. `None` for every other term. The walk states it as the application's definedness
/// beyond its arguments' ([`apply_ceil_equation`]), and the simplifier reads a known `\ceil` of
/// the application as it (`simplify`'s `with_stated_comparisons`): the row is an equivalence, so
/// the obligation and the known fact are one predicate, in one form.
///
/// A conjunct holding the deferred definedness `Predicate::Defined` of the application (a span
/// of an open point, `builtin::DomainAtom::OutsideOpenSpan`) is given as it is: simplified here,
/// with no path condition, its open span would be met feasible and a default-mode run would take
/// the point's reading for a step that may not rest on it. The predicate simplifier decides it
/// where the condition is read, with the path's facts (`simplify::defined_arm`).
pub(crate) fn exact_hook_domain(
    definition: &BackendDefinition,
    term: &Term,
) -> Option<Vec<Predicate>> {
    let Some(crate::builtin::TableDomain::Exactly(condition)) =
        crate::builtin::host_hook_domain(definition, term)
    else {
        return None;
    };
    let (deferred, stated): (Vec<Predicate>, Vec<Predicate>) = condition
        .into_iter()
        .partition(|predicate| matches!(predicate, Predicate::Or(disjuncts) if disjuncts.iter().any(|disjunct| matches!(disjunct, Predicate::Defined(_)))));
    Some(
        simplified_ceil_condition(definition, stated)
            .into_iter()
            .filter(|predicate| predicate != &Predicate::True)
            .chain(deferred)
            .collect(),
    )
}

/// Whether `obligation`, the opaque `\ceil` of an application whose hook's row states part of its
/// domain ([`crate::builtin::TableDomain::Includes`]), is implied by `known`: the integer readers
/// show the row's condition from it (`confluence::conditions::implied_by_integers`). Where the
/// condition holds the application has a value at defined arguments, and the arguments'
/// definedness is owed separately by the walk, so the `\ceil` adds nothing there.
fn implied_by_hook_domain(
    definition: &BackendDefinition,
    known: &[Predicate],
    obligation: &Predicate,
) -> bool {
    let Predicate::Ceil(term) = obligation else {
        return false;
    };
    let Some(crate::builtin::TableDomain::Includes(condition)) =
        crate::builtin::host_hook_domain(definition, term)
    else {
        return false;
    };
    crate::confluence::conditions::implied_by_integers(
        definition,
        known,
        &Predicate::And(condition.into()),
    )
}

/// Whether the integer readers prove the term simplification `rule`, `L = R requires C` with no
/// `ensures` and no open literal, valid at every instance: `C` implies `L = R`
/// ([`BackendDefinition::simplification_proved`]). Every variable of the rule must be an element
/// variable: the readers read each operand as one integer, which an element variable denotes,
/// and a set variable may denote none or several. Over set variables `X -Int X = 0` is false:
/// `\bottom` where `X` is the empty set, and not `0` where it is two integers. Such a rule is
/// not proved (its instances, each set variable bound to one element, are not read here).
fn integer_identity_proved(definition: &BackendDefinition, rule: &RewriteRule) -> bool {
    let RuleRhs::Term(rhs) = &rule.rhs else {
        return false;
    };
    let elements = |variables: &crate::term::Variables| {
        variables
            .iter()
            .all(|variable| variable.kind == VariableKind::Element)
    };
    if !elements(&rule.lhs.attributes().variables)
        || !elements(&rhs.attributes().variables)
        || rule.requires.iter().any(|required| {
            required
                .free_variables()
                .iter()
                .any(|variable| variable.kind != VariableKind::Element)
        })
    {
        return false;
    }
    if !rule.computed_attributes.open_literals.is_empty()
        || rule
            .ensures
            .iter()
            .any(|ensured| *ensured != Predicate::True)
        || rule.lhs.sort() != rhs.sort()
    {
        return false;
    }
    let known: Vec<Predicate> = rule.requires.iter().cloned().collect();
    crate::confluence::conditions::implied_by_integers(
        definition,
        &known,
        &Predicate::Equals(rule.lhs.clone(), rhs.clone()),
    )
}

/// Whether the predicate simplification `rule` is `{K1 ==K K2 #Equals true} = {K1 #Equals K2}`
/// (either side of each equality in either order) with no `requires`, `K1` and `K2` element
/// variables and `==K` the `KEQUAL.eq` hook at `(SortK, SortK) : Bool`: valid by kk:t32-keq-ite
/// ([`BackendDefinition::simplification_proved`]).
fn k_equality_reflection_proved(
    definition: &BackendDefinition,
    rule: &crate::rule::PredicateRewriteRule,
) -> bool {
    if rule
        .requires
        .iter()
        .any(|required| *required != Predicate::True)
        || !rule.open_literals.is_empty()
    {
        return false;
    }
    let Predicate::Equals(left, right) = &rule.lhs else {
        return false;
    };
    let equality = if crate::deferred::bool_literal(definition, right) == Some(true) {
        left
    } else if crate::deferred::bool_literal(definition, left) == Some(true) {
        right
    } else {
        return false;
    };
    let TermKind::Application {
        symbol, arguments, ..
    } = equality.kind()
    else {
        return false;
    };
    let [first, second] = arguments.as_slice() else {
        return false;
    };
    let element = |term: &Term| matches!(term.kind(), TermKind::Variable(variable) if variable.kind == VariableKind::Element);
    // The hook string alone does not fix the sorts: kk:t32 speaks of `KEQUAL.eq` at
    // `(K, K) : Bool`, so the symbol must be declared at that signature (as `host_hook_row` reads
    // a row's), and a symbol hooked `KEQUAL.eq` at other sorts is not the equality it states.
    let k = Sort::simple("SortK");
    if symbol.attributes.hook.as_deref() != Some("KEQUAL.eq")
        || symbol.argument_sorts.as_slice() != [k, k]
        || !crate::builtin::HostSort::Bool.declares(definition, &symbol.result_sort)
        || !element(first)
        || !element(second)
    {
        return false;
    }
    let stated: Vec<&Predicate> = rule
        .rhs
        .iter()
        .filter(|predicate| **predicate != Predicate::True)
        .collect();
    matches!(
        stated.as_slice(),
        [Predicate::Equals(a, b)] if (a == first && b == second) || (a == second && b == first)
    )
}

/// The row of `builtin::HOST_HOOK_DOMAINS` that decides the ceil equation `rule`,
/// `\ceil(l) = C requires R`, true: `l` is an application of a backend hook at a symbol declared
/// at the row's signature, the row states the hook's whole domain there
/// ([`crate::builtin::TableDomain::Exactly`], its condition `D` over `l`'s arguments), and under
/// `R` and the arguments' definedness `C` holds exactly where `D` does. The row says that at
/// defined arguments `l` has a value exactly where `D` holds, so `\ceil(l)` is `D` with the
/// arguments' `\ceil`s, and the equation states that same predicate: it is true of the hook's
/// values, from the entry the row cites. A condition stronger than `D` (it fails at some
/// argument where `l` has a value) or weaker (it holds at some argument where `l` has none) is
/// false there, and no row decides it; nor does a row that states only part of the domain
/// ([`crate::builtin::TableDomain::Includes`]).
///
/// The two conditions are compared by the integer readers alone, each implied by the other
/// (`confluence::conditions::implied_by_integers`, which asks nothing), as written: never through
/// the predicate simplifier, whose equations may be claims themselves. A conjunct of `C` that is
/// the `\ceil` of an argument of `l` is the arguments' definedness, which the row leaves to its
/// caller, and is stated beside both sides. A conjunct of the claim read at its instances that
/// requires `a andBool b` true, each operand at every depth an integer comparison of element
/// variables and literals, is compared as those comparisons
/// (`confluence::conditions::defined_comparison_conjuncts`): every operand is defined, and on
/// Bool values `andBool` is conjunction as K's text states it (kk:t405-hook-attribute (A), (2);
/// crates/k-rust/builtin/domains.md:1104-1121). A conjunction with an operand that may be
/// undefined is compared whole, and the integer readers decide nothing of it.
///
/// The claim is read at the instances a decision applies it at, never as written over sets: its
/// set variables (kompile writes `@I`) are compared as element variables. As written, `\ceil(@I1
/// /Int @I2) = {@I2 =/=Int 0 #Equals true} ∧ ...` is false at `@I2 = {0, 1}` (the quotient by 1
/// has a value, and `{0, 1} =/=Int 0` is `{false, true}`, not `{true}`), and the integer readers
/// rightly do not show the row's `\not(@I2 = 0)` gives it there. A decision of
/// [`BackendDefinition::equation_gives_a_value`] applies the claim at subterms of the equation it
/// walks, which hold no set variable (only a set variable denotes several elements; the
/// definition's equations and requests admit none in a walked term, `refuse_set_variables`), so
/// each set variable is bound to a term of at most one element. At one element the instance is
/// the claim read at an element variable. At none, `\ceil(l)` is false (application is
/// pointwise), and so is the instance's right side exactly where it states that argument's
/// `\ceil`: so the `\ceil` of each argument that is not an element variable must be a conjunct of
/// `C`, as kompile writes it, or no row decides the claim (an element variable denotes exactly
/// one element, and owes none). An element variable of the claim named as one of its set
/// variables would be conflated with it, and then none does either.
///
/// That each set variable is bound to at most one element is not left to the callers alone: the
/// walk checks each instance where it applies the claim ([`ceil_claim_instance_admitted`]), and
/// an instance binding a set variable to a term that holds a set variable, or to one not known
/// to denote at most one element, is not used. The decision then names the instances the claim
/// held at ([`BackendDefinition::equation_claim_instances`]), never the claim as valid: as written
/// it is false at a two-element set.
fn ceil_equation_row(
    definition: &BackendDefinition,
    rule: &RewriteRule,
) -> Option<&'static crate::builtin::HookDomainRow> {
    let TermKind::Application {
        symbol, arguments, ..
    } = rule.lhs.kind()
    else {
        return None;
    };
    let row = crate::builtin::host_hook_row(definition, symbol)?;
    let Some(crate::builtin::TableDomain::Exactly(domain)) =
        crate::builtin::host_hook_domain(definition, &rule.lhs)
    else {
        return None;
    };
    let RuleRhs::Predicates(stated) = &rule.rhs else {
        return None;
    };
    let defined_arguments: Vec<Predicate> = arguments
        .iter()
        .map(|argument| Predicate::Ceil(argument.clone()))
        .collect();
    let mut atoms = Vec::new();
    for predicate in stated {
        conjuncts(predicate, &mut atoms);
    }
    // At an instance where an argument has no element, the right side is false only through
    // that argument's `\ceil`. An element variable denotes exactly one element at every
    // instance, so no `\ceil` is owed for it (the simplifier states a bound term's definedness
    // beside the instance, `\ceil(\bottom)` being `\bottom`); a set variable read at an element
    // may be bound to a term of none, and so may any other argument through it.
    let one_element = |argument: &Term| matches!(argument.kind(), TermKind::Variable(variable) if variable.kind == VariableKind::Element);
    if !arguments
        .iter()
        .zip(&defined_arguments)
        .all(|(argument, defined)| one_element(argument) || atoms.contains(&defined))
    {
        return None;
    }
    // The claim at its instances: each set variable read at one element.
    let mut variables: Vec<crate::term::Variable> =
        rule.lhs.attributes().variables.iter().cloned().collect();
    for predicate in rule.requires.iter().chain(stated) {
        predicate.visit_terms(&mut |term: &Term| {
            variables.extend(term.attributes().variables.iter().cloned());
        });
    }
    let conflated = variables.iter().any(|set| {
        set.kind == VariableKind::Set
            && variables
                .iter()
                .any(|element| element.kind == VariableKind::Element && element.name == set.name)
    });
    if conflated {
        return None;
    }
    let at_element = |variable: &crate::term::Variable| crate::term::Variable {
        kind: VariableKind::Element,
        ..variable.clone()
    };
    let instance =
        |predicates: &[Predicate]| crate::rule::rename_predicates(predicates, at_element);
    let claimed: Vec<Predicate> = atoms
        .into_iter()
        .filter(|atom| **atom != Predicate::True && !defined_arguments.contains(atom))
        .cloned()
        .collect();
    // Read at its instances, a conjunction of defined comparisons is those comparisons.
    let claimed: Vec<Predicate> = instance(&claimed)
        .into_iter()
        .flat_map(|atom| {
            crate::confluence::conditions::defined_comparison_conjuncts(definition, &atom)
                .unwrap_or_else(|| vec![atom])
        })
        .collect();
    let domain = instance(&domain);
    let known = |side: &[Predicate]| -> Vec<Predicate> {
        instance(
            &rule
                .requires
                .iter()
                .chain(&defined_arguments)
                .cloned()
                .collect::<Vec<_>>(),
        )
        .into_iter()
        .chain(side.iter().cloned())
        .collect()
    };
    let implied = |known: &[Predicate], wanted: &[Predicate]| {
        wanted
            .iter()
            .all(|atom| crate::confluence::conditions::implied_by_integers(definition, known, atom))
    };
    (implied(&known(&domain), &claimed) && implied(&known(&claimed), &domain)).then_some(row)
}

/// What a site that applies the ceil equation `rule` may read of it ([`ceil_claim_gate`]).
#[derive(Clone, Copy, Debug)]
pub(crate) enum CeilClaimGate {
    /// No claim: an axiom of the text (no `simplification`), read as the site reads any ceil
    /// equation.
    Axiom,
    /// k-rust's own ceil equation of `^Int` or `^%Int`: it states an open point's reading, read
    /// where the scope takes it (`builtin::ceil_equation_may_state`), never decided by a row.
    OpenPointReading,
    /// A claim at a hooked head that this row of `builtin::HOST_HOOK_DOMAINS` decides true
    /// ([`ceil_equation_row`]): applying it gives the row's condition, and rests on the row.
    DecidedBy(&'static crate::builtin::HookDomainRow),
    /// A claim at a head no hook carries, `\ceil(f(X1, ..., Xn)) = \top`, that the head's own
    /// equations prove (`claim_validation::validated`): applying it rests on those equations,
    /// axioms of the text, and on what the proof's cover and induction rest on, which the site
    /// that applies it asks in its scope ([`Self::withheld_in_scope`]).
    Validated(claim_validation::Proof),
    /// A claim no existing decider proves: at a hooked head one no row decides, at a head no hook
    /// carries one its equations are not shown to prove ([`ceil_claim_gate`]). No sentence of
    /// the theory, so it is not applied, and the definedness stays what the axioms and the rows
    /// state.
    Withheld,
}

impl CeilClaimGate {
    /// Whether no site applies the equation in any scope. A site that only inspects the ceil
    /// theory asks this; a site that applies the equation asks [`Self::withheld_in_scope`].
    pub(crate) fn withheld(self) -> bool {
        matches!(self, Self::Withheld)
    }

    /// Whether the equation is an axiom of the text and no claim ([`Self::Axiom`]): a sentence
    /// of the theory, true in every model, whose refutation leaves the text no model.
    pub(crate) fn axiom(self) -> bool {
        matches!(self, Self::Axiom)
    }

    /// Whether the site that would apply the equation now leaves it unapplied: where it is
    /// [`Self::withheld`], and where it is [`Self::Validated`] by a proof whose readings the
    /// work's scope does not take, asked here together (`claim_validation::Proof::read`: a
    /// default-mode run records them, a strict run stops once at them, work no run answers
    /// withholds). Asked once per application, where the equation is applied, and nowhere else.
    pub(crate) fn withheld_in_scope(self) -> bool {
        match self {
            Self::Withheld => true,
            Self::Validated(proof) => !proof.read(),
            Self::Axiom | Self::OpenPointReading | Self::DecidedBy(_) => false,
        }
    }
}

/// The one gate every site applying a ceil equation asks of it: the walk's
/// [`ceil_theory_instance`], the simplifier's `apply_ceil_theory`, the deferred evaluation's D2
/// and the map view's reading of its role rows. A ceil equation carrying `simplification` is a
/// claim (kk:t217), never a sentence of the theory: at a hooked head it is applied only where a
/// row of `builtin::HOST_HOOK_DOMAINS` decides the same condition ([`ceil_equation_row`]), from
/// the hook's settled entry the row cites; where none does it is withheld at every site alike,
/// and a site then reads the rows and axioms as it would without it. A ceil axiom without
/// `simplification` is a sentence and passes. The head is the written one: a collection term's
/// is its concatenation symbol where it has a rest or several items, its element symbol at one
/// item, its unit at none.
///
/// A claim at a head no hook carries passes only where a validator proves it (ruling a8 Q49,
/// Q-M1, Q-M3): no row speaks of such a head. The claim states which arguments the head's
/// equations give a value at, a lemma about their models: `\ceil(len(L)) = \top` for a `len`
/// recursive over a list holds because its equations cover every list and its recursion ends,
/// an induction over the list's length. `claim_validation::validated` makes that proof, from
/// the head's equations alone and with no claim, this one included; where it does not, the claim
/// is withheld, and the sites read the head's equations and axioms as without it.
pub(crate) fn ceil_claim_gate(definition: &BackendDefinition, rule: &RewriteRule) -> CeilClaimGate {
    if !rule.attributes.simplification {
        return CeilClaimGate::Axiom;
    }
    if !written_head_hooked(definition, &rule.lhs) {
        return claim_validation::validated(definition, rule)
            .map_or(CeilClaimGate::Withheld, CeilClaimGate::Validated);
    }
    if crate::builtin::builtin_power_ceil_equation(rule).is_some() {
        return CeilClaimGate::OpenPointReading;
    }
    ceil_equation_row(definition, rule).map_or(CeilClaimGate::Withheld, CeilClaimGate::DecidedBy)
}

/// Whether the head `term` is written with carries a hook ([`ceil_claim_gate`]).
fn written_head_hooked(definition: &BackendDefinition, term: &Term) -> bool {
    let (symbols, items, rest) = match term.kind() {
        TermKind::Application { symbol, .. } => return symbol.attributes.hook.is_some(),
        TermKind::Map {
            definition: map,
            entries,
            rest,
        } => (&map.symbols, entries.len(), rest.is_some()),
        TermKind::List {
            definition: list,
            heads,
            rest,
        } => (&list.symbols, heads.len(), rest.is_some()),
        TermKind::Set {
            definition: set,
            elements,
            rest,
        } => (&set.symbols, elements.len(), rest.is_some()),
        TermKind::Variable(_)
        | TermKind::DomainValue { .. }
        | TermKind::Injection { .. }
        | TermKind::And(..) => return false,
    };
    let head = match (items, rest) {
        (0, false) => &symbols.unit,
        (1, false) => &symbols.element,
        _ => &symbols.concat,
    };
    definition
        .symbols()
        .get(head)
        .is_some_and(|symbol| symbol.attributes.hook.is_some())
}

/// An instance at which the walk of a definedness decision applied a ceil claim at a hooked
/// symbol (a ceil equation carrying `simplification`, kk:t217): the claim's id and the terms its
/// set variables were bound to there, each of at most one element. A decision resting on the
/// claim rests on the row that decides it at these instances ([`ceil_equation_row`]), not on
/// the claim as written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CeilClaimInstance {
    /// The claim's id.
    pub id: String,
    /// The claim's set variables and the terms they were bound to.
    pub bindings: Vec<(crate::term::Variable, Term)>,
}

/// What the open decision walk collected of the ceil claims it applied
/// ([`collecting_claims`]).
struct ClaimCollection {
    /// The instances applied.
    instances: Vec<CeilClaimInstance>,
    /// Those of them whose admission rests on a reading the check took provisionally
    /// ([`check_ceil_claim_instance`]), each once.
    reading: Vec<CeilClaimInstance>,
    /// The points those admissions met, asked in the caller's scope where the decision rests on
    /// them ([`claim_readings_asked`]).
    pending: crate::open_point::PendingReads,
    /// How many points the checks answered, provisionally, inside the walk: answered in the
    /// caller's scope instead, they are not the walk's.
    answered: u64,
    /// Whether the walk's own definedness of an application took kk:t397's `functional-axiom`
    /// provisionally ([`functional_axiom_asked`]); its point is among `pending`.
    functional_axiom: bool,
}

impl ClaimCollection {
    fn new() -> Self {
        Self {
            instances: Vec::new(),
            reading: Vec::new(),
            pending: crate::open_point::PendingReads::none(),
            answered: 0,
            functional_axiom: false,
        }
    }
}

/// Whether the definedness of an application of a symbol whose one value rests on
/// `functional{}()` alone is that one value: kk:t397-functional-attribute-alone's
/// `functional-axiom`, asked where it is used ([`apply_ceil_equation`]). Outside a definedness
/// decision's walk it is asked in the innermost scope (`open_point::rests_on_functional_axiom`).
/// Inside one the walk takes no reading itself (`open_point::reading_free`), and a reading it
/// withheld would leave the obligation owed in every mode; so the ask runs provisionally, as a
/// claim instance's admission does ([`check_ceil_claim_instance`]), and the decision asks the
/// point in its caller's scope where it gives a value on it ([`claim_readings_asked`]): a
/// default-mode run takes and records the reading, a strict run stops there, and work no run
/// answers with withholds. The provisional answer is not the walk's.
fn functional_axiom_asked() -> bool {
    if !CLAIM_INSTANCES.with_borrow(Option::is_some) {
        return crate::open_point::rests_on_functional_axiom();
    }
    let before = crate::open_point::answered();
    let (taken, pending) =
        crate::open_point::provisionally(crate::open_point::rests_on_functional_axiom);
    let spent = crate::open_point::answered().wrapping_sub(before);
    CLAIM_INSTANCES.with_borrow_mut(|sink| {
        // Not taken, the walk met the point and withheld it, as before: its answer, which no
        // later ask takes back.
        if let Some(sink) = sink
            && taken
        {
            sink.answered = sink.answered.wrapping_add(spent);
            sink.functional_axiom = true;
            sink.pending.absorb(pending);
        }
    });
    taken
}

thread_local! {
    /// What the open decision walk collected of the ceil claims it applied
    /// ([`collecting_claims`]); `None` outside one.
    static CLAIM_INSTANCES: std::cell::RefCell<Option<ClaimCollection>> =
        const { std::cell::RefCell::new(None) };
}

/// Run `action` with the ceil claims' instances collected and return them beside its value;
/// the outer collection, if any, is restored on every exit and receives none of them.
fn collecting_claims<T>(action: impl FnOnce() -> T) -> (T, ClaimCollection) {
    struct Restore(Option<ClaimCollection>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let outer = self.0.take();
            CLAIM_INSTANCES.with_borrow_mut(|sink| *sink = outer);
        }
    }
    let restore =
        Restore(CLAIM_INSTANCES.with_borrow_mut(|sink| sink.replace(ClaimCollection::new())));
    let value = action();
    let collected = CLAIM_INSTANCES
        .with_borrow_mut(Option::take)
        .unwrap_or_else(ClaimCollection::new);
    drop(restore);
    (value, collected)
}

/// Run `action`, a part of the open decision walk whose outcome the walk may discard (a split
/// attempt, `BackendDefinition::split_discharges`), with the ceil claims it applies collected
/// apart; `None` beside its value where no decision walk collects (nothing is collected then,
/// as before). The caller hands the collection on ([`ClaimCollection::hand_on`]) only where the
/// decision rests on that part: an instance a discarded attempt admitted is none the answer
/// held at, so the record never lists it (a8 Q56 condition 3; a kept attempt that leaves an
/// obligation owed is listed by none either, as the walk passes on no instance then, Q-I1,
/// `BackendDefinition::equation_claim_instances`); the points its admission met,
/// or the walk's own kk:t397 ask met, are not the decision's to ask; and its provisional
/// answers, which the decision's mark passes over with the rest of the attempt's
/// (`open_point::RestedMark::pass_over`), are not taken off a second time as the collection's.
fn held_claims<T>(action: impl FnOnce() -> T) -> (T, Option<ClaimCollection>) {
    if CLAIM_INSTANCES.with_borrow(Option::is_none) {
        return (action(), None);
    }
    let (value, collected) = collecting_claims(action);
    (value, Some(collected))
}

impl ClaimCollection {
    /// Add this collection, made apart ([`held_claims`]), to the open decision walk's, as if its
    /// instances, points and provisional answers had been noted there.
    fn hand_on(self) {
        CLAIM_INSTANCES.with_borrow_mut(|sink| {
            if let Some(sink) = sink {
                for instance in self.reading {
                    if !sink.reading.contains(&instance) {
                        sink.reading.push(instance);
                    }
                }
                sink.instances.extend(self.instances);
                sink.pending.absorb(self.pending);
                sink.answered = sink.answered.wrapping_add(self.answered);
                sink.functional_axiom |= self.functional_axiom;
            }
        });
    }
}

/// [`collecting_claims`], giving the instances alone.
fn collecting_claim_instances<T>(action: impl FnOnce() -> T) -> (T, Vec<CeilClaimInstance>) {
    let (value, collected) = collecting_claims(action);
    (value, collected.instances)
}

/// What [`check_ceil_claim_instance`] says of an instance.
pub(crate) enum ClaimInstanceCheck {
    /// No decision walk collects, or the equation is no ceil claim at a hooked symbol: nothing
    /// is checked.
    Unchecked,
    /// The instance binds each set variable to a term of at most one element; it is recorded
    /// where the equation is applied ([`Self::note`]), with the points its admission met, which
    /// the walk's caller asks.
    Admitted(CeilClaimInstance, crate::open_point::PendingReads),
    /// A set variable is bound to a term that holds a set variable or is not known to denote at
    /// most one element: the instance is not used.
    NotAdmitted,
}

impl ClaimInstanceCheck {
    /// Record the instance, where it was admitted, on the open decision walk, with the points
    /// its admission met.
    pub(crate) fn note(self) {
        if let Self::Admitted(instance, pending) = self {
            CLAIM_INSTANCES.with_borrow_mut(|sink| {
                if let Some(sink) = sink {
                    if !pending.is_empty() && !sink.reading.contains(&instance) {
                        sink.reading.push(instance.clone());
                    }
                    sink.pending.absorb(pending);
                    sink.instances.push(instance);
                }
            });
        }
    }
}

/// Ask, in the caller's scope, the points the admissions of the claims' instances in `reading`
/// met (`pending`): a decision through them rests on each instance's set variables having at
/// most one element, so it asks there what its check took provisionally inside the walk, which
/// runs in a withholding scope. A default-mode run takes each and records it; elsewhere each
/// instance is checked again in the caller's scope, which asks each point as it meets it: a
/// strict run stops at the first (`open(<parameter>)`), and work no run answers with withholds.
/// Where the walk's own definedness took kk:t397's `functional-axiom` provisionally
/// (`functional_axiom`, [`functional_axiom_asked`]), it is asked there likewise. `true` exactly
/// where every instance is admitted there and the walk's own reading is taken.
fn claim_readings_asked(
    reading: &[CeilClaimInstance],
    functional_axiom: bool,
    pending: crate::open_point::PendingReads,
) -> bool {
    pending.record()
        || (claim_instances_admitted(reading)
            && (!functional_axiom || crate::open_point::rests_on_functional_axiom()))
}

/// Whether each instance in `instances` binds each set variable to a term of at most one
/// element, asked in the innermost scope ([`claim_binding_at_one_element`]).
fn claim_instances_admitted(instances: &[CeilClaimInstance]) -> bool {
    instances.iter().all(|instance| {
        instance
            .bindings
            .iter()
            .all(|(_, value)| claim_binding_at_one_element(value, false))
    })
}

/// The check, inside a definedness decision's walk, of an instance of the ceil equation `rule`
/// under `substitution` where `rule` is a claim at a hooked symbol: the row decides the claim read
/// at element variables ([`ceil_equation_row`]), which is what an instance says only where each
/// set variable is bound to at most one element. So the instance is used only where each set
/// variable's term holds no set variable (only a set variable denotes several elements; the
/// walked terms hold none, `refuse_set_variables`, which this does not rest on) and every part of
/// it has at most one value: an element variable, a domain value, an application of a symbol
/// whose attributes give it at most one value at arguments that do
/// (`SymbolAttributes::has_one_value_at`). A `function{}()` symbol's at most one value is K's
/// settled convention for that attribute (kk:t244-eq-many-valued-no-functional) and asks
/// nothing; it asks kk:t397's
/// `functional-axiom` where the symbol's one value rests on `functional{}()` alone, and kk:t400's
/// `one-value` at a constructor no sentence gives one value (ruling a8 Q70). A collection or a
/// conjunction is not.
///
/// Those asks are the decision's, in its run's mode: the walk takes no reading itself
/// (`open_point::reading_free`), so the check runs provisionally (`open_point::provisionally`)
/// and the instance carries the points it met; the decision asks them in its caller's scope
/// only where it gives a value on them ([`claim_readings_asked`]). A default-mode run takes and
/// records the reading, a strict run stops there, and work no run answers with withholds: not
/// shown.
///
/// Outside a decision's walk (the execution sites: the simplifier's `apply_ceil_theory`,
/// [`ceil_theory_instance`] outside a walk, the deferred evaluation's D2) the same instance is
/// checked where the claim would apply, asked in the innermost scope in the withholding form
/// (`SymbolAttributes::has_at_most_one_value_at_symbolically`): a default-mode run takes the
/// reading and records it among the run's readings, and a strict run, or work no run answers
/// with, does not admit the instance and does not stop. Not applying the claim there leaves the
/// `\ceil` to the row (`builtin::HOST_HOOK_DOMAINS`) or as it is, which holds in every reading,
/// so no answer depends on the point. The map view applies no claim instance: no row decides a
/// claim at a collection's head ([`ceil_equation_row`] reads an application alone), so the gate
/// withholds every hooked claim it offers.
pub(crate) fn check_ceil_claim_instance(
    rule: &RewriteRule,
    substitution: &crate::substitution::Substitution,
) -> ClaimInstanceCheck {
    let hooked = matches!(
        rule.lhs.kind(),
        TermKind::Application { symbol, .. } if symbol.attributes.hook.is_some()
    );
    if !rule.attributes.simplification || !hooked {
        return ClaimInstanceCheck::Unchecked;
    }
    let bindings: Vec<(crate::term::Variable, Term)> = substitution
        .iter()
        .filter(|(variable, _)| variable.kind == VariableKind::Set)
        .map(|(variable, value)| (variable.clone(), value.clone()))
        .collect();
    if !CLAIM_INSTANCES.with_borrow(Option::is_some) {
        let admitted = bindings
            .iter()
            .all(|(_, value)| claim_binding_at_one_element(value, true));
        return if admitted {
            ClaimInstanceCheck::Admitted(
                CeilClaimInstance {
                    id: rule.attributes.unique_id.clone(),
                    bindings,
                },
                crate::open_point::PendingReads::none(),
            )
        } else {
            ClaimInstanceCheck::NotAdmitted
        };
    }
    // Asked provisionally: the walk is reading-free, and a reading it withheld here would leave
    // the instance unused in every mode. The points met are asked in the walk's caller's scope
    // where the decision rests on them ([`claim_readings_asked`]), so that a decision asks in its
    // run's mode, and the answers given here are not the walk's.
    let before = crate::open_point::answered();
    let (admitted, pending) = crate::open_point::provisionally(|| {
        bindings
            .iter()
            .all(|(_, value)| claim_binding_at_one_element(value, false))
    });
    let spent = crate::open_point::answered().wrapping_sub(before);
    CLAIM_INSTANCES.with_borrow_mut(|sink| {
        if let Some(sink) = sink {
            sink.answered = sink.answered.wrapping_add(spent);
        }
    });
    if admitted {
        ClaimInstanceCheck::Admitted(
            CeilClaimInstance {
                id: rule.attributes.unique_id.clone(),
                bindings,
            },
            pending,
        )
    } else {
        ClaimInstanceCheck::NotAdmitted
    }
}

/// Whether `term`, bound to a set variable of a ceil claim, denotes at most one element at every
/// valuation ([`check_ceil_claim_instance`]); `false` where any part is not known to. A symbol's
/// at most one value is asked in the withholding form where `symbolically` (an execution site:
/// no to a reading outside a default-mode run, without stopping), and as every other step asks
/// it otherwise (inside a decision's walk, provisionally).
fn claim_binding_at_one_element(term: &Term, symbolically: bool) -> bool {
    match term.kind() {
        TermKind::Variable(variable) => variable.kind == VariableKind::Element,
        TermKind::DomainValue { .. } => {
            !term.holds_hookless_literal() || crate::hookless::decides().is_some()
        }
        TermKind::Injection { term, .. } => claim_binding_at_one_element(term, symbolically),
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } => {
            let has_one = if symbolically {
                symbol
                    .attributes
                    .has_at_most_one_value_at_symbolically(sort_arguments)
            } else {
                symbol
                    .attributes
                    .has_one_value_at(crate::term::OneValue::AtMost, sort_arguments)
            };
            if has_one {
                symbol.note_definedness_trusted();
            }
            arguments
                .iter()
                .all(|argument| claim_binding_at_one_element(argument, symbolically))
                && has_one
        }
        TermKind::And(..) | TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. } => {
            false
        }
    }
}

/// The definedness of a symbolic application at an open point, as a symbolic decider states it
/// ([`open_region`]).
pub(crate) struct OpenRegion {
    /// The point.
    pub(crate) point: crate::open_point::OpenPoint,
    /// The readings the parameter's choice takes there, which a decision by the pick records.
    pub(crate) readings: Vec<Option<&'static str>>,
    /// The definedness every reading gives outside the open region: where it holds, the
    /// application is defined; outside both regions it is undefined in every reading.
    pub(crate) stated: Predicate,
    /// The open region, where the application's definedness is the point's.
    pub(crate) open: Predicate,
    /// The definedness the parameter's choice gives, `None` where the decider states none of the
    /// reading it takes in the open region.
    pub(crate) picked: Option<Predicate>,
    /// Whether the reading taken states nothing anywhere in the open region, so that the
    /// application's definedness there is whatever each interpretation gives: the application's
    /// `\ceil` left opaque, which states only what holds under every interpretation, is then that
    /// reading's answer (`rest`, and a reading that leaves the region as `rest` does), and not a
    /// statement the decider fails to make.
    pub(crate) unstated: bool,
}

/// The open region of `term`, a symbolic application at an open point: an application of `^Int`
/// or `^%Int` at an exponent that may be negative whose head's ceil equations are k-rust's own
/// alone (AM-12, [`power_region`]), or `L[i]` or `range(L, k, 0)` that may be past the end of
/// `L` (`observation::lists::open_region`), or an application of a backend hook whose row states
/// a span of an open point (`builtin::open_span_region`: `chrChar(N)` where `N` may be a
/// surrogate's number). `None` for every other term, a ground one included,
/// whose evaluation answers the point.
pub(crate) fn open_region(definition: &BackendDefinition, term: &Term) -> Option<OpenRegion> {
    if is_ground(term) {
        return None;
    }
    power_region(definition, term)
        .or_else(|| crate::observation::lists::open_region(definition, term))
        .or_else(|| crate::builtin::open_span_region(definition, term))
}

/// Whether `term` holds no variable: a ground term, which the evaluator answers at an open point
/// by the reading it takes and records, so no region of it is stated ([`open_region`],
/// [`power_domain_in_every_reading`]).
fn is_ground(term: &Term) -> bool {
    term.attributes().variables.is_empty()
}

/// Whether the ceil equations at `term`'s head that a site may apply are k-rust's own ceil
/// equations of `^Int` or `^%Int` alone (`builtin::builtin_power_ceil_equation`), at least one:
/// whether the head's definedness is a reading of an open point. A definition's ceil claim the
/// gate withholds ([`ceil_claim_gate`]) is no sentence of the theory (kk:t217-simp-ens), and
/// every site reads the rows and axioms as it would without it, so it is not counted: beside it
/// the definedness is still the point's, and what every reading gives (the power at a
/// nonnegative exponent) still holds. Only the rules are inspected, none is applied.
fn only_builtin_power_ceil_equations(definition: &BackendDefinition, term: &Term) -> bool {
    let mut builtin = false;
    for rule in definition
        .ceil_theory()
        .get(&term_index(term))
        .into_iter()
        .flat_map(|groups| groups.values().flatten())
    {
        if crate::builtin::builtin_power_ceil_equation(rule).is_some() {
            builtin = true;
        } else if !ceil_claim_gate(definition, rule).withheld() {
            return false;
        }
    }
    builtin
}

/// The open region of `^Int` (`^%Int`) at an exponent `E` that may be negative, where the
/// head's ceil equations are k-rust's own alone (AM-12), a withheld claim of the definition's
/// not counted ([`only_builtin_power_ceil_equations`]): what every reading of
/// int-pow-negative (int-powmod-negative) gives is that the power is defined at `E >= 0` (and
/// `C` not 0 for `^%Int`), and the open region is `E < 0` (with `C` not 0), where the policy
/// picks `integer-power` at `|B| = 1`, a value, and `no-value` elsewhere
/// (kk:t202-int-pow-negative, kk:t208-int-powmod-negative). `None` where the definition declares
/// no total `INT.ge` of `smt-hook` `>=` over the exponent's sort.
fn power_region(definition: &BackendDefinition, term: &Term) -> Option<OpenRegion> {
    use crate::open_point::{INTEGER_POWER, NO_VALUE, chosen_reading};
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return None;
    };
    let (base, exponent, modulus) = match (symbol.attributes.hook.as_deref(), arguments.as_slice())
    {
        (Some("INT.pow"), [base, exponent]) => (base, exponent, None),
        (Some("INT.powmod"), [base, exponent, modulus]) => (base, exponent, Some(modulus)),
        _ => return None,
    };
    let (point, readings) = crate::builtin::power_point(definition, term)?;
    if !only_builtin_power_ceil_equations(definition, term) {
        return None;
    }
    // The point is found at every sort the definition gives the integers by its hook
    // (`builtin::power_point`), `SortN` hooked `INT.Int` included, so the region's literals are
    // the integers at their operand's sort (`int_at_least`).
    let integer = |at: &Term, value: &str| definition.domain_value(at.sort(), value).ok();
    let natural = int_at_least(definition, exponent, "0")?;
    let nonzero = match modulus {
        Some(modulus) => Some(Predicate::Not(Arc::new(Predicate::Equals(
            modulus.clone(),
            integer(modulus, "0")?,
        )))),
        None => None,
    };
    let with_modulus = |region: Predicate| match &nonzero {
        Some(nonzero) => Predicate::And(vec![region, nonzero.clone()].into()),
        None => region,
    };
    let stated = with_modulus(natural.clone());
    let open = with_modulus(Predicate::Not(Arc::new(natural)));
    // Whether the reading the policy takes at a unit base (and at any other) gives a value.
    let gives = |reading: Option<&str>| match reading {
        Some(INTEGER_POWER) => Some(true),
        Some(NO_VALUE) => Some(false),
        _ => None,
    };
    let unit_base = Predicate::Or(
        vec![
            Predicate::Equals(base.clone(), integer(base, "1")?),
            Predicate::Equals(base.clone(), integer(base, "-1")?),
        ]
        .into(),
    );
    let at_unit = gives(chosen_reading(point, true));
    // `integer-power` states nothing at a base other than 1 and -1.
    let elsewhere = match chosen_reading(point, false) {
        Some(NO_VALUE) => Some(false),
        _ => None,
    };
    let picked = at_unit.zip(elsewhere).map(|(at_unit, elsewhere)| {
        let defined = match (at_unit, elsewhere) {
            (true, true) => Predicate::True,
            (true, false) => unit_base,
            (false, true) => Predicate::Not(Arc::new(unit_base)),
            (false, false) => Predicate::False,
        };
        Predicate::Or(
            vec![
                stated.clone(),
                Predicate::And(vec![open.clone(), defined].into()),
            ]
            .into(),
        )
    });
    // `rest` states nothing at any negative exponent. `integer-power` states the unit bases'
    // power, a value, which the opaque `\ceil` does not say: that is a gap, not its answer.
    let unstated = [true, false]
        .into_iter()
        .all(|unit| chosen_reading(point, unit) == Some(crate::open_point::REST));
    Some(OpenRegion {
        point,
        readings,
        stated,
        open,
        picked,
        unstated,
    })
}

/// `operand >=Int bound` as a predicate of `definition`: the application of its total `INT.ge`
/// of `smt-hook` `>=` over the operand's sort to the operand and the integer `bound` at that
/// sort, required true; where the definition declares no such `INT.ge`, the application of its
/// total `INT.le` of `smt-hook` `<=` to the bound and the operand, required true. `None` where
/// it declares neither, or `bound` is no integer of the operand's sort.
///
/// The two state one fact: on the integers, `INT.le` holds of `(bound, operand)` exactly where
/// `INT.ge` holds of `(operand, bound)`, both total, each application one Boolean, the graph the
/// hook gives the symbol at the sort hooked `INT.Int` (kk:t405-hook-attribute [ruling.kore]
/// (2)). `INT.ge` is preferred where declared, so a text that declares it states the bound as
/// it did before `INT.le` was read.
///
/// The literal is the integer at the operand's sort, which may be any sort the definition gives
/// the integers by its hook (`SortN` hooked `INT.Int` included): `\dv{SortInt{}}("0")` beside an
/// operand of `SortN` would be a term of another sort, equal to none of the operand's values.
pub(crate) fn int_at_least(
    definition: &BackendDefinition,
    operand: &Term,
    bound: &str,
) -> Option<Predicate> {
    int_bound(definition, "INT.ge", ">=", operand, bound, false)
        .or_else(|| int_bound(definition, "INT.le", "<=", operand, bound, true))
}

/// `operand <Int bound` as a predicate of `definition`: the application of its total `INT.lt`
/// of `smt-hook` `<` over the operand's sort to the operand and the integer `bound` at that
/// sort, required true, as [`int_at_least`] states `>=`. `None` where the definition declares no
/// such `INT.lt`, or `bound` is no integer of the operand's sort.
pub(crate) fn int_below(
    definition: &BackendDefinition,
    operand: &Term,
    bound: &str,
) -> Option<Predicate> {
    int_bound(definition, "INT.lt", "<", operand, bound, false)
}

/// `operand R bound`, `R` the total comparison of hook `hook` and `smt-hook` `operator` over the
/// operand's sort ([`int_at_least`], [`int_below`]); `bound R operand` where `bound_first`.
fn int_bound(
    definition: &BackendDefinition,
    hook: &str,
    operator: &str,
    operand: &Term,
    bound: &str,
    bound_first: bool,
) -> Option<Predicate> {
    let comparison_symbol = definition.symbols().values().find(|candidate| {
        candidate.sort_variables.is_empty()
            && candidate.attributes.hook.as_deref() == Some(hook)
            && candidate.attributes.is_computed()
            && candidate
                .attributes
                .has_one_value(crate::term::OneValue::Exactly)
            && matches!(&candidate.attributes.smt,
                Some(crate::smt::SmtType::Hook(crate::smt::SExpr::Atom(written))) if written == operator)
            && candidate.argument_sorts == [operand.sort(), operand.sort()]
    })?;
    comparison_symbol.note_definedness_trusted();
    let literal = definition.domain_value(operand.sort(), bound).ok()?;
    let arguments = if bound_first {
        vec![literal, operand.clone()]
    } else {
        vec![operand.clone(), literal]
    };
    let comparison = Term::application(comparison_symbol.clone(), Vec::new(), arguments);
    required_true(definition, comparison)
}

/// `left R right` as a predicate of `definition`, `R` the integer comparison `hook` names
/// (`INT.lt`, `INT.le`, `INT.gt`, `INT.ge`): the application of a symbol the definition declares
/// with that hook, without sort parameters, at the operands' sort twice, to the two operands,
/// required true. The hook gives the symbol its value, the comparison of two integers
/// (kk:t405-hook-attribute A), where the operands' sort is hooked `INT.Int` and its result sort
/// is the Booleans. `None` where the definition declares no such symbol, or the operands are of
/// two sorts or of a sort that is not the integers.
#[must_use]
pub fn int_comparison(
    definition: &BackendDefinition,
    hook: &str,
    left: &Term,
    right: &Term,
) -> Option<Predicate> {
    let sort = left.sort();
    if right.sort() != sort
        || definition.domain_kind(&sort) != Some(crate::term::DomainKind::Int)
        || !matches!(hook, "INT.lt" | "INT.le" | "INT.gt" | "INT.ge")
    {
        return None;
    }
    let symbol = definition.symbols().values().find(|candidate| {
        candidate.sort_variables.is_empty()
            && candidate.attributes.hook.as_deref() == Some(hook)
            && candidate.argument_sorts == [sort, sort]
            && definition.has_domain(&candidate.result_sort, crate::term::DomainKind::Bool)
    })?;
    let comparison = Term::application(
        symbol.clone(),
        Vec::new(),
        vec![left.clone(), right.clone()],
    );
    required_true(definition, comparison)
}

/// `comparison`, a term of a sort of the Booleans, required true.
fn required_true(definition: &BackendDefinition, comparison: Term) -> Option<Predicate> {
    // `Predicate::Term` is its term's equality with the Boolean `true` of the builtin's name
    // (`BackendDefinition::reads_as`); a comparison whose result sort is the Booleans under
    // another name states its truth by that sort's own `true`.
    let comparison_sort = comparison.sort();
    let boolean = crate::term::DomainKind::Bool;
    Some(
        if definition.has_domain(&comparison_sort, boolean)
            && !definition.reads_as(&comparison_sort, boolean)
        {
            Predicate::Equals(
                comparison,
                definition.domain_value(comparison_sort, "true").ok()?,
            )
        } else {
            Predicate::Term(comparison)
        },
    )
}

/// The definedness of `term`, a symbolic application at an open point ([`open_region`]), that
/// every symbolic decider states in every mode: the stated region, or the deferred atom
/// `Predicate::Defined` of the application, which the predicate simplifier decides with the
/// path condition (`simplify::defined_arm`): exactly where the solver excludes the open region,
/// by the parameter's choice, recorded, where a default-mode run meets it feasible, and not at
/// all elsewhere.
///
/// `None` for a ground power, as [`open_region`] gives: its arguments are integers, so whether
/// its exponent is negative is no fact a path condition decides, and its definedness is the
/// evaluator's answer by the reading it takes at the point (`builtin::int_pow_within`). Where a
/// `\ceil` of it is still asked, the callers go on to the ceil equations, k-rust's own read only
/// where the scope takes the point's reading and records it (`builtin::ceil_equation_may_state`),
/// the opaque `\ceil` elsewhere. Stated as `E >=Int 0` or `Defined(t)`, a ground power at a
/// negative exponent would leave the solver an atom it cannot decide where that answer is at
/// hand.
pub(crate) fn power_domain_in_every_reading(
    definition: &BackendDefinition,
    term: &Term,
) -> Option<Vec<Predicate>> {
    if is_ground(term) {
        return None;
    }
    let region = power_region(definition, term)?;
    Some(vec![Predicate::Or(
        vec![region.stated, Predicate::Defined(term.clone())].into(),
    )])
}

/// For an application `term` of a `value-production` symbol that no equation reduces and that no
/// unconditional ceil equation's usable instance decides ([`apply_ceil_equation`]), what every
/// ceil equation offered at it, conditional ones included, leaves of its definedness beyond its
/// arguments': `Some(vec![])` when each one is shown not to apply (its left-hand side does not
/// match, or its `requires`, simplified under the instance, is false on every instance), the
/// condition of the first one whose `requires` is true on a usable instance, and `None` (the
/// opaque `\ceil`, which the runtime predicate simplifier decides with the path condition) when
/// one has an undecided matching, an instance the evaluator does not use, an undecided
/// `requires`, or no usable right-hand side. In the definitions k-rust's compiler emits such an
/// equation is rare: it states the existence of a production's applications, which the
/// `value-production` marker already claims where no equation reduces them.
fn value_production_ceil_equations(
    definition: &BackendDefinition,
    term: &Term,
) -> Option<Vec<Predicate>> {
    let groups = applicable_groups(definition.ceil_theory(), &term_index(term));
    // An equation that decides ends the selection: the ceil equations after it are offered
    // (`crate::coverage::Selection`).
    let selection = crate::coverage::Selection::new(
        crate::coverage::by_priority(&groups),
        crate::coverage::every,
        crate::simplify::scan::equation_probe(definition, term),
    );
    for rule in selection.groups().flat_map(|(_, rules)| rules) {
        // A withheld ceil claim ([`ceil_claim_gate`]: a claim at an unhooked head, or at a
        // hooked head no row decides) is no sentence of the theory: it is not offered. It is set
        // aside before anything of it is read, so a literal it holds opens no point and takes no
        // reading (kk:t217-simp-ens). A validated claim is offered as an axiom is, where the
        // scope takes what its induction rests on ([`CeilClaimGate::withheld_in_scope`]).
        if ceil_claim_gate(definition, rule).withheld_in_scope() {
            continue;
        }
        // A ceil equation holding an out-of-range machine-integer literal is taken with the
        // reading `residue` in a default-mode run, which records it, and otherwise leaves the
        // existence opaque, as an undecided matching does (`crate::literal`).
        if crate::literal::withheld(&rule.computed_attributes.open_literals) {
            crate::coverage::note_tie_matched(&rule.attributes.unique_id);
            return None;
        }
        // k-rust's own ceil equation of a power states an open point's reading
        // (`builtin::ceil_equation_may_state`): unread, it leaves the existence opaque.
        if !crate::builtin::ceil_equation_may_state(definition, rule, term) {
            crate::coverage::note_tie_matched(&rule.attributes.unique_id);
            return None;
        }
        let (rule, instances) = equation_instances(definition, rule, term, &[]);
        let instances = match instances {
            EquationInstances::NotMatched(_) => continue,
            EquationInstances::Undecided | EquationInstances::LiteralCandidate(_) => {
                crate::coverage::note_offered(&rule.attributes.unique_id);
                crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                return None;
            }
            EquationInstances::Matched(instances) => instances,
        };
        crate::coverage::note_offered(&rule.attributes.unique_id);
        let RuleRhs::Predicates(predicates) = &rule.rhs else {
            crate::coverage::note_tie_matched(&rule.attributes.unique_id);
            return None;
        };
        if !rule.computed_attributes.unbound_result_variables.is_empty() {
            crate::coverage::note_tie_matched(&rule.attributes.unique_id);
            return None;
        }
        for instance in instances {
            let Instance::Usable(substitution) = instance else {
                crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                return None;
            };
            // The instance's `requires`, with the definedness of its terms stated: it holds only
            // where its terms are defined.
            let Ok(requires) = rule
                .requires
                .instantiate(&substitution)
                .with_definedness(definition, &[])
            else {
                crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                return None;
            };
            let requires = simplified_ceil_condition(definition, requires);
            let truth = predicates_truth(&requires);
            // The `requires` is decided as its condition slot reads it, "`P` holds"; where the
            // decision rests on the rows that reading takes (`rule::RequiresReads::answer`), a
            // default-mode run takes them and records them, a strict run stops here (the stop
            // reaches the attempt that asked, `open_point::stopped_since`), and work no run
            // answers with withholds: each leaves the existence opaque, which is no conclusion
            // from the equation's instance, whichever way it was decided.
            if let Truth::True | Truth::False = truth
                && rule
                    .computed_attributes
                    .requires_reads
                    .answer(truth == Truth::True)
                    .is_some_and(|(_, answer)| answer != crate::open_point::Answer::Read)
            {
                crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                return None;
            }
            match truth {
                Truth::False => {}
                // The instance applies, and states its condition of the K text only under the
                // readings the equation rests on (`RuleAttributes::frontend_readings`): taken and
                // recorded in a default-mode run; elsewhere the existence is left opaque.
                Truth::True if rule.attributes.readings_withheld() => {
                    crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                    return None;
                }
                Truth::True => {
                    #[expect(
                        clippy::disallowed_methods,
                        reason = "the right-hand side of a ceil equation's usable instance whose requires holds; ceil_term_node states the definedness of the arguments the instance binds"
                    )]
                    let condition = simplified_ceil_condition(
                        definition,
                        substitute_predicates(predicates, &substitution),
                    );
                    crate::coverage::note_applied(&rule.attributes.unique_id);
                    return Some(
                        condition
                            .into_iter()
                            .filter(|predicate| predicate != &Predicate::True)
                            .collect(),
                    );
                }
                Truth::Unknown => {
                    crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                    return None;
                }
            }
        }
    }
    Some(Vec::new())
}

/// The condition of the first usable instance of an unconditional ceil equation at `term`, in
/// the order the simplifier tries them (`applicable_groups`), simplified; `None` when there is
/// none.
///
/// The instances are those the simplifier's ceil equations enumerate
/// ([`equation_instances`]): every matching of the left-hand side, map and set decompositions
/// included, classified by the checks every use of an equation shares. An instance the
/// evaluator does not use is not used here either, since this analysis is the evaluator's
/// definedness and the simplifier keeps `\ceil(term)` on that instance: one a `concrete` or
/// `symbolic` attribute rejects, and one that binds an element variable to a pattern containing
/// `term` (`simplify::binds_element_variable_to_its_subject`), whose obligation is the
/// condition sought. One that binds an element variable to a pattern with a set variable does
/// not justify the instance at all.
///
/// Each usable instance of an unconditional ceil equation `\ceil(l) = q` is an equality of its
/// own, `\ceil(lσ) = \ceil(t1) /\ ... /\ q σ` over the obligations of its bindings and of what
/// its pattern consumes (`condition::EquationInstance`), so any of them gives the condition,
/// and one that is not usable or not decided only gives no condition: it is passed over, not a
/// reason to keep the opaque `\ceil`. The obligations need not be restated: `ceil_term_node`
/// states the definedness of every argument of `term`, and in a usable instance each binding
/// and consumed position is an argument, a part of one, or a part of a collection argument (a
/// map rest is a sub-map of a map whose keys are distinct), all of which that definedness
/// implies.
///
/// This analysis has no path condition with which to discharge a conditional ceil equation,
/// so it uses only unconditional ones; runtime predicate simplification handles the others. An
/// equation whose result has a variable its left-hand side does not bind has no instance to use
/// (`simplify::evaluate_equation_condition`).
fn ceil_theory_condition(definition: &BackendDefinition, term: &Term) -> Option<Vec<Predicate>> {
    ceil_theory_instance(definition, term).map(|(_, condition)| condition)
}

/// Where the instance of the ceil equation `rule` at `term` asks the at most one value of the
/// constructors its bindings hold ([`crate::simplify::CountsAsked`]).
///
/// An instance that writes a bound pattern `P` into a predicate is the equation's instance only
/// where `P` denotes at most one element (`matching::instance_missing_one_value`), so it asks
/// that count by default ([`crate::simplify::CountsAsked::Matched`]). One shape needs none of
/// a K-sequence constructor's: a checked selector's image-domain row
/// `\ceil(project:S(X)) = \exists V. X = E[V]` at an input `kseq(a, dotk)` on `E`'s spine
/// (`observation::selector_spine`; deeper layers alike). There `project:S(kseq(a, dotk))` is
/// defined beyond `a` exactly where `\exists V. a = inj(V)` (`E`'s injections around `V`),
/// under every reading of kk:t400-ctor-functional and kk:t397-functional-attribute-alone:
/// - where `a = inj(v)`, `kseq(inj(v), dotk)` has at least one element (kk:t396-ctor-attribute-
///   alone reason (5); kk:t104-kseq-attributes [ruling.kore], (a)'s at-least-one part, "no
///   sentence of the theory giving those terms no value"), and the selector's forward equation,
///   written with `\in`, gives each element the value `v`;
/// - conversely, an element `x` of `kseq(a, dotk)` at which the row holds is the one element of
///   some `kseq(inj(v), dotk)`, so by kseq's injectivity (t396 reason (4)) `a` and `inj(v)`
///   share an element, and `a` has at most one.
///
/// `a`'s at most one value is asked of `a` itself, application by application (application is
/// pointwise, so `f(b̄)` has at most one element where `f` has at most one at every argument and
/// each `b` has at most one; an element variable is one element). The walk that classifies the
/// instance asks it of every application but a constructor's
/// (`matching::instance_one_value_owing`, [`crate::term::SymbolAttributes::has_one_value`] at
/// most one): at a symbol written `function{}()`, a hooked one included (kore.k's
/// `Map:lookup`, the pin's `lk`), it is kk:t244-eq-many-valued-no-functional's convention keyed
/// on that attribute ([ruling.kore] (1), (5), settled), under every reading, so nothing is
/// asked; at a symbol written `functional{}()` without `function{}()` it is kk:t397's
/// `functional-axiom`, asked there (recorded in default mode, a stop in strict mode); a plain
/// symbol no sentence bounds has no at most one value, and the instance is not used. A
/// constructor in `a` whose count is open is asked as at any other instance (below).
///
/// Both directions read the two attribute facts of `constructor{}()` at `kseq` and `dotk` that
/// hold under every reading of t396 only where no sentence of the theory speaks of their terms:
/// the free-constructor test t396's separations use
/// (`term::head::separates_by_text_in_every_reading`; kompile's prelude passes it, its append
/// equations having `append` at their head). Where it passes, nothing is asked of the spine
/// ([`crate::simplify::CountsAsked::Used`]: a fact missing whatever a constructor's reading
/// says is still asked). Where it fails, the lower bound is t396's default
/// `constructors-unless-equated`'s, asked as at its other sites (recorded in default mode, a
/// stop in strict mode); where that is not taken, and wherever the shape does not hold or `a`
/// holds a constructor whose count is open, the instance asks the counts as at any other.
fn spine_counts(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    term: &Term,
) -> crate::simplify::CountsAsked {
    use crate::simplify::CountsAsked;
    let Some(spine) = crate::observation::selector_spine(definition, rule, term) else {
        return CountsAsked::Matched;
    };
    if spine.residual.constructor_resting_on_one_value().is_some() {
        return CountsAsked::Matched;
    }
    let free = spine
        .constructors
        .iter()
        .all(|symbol| crate::term::head::separates_by_text_in_every_reading(symbol));
    if free || crate::open_point::rests_on_constructors_unless_equated() {
        CountsAsked::Used
    } else {
        CountsAsked::Matched
    }
}

/// [`ceil_theory_condition`], with the ceil equation whose instance gives the condition.
fn ceil_theory_instance(
    definition: &BackendDefinition,
    term: &Term,
) -> Option<(Arc<RewriteRule>, Vec<Predicate>)> {
    let groups = applicable_groups(definition.ceil_theory(), &term_index(term));
    // The first usable instance ends the selection: the unconditional ceil equations after its
    // equation are offered (`crate::coverage::Selection`).
    let selection = crate::coverage::Selection::new(
        crate::coverage::by_priority(&groups),
        may_state_defined,
        crate::simplify::scan::equation_probe(definition, term),
    );
    for (_, rules) in selection.groups() {
        for rule in rules {
            // A withheld ceil claim ([`ceil_claim_gate`]: a claim at an unhooked head, or at a
            // hooked head no row decides) is no sentence of the theory: not used, and the walk
            // reads the rows as without it (`exact_hook_domain`). It is set aside before
            // anything of it is read, so a literal it holds takes no reading
            // (kk:t217-simp-ens). A validated claim is used as an axiom is, where the scope
            // takes what its induction rests on ([`CeilClaimGate::withheld_in_scope`]).
            if ceil_claim_gate(definition, rule).withheld_in_scope() {
                continue;
            }
            // A ceil equation holding an out-of-range machine-integer literal is used with the
            // reading `residue` in a default-mode run, which records it, and not used otherwise
            // (`crate::literal`): the obligation stays, stated under every reading. Each ceil
            // equation is an axiom of its own.
            if crate::literal::withheld(&rule.computed_attributes.open_literals) {
                continue;
            }
            // k-rust's own ceil equation of a power states an open point's reading, read only
            // where the scope takes it (`builtin::ceil_equation_may_state`).
            if !crate::builtin::ceil_equation_may_state(definition, rule, term) {
                continue;
            }
            let written = rule;
            let (rule, instances) = crate::simplify::equation_instances_counting(
                definition,
                rule,
                term,
                &[],
                spine_counts(definition, rule, term),
            );
            let instances = match instances {
                EquationInstances::NotMatched(_) => continue,
                EquationInstances::Undecided | EquationInstances::LiteralCandidate(_) => {
                    // The matching is undecided: the equation competed here (`crate::coverage`).
                    crate::coverage::note_offered(&rule.attributes.unique_id);
                    continue;
                }
                EquationInstances::Matched(instances) => instances,
            };
            // The left-hand side matched: whatever its instances give, the equation competed
            // at this application (`crate::coverage`).
            crate::coverage::note_offered(&rule.attributes.unique_id);
            let RuleRhs::Predicates(predicates) = &rule.rhs else {
                unreachable!("renaming keeps the kind of the right-hand side");
            };
            for instance in instances {
                let Instance::Usable(substitution) = instance else {
                    continue;
                };
                // A binding that holds an effect (`impure`, or an `IO` operation) is the result
                // of performing it, which no predicate over the instance states: the condition
                // would be a predicate over a value only the effect's performance gives, as
                // `\ceil(project:Int(#getc(N)))` would become `\exists V. #getc(N) = inj(V)`.
                // In these obligations the ceil of such an application stays its own atom, as
                // for an operand that is not evaluated (`crate::deferred`,
                // `IMPURE_UNDER_OBLIGATION`); the simplifier's own reading of a `\ceil` it meets
                // still uses the instance, a true equality. Simplifying
                // the condition would also meet the effect's application unevaluated where no
                // run needs its value (the load's discharge of a rule's right-hand side).
                if substitution
                    .values()
                    .any(|value| crate::deferred::holds_impure_application(definition, value))
                {
                    continue;
                }
                // The instance is what the equation states of the K text only under the readings
                // it rests on (`RuleAttributes::frontend_readings`), asked here where it applies:
                // a default-mode run takes and records them; elsewhere the equation is not used,
                // as for an open literal, and the obligation stays, stated under every reading.
                if rule.attributes.readings_withheld() {
                    break;
                }
                // A ceil claim at a hooked symbol, in a decision's walk, is used only at an
                // instance binding each set variable to at most one element
                // ([`check_ceil_claim_instance`]), recorded where it gives the condition.
                let claim = check_ceil_claim_instance(&rule, &substitution);
                if matches!(claim, ClaimInstanceCheck::NotAdmitted) {
                    continue;
                }
                #[expect(
                    clippy::disallowed_methods,
                    reason = "the right-hand side of an unconditional ceil equation's usable instance; ceil_term_node states the definedness of the arguments, which implies that of every binding the instance's checks let through"
                )]
                let predicates = simplified_ceil_condition(
                    definition,
                    substitute_predicates(predicates, &substitution),
                );
                // The instance gives the condition: the equation is used, at run time inside the
                // run's collection, at load inside the discharge's (`crate::coverage`).
                claim.note();
                crate::coverage::note_applied(&rule.attributes.unique_id);
                return Some((
                    Arc::clone(written),
                    predicates
                        .into_iter()
                        .filter(|predicate| predicate != &Predicate::True)
                        .collect(),
                ));
            }
        }
    }
    None
}

/// Whether `rule`, a ceil equation, may state an application it matches defined: it is
/// unconditional, binds every variable of its result and its right-hand side is a predicate, the
/// ceil equations the definedness analysis uses ([`ceil_theory_condition`]). Such an equation
/// states `\ceil(lσ)` equal to its right-hand side's instance at every instance `σ` at elements,
/// so where that instance is `\top` an evaluation that reduces `lσ` to `\bottom` contradicts it
/// (`crate::path_facts::ContradictedCeilEquation`).
pub(crate) fn may_state_defined(rule: &RewriteRule) -> bool {
    ceil_equation_unread(rule).is_none()
}

/// Why the definedness analysis and the claim check do not read a ceil equation: the first clause
/// of [`may_state_defined`] it fails, in that clause's order. Each of the first three is the
/// negation of one clause on the loaded rule, so a loaded ceil equation is read by them exactly
/// where it has none ([`ceil_equation_unread`]). The last is the load's: a ceil axiom it keeps no
/// rule of, which no reader sees, so [`ceil_equation_unread`] never gives it.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum CeilEquationUnread {
    /// Its `requires` is not empty: the analysis uses only an instance with no condition left to
    /// decide.
    Conditional,
    /// Its right-hand side holds a variable its left-hand side does not bind
    /// ([`crate::rule::ComputedRuleAttributes::unbound_result_variables`]): an instance fixes no
    /// value of it.
    UnboundResultVariables,
    /// Its right-hand side is no conjunction of predicates. The load builds every ceil equation
    /// with one (`rule::internalize_axiom`), so no loaded text has this today; the clause is the
    /// readers', and is negated with the others.
    RightSideNotPredicate,
    /// Its left-hand side holds an injection `inj{A, B}` at a pair `A`, `B` the text writes no
    /// subsort for, and the load keeps no rule of it
    /// ([`BackendDefinition::unlicensed_ceil_axioms`](crate::definition::BackendDefinition::unlicensed_ceil_axioms)).
    /// The text states nothing of such an injection (kk:t413-inj-no-subsort-pair [ruling] (2)):
    /// it is a relation from `A` to sets of `B`, so `inj{A, B}(x)` may denote any element of `B`,
    /// and the axiom constrains its head there, a sentence of the text's models that no check
    /// reads.
    UnlicensedInjection,
}

/// The clause of [`may_state_defined`] that `rule`, a ceil equation, fails first, or `None` where
/// the definedness analysis and the claim check read it ([`CeilEquationUnread`]).
#[must_use]
pub fn ceil_equation_unread(rule: &RewriteRule) -> Option<CeilEquationUnread> {
    if !rule.requires.is_empty() {
        Some(CeilEquationUnread::Conditional)
    } else if !rule.computed_attributes.unbound_result_variables.is_empty() {
        Some(CeilEquationUnread::UnboundResultVariables)
    } else if !matches!(rule.rhs, RuleRhs::Predicates(_)) {
        Some(CeilEquationUnread::RightSideNotPredicate)
    } else {
        None
    }
}

/// Whether `rule`, a ceil equation, states the applications it matches defined as written: it
/// may state one defined ([`may_state_defined`]), holds no open literal, and its right-hand side
/// is `\top` (`#Ceil(l) => #Top`), with no condition that needs evaluating.
fn states_defined(rule: &RewriteRule) -> bool {
    may_state_defined(rule)
        && rule.computed_attributes.open_literals.is_empty()
        // One resting on a reading of its K text states it defined only under that reading,
        // which this observation takes none of (`RuleAttributes::rests_on_readings`).
        && !rule.attributes.rests_on_readings()
        && matches!(&rule.rhs, RuleRhs::Predicates(predicates)
            if predicates_truth(predicates) == Truth::True)
}

/// The ceil equations of `term`'s ceil theory that state `term` defined, in the theory's order:
/// each that does so as written ([`states_defined`]) with a usable instance at `term` (the
/// instances the definedness analysis uses), and the one whose instance gives the analysis its
/// condition for `term` ([`ceil_theory_condition`]) when that condition is `\top`.
///
/// The work observes and decides nothing. The written check only matches. The analysis's
/// condition is derived again as a judgement in
/// [`EvaluationMode::Proof`](crate::evaluation::EvaluationMode::Proof), as
/// [`application_owes_nothing`] derives it, so its `\top` reads no value the definition leaves
/// open and holds in every model; it takes no reading of a parameter, and what its simplification
/// notes, emits and covers is dropped.
pub(crate) fn ceil_equations_stating_defined(
    definition: &BackendDefinition,
    term: &Term,
) -> Vec<Arc<RewriteRule>> {
    let mut found = ceil_equations_stating_defined_as_written(definition, term);
    for rule in &found {
        crate::coverage::note_tie_matched(&rule.attributes.unique_id);
    }
    let (simplified, _, _) = crate::path_facts::discarded(|| {
        crate::diagnostic::discarded(|| {
            crate::coverage::collect_tie(|| {
                crate::evaluation::with_evaluation(crate::evaluation::EvaluationMode::Proof, || {
                    crate::open_point::reading_free(|| {
                        crate::instance_normal::with_scan_memo(|| {
                            ceil_theory_instance(definition, term)
                        })
                    })
                })
            })
        })
    });
    if let Some((rule, condition)) = simplified
        && only_top(&condition)
        && !found.iter().any(|kept| Arc::ptr_eq(kept, &rule))
    {
        found.push(rule);
    }
    found
}

/// The ceil equations of `term`'s ceil theory that state `term` defined as written
/// ([`states_defined`]), each with a usable instance at `term`, in the theory's order: only
/// matching.
fn ceil_equations_stating_defined_as_written(
    definition: &BackendDefinition,
    term: &Term,
) -> Vec<Arc<RewriteRule>> {
    let index = term_index(term);
    let mut found = Vec::new();
    for covered in [&index, &crate::rule::TermIndex::Variable] {
        let Some(groups) = definition.ceil_theory().get(covered) else {
            continue;
        };
        for rule in groups.values().flatten() {
            if !states_defined(rule) {
                continue;
            }
            let (_, instances) = equation_instances(definition, rule, term, &[]);
            let EquationInstances::Matched(instances) = instances else {
                continue;
            };
            let usable = instances.into_iter().any(|instance| match instance {
                Instance::Usable(substitution) => !substitution
                    .values()
                    .any(|value| crate::deferred::holds_impure_application(definition, value)),
                _ => false,
            });
            if usable {
                found.push(Arc::clone(rule));
            }
        }
        if covered == &crate::rule::TermIndex::Variable {
            break;
        }
    }
    found
}

/// The instances at `term` of the conditional ceil equations of its ceil theory, each as the
/// pair of its antecedent and right-hand side, as stated: no simplification, no equation applied
/// to the query's terms (`with_stated_ceil_conditions`).
///
/// A conditional ceil equation `\ceil(l) = q requires R` is an axiom over element variables: for
/// every valuation of its variables to elements where `R` holds, `\ceil(l)` is `q`. Its instance
/// at a matching `σ` is therefore a consequence only where every term `σ` binds to an element
/// variable denotes an element: a term may be `\bottom` (`I := X divInt Y` where `Y` is 0), and
/// there the axiom says nothing of `\ceil(lσ)`. So the antecedent is `R σ` conjoined with
/// `\ceil(v)` for each such value `v` that is not `ceil_free`, and with `\ceil(a)` for each
/// argument `a` of `term` that is not, after which `\ceil(term)` is the head's own domain at
/// defined arguments, every application being strict. The pair is
/// `(⌈v⌉… ∧ ⌈a⌉… ∧ Rσ, qσ)`: the fact `(⌈v⌉… ∧ ⌈a⌉… ∧ Rσ) ⇒ (\ceil(term) ⇔ qσ)` holds in every
/// model of the definition. It is no equivalence for `\ceil(lσ)` alone, so the solver does not
/// read it as the application's domain; it states it as a fact beside that domain
/// (`smt::functional`, `TranslationState::domain_lemmas`). The instances are those the simplifier's ceil equations enumerate
/// ([`equation_instances`]), matched only; an equation whose matching is undecided, whose result
/// has a variable its left-hand side does not bind, whose right-hand side is no predicate, or
/// that holds an open literal gives none, and neither does an instance that binds an impure
/// application (as in [`ceil_theory_condition`]), nor one whose `requires` reads
/// `requires-predicate-at-bool` or `requires-of-several-values-or` outside a default-mode scope
/// (`rule::RequiresReads::stated_symbolically`; in one, the readings are recorded).
#[cfg(any(feature = "z3", test))]
pub(crate) fn conditional_ceil_lemmas(
    definition: &BackendDefinition,
    term: &Term,
) -> Vec<(Vec<Predicate>, Vec<Predicate>)> {
    let mut lemmas = Vec::new();
    let groups = applicable_groups(definition.ceil_theory(), &term_index(term));
    for rule in groups.values().flatten() {
        if rule.requires.is_empty()
            || !rule.computed_attributes.unbound_result_variables.is_empty()
            || !matches!(rule.rhs, RuleRhs::Predicates(_))
            || !rule.computed_attributes.open_literals.is_empty()
            // A ceil claim at a hooked head that no row decides is no sentence of the theory
            // ([`ceil_claim_gate`]): it gives the solver no lemma.
            || ceil_claim_gate(definition, rule).withheld()
        {
            continue;
        }
        let (rule, instances) = equation_instances(definition, rule, term, &[]);
        let EquationInstances::Matched(instances) = instances else {
            continue;
        };
        let RuleRhs::Predicates(predicates) = &rule.rhs else {
            continue;
        };
        for instance in instances {
            let Instance::Usable(substitution) = instance else {
                continue;
            };
            if substitution
                .values()
                .any(|value| crate::deferred::holds_impure_application(definition, value))
            {
                continue;
            }
            let mut requires = Vec::new();
            let mut stated = FxHashSet::default();
            let bound = substitution
                .iter()
                .filter(|(variable, _)| variable.kind == VariableKind::Element)
                .map(|(_, value)| value);
            for value in bound.chain(crate::deferred::children(term)) {
                if !value.ceil_free() && stated.insert(value.clone()) {
                    requires.push(Predicate::Ceil(value.clone()));
                }
            }
            // The antecedent states the `requires` as its condition slot reads it, "`P` holds":
            // where that reading takes registry rows, the fact is stated only where they are
            // taken, in a default-mode scope, which records them, and is left out elsewhere
            // (`rule::RequiresReads::stated_symbolically`).
            if !rule
                .computed_attributes
                .requires_reads
                .stated_symbolically()
            {
                continue;
            }
            // So does the fact rest on the readings the equation rests on
            // (`RuleAttributes::readings_stated_symbolically`).
            if !rule.attributes.readings_stated_symbolically() {
                continue;
            }
            requires.extend(
                rule.requires
                    .instantiate(&substitution)
                    .as_written()
                    .iter()
                    .cloned(),
            );
            #[expect(
                clippy::disallowed_methods,
                reason = "a conditional ceil equation's right-hand side at a usable instance, stated as a fact under its requires; the solver's domain lemmas state the definedness of its atoms"
            )]
            let condition = substitute_predicates(predicates, &substitution);
            lemmas.push((requires, condition));
        }
    }
    lemmas
}

/// A rule or equation condition with the definedness of its Boolean terms made explicit.
///
/// A condition is a predicate over the instance, and a term in it denotes `\bottom` on an
/// instance where it is undefined. For a term `v` that is defined on every instance, the
/// equality `\equals(b, v)` is false wherever `b` is `\bottom` (the empty pattern equals no
/// element), so `\equals(b, v) = \ceil(b) /\ \equals(b, v)`, and a Boolean term `b` used as a
/// predicate means `\equals(b, true)`. The equivalence holds in every predicate context, so it is
/// applied to every such atom: `\ceil(b)`, as the `ceil_term` obligations of `b`, becomes sibling
/// conjuncts of an atom that is itself a conjunct of the condition, and is conjoined in place to an
/// atom under a negation, a disjunction, an implication, a quantifier or a `\floor`. An equality
/// with no side provably defined is left alone: `\equals(\bottom, \bottom)` is `\top`, so neither
/// side's definedness is implied there.
///
/// The result is equivalent to `conditions`. Stating it before a condition is simplified or
/// decided keeps both from answering on the instances where its terms are undefined: the
/// simplifier can reduce `b` to a value that no longer shows the partial subterm, and a solver
/// that maps a partial function to a total operation gives it a value there.
///
/// A hoisted obligation already in `known` or among the conditions (or the members of a
/// conjunction among them) is not restated, nor is an obligation in place that is a conjunct
/// beside its atom ([`nested_condition_definedness`]), so the result is a fixed point: applied
/// to its own output, as a list or as the conjunction of that list, this returns it unchanged.
/// A condition whose terms are all `ceil_free` is returned as it is after one read of the stored
/// attribute per term, and one whose partial subterms are defined by an unconditional ceil
/// equation gains only what that equation leaves undecided.
pub(crate) fn condition_definedness(
    definition: &BackendDefinition,
    conditions: Vec<Predicate>,
    known: &[Predicate],
) -> Result<Vec<Predicate>, DeferredOutcome> {
    stated_condition_definedness(definition, conditions, known, Bindings::State)
}

/// Whether [`stated_condition_definedness`] hoists the obligations of a binding's term.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Bindings {
    /// As of every other atom: the obligations are facts that stay stated when a caller
    /// eliminates the binding, as a match eliminates the state's bindings from its knowledge.
    State,
    /// Not for a conjunct `X = t` with `X` an element variable, which states `\ceil(t)` itself
    /// ([`hoist_condition_definedness`]).
    Implied,
}

fn stated_condition_definedness(
    definition: &BackendDefinition,
    conditions: Vec<Predicate>,
    known: &[Predicate],
    bindings: Bindings,
) -> Result<Vec<Predicate>, DeferredOutcome> {
    if predicates_are_ceil_free(&conditions) {
        return Ok(conditions);
    }
    let _span = measure::algorithm_span(Algorithm::BackendDefinedness);
    let mut obligations = Vec::new();
    let mut rewritten = Vec::with_capacity(conditions.len());
    for condition in &conditions {
        rewritten.push(hoist_condition_definedness(
            definition,
            condition,
            known,
            bindings,
            &mut obligations,
        )?);
    }
    if obligations.is_empty() {
        return Ok(rewritten);
    }
    let mut seen = FxHashSet::with_capacity_and_hasher(
        known.len() + rewritten.len() + obligations.len(),
        Default::default(),
    );
    seen.extend(known.iter().cloned());
    // A member of a conjunction among the conditions is a condition too, as hoisting reads it.
    let mut pending = rewritten.iter().collect::<Vec<_>>();
    while let Some(condition) = pending.pop() {
        if let Predicate::And(conjuncts) = condition {
            pending.extend(conjuncts.iter());
        }
        seen.insert(condition.clone());
    }
    let mut result = Vec::with_capacity(obligations.len() + rewritten.len());
    for obligation in obligations {
        if seen.insert(obligation.clone()) {
            result.push(obligation);
        }
    }
    result.extend(rewritten);
    Ok(result)
}

/// Whether every term of `predicates` has its stored `ceil_free` attribute, one read per term:
/// then no atom of them has a definedness obligation to state.
fn predicates_are_ceil_free(predicates: &[Predicate]) -> bool {
    predicates.iter().all(|predicate| {
        let mut free = true;
        predicate.visit_terms(&mut |term| free &= term.ceil_free());
        free
    })
}

/// The facts every instance of a pattern `t ∧ φ` satisfies (I7): `condition_definedness(φ)`
/// followed by the members of `ceil_term(t)` it lacks.
///
/// A pattern denotes `⌈t⌉ ∧ t ∧ φ`, since a term is `\bottom` where it is undefined and
/// `\bottom ∧ φ` is `\bottom`, so `⌈t⌉` holds on each of its instances. And `φ` equals
/// `condition_definedness(φ)`, so the obligations that call states are consequences of `φ` there.
/// A decision whose answer is relative to the pattern's instances (a claim applied to a proof
/// state, a condition reported together with its state) takes these as known: a stated `⌈s⌉`
/// they contain is a fact, not an open condition, and a solver that reads `⌈s⌉` as an opaque atom
/// would otherwise find a model where it fails. On an empty pattern every such answer is right.
///
/// A verdict that an instance exists (a match reported) decides them first (I7'): a member that
/// simplifies to `\bottom` means the pattern has no instance, and an assumed false fact would both
/// hide that and let the simplifier answer anything about the rest. Such a verdict takes the
/// members not among the constraints through [`knowledge_facts`] and [`UndecidedFacts::decide`],
/// and assumes only the decided residual; a search match also states the undecided residual in
/// its condition ([`crate::search::SearchMatch::constraints`]).
///
/// The result is equivalent to `pattern.constraints` on the pattern's instances. It is the
/// constraints themselves, borrowed, when the term and every constraint term are `ceil_free`, after
/// one read of the stored attribute per term.
pub(crate) fn pattern_knowledge<'a>(
    definition: &BackendDefinition,
    pattern: &'a Pattern,
) -> Cow<'a, [Predicate]> {
    // Facts are consequences of the pattern, so leaving one out only weakens what is known: a
    // definedness of the term that depends on an impure application in an operand a conditional
    // never evaluates (`crate::deferred`) is not a fact this states.
    knowledge_with_term_facts(definition, pattern, |term| {
        Ok::<_, std::convert::Infallible>(ceil_term(definition, term).unwrap_or_default())
    })
    .unwrap_or_else(|never| match never {})
}

/// [`pattern_knowledge`], or the [`DeferredOutcome`] when the definedness of the term cannot be
/// stated.
///
/// A caller that states the knowledge rather than assuming it (a search match, whose empty
/// condition says the state has an instance) cannot leave a fact of the term out: its statement
/// would then claim less than the term obliges, and an empty one would claim an instance of a
/// term that may be undefined everywhere. A failed `condition_definedness` of the constraints
/// needs no such outcome: the constraints themselves are stated, and the obligations of their
/// atoms are consequences of them.
pub(crate) fn stated_pattern_knowledge<'a>(
    definition: &BackendDefinition,
    pattern: &'a Pattern,
) -> Result<Cow<'a, [Predicate]>, DeferredOutcome> {
    knowledge_with_term_facts(definition, pattern, |term| ceil_term(definition, term))
}

/// The knowledge of `pattern`, with the facts of its term from `term_facts`.
fn knowledge_with_term_facts<'a, E>(
    definition: &BackendDefinition,
    pattern: &'a Pattern,
    term_facts: impl FnOnce(&Term) -> Result<Vec<Predicate>, E>,
) -> Result<Cow<'a, [Predicate]>, E> {
    if pattern.term.ceil_free() && predicates_are_ceil_free(&pattern.constraints) {
        return Ok(Cow::Borrowed(&pattern.constraints));
    }
    // The obligations of an atom are consequences of the atom, so where they cannot be stated
    // the constraints stand as given.
    let mut knowledge = condition_definedness(definition, pattern.constraints.clone(), &[])
        .unwrap_or_else(|_| pattern.constraints.clone());
    let mut known = knowledge.iter().cloned().collect::<FxHashSet<_>>();
    for predicate in term_facts(&pattern.term)? {
        if known.insert(predicate.clone()) {
            knowledge.push(predicate);
        }
    }
    Ok(Cow::Owned(knowledge))
}

/// The members of `knowledge` (a pattern's [`pattern_knowledge`]) that are not among its
/// `constraints`.
pub(crate) fn knowledge_facts(
    knowledge: Cow<'_, [Predicate]>,
    constraints: &[Predicate],
) -> Vec<Predicate> {
    match knowledge {
        // The knowledge of a `ceil_free` pattern is its constraints themselves.
        Cow::Borrowed(_) => Vec::new(),
        Cow::Owned(knowledge) => {
            let constraints = constraints.iter().collect::<HashSet<_>>();
            knowledge
                .into_iter()
                .filter(|fact| !constraints.contains(fact))
                .collect()
        }
    }
}

/// Facts every instance of a pattern satisfies (I7), not yet decided.
///
/// There is no view of the facts: they are taken as known only through the [`DecidedFacts`] that
/// [`Self::decide`] returns when none of them is refuted, so a verdict that an instance exists
/// cannot assume a false fact (I7').
#[must_use]
pub(crate) struct UndecidedFacts(Vec<Predicate>);

impl UndecidedFacts {
    pub(crate) fn new(facts: Vec<Predicate>) -> Self {
        Self(facts)
    }

    /// The facts of `pattern` itself: the members of its [`pattern_knowledge`] that are not
    /// among its constraints. A `ceil_free` pattern has none, found without a simplification.
    pub(crate) fn of_pattern(definition: &BackendDefinition, pattern: &Pattern) -> Self {
        Self(knowledge_facts(
            pattern_knowledge(definition, pattern),
            &pattern.constraints,
        ))
    }

    #[cfg(test)]
    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Simplify the facts with nothing assumed.
    ///
    /// A member simplified to `\bottom` is a false fact about every instance, so the pattern has
    /// no instance: [`FactsVerdict::Refuted`]. Otherwise the simplified facts without their
    /// `\top` members are the residual a decision may take as known, since they are equivalent to
    /// the facts. The decision only refutes: an undecided member stays in the residual, a fact
    /// about the pattern rather than a condition to discharge; a search match also states the
    /// undecided residual in its condition ([`crate::search::SearchMatch::constraints`]). A failed
    /// simplification leaves the facts undecided and returns them unsimplified, which is sound for
    /// the same reason. Empty facts return at once, without calling the simplifier.
    pub(crate) fn decide(
        self,
        definition: &BackendDefinition,
        options: SimplificationOptions,
        solver: &dyn SmtSolver,
    ) -> Stoppable<FactsVerdict> {
        let Self(facts) = self;
        if facts.is_empty() {
            return Ok(FactsVerdict::NotRefuted(DecidedFacts(facts)));
        }
        Ok(
            match simplify_predicates_with_solver(definition, &facts, &[], options, solver)? {
                Ok(simplified) if predicates_truth(&simplified) == Truth::False => {
                    FactsVerdict::Refuted
                }
                Ok(simplified) => FactsVerdict::NotRefuted(DecidedFacts(
                    simplified
                        .into_iter()
                        .filter(|fact| fact != &Predicate::True)
                        .collect(),
                )),
                Err(_failure) => FactsVerdict::NotRefuted(DecidedFacts(facts)),
            },
        )
    }
}

/// The outcome of [`UndecidedFacts::decide`].
#[must_use]
pub(crate) enum FactsVerdict {
    /// A fact is false: the pattern has no instance.
    Refuted,
    /// No fact is refuted; the residual may be taken as known.
    NotRefuted(DecidedFacts),
}

/// Facts of a pattern that [`UndecidedFacts::decide`] did not refute, equivalent to them on the
/// pattern's instances.
pub(crate) struct DecidedFacts(Vec<Predicate>);

impl DecidedFacts {
    /// The facts, to be taken as known by a decision on the pattern's instances.
    pub(crate) fn as_known(&self) -> &[Predicate] {
        &self.0
    }
}

/// The Boolean term an atom asserts to equal a defined value, if any.
fn condition_atom_term<'a>(
    definition: &BackendDefinition,
    predicate: &'a Predicate,
    known: &[Predicate],
) -> Option<&'a Term> {
    let defined = |term: &Term| {
        term_is_provably_defined(definition, term, |obligation| known.contains(obligation))
    };
    match predicate {
        Predicate::Term(term) => Some(term),
        Predicate::Equals(left, right) if defined(right) => Some(left),
        Predicate::Equals(left, right) if defined(left) => Some(right),
        _ => None,
    }
}

/// The definedness obligations an atom implies: those of the operand it asserts equal to a value
/// defined under `known` ([`condition_atom_term`]), which is empty wherever that operand is, so
/// wherever `known` holds the atom is `\ceil(b) /\ atom`. These are the obligations
/// [`condition_definedness`] states beside or with the atom under the same known predicates.
/// None for a predicate that is not such an atom.
pub(crate) fn atom_definedness(
    definition: &BackendDefinition,
    predicate: &Predicate,
    known: &[Predicate],
) -> Result<Vec<Predicate>, DeferredOutcome> {
    match condition_atom_term(definition, predicate, known) {
        Some(term) => ceil_term_walk(definition, term, AtCeilFree::Skip),
        None => Ok(Vec::new()),
    }
}

/// A conjunct of the condition: an atom keeps its shape and its obligations are hoisted.
///
/// With [`Bindings::Implied`], a binding `X = t` (either orientation) of an element variable
/// states no obligation of `t`:
/// it already states `\ceil(t)`, since `X` denotes an element and an equality between an element
/// and `\bottom` is false, and `\ceil(t)` implies the definedness of every subterm of `t`. This
/// holds only for a conjunct of the condition, where the binding holds wherever the condition
/// does; under a negation or a disjunction the binding may fail, and its obligations are stated
/// in place ([`nested_condition_definedness`]). A set variable may denote the empty set, so a
/// binding of one states nothing about `t`. The simplifier drops such obligations beside the
/// binding for the same reason, so a request's definedness-explicit list and the simplifier
/// agree on the binding's form ([`request_definedness`]). A pattern's knowledge keeps them
/// ([`Bindings::State`]): a match eliminates the state's bindings, and the definedness they
/// stated must stay known after that.
fn hoist_condition_definedness(
    definition: &BackendDefinition,
    predicate: &Predicate,
    known: &[Predicate],
    bindings: Bindings,
    obligations: &mut Vec<Predicate>,
) -> Result<Predicate, DeferredOutcome> {
    if let Predicate::And(conjuncts) = predicate {
        return Ok(Predicate::And(
            conjuncts
                .iter()
                .map(|conjunct| {
                    hoist_condition_definedness(definition, conjunct, known, bindings, obligations)
                })
                .collect::<Result<_, _>>()?,
        ));
    }
    if bindings == Bindings::Implied && element_binding(predicate) {
        // The obligations are implied and not stated, but a binding whose term's definedness
        // depends on an impure application in an operand a conditional does not evaluate is
        // refused as every such atom is: deciding the request reads that definedness, which
        // cannot be read without performing the effect.
        if let Some(term) = condition_atom_term(definition, predicate, known) {
            ceil_term_walk(definition, term, AtCeilFree::Skip)?;
        }
        return Ok(predicate.clone());
    }
    if let Some(term) = condition_atom_term(definition, predicate, known) {
        obligations.extend(ceil_term_walk(definition, term, AtCeilFree::Skip)?);
        return Ok(predicate.clone());
    }
    nested_condition_definedness(definition, predicate, known, None)
}

/// Whether `predicate` is an equality with an element variable as one side: a binding, which
/// states the definedness of its other side ([`hoist_condition_definedness`]).
fn element_binding(predicate: &Predicate) -> bool {
    let is_element = |term: &Term| matches!(term.kind(), TermKind::Variable(variable) if variable.kind == VariableKind::Element);
    matches!(predicate, Predicate::Equals(left, right) if is_element(left) || is_element(right))
}

/// A predicate below a connective other than a top-level conjunction: an atom becomes
/// `\ceil(b) /\ atom` in place.
///
/// `beside` are the conjuncts beside `predicate` in the conjunctions on its path below the top
/// level (each conjunction's other members, as written). Wherever the conjunction holds they
/// hold, so an obligation among them is not restated in place: the atom's definedness is then
/// stated under the same conjunction, which is what a solver needs to read the atom as K reads
/// it. They are not facts of the context: they do not show a side of an equality defined, which
/// would make the atom's rewriting depend on a sibling that may itself be rewritten. With this,
/// a definedness-explicit predicate is a fixed point of [`condition_definedness`].
fn nested_condition_definedness(
    definition: &BackendDefinition,
    predicate: &Predicate,
    known: &[Predicate],
    beside: Beside<'_>,
) -> Result<Predicate, DeferredOutcome> {
    let nested = |inner: &Predicate| {
        nested_condition_definedness(definition, inner, known, beside).map(Arc::new)
    };
    Ok(match predicate {
        Predicate::True
        | Predicate::False
        | Predicate::Ceil(_)
        | Predicate::Defined(_)
        | Predicate::Floor(_)
        | Predicate::In(..)
        | Predicate::Absent(_) => predicate.clone(),
        Predicate::Term(_) | Predicate::Equals(..) => {
            let Some(term) = condition_atom_term(definition, predicate, known) else {
                return Ok(predicate.clone());
            };
            let mut conjuncts = ceil_term_walk(definition, term, AtCeilFree::Skip)?;
            conjuncts.retain(|obligation| {
                !known.contains(obligation) && !beside_contains(beside, obligation)
            });
            if conjuncts.is_empty() {
                return Ok(predicate.clone());
            }
            conjuncts.push(predicate.clone());
            Predicate::And(conjuncts.into())
        }
        Predicate::Not(inner) => Predicate::Not(nested(inner)?),
        Predicate::Exists(variable, inner) => Predicate::Exists(
            variable.clone(),
            Arc::new(under_binder(definition, variable, inner, known, beside)?),
        ),
        Predicate::Forall(variable, inner) => Predicate::Forall(
            variable.clone(),
            Arc::new(under_binder(definition, variable, inner, known, beside)?),
        ),
        Predicate::And(inner) => Predicate::And(
            inner
                .iter()
                .enumerate()
                .map(|(position, conjunct)| {
                    let link = BesideLink {
                        conjunction: inner,
                        position,
                        outer: beside,
                    };
                    nested_condition_definedness(definition, conjunct, known, Some(&link))
                })
                .collect::<Result<_, _>>()?,
        ),
        Predicate::Or(inner) => Predicate::Or(
            inner
                .iter()
                .map(|inner| nested_condition_definedness(definition, inner, known, beside))
                .collect::<Result<_, _>>()?,
        ),
        Predicate::Implies(left, right) => Predicate::Implies(nested(left)?, nested(right)?),
        Predicate::Iff(left, right) => Predicate::Iff(nested(left)?, nested(right)?),
    })
}

/// The conjuncts beside a predicate in the conjunctions on its path, innermost first: `None`
/// outside every conjunction.
type Beside<'a> = Option<&'a BesideLink<'a>>;

/// One conjunction on the path to a predicate: its members other than the one at `position`
/// lie beside the predicate.
#[derive(Clone, Copy)]
struct BesideLink<'a> {
    conjunction: &'a [Predicate],
    /// The member on the path; `usize::MAX` when every member lies beside it.
    position: usize,
    outer: Beside<'a>,
}

/// The members of every conjunction of `beside` that lie beside the predicate it leads to.
fn beside_members<'a>(beside: Beside<'a>) -> impl Iterator<Item = &'a Predicate> {
    std::iter::successors(beside, |link| link.outer).flat_map(|link| {
        link.conjunction
            .iter()
            .enumerate()
            .filter(move |(member, _)| *member != link.position)
            .map(|(_, predicate)| predicate)
    })
}

fn beside_contains(beside: Beside<'_>, predicate: &Predicate) -> bool {
    beside_members(beside).any(|member| member == predicate)
}

/// [`nested_condition_definedness`] of `inner`, the body of a quantifier over `variable`.
///
/// A known fact or a conjunct beside the quantifier that mentions `variable` free is about the
/// variable of that name outside the quantifier, not about the one it binds, so it is set aside
/// under the binder: an obligation about the bound variable is stated even when a fact of the
/// same text holds outside.
fn under_binder(
    definition: &BackendDefinition,
    variable: &Variable,
    inner: &Predicate,
    known: &[Predicate],
    beside: Beside<'_>,
) -> Result<Predicate, DeferredOutcome> {
    let holds = |fact: &Predicate| !crate::rule::mentions_free(fact, variable);
    if known.iter().chain(beside_members(beside)).all(holds) {
        return nested_condition_definedness(definition, inner, known, beside);
    }
    let unshadowed_known = known
        .iter()
        .filter(|fact| holds(fact))
        .cloned()
        .collect::<Vec<_>>();
    let unshadowed_beside = beside_members(beside)
        .filter(|fact| holds(fact))
        .cloned()
        .collect::<Vec<_>>();
    let link = BesideLink {
        conjunction: &unshadowed_beside,
        position: usize::MAX,
        outer: None,
    };
    nested_condition_definedness(definition, inner, &unshadowed_known, Some(&link))
}

/// Why predicates have no definedness-explicit form ([`request_definedness`]).
#[derive(Debug)]
pub(crate) enum PredicateDefinednessFailure {
    /// The definedness of an operand that `#if`, `andThenBool` or `orElseBool` does not
    /// evaluate depends on an impure application (`crate::deferred`).
    Deferred(DeferredOutcome),
}

impl From<DeferredOutcome> for PredicateDefinednessFailure {
    fn from(outcome: DeferredOutcome) -> Self {
        Self::Deferred(outcome)
    }
}

impl From<PredicateDefinednessFailure> for crate::simplify::SimplificationError {
    fn from(failure: PredicateDefinednessFailure) -> Self {
        match failure {
            PredicateDefinednessFailure::Deferred(outcome) => outcome.into(),
        }
    }
}

/// A request's predicates (the constraints of a pattern a client sends, or a predicate it sends
/// alone) in definedness-explicit form: an equivalent list in which a solver that reads a
/// partial function as a total operation answers as K does wherever the predicates hold.
///
/// Two equivalences, in order. First, an equality `\equals(a, b)` of two possibly undefined terms
/// that are not both shown defined by the conjuncts beside it becomes
/// `(⌈a⌉ /\ ⌈b⌉ /\ a = b) \/ (\not ⌈a⌉ /\ \not ⌈b⌉)`, with `⌈t⌉` the
/// conjunction of `ceil_term(t)` ([`faithful_equalities`]): two terms that each denote at most
/// one element are equal exactly where both denote the same element or both denote nothing,
/// and each disjunct states the definedness of its own atoms. Then [`condition_definedness`]
/// states the definedness of every other atom where it stands, except of the term of a binding
/// `X = t` of an element variable that is a conjunct of the list, which states `\ceil(t)` itself
/// (an element is defined, and an equality with `\bottom` is false; [`Bindings::Implied`]).
/// Neither drops an instance on which a term of the predicates is undefined: under a negation
/// such an atom keeps holding there. A definedness-explicit list is a fixed point, and so is a
/// list the simplifier leaves without an obligation its bindings imply.
///
/// Instantiated definition conditions use the same equality conversion before they are
/// simplified or decided. The predicates are returned as they are, after one read of the
/// stored attribute per term, when every term is `ceil_free`.
pub(crate) fn request_definedness(
    definition: &BackendDefinition,
    predicates: Vec<Predicate>,
) -> Result<Vec<Predicate>, PredicateDefinednessFailure> {
    let faithful = faithful_conditions(definition, predicates)?;
    stated_condition_definedness(definition, faithful, &[], Bindings::Implied)
        .map_err(PredicateDefinednessFailure::Deferred)
}

/// Predicates that state facts about given terms, in definedness-explicit form: as
/// [`request_definedness`], except that the term of a binding `X = t` among them also has its
/// obligations stated where the binding stands ([`Bindings::State`]).
///
/// A binding implies `\ceil(t)`, so the two forms are equivalent; they differ in what a reader of
/// the list sees. A caller that eliminates the bindings (a request whose bindings become a
/// substitution) needs nothing beyond the implied form. A caller that inspects the list for the
/// partial calls whose domains it states (a summary's body domain, whose obligations are facts
/// about the body and are never eliminated) must see `t`'s partial calls hoisted beside the
/// binding, or it would state their domain without evidence.
#[cfg(any(feature = "z3", test))]
pub(crate) fn stated_definedness_of(
    definition: &BackendDefinition,
    predicates: Vec<Predicate>,
) -> Result<Vec<Predicate>, PredicateDefinednessFailure> {
    let faithful = faithful_conditions(definition, predicates)?;
    stated_condition_definedness(definition, faithful, &[], Bindings::State)
        .map_err(PredicateDefinednessFailure::Deferred)
}

/// State the both-empty case of equalities before any simplification may totalize a partial
/// operand. Boolean-atom obligations are left to `condition_definedness`, so the existing
/// exact ground-evaluation path need not compute them before it evaluates a Boolean term.
/// This conversion is shared by request/claim admission and instantiated axiom conditions.
pub(crate) fn faithful_conditions(
    definition: &BackendDefinition,
    predicates: Vec<Predicate>,
) -> Result<Vec<Predicate>, PredicateDefinednessFailure> {
    if predicates_are_ceil_free(&predicates) {
        return Ok(predicates);
    }
    let faithful = predicates
        .iter()
        .enumerate()
        .map(|(position, predicate)| {
            let link = BesideLink {
                conjunction: &predicates,
                position,
                outer: None,
            };
            faithful_equalities(definition, predicate, Some(&link))
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(faithful)
}

/// `predicate` with every equality of two possibly undefined terms that are not both shown
/// defined stated in its faithful form ([`request_definedness`]). A side is shown defined when
/// every `ceil_term` obligation of it is a conjunct beside the equality, as in the faithful
/// form's first disjunct, so the form is a fixed point. Keeping an equality whose both sides are
/// shown is the identity, and its translation is faithful wherever the conjunction holds, since
/// there both sides have their K values; an equality with a side defined on every instance is
/// left to [`condition_definedness`], which states the other side's definedness in place.
fn faithful_equalities(
    definition: &BackendDefinition,
    predicate: &Predicate,
    beside: Beside<'_>,
) -> Result<Predicate, PredicateDefinednessFailure> {
    let nested = |inner: &Predicate| faithful_equalities(definition, inner, beside).map(Arc::new);
    Ok(match predicate {
        Predicate::True
        | Predicate::False
        | Predicate::Term(_)
        | Predicate::Ceil(_)
        | Predicate::Defined(_)
        | Predicate::Floor(_)
        | Predicate::In(..)
        | Predicate::Absent(_) => predicate.clone(),
        Predicate::Equals(left, right) => {
            // A side is read through its `ceil_term` obligations, a term-level `\and` included:
            // `⌈l ∧ r⌉` is `⌈l⌉ ∧ ⌈r⌉` with the equality of the sides' first conjuncts, or the
            // conjunction's own `\ceil` where a side holds a set variable (`and_side`), so the
            // obligations hold exactly where the side is defined, and the first disjunct of the
            // faithful form shows its sides defined (GAP K30). `term_is_provably_defined`, which
            // the simplifier reads, takes no such term as defined, a narrower judgement.
            let shown = |term: &Term| {
                ceil_term(definition, term).is_ok_and(|obligations| {
                    obligations
                        .iter()
                        .all(|obligation| beside_contains(beside, obligation))
                })
            };
            // An equality with a side defined on every instance is an atom over the other side,
            // whose definedness `condition_definedness` states beside it, an equivalence that
            // relies on nothing else. One whose two sides are both shown defined by the conjuncts
            // beside it is kept too. Any other equality takes the faithful form, also an
            // equivalence whatever holds beside it: a side shown defined only by its neighbours
            // would leave the other side read as a total value where it is undefined, and
            // stating that side's definedness in place would rely on those neighbours.
            let defined = |term: &Term| term_is_provably_defined(definition, term, |_| false);
            if defined(left) || defined(right) || (shown(left) && shown(right)) {
                return Ok(predicate.clone());
            }
            let obligations = |term: &Term| {
                ceil_term(definition, term).map_err(PredicateDefinednessFailure::Deferred)
            };
            let (left_defined, right_defined) = (obligations(left)?, obligations(right)?);
            let conjunction = |mut members: Vec<Predicate>| {
                deduplicate(&mut members);
                if members.len() == 1 {
                    members.pop().expect("one member")
                } else {
                    Predicate::And(members.into())
                }
            };
            let mut both_defined = left_defined.clone();
            both_defined.extend(right_defined.iter().cloned());
            both_defined.push(predicate.clone());
            let neither_defined = vec![
                Predicate::Not(Arc::new(conjunction(left_defined))),
                Predicate::Not(Arc::new(conjunction(right_defined))),
            ];
            Predicate::Or(vec![conjunction(both_defined), conjunction(neither_defined)].into())
        }
        Predicate::Not(inner) => Predicate::Not(nested(inner)?),
        Predicate::Exists(variable, inner) | Predicate::Forall(variable, inner) => {
            let holds = |fact: &Predicate| !crate::rule::mentions_free(fact, variable);
            let unshadowed = beside_members(beside)
                .filter(|fact| holds(fact))
                .cloned()
                .collect::<Vec<_>>();
            let link = BesideLink {
                conjunction: &unshadowed,
                position: usize::MAX,
                outer: None,
            };
            let inner = Arc::new(faithful_equalities(definition, inner, Some(&link))?);
            match predicate {
                Predicate::Exists(..) => Predicate::Exists(variable.clone(), inner),
                _ => Predicate::Forall(variable.clone(), inner),
            }
        }
        Predicate::And(inner) => Predicate::And(
            inner
                .iter()
                .enumerate()
                .map(|(position, conjunct)| {
                    let link = BesideLink {
                        conjunction: inner,
                        position,
                        outer: beside,
                    };
                    faithful_equalities(definition, conjunct, Some(&link))
                })
                .collect::<Result<_, _>>()?,
        ),
        Predicate::Or(inner) => Predicate::Or(
            inner
                .iter()
                .map(|inner| faithful_equalities(definition, inner, beside))
                .collect::<Result<_, _>>()?,
        ),
        Predicate::Implies(left, right) => Predicate::Implies(nested(left)?, nested(right)?),
        Predicate::Iff(left, right) => Predicate::Iff(nested(left)?, nested(right)?),
    })
}

fn ceil_predicate(
    definition: &BackendDefinition,
    predicate: &Predicate,
) -> Result<Vec<Predicate>, DeferredOutcome> {
    Ok(match predicate {
        Predicate::True | Predicate::False => Vec::new(),
        Predicate::Term(term) | Predicate::Ceil(term) | Predicate::Floor(term) => {
            ceil_term(definition, term)?
        }
        Predicate::Equals(left, right) | Predicate::In(left, right) => {
            let mut obligations = ceil_term(definition, left)?;
            obligations.extend(ceil_term(definition, right)?);
            obligations
        }
        // An absence is the `\ceil` of its joined collection, whose value is a variable.
        Predicate::Absent(absence) => ceil_term(definition, absence.joined())?,
        // A deferred atom's subject is never expanded by `ceil_term`, whose decision evaluates.
        Predicate::Defined(term) => crate::deferred::deferred_obligations(definition, term)?,
        Predicate::Not(inner) | Predicate::Exists(_, inner) | Predicate::Forall(_, inner) => {
            ceil_predicate(definition, inner)?
        }
        Predicate::And(inner) | Predicate::Or(inner) => {
            let mut obligations = Vec::new();
            for predicate in inner.iter() {
                obligations.extend(ceil_predicate(definition, predicate)?);
            }
            obligations
        }
        Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
            let mut obligations = ceil_predicate(definition, left)?;
            obligations.extend(ceil_predicate(definition, right)?);
            obligations
        }
    })
}

/// The definedness obligation that `element` is not a key (`MAP.in_keys`) or an element
/// (`SET.in`) of `rest`, the rest of a map or set of `collection` that also binds `element`.
///
/// A function the definition hooks to `hook` at exactly these argument sorts states it as
/// `\not(hook(element, rest) = true)`. Without one, the obligation is the atom
/// [`Absence`]: the definedness of `element` joined to `rest`, whatever value a map entry
/// binds to it. It is a fact about `element` and `rest` alone, so a rule that only changes the
/// value bound to a key restates the obligation its left-hand side or its path already holds.
/// KORE's `\in{S1,S2}(P1:S1, P2:S1)` is no substitute: it relates two patterns of one sort,
/// while a key or element and the collection have different sorts.
fn not_in_collection(
    definition: &BackendDefinition,
    hook: &str,
    collection: KeyedCollection,
    element: &Term,
    rest: &Term,
) -> Predicate {
    let application = definition.symbols().values().find_map(|symbol| {
        (symbol.attributes.hook.as_deref() == Some(hook)
            && symbol.argument_sorts.as_slice() == [element.sort(), rest.sort()])
        .then(|| {
            Term::application(
                symbol.clone(),
                Vec::new(),
                vec![element.clone(), rest.clone()],
            )
        })
    });
    application.map_or_else(
        || Absence::predicate(collection, element.clone(), rest.clone()),
        |application| Predicate::Not(Arc::new(Predicate::Term(application))),
    )
}

fn deduplicate(predicates: &mut Vec<Predicate>) {
    let mut seen = FxHashSet::with_capacity_and_hasher(predicates.len(), Default::default());
    predicates.retain(|predicate| seen.insert(predicate.clone()));
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

    use super::*;
    use crate::open_point::{OpenPoint, ParameterReading, ReadingMode, ReadingScope};
    use crate::rewrite::{Pattern, RewriteResult, rewrite_step};
    use crate::term::Sort;

    /// The instance of a ceil equation's condition is simplified only to refine the ceil; a
    /// simplification that runs out of native stack is dismissed (the condition is kept as it is)
    /// and still counted (`stop::counting_stack_stops`).
    #[test]
    fn a_ceil_condition_that_runs_out_of_stack_is_kept_and_counted() {
        let source = r#"[] module MAIN
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            hooked-symbol subInt{}(SortInt{}, SortInt{}) : SortInt{}
                [function{}(), total{}(), hook{}("INT.sub"), smt-hook{}("-")]
            hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{}
                [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
            hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
            hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]
            symbol deep{}(SortInt{}) : SortInt{} [function{}(), total{}()]
            sort SortS{} []
            axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, \dv{SortInt{}}("0")), \top{R}())), \equals{SortInt{}, R}(deep{}(X0:SortInt{}), \and{SortInt{}}(\dv{SortInt{}}("0"), \top{SortInt{}}()))) []
            axiom{R} \implies{R}(\and{R}(\equals{SortBool{}, R}(gtInt{}(VarN:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, VarN:SortInt{}), \top{R}())), \equals{SortInt{}, R}(deep{}(X0:SortInt{}), \and{SortInt{}}(addInt{}(deep{}(subInt{}(VarN:SortInt{}, \dv{SortInt{}}("1"))), \dv{SortInt{}}("1")), \top{SortInt{}}()))) []
        endmodule []"#;
        let definition = BackendDefinition::internalize(
            &parse_definition(source).expect("the definition parses"),
            "MAIN",
        )
        .expect("the definition internalizes");
        let (condition, _) = definition
            .admit_unverified(
                &parse_pattern(
                    r#"\equals{SortBool{}, SortS{}}(eqInt{}(deep{}(\dv{SortInt{}}("100000")), \dv{SortInt{}}("100000")), \dv{SortBool{}}("true"))"#,
                )
                .expect("the condition parses"),
                &[],
            )
            .internalize_predicate()
            .expect("the condition internalizes");
        let (kept, stops) = std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(8 << 20)
                .spawn_scoped(scope, || {
                    crate::stop::with_segment_budget(0, || {
                        crate::stop::counting_stack_stops(|| {
                            simplified_ceil_condition(&definition, vec![condition.clone()])
                        })
                    })
                })
                .expect("the thread starts")
                .join()
                .expect("the simplification does not panic")
        });
        assert!(stops >= 1, "no stack stop was counted");
        assert_eq!(kept, vec![condition]);
    }

    #[test]
    fn definedness_deduplication_preserves_first_occurrence_order() {
        let sort = Sort::simple("SortS");
        let x = Term::variable(crate::term::Variable::new("X", sort));
        let y = Term::variable(crate::term::Variable::new("Y", sort));
        let first = Predicate::Ceil(x);
        let second = Predicate::Ceil(y);
        let mut predicates = vec![first.clone(), second.clone(), first.clone(), second.clone()];

        deduplicate(&mut predicates);

        assert_eq!(predicates, vec![first, second]);
    }

    /// `deduplicate` leaves an empty vector empty, so `ceil_term_walk` returns the empty vector
    /// when it emits no obligation.
    #[test]
    fn deduplicate_keeps_an_empty_vector_empty() {
        let mut predicates = Vec::new();

        deduplicate(&mut predicates);

        assert_eq!(predicates, Vec::<Predicate>::new());
    }

    /// The absorption law `ceil_term_walk` rests on: deduplicating a part of a list first
    /// changes nothing, for every split of every list of up
    /// to six members over three predicates.
    #[test]
    fn deduplicate_absorbs_a_deduplicated_part() {
        let sort = Sort::simple("SortS");
        let alphabet = ["X", "Y", "Z"]
            .map(|name| Predicate::Ceil(Term::variable(crate::term::Variable::new(name, sort))));
        let alphabet = &alphabet;
        let lists = |length: usize| {
            (0..alphabet.len().pow(length as u32)).map(move |mut code| {
                (0..length)
                    .map(|_| {
                        let member = alphabet[code % alphabet.len()].clone();
                        code /= alphabet.len();
                        member
                    })
                    .collect::<Vec<_>>()
            })
        };
        let deduplicated = |mut predicates: Vec<Predicate>| {
            deduplicate(&mut predicates);
            predicates
        };
        let mut cases = 0;
        for length in 0..=6 {
            for list in lists(length) {
                for start in 0..=length {
                    for end in start..=length {
                        let (before, rest) = list.split_at(start);
                        let (part, after) = rest.split_at(end - start);
                        let absorbed = [before, &deduplicated(part.to_vec()), after].concat();
                        assert_eq!(
                            deduplicated(absorbed),
                            deduplicated(list.clone()),
                            "{before:?} {part:?} {after:?}"
                        );
                        cases += 1;
                    }
                }
            }
        }
        assert!(cases > 10_000, "{cases}");
    }

    /// The definedness walk keeps its pending subterms on the heap, so it finds the obligations
    /// of a term of any height on a small stack: here chains of 20,000 applications on a
    /// 256 KiB thread, where a recursion per level overflowed in every build. `partial` emits
    /// its ceil at every level, in pre-order; `link` is total, so its chain is `ceil_free`, which
    /// `ceil_term` skips (in debug builds after `check_ceil_free` walked it) and the walk without
    /// the shortcut walks to the end. The chains are built and dropped on a larger thread, since
    /// dropping a term recurses over it.
    #[test]
    fn deep_terms_have_their_obligations_found_on_a_small_stack() {
        const LEVELS: usize = 20_000;
        const SMALL_STACK: usize = 256 * 1024;
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(|| {
                let definition = definition("");
                let symbol = |name: &str| {
                    let application = definition
                        .internalize_term(
                            &parse_pattern(&format!("{name}{{}}(X:SortS{{}})")).unwrap(),
                            &[],
                        )
                        .unwrap();
                    let TermKind::Application { symbol, .. } = application.kind() else {
                        panic!("{name} should be an application");
                    };
                    symbol.clone()
                };
                let leaf = definition
                    .internalize_term(&parse_pattern(r#"\dv{SortS{}}("v")"#).unwrap(), &[])
                    .unwrap();
                let chain = |name: &str| {
                    let symbol = symbol(name);
                    (0..LEVELS).fold(leaf.clone(), |term, _| {
                        Term::application(symbol.clone(), Vec::new(), vec![term])
                    })
                };
                let partial = chain("partial");
                let wrap = chain("link");
                assert!(!partial.ceil_free());
                assert!(wrap.ceil_free());
                let mut expected = Vec::with_capacity(LEVELS);
                let mut level = &partial;
                while let TermKind::Application { arguments, .. } = level.kind() {
                    expected.push(Predicate::Ceil(level.clone()));
                    level = &arguments[0];
                }
                let found = std::thread::scope(|scope| {
                    std::thread::Builder::new()
                        .stack_size(SMALL_STACK)
                        .spawn_scoped(scope, || {
                            [
                                ceil_term(&definition, &partial).unwrap(),
                                ceil_term_without_attribute(&definition, &partial).unwrap(),
                                ceil_term(&definition, &wrap).unwrap(),
                                ceil_term_without_attribute(&definition, &wrap).unwrap(),
                            ]
                        })
                        .unwrap()
                        .join()
                        .unwrap()
                });
                assert_eq!(found[0], expected);
                assert_eq!(found[1], expected);
                assert_eq!(found[2], Vec::new());
                assert_eq!(found[3], Vec::new());
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// Debug builds: the check of a skipped `ceil_free` subterm marks every node it walked, so a
    /// later skip of any of them, such as the tail of a list a recursive equation consumes one
    /// level at a time, does not walk it again; a term built over a checked one is checked only
    /// down to it.
    #[cfg(debug_assertions)]
    #[test]
    fn the_ceil_free_check_walks_each_node_once() {
        let definition = definition("");
        let wrap = |term: Term| {
            definition
                .internalize_term(&parse_pattern("link{}(X:SortS{})").unwrap(), &[])
                .map(|application| {
                    let TermKind::Application { symbol, .. } = application.kind() else {
                        panic!("link should be an application");
                    };
                    Term::application(symbol.clone(), Vec::new(), vec![term])
                })
                .unwrap()
        };
        let leaf = definition
            .internalize_term(&parse_pattern(r#"\dv{SortS{}}("v")"#).unwrap(), &[])
            .unwrap();
        let inner = wrap(wrap(leaf.clone()));
        let outer = wrap(inner.clone());
        assert!(!inner.ceil_free_checked() && !leaf.ceil_free_checked());
        assert_eq!(ceil_term(&definition, &inner).unwrap(), Vec::new());
        assert!(inner.ceil_free_checked() && leaf.ceil_free_checked());
        assert!(!outer.ceil_free_checked());
        assert_eq!(ceil_term(&definition, &outer).unwrap(), Vec::new());
        assert!(outer.ceil_free_checked());
    }

    fn definition(extra_axioms: &str) -> BackendDefinition {
        let source = r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                sort SortC{} []
                symbol wrap{}(SortS{}) : SortC{} [constructor{}(), functional{}(), injective{}()]
                symbol done{}(SortS{}) : SortC{} [constructor{}(), functional{}(), injective{}()]
                symbol link{}(SortS{}) : SortS{}
                    [function{}(), total{}(), injective{}(), no-evaluators{}()]
                symbol partial{}(SortS{}) : SortS{} [function{}()]
                axiom{} \rewrites{SortC{}}(
                    \and{SortC{}}(wrap{}(X:SortS{}), \top{SortC{}}()),
                    done{}(partial{}(X:SortS{}))
                ) [label{}("uses-partial")]
                $EXTRA
            endmodule []"#
            .replace("$EXTRA", extra_axioms);
        let syntax = parse_definition(&source).expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    /// The fold over the ceil equations of an irreducible `value-production` application
    /// (`value_production_ceil_equations`) decides a conditional one's `requires` as its
    /// condition slot reads it, "`P` holds". `\ceil(vp(X)) = \bottom requires #Top`, whose
    /// `requires` is a predicate at Bool, holds there only by `can-evaluate-to-true` of
    /// `requires-predicate-at-bool`: the written equality, `#Top` denoting `true` alone, holds
    /// nowhere. A default-mode scope takes the reading and records it, and the equation's
    /// condition is the application's definedness; a strict scope stops there, taking none, and
    /// the existence stays opaque, as with no scope, which withholds. The contrast `vq`, whose
    /// `requires` is the term `true`, reads nothing and gives the condition in every scope.
    #[test]
    fn the_fold_records_a_ceil_equation_requires_read_by_its_slot() {
        let definition = slot_read_ceil_text();
        let subject = |head: &str| slot_read_ceil_subject(&definition, head);
        let read = ParameterReading::of(
            OpenPoint::REQUIRES_PREDICATE_AT_BOOL,
            crate::open_point::CAN_EVALUATE_TO_TRUE,
        );
        let undefined = Some(vec![Predicate::False]);
        // `vp` and `vq` owe their definedness, so the fold is reached only where
        // kk:t491-anywhere-production-value's `is-value` is taken: a default-mode run takes it
        // before its first step, and the strict scope here is granted it by name, so that what
        // it stops at is the `requires`.
        let strict = || {
            ReadingScope::enter_named(
                ReadingMode::Strict,
                crate::open_point::NamedReadings::from_ids(&[
                    "kk:t491-anywhere-production-value#is-value",
                ])
                .expect("the reading id resolves"),
            )
        };

        let default = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(apply_ceil_equation(&definition, &subject("vp")), undefined);
        assert_eq!(default.readings(), [read]);
        assert_eq!(default.opened(), None);
        drop(default);

        let stopping = strict();
        assert_eq!(apply_ceil_equation(&definition, &subject("vp")), None);
        assert!(!stopping.readings().contains(&read));
        assert_eq!(
            stopping.opened(),
            Some(OpenPoint::REQUIRES_PREDICATE_AT_BOOL.into())
        );
        drop(stopping);

        assert_eq!(apply_ceil_equation(&definition, &subject("vp")), None);

        for opened in 0..3 {
            let scope = match opened {
                0 => Some(ReadingScope::enter(ReadingMode::Default)),
                1 => Some(strict()),
                _ => None,
            };
            assert_eq!(
                apply_ceil_equation(&definition, &subject("vq")),
                undefined,
                "{opened}"
            );
            if let Some(scope) = scope {
                assert!(!scope.readings().contains(&read), "{opened}");
                assert_eq!(scope.opened(), None, "{opened}");
            }
        }
    }

    /// The conditional ceil lemmas the solver is given beside an application's domain
    /// (`conditional_ceil_lemmas`) state `\ceil(vp(z)) <=> \bottom` under the `requires` as its
    /// condition slot reads it, `#Top` holding: a fact only under `can-evaluate-to-true` of
    /// `requires-predicate-at-bool`. A default-mode scope states it and records the reading; a
    /// strict scope and no scope leave it out, which only weakens what a query knows, so neither
    /// stops. The contrast `vq`'s lemma, under the term `true`, is stated in every scope and
    /// reads nothing.
    #[test]
    fn a_conditional_ceil_lemma_whose_requires_reads_a_row_is_stated_only_where_it_is_read() {
        let definition = slot_read_ceil_text();
        let read = ParameterReading::of(
            OpenPoint::REQUIRES_PREDICATE_AT_BOOL,
            crate::open_point::CAN_EVALUATE_TO_TRUE,
        );
        for (head, opened, stated, recorded) in [
            ("vp", Some(ReadingMode::Default), 1, true),
            ("vp", Some(ReadingMode::Strict), 0, false),
            ("vp", None, 0, false),
            ("vq", Some(ReadingMode::Default), 1, false),
            ("vq", Some(ReadingMode::Strict), 1, false),
            ("vq", None, 1, false),
        ] {
            let subject = slot_read_ceil_subject(&definition, head);
            let scope = opened.map(ReadingScope::enter);
            let lemmas = conditional_ceil_lemmas(&definition, &subject);
            assert_eq!(lemmas.len(), stated, "{head} {opened:?}: {lemmas:?}");
            if let Some(scope) = scope {
                assert_eq!(
                    scope.readings().contains(&read),
                    recorded,
                    "{head} {opened:?}"
                );
                assert_eq!(scope.opened(), None, "{head} {opened:?}");
            }
        }
    }

    /// hookless-token-beyond-regex: a ceil equation listing a reading of its K text
    /// (`kRustAxiomReadings`, `RuleAttributes::frontend_readings`), `\ceil(vr(X)) = \bottom
    /// requires true`, states its instance only under `element`. The fold applies it in a
    /// default-mode scope and records the reading; a strict scope stops there and the existence
    /// stays opaque, as with no scope. Its conditional ceil lemma is stated only in a default-mode
    /// scope, which records the reading; elsewhere it is left out without stopping.
    #[test]
    fn a_ceil_equation_listing_a_reading_is_folded_and_stated_only_where_it_is_taken() {
        let source = r#"[]
            module MAIN
                sort SortNat{} []
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol vr{}(SortNat{}) : SortNat{} [anywhere{}(), value-production{}()]
                axiom{R} \implies{R}(
                    \equals{SortBool{}, R}(\dv{SortBool{}}("true"), \dv{SortBool{}}("true")),
                    \equals{R, R}(\ceil{SortNat{}, R}(vr{}(X:SortNat{})), \bottom{R}())
                ) [label{}("ceil-vr"),
                   kRustAxiomReadings{}("hookless-token-beyond-regex", "element")]
            endmodule []"#;
        let definition = BackendDefinition::internalize(
            &parse_definition(source).expect("definition should parse"),
            "MAIN",
        )
        .expect("definition should internalize");
        let subject = slot_read_ceil_subject(&definition, "vr");
        let element = crate::open_point::HOOKLESS_TOKEN_ELEMENT;
        let named = |mode| {
            ReadingScope::enter_named(
                mode,
                crate::open_point::NamedReadings::from_ids(&[
                    "kk:t491-anywhere-production-value#is-value",
                ])
                .expect("the reading id resolves"),
            )
        };

        let default = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(
            apply_ceil_equation(&definition, &subject),
            Some(vec![Predicate::False])
        );
        assert!(default.readings().contains(&element));
        drop(default);
        let stopping = named(ReadingMode::Strict);
        assert_eq!(apply_ceil_equation(&definition, &subject), None);
        assert!(!stopping.readings().contains(&element));
        assert_eq!(
            stopping.opened(),
            Some(OpenPoint::HOOKLESS_TOKEN_BEYOND_REGEX.into())
        );
        drop(stopping);
        assert_eq!(apply_ceil_equation(&definition, &subject), None);

        for (opened, stated) in [
            (Some(ReadingMode::Default), 1),
            (Some(ReadingMode::Strict), 0),
            (None, 0),
        ] {
            let scope = opened.map(ReadingScope::enter);
            let lemmas = conditional_ceil_lemmas(&definition, &subject);
            assert_eq!(lemmas.len(), stated, "{opened:?}: {lemmas:?}");
            if let Some(scope) = scope {
                assert_eq!(
                    scope.readings().contains(&element),
                    stated == 1,
                    "{opened:?}"
                );
                assert_eq!(scope.opened(), None, "{opened:?}");
            }
        }
    }

    /// `vp(z())` or `vq(z())` of [`slot_read_ceil_text`].
    fn slot_read_ceil_subject(definition: &BackendDefinition, head: &str) -> Term {
        definition
            .internalize_term(
                &parse_pattern(&format!("{head}{{}}(z{{}}())")).unwrap(),
                &[],
            )
            .unwrap()
    }

    /// Two plain `value-production` heads, each with one conditional ceil equation stating its
    /// application undefined: `vp`'s under `#Top`, a predicate at Bool, `vq`'s under the term
    /// `true`. Axioms of the text: a ceil claim at a head no hook carries is withheld
    /// (`ceil_claim_gate`).
    fn slot_read_ceil_text() -> BackendDefinition {
        let source = r#"[]
            module MAIN
                sort SortNat{} []
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol vp{}(SortNat{}) : SortNat{} [anywhere{}(), value-production{}()]
                symbol vq{}(SortNat{}) : SortNat{} [anywhere{}(), value-production{}()]
                axiom{R} \implies{R}(
                    \equals{SortBool{}, R}(\top{SortBool{}}(), \dv{SortBool{}}("true")),
                    \equals{R, R}(\ceil{SortNat{}, R}(vp{}(X:SortNat{})), \bottom{R}())
                ) [label{}("ceil-vp")]
                axiom{R} \implies{R}(
                    \equals{SortBool{}, R}(\dv{SortBool{}}("true"), \dv{SortBool{}}("true")),
                    \equals{R, R}(\ceil{SortNat{}, R}(vq{}(X:SortNat{})), \bottom{R}())
                ) [label{}("ceil-vq")]
            endmodule []"#;
        BackendDefinition::internalize(
            &parse_definition(source).expect("definition should parse"),
            "MAIN",
        )
        .expect("definition should internalize")
    }

    /// An unconditional ceil equation whose result has a variable its left-hand side does not
    /// bind states `\ceil(partial(X)) = \equals(X, Z)` for every `Z`; matching fixes no value
    /// for `Z`, so the static analysis does not use it and keeps the opaque obligation, as with
    /// no equation. A bound equation of the same shape is used, the control.
    #[test]
    fn an_unbound_ceil_equation_is_not_used_by_the_static_analysis() {
        let ceil = |result: &str| {
            let definition = definition(&format!(
                r#"axiom{{R, Q}} \implies{{R}}(\top{{R}}(),
                    \equals{{Q, R}}(\ceil{{SortS{{}}, Q}}(partial{{}}(X:SortS{{}})),
                        \and{{Q}}({result}, \top{{Q}}())))
                    [label{{}}("ceil-partial")]"#
            ));
            let subject = definition
                .internalize_term(
                    &parse_pattern(r#"partial{}(\dv{SortS{}}("v"))"#).unwrap(),
                    &[],
                )
                .unwrap();
            (ceil_term(&definition, &subject).unwrap(), subject)
        };
        let (unbound, subject) = ceil(r#"\equals{SortS{}, Q}(X:SortS{}, Z:SortS{})"#);
        assert_eq!(unbound, vec![Predicate::Ceil(subject)]);
        let (bound, _) = ceil(r#"\equals{SortS{}, Q}(X:SortS{}, X:SortS{})"#);
        assert!(
            !bound
                .iter()
                .any(|predicate| matches!(predicate, Predicate::Ceil(_))),
            "{bound:?}"
        );
    }

    /// `ceil_term` of `subject` under the definition with one unconditional ceil equation
    /// `\ceil(lhs) = result`, carrying the extra KORE `attributes`.
    fn ceil_under_equation(
        lhs: &str,
        result: &str,
        attributes: &str,
        subject: &str,
    ) -> Vec<Predicate> {
        let definition = definition(&format!(
            r#"axiom{{R, Q}} \implies{{R}}(\top{{R}}(),
                \equals{{Q, R}}(\ceil{{SortS{{}}, Q}}({lhs}),
                    \and{{Q}}({result}, \top{{Q}}())))
                [label{{}}("ceil-equation"){attributes}]"#
        ));
        let subject = definition
            .internalize_term(&parse_pattern(subject).unwrap(), &[])
            .unwrap();
        ceil_term(&definition, &subject).unwrap()
    }

    fn internalized(source: &str) -> Term {
        definition("")
            .internalize_term(&parse_pattern(source).unwrap(), &[])
            .unwrap()
    }

    /// A `concrete` attribute limits the instances the evaluator uses the equation on to those
    /// that bind its variables to concrete terms. The static analysis is the evaluator's
    /// definedness, so it uses the same instances: `partial(Y)` keeps its opaque obligation,
    /// as the simplifier keeps `\ceil(partial(Y))`, and `partial("v")` takes the equation.
    #[test]
    fn the_static_analysis_uses_only_the_instances_a_concreteness_attribute_admits() {
        let equation = |subject| {
            ceil_under_equation(
                "partial{}(X:SortS{})",
                r#"\equals{SortS{}, Q}(X:SortS{}, \dv{SortS{}}("v"))"#,
                ", concrete{}()",
                subject,
            )
        };
        let symbolic = "partial{}(Y:SortS{})";
        assert_eq!(
            equation(symbolic),
            vec![Predicate::Ceil(internalized(symbolic))]
        );
        let concrete = equation(r#"partial{}(\dv{SortS{}}("v"))"#);
        assert!(
            !concrete
                .iter()
                .any(|predicate| matches!(predicate, Predicate::Ceil(_))),
            "{concrete:?}"
        );
    }

    /// An equation over an element variable `X` states its result for every element; at a set
    /// pattern `@S` it would give the union of `\equals(s, "v")` over the elements `s` of `@S`,
    /// which `\equals(@S, "v")` is not. The instance binding `X` to `@S` is not used, and the
    /// application keeps its opaque obligation beside `\ceil(@S)`.
    #[test]
    fn the_static_analysis_does_not_bind_an_element_variable_to_a_set_pattern() {
        let subject = "partial{}(@S:SortS{})";
        let found = ceil_under_equation(
            "partial{}(X:SortS{})",
            r#"\equals{SortS{}, Q}(X:SortS{}, \dv{SortS{}}("v"))"#,
            "",
            subject,
        );
        assert_eq!(
            found,
            vec![
                Predicate::Ceil(internalized(subject)),
                Predicate::Ceil(internalized("@S:SortS{}")),
            ]
        );
    }

    /// `\ceil(X) = \top` over an element variable holds, since every element is defined, but
    /// its instance at `partial("v")` is `\ceil(partial("v")) = \ceil(partial("v")) /\ \top`:
    /// the definedness of the binding is the very obligation sought. Neither the static analysis
    /// nor the simplifier uses that instance: both keep the opaque `\ceil(partial("v"))`,
    /// instead of reading the instance as "defined" or rewriting the subject to itself.
    #[test]
    fn an_instance_whose_binding_is_the_subject_gives_its_ceil_no_condition() {
        let subject = r#"partial{}(\dv{SortS{}}("v"))"#;
        let opaque = vec![Predicate::Ceil(internalized(subject))];
        assert_eq!(
            ceil_under_equation("X:SortS{}", r"\top{Q}()", "", subject),
            opaque
        );
        let definition = definition(
            r#"axiom{R, Q} \implies{R}(\top{R}(),
                \equals{Q, R}(\ceil{SortS{}, Q}(X:SortS{}), \and{Q}(\top{Q}(), \top{Q}())))
                [simplification{}(), label{}("ceil-equation")]"#,
        );
        let simplified = simplify_predicates_with_solver(
            &definition,
            &opaque,
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        );
        assert!(
            matches!(&simplified, Ok(Ok(predicates)) if predicates == &opaque),
            "{simplified:?}"
        );
    }

    fn rewrite_rule(definition: &BackendDefinition) -> &Arc<RewriteRule> {
        definition
            .rewrite_theory()
            .values()
            .flat_map(|groups| groups.values())
            .flatten()
            .next()
            .map(|stored| &stored.rule)
            .expect("rewrite rule should be indexed")
    }

    /// `condition_definedness` over `partial{}(X)`, which has no ceil equation, so its
    /// obligation is `\ceil(partial{}(X))`.
    #[test]
    fn condition_definedness_states_the_ceil_of_each_boolean_atom() {
        let definition = definition("");
        let parse = |source| {
            definition
                .internalize_term(&parse_pattern(source).unwrap(), &[])
                .unwrap()
        };
        let partial_x = parse("partial{}(X:SortS{})");
        let partial_y = parse("partial{}(Y:SortS{})");
        let value = parse(r#"\dv{SortS{}}("v")"#);
        let x = parse("X:SortS{}");
        let ceil_x = Predicate::Ceil(partial_x.clone());
        let ceil_y = Predicate::Ceil(partial_y.clone());
        let equals_x = Predicate::Equals(partial_x.clone(), value.clone());
        let equals_y = Predicate::Equals(value.clone(), partial_y.clone());

        // A top-level atom: its obligation is hoisted as a sibling conjunct, before the
        // conditions, with either side of the equality as the defined one.
        assert_eq!(
            condition_definedness(&definition, vec![equals_x.clone(), equals_y.clone()], &[])
                .unwrap(),
            vec![
                ceil_x.clone(),
                ceil_y.clone(),
                equals_x.clone(),
                equals_y.clone()
            ]
        );
        // A conjunction at the top is still a conjunction of the condition.
        assert_eq!(
            condition_definedness(
                &definition,
                vec![Predicate::And(vec![equals_x.clone()].into())],
                &[]
            )
            .unwrap(),
            vec![
                ceil_x.clone(),
                Predicate::And(vec![equals_x.clone()].into())
            ]
        );
        // A known obligation, or one the condition already states, is not restated.
        assert_eq!(
            condition_definedness(
                &definition,
                vec![equals_x.clone()],
                std::slice::from_ref(&ceil_x)
            )
            .unwrap(),
            vec![equals_x.clone()]
        );
        assert_eq!(
            condition_definedness(&definition, vec![ceil_x.clone(), equals_x.clone()], &[])
                .unwrap(),
            vec![ceil_x.clone(), equals_x.clone()]
        );
        // Under a negation or a disjunction the obligation is conjoined in place: hoisting it
        // would change the meaning, since `\not \equals(\bottom, v)` holds.
        let negated = Predicate::Not(Arc::new(equals_x.clone()));
        assert_eq!(
            condition_definedness(&definition, vec![negated], &[]).unwrap(),
            vec![Predicate::Not(Arc::new(Predicate::And(
                vec![ceil_x.clone(), equals_x.clone()].into()
            )))]
        );
        let disjunction = Predicate::Or(vec![equals_x.clone(), equals_y.clone()].into());
        assert_eq!(
            condition_definedness(&definition, vec![disjunction], &[]).unwrap(),
            vec![Predicate::Or(
                vec![
                    Predicate::And(vec![ceil_x.clone(), equals_x.clone()].into()),
                    Predicate::And(vec![ceil_y.clone(), equals_y.clone()].into()),
                ]
                .into()
            )]
        );
        // A known fact about `X` is about the free `X`, not about the `X` a quantifier binds:
        // under `\exists X` the obligation is stated although the same text is known outside.
        let binder = crate::term::Variable::new("X", Sort::simple("SortS"));
        let body = Arc::new(equals_x.clone());
        let stated = Arc::new(Predicate::And(
            vec![ceil_x.clone(), equals_x.clone()].into(),
        ));
        for (quantified, expected) in [
            (
                Predicate::Exists(binder.clone(), body.clone()),
                Predicate::Exists(binder.clone(), stated.clone()),
            ),
            (
                Predicate::Forall(binder.clone(), body),
                Predicate::Forall(binder.clone(), stated),
            ),
        ] {
            assert_eq!(
                condition_definedness(&definition, vec![quantified], std::slice::from_ref(&ceil_x))
                    .unwrap(),
                vec![expected]
            );
        }
        // An equality with no provably defined side implies neither side's definedness
        // (`\equals(\bottom, \bottom)` is `\top`), and a condition over defined terms has none
        // to state.
        let undecided = Predicate::Equals(partial_x.clone(), partial_y.clone());
        let defined = Predicate::Equals(x, value);
        for condition in [undecided, defined, ceil_x.clone()] {
            assert_eq!(
                condition_definedness(&definition, vec![condition.clone()], &[]).unwrap(),
                vec![condition]
            );
        }
    }

    /// A map and a set over an opaque rest, with a partial function on keys; `membership`
    /// declares further symbols. The set's sort is no library Set (its element is at `SortKey`),
    /// and the total element symbol `setItem` has its F1 sentence written, as a kompiled text
    /// writes it, so a set's element owes only its own definedness
    /// (`SetSortKind::element_open_point`). Keys and values carry a hook the backend does not know, so
    /// their literals of different texts are distinct values, as the tests read them.
    fn collection_definition(membership: &str) -> BackendDefinition {
        let source = r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-sort SortKey{} [hook{}("BOX.Box"), hasDomainValues{}()]
                hooked-sort SortValue{} [hook{}("BOX.Box"), hasDomainValues{}()]
                sort SortState{} []
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKey{}, SortValue{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                hooked-sort SortSet{}
                    [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
                hooked-symbol setUnit{}() : SortSet{}
                    [function{}(), total{}(), hook{}("SET.unit")]
                hooked-symbol setItem{}(SortKey{}) : SortSet{}
                    [function{}(), total{}(), hook{}("SET.element")]
                axiom{R} \exists{R}(Val:SortSet{}, \equals{SortSet{}, R}(Val:SortSet{}, setItem{}(K:SortKey{}))) []
                hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{}
                    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}()]
                symbol pick{}(SortKey{}) : SortKey{} [function{}()]
                symbol state{}(SortMap{}, SortSet{}) : SortState{} [constructor{}()]
                $MEMBERSHIP
            endmodule []"#
            .replace("$MEMBERSHIP", membership);
        let syntax = parse_definition(&source).expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    /// `ceil_term` of the state holding `map` and `set`, after the definedness of `pick(K)`.
    fn collection_obligations(
        definition: &BackendDefinition,
        map: &str,
        set: &str,
    ) -> (Vec<Predicate>, Predicate) {
        let state = format!("state{{}}({map}, {set})");
        let term = definition
            .internalize_term(&parse_pattern(&state).unwrap(), &[])
            .unwrap();
        let pick = definition
            .internalize_term(&parse_pattern("pick{}(K:SortKey{})").unwrap(), &[])
            .unwrap();
        (ceil_term(definition, &term).unwrap(), Predicate::Ceil(pick))
    }

    /// `action` in a default-mode reading scope, and the readings its steps took there.
    ///
    /// [`collection_definition`]'s `SortSet` declares its element at `SortKey`, not `KItem`, so
    /// it is no library Set (`SetSortKind::Other`): the absences and disequalities that state a
    /// set's definedness there are the reading `hook-carries` of hook-at-declared-sort, which
    /// only such a scope takes, recording it ([`hook_carries`]).
    fn in_default_mode<R>(action: impl FnOnce() -> R) -> (R, Vec<ParameterReading>) {
        let scope = ReadingScope::enter(ReadingMode::Default);
        let result = action();
        (result, scope.readings())
    }

    /// The reading `hook-carries` of hook-at-declared-sort, as a scope records it.
    fn hook_carries() -> Vec<ParameterReading> {
        vec![ParameterReading::of(
            OpenPoint::HOOK_AT_DECLARED_SORT,
            crate::open_point::HOOK_CARRIES,
        )]
    }

    fn internal(definition: &BackendDefinition, source: &str) -> Term {
        definition
            .internalize_term(&parse_pattern(source).unwrap(), &[])
            .unwrap()
    }

    /// The map and the set collections of [`collection_definition`].
    fn keyed_collections(definition: &BackendDefinition) -> (KeyedCollection, KeyedCollection) {
        let map = internal(
            definition,
            "mapConcat{}(mapItem{}(K:SortKey{}, V:SortValue{}), M:SortMap{})",
        );
        let set = internal(
            definition,
            "setConcat{}(setItem{}(K:SortKey{}), S:SortSet{})",
        );
        let (
            TermKind::Map {
                definition: map, ..
            },
            TermKind::Set {
                definition: set, ..
            },
        ) = (map.kind(), set.kind())
        else {
            panic!("a map and a set");
        };
        (
            KeyedCollection::Map(map.clone()),
            KeyedCollection::Set(set.clone()),
        )
    }

    fn absence(
        definition: &BackendDefinition,
        collection: &KeyedCollection,
        key: &str,
        rest: &str,
    ) -> Predicate {
        Absence::predicate(
            collection.clone(),
            internal(definition, key),
            internal(definition, rest),
        )
    }

    /// GAP K18: in a request's definedness-explicit form, a conjunct `X = t`, `X` an element
    /// variable, states `\ceil(t)` itself, so none of `t`'s obligations is hoisted for it, in
    /// either orientation and inside a top-level conjunction. The same term beside a value, the
    /// binding under a negation, a binding of a set variable (which may denote the empty set),
    /// and another conjunct over `t` still state them, and so does a pattern's knowledge
    /// (`condition_definedness`), whose bindings a match eliminates.
    #[test]
    fn a_binding_of_an_element_variable_states_its_terms_definedness_itself() {
        let definition = definition("");
        let parse = |source| {
            definition
                .internalize_term(&parse_pattern(source).unwrap(), &[])
                .unwrap()
        };
        let partial_y = parse("partial{}(Y:SortS{})");
        let x = parse("X:SortS{}");
        let set_x = Term::variable(Variable::set("@X", partial_y.sort()));
        let value = parse(r#"\dv{SortS{}}("v")"#);
        let ceil_y = Predicate::Ceil(partial_y.clone());
        let binds = Predicate::Equals(x.clone(), partial_y.clone());
        let bound = Predicate::Equals(partial_y.clone(), x);
        let stated =
            |predicates: Vec<Predicate>| request_definedness(&definition, predicates).unwrap();

        assert_eq!(stated(vec![binds.clone()]), vec![binds.clone()]);
        assert_eq!(stated(vec![bound.clone()]), vec![bound.clone()]);
        let conjunction = Predicate::And(vec![binds.clone()].into());
        assert_eq!(stated(vec![conjunction.clone()]), vec![conjunction]);
        // A pattern's knowledge keeps the binding's obligation as a fact.
        assert_eq!(
            condition_definedness(&definition, vec![binds.clone()], &[]).unwrap(),
            vec![ceil_y.clone(), binds.clone()]
        );
        // Not a binding: an equality with a value.
        let equals_value = Predicate::Equals(partial_y.clone(), value.clone());
        assert_eq!(
            stated(vec![equals_value.clone()]),
            vec![ceil_y.clone(), equals_value]
        );
        // A set variable's equality is an equality of two possibly undefined sides: its faithful
        // form states the definedness of each.
        let binds_set = Predicate::Equals(set_x, partial_y.clone());
        let faithful = stated(vec![binds_set.clone()]);
        assert_ne!(faithful, vec![binds_set], "{faithful:?}");
        assert!(format!("{faithful:?}").contains("Ceil("), "{faithful:?}");
        // Under a negation the binding may fail, so its obligation is stated in place.
        let negated = Predicate::Not(Arc::new(binds.clone()));
        assert_eq!(
            stated(vec![negated]),
            vec![Predicate::Not(Arc::new(Predicate::And(
                vec![ceil_y.clone(), binds.clone()].into()
            )))]
        );
        // Another conjunct over `t` keeps its own obligation, which is the same fact.
        let wrapped = Predicate::Equals(parse("wrap{}(partial{}(Y:SortS{}))"), value);
        assert_eq!(
            stated(vec![binds.clone(), wrapped.clone()]),
            vec![ceil_y, binds, wrapped]
        );
    }

    /// Without a membership function, a key's absence from the rest of its map, and an
    /// element's absence from the rest of its set, is one atom about the key and the rest: the
    /// entry's value does not occur in it, and it is a fixed point of predicate simplification.
    #[test]
    fn absence_from_an_opaque_rest_is_one_atom_whatever_the_value() {
        let definition = collection_definition("");
        let (map, set) = keyed_collections(&definition);
        let set_source = "setConcat{}(setItem{}(pick{}(K:SortKey{})), S:SortSet{})";
        let map_source = "mapConcat{}(mapItem{}(pick{}(K:SortKey{}), V:SortValue{}), M:SortMap{})";
        let ((obligations, pick), readings) =
            in_default_mode(|| collection_obligations(&definition, map_source, set_source));
        assert_eq!(readings, hook_carries());
        let expected = vec![
            pick,
            absence(&definition, &map, "pick{}(K:SortKey{})", "M:SortMap{}"),
            absence(&definition, &set, "pick{}(K:SortKey{})", "S:SortSet{}"),
        ];
        assert_eq!(obligations, expected);
        assert!(
            expected[1..]
                .iter()
                .all(|atom| matches!(atom, Predicate::Absent(_)))
        );
        let ((other_value, _), _) = in_default_mode(|| {
            collection_obligations(
                &definition,
                r#"mapConcat{}(mapItem{}(pick{}(K:SortKey{}), \dv{SortValue{}}("1")), M:SortMap{})"#,
                set_source,
            )
        });
        assert_eq!(other_value, expected);

        let (simplified, _) = in_default_mode(|| {
            simplify_predicates_with_solver(
                &definition,
                &obligations,
                &[],
                SimplificationOptions::default(),
                &NoSolver,
            )
            .unwrap()
            .unwrap()
        });
        assert_eq!(simplified, obligations);

        // Work that takes no reading states none of `hook-carries`: under `dedup` the set is
        // defined where its element is in its rest too, so the set's own definedness stays one
        // opaque `\ceil`, beside its element's. So does the map's: `SortMap`'s element is at
        // `SortKey`, where K's text states no concatenation (kk:t207-hook-result-sort (7)).
        let (withheld, _) = collection_obligations(&definition, map_source, set_source);
        assert!(withheld.contains(&expected[0]), "{withheld:?}");
        assert!(!withheld.contains(&expected[1]), "{withheld:?}");
        assert!(!withheld.contains(&expected[2]), "{withheld:?}");
        for source in [map_source, set_source] {
            assert!(
                withheld.contains(&Predicate::Ceil(internal(&definition, source))),
                "{withheld:?}"
            );
        }
        // The cause contrast: at the library's Map K's text states the concatenation
        // (kk:t36-map-concat), and the absence is stated with no reading.
        let library = library_collections_definition();
        let library_source = "mapConcat{}(mapItem{}(K:SortKItem{}, V:SortKItem{}), M:SortMap{})";
        assert_eq!(
            ceil_term(&library, &internal(&library, library_source)).unwrap(),
            vec![absence(
                &library,
                &library_map(&library),
                "K:SortKItem{}",
                "M:SortMap{}"
            )]
        );
    }

    /// Two entries over one rest: one absence per entry, each from the rest alone, beside the
    /// keys' disequality. The map is the library's (`library_collections_definition`), whose
    /// concatenation K's text states (kk:t36-map-concat), so work that takes no reading states
    /// all three. (Moved from `collection_definition`'s `SortMap`, whose element is at
    /// `SortKey`: there K's text states no concatenation (kk:t207-hook-result-sort (7)) and
    /// such work leaves the map one opaque `\ceil`.)
    #[test]
    fn each_entry_beside_an_opaque_rest_has_its_own_absence_obligation() {
        let definition = library_collections_definition();
        let map = library_map(&definition);
        let source = r#"mapConcat{}(mapConcat{}(mapItem{}(A:SortKItem{}, V:SortKItem{}),
            mapItem{}(B:SortKItem{}, W:SortKItem{})), M:SortMap{})"#;
        let obligations = ceil_term(&definition, &internal(&definition, source)).unwrap();
        assert_eq!(
            obligations,
            vec![
                Predicate::Not(Arc::new(Predicate::Equals(
                    internal(&definition, "A:SortKItem{}"),
                    internal(&definition, "B:SortKItem{}")
                ))),
                absence(&definition, &map, "A:SortKItem{}", "M:SortMap{}"),
                absence(&definition, &map, "B:SortKItem{}", "M:SortMap{}"),
            ]
        );
    }

    /// The library Map of [`library_collections_definition`], as a keyed collection.
    fn library_map(definition: &BackendDefinition) -> KeyedCollection {
        let map = internal(
            definition,
            "mapConcat{}(mapItem{}(K:SortKItem{}, V:SortKItem{}), M:SortMap{})",
        );
        let TermKind::Map {
            definition: map, ..
        } = map.kind()
        else {
            panic!("a map: {map:?}");
        };
        KeyedCollection::Map(map.clone())
    }

    /// A membership function at exactly the key (or element) and collection sorts states the
    /// absence as its negation.
    #[test]
    fn a_membership_function_states_absence_from_an_opaque_rest() {
        let definition = collection_definition(
            r#"hooked-symbol inKeys{}(SortKey{}, SortMap{}) : SortBool{}
                    [function{}(), total{}(), hook{}("MAP.in_keys")]
                hooked-symbol inSet{}(SortKey{}, SortSet{}) : SortBool{}
                    [function{}(), total{}(), hook{}("SET.in")]"#,
        );
        // The set's absence is `hook-carries`' at this `SortSet` (`in_default_mode`).
        let ((obligations, _), readings) = in_default_mode(|| {
            collection_obligations(
                &definition,
                "mapConcat{}(mapItem{}(K:SortKey{}, V:SortValue{}), M:SortMap{})",
                "setConcat{}(setItem{}(K:SortKey{}), S:SortSet{})",
            )
        });
        assert_eq!(readings, hook_carries());
        let not_member = |source: &str| {
            Predicate::Not(Arc::new(Predicate::Term(
                definition
                    .internalize_term(&parse_pattern(source).unwrap(), &[])
                    .unwrap(),
            )))
        };
        assert_eq!(
            obligations,
            vec![
                not_member("inKeys{}(K:SortKey{}, M:SortMap{})"),
                not_member("inSet{}(K:SortKey{}, S:SortSet{})"),
            ]
        );
    }

    /// Once its rest is a collection with entries, an absence is decided through them: false
    /// when they bind the key, the absences of the key and of theirs from their own rest when
    /// they do not, and no obligation over a unit. The map cases are at the library's Map,
    /// whose concatenation K's text states (kk:t36-map-concat), with no reading. (Moved from
    /// `collection_definition`'s `SortMap`, whose element is at `SortKey`, where K's text states
    /// no concatenation, kk:t207-hook-result-sort (7).)
    #[test]
    fn an_absence_is_decided_through_the_entries_of_its_rest() {
        let library = library_collections_definition();
        let map = library_map(&library);
        let definition = collection_definition("");
        let (_, set) = keyed_collections(&definition);
        let simplified_in = |definition: &BackendDefinition, predicate: Predicate| {
            simplify_predicates_with_solver(
                definition,
                &[predicate],
                &[],
                SimplificationOptions::default(),
                &NoSolver,
            )
            .unwrap()
            .unwrap()
        };
        let simplified = |predicate: Predicate| simplified_in(&definition, predicate);
        let one = r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))"#;
        let two = r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2"))"#;
        let map_rest = |key: &str| {
            format!("mapConcat{{}}(mapItem{{}}({key}, W:SortKItem{{}}), N:SortMap{{}})")
        };
        let a = r#"\dv{SortKey{}}("a")"#;
        let b = r#"\dv{SortKey{}}("b")"#;
        let set_rest = |key: &str| format!("setConcat{{}}(setItem{{}}({key}), T:SortSet{{}})");

        assert_eq!(
            simplified_in(&library, absence(&library, &map, one, &map_rest(one))),
            vec![Predicate::False]
        );
        assert_eq!(
            simplified_in(&library, absence(&library, &map, one, &map_rest(two))),
            vec![
                absence(&library, &map, one, "N:SortMap{}"),
                absence(&library, &map, two, "N:SortMap{}"),
            ]
        );
        assert_eq!(
            simplified_in(&library, absence(&library, &map, one, "mapUnit{}()")),
            Vec::<Predicate>::new()
        );

        // `SortSet`'s element is declared at `SortKey`, not `KItem`, so it is no library Set
        // (`SetSortKind::Other`): a set holding `a` twice is the open point kk:t207, not
        // `\bottom`, and the absence that would build it is not decided.
        assert!(matches!(
            simplify_predicates_with_solver(
                &definition,
                &[absence(&definition, &set, a, &set_rest(a))],
                &[],
                SimplificationOptions::default(),
                &NoSolver,
            )
            .unwrap(),
            Err(crate::simplify::SimplificationError::OpenPoint { points, .. })
                if points == crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT
        ));
        // The absences of `a` and `b` from `T` are `hook-carries`' at this sort: a default-mode
        // scope takes it, recording it. Work that takes no reading leaves the definedness of
        // the joined set one opaque `\ceil`: under `dedup` that set is defined whatever `T`
        // holds.
        let (decomposed, readings) =
            in_default_mode(|| simplified(absence(&definition, &set, a, &set_rest(b))));
        assert_eq!(
            decomposed,
            vec![
                absence(&definition, &set, a, "T:SortSet{}"),
                absence(&definition, &set, b, "T:SortSet{}"),
            ]
        );
        assert_eq!(readings, hook_carries());
        let joined = format!("setConcat{{}}(setItem{{}}({a}), {})", set_rest(b));
        assert_eq!(
            simplified(absence(&definition, &set, a, &set_rest(b))),
            vec![Predicate::Ceil(internal(&definition, &joined))]
        );
        assert_eq!(
            simplified(absence(&definition, &set, a, "setUnit{}()")),
            Vec::<Predicate>::new()
        );
    }

    /// An absence prints as a pattern the standalone verifier accepts, `\exists V. \ceil(K |->
    /// V R)` for a map and `\ceil(SetItem(K) R)` for a set, and that pattern reads back as the
    /// same atom. A map's binder is named apart from the variables of the key and the rest, and
    /// a rest with entries of its own is kept apart from the key's entry. A set whose rest has
    /// elements of its own is stated as the plain `\ceil` of the joined set, which reads back
    /// as itself.
    #[test]
    fn an_absence_prints_as_a_verified_pattern_that_reads_back_as_itself() {
        let definition = collection_definition("");
        let (map, set) = keyed_collections(&definition);
        let state = Sort::simple("SortState");
        let atoms = [
            absence(&definition, &map, "pick{}(K:SortKey{})", "M:SortMap{}"),
            absence(
                &definition,
                &map,
                "K:SortKey{}",
                "mapConcat{}(mapItem{}(J:SortKey{}, Value-bbinder0:SortValue{}), M:SortMap{})",
            ),
            absence(&definition, &map, "K:SortKey{}", "mapUnit{}()"),
            absence(&definition, &set, "pick{}(K:SortKey{})", "S:SortSet{}"),
        ];
        let Predicate::Absent(spelled_apart) = &atoms[1] else {
            panic!("a map absence is an atom");
        };
        assert_eq!(
            spelled_apart.binder().map(|binder| binder.name.to_string()),
            Some("Value!binder1".to_owned())
        );
        let set_over_elements = absence(
            &definition,
            &set,
            "K:SortKey{}",
            "setConcat{}(setItem{}(J:SortKey{}), S:SortSet{})",
        );
        assert!(matches!(set_over_elements, Predicate::Ceil(_)));
        for predicate in atoms.iter().chain([&set_over_elements]) {
            let printed = crate::externalize::predicate_pattern(predicate, &state);
            let read = definition
                .verify_standalone_pattern(&printed, &[])
                .unwrap_or_else(|error| panic!("{printed:?} does not verify: {error}"))
                .internalize_predicate()
                .unwrap_or_else(|error| panic!("{printed:?} does not internalize: {error}"))
                .0;
            assert_eq!(&read, predicate, "{printed:?}");
        }
    }

    #[test]
    fn nested_partial_definedness_exposes_child_obligations_to_simplification() {
        let definition = definition("");
        let parse = |source| {
            definition
                .internalize_term(&parse_pattern(source).unwrap(), &[])
                .unwrap()
        };
        let child = parse("partial{}(X:SortS{})");
        let parent = parse("partial{}(partial{}(X:SortS{}))");
        let parent_ceil = Predicate::Ceil(parent);
        let child_ceil = Predicate::Ceil(child);

        // Applications are strict in each argument. A defined outer application and an
        // undefined inner application describe no state, even without an SMT solver.
        let contradictory = simplify_predicates_with_solver(
            &definition,
            &[
                parent_ceil.clone(),
                Predicate::Not(Arc::new(child_ceil.clone())),
            ],
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        );
        assert_eq!(contradictory, Ok(Ok(vec![Predicate::False])));

        let consistent = simplify_predicates_with_solver(
            &definition,
            &[parent_ceil, child_ceil],
            &[],
            SimplificationOptions::default(),
            &NoSolver,
        )
        .unwrap()
        .unwrap();
        assert!(!consistent.contains(&Predicate::False));
        assert!(!consistent.is_empty());
    }

    #[test]
    fn ceil_equations_discharge_partial_rhs_obligations() {
        let definition = definition(
            r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{R, R}(
                    \ceil{SortS{}, R}(partial{}(X:SortS{})),
                    \top{R}()
                )
            ) [label{}("partial-defined")]
            "#,
        );
        let rule = rewrite_rule(&definition);

        assert!(rule.computed_attributes.definedness_discharged);
        assert!(rule.computed_attributes.undefined_symbols.is_empty());
    }

    #[test]
    fn unresolved_partial_rhs_becomes_a_definedness_constraint() {
        let definition = definition("");
        let subject = definition
            .internalize_term(
                &parse_pattern(r#"wrap{}(\dv{SortS{}}("value"))"#).unwrap(),
                &[],
            )
            .unwrap();
        let mut fresh = crate::fresh::FreshCounter::default();
        // The right-hand side's sub-case where it has no value is not shown empty, so the step
        // reads rule-blocks-with-undefined-result there (by finality: no other rule applies),
        // which a default-mode run does; with no reading scope it would stop there.
        let _scope = ReadingScope::enter(ReadingMode::Default);

        let RewriteResult::Branch {
            branches,
            remainder: None,
            trivial,
            ..
        } = rewrite_step(
            &definition,
            &Pattern {
                term: subject,
                constraints: Vec::new(),
            },
            &mut fresh,
        )
        .expect("no stop is armed")
        else {
            panic!("the symbolic definedness branch should be retained");
        };
        let [applied] = branches.as_slice() else {
            panic!("one candidate: {branches:?}");
        };
        assert_eq!(applied.unique_id, "uses-partial");
        let [ceil @ Predicate::Ceil(term)] = applied.pattern.constraints.as_slice() else {
            panic!("the candidate carries the obligation: {applied:?}");
        };
        assert!(
            matches!(term.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == "partial")
        );
        // The instances where the obligation fails are the carried entry's.
        let [entry] = trivial.as_slice() else {
            panic!("one carried entry: {trivial:?}");
        };
        assert_eq!(entry.kind, crate::rewrite::TrivialKind::Carried);
        assert_eq!(entry.undefined, Predicate::Not(Arc::new(ceil.clone())));
    }

    #[test]
    fn simplifies_an_instantiated_rhs_before_checking_definedness() {
        let definition = definition(
            r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    partial{}(X:SortS{}),
                    \and{SortS{}}(X:SortS{}, \top{SortS{}}())
                )
            ) [label{}("evaluate-partial"), simplification{}()]
            "#,
        );
        let subject = definition
            .internalize_term(
                &parse_pattern(r#"wrap{}(\dv{SortS{}}("value"))"#).unwrap(),
                &[],
            )
            .unwrap();
        let mut fresh = crate::fresh::FreshCounter::default();

        let RewriteResult::Finished(applied) = rewrite_step(
            &definition,
            &Pattern {
                term: subject,
                constraints: Vec::new(),
            },
            &mut fresh,
        )
        .expect("no stop is armed") else {
            panic!("evaluated RHS should be defined");
        };
        assert_eq!(
            applied.pattern.term,
            definition
                .internalize_term(
                    &parse_pattern(r#"done{}(\dv{SortS{}}("value"))"#).unwrap(),
                    &[]
                )
                .unwrap()
        );
    }

    #[test]
    fn lhs_definedness_assumptions_cancel_identical_rhs_obligations() {
        let source = r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                symbol partial{}(SortS{}) : SortS{} [function{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(partial{}(X:SortS{}), \top{SortS{}}()),
                    partial{}(X:SortS{})
                ) [label{}("preserved")]
            endmodule []"#;
        let syntax = parse_definition(source).unwrap();
        let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();

        assert!(
            rewrite_rule(&definition)
                .computed_attributes
                .undefined_symbols
                .is_empty()
        );
    }

    /// `divInt` (`INT.tdiv`, partial) with the ceil equation
    /// `⌈divInt(I1, I2)⌉ = (neInt(I2, 0) = true)`, and the total `gtInt`, `plusInt` and `neInt`,
    /// over the hooked `SortInt` and `SortBool`.
    fn division_definition() -> BackendDefinition {
        let syntax = parse_definition(&DIVISION_TEXT.replace("$EXTRA", ""))
            .expect("the division definition parses");
        BackendDefinition::internalize(&syntax, "MAIN")
            .expect("the division definition internalizes")
    }

    /// [`division_definition`]'s text, with `$EXTRA` for further sentences.
    const DIVISION_TEXT: &str = r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-symbol divInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.tdiv"), smt-hook{}("div")]
                hooked-symbol plusInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
                hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
                hooked-symbol neInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.ne"), smt-hook{}("distinct")]
                axiom{R} \implies{R}(\top{R}(), \equals{R, R}(
                    \ceil{SortInt{}, R}(divInt{}(I1:SortInt{}, I2:SortInt{})),
                    \and{R}(
                        \equals{SortBool{}, R}(
                            neInt{}(I2:SortInt{}, \dv{SortInt{}}("0")),
                            \dv{SortBool{}}("true")),
                        \top{R}())))
                    [label{}("ceil-div"), simplification{}()]
                hooked-symbol powInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.pow"), smt-hook{}("^")]
                hooked-symbol geInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.ge"), smt-hook{}(">=")]
                hooked-symbol leInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.le"), smt-hook{}("<=")]
                hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
                hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]
                hooked-symbol notBool{}(SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.not"), smt-hook{}("not")]
                hooked-symbol orBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.or"), smt-hook{}("or")]
                hooked-symbol minusInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.sub"), smt-hook{}("-")]
                hooked-symbol minInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.min"), smt-hook{}("int_min")]
                hooked-symbol maxInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.max"), smt-hook{}("int_max")]
                axiom{R} \implies{R}(\top{R}(), \equals{R, R}(
                    \ceil{SortInt{}, R}(powInt{}(I1:SortInt{}, I2:SortInt{})),
                    \and{R}(
                        \equals{SortBool{}, R}(
                            orBool{}(
                                geInt{}(I2:SortInt{}, \dv{SortInt{}}("0")),
                                eqInt{}(I1:SortInt{}, \dv{SortInt{}}("1"))),
                            \dv{SortBool{}}("true")),
                        \top{R}())))
                    [label{}("ceil-pow")]
                $EXTRA
            endmodule []"#;

    /// An equation `head(X, Y) = rhs` of a `total` head, under `requires` (a predicate, `\top`
    /// for none) and with `ensures` (`\top` for none), over [`division_definition`]'s symbols.
    fn total_equation(head: &str, requires: &str, rhs: &str, ensures: &str) -> String {
        format!(
            r#"symbol {head}{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
                axiom{{R}} \implies{{R}}(
                    \and{{R}}({requires}, \and{{R}}(
                        \in{{SortInt{{}}, R}}(X0:SortInt{{}}, X:SortInt{{}}),
                        \and{{R}}(\in{{SortInt{{}}, R}}(Y0:SortInt{{}}, Y:SortInt{{}}), \top{{R}}()))),
                    \equals{{SortInt{{}}, R}}(
                        {head}{{}}(X0:SortInt{{}}, Y0:SortInt{{}}),
                        \and{{SortInt{{}}}}({rhs}, {ensures})))
                    [label{{}}("{head}-eq")]"#
        )
    }

    /// `X /Int Y` under `requires Y =/=Int 0` owes the hook's domain the ceil equation at the
    /// hooked `divInt` states, which the `requires` states: the equation gives every instance
    /// where it applies a value. So it does under `requires Y >Int 0`, which is not one of the
    /// `requires`' atoms but implies it (the integer bounds leave `Y` no integer beside
    /// `Y =/=Int 0` false). Under no `requires` it is not shown; an `ensures` that is a
    /// `requires` atom holds, and one that is not is not decided.
    ///
    /// `X ^Int Y` owes `Y >=Int 0 orBool X ==Int 1`, the condition the ceil equation at the
    /// hooked `powInt` states, an axiom of the text here (no `simplification`): as a claim it
    /// would be withheld, since no host-domain row states INT.pow's domain (its negative
    /// exponents are an open point, kk:t202), and this case is about the `requires`. `0 <=Int Y`, `notBool (Y <Int 0)` and `Y >=Int 0` each imply it,
    /// by the integer readers asking nothing, so each equation is shown, which also shows the
    /// walk answered no open point and rested on no reading; `Y >=Int -1`, a weaker bound, and
    /// `X >=Int 0`, a bound on the other variable, do not, and the report names the obligation
    /// as one the `requires` does not imply.
    #[test]
    fn an_equation_gives_a_value_where_its_requires_states_the_obligations() {
        let ne = r#"\equals{SortBool{}, R}(neInt{}(Y:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true"))"#;
        let gt = r#"\equals{SortBool{}, R}(gtInt{}(Y:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true"))"#;
        let gt_sort = gt.replace("SortBool{}, R", "SortBool{}, SortInt{}");
        let top = r"\top{R}()";
        let top_int = r"\top{SortInt{}}()";
        let quotient = "divInt{}(X:SortInt{}, Y:SortInt{})";
        let sum = "plusInt{}(X:SortInt{}, Y:SortInt{})";
        let power = "powInt{}(X:SortInt{}, Y:SortInt{})";
        let power_by_difference_from_min =
            "powInt{}(X:SortInt{}, minusInt{}(Y:SortInt{}, minInt{}(Y:SortInt{}, X:SortInt{})))";
        let power_by_difference_from_max =
            "powInt{}(X:SortInt{}, minusInt{}(Y:SortInt{}, maxInt{}(Y:SortInt{}, X:SortInt{})))";
        let power_by_max_with_zero =
            r#"powInt{}(X:SortInt{}, maxInt{}(Y:SortInt{}, \dv{SortInt{}}("0")))"#;
        let holds = |term: &str| {
            format!(r#"\equals{{SortBool{{}}, R}}({term}, \dv{{SortBool{{}}}}("true"))"#)
        };
        let zero = r#"\dv{SortInt{}}("0")"#;
        let le = holds(&format!("leInt{{}}({zero}, Y:SortInt{{}})"));
        let not_lt = holds(&format!("notBool{{}}(ltInt{{}}(Y:SortInt{{}}, {zero}))"));
        let ge = holds(&format!("geInt{{}}(Y:SortInt{{}}, {zero})"));
        let ge_minus_one = holds(r#"geInt{}(Y:SortInt{}, \dv{SortInt{}}("-1"))"#);
        let ge_other = holds(&format!("geInt{{}}(X:SortInt{{}}, {zero})"));
        let not_implied = "owed powInt INT.pow requires-does-not-imply";
        // Each case with whether it is shown, and the report of why not
        // (`equation_value_not_shown`): the cause, and for an obligation left the application
        // owing it, its hook and what the `requires` states of it.
        let cases = [
            ("tq", ne, quotient, top_int.to_owned(), true, "-"),
            ("tr", gt, quotient, top_int.to_owned(), true, "-"),
            (
                "ts",
                top,
                quotient,
                top_int.to_owned(),
                false,
                "owed divInt INT.tdiv no-requires",
            ),
            ("te", gt, sum, gt_sort.clone(), true, "-"),
            (
                "tf",
                top,
                sum,
                gt_sort.clone(),
                false,
                "ensures-not-among-requires",
            ),
            ("pa", le.as_str(), power, top_int.to_owned(), true, "-"),
            ("pb", not_lt.as_str(), power, top_int.to_owned(), true, "-"),
            ("pc", ge.as_str(), power, top_int.to_owned(), true, "-"),
            (
                "pd",
                ge_minus_one.as_str(),
                power,
                top_int.to_owned(),
                false,
                not_implied,
            ),
            (
                "pe",
                ge_other.as_str(),
                power,
                top_int.to_owned(),
                false,
                not_implied,
            ),
            (
                "pf",
                top,
                power,
                top_int.to_owned(),
                false,
                "owed powInt INT.pow no-requires",
            ),
            // No `requires`: an exponent the range facts make at least 0 alone (`INT.min` at
            // most each operand, `INT.max` at least each), and a contrast at most 0.
            (
                "pg",
                top,
                power_by_difference_from_min,
                top_int.to_owned(),
                true,
                "-",
            ),
            (
                "ph",
                top,
                power_by_max_with_zero,
                top_int.to_owned(),
                true,
                "-",
            ),
            (
                "pi",
                top,
                power_by_difference_from_max,
                top_int.to_owned(),
                false,
                "owed powInt INT.pow no-requires",
            ),
        ];
        let equations: String = cases
            .iter()
            .map(|(head, requires, rhs, ensures, _, _)| {
                total_equation(head, requires, rhs, ensures)
            })
            .collect::<Vec<_>>()
            .join("\n");
        let source = DIVISION_TEXT.replace("$EXTRA", &equations);
        let syntax = parse_definition(&source).expect("the equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the equations' text loads");
        for (head, _, _, _, gives, why) in cases {
            let rule = definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| {
                    matches!(rule.lhs.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == head)
                })
                .unwrap_or_else(|| panic!("{head}'s equation is loaded"));
            assert_eq!(definition.equation_gives_a_value(rule), gives, "{head}");
            let reported = match definition.equation_value_not_shown(rule) {
                None => "-".to_owned(),
                Some(ValueNotShown::Owed(owed)) => owed
                    .iter()
                    .map(|owed| {
                        let (symbol, hook) = owed.owed_by.clone().unwrap_or_default();
                        format!(
                            "owed {symbol} {} {}",
                            hook.unwrap_or_default(),
                            owed.requires.name()
                        )
                    })
                    .collect::<Vec<_>>()
                    .join("; "),
                Some(other) => other.name().to_owned(),
            };
            assert_eq!(reported, why, "{head}");
        }
    }

    /// The backend hooks' domains (`builtin::HOST_HOOK_DOMAINS`) at symbols no ceil equation
    /// speaks of: `INT.tdiv`, `INT.shl`, the comparison `FLOAT.eq` and `FLOAT.min`, which has no
    /// row, over the hooked sorts, with the total comparisons the conditions are read by.
    const HOOK_DOMAIN_TEXT: &str = r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
                hooked-symbol divInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.tdiv"), smt-hook{}("div")]
                hooked-symbol shlInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.shl")]
                hooked-symbol eqFloat{}(SortFloat{}, SortFloat{}) : SortBool{}
                    [function{}(), hook{}("FLOAT.eq")]
                hooked-symbol minFloat{}(SortFloat{}, SortFloat{}) : SortFloat{}
                    [function{}(), hook{}("FLOAT.min")]
                hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
                hooked-symbol geInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.ge"), smt-hook{}(">=")]
                hooked-symbol neInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.ne"), smt-hook{}("distinct")]
                $EXTRA
            endmodule []"#;

    /// An equation `head(X, Y) = rhs` of a `total` head with arguments of `argument` and result of
    /// `result`, under `requires` (`\top{R}()` for none), with no `ensures`.
    fn sorted_equation(
        head: &str,
        argument: &str,
        result: &str,
        requires: &str,
        rhs: &str,
    ) -> String {
        format!(
            r#"symbol {head}{{}}({argument}{{}}, {argument}{{}}) : {result}{{}} [function{{}}(), total{{}}()]
                axiom{{R}} \implies{{R}}(
                    \and{{R}}({requires}, \and{{R}}(
                        \in{{{argument}{{}}, R}}(X0:{argument}{{}}, X:{argument}{{}}),
                        \and{{R}}(\in{{{argument}{{}}, R}}(Y0:{argument}{{}}, Y:{argument}{{}}), \top{{R}}()))),
                    \equals{{{result}{{}}, R}}(
                        {head}{{}}(X0:{argument}{{}}, Y0:{argument}{{}}),
                        \and{{{result}{{}}}}({rhs}, \top{{{result}{{}}}}())))
                    [label{{}}("{head}-eq")]"#
        )
    }

    /// A backend hook's row is read by the existence walk where no ceil equation states the
    /// domain. `X /Int Y` owes `Y =/=Int 0` (kk:t31-int-division), which `requires Y =/=Int 0`
    /// states and `requires Y >Int 0` implies by the integer readers; with no `requires`, or under
    /// `Y >=Int 0`, which admits 0, it stays owed, named by the division. At a literal divisor the
    /// condition is decided: `X /Int 2` owes nothing. `X <<Int Y` owes `Y >=Int 0`
    /// (kk:t200-int-shift-log2), shown under `requires Y >Int 0` and owed with none. The Float
    /// comparison `X ==Float Y` owes nothing (kk:t144-float-comparisons, a Bool under both
    /// readings), where `minFloat(X, Y)`, which differs only in its hook, one no settled entry
    /// gives a domain, stays owed.
    #[test]
    fn a_backend_hooks_domain_row_is_read_by_the_existence_walk() {
        let holds = |term: &str| {
            format!(r#"\equals{{SortBool{{}}, R}}({term}, \dv{{SortBool{{}}}}("true"))"#)
        };
        let zero = r#"\dv{SortInt{}}("0")"#;
        let ne = holds(&format!("neInt{{}}(Y:SortInt{{}}, {zero})"));
        let gt = holds(&format!("gtInt{{}}(Y:SortInt{{}}, {zero})"));
        let ge = holds(&format!("geInt{{}}(Y:SortInt{{}}, {zero})"));
        let top = r"\top{R}()".to_owned();
        let quotient = "divInt{}(X:SortInt{}, Y:SortInt{})";
        let shift = "shlInt{}(X:SortInt{}, Y:SortInt{})";
        let int =
            |head: &'static str, requires: &str, rhs: &str, gives: bool, why: &'static str| {
                (
                    head,
                    sorted_equation(head, "SortInt", "SortInt", requires, rhs),
                    gives,
                    why,
                )
            };
        let cases = [
            int("qa", &ne, quotient, true, "-"),
            int("qb", &gt, quotient, true, "-"),
            int(
                "qc",
                &top,
                quotient,
                false,
                "owed divInt INT.tdiv no-requires",
            ),
            int(
                "qd",
                &ge,
                quotient,
                false,
                "owed divInt INT.tdiv requires-does-not-imply",
            ),
            int(
                "qe",
                &top,
                r#"divInt{}(X:SortInt{}, \dv{SortInt{}}("2"))"#,
                true,
                "-",
            ),
            int("sa", &gt, shift, true, "-"),
            int("sb", &top, shift, false, "owed shlInt INT.shl no-requires"),
            (
                "fa",
                sorted_equation(
                    "fa",
                    "SortFloat",
                    "SortBool",
                    &top,
                    "eqFloat{}(X:SortFloat{}, Y:SortFloat{})",
                ),
                true,
                "-",
            ),
            (
                "fb",
                sorted_equation(
                    "fb",
                    "SortFloat",
                    "SortFloat",
                    &top,
                    "minFloat{}(X:SortFloat{}, Y:SortFloat{})",
                ),
                false,
                "owed minFloat FLOAT.min no-requires",
            ),
        ];
        let equations = cases
            .iter()
            .map(|(_, equation, _, _)| equation.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &equations);
        let syntax = parse_definition(&source).expect("the equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the equations' text loads");
        for (head, _, gives, why) in cases {
            let rule = definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| {
                    matches!(rule.lhs.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == head)
                })
                .unwrap_or_else(|| panic!("{head}'s equation is loaded"));
            assert_eq!(definition.equation_gives_a_value(rule), gives, "{head}");
            let reported = match definition.equation_value_not_shown(rule) {
                None => "-".to_owned(),
                Some(ValueNotShown::Owed(owed)) => owed
                    .iter()
                    .map(|owed| {
                        let (symbol, hook) = owed.owed_by.clone().unwrap_or_default();
                        format!(
                            "owed {symbol} {} {}",
                            hook.unwrap_or_default(),
                            owed.requires.name()
                        )
                    })
                    .collect::<Vec<_>>()
                    .join("; "),
                Some(other) => other.name().to_owned(),
            };
            assert_eq!(reported, why, "{head}");
        }
    }

    /// The String hooks of [`HOOK_DOMAIN_TEXT`]'s companions: `chrChar`, `ordChar` and
    /// `Base2String`, none `total`, with the total `lengthString` and `<Int` their rows' conditions
    /// are read by.
    const STRING_HOOKS: &str = r#"
        hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
        hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{}
            [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
        hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
            [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]
        hooked-symbol chrChar{}(SortInt{}) : SortString{}
            [function{}(), hook{}("STRING.chr")]
        hooked-symbol ordChar{}(SortString{}) : SortInt{}
            [function{}(), hook{}("STRING.ord")]
        hooked-symbol base2String{}(SortInt{}, SortInt{}) : SortString{}
            [function{}(), hook{}("STRING.base2string")]
        hooked-symbol lengthString{}(SortString{}) : SortInt{}
            [function{}(), total{}(), hook{}("STRING.length")]"#;

    /// What [`BackendDefinition::equation_value_not_shown`] reports of `rule`: `-` for nothing,
    /// each obligation's symbol, hook and why its `requires` does not show it, or the reason's
    /// name.
    fn not_shown_report(definition: &BackendDefinition, rule: &RewriteRule) -> String {
        match definition.equation_value_not_shown(rule) {
            None => "-".to_owned(),
            Some(ValueNotShown::Owed(owed)) => owed
                .iter()
                .map(|owed| {
                    let (symbol, hook) = owed.owed_by.clone().unwrap_or_default();
                    format!(
                        "owed {symbol} {} {}",
                        hook.unwrap_or_default(),
                        owed.requires.name()
                    )
                })
                .collect::<Vec<_>>()
                .join("; "),
            Some(other) => other.name().to_owned(),
        }
    }

    /// The rows of `STRING.chr`, `STRING.ord` and `STRING.base2string` are read by the existence
    /// walk. `chrChar(X)` has a value at every code point's number, 0 to 1114111, and none
    /// elsewhere (kk:t174-chr-off-range), with a surrogate's number, 55296 to 57343, open
    /// (kk:t712-chrchar-surrogate): under `0 <= X < 128` it owes nothing, and no reading is taken,
    /// the path being off the surrogates; under `X >= 0` alone it stays owed, as it does under
    /// `0 <= X < 1114112`, which reaches the surrogates. `chrChar(65)` owes nothing, and
    /// `chrChar(-1)`, a number that is no code point's, has no value. `ordChar(S)` has a value
    /// exactly at a string of length 1 (t174 (4), kk:t713-string-code-point-above-255): owed with
    /// no `requires`, shown under `lengthString(S) ==Int 1`, nothing owed at `"a"` and no value
    /// at `"ab"`. `Base2String(I, N)` has a value at every `I`, a negative one included, exactly
    /// at a radix `2 <= N < 37` (kk:t466-string-int-conversions-off-syntax (6), (7)): shown
    /// under that bound, owed under `N >= 2` alone, no value at radix 1 and none owed at radix 2.
    /// Each verdict is the same in a default-mode run and in a strict one, and neither takes or
    /// stops at a reading.
    #[test]
    fn the_string_conversion_rows_are_read_by_the_existence_walk() {
        let holds = |term: &str| {
            format!(r#"\equals{{SortBool{{}}, R}}({term}, \dv{{SortBool{{}}}}("true"))"#)
        };
        let int = |value: &str| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
        let both = |left: String, right: String| format!(r"\and{{R}}({left}, {right})");
        let top = r"\top{R}()".to_owned();
        let x_from = |low: &str| holds(&format!("geInt{{}}(X:SortInt{{}}, {})", int(low)));
        let x_below = |high: &str| holds(&format!("ltInt{{}}(X:SortInt{{}}, {})", int(high)));
        let y_from = holds(&format!("geInt{{}}(Y:SortInt{{}}, {})", int("2")));
        let y_below = holds(&format!("ltInt{{}}(Y:SortInt{{}}, {})", int("37")));
        let one_long = holds(&format!(
            "eqInt{{}}(lengthString{{}}(X:SortString{{}}), {})",
            int("1")
        ));
        let chr = |requires: &str, rhs: &str, gives: bool, why: &'static str| {
            (
                sorted_equation("HEAD", "SortInt", "SortString", requires, rhs),
                gives,
                why,
            )
        };
        let ord = |requires: &str, rhs: &str, gives: bool, why: &'static str| {
            (
                sorted_equation("HEAD", "SortString", "SortInt", requires, rhs),
                gives,
                why,
            )
        };
        let x_chr = "chrChar{}(X:SortInt{})";
        let x_ord = "ordChar{}(X:SortString{})";
        let radix = |n: &str| format!("base2String{{}}(X:SortInt{{}}, {n})");
        let cases = [
            (
                "ca",
                chr(&both(x_from("0"), x_below("128")), x_chr, true, "-"),
            ),
            (
                "cb",
                chr(
                    &x_from("0"),
                    x_chr,
                    false,
                    // Two obligations: the bound `X < 1114112` and the span conjunct
                    // `\not(55296 <= X < 57344) \/ defined`, neither implied by `X >= 0`.
                    "owed chrChar STRING.chr requires-does-not-imply; \
                     owed chrChar STRING.chr requires-does-not-imply",
                ),
            ),
            (
                "cc",
                chr(
                    &both(x_from("0"), x_below("1114112")),
                    x_chr,
                    false,
                    "owed chrChar STRING.chr requires-does-not-imply",
                ),
            ),
            (
                "cd",
                chr(&top, &format!("chrChar{{}}({})", int("65")), true, "-"),
            ),
            (
                "ce",
                chr(
                    &top,
                    &format!("chrChar{{}}({})", int("-1")),
                    false,
                    // The one conjunct `-1 >= 0`, false: no value.
                    "owed chrChar STRING.chr no-requires",
                ),
            ),
            ("oa", ord(&one_long, x_ord, true, "-")),
            (
                "ob",
                // The two bounds `1 <= lengthString(S)` and `lengthString(S) < 2`.
                ord(
                    &top,
                    x_ord,
                    false,
                    "owed ordChar STRING.ord no-requires; owed ordChar STRING.ord no-requires",
                ),
            ),
            (
                "oc",
                ord(&top, r#"ordChar{}(\dv{SortString{}}("a"))"#, true, "-"),
            ),
            (
                "od",
                ord(
                    &top,
                    r#"ordChar{}(\dv{SortString{}}("ab"))"#,
                    false,
                    // The one conjunct `lengthString("ab") < 2`, false: no value.
                    "owed ordChar STRING.ord no-requires",
                ),
            ),
            (
                "ba",
                chr(
                    &both(y_from.clone(), y_below),
                    &radix("Y:SortInt{}"),
                    true,
                    "-",
                ),
            ),
            (
                "bb",
                chr(
                    &y_from,
                    &radix("Y:SortInt{}"),
                    false,
                    "owed base2String STRING.base2string requires-does-not-imply",
                ),
            ),
            // The one conjunct `1 >= 2`, false: no value.
            (
                "bc",
                chr(
                    &top,
                    &radix(&int("1")),
                    false,
                    "owed base2String STRING.base2string no-requires",
                ),
            ),
            ("bd", chr(&top, &radix(&int("2")), true, "-")),
        ];
        let equations = cases
            .iter()
            .map(|(head, (equation, _, _))| equation.replace("HEAD", head))
            .collect::<Vec<_>>()
            .join("\n");
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &format!("{STRING_HOOKS}\n{equations}"));
        let syntax = parse_definition(&source).expect("the equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the equations' text loads");
        let mut wrong = Vec::new();
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let run = ReadingScope::enter(mode);
            for (head, (_, gives, why)) in &cases {
                let rule = definition
                    .function_theory()
                    .values()
                    .flat_map(std::collections::BTreeMap::values)
                    .flatten()
                    .find(|rule| {
                        matches!(rule.lhs.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == *head)
                    })
                    .unwrap_or_else(|| panic!("{head}'s equation is loaded"));
                let seen = (
                    definition.equation_gives_a_value(rule),
                    not_shown_report(&definition, rule),
                );
                if seen != (*gives, (*why).to_owned()) {
                    wrong.push(format!("{head} {mode:?}: {seen:?}"));
                }
            }
            assert_eq!(run.readings(), Vec::new(), "{mode:?}");
            assert_eq!(run.opened(), None, "{mode:?}");
        }
        assert!(wrong.is_empty(), "{wrong:#?}");
        let owed_of = |head: &str| {
            let rule = definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| {
                    matches!(rule.lhs.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == head)
                })
                .unwrap_or_else(|| panic!("{head}'s equation is loaded"));
            let Some(ValueNotShown::Owed(owed)) = definition.equation_value_not_shown(rule) else {
                panic!("{head} owes its obligations");
            };
            owed
        };
        // At a literal outside a row's domain the one obligation owed is the false conjunct: no
        // value, decided by the row.
        for head in ["ce", "od", "bc"] {
            let owed = owed_of(head);
            assert_eq!(owed.len(), 1, "{head}");
            assert_eq!(owed[0].obligation, Predicate::False, "{head}");
        }
        // `cb`'s two obligations are the bound above the code points and the span conjunct.
        let owed = owed_of("cb");
        // `ltInt(_, 1114112)`, the bound, over the equation's own variable.
        let bound = |predicate: &Predicate| {
            matches!(predicate, Predicate::Term(term) if matches!(term.kind(),
                TermKind::Application { symbol, arguments, .. }
                    if symbol.attributes.hook.as_deref() == Some("INT.lt")
                        && matches!(arguments[1].kind(), TermKind::DomainValue { value, .. }
                            if value.as_utf8() == Ok("1114112"))))
        };
        let span = |predicate: &Predicate| {
            matches!(predicate, Predicate::Or(disjuncts)
                if disjuncts.iter().any(|disjunct| matches!(disjunct, Predicate::Defined(_))))
        };
        assert_eq!(owed.len(), 2);
        assert!(owed.iter().any(|owed| bound(&owed.obligation)));
        assert!(owed.iter().any(|owed| span(&owed.obligation)));
    }

    /// The rows of `BYTES.get`, `BYTES.update` and `BYTES.substr` are read by the existence walk,
    /// with no reading in either mode. `B[I]` has a value exactly at a valid index,
    /// `0 <= I < lengthBytes(B)` (domains.md 2114-2115, kk:t177-bytes-valid-index); `B[I <- V]`
    /// exactly there with `0 <= V < 256` (domains.md 2101-2105: no value at 256, no truncation);
    /// `substrBytes(B, S, E)` exactly at `0 <= S <= E <= lengthBytes(B)` (kk:t520-bytes-substr),
    /// the empty range at the end included. Each row is shown by a `requires` stating it, owed
    /// under one that states part of it, and decided at literals, in range and out of it. A split
    /// leaf `B[I]` under the guard `0 <= I < lengthBytes(B)` is decided by the row (`h1`), and
    /// stays owed under `0 <= I` alone (`h2`); so are the leaves `B[I <- 7]` under the same guard
    /// (`h3`) and `substrBytes(B, 0, I)` under `0 <= I <= lengthBytes(B)` (`h4`).
    #[test]
    fn the_bytes_rows_are_read_by_the_existence_walk() {
        const BYTES_HOOKS: &str = r#"
            hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
            hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
            hooked-symbol leInt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.le"), smt-hook{}("<=")]
            hooked-symbol lengthBytes{}(SortBytes{}) : SortInt{}
                [function{}(), total{}(), hook{}("BYTES.length")]
            hooked-symbol getBytes{}(SortBytes{}, SortInt{}) : SortInt{}
                [function{}(), hook{}("BYTES.get")]
            hooked-symbol updateBytes{}(SortBytes{}, SortInt{}, SortInt{}) : SortBytes{}
                [function{}(), hook{}("BYTES.update")]
            hooked-symbol substrBytes{}(SortBytes{}, SortInt{}, SortInt{}) : SortBytes{}
                [function{}(), hook{}("BYTES.substr")]"#;
        let holds = |term: &str| {
            format!(r#"\equals{{SortBool{{}}, R}}({term}, \dv{{SortBool{{}}}}("true"))"#)
        };
        let int = |value: &str| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
        let bytes = |value: &str| format!(r#"\dv{{SortBytes{{}}}}("{value}")"#);
        let both = |left: String, right: String| format!(r"\and{{R}}({left}, {right})");
        let top = r"\top{R}()".to_owned();
        let y_from = holds(&format!("geInt{{}}(Y:SortInt{{}}, {})", int("0")));
        let y_below_length = holds("ltInt{}(Y:SortInt{}, lengthBytes{}(X:SortBytes{}))");
        let y_at_most_length = holds("leInt{}(Y:SortInt{}, lengthBytes{}(X:SortBytes{}))");
        let valid = both(y_from.clone(), y_below_length);
        // `head(X0, Y0) = rhs` under `requires`, X0 of `SortBytes` and Y0 of `SortInt`.
        let equation = |head: &str, requires: &str, rhs: &str, result: &str, attributes: &str| {
            format!(
                r#"axiom{{R}} \implies{{R}}(
                    \and{{R}}({requires}, \and{{R}}(
                        \in{{SortBytes{{}}, R}}(X0:SortBytes{{}}, X:SortBytes{{}}),
                        \and{{R}}(\in{{SortInt{{}}, R}}(Y0:SortInt{{}}, Y:SortInt{{}}), \top{{R}}()))),
                    \equals{{{result}{{}}, R}}(
                        {head}{{}}(X0:SortBytes{{}}, Y0:SortInt{{}}),
                        \and{{{result}{{}}}}({rhs}, \top{{{result}{{}}}}())))
                    [UNIQUE'Unds'ID{{}}("{head}-{}"){attributes}]"#,
                if attributes.is_empty() { "eq" } else { "owise" }
            )
        };
        let get = |b: &str, i: &str| format!("getBytes{{}}({b}, {i})");
        let update = |b: &str, i: &str, v: &str| format!("updateBytes{{}}({b}, {i}, {v})");
        let substr = |b: &str, s: &str, e: &str| format!("substrBytes{{}}({b}, {s}, {e})");
        let (x, y) = ("X:SortBytes{}", "Y:SortInt{}");
        let owed =
            |symbol: &str, hook: &str| format!("owed {symbol} {hook} requires-does-not-imply");
        // (head, result, requires, rhs, gives, why)
        let cases: Vec<(&str, &str, String, String, bool, String)> = vec![
            ("ga", "SortInt", valid.clone(), get(x, y), true, "-".into()),
            (
                "gb",
                "SortInt",
                y_from.clone(),
                get(x, y),
                false,
                owed("getBytes", "BYTES.get"),
            ),
            (
                "gc",
                "SortInt",
                top.clone(),
                get(&bytes("ab"), &int("1")),
                true,
                "-".into(),
            ),
            (
                "gd",
                "SortInt",
                top.clone(),
                get(&bytes("ab"), &int("2")),
                false,
                "owed getBytes BYTES.get no-requires".into(),
            ),
            (
                "ua",
                "SortBytes",
                valid.clone(),
                update(x, y, &int("255")),
                true,
                "-".into(),
            ),
            (
                "ub",
                "SortBytes",
                valid.clone(),
                update(x, y, &int("256")),
                false,
                owed("updateBytes", "BYTES.update"),
            ),
            (
                "uc",
                "SortBytes",
                top.clone(),
                update(&bytes("ab"), &int("0"), &int("7")),
                true,
                "-".into(),
            ),
            (
                "ud",
                "SortBytes",
                top.clone(),
                update(&bytes("ab"), &int("2"), &int("7")),
                false,
                "owed updateBytes BYTES.update no-requires".into(),
            ),
            (
                "sa",
                "SortBytes",
                both(y_from.clone(), y_at_most_length.clone()),
                substr(x, &int("0"), y),
                true,
                "-".into(),
            ),
            (
                "sb",
                "SortBytes",
                y_from.clone(),
                substr(x, &int("0"), y),
                false,
                owed("substrBytes", "BYTES.substr"),
            ),
            (
                "sc",
                "SortBytes",
                top.clone(),
                substr(&bytes("abc"), &int("3"), &int("3")),
                true,
                "-".into(),
            ),
            (
                "sd",
                "SortBytes",
                top.clone(),
                substr(&bytes("abc"), &int("2"), &int("1")),
                false,
                "owed substrBytes BYTES.substr no-requires".into(),
            ),
        ];
        let mut text = vec![BYTES_HOOKS.to_owned()];
        for (head, result, requires, rhs, _, _) in &cases {
            text.push(format!(
                "symbol {head}{{}}(SortBytes{{}}, SortInt{{}}) : {result}{{}} [function{{}}(), total{{}}()]"
            ));
            text.push(equation(head, requires, rhs, result, ""));
        }
        // The split: `fN(B, I)` is `B[I]` under its guard and 0 otherwise (`owise`), and the total
        // `hN(B, I) = fN(B, I)` owes `fN`'s definedness.
        // `f3` and `f4` split `B[I <- 7]` and `substrBytes(B, 0, I)` the same way, `B` otherwise.
        let splits = [
            ("1", "SortInt", valid.clone(), get(x, y), int("0")),
            ("2", "SortInt", y_from.clone(), get(x, y), int("0")),
            (
                "3",
                "SortBytes",
                valid.clone(),
                update(x, y, &int("7")),
                x.to_owned(),
            ),
            (
                "4",
                "SortBytes",
                both(y_from.clone(), y_at_most_length.clone()),
                substr(x, &int("0"), y),
                x.to_owned(),
            ),
        ];
        for (n, result, guard, leaf, otherwise) in &splits {
            text.push(format!(
                "symbol f{n}{{}}(SortBytes{{}}, SortInt{{}}) : {result}{{}} [function{{}}()]
                symbol h{n}{{}}(SortBytes{{}}, SortInt{{}}) : {result}{{}} [function{{}}(), total{{}}()]"
            ));
            text.push(equation(&format!("f{n}"), guard, leaf, result, ""));
            text.push(equation(
                &format!("f{n}"),
                &top,
                otherwise,
                result,
                ", owise{}()",
            ));
            text.push(equation(
                &format!("h{n}"),
                &top,
                &format!("f{n}{{}}({x}, {y})"),
                result,
                "",
            ));
        }
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &text.join("\n"));
        let syntax = parse_definition(&source).expect("the equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the equations' text loads");
        let checks = cases
            .iter()
            .map(|(head, _, _, _, gives, why)| (head.to_string(), *gives, why.clone()))
            .chain([
                ("h1".to_owned(), true, "-".to_owned()),
                ("h2".to_owned(), false, "owed f2  no-requires".to_owned()),
                ("h3".to_owned(), true, "-".to_owned()),
                ("h4".to_owned(), true, "-".to_owned()),
            ])
            .collect::<Vec<_>>();
        let mut wrong = Vec::new();
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let run = ReadingScope::enter(mode);
            for (head, gives, why) in &checks {
                let id = format!("{head}-eq");
                let rule = definition
                    .function_theory()
                    .values()
                    .flat_map(std::collections::BTreeMap::values)
                    .flatten()
                    .find(|rule| rule.attributes.unique_id == id.as_str())
                    .unwrap_or_else(|| panic!("{id} is loaded"));
                let seen = (
                    definition.equation_gives_a_value(rule),
                    not_shown_report(&definition, rule),
                );
                if seen != (*gives, why.clone()) {
                    wrong.push(format!("{head} {mode:?}: {seen:?}"));
                }
            }
            assert_eq!(run.readings(), Vec::new(), "{mode:?}");
            assert_eq!(run.opened(), None, "{mode:?}");
        }
        assert!(wrong.is_empty(), "{wrong:#?}");
        // Outside a row's domain the one obligation owed is the false conjunct (index 2 of "ab",
        // value 256, index 2 of "ab", 2 > 1): no value, decided by the row.
        for head in ["gd", "ub", "ud", "sd"] {
            let id = format!("{head}-eq");
            let rule = definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| rule.attributes.unique_id == id.as_str())
                .unwrap_or_else(|| panic!("{id} is loaded"));
            let Some(ValueNotShown::Owed(owed)) = definition.equation_value_not_shown(rule) else {
                panic!("{head} owes its obligation");
            };
            assert_eq!(owed.len(), 1, "{head}");
            assert_eq!(owed[0].obligation, Predicate::False, "{head}");
        }
    }

    /// An obligation splits over the equations of its function down to a leaf whose `chrChar`
    /// the row decides. `f1(X)` is `chrChar(X)` where `0 <= X < 128` and `"a"` otherwise
    /// (`owise`): in the guarded case the row's condition holds, off the surrogates, so
    /// `h1(X) = f1(X)` gives a value. `f2`, its twin, guards by `X >= 0` alone: its leaf
    /// `chrChar(X)` may be above 1114111 or at a surrogate's number, and `h2`'s obligation stays
    /// owed.
    #[test]
    fn a_split_leaf_at_a_code_point_is_decided_by_the_chr_row() {
        let holds = |term: &str| {
            format!(r#"\equals{{SortBool{{}}, R}}({term}, \dv{{SortBool{{}}}}("true"))"#)
        };
        let int = |value: &str| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
        let from = holds(&format!("geInt{{}}(X0:SortInt{{}}, {})", int("0")));
        let below = holds(&format!("ltInt{{}}(X0:SortInt{{}}, {})", int("128")));
        let case = |head: &str, requires: &str, rhs: &str, id: &str, attributes: &str| {
            format!(
                r#"axiom{{R}} \implies{{R}}(
                    \and{{R}}({requires}, \and{{R}}(
                        \in{{SortInt{{}}, R}}(X0:SortInt{{}}, X:SortInt{{}}), \top{{R}}())),
                    \equals{{SortString{{}}, R}}(
                        {head}{{}}(X0:SortInt{{}}),
                        \and{{SortString{{}}}}({rhs}, \top{{SortString{{}}}}())))
                    [UNIQUE'Unds'ID{{}}("{id}"){attributes}]"#
            )
        };
        let mut extra = vec![STRING_HOOKS.to_owned()];
        for (n, guard) in [
            ("1", format!(r"\and{{R}}({from}, {below})")),
            ("2", from.clone()),
        ] {
            extra.push(format!(
                "symbol f{n}{{}}(SortInt{{}}) : SortString{{}} [function{{}}()]
                symbol h{n}{{}}(SortInt{{}}) : SortString{{}} [function{{}}(), total{{}}()]"
            ));
            extra.push(case(
                &format!("f{n}"),
                &guard,
                "chrChar{}(X0:SortInt{})",
                &format!("f{n}-chr"),
                "",
            ));
            extra.push(case(
                &format!("f{n}"),
                r"\top{R}()",
                r#"\dv{SortString{}}("a")"#,
                &format!("f{n}-owise"),
                ", owise{}()",
            ));
            extra.push(case(
                &format!("h{n}"),
                r"\top{R}()",
                &format!("f{n}{{}}(X0:SortInt{{}})"),
                &format!("h{n}-eq"),
                "",
            ));
        }
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra.join("\n"));
        let syntax = parse_definition(&source).expect("the equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the equations' text loads");
        let row = |id: &str| {
            definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| rule.attributes.unique_id == id)
                .unwrap_or_else(|| panic!("{id} is loaded"))
                .clone()
        };
        let h1 = row("h1-eq");
        assert_eq!(not_shown_report(&definition, &h1), "-");
        assert!(definition.equation_gives_a_value(&h1));
        let h2 = row("h2-eq");
        // The split does not discharge `f2`'s leaf, so `h2`'s obligation is `\ceil(f2(X))`
        // itself, owed with no `requires` (`f2` has no hook).
        assert_eq!(not_shown_report(&definition, &h2), "owed f2  no-requires");
        assert!(!definition.equation_gives_a_value(&h2));
    }

    /// The deferred definedness of `chrChar(X)` at a surrogate's number is the point
    /// string-surrogate-code-points' (kk:t712-chrchar-surrogate, kk:t802-string-surrogate-characters),
    /// asked only where the path reaches the surrogates. Under `0 <= X < 128` its `\ceil` is
    /// decided in both modes, no reading taken, and nothing is left: the integer bounds of the
    /// row's domain are implied by the facts. Under `55296 <= X < 57344` a default-mode run takes
    /// `scalar-values-only`, records it, and the `\ceil` is `\bottom`; a strict run takes none
    /// and keeps the definedness undecided. A literal at a surrogate's number gives the row no
    /// domain: the evaluator answers the point there.
    #[cfg(feature = "z3")]
    #[test]
    fn a_symbolic_code_point_asks_the_surrogate_point_only_where_its_path_reaches_it() {
        use crate::simplify::{SimplificationOptions, simplify_predicates_with_solver};
        // A residue's connectives and atoms' heads, for a readable failure.
        fn shape(predicate: &Predicate) -> String {
            let term = |term: &Term| match term.kind() {
                TermKind::Application {
                    symbol, arguments, ..
                } => format!(
                    "{}({})",
                    symbol.name,
                    arguments
                        .iter()
                        .map(|argument| match argument.kind() {
                            TermKind::DomainValue { value, .. } => format!("{value:?}"),
                            TermKind::Variable(variable) => variable.name.to_string(),
                            _ => "_".to_owned(),
                        })
                        .collect::<Vec<_>>()
                        .join(",")
                ),
                _ => "_".to_owned(),
            };
            let all = |predicates: &[Predicate]| {
                predicates.iter().map(shape).collect::<Vec<_>>().join(", ")
            };
            match predicate {
                Predicate::True => "true".to_owned(),
                Predicate::False => "false".to_owned(),
                Predicate::Term(t) => term(t),
                Predicate::Ceil(t) => format!("ceil {}", term(t)),
                Predicate::Defined(t) => format!("defined {}", term(t)),
                Predicate::Not(inner) => format!("not[{}]", shape(inner)),
                Predicate::And(inner) => format!("and[{}]", all(inner)),
                Predicate::Or(inner) => format!("or[{}]", all(inner)),
                _ => "other".to_owned(),
            }
        }
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", STRING_HOOKS);
        let syntax = parse_definition(&source).expect("the text parses");
        let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("the text loads");
        let term = |text: &str| {
            definition
                .internalize_term(&parse_pattern(text).unwrap(), &[])
                .unwrap()
        };
        let x = term("X:SortInt{}");
        let chr = term("chrChar{}(X:SortInt{})");
        let solver = crate::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
        let within = |low: &str, high: &str| {
            vec![
                int_at_least(&definition, &x, low).unwrap(),
                int_below(&definition, &x, high).unwrap(),
            ]
        };
        let ceil = vec![Predicate::Ceil(chr.clone())];
        let surrogate = ParameterReading::at(
            OpenPoint::STRING_SURROGATE_CODE_POINTS,
            crate::open_point::SCALAR_VALUES_ONLY,
        );
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let run = ReadingScope::enter(mode);
            let simplified = simplify_predicates_with_solver(
                &definition,
                &ceil,
                &within("0", "128"),
                SimplificationOptions::default(),
                &solver,
            );
            // Nothing is left: the row's integer bounds, `X < 1114112` and
            // `\not(55296 <= X < 57344)`, are implied by the facts in force, and the conjunction
            // simplifier drops an integer atom so implied (`simplify::tests`, "implied integer
            // atom", holds the contrast where the facts do not imply it).
            let shown = format!(
                "{mode:?}: {:?}",
                simplified.as_ref().map(|left| left
                    .as_ref()
                    .map(|left| left.iter().map(shape).collect::<Vec<_>>()))
            );
            let Ok(Ok(left)) = &simplified else {
                panic!("{shown}");
            };
            assert!(left.is_empty(), "{shown}");
            assert_eq!(run.readings(), Vec::new(), "{mode:?}");
            assert_eq!(run.opened(), None, "{mode:?}");
        }
        {
            // The contrast, under `0 <= X < 2000000`, which implies neither bound: both are left,
            // the span's complement `X < 55296 ∨ X >= 57344` once, as the negated span. Each of
            // its two disjuncts simplifies to that negation, and a repeated disjunct is dropped.
            let run = ReadingScope::enter(ReadingMode::Default);
            let simplified = simplify_predicates_with_solver(
                &definition,
                &ceil,
                &within("0", "2000000"),
                SimplificationOptions::default(),
                &solver,
            );
            let shown = format!(
                "{:?}",
                simplified.as_ref().map(|left| left
                    .as_ref()
                    .map(|left| left.iter().map(shape).collect::<Vec<_>>()))
            );
            let Ok(Ok(left)) = &simplified else {
                panic!("{shown}");
            };
            let span = Predicate::And(
                vec![
                    int_at_least(&definition, &x, "55296").unwrap(),
                    int_below(&definition, &x, "57344").unwrap(),
                ]
                .into(),
            );
            assert_eq!(
                *left,
                vec![
                    int_below(&definition, &x, "1114112").unwrap(),
                    Predicate::Not(std::sync::Arc::new(span)),
                ],
                "{shown}"
            );
            // The path reaches the surrogates, so the default run takes the point's reading.
            assert_eq!(run.readings(), vec![surrogate]);
        }
        {
            let run = ReadingScope::enter(ReadingMode::Default);
            let simplified = simplify_predicates_with_solver(
                &definition,
                &ceil,
                &within("55296", "57344"),
                SimplificationOptions::default(),
                &solver,
            );
            assert!(
                matches!(&simplified, Ok(Ok(left)) if left == &[Predicate::False]),
                "{simplified:?}"
            );
            assert_eq!(run.readings(), vec![surrogate]);
        }
        {
            let run = ReadingScope::enter(ReadingMode::Strict);
            let simplified = simplify_predicates_with_solver(
                &definition,
                &ceil,
                &within("55296", "57344"),
                SimplificationOptions::default(),
                &solver,
            );
            assert!(
                matches!(&simplified, Ok(Ok(left)) if !left.is_empty() && left != &[Predicate::False]),
                "{simplified:?}"
            );
            assert_eq!(run.readings(), Vec::new());
            assert_eq!(run.opened(), None);
        }
        let at_surrogate = term(r#"chrChar{}(\dv{SortInt{}}("55296"))"#);
        assert_eq!(
            crate::builtin::host_hook_domain(&definition, &at_surrogate),
            None
        );
        let at_a = term(r#"chrChar{}(\dv{SortInt{}}("65"))"#);
        assert!(crate::builtin::host_hook_domain(&definition, &at_a).is_some());
    }

    /// An equation `head(A, B) = rhs` of a head of `result` over `SortInt`, `total` where
    /// `total` holds, with the id `id` and `attributes` beside it (a `simplification{}()`, or
    /// nothing).
    fn binary_equation(
        head: &str,
        result: &str,
        total: bool,
        rhs: &str,
        id: &str,
        attributes: &str,
    ) -> String {
        let total = if total { ", total{}()" } else { "" };
        format!(
            r#"symbol {head}{{}}(SortInt{{}}, SortInt{{}}) : {result}{{}} [function{{}}(){total}]
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(
                        \in{{SortInt{{}}, R}}(A0:SortInt{{}}, A:SortInt{{}}),
                        \and{{R}}(\in{{SortInt{{}}, R}}(B0:SortInt{{}}, B:SortInt{{}}), \top{{R}}()))),
                    \equals{{{result}{{}}, R}}(
                        {head}{{}}(A0:SortInt{{}}, B0:SortInt{{}}),
                        \and{{{result}{{}}}}({rhs}, \top{{{result}{{}}}}())))
                    [label{{}}("{id}"), UNIQUE'Unds'ID{{}}("{id}"){attributes}]"#
        )
    }

    /// A function equation of the text is an axiom: where it applies its two sides are equal in
    /// every model, so the existence walk does not withhold on it. `X /Int Y` under
    /// `requires neq(Y, 0)`, where the function equation `neq(A, B) = notBool(A ==Int B)` brings
    /// the `requires` to the form the hook's domain row (`Y =/=Int 0`, kk:t31-int-division) is
    /// implied by, decides. `X /Int ones(Y, Y)` owes `ones(Y, Y) =/=Int 0`, which only rewriting
    /// `ones(Y, Y)` to `1` decides: an applied `simplification` equation (`ones`) is a claim and
    /// not a sentence of the theory (kk:t217), so a definedness resting on it is withheld, by its
    /// id; an applied function equation (`onef`) is not.
    #[test]
    fn a_function_equation_of_the_text_is_an_axiom_of_the_existence_walk() {
        let holds = |term: &str| {
            format!(r#"\equals{{SortBool{{}}, R}}({term}, \dv{{SortBool{{}}}}("true"))"#)
        };
        let zero = r#"\dv{SortInt{}}("0")"#;
        let quotient = "divInt{}(X:SortInt{}, Y:SortInt{})";
        let bridge = "notBool{}(eqInt{}(A:SortInt{}, B:SortInt{}))";
        let one = r#"\dv{SortInt{}}("1")"#;
        let extra = [
            r#"hooked-symbol notBool{}(SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.not"), smt-hook{}("not")]
                hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]"#
                .to_owned(),
            binary_equation("neq", "SortBool", true, bridge, "neq-eq", ""),
            binary_equation("onef", "SortInt", true, one, "onef-eq", ""),
            binary_equation(
                "ones",
                "SortInt",
                true,
                one,
                "ones-eq",
                ", simplification{}()",
            ),
            sorted_equation(
                "ra",
                "SortInt",
                "SortInt",
                &holds(&format!("neq{{}}(Y:SortInt{{}}, {zero})")),
                quotient,
            ),
            sorted_equation(
                "rb",
                "SortInt",
                "SortInt",
                r"\top{R}()",
                "divInt{}(X:SortInt{}, ones{}(Y:SortInt{}, Y:SortInt{}))",
            ),
        ]
        .join("\n");
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra);
        let syntax = parse_definition(&source).expect("the equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the equations' text loads");
        let row = |head: &str| {
            definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| {
                    matches!(rule.lhs.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == head)
                })
                .unwrap_or_else(|| panic!("{head}'s equation is loaded"))
                .clone()
        };
        let ra = row("ra");
        assert_eq!(definition.equation_value_not_shown(&ra), None);
        assert!(definition.equation_gives_a_value(&ra));
        // The walk does not rewrite `ones(Y, Y)` at a symbolic argument today, so `rb` stays
        // owed by the division; the classification of an applied id is pinned directly.
        let rb = row("rb");
        assert!(!definition.equation_gives_a_value(&rb));
        let applied = |id: &str| std::collections::BTreeSet::from([id.to_owned()]);
        assert_eq!(
            definition.applied_beyond_axioms(&rb, &applied("ones-eq")),
            Some(ValueNotShown::SimplificationClaim("ones-eq".to_owned()))
        );
        assert_eq!(
            definition.applied_beyond_axioms(&rb, &applied("onef-eq")),
            None
        );
    }

    /// A ceil equation `\ceil(head(@I1, @I2)) = C ∧ \ceil(@I1) ∧ \ceil(@I2)` at a hooked
    /// `head` of `sort`, with the id `id` and `attributes` beside it, written as kompile writes
    /// a `#Ceil` rule over set variables.
    fn hooked_ceil_equation(
        head: &str,
        sort: &str,
        condition: &str,
        id: &str,
        attributes: &str,
    ) -> String {
        format!(
            r#"axiom{{R, Q0}} \implies{{R}}(\top{{R}}(), \equals{{Q0, R}}(
                    \ceil{{{sort}{{}}, Q0}}({head}{{}}(@VarI1:{sort}{{}}, @VarI2:{sort}{{}})),
                    \and{{Q0}}(\and{{Q0}}(\and{{Q0}}({condition},
                        \ceil{{{sort}{{}}, Q0}}(@VarI1:{sort}{{}})),
                        \ceil{{{sort}{{}}, Q0}}(@VarI2:{sort}{{}})), \top{{Q0}}())))
                [UNIQUE'Unds'ID{{}}("{id}"){attributes}]"#
        )
    }

    /// The ceil equation by the id `id` in `definition`'s ceil theory.
    fn ceil_claim(definition: &BackendDefinition, id: &str) -> Arc<RewriteRule> {
        definition
            .ceil_theory()
            .values()
            .flat_map(std::collections::BTreeMap::values)
            .flatten()
            .find(|rule| rule.attributes.unique_id == id)
            .unwrap_or_else(|| panic!("{id} is loaded"))
            .clone()
    }

    /// A ceil equation at a hooked symbol that carries `simplification` is a claim (kk:t217): a
    /// definedness rests on it only where a row of `builtin::HOST_HOOK_DOMAINS` decides it true,
    /// and then rests on the row. kore.k's shape `\ceil(@I1 /Int @I2) = {@I2 =/=Int 0 #Equals
    /// true} ∧ \ceil(@I1) ∧ \ceil(@I2)` states INT.tdiv's row (kk:t31-int-division), so `X /Int
    /// Y` under `requires Y >Int 0` decides, through the claim, and the decision names the row. The
    /// same text whose claim says `@I2 >Int 0` instead, stronger than the row (false at a negative
    /// divisor, where the quotient has a value), is no sentence the walk applies
    /// (`ceil_claim_gate`, a8 Q51): the walk reads the row itself, which the `requires`
    /// discharges, and decides without the claim. At `FLOAT.min`, which has no row, the claim
    /// `\ceil(minFloat(@I1, @I2)) = \ceil(@I1) ∧ \ceil(@I2)` is not applied and the obligation
    /// is owed; the same sentence without `simplification`, an axiom of the text, passes as
    /// before.
    #[test]
    fn a_hooked_ceil_claim_is_decided_only_by_a_host_domain_row() {
        let holds = |term: &str, sort: &str| {
            format!(r#"\equals{{SortBool{{}}, {sort}}}({term}, \dv{{SortBool{{}}}}("true"))"#)
        };
        let zero = r#"\dv{SortInt{}}("0")"#;
        let positive = holds(&format!("gtInt{{}}(Y:SortInt{{}}, {zero})"), "R");
        let quotient = sorted_equation(
            "ra",
            "SortInt",
            "SortInt",
            &positive,
            "divInt{}(X:SortInt{}, Y:SortInt{})",
        );
        let minimum = sorted_equation(
            "rm",
            "SortFloat",
            "SortFloat",
            r"\top{R}()",
            "minFloat{}(X:SortFloat{}, Y:SortFloat{})",
        );
        let claim = ", simplification{}()";
        let load = |extra: &[String]| {
            let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra.join("\n"));
            let syntax = parse_definition(&source).expect("the claims' text parses");
            BackendDefinition::internalize(&syntax, "MAIN").expect("the claims' text loads")
        };
        let equation = |definition: &BackendDefinition, head: &str| {
            definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| {
                    matches!(rule.lhs.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == head)
                })
                .unwrap_or_else(|| panic!("{head}'s equation is loaded"))
                .clone()
        };
        let nonzero = holds(&format!("neInt{{}}(@VarI2:SortInt{{}}, {zero})"), "Q0");
        let row_claim = hooked_ceil_equation("divInt", "SortInt", &nonzero, "tdiv-claim", claim);
        let definition = load(&[quotient.clone(), row_claim]);
        let ra = equation(&definition, "ra");
        let (cause, applied) = definition.equation_value_not_shown_with_applied(&ra);
        assert_eq!(cause, None);
        assert!(applied.contains("tdiv-claim"), "{applied:?}");
        let row = definition
            .ceil_claim_row("tdiv-claim")
            .expect("INT.tdiv's row decides the claim");
        assert_eq!(row.hook, "INT.tdiv");
        assert!(
            row.entry.starts_with("kk:t31-int-division"),
            "{}",
            row.entry
        );

        let stronger = holds(&format!("gtInt{{}}(@VarI2:SortInt{{}}, {zero})"), "Q0");
        let stronger_claim =
            hooked_ceil_equation("divInt", "SortInt", &stronger, "tdiv-stronger", claim);
        let definition = load(&[quotient, stronger_claim]);
        let ra = equation(&definition, "ra");
        let (cause, applied) = definition.equation_value_not_shown_with_applied(&ra);
        assert!(!applied.contains("tdiv-stronger"), "{applied:?}");
        assert!(
            definition.ceil_claim_withheld(&ceil_claim(&definition, "tdiv-stronger")),
            "no row decides the stronger claim"
        );
        assert_eq!(cause, None, "the row decides, the claim unapplied");
        assert!(definition.ceil_claim_row("tdiv-stronger").is_none());

        for attributes in [claim, ""] {
            let ceil = hooked_ceil_equation(
                "minFloat",
                "SortFloat",
                r"\top{Q0}()",
                "min-ceil",
                attributes,
            );
            let definition = load(&[minimum.clone(), ceil]);
            let rm = equation(&definition, "rm");
            let (cause, applied) = definition.equation_value_not_shown_with_applied(&rm);
            assert_eq!(
                applied.contains("min-ceil"),
                attributes.is_empty(),
                "{attributes}: {applied:?}"
            );
            assert_eq!(
                definition.ceil_claim_withheld(&ceil_claim(&definition, "min-ceil")),
                !attributes.is_empty()
            );
            // The claim withheld, `\ceil(minFloat(X, Y))` is owed: no row states FLOAT.min's
            // domain. The axiom states it.
            if attributes.is_empty() {
                assert_eq!(cause, None);
            } else {
                assert!(
                    matches!(&cause, Some(ValueNotShown::Owed(owed)) if !owed.is_empty()),
                    "{cause:?}"
                );
            }
            assert!(definition.ceil_claim_row("min-ceil").is_none());
        }
    }

    /// A ceil claim at a head no hook carries passes only where an existing decider proves it
    /// (ruling a8 Q49, Q-M1), and none proves a ceil equation there (`ceil_claim_gate`):
    /// `\ceil(pdiv(@I1, @I2)) = \ceil(@I1) ∧ \ceil(@I2)` carrying `simplification`, at a partial
    /// `pdiv` the text gives no equation, is withheld, and the walk of `rp(X, Y) = pdiv(X, Y)`
    /// does not apply it: `\ceil(pdiv(X, Y))` stays owed. The same sentence without
    /// `simplification` is an axiom and passes the gate (the walk applies it; the decision is then
    /// withheld as resting on an existence fact at an unhooked head, as before). A claim at a
    /// hooked head that a row decides passes: `a_hooked_ceil_claim_is_decided_only_by_a_host_domain_row`.
    #[test]
    fn a_ceil_claim_at_an_unhooked_head_is_withheld() {
        let partial = r"symbol pdiv{}(SortInt{}, SortInt{}) : SortInt{} [function{}()]".to_owned();
        let row = sorted_equation(
            "rp",
            "SortInt",
            "SortInt",
            r"\top{R}()",
            "pdiv{}(X0:SortInt{}, Y0:SortInt{})",
        );
        for attributes in [", simplification{}()", ""] {
            let ceil =
                hooked_ceil_equation("pdiv", "SortInt", r"\top{Q0}()", "pdiv-ceil", attributes);
            let source = HOOK_DOMAIN_TEXT
                .replace("$EXTRA", &[partial.clone(), row.clone(), ceil].join("\n"));
            let syntax = parse_definition(&source).expect("the claim's text parses");
            let definition =
                BackendDefinition::internalize(&syntax, "MAIN").expect("the claim's text loads");
            let rule = ceil_claim(&definition, "pdiv-ceil");
            let gate = ceil_claim_gate(&definition, &rule);
            let rp = definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| {
                    matches!(rule.lhs.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == "rp")
                })
                .expect("rp's equation is loaded")
                .clone();
            let (cause, applied) = definition.equation_value_not_shown_with_applied(&rp);
            if attributes.is_empty() {
                assert!(matches!(gate, CeilClaimGate::Axiom), "{gate:?}");
                assert!(applied.contains("pdiv-ceil"), "{applied:?}");
                assert_eq!(
                    cause,
                    Some(ValueNotShown::UnhookedCeilEquation("pdiv-ceil".to_owned()))
                );
            } else {
                assert!(gate.withheld(), "{gate:?}");
                assert!(definition.ceil_claim_withheld(&rule));
                assert!(!applied.contains("pdiv-ceil"), "{applied:?}");
                assert!(
                    matches!(&cause, Some(ValueNotShown::Owed(owed)) if !owed.is_empty()),
                    "{cause:?}"
                );
            }
        }
    }

    /// The library's bit-range claim `\ceil(bitRangeInt(@I, @O, @L)) = {true #Equals (@O >=Int 0
    /// andBool @L >=Int 0)} ∧ \ceil(@I) ∧ \ceil(@O) ∧ \ceil(@L)` is decided by INT.bitRange's row
    /// (kk:t201-int-bitrange): read at its instances, the `andBool` of two comparisons over
    /// element variables and literals is the two comparisons, every operand defined, and the
    /// conjunction is conjunction on Bool values (kk:t405-hook-attribute (A), (2); domains.md).
    /// The same domain written with an operand that may be undefined (`@L /Int 1 >=Int 0`, an
    /// application of a partial symbol) is not split, so the integer readers compare it whole and
    /// no row decides it: withheld. The cause is the split, asserted on the recogniser itself.
    #[test]
    fn a_hooked_ceil_claim_splits_a_conjunction_of_defined_comparisons() {
        let zero = r#"\dv{SortInt{}}("0")"#;
        let extra = r#"hooked-symbol bitRangeInt{}(SortInt{}, SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.bitRange")]
                hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.and"), smt-hook{}("and")]"#;
        let claim = |length: &str| {
            format!(
                r#"axiom{{R, Q0}} \implies{{R}}(\top{{R}}(), \equals{{Q0, R}}(
                    \ceil{{SortInt{{}}, Q0}}(bitRangeInt{{}}(@VarI:SortInt{{}}, @VarO:SortInt{{}}, @VarL:SortInt{{}})),
                    \and{{Q0}}(\and{{Q0}}(\and{{Q0}}(\and{{Q0}}(
                        \equals{{SortBool{{}}, Q0}}(\dv{{SortBool{{}}}}("true"),
                            andBool{{}}(geInt{{}}(@VarO:SortInt{{}}, {zero}), geInt{{}}({length}, {zero}))),
                        \ceil{{SortInt{{}}, Q0}}(@VarI:SortInt{{}})),
                        \ceil{{SortInt{{}}, Q0}}(@VarO:SortInt{{}})),
                        \ceil{{SortInt{{}}, Q0}}(@VarL:SortInt{{}})), \top{{Q0}}())))
                [UNIQUE'Unds'ID{{}}("bitrange-claim"), simplification{{}}()]"#
            )
        };
        let load = |length: &str| {
            let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &format!("{extra}\n{}", claim(length)));
            let syntax = parse_definition(&source).expect("the claim's text parses");
            BackendDefinition::internalize(&syntax, "MAIN").expect("the claim's text loads")
        };
        // The claim's conjunction atom, read at its instances (each set variable at an element).
        let conjunction = |definition: &BackendDefinition| {
            let rule = ceil_claim(definition, "bitrange-claim");
            let RuleRhs::Predicates(stated) = &rule.rhs else {
                panic!("a ceil equation's right side is a predicate");
            };
            let mut atoms = Vec::new();
            for predicate in stated {
                conjuncts(predicate, &mut atoms);
            }
            let atom = atoms
                .into_iter()
                .find(|atom| matches!(atom, Predicate::Equals(..)))
                .expect("the conjunction is required true")
                .clone();
            crate::rule::rename_predicates(&[atom], |variable| crate::term::Variable {
                kind: VariableKind::Element,
                ..variable.clone()
            })
            .remove(0)
        };

        let defined = load("@VarL:SortInt{}");
        let split = crate::confluence::conditions::defined_comparison_conjuncts(
            &defined,
            &conjunction(&defined),
        )
        .expect("two comparisons over element variables and a literal are split");
        assert_eq!(split.len(), 2, "{split:?}");
        let row = defined
            .ceil_claim_row("bitrange-claim")
            .expect("INT.bitRange's row decides the split claim");
        assert_eq!(row.hook, "INT.bitRange");
        assert!(
            row.entry.starts_with("kk:t201-int-bitrange"),
            "{}",
            row.entry
        );

        let partial = load(r#"divInt{}(@VarL:SortInt{}, \dv{SortInt{}}("1"))"#);
        assert_eq!(
            crate::confluence::conditions::defined_comparison_conjuncts(
                &partial,
                &conjunction(&partial),
            ),
            None,
            "an operand that may be undefined is not split"
        );
        assert!(partial.ceil_claim_row("bitrange-claim").is_none());
        assert!(partial.ceil_claim_withheld(&ceil_claim(&partial, "bitrange-claim")));
    }

    /// INT.shl's row states `@I2 >=Int 0` (kk:t200-int-shift-log2), an `AtLeast` bound. On the
    /// integers `0 <=Int I` and `I >=Int 0` are one fact (kk:t405-hook-attribute [ruling.kore]
    /// (2), the graphs of INT.le and INT.ge), so a text that declares INT.le of `<=` and no INT.ge
    /// states the row through `le(0, @I2)`, and its shl claim `\ceil(@I1 <<Int @I2) = {@I2 >Int
    /// -1 #Equals true} ∧ …` is decided by the row, as in the text that declares INT.ge, where
    /// the row is still stated through `ge(@I2, 0)`. A text that declares neither (its third
    /// comparison INT.eq instead) cannot state the bound, so no row decides the claim and it is
    /// withheld: the three texts differ only in that one declaration, and the cause is asserted
    /// on `int_at_least` itself.
    #[test]
    fn ceil_claim_at_least_row_is_stated_through_int_le_where_int_ge_is_not_declared() {
        let written = r#"hooked-symbol geInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.ge"), smt-hook{}(">=")]"#;
        let condition = r#"\equals{SortBool{}, Q0}(gtInt{}(@VarI2:SortInt{}, \dv{SortInt{}}("-1")), \dv{SortBool{}}("true"))"#;
        let claim = hooked_ceil_equation(
            "shlInt",
            "SortInt",
            condition,
            "shl-claim",
            ", simplification{}()",
        );
        let load = |comparison: &str| {
            assert!(
                HOOK_DOMAIN_TEXT.contains(written),
                "the text declares geInt"
            );
            let source = HOOK_DOMAIN_TEXT
                .replace(written, comparison)
                .replace("$EXTRA", &claim);
            let syntax = parse_definition(&source).expect("the claim's text parses");
            BackendDefinition::internalize(&syntax, "MAIN").expect("the claim's text loads")
        };
        let operand = Term::variable(crate::term::Variable::new("X", Sort::simple("SortInt")));
        let zero = Term::raw_domain_value(Sort::simple("SortInt"), "0");
        let comparison = |definition: &BackendDefinition, name: &str, arguments: Vec<Term>| {
            Predicate::Term(Term::application(
                definition.symbols().get(name).expect("declared").clone(),
                Vec::new(),
                arguments,
            ))
        };

        let with_ge = load(written);
        assert_eq!(
            int_at_least(&with_ge, &operand, "0"),
            Some(comparison(
                &with_ge,
                "geInt",
                vec![operand.clone(), zero.clone()]
            )),
            "INT.ge is preferred where declared"
        );
        let with_le = load(
            r#"hooked-symbol leInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.le"), smt-hook{}("<=")]"#,
        );
        assert_eq!(
            int_at_least(&with_le, &operand, "0"),
            Some(comparison(
                &with_le,
                "leInt",
                vec![zero.clone(), operand.clone()]
            )),
            "the bound first, under INT.le"
        );
        for definition in [&with_ge, &with_le] {
            let row = definition
                .ceil_claim_row("shl-claim")
                .expect("INT.shl's row decides the claim");
            assert_eq!(row.hook, "INT.shl");
            assert!(!definition.ceil_claim_withheld(&ceil_claim(definition, "shl-claim")));
        }

        let neither = load(
            r#"hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]"#,
        );
        assert_eq!(
            int_at_least(&neither, &operand, "0"),
            None,
            "neither INT.ge nor INT.le states the bound"
        );
        assert!(neither.ceil_claim_row("shl-claim").is_none());
        assert!(neither.ceil_claim_withheld(&ceil_claim(&neither, "shl-claim")));
    }

    /// A ceil claim is read at its instances, each set variable at one element (a8 Q56). The
    /// `\ceil` of an argument is owed on the claim's right side only for an argument that may
    /// denote no element: kore.k's shape over set variables without `\ceil(@I1)` is no claim a
    /// row decides, so the walk does not apply it and reads the row instead, while the same condition over element variables, which owe none, is decided
    /// by INT.tdiv's row. A decision through the claim names the instances it held at, each set
    /// variable bound to an element variable of the walked equation, beside the row. The walk
    /// checks each instance itself: a binding holding a set variable is not admitted, an element
    /// variable is; a binding through a symbol whose at most one value rests on `functional{}()`
    /// alone is admitted on kk:t397's `functional-axiom` taken provisionally, asking the scope
    /// nothing: the instance carries the point, which its decision asks in its run's mode
    /// (`a_claim_instance_admission_is_asked_in_the_run_mode`).
    #[test]
    fn a_hooked_ceil_claim_is_read_at_its_instances() {
        let holds = |term: &str, sort: &str| {
            format!(r#"\equals{{SortBool{{}}, {sort}}}({term}, \dv{{SortBool{{}}}}("true"))"#)
        };
        let zero = r#"\dv{SortInt{}}("0")"#;
        let positive = holds(&format!("gtInt{{}}(Y:SortInt{{}}, {zero})"), "R");
        let quotient = sorted_equation(
            "ra",
            "SortInt",
            "SortInt",
            &positive,
            "divInt{}(X:SortInt{}, Y:SortInt{})",
        );
        let load = |extra: &[String]| {
            let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra.join("\n"));
            let syntax = parse_definition(&source).expect("the claims' text parses");
            BackendDefinition::internalize(&syntax, "MAIN").expect("the claims' text loads")
        };
        let ra = |definition: &BackendDefinition| {
            definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| {
                    matches!(rule.lhs.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == "ra")
                })
                .expect("ra's equation is loaded")
                .clone()
        };
        // `\ceil(divInt(I1, I2)) = C ∧ \top`, with the claim's variables `dividend` and `divisor`.
        let claim = |dividend: &str, divisor: &str, id: &str, condition: &str| {
            format!(
                r#"axiom{{R, Q0}} \implies{{R}}(\top{{R}}(), \equals{{Q0, R}}(
                    \ceil{{SortInt{{}}, Q0}}(divInt{{}}({dividend}:SortInt{{}}, {divisor}:SortInt{{}})),
                    \and{{Q0}}({condition}, \top{{Q0}}())))
                [UNIQUE'Unds'ID{{}}("{id}"), simplification{{}}()]"#
            )
        };
        // Over set variables, `\ceil(@I2)` alone: `\ceil(@I1)` is missing.
        let set_nonzero = holds(&format!("neInt{{}}(@VarI2:SortInt{{}}, {zero})"), "Q0");
        let bare = claim(
            "@VarI1",
            "@VarI2",
            "tdiv-bare",
            &format!(r"\and{{Q0}}({set_nonzero}, \ceil{{SortInt{{}}, Q0}}(@VarI2:SortInt{{}}))"),
        );
        let definition = load(&[quotient.clone(), bare]);
        // No row decides it, so no site applies it (a8 Q51): the walk reads INT.tdiv's row
        // itself, which `requires Y >Int 0` discharges, and the decision names no claim.
        assert!(definition.ceil_claim_withheld(&ceil_claim(&definition, "tdiv-bare")));
        let (cause, applied) = definition.equation_value_not_shown_with_applied(&ra(&definition));
        assert_eq!(cause, None);
        assert!(!applied.contains("tdiv-bare"), "{applied:?}");
        assert!(definition.ceil_claim_row("tdiv-bare").is_none());
        // Over element variables, no `\ceil` at all.
        let element_nonzero = holds(&format!("neInt{{}}(VarI2:SortInt{{}}, {zero})"), "Q0");
        let elements = claim("VarI1", "VarI2", "tdiv-elements", &element_nonzero);
        let definition = load(&[quotient.clone(), elements]);
        let row = definition
            .ceil_claim_row("tdiv-elements")
            .expect("INT.tdiv's row decides the claim over element variables");
        assert_eq!(row.hook, "INT.tdiv");

        // The instances of the full claim.
        let full = hooked_ceil_equation(
            "divInt",
            "SortInt",
            &set_nonzero,
            "tdiv-claim",
            ", simplification{}()",
        );
        let extra = r"symbol fa{}(SortInt{}) : SortInt{} [functional{}()]".to_owned();
        let definition = load(&[quotient, full, extra]);
        let ra = ra(&definition);
        assert_eq!(definition.equation_value_not_shown(&ra), None);
        let instances = definition.equation_claim_instances(&ra);
        assert!(!instances.is_empty());
        for (instance, row) in &instances {
            assert_eq!(instance.id, "tdiv-claim");
            assert_eq!(row.map(|row| row.hook), Some("INT.tdiv"));
            assert_eq!(instance.bindings.len(), 2, "{instance:?}");
            for (variable, value) in &instance.bindings {
                assert_eq!(variable.kind, VariableKind::Set);
                assert!(
                    matches!(value.kind(), TermKind::Variable(bound) if bound.kind == VariableKind::Element),
                    "{instance:?}"
                );
            }
        }

        // The check itself, inside a collecting walk.
        let rule = definition
            .ceil_theory()
            .values()
            .flat_map(|groups| groups.values().flatten())
            .find(|rule| rule.attributes.unique_id == "tdiv-claim")
            .expect("the claim is loaded")
            .clone();
        let term = |pattern: &str| {
            definition
                .internalize_term(&parse_pattern(pattern).unwrap(), &[])
                .unwrap()
        };
        let at = |dividend: &str| {
            let mut substitution = crate::substitution::Substitution::new();
            for variable in rule.lhs.attributes().variables.iter() {
                let value = if variable.name.ends_with('1') {
                    term(dividend)
                } else {
                    term("Y:SortInt{}")
                };
                substitution.insert(variable.clone(), value);
            }
            substitution
        };
        let admitted = |dividend: &str| {
            collecting_claim_instances(|| {
                matches!(
                    check_ceil_claim_instance(&rule, &at(dividend)),
                    ClaimInstanceCheck::Admitted(..)
                )
            })
            .0
        };
        assert!(admitted("X:SortInt{}"));
        assert!(!admitted("@X:SortInt{}"));
        // Outside a decision walk, at an execution site, the instance is checked in the
        // innermost scope's mode, in the withholding form (a8 ruling C, 2026-12-04): a set
        // variable is never admitted; kk:t397's reading is taken and recorded in a default-mode
        // run, and a strict run admits nothing there and does not stop. Strict first, on the same
        // definition, so that no withheld answer is kept and served to the default-mode run.
        let executed = |dividend: &str| {
            matches!(
                check_ceil_claim_instance(&rule, &at(dividend)),
                ClaimInstanceCheck::Admitted(..)
            )
        };
        assert!(!executed("@X:SortInt{}"));
        assert!(executed("X:SortInt{}"));
        {
            let run = ReadingScope::enter(ReadingMode::Strict);
            assert!(!executed("fa{}(X:SortInt{})"));
            assert!(run.readings().is_empty());
            assert_eq!(run.opened(), None);
        }
        {
            let run = ReadingScope::enter(ReadingMode::Default);
            assert!(executed("fa{}(X:SortInt{})"));
            assert!(
                run.readings()
                    .contains(&crate::open_point::FUNCTIONAL_AXIOM),
                "{:?}",
                run.readings()
            );
            assert_eq!(run.opened(), None);
        }
        // The check takes kk:t397's reading provisionally, in every scope, and asks the scope
        // nothing: the instance carries the point, which its decision asks.
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let run = ReadingScope::enter(mode);
            assert!(
                collecting_claim_instances(|| matches!(
                    check_ceil_claim_instance(&rule, &at("fa{}(X:SortInt{})")),
                    ClaimInstanceCheck::Admitted(_, pending) if !pending.is_empty()
                ))
                .0,
                "{mode:?}"
            );
            assert!(run.readings().is_empty(), "{mode:?}");
            assert_eq!(run.opened(), None, "{mode:?}");
        }
    }

    /// A simplification claim passes where an existing decider proves it valid at every instance
    /// (ruling a8 Q49), and rests on that decider's entries. `A -Int I = A +Int (0 -Int I)` is
    /// proved by the integer readers (kk:t398 (3), kk:t193); `A -Int I = A +Int I`, false at
    /// `I = 1`, is not, and stays withheld as the claim. `{K1 ==K K2 #Equals true} = {K1 #Equals
    /// K2}` over element variables is proved by `==K`'s meaning (kk:t32); the same sentence over
    /// set variables, false at two equal two-element sets, is not, nor is it through a symbol
    /// hooked `KEQUAL.eq` at `(SortFoo, SortFoo)`, which is not the equality kk:t32 speaks of.
    /// The integer identity over set variables is not proved either (`@A -Int @A` has no value
    /// at the empty set).
    #[test]
    fn a_simplification_claim_passes_where_a_decider_proves_it() {
        let zero = r#"\dv{SortInt{}}("0")"#;
        // `A -Int I = rhs`, with `A` and `I` the variables `a` and `i`.
        let term_claim_at = |id: &str, a: &str, i: &str, rhs: &str| {
            format!(
                r#"axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{SortInt{{}}, R}}(
                    subInt{{}}({a}:SortInt{{}}, {i}:SortInt{{}}),
                    \and{{SortInt{{}}}}({rhs}, \top{{SortInt{{}}}}())))
                [UNIQUE'Unds'ID{{}}("{id}"), simplification{{}}()]"#
            )
        };
        let term_claim = |id: &str, rhs: &str| term_claim_at(id, "VarA", "VarI", rhs);
        // `{K1 ==K K2 #Equals true} = {K1 #Equals K2}` through the symbol `eq` at `sort`.
        let k_claim_at = |id: &str, eq: &str, sort: &str, k1: &str, k2: &str| {
            format!(
                r#"axiom{{R, Q0}} \implies{{R}}(\top{{R}}(), \equals{{Q0, R}}(
                    \equals{{SortBool{{}}, Q0}}({eq}{{}}({k1}:{sort}{{}}, {k2}:{sort}{{}}),
                        \dv{{SortBool{{}}}}("true")),
                    \and{{Q0}}(\equals{{{sort}{{}}, Q0}}({k1}:{sort}{{}}, {k2}:{sort}{{}}), \top{{Q0}}())))
                [UNIQUE'Unds'ID{{}}("{id}"), simplification{{}}()]"#
            )
        };
        let k_claim = |id: &str, k1: &str, k2: &str| k_claim_at(id, "eqK", "SortK", k1, k2);
        let extra = [
            r#"hooked-symbol subInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.sub"), smt-hook{}("-")]
                hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
                sort SortK{} []
                hooked-symbol eqK{}(SortK{}, SortK{}) : SortBool{}
                    [function{}(), total{}(), hook{}("KEQUAL.eq"), smt-hook{}("=")]
                sort SortFoo{} []
                hooked-symbol eqFoo{}(SortFoo{}, SortFoo{}) : SortBool{}
                    [function{}(), total{}(), hook{}("KEQUAL.eq"), smt-hook{}("=")]"#
                .to_owned(),
            term_claim(
                "sub-add",
                &format!("addInt{{}}(VarA:SortInt{{}}, subInt{{}}({zero}, VarI:SortInt{{}}))"),
            ),
            term_claim_at(
                "sub-add-sets",
                "@VarA",
                "@VarI",
                &format!("addInt{{}}(@VarA:SortInt{{}}, subInt{{}}({zero}, @VarI:SortInt{{}}))"),
            ),
            term_claim("sub-add-false", "addInt{}(VarA:SortInt{}, VarI:SortInt{})"),
            k_claim("keq-elements", "VarK1", "VarK2"),
            k_claim("keq-sets", "@VarK1", "@VarK2"),
            k_claim_at("keq-foo", "eqFoo", "SortFoo", "VarK1", "VarK2"),
            sorted_equation(
                "ra",
                "SortInt",
                "SortInt",
                r"\top{R}()",
                "subInt{}(X:SortInt{}, Y:SortInt{})",
            ),
        ]
        .join("\n");
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra);
        let syntax = parse_definition(&source).expect("the claims' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the claims' text loads");
        let integers = Some("kk:t398-hooked-algebraic-attribute (3), kk:t193-hook-eq-user");
        assert_eq!(definition.simplification_proved("sub-add"), integers);
        // The same identity over set variables is not read: an operand may denote no integer or
        // several.
        assert_eq!(definition.simplification_proved("sub-add-sets"), None);
        assert_eq!(definition.simplification_proved("sub-add-false"), None);
        assert_eq!(
            definition.simplification_proved("keq-elements"),
            Some("kk:t32-keq-ite")
        );
        assert_eq!(definition.simplification_proved("keq-sets"), None);
        // `KEQUAL.eq` declared at `(SortFoo, SortFoo)`, not `(SortK, SortK)`: the same sentence
        // over element variables is declined.
        assert_eq!(definition.simplification_proved("keq-foo"), None);
        // A claim by an id the definition does not hold is proved by nothing.
        assert_eq!(definition.simplification_proved("absent"), None);
        // The decision through each: a proved claim passes, the others are withheld.
        let ra = definition
            .function_theory()
            .values()
            .flat_map(std::collections::BTreeMap::values)
            .flatten()
            .find(|rule| {
                matches!(rule.lhs.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == "ra")
            })
            .expect("ra's equation is loaded")
            .clone();
        let applied = |id: &str| std::collections::BTreeSet::from([id.to_owned()]);
        for (id, expected) in [
            ("sub-add", None),
            ("keq-elements", None),
            (
                "sub-add-false",
                Some(ValueNotShown::SimplificationClaim(
                    "sub-add-false".to_owned(),
                )),
            ),
            (
                "keq-sets",
                Some(ValueNotShown::SimplificationClaim("keq-sets".to_owned())),
            ),
            (
                "sub-add-sets",
                Some(ValueNotShown::SimplificationClaim(
                    "sub-add-sets".to_owned(),
                )),
            ),
            (
                "keq-foo",
                Some(ValueNotShown::SimplificationClaim("keq-foo".to_owned())),
            ),
        ] {
            assert_eq!(
                definition.applied_beyond_axioms(&ra, &applied(id)),
                expected,
                "{id}"
            );
        }
    }

    /// The decision through a ceil claim asks, in its run's mode, the reading an instance's
    /// admission rests on, and so does the walk's own definedness of the binding (a8 Q60's
    /// principle for the existence walk): `fa(X) /Int Y` under `requires Y >Int 0` reads
    /// INT.tdiv's claim at `@I1 := fa(X)`, `fa` a symbol whose one value rests on `functional{}()`
    /// alone, kk:t397's `functional-axiom`, which both the instance's admission and the walk's
    /// `\ceil(fa(X))` rest on. A default-mode run shows the value and records the reading once; a
    /// strict run does not show it and stops at t397's point; work no run answers with withholds,
    /// naming the reading in its report. `rf(X, Y) = fa(X)`, with no claim, rests on the walk's
    /// own ask alone, and is asked the same way. The contrast at `@I1 := X` (an element variable,
    /// one element) shows the value in every scope and records nothing.
    #[test]
    fn a_claim_instance_admission_is_asked_in_the_run_mode() {
        let holds = |term: &str, sort: &str| {
            format!(r#"\equals{{SortBool{{}}, {sort}}}({term}, \dv{{SortBool{{}}}}("true"))"#)
        };
        let zero = r#"\dv{SortInt{}}("0")"#;
        let positive = holds(&format!("gtInt{{}}(Y:SortInt{{}}, {zero})"), "R");
        let quotient = |head: &str, dividend: &str| {
            sorted_equation(
                head,
                "SortInt",
                "SortInt",
                &positive,
                &format!("divInt{{}}({dividend}, Y:SortInt{{}})"),
            )
        };
        let set_nonzero = holds(&format!("neInt{{}}(@VarI2:SortInt{{}}, {zero})"), "Q0");
        let full = hooked_ceil_equation(
            "divInt",
            "SortInt",
            &set_nonzero,
            "tdiv-claim",
            ", simplification{}()",
        );
        let extra = r"symbol fa{}(SortInt{}) : SortInt{} [functional{}()]".to_owned();
        let source = HOOK_DOMAIN_TEXT.replace(
            "$EXTRA",
            &[
                quotient("rc", "fa{}(X:SortInt{})"),
                quotient("ra", "X:SortInt{}"),
                sorted_equation(
                    "rf",
                    "SortInt",
                    "SortInt",
                    r"\top{R}()",
                    "fa{}(X:SortInt{})",
                ),
                full,
                extra,
            ]
            .join("\n"),
        );
        let syntax = parse_definition(&source).expect("the claims' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the claims' text loads");
        let equation = |head: &str| {
            definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| {
                    matches!(rule.lhs.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == head)
                })
                .unwrap_or_else(|| panic!("{head}'s equation is loaded"))
                .clone()
        };
        let ra = equation("ra");
        let functional = crate::open_point::ValueCountReading::FunctionalAxiom;
        for head in ["rc", "rf"] {
            let rule = equation(head);
            {
                let run = ReadingScope::enter(ReadingMode::Default);
                assert!(definition.equation_gives_a_value(&rule), "{head}");
                assert_eq!(run.readings(), [functional.reading()], "{head}");
                assert_eq!(run.opened(), None, "{head}");
            }
            {
                let strict = ReadingScope::enter(ReadingMode::Strict);
                assert!(!definition.equation_gives_a_value(&rule), "{head}");
                assert!(strict.readings().is_empty(), "{head}");
                assert_eq!(strict.opened(), Some(functional.point().into()), "{head}");
            }
            assert_eq!(
                definition.equation_value_not_shown(&rule),
                Some(ValueNotShown::AnsweredOpenPoint(vec![functional.reading()])),
                "{head}"
            );
            assert!(!definition.equation_gives_a_value(&rule), "{head}");
        }
        // The decision through the claim names its instance at `fa(X)`.
        let rc = equation("rc");
        assert!(
            definition
                .equation_claim_instances(&rc)
                .iter()
                .any(|(instance, _)| instance.id == "tdiv-claim"
                    && instance.bindings.iter().any(|(_, value)| matches!(
                        value.kind(),
                        TermKind::Application { symbol, .. } if symbol.name.as_ref() == "fa"
                    )))
        );
        // The contrast: an element variable asks nothing.
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let run = ReadingScope::enter(mode);
            assert!(definition.equation_gives_a_value(&ra), "{mode:?}");
            assert!(run.readings().is_empty(), "{mode:?}");
            assert_eq!(run.opened(), None, "{mode:?}");
        }
        assert!(definition.equation_gives_a_value(&ra));
        assert!(!definition.equation_claim_instances(&ra).is_empty());
    }

    /// The unfolding of the applied function equations must be well founded
    /// ([`unfolding_loop`]). With `f(A) = g(A)` the row, `g(A) = f(A)` comes back to the row's
    /// own head (each discharge would assume the other); `p(A) = q(A)` beside `q(A) = p(A)` is a
    /// cycle on heads apart from the row's; `h(A) = notBool(A ==Int 0)`, which names neither,
    /// is no loop, and neither is `p`'s equation alone.
    #[test]
    fn an_unfolding_loop_of_function_equations_is_found() {
        let zero = r#"\dv{SortInt{}}("0")"#;
        let call = |head: &str| format!("{head}{{}}(A:SortInt{{}}, B:SortInt{{}})");
        let extra = [
            r#"hooked-symbol notBool{}(SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.not"), smt-hook{}("not")]
                hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]"#
                .to_owned(),
            binary_equation("f", "SortBool", true, &call("g"), "f-eq", ""),
            binary_equation("g", "SortBool", false, &call("f"), "g-eq", ""),
            binary_equation("p", "SortBool", false, &call("q"), "p-eq", ""),
            binary_equation("q", "SortBool", false, &call("p"), "q-eq", ""),
            binary_equation(
                "h",
                "SortBool",
                false,
                &format!("notBool{{}}(eqInt{{}}(A:SortInt{{}}, {zero}))"),
                "h-eq",
                "",
            ),
        ]
        .join("\n");
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra);
        let syntax = parse_definition(&source).expect("the equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the equations' text loads");
        let equation = |id: &str| {
            Arc::clone(
                definition
                    .function_theory()
                    .values()
                    .flat_map(std::collections::BTreeMap::values)
                    .flatten()
                    .find(|rule| rule.attributes.unique_id == id)
                    .unwrap_or_else(|| panic!("{id} is loaded")),
            )
        };
        let f = equation("f-eq");
        let loop_at = |unfolded: &[&str]| {
            let unfolded: Vec<Arc<RewriteRule>> = unfolded.iter().map(|id| equation(id)).collect();
            unfolding_loop(&f, &unfolded)
        };
        assert_eq!(loop_at(&["g-eq"]), Some("g-eq".to_owned()));
        assert_eq!(loop_at(&["h-eq", "p-eq", "q-eq"]), Some("p-eq".to_owned()));
        assert_eq!(loop_at(&["h-eq"]), None);
        assert_eq!(loop_at(&["h-eq", "p-eq"]), None);
    }

    /// An equation `head(X0) = rhs` over `SortInt` whose argument is `pattern`, under
    /// `requires`, with the id `id` and `attributes` beside it (`, owise{}()`, or nothing).
    fn int_case(
        head: &str,
        pattern: &str,
        requires: &str,
        rhs: &str,
        id: &str,
        attributes: &str,
    ) -> String {
        format!(
            r#"axiom{{R}} \implies{{R}}(
                    \and{{R}}({requires}, \and{{R}}(
                        \in{{SortInt{{}}, R}}(X0:SortInt{{}}, {pattern}), \top{{R}}())),
                    \equals{{SortInt{{}}, R}}(
                        {head}{{}}(X0:SortInt{{}}),
                        \and{{SortInt{{}}}}({rhs}, \top{{SortInt{{}}}}())))
                    [UNIQUE'Unds'ID{{}}("{id}"){attributes}]"#
        )
    }

    /// An obligation over a function application splits over the equations of the function its
    /// argument applies (a8's ruling, 2026-12-04). `f(D, X)`, partial, is `0` at `D = 1` and at
    /// `D = 2` and `10 /Int X` at `D = 3`. `g1(X)` is `1` below 0, `2` at 0 and `3` otherwise
    /// (`owise`): in each case `f` gives a value, the division's in the `owise` case, where `X`
    /// is neither below nor at 0 (no equation above it applies), so `h1(X) = f(g1(X), X)` gives
    /// a value. `g2` lacks the `owise` equation: its guards do not cover `X > 0`, the split is not
    /// taken, and `h2`'s obligation stays owed. `g3` lacks the case at 0: its `owise` case has
    /// `X >= 0` only, the division may have no value, and `h3`'s obligation stays owed. `g4`'s
    /// `owise` case is `4`, where no equation of `f` gives a value: `h4`'s stays owed.
    #[test]
    fn an_obligation_splits_over_the_equations_of_its_argument_function() {
        let holds = |term: &str| {
            format!(r#"\equals{{SortBool{{}}, R}}({term}, \dv{{SortBool{{}}}}("true"))"#)
        };
        let int = |value: &str| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
        let x = "X:SortInt{}";
        let below = holds(&format!("ltInt{{}}(X0:SortInt{{}}, {})", int("0")));
        let at = holds(&format!("eqInt{{}}(X0:SortInt{{}}, {})", int("0")));
        let mut extra = vec![
            r#"hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
                hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]
                symbol f{}(SortInt{}, SortInt{}) : SortInt{} [function{}()]"#
                .to_owned(),
        ];
        for (d, rhs) in [
            ("1", int("0")),
            ("2", int("0")),
            ("3", format!("divInt{{}}({}, X1:SortInt{{}})", int("10"))),
        ] {
            extra.push(format!(
                r#"axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(
                        \in{{SortInt{{}}, R}}(D0:SortInt{{}}, {}),
                        \and{{R}}(\in{{SortInt{{}}, R}}(X1:SortInt{{}}, X:SortInt{{}}), \top{{R}}()))),
                    \equals{{SortInt{{}}, R}}(
                        f{{}}(D0:SortInt{{}}, X1:SortInt{{}}),
                        \and{{SortInt{{}}}}({rhs}, \top{{SortInt{{}}}}())))
                    [UNIQUE'Unds'ID{{}}("f-{d}")]"#,
                int(d)
            ));
        }
        let variants: [(&str, &[(&str, &str)]); 4] = [
            ("1", &[("below", "1"), ("at", "2"), ("owise", "3")]),
            ("2", &[("below", "1"), ("at", "2")]),
            ("3", &[("below", "1"), ("owise", "3")]),
            ("4", &[("below", "1"), ("at", "2"), ("owise", "4")]),
        ];
        for (n, cases) in variants {
            extra.push(format!(
                "symbol g{n}{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
                symbol h{n}{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]"
            ));
            for (case, value) in cases {
                let (requires, attributes) = match *case {
                    "below" => (below.clone(), ""),
                    "at" => (at.clone(), ""),
                    _ => (r"\top{R}()".to_owned(), ", owise{}()"),
                };
                extra.push(int_case(
                    &format!("g{n}"),
                    x,
                    &requires,
                    &int(value),
                    &format!("g{n}-{case}"),
                    attributes,
                ));
            }
            extra.push(int_case(
                &format!("h{n}"),
                x,
                r"\top{R}()",
                &format!("f{{}}(g{n}{{}}(X0:SortInt{{}}), X0:SortInt{{}})"),
                &format!("h{n}-eq"),
                "",
            ));
        }
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra.join("\n"));
        let syntax = parse_definition(&source).expect("the equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the equations' text loads");
        let row = |id: &str| {
            definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| rule.attributes.unique_id == id)
                .unwrap_or_else(|| panic!("{id} is loaded"))
                .clone()
        };
        let h1 = row("h1-eq");
        assert_eq!(definition.equation_value_not_shown(&h1), None);
        assert!(definition.equation_gives_a_value(&h1));
        for id in ["h2-eq", "h3-eq", "h4-eq"] {
            let owed = definition.equation_value_not_shown(&row(id));
            assert!(
                matches!(&owed, Some(ValueNotShown::Owed(obligations)) if !obligations.is_empty()),
                "{id}: {owed:?}"
            );
        }
    }

    /// An equation `head(X0) = rhs` whose argument, of `sort`, is `pattern`, of result `result`,
    /// under `requires`, with the id `id`.
    fn sorted_case(
        head: &str,
        sort: &str,
        result: &str,
        pattern: &str,
        requires: &str,
        rhs: &str,
        id: &str,
    ) -> String {
        format!(
            r#"axiom{{R}} \implies{{R}}(
                    \and{{R}}({requires}, \and{{R}}(
                        \in{{{sort}{{}}, R}}(X0:{sort}{{}}, {pattern}), \top{{R}}())),
                    \equals{{{result}{{}}, R}}(
                        {head}{{}}(X0:{sort}{{}}),
                        \and{{{result}{{}}}}({rhs}, \top{{{result}{{}}}}())))
                    [UNIQUE'Unds'ID{{}}("{id}")]"#
        )
    }

    /// A split whose case is a list of known length is decided by unifying it with an equation's
    /// list pattern element by element (`unification::known_length_lists`, which reads nothing).
    /// `g(X)` is `ListItem(X) ListItem(1)` where `X >=Int 0` and `ListItem(X) ListItem(2)` where
    /// `X <Int 0`, guards that partition `SortInt`. `p2`, partial, has the one equation
    /// `p2(ListItem(A) ListItem(B)) = A`: at each case of `g` its pattern unifies with the case's
    /// 2-element list and applies, so `h2(X) = p2(g(X))` gives a value. `p3`, its twin, differs
    /// only in a 3-element pattern: a 2-element list unifies with no instance of it (sequences of
    /// different lengths), no equation of `p3` applies at either case, and `h3`'s obligation
    /// stays owed.
    #[test]
    fn a_split_over_a_list_of_known_length_unifies_it_element_by_element() {
        let holds = |term: &str| {
            format!(r#"\equals{{SortBool{{}}, R}}({term}, \dv{{SortBool{{}}}}("true"))"#)
        };
        let int = |value: &str| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
        let list = |elements: &[&str]| {
            elements
                .iter()
                .rev()
                .map(|element| format!("listItem{{}}({element})"))
                .reduce(|tail, item| format!("listConcat{{}}({item}, {tail})"))
                .expect("a non-empty list")
        };
        let mut extra = vec![
            r#"hooked-sort SortList{}
                    [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
                hooked-symbol listUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
                hooked-symbol listItem{}(SortInt{}) : SortList{} [function{}(), total{}(), hook{}("LIST.element")]
                hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{}
                    [function{}(), total{}(), hook{}("LIST.concat"), assoc{}(), unit{}(listUnit{}()), element{}(listItem{}())]
                hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
                symbol g{}(SortInt{}) : SortList{} [function{}(), total{}()]
                symbol p2{}(SortList{}) : SortInt{} [function{}()]
                symbol p3{}(SortList{}) : SortInt{} [function{}()]
                symbol h2{}(SortInt{}) : SortInt{} [function{}(), total{}()]
                symbol h3{}(SortInt{}) : SortInt{} [function{}(), total{}()]"#
                .to_owned(),
        ];
        for (case, guard, second) in [
            (
                "ge",
                format!("geInt{{}}(X0:SortInt{{}}, {})", int("0")),
                "1",
            ),
            (
                "lt",
                format!("ltInt{{}}(X0:SortInt{{}}, {})", int("0")),
                "2",
            ),
        ] {
            extra.push(sorted_case(
                "g",
                "SortInt",
                "SortList",
                "X:SortInt{}",
                &holds(&guard),
                &list(&["X0:SortInt{}", &int(second)]),
                &format!("g-{case}"),
            ));
        }
        for (n, pattern) in [
            ("2", list(&["A:SortInt{}", "B:SortInt{}"])),
            ("3", list(&["A:SortInt{}", "B:SortInt{}", "C:SortInt{}"])),
        ] {
            extra.push(sorted_case(
                &format!("p{n}"),
                "SortList",
                "SortInt",
                &pattern,
                r"\top{R}()",
                "A:SortInt{}",
                &format!("p{n}-eq"),
            ));
            extra.push(sorted_case(
                &format!("h{n}"),
                "SortInt",
                "SortInt",
                "X:SortInt{}",
                r"\top{R}()",
                &format!("p{n}{{}}(g{{}}(X0:SortInt{{}}))"),
                &format!("h{n}-eq"),
            ));
        }
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra.join("\n"));
        let syntax = parse_definition(&source).expect("the equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the equations' text loads");
        let row = |id: &str| {
            definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| rule.attributes.unique_id == id)
                .unwrap_or_else(|| panic!("{id} is loaded"))
                .clone()
        };
        let h2 = row("h2-eq");
        assert_eq!(definition.equation_value_not_shown(&h2), None);
        assert!(definition.equation_gives_a_value(&h2));
        let owed = definition.equation_value_not_shown(&row("h3-eq"));
        assert!(
            matches!(&owed, Some(ValueNotShown::Owed(obligations)) if !obligations.is_empty()),
            "h3: {owed:?}"
        );
    }

    /// The split's two further covers (a8's ruling, 2026-12-04). `f(D)`, partial, is `0` at
    /// `D = 1` and at `D = 2`; each `h(X) = f(g(X))`.
    ///
    /// - Guards over a hooked sort that partition it cover with no reading: `g5(N)` is `1` where
    ///   `N >=Int 0` and `2` where `N <Int 0`, so `h5` gives a value. `g6`'s guards `N >Int 0`
    ///   and `N <Int 0` leave `N = 0`, and `h6`'s obligation stays owed: the guards alone differ.
    /// - One case per constructor of a sort built from `a` and `b(_)` covers it where every
    ///   element is the value of one of them, the sort's one-step no junk (ruling a8 2026-12-04,
    ///   Q64). No sentence writes it at `SortAB`, so it rests on the attribute `constructor{}()`
    ///   under kk:t396-ctor-attribute-alone's default `constructors-unless-equated`: `h7` at a
    ///   variable gives a value in a default-mode scope, which records that reading, stops a
    ///   strict one there, and is not shown outside a run (withheld, the cause naming the
    ///   reading). `SortCD`, built from `c` and `d(_)`, writes its no junk (an `\or` marked
    ///   `constructor{}()`): `h10`, `h7`'s twin there, gives a value in every scope and reads
    ///   nothing. Its ground twin `h8(X) = f(g7(b(a())))` matches `g7`'s `b` case outright and
    ///   reads nothing. `g9` lacks the `b` case: `h9` stays owed in every scope.
    /// - No cover reads kk:t710-ctor-terms-finite's `generated`: a recursive `r(b(Y)) = r(Y)`
    ///   would need an induction over the finite terms of `SortAB` to show `h11(X) = f(r(X))`
    ///   defined, which no split makes; its obligation stays owed in every scope and reads
    ///   nothing.
    #[test]
    fn a_split_is_covered_by_hooked_guards_and_by_constructor_cases() {
        use crate::open_point::{
            CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ReadingMode, ReadingScope,
        };
        let holds = |term: &str| {
            format!(r#"\equals{{SortBool{{}}, R}}({term}, \dv{{SortBool{{}}}}("true"))"#)
        };
        let int = |value: &str| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
        let guard = |symbol: &str| holds(&format!("{symbol}{{}}(X0:SortInt{{}}, {})", int("0")));
        let mut extra = vec![
            r#"hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
                sort SortAB{} []
                symbol a{}() : SortAB{} [constructor{}(), functional{}(), injective{}()]
                symbol b{}(SortAB{}) : SortAB{} [constructor{}(), functional{}(), injective{}()]
                symbol f{}(SortInt{}) : SortInt{} [function{}()]
                sort SortCD{} []
                symbol c{}() : SortCD{} [constructor{}(), functional{}(), injective{}()]
                symbol d{}(SortCD{}) : SortCD{} [constructor{}(), functional{}(), injective{}()]
                axiom{} \or{SortCD{}}(c{}(), \or{SortCD{}}(
                    \exists{SortCD{}}(Y:SortCD{}, d{}(Y:SortCD{})), \bottom{SortCD{}}()))
                    [constructor{}()]
                symbol r{}(SortAB{}) : SortInt{} [function{}(), total{}()]"#
                .to_owned(),
        ];
        extra.push(sorted_case(
            "r",
            "SortAB",
            "SortInt",
            "a{}()",
            r"\top{R}()",
            &int("1"),
            "r-a",
        ));
        extra.push(sorted_case(
            "r",
            "SortAB",
            "SortInt",
            "b{}(Y:SortAB{})",
            r"\top{R}()",
            "r{}(Y:SortAB{})",
            "r-b",
        ));
        for d in ["1", "2"] {
            extra.push(int_case(
                "f",
                &int(d),
                r"\top{R}()",
                &int("0"),
                &format!("f-{d}"),
                "",
            ));
        }
        for (n, low, high) in [("5", "geInt", "ltInt"), ("6", "gtInt", "ltInt")] {
            extra.push(format!(
                "symbol g{n}{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
                symbol h{n}{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]"
            ));
            for (case, symbol, value) in [("high", low, "1"), ("low", high, "2")] {
                extra.push(int_case(
                    &format!("g{n}"),
                    "X:SortInt{}",
                    &guard(symbol),
                    &int(value),
                    &format!("g{n}-{case}"),
                    "",
                ));
            }
            extra.push(int_case(
                &format!("h{n}"),
                "X:SortInt{}",
                r"\top{R}()",
                &format!("f{{}}(g{n}{{}}(X0:SortInt{{}}))"),
                &format!("h{n}-eq"),
                "",
            ));
        }
        for (g, cases) in [
            (
                "7",
                &[("a", "a{}()", "1"), ("b", "b{}(Y:SortAB{})", "2")][..],
            ),
            ("9", &[("a", "a{}()", "1")][..]),
        ] {
            extra.push(format!(
                "symbol g{g}{{}}(SortAB{{}}) : SortInt{{}} [function{{}}(), total{{}}()]"
            ));
            for (case, pattern, value) in cases {
                extra.push(sorted_case(
                    &format!("g{g}"),
                    "SortAB",
                    "SortInt",
                    pattern,
                    r"\top{R}()",
                    &int(value),
                    &format!("g{g}-{case}"),
                ));
            }
        }
        extra.push("symbol g10{}(SortCD{}) : SortInt{} [function{}(), total{}()]".to_owned());
        for (case, pattern, value) in [("c", "c{}()", "1"), ("d", "d{}(Y:SortCD{})", "2")] {
            extra.push(sorted_case(
                "g10",
                "SortCD",
                "SortInt",
                pattern,
                r"\top{R}()",
                &int(value),
                &format!("g10-{case}"),
            ));
        }
        for (h, sort, rhs) in [
            ("7", "SortAB", "f{}(g7{}(X0:SortAB{}))"),
            ("8", "SortAB", "f{}(g7{}(b{}(a{}())))"),
            ("9", "SortAB", "f{}(g9{}(X0:SortAB{}))"),
            ("10", "SortCD", "f{}(g10{}(X0:SortCD{}))"),
            ("11", "SortAB", "f{}(r{}(X0:SortAB{}))"),
        ] {
            extra.push(format!(
                "symbol h{h}{{}}({sort}{{}}) : SortInt{{}} [function{{}}(), total{{}}()]"
            ));
            extra.push(sorted_case(
                &format!("h{h}"),
                sort,
                "SortInt",
                &format!("X:{sort}{{}}"),
                r"\top{R}()",
                rhs,
                &format!("h{h}-eq"),
            ));
        }
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra.join("\n"));
        let syntax = parse_definition(&source).expect("the equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the equations' text loads");
        let row = |id: &str| {
            definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| rule.attributes.unique_id == id)
                .unwrap_or_else(|| panic!("{id} is loaded"))
                .clone()
        };
        let owed = |id: &str| {
            let cause = definition.equation_value_not_shown(&row(id));
            assert!(
                matches!(&cause, Some(ValueNotShown::Owed(obligations)) if !obligations.is_empty()),
                "{id}: {cause:?}"
            );
        };

        // (a), (a'): guards over a hooked sort, no reading.
        let default = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(definition.equation_value_not_shown(&row("h5-eq")), None);
        assert!(default.readings().is_empty());
        drop(default);
        assert_eq!(definition.equation_value_not_shown(&row("h5-eq")), None);
        owed("h6-eq");

        // (b): one case per constructor at a variable, no written no junk: t396's default.
        let ab = definition
            .internalize_term(&parse_pattern("a{}()").expect("a term"), &[])
            .expect("a term of SortAB")
            .sort();
        assert!(definition.finite_constructor_heads(&ab).is_none());
        let h7 = row("h7-eq");
        assert_eq!(
            definition.equation_value_not_shown(&h7),
            Some(ValueNotShown::AnsweredOpenPoint(vec![
                CONSTRUCTORS_UNLESS_EQUATED
            ]))
        );
        let default = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(definition.equation_value_not_shown(&h7), None);
        assert_eq!(default.readings(), [CONSTRUCTORS_UNLESS_EQUATED]);
        drop(default);
        let strict = ReadingScope::enter(ReadingMode::Strict);
        assert!(definition.equation_value_not_shown(&h7).is_some());
        assert_eq!(
            strict.opened(),
            Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into())
        );
        drop(strict);

        // (b'): the same cover where a written sentence states the no junk reads nothing.
        let cd = definition
            .internalize_term(&parse_pattern("c{}()").expect("a term"), &[])
            .expect("a term of SortCD")
            .sort();
        assert!(definition.finite_constructor_heads(&cd).is_some());
        let h10 = row("h10-eq");
        assert_eq!(definition.equation_value_not_shown(&h10), None);
        let default = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(definition.equation_value_not_shown(&h10), None);
        assert!(default.readings().is_empty());
        drop(default);
        let strict = ReadingScope::enter(ReadingMode::Strict);
        assert_eq!(definition.equation_value_not_shown(&h10), None);
        assert_eq!(strict.opened(), None);
        drop(strict);

        // (b''): a cover that would need induction over SortAB's finite terms is not made, so
        // t710's `generated` is never asked: owed in every scope, reading nothing.
        owed("h11-eq");
        let default = ReadingScope::enter(ReadingMode::Default);
        owed("h11-eq");
        assert!(default.readings().is_empty());
        drop(default);
        let strict = ReadingScope::enter(ReadingMode::Strict);
        owed("h11-eq");
        assert_eq!(strict.opened(), None);
        drop(strict);

        // (c): the ground twin reads nothing.
        assert_eq!(definition.equation_value_not_shown(&row("h8-eq")), None);
        let default = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(definition.equation_value_not_shown(&row("h8-eq")), None);
        assert!(default.readings().is_empty());
        drop(default);

        // The contrast: without the `b` case the constructors do not cover, in any scope.
        owed("h9-eq");
        let default = ReadingScope::enter(ReadingMode::Default);
        owed("h9-eq");
        assert!(default.readings().is_empty());
        drop(default);
    }

    /// MEMGEN: the overload members of a sort are generators of kk:t396-ctor-attribute-alone's
    /// default no junk with or without `constructor{}()` (t396 [ruling.kore], members bullet), so
    /// a cover by constructors must cover them too: `SortPM`'s generators are the constructor `p`
    /// and the members `m` and `n` of `m(X) = n(X)` carrying `symbol-overload{}(m, n)`, neither a
    /// constructor. The contrast, the same text without that axiom (a bare equation without the
    /// attribute is a sentence the load does not read): `p` alone.
    #[test]
    fn a_cover_by_constructors_reads_the_overload_members_of_the_sort() {
        let overloaded = r"axiom{R} \equals{SortPM{}, R}(m{}(X:SortPM{}), n{}(X:SortPM{})) [symbol-overload{}(m{}(), n{}())]";
        let text = |overload: &str, member: &str| {
            let extra = format!(
                r"sort SortPM{{}} []
                symbol p{{}}() : SortPM{{}} [constructor{{}}(), functional{{}}()]
                symbol m{{}}(SortPM{{}}) : SortPM{{}} [{member}]
                symbol n{{}}(SortPM{{}}) : SortPM{{}} [{member}]
                {overload}"
            );
            HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra)
        };
        let generators_of = |overload: &str, member: &str| {
            let syntax = parse_definition(&text(overload, member)).expect("the text parses");
            let definition =
                BackendDefinition::internalize(&syntax, "MAIN").expect("the text loads");
            let pm = definition
                .internalize_term(&parse_pattern("p{}()").expect("a term"), &[])
                .expect("a term of SortPM")
                .sort();
            definition.sort_constructors(&pm).map(|names| {
                names
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<String>>()
            })
        };
        let generators = |overload: &str| generators_of(overload, "anywhere{}(), functional{}()");
        assert_eq!(
            generators(overloaded),
            Some(vec!["p".to_owned(), "m".to_owned(), "n".to_owned()])
        );
        assert_eq!(generators(""), Some(vec!["p".to_owned()]));
        // MEMGEN-2 (t396 (14), KCore's narrowing of 2026-12-05): a member carrying `function{}()`
        // is no generator (its values are elements the generators build), so `p` alone, as
        // without the overload axiom.
        for function in ["function{}()", "function{}(), total{}()"] {
            assert_eq!(
                generators_of(overloaded, function),
                Some(vec!["p".to_owned()]),
                "{function}"
            );
        }
    }

    /// AUDIT396 (a8's ruling from KCore): a cover by constructors is a decision, so it reads the
    /// whole generator set of kk:t396-ctor-attribute-alone's no junk (its (14)). `SortPQ` is built
    /// from `p` and the parametric `q{S}(S)`, both carrying `constructor{}()`, and writes no
    /// no-junk sentence: `q{SortInt{}}(0)` is an element of `SortPQ` no case of `g` (`p` alone)
    /// covers, so `h(X) = f(g(X))` stays owed in every scope, where a list without `q` read `p`
    /// as the sort's one constructor and gave a value under `constructors-unless-equated`. The
    /// contrast: `SortAB`'s twin `h7` keeps its value (`a_split_is_covered_by_...`).
    #[test]
    fn a_cover_by_constructors_reads_a_parametric_constructor_of_the_sort() {
        use crate::open_point::{ReadingMode, ReadingScope};
        let int = |value: &str| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
        let mut extra = vec![
            r#"sort SortPQ{} []
                symbol p{}() : SortPQ{} [constructor{}(), functional{}(), injective{}()]
                symbol q{S}(S) : SortPQ{} [constructor{}(), functional{}(), injective{}()]
                symbol f{}(SortInt{}) : SortInt{} [function{}()]
                symbol g{}(SortPQ{}) : SortInt{} [function{}(), total{}()]
                symbol h{}(SortPQ{}) : SortInt{} [function{}(), total{}()]"#
                .to_owned(),
            sorted_case(
                "g",
                "SortPQ",
                "SortInt",
                "p{}()",
                r"\top{R}()",
                &int("1"),
                "g-p",
            ),
            sorted_case(
                "h",
                "SortPQ",
                "SortInt",
                "X:SortPQ{}",
                r"\top{R}()",
                "f{}(g{}(X0:SortPQ{}))",
                "h-eq",
            ),
        ];
        extra.push(int_case("f", &int("1"), r"\top{R}()", &int("0"), "f-1", ""));
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra.join("\n"));
        let syntax = parse_definition(&source).expect("the equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the equations' text loads");
        let pq = definition
            .internalize_term(&parse_pattern("p{}()").expect("a term"), &[])
            .expect("a term of SortPQ")
            .sort();
        assert_eq!(definition.sort_constructors(&pq), None);
        let h = definition
            .function_theory()
            .values()
            .flat_map(std::collections::BTreeMap::values)
            .flatten()
            .find(|rule| rule.attributes.unique_id == "h-eq")
            .expect("h-eq is loaded")
            .clone();
        for mode in [None, Some(ReadingMode::Default), Some(ReadingMode::Strict)] {
            let scope = mode.map(ReadingScope::enter);
            let cause = definition.equation_value_not_shown(&h);
            assert!(
                matches!(&cause, Some(ValueNotShown::Owed(obligations)) if !obligations.is_empty()),
                "{mode:?}: {cause:?}"
            );
            if let Some(scope) = scope {
                assert!(scope.readings().is_empty(), "{mode:?}");
                assert_eq!(scope.opened(), None, "{mode:?}");
            }
        }
    }

    /// The validator of ceil claims at heads no hook carries (`claim_validation`), one accepting
    /// and one rejecting pin per obligation, each claim `\ceil(sN(X)) = \top` over `SortCD`, built
    /// from `c` and `d(_)` with its no junk written, or over `SortAB`, whose no junk is the
    /// attribute's alone. `f` is partial, defined at `1` and `2`; `g(c) = 1`, `g(d(Y)) = 2`.
    ///
    /// - Cover: `s1(c) = 1`, `s1(d(Y)) = s1(Y)` is validated; `s2`, without the `d` case, is
    ///   withheld. `sab`, `s1`'s twin over `SortAB`, is validated with its cover resting on the
    ///   attribute `constructor{}()` alone, kk:t396's `constructors-unless-equated` (ruling a8
    ///   Q-CV3): a default-mode scope records it beside `generated`, and a strict one stops once,
    ///   at both points together.
    /// - Shrink: `s1`'s call is at `Y`, a proper subterm the case binds under `d`, an induction
    ///   on finite constructor terms, which rests on kk:t710-ctor-terms-finite's `generated` and
    ///   on no constructor's no confusion. The gate carries that (`Proof::generated`) and asks it
    ///   where the claim is applied (`CeilClaimGate::withheld_in_scope`): a default-mode scope
    ///   applies it and records `generated` alone, a strict one stops at the point, work no run
    ///   answers withholds it. `s3(d(Y)) = s3(d(Y))` does not shrink, and is withheld.
    /// - Other partial calls: `s5(d(Y)) = f(g(Y))` is validated, the call of `f` shown by a split
    ///   over `g`'s equations, with no recursion and so no reading: applied in every scope.
    ///   `s4(d(Y)) = f(s4(Y))` is withheld: `f` at `s4(Y)`'s unknown value is not shown.
    /// - Self-discharge: no claim is used in its own proof. `s6(X) = s6(X)`'s claim would
    ///   discharge the call its walk leaves; it is withheld, its call at the same argument. `s1`'s
    ///   walk leaves its call to the induction, not to its claim.
    #[test]
    fn a_ceil_claim_at_an_unhooked_head_is_validated_by_each_obligation() {
        use crate::open_point::{
            CONSTRUCTOR_TERMS_GENERATED, CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ReadingMode,
            ReadingScope,
        };
        let int = |value: &str| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
        let claim = |head: &str, sort: &str| {
            format!(
                r#"axiom{{R, Q0}} \implies{{R}}(\top{{R}}(), \equals{{Q0, R}}(
                    \ceil{{SortInt{{}}, Q0}}({head}{{}}(X:{sort}{{}})), \top{{Q0}}()))
                    [UNIQUE'Unds'ID{{}}("{head}-ceil"), simplification{{}}()]"#
            )
        };
        let mut extra = vec![
            r#"sort SortAB{} []
                symbol a{}() : SortAB{} [constructor{}(), functional{}(), injective{}()]
                symbol b{}(SortAB{}) : SortAB{} [constructor{}(), functional{}(), injective{}()]
                sort SortCD{} []
                symbol c{}() : SortCD{} [constructor{}(), functional{}(), injective{}()]
                symbol d{}(SortCD{}) : SortCD{} [constructor{}(), functional{}(), injective{}()]
                axiom{} \or{SortCD{}}(c{}(), \or{SortCD{}}(
                    \exists{SortCD{}}(Y:SortCD{}, d{}(Y:SortCD{})), \bottom{SortCD{}}()))
                    [constructor{}()]
                symbol f{}(SortInt{}) : SortInt{} [function{}()]
                symbol g{}(SortCD{}) : SortInt{} [function{}()]"#
                .to_owned(),
        ];
        for d in ["1", "2"] {
            extra.push(int_case(
                "f",
                &int(d),
                r"\top{R}()",
                &int("0"),
                &format!("f-{d}"),
                "",
            ));
        }
        for (case, pattern, value) in [("c", "c{}()", "1"), ("d", "d{}(Y:SortCD{})", "2")] {
            extra.push(sorted_case(
                "g",
                "SortCD",
                "SortInt",
                pattern,
                r"\top{R}()",
                &int(value),
                &format!("g-{case}"),
            ));
        }
        let one = int("1");
        let one = one.as_str();
        // A function's name, its argument sort, and its cases (name, pattern, right side).
        type Function<'a> = (&'a str, &'a str, &'a [(&'a str, &'a str, &'a str)]);
        let functions: [Function<'_>; 7] = [
            (
                "s1",
                "SortCD",
                &[
                    ("c", "c{}()", one),
                    ("d", "d{}(Y:SortCD{})", "s1{}(Y:SortCD{})"),
                ],
            ),
            ("s2", "SortCD", &[("c", "c{}()", one)]),
            (
                "s3",
                "SortCD",
                &[
                    ("c", "c{}()", one),
                    ("d", "d{}(Y:SortCD{})", "s3{}(d{}(Y:SortCD{}))"),
                ],
            ),
            (
                "s4",
                "SortCD",
                &[
                    ("c", "c{}()", one),
                    ("d", "d{}(Y:SortCD{})", "f{}(s4{}(Y:SortCD{}))"),
                ],
            ),
            (
                "s5",
                "SortCD",
                &[
                    ("c", "c{}()", one),
                    ("d", "d{}(Y:SortCD{})", "f{}(g{}(Y:SortCD{}))"),
                ],
            ),
            ("s6", "SortCD", &[("x", "X:SortCD{}", "s6{}(X0:SortCD{})")]),
            (
                "sab",
                "SortAB",
                &[
                    ("a", "a{}()", one),
                    ("b", "b{}(Y:SortAB{})", "sab{}(Y:SortAB{})"),
                ],
            ),
        ];
        for (head, sort, cases) in functions {
            extra.push(format!(
                "symbol {head}{{}}({sort}{{}}) : SortInt{{}} [function{{}}()]"
            ));
            for (case, pattern, rhs) in cases {
                extra.push(sorted_case(
                    head,
                    sort,
                    "SortInt",
                    pattern,
                    r"\top{R}()",
                    rhs,
                    &format!("{head}-{case}"),
                ));
            }
            extra.push(claim(head, sort));
        }
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra.join("\n"));
        let syntax = parse_definition(&source).expect("the claims' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the claims' text loads");
        let gate = |head: &str| {
            ceil_claim_gate(
                &definition,
                &ceil_claim(&definition, &format!("{head}-ceil")),
            )
        };

        // Cover, shrink and self-discharge accepted: an induction on finite constructor terms.
        let CeilClaimGate::Validated(proof) = gate("s1") else {
            panic!("{:?}", gate("s1"));
        };
        assert!(proof.generated && !proof.no_junk_attribute, "{proof:?}");
        // Asked where it is applied: withheld outside a run, applied and recorded in a
        // default-mode run, a stop in a strict one.
        assert!(gate("s1").withheld_in_scope());
        let default = ReadingScope::enter(ReadingMode::Default);
        assert!(!gate("s1").withheld_in_scope());
        assert_eq!(default.readings(), [CONSTRUCTOR_TERMS_GENERATED]);
        drop(default);
        let strict = ReadingScope::enter(ReadingMode::Strict);
        assert!(gate("s1").withheld_in_scope());
        assert_eq!(
            strict.opened(),
            Some(OpenPoint::CONSTRUCTOR_TERMS_FINITE.into())
        );
        drop(strict);

        // Other partial calls accepted, with no recursion: no reading, applied in every scope.
        let CeilClaimGate::Validated(proof) = gate("s5") else {
            panic!("{:?}", gate("s5"));
        };
        assert!(!proof.generated && !proof.no_junk_attribute, "{proof:?}");
        assert!(!gate("s5").withheld_in_scope());
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            assert!(!gate("s5").withheld_in_scope(), "{mode:?}");
            assert!(scope.readings().is_empty(), "{mode:?}");
            assert_eq!(scope.opened(), None, "{mode:?}");
        }

        // The attribute's cover accepted with kk:t396's reading, asked with t710's together:
        // both recorded in a default-mode run, one joint stop in a strict one.
        let CeilClaimGate::Validated(proof) = gate("sab") else {
            panic!("{:?}", gate("sab"));
        };
        assert!(proof.generated && proof.no_junk_attribute, "{proof:?}");
        assert!(gate("sab").withheld_in_scope());
        let default = ReadingScope::enter(ReadingMode::Default);
        assert!(!gate("sab").withheld_in_scope());
        let mut readings = default.readings();
        readings.sort();
        let mut both = vec![CONSTRUCTORS_UNLESS_EQUATED, CONSTRUCTOR_TERMS_GENERATED];
        both.sort();
        assert_eq!(readings, both);
        drop(default);
        let strict = ReadingScope::enter(ReadingMode::Strict);
        assert!(gate("sab").withheld_in_scope());
        assert_eq!(
            strict.opened(),
            crate::open_point::OpenPoints::joint([
                OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING,
                OpenPoint::CONSTRUCTOR_TERMS_FINITE,
            ])
        );
        assert!(strict.readings().is_empty());
        drop(strict);

        // Each rejection, by its cause: no `d` case (s2), a call that does not shrink (s3), a
        // partial call not shown (s4), a call its own claim would discharge (s6).
        for head in ["s2", "s3", "s4", "s6"] {
            assert!(gate(head).withheld(), "{head}: {:?}", gate(head));
        }
    }

    /// Guards over hooked sorts cover by their Boolean structure (`guard_cases_cover`): each
    /// shape is one kore.k measured refusing at the cover (FNEQ-4C), written over this text's
    /// hooks with `L = lengthBytes(D)` and `N = lengthBytes(S)` where kore.k passes lengths.
    /// Facts and guards are Boolean terms, each required `true`. Every cover reads nothing.
    #[test]
    fn guards_cover_by_their_boolean_structure() {
        use crate::open_point::{ReadingMode, ReadingScope};
        let extra = r#"hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
                hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
                hooked-symbol leInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.le"), smt-hook{}("<=")]
                hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]
                hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
                hooked-symbol subInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.sub"), smt-hook{}("-")]
                hooked-symbol modInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.tmod"), smt-hook{}("mod")]
                hooked-symbol absInt{}(SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.abs")]
                hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.and"), smt-hook{}("and")]
                hooked-symbol orBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.or"), smt-hook{}("or")]
                hooked-symbol notBool{}(SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.not"), smt-hook{}("not")]
                hooked-symbol eqString{}(SortString{}, SortString{}) : SortBool{}
                    [function{}(), total{}(), hook{}("STRING.eq")]
                hooked-symbol neString{}(SortString{}, SortString{}) : SortBool{}
                    [function{}(), total{}(), hook{}("STRING.ne")]
                hooked-symbol lengthString{}(SortString{}) : SortInt{}
                    [function{}(), total{}(), hook{}("STRING.length")]
                hooked-symbol findString{}(SortString{}, SortString{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("STRING.find")]
                hooked-symbol lengthBytes{}(SortBytes{}) : SortInt{}
                    [function{}(), total{}(), hook{}("BYTES.length")]
                symbol msByte{}(SortInt{}) : SortBool{} [function{}(), total{}()]
                symbol allRadix{}(SortString{}, SortInt{}) : SortBool{} [function{}(), total{}()]
                symbol cuSize{}(SortString{}) : SortInt{} [function{}(), total{}()]"#;
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", extra);
        let syntax = parse_definition(&source).expect("the guards' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the guards' text loads");
        let holds = |term: &str| {
            definition
                .internalize_predicate(
                    &parse_pattern(&format!(
                        r#"\equals{{SortBool{{}}, SortInt{{}}}}(\dv{{SortBool{{}}}}("true"), {term})"#
                    ))
                    .unwrap_or_else(|error| panic!("{term}: {error}")),
                    &[],
                )
                .unwrap_or_else(|error| panic!("{term}: {error}"))
                .0
        };
        let covers = |facts: &[&str], guards: &[&str]| {
            let facts = facts.iter().map(|fact| holds(fact)).collect::<Vec<_>>();
            let guards = guards
                .iter()
                .map(|guard| vec![holds(guard)])
                .collect::<Vec<_>>();
            let default = ReadingScope::enter(ReadingMode::Default);
            let covered = definition.guards_cover(&facts, &guards);
            assert!(default.readings().is_empty(), "{guards:?}");
            covered
        };
        // Every pin is run and the wrong ones are named together at the end.
        let wrong = std::cell::RefCell::new(Vec::new());
        let pin = |label: &'static str, want: bool, facts: &[&str], guards: &[String]| {
            eprintln!("pin {label}");
            let guards = guards.iter().map(String::as_str).collect::<Vec<_>>();
            if covers(facts, &guards) != want {
                wrong.borrow_mut().push(label);
            }
        };
        let and = |left: &str, right: &str| format!("andBool{{}}({left}, {right})");
        let or = |left: &str, right: &str| format!("orBool{{}}({left}, {right})");
        let not = |inner: &str| format!("notBool{{}}({inner})");
        let int = |value: &str| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
        let string = |value: &str| format!(r#"\dv{{SortString{{}}}}("{value}")"#);
        let var = |name: &str| format!("{name}:SortInt{{}}");
        let binary =
            |symbol: &str, left: &str, right: &str| format!("{symbol}{{}}({left}, {right})");
        let lt = |left: &str, right: &str| binary("ltInt", left, right);
        let le = |left: &str, right: &str| binary("leInt", left, right);
        let gt = |left: &str, right: &str| binary("gtInt", left, right);
        let ge = |left: &str, right: &str| binary("geInt", left, right);
        let eq = |left: &str, right: &str| binary("eqInt", left, right);
        let ne = |left: &str, right: &str| binary("neInt", left, right);
        let add = |left: &str, right: &str| binary("addInt", left, right);
        let zero = int("0");
        let b = var("B");

        // powNeg (f83e8e050f24, e741d39f9e1a): `absInt(A) ==Int 1 andBool B <=Int 0` and
        // `absInt(A) =/=Int 1` under `B <Int 0`. The case `absInt(A) ==Int 1` false is the
        // second guard's (`=/=Int` is the negation of `==Int`); the case `B <=Int 0` false is
        // refuted by the fact.
        let abs_one = eq("absInt{}(A:SortInt{})", &int("1"));
        let pow_neg = [
            and(&abs_one, &le(&b, &zero)),
            ne("absInt{}(A:SortInt{})", &int("1")),
        ];
        pin("powNeg", true, &[&lt(&b, &zero)], &pow_neg);
        // Without the fact the guards leave `B >Int 0` at `absInt(A) = 1`.
        pin("powNeg without B < 0", false, &[], &pow_neg);
        pin("powNeg at 0 < B", false, &[&lt(&zero, &b)], &pow_neg);

        // replAtDom (0cfcf79d26d2), kore.k's six guards at L and N lengths: they cover with
        // `N >=Int 0`, a length's range (kk:t405-hook-attribute (12), D at Bytes; the integer
        // readers' range fact). The same guards at a plain `N` leave `N <Int 0`.
        let repl_at = |n: &str| {
            let l = "lengthBytes{}(D:SortBytes{})";
            let i = var("I");
            let end = add(&i, n);
            vec![
                and(&le(&zero, &i), &lt(&end, l)),
                and(&le(&zero, &i), &eq(&end, l)),
                and(
                    &and(&and(&le(&zero, &i), &not(&lt(&end, l))), &not(&eq(&end, l))),
                    &gt(n, &zero),
                ),
                and(&eq(n, &zero), &or(&lt(&i, &zero), &gt(&i, l))),
                and(
                    &and(&and(&lt(&i, &zero), &gt(n, &zero)), &le(&zero, &end)),
                    &lt(&end, l),
                ),
                and(
                    &and(&lt(&i, &zero), &gt(n, &zero)),
                    &or(&lt(&end, &zero), &ge(&end, l)),
                ),
            ]
        };
        let lengths = repl_at("lengthBytes{}(S:SortBytes{})");
        pin("replAtDom", true, &[], &lengths);
        let plain = repl_at(&var("N"));
        pin("replAtDom at a plain N", false, &[], &plain);
        pin(
            "replAtDom at a plain N >= 0",
            true,
            &[&ge(&var("N"), &zero)],
            &plain,
        );

        // msDom (1ed8241e0c25), kore.k's ten guards, `msByte(V)` an atom no reader decides: its
        // two polarities are split as one leaf.
        let ms = {
            let l = "lengthBytes{}(D:SortBytes{})";
            let (i, c) = (var("I"), var("C"));
            let end = add(&i, &c);
            let byte = "msByte{}(V:SortInt{})";
            let inside = and(&and(&gt(&c, &zero), &le(&zero, &i)), &le(&end, l));
            let empty_inside = and(&and(&eq(&c, &zero), &le(&zero, &i)), &lt(&i, l));
            vec![
                and(&inside, byte),
                and(&inside, &not(byte)),
                and(
                    &and(&and(&gt(&c, &zero), &lt(&i, &zero)), &le(&zero, &end)),
                    &lt(&end, l),
                ),
                and(
                    &gt(&c, &zero),
                    &or(
                        &gt(&end, l),
                        &and(&lt(&i, &zero), &or(&lt(&end, &zero), &ge(&end, l))),
                    ),
                ),
                and(&empty_inside, byte),
                and(&empty_inside, &not(byte)),
                and(&and(&eq(&c, &zero), &eq(&i, l)), byte),
                and(
                    &and(
                        &and(&eq(&c, &zero), &not(&eq(&i, l))),
                        &or(&lt(&i, &zero), &gt(&i, l)),
                    ),
                    byte,
                ),
                and(
                    &and(&eq(&c, &zero), &or(&lt(&i, &zero), &ge(&i, l))),
                    &not(byte),
                ),
                lt(&c, &zero),
            ]
        };
        pin("msDom", true, &[], &ms);
        // Without its last guard, `C <Int 0` is left.
        pin("msDom without C < 0", false, &[], &ms[..9]);

        // decDom (213c77c8d36d): `len ==Int 0`, `len >Int 0 andBool len %Int d =/=Int 0` and
        // `... ==Int 0`. At the divisor 8 the remainder is defined wherever `8 =/=Int 0`, so its
        // comparison is split; at `cuSize(E)`, which may be 0, the remainder may have no value,
        // and neither guard holds there: not covered, by that alone.
        let dec = |divisor: &str| {
            let len = "lengthBytes{}(B:SortBytes{})";
            let rest = binary("modInt", len, divisor);
            vec![
                eq(len, &zero),
                and(&gt(len, &zero), &ne(&rest, &zero)),
                and(&gt(len, &zero), &eq(&rest, &zero)),
            ]
        };
        pin("decDom at 8", true, &[], &dec(&int("8")));
        pin(
            "decDom at cuSize(E)",
            false,
            &[],
            &dec("cuSize{}(E:SortString{})"),
        );

        // replaceEmptyBy (47829443cfbb) and firstAt/intLit (ab2af5af0d19, 629a1f5e4abb):
        // `S ==String ""` and `S =/=String ""` are one atom with two polarities.
        let s = "S:SortString{}";
        let empty = binary("eqString", s, &string(""));
        let nonempty = binary("neString", s, &string(""));
        pin(
            "String complement",
            true,
            &[],
            &[empty.clone(), nonempty.clone()],
        );
        let n = var("N");
        pin(
            "replaceEmpty",
            true,
            &[],
            &[
                le(&n, &zero),
                and(&gt(&n, &zero), &empty),
                and(&gt(&n, &zero), &nonempty),
            ],
        );
        // Two different literals are no complement: `S` may be neither.
        let other = binary("eqString", s, &string("a"));
        pin("String non-complement", false, &[], &[empty, other]);

        // lastScan (a81be4e141a1): orBool and andBool nests over lengthString and findString.
        let (j, bound) = (var("J"), var("B"));
        let len = "lengthString{}(S:SortString{})";
        let found = format!("findString{{}}(S:SortString{{}}, T:SortString{{}}, {j})");
        let last_scan = [
            or(&ge(&j, len), &gt(&j, &bound)),
            and(
                &and(&lt(&j, len), &le(&j, &bound)),
                &or(&lt(&found, &zero), &gt(&found, &bound)),
            ),
            and(
                &and(&and(&lt(&j, len), &le(&j, &bound)), &ge(&found, &zero)),
                &le(&found, &bound),
            ),
        ];
        pin("lastScan", true, &[], &last_scan);

        // string2BaseBy at `-1`, `""` (287751dc0ddc): ground comparisons have their values,
        // `"" ==String ""` true, so its guard holds everywhere.
        let radix = format!("allRadix{{}}({}, N:SortInt{{}})", string(""));
        let ground = [
            binary("eqString", &string(""), &string("")),
            and(&binary("neString", &string(""), &string("")), &not(&radix)),
            and(
                &and(
                    &eq(&int("-1"), &zero),
                    &binary("neString", &string(""), &string("")),
                ),
                &radix,
            ),
        ];
        pin("ground string2BaseBy", true, &[], &ground);
        // Without it the other guards are false.
        pin(
            "ground string2BaseBy without the true guard",
            false,
            &[],
            &ground[1..],
        );

        // The reading replAtDom's cover rests on in its case `0 <=Int I`, `I +Int N` past `L`,
        // `N <=Int 0`, `I <=Int L`: the length `N` is pinned to 0 (its range fact), so the key
        // `I +Int N -Int L`, above 0, is bounded through the closed `I - L <= 0` and has no
        // value. Without `N <=Int 0` it is satisfied (`I` 0, `N` 1, `L` 0).
        let (l, n) = (
            "lengthBytes{}(D:SortBytes{})",
            "lengthBytes{}(S:SortBytes{})",
        );
        let end = add(&var("I"), n);
        let past = [
            not(&lt(&end, l)),
            not(&eq(&end, l)),
            le(&var("I"), l),
            le(n, &zero),
        ];
        let past = past.iter().map(|fact| holds(fact)).collect::<Vec<_>>();
        if !crate::confluence::conditions::refuted_by_integers(&definition, &past) {
            wrong
                .borrow_mut()
                .push("a pinned length refutes the sum past L");
        }
        if crate::confluence::conditions::refuted_by_integers(&definition, &past[..3]) {
            wrong
                .borrow_mut()
                .push("an unpinned length leaves the sum past L");
        }
        assert!(wrong.borrow().is_empty(), "{:?}", wrong.borrow());
    }

    /// A left side's alias `\and(p, G)` is a fact of the split's case (ruling a8 Q71,
    /// 2026-12-04). `v(H, X)`, partial, is `0` at `H = 1` and `10 /Int X` at `H = 2`. In kompile's
    /// premise form, `ha(\and(1, G), X) = v(G, X)` applies only where `G = 1`: the split meets
    /// `v`'s row at 1 alone, which matches outright, and `ha` gives a value. `hb`'s alias is 2:
    /// only the division row is met, and its obligation `X =/= 0` stays owed. The contrast
    /// `hc(G, X) = v(G, X)`, the alias absent, leaves `G` free: both rows narrow it, no equation
    /// covers, and the obligation stays owed as before.
    #[test]
    fn a_left_side_alias_is_a_fact_of_the_split() {
        let int = |value: &str| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
        let equation = |head: &str, first: &str, rhs: &str, id: &str| {
            format!(
                r#"axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(
                        \in{{SortInt{{}}, R}}(X0:SortInt{{}}, {first}),
                        \and{{R}}(\in{{SortInt{{}}, R}}(X1:SortInt{{}}, X:SortInt{{}}), \top{{R}}()))),
                    \equals{{SortInt{{}}, R}}(
                        {head}{{}}(X0:SortInt{{}}, X1:SortInt{{}}),
                        \and{{SortInt{{}}}}({rhs}, \top{{SortInt{{}}}}())))
                    [UNIQUE'Unds'ID{{}}("{id}")]"#
            )
        };
        let alias = |value: &str| format!(r"\and{{SortInt{{}}}}({}, G:SortInt{{}})", int(value));
        let call = "v{}(G:SortInt{}, X:SortInt{})";
        let extra = [
            "symbol v{}(SortInt{}, SortInt{}) : SortInt{} [function{}()]".to_owned(),
            equation("v", &int("1"), &int("0"), "v-1"),
            equation(
                "v",
                &int("2"),
                &format!("divInt{{}}({}, X:SortInt{{}})", int("10")),
                "v-2",
            ),
            "symbol ha{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}()]
            symbol hb{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}()]
            symbol hc{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}()]"
                .to_owned(),
            equation("ha", &alias("1"), call, "ha-eq"),
            equation("hb", &alias("2"), call, "hb-eq"),
            equation("hc", "G:SortInt{}", call, "hc-eq"),
        ];
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra.join("\n"));
        let syntax = parse_definition(&source).expect("the equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the equations' text loads");
        let row = |id: &str| {
            definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| rule.attributes.unique_id == id)
                .unwrap_or_else(|| panic!("{id} is loaded"))
                .clone()
        };
        let ha = row("ha-eq");
        let TermKind::Application { arguments, .. } = ha.lhs.kind() else {
            panic!("ha's left side is an application");
        };
        assert!(
            matches!(arguments[0].kind(), TermKind::And(..)),
            "the premise's alias stays a conjunction of the left side"
        );
        assert_eq!(definition.equation_value_not_shown(&ha), None);
        for id in ["hb-eq", "hc-eq"] {
            let owed = definition.equation_value_not_shown(&row(id));
            assert!(
                matches!(&owed, Some(ValueNotShown::Owed(obligations)) if !obligations.is_empty()),
                "{id}: {owed:?}"
            );
        }
    }

    /// An alias `\and(r, G)` gives `G = r` only where `r` denotes at most one element. A
    /// constructor application does so under kk:t400-ctor-functional's `one-value`, so a split
    /// that rests on such an alias asks it where the decision stands on it. `w(K, X)`, partial,
    /// is `0` at `K = k1()` and `10 /Int X` at `K = k2()`. `hk(\and(k1(), G), X) = w(G, X)`
    /// meets only `w`'s row at `k1()` at the alias: a default-mode scope decides and records
    /// `one-value`, a strict one stops at `constructor-term-value-count`, and outside a run the
    /// value is not shown, the cause naming the reading. The subject as written, `w(G, X)`, is
    /// not decided without it (`hn`, the alias absent: both rows narrow `G`, and the `k2()`
    /// case owes `X =/= 0`), so the reading is what the decision rests on. The domain-value
    /// alias of `ha` reads nothing in either scope.
    #[test]
    fn a_constructor_alias_rests_on_its_one_value() {
        use crate::open_point::{ONE_VALUE, ReadingMode, ReadingScope};
        let int = |value: &str| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
        let equation = |head: &str, sort: &str, first: &str, rhs: &str, id: &str| {
            format!(
                r#"axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(
                        \in{{{sort}{{}}, R}}(X0:{sort}{{}}, {first}),
                        \and{{R}}(\in{{SortInt{{}}, R}}(X1:SortInt{{}}, X:SortInt{{}}), \top{{R}}()))),
                    \equals{{SortInt{{}}, R}}(
                        {head}{{}}(X0:{sort}{{}}, X1:SortInt{{}}),
                        \and{{SortInt{{}}}}({rhs}, \top{{SortInt{{}}}}())))
                    [UNIQUE'Unds'ID{{}}("{id}")]"#
            )
        };
        let call = "w{}(G:SortKk{}, X:SortInt{})";
        let extra = [
            "sort SortKk{} []
            symbol k1{}() : SortKk{} [constructor{}()]
            symbol k2{}() : SortKk{} [constructor{}()]
            symbol w{}(SortKk{}, SortInt{}) : SortInt{} [function{}()]
            symbol hk{}(SortKk{}, SortInt{}) : SortInt{} [function{}(), total{}()]
            symbol hn{}(SortKk{}, SortInt{}) : SortInt{} [function{}(), total{}()]
            symbol ha{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}()]
            symbol v{}(SortInt{}, SortInt{}) : SortInt{} [function{}()]"
                .to_owned(),
            equation("w", "SortKk", "k1{}()", &int("0"), "w-1"),
            equation(
                "w",
                "SortKk",
                "k2{}()",
                &format!("divInt{{}}({}, X:SortInt{{}})", int("10")),
                "w-2",
            ),
            equation(
                "hk",
                "SortKk",
                r"\and{SortKk{}}(k1{}(), G:SortKk{})",
                call,
                "hk-eq",
            ),
            equation("hn", "SortKk", "G:SortKk{}", call, "hn-eq"),
            equation("v", "SortInt", &int("1"), &int("0"), "v-1"),
            equation(
                "ha",
                "SortInt",
                &format!(r"\and{{SortInt{{}}}}({}, G:SortInt{{}})", int("1")),
                "v{}(G:SortInt{}, X:SortInt{})",
                "ha-eq",
            ),
        ];
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra.join("\n"));
        let syntax = parse_definition(&source).expect("the equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the equations' text loads");
        let row = |id: &str| {
            definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| rule.attributes.unique_id == id)
                .unwrap_or_else(|| panic!("{id} is loaded"))
                .clone()
        };
        let hk = row("hk-eq");
        assert_eq!(
            definition.equation_value_not_shown(&hk),
            Some(ValueNotShown::AnsweredOpenPoint(vec![ONE_VALUE]))
        );
        let default = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(definition.equation_value_not_shown(&hk), None);
        assert_eq!(default.readings(), [ONE_VALUE]);
        drop(default);
        let strict = ReadingScope::enter(ReadingMode::Strict);
        assert!(definition.equation_value_not_shown(&hk).is_some());
        assert_eq!(
            strict.opened(),
            Some(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into())
        );
        drop(strict);

        // The cause: the written subject is not decided in any scope, reading nothing.
        let hn = row("hn-eq");
        for mode in [None, Some(ReadingMode::Default), Some(ReadingMode::Strict)] {
            let scope = mode.map(ReadingScope::enter);
            let owed = definition.equation_value_not_shown(&hn);
            assert!(
                matches!(&owed, Some(ValueNotShown::Owed(obligations)) if !obligations.is_empty()),
                "hn in {mode:?}: {owed:?}"
            );
            if let Some(scope) = scope {
                assert!(scope.readings().is_empty(), "{mode:?}");
                assert_eq!(scope.opened(), None, "{mode:?}");
            }
        }

        // A domain-value representative owes no reading.
        let ha = row("ha-eq");
        let strict = ReadingScope::enter(ReadingMode::Strict);
        assert_eq!(definition.equation_value_not_shown(&ha), None);
        assert_eq!(strict.opened(), None);
        drop(strict);
    }

    /// The subject as written is split beside the aliased one only as a means to a decision; a
    /// written attempt that decides nothing leaves no trace on the verdict. `u(K, X)`, partial,
    /// is `0` at `k1()`, `fa(X)` at `k2()` (`fa` written `functional{}()` alone, whose one value
    /// rests on kk:t397's `functional-axiom`, withheld in the walk), and `10 /Int X` at `k3()`.
    /// `hd(\and(k3(), G), X) = u(G, X)` meets the division row alone at its alias, which owes
    /// `X =/= 0`: owed, naming it. The written split `u(G, X)` meets the `k2()` row and asks
    /// t397's `functional-axiom` there, provisionally (`functional_axiom_asked`), at instances
    /// `hd` does not apply at; that is no cause of `hd`'s. The attempt is discarded, and its
    /// provisional answer is passed over once, by the decision's mark: its claims' collection is
    /// dropped with it (`held_claims`), so the answer is not also taken off as the collection's,
    /// which would leave the mark one answer short and read as answered otherwise (an
    /// answered-open-point naming no reading).
    ///
    /// `he(G, X) = u(G, X)`, no alias, keeps that split as its only attempt, and is owed too:
    /// the `k3()` row owes `X =/= 0` whatever t397 reads, so its verdict rests on no reading, and
    /// the ask, asked only where the decision gives a value on it (`claim_readings_asked`), is
    /// never asked. (Recorded answered-open-point while the walk's own t397 ask was withheld
    /// inside the walk; since the ask is provisional, ceilclaim6, owed is the honest verdict.)
    /// The cause contrast `hg(G, X) = w(G, X)` differs in the `k3()` row only (`w` is `0` there):
    /// the kept split then decides, resting on that ask among what it rests on, which is the
    /// verdict's (answered-open-point naming `functional-axiom`; a default-mode scope decides and
    /// records it). `hf(\and(k1(), G), X) = u(G, X)` decides at its alias resting on `one-value` alone: a
    /// default-mode scope decides and records just it, the failed written attempt aside.
    #[test]
    fn a_failed_written_split_leaves_no_trace() {
        use crate::open_point::{FUNCTIONAL_AXIOM, ONE_VALUE, ReadingMode, ReadingScope};
        let int = |value: &str| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
        let equation = |head: &str, first: &str, rhs: &str, id: &str| {
            format!(
                r#"axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(
                        \in{{SortKk{{}}, R}}(X0:SortKk{{}}, {first}),
                        \and{{R}}(\in{{SortInt{{}}, R}}(X1:SortInt{{}}, X:SortInt{{}}), \top{{R}}()))),
                    \equals{{SortInt{{}}, R}}(
                        {head}{{}}(X0:SortKk{{}}, X1:SortInt{{}}),
                        \and{{SortInt{{}}}}({rhs}, \top{{SortInt{{}}}}())))
                    [UNIQUE'Unds'ID{{}}("{id}")]"#
            )
        };
        let call = "u{}(G:SortKk{}, X:SortInt{})";
        let alias =
            |constructor: &str| format!(r"\and{{SortKk{{}}}}({constructor}{{}}(), G:SortKk{{}})");
        let extra = [
            "sort SortKk{} []
            symbol k1{}() : SortKk{} [constructor{}()]
            symbol k2{}() : SortKk{} [constructor{}()]
            symbol k3{}() : SortKk{} [constructor{}()]
            symbol fa{}(SortInt{}) : SortInt{} [functional{}()]
            symbol u{}(SortKk{}, SortInt{}) : SortInt{} [function{}()]
            symbol hd{}(SortKk{}, SortInt{}) : SortInt{} [function{}(), total{}()]
            symbol he{}(SortKk{}, SortInt{}) : SortInt{} [function{}(), total{}()]
            symbol hf{}(SortKk{}, SortInt{}) : SortInt{} [function{}(), total{}()]
            symbol w{}(SortKk{}, SortInt{}) : SortInt{} [function{}()]
            symbol hg{}(SortKk{}, SortInt{}) : SortInt{} [function{}(), total{}()]"
                .to_owned(),
            equation("u", "k1{}()", &int("0"), "u-1"),
            equation("u", "k2{}()", "fa{}(X:SortInt{})", "u-2"),
            equation(
                "u",
                "k3{}()",
                &format!("divInt{{}}({}, X:SortInt{{}})", int("10")),
                "u-3",
            ),
            equation("hd", &alias("k3"), call, "hd-eq"),
            equation("he", "G:SortKk{}", call, "he-eq"),
            equation("hf", &alias("k1"), call, "hf-eq"),
            equation("w", "k1{}()", &int("0"), "w-1"),
            equation("w", "k2{}()", "fa{}(X:SortInt{})", "w-2"),
            equation("w", "k3{}()", &int("0"), "w-3"),
            equation("hg", "G:SortKk{}", "w{}(G:SortKk{}, X:SortInt{})", "hg-eq"),
        ];
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra.join("\n"));
        let syntax = parse_definition(&source).expect("the equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the equations' text loads");
        let row = |id: &str| {
            definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| rule.attributes.unique_id == id)
                .unwrap_or_else(|| panic!("{id} is loaded"))
                .clone()
        };
        let hd = definition.equation_value_not_shown(&row("hd-eq"));
        assert!(
            matches!(&hd, Some(ValueNotShown::Owed(obligations)) if !obligations.is_empty()),
            "hd: {hd:?}"
        );
        // `he` rests on no reading: owed in every scope, which reads nothing and opens nothing.
        let he = row("he-eq");
        for mode in [None, Some(ReadingMode::Default), Some(ReadingMode::Strict)] {
            let scope = mode.map(ReadingScope::enter);
            let owed = definition.equation_value_not_shown(&he);
            assert!(
                matches!(&owed, Some(ValueNotShown::Owed(obligations)) if !obligations.is_empty()),
                "he in {mode:?}: {owed:?}"
            );
            if let Some(scope) = scope {
                assert!(scope.readings().is_empty(), "{mode:?}");
                assert_eq!(scope.opened(), None, "{mode:?}");
            }
        }
        // The cause contrast: the kept split rests on t397's ask.
        let hg = row("hg-eq");
        let withheld = definition.equation_value_not_shown(&hg);
        assert!(
            matches!(&withheld, Some(ValueNotShown::AnsweredOpenPoint(readings)) if readings.contains(&FUNCTIONAL_AXIOM)),
            "hg: {withheld:?}"
        );
        let default = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(definition.equation_value_not_shown(&hg), None);
        assert!(default.readings().contains(&FUNCTIONAL_AXIOM));
        drop(default);
        let hf = row("hf-eq");
        assert_eq!(
            definition.equation_value_not_shown(&hf),
            Some(ValueNotShown::AnsweredOpenPoint(vec![ONE_VALUE]))
        );
        let default = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(definition.equation_value_not_shown(&hf), None);
        assert_eq!(default.readings(), [ONE_VALUE]);
        drop(default);
    }

    /// A discarded split attempt's claim instances are not the decision's (a8 Q56 condition 3:
    /// the record lists only the instances the answer held at). `u(K, X)`, partial, is `X /Int 2`
    /// at `k1()`, `X /Int 3` at `k2()` and `fp(X)` at `k3()` (`fp` partial, no value given), with
    /// INT.tdiv's ceil claim. `hd(\and(k1(), G), X) = u(G, X)` decides at its alias (the `k1()`
    /// row alone, an instance at divisor 2); its alias owes the constructor representative's one
    /// value, so the written split `u(G, X)` is tried too, meets the `k2()` row's instance at
    /// divisor 3, fails at `k3()`, and is discarded: its instance is absent from `hd`'s.
    /// `he(G, X) = u(G, X)`, no alias, keeps that split (its only attempt) and is owed at `k3()`:
    /// an owed answer holds at no instance, so none is listed, not even the kept attempt's at
    /// divisor 3 (a8 Q-I1). The cause contrast `hg(G, X) = w(G, X)` differs only at `k3()`, where
    /// `w` is `0`: its kept split discharges every obligation, and its instances at divisors 2
    /// and 3 are listed.
    #[test]
    fn a_discarded_split_attempts_claim_instances_are_not_the_decisions() {
        use crate::open_point::{ReadingMode, ReadingScope};
        let int = |value: &str| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
        let equation = |head: &str, first: &str, rhs: &str, id: &str| {
            format!(
                r#"axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(
                        \in{{SortKk{{}}, R}}(X0:SortKk{{}}, {first}),
                        \and{{R}}(\in{{SortInt{{}}, R}}(X1:SortInt{{}}, X:SortInt{{}}), \top{{R}}()))),
                    \equals{{SortInt{{}}, R}}(
                        {head}{{}}(X0:SortKk{{}}, X1:SortInt{{}}),
                        \and{{SortInt{{}}}}({rhs}, \top{{SortInt{{}}}}())))
                    [UNIQUE'Unds'ID{{}}("{id}")]"#
            )
        };
        let call = "u{}(G:SortKk{}, X:SortInt{})";
        let quotient = |divisor: &str| format!("divInt{{}}(X:SortInt{{}}, {})", int(divisor));
        let zero = int("0");
        let set_nonzero = format!(
            r#"\equals{{SortBool{{}}, Q0}}(neInt{{}}(@VarI2:SortInt{{}}, {zero}), \dv{{SortBool{{}}}}("true"))"#
        );
        let extra = [
            "sort SortKk{} []
            symbol k1{}() : SortKk{} [constructor{}()]
            symbol k2{}() : SortKk{} [constructor{}()]
            symbol k3{}() : SortKk{} [constructor{}()]
            symbol fp{}(SortInt{}) : SortInt{} [function{}()]
            symbol u{}(SortKk{}, SortInt{}) : SortInt{} [function{}()]
            symbol hd{}(SortKk{}, SortInt{}) : SortInt{} [function{}(), total{}()]
            symbol he{}(SortKk{}, SortInt{}) : SortInt{} [function{}(), total{}()]
            symbol w{}(SortKk{}, SortInt{}) : SortInt{} [function{}()]
            symbol hg{}(SortKk{}, SortInt{}) : SortInt{} [function{}(), total{}()]"
                .to_owned(),
            hooked_ceil_equation(
                "divInt",
                "SortInt",
                &set_nonzero,
                "tdiv-claim",
                ", simplification{}()",
            ),
            equation("u", "k1{}()", &quotient("2"), "u-1"),
            equation("u", "k2{}()", &quotient("3"), "u-2"),
            equation("u", "k3{}()", "fp{}(X:SortInt{})", "u-3"),
            equation("hd", r"\and{SortKk{}}(k1{}(), G:SortKk{})", call, "hd-eq"),
            equation("he", "G:SortKk{}", call, "he-eq"),
            equation("w", "k1{}()", &quotient("2"), "w-1"),
            equation("w", "k2{}()", &quotient("3"), "w-2"),
            equation("w", "k3{}()", &zero, "w-3"),
            equation("hg", "G:SortKk{}", "w{}(G:SortKk{}, X:SortInt{})", "hg-eq"),
        ];
        let source = HOOK_DOMAIN_TEXT.replace("$EXTRA", &extra.join("\n"));
        let syntax = parse_definition(&source).expect("the equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the equations' text loads");
        let row = |id: &str| {
            definition
                .function_theory()
                .values()
                .flat_map(std::collections::BTreeMap::values)
                .flatten()
                .find(|rule| rule.attributes.unique_id == id)
                .unwrap_or_else(|| panic!("{id} is loaded"))
                .clone()
        };
        // Whether the decision of `id` lists an instance of the claim binding the literal
        // `divisor` (only the divisor is a literal in these rows).
        let lists = |id: &str, divisor: &str| {
            definition
                .equation_claim_instances(&row(id))
                .iter()
                .filter(|(instance, _)| instance.id == "tdiv-claim")
                .flat_map(|(instance, _)| instance.bindings.iter())
                .any(|(_, value)| {
                    matches!(value.kind(), TermKind::DomainValue { value, .. } if value == divisor)
                })
        };
        assert!(lists("hd-eq", "2"), "the kept attempt's instance");
        assert!(!lists("hd-eq", "3"), "the discarded attempt's instance");
        // `he` is owed, in every scope, and lists no instance at all.
        let he = row("he-eq");
        for mode in [None, Some(ReadingMode::Default)] {
            let _scope = mode.map(ReadingScope::enter);
            let owed = definition.equation_value_not_shown(&he);
            assert!(
                matches!(&owed, Some(ValueNotShown::Owed(obligations)) if !obligations.is_empty()),
                "he in {mode:?}: {owed:?}"
            );
            assert!(
                definition.equation_claim_instances(&he).is_empty(),
                "he in {mode:?}"
            );
        }
        // The cause contrast: the same split, discharging `k3()`, decides in a default-mode
        // scope and lists its instances.
        let hg = row("hg-eq");
        {
            let _default = ReadingScope::enter(ReadingMode::Default);
            assert_eq!(definition.equation_value_not_shown(&hg), None);
        }
        assert!(lists("hg-eq", "2"), "the kept split's instance at k1()");
        assert!(lists("hg-eq", "3"), "the kept split's instance at k2()");
    }

    /// An equation `head(X, Y) = rhs` of a `total` head over the sort `SortSet`, with no
    /// `requires` or `ensures`.
    fn set_equation(head: &str, rhs: &str) -> String {
        format!(
            r#"symbol {head}{{}}(SortSet{{}}, SortSet{{}}) : SortSet{{}} [function{{}}(), total{{}}()]
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(
                        \in{{SortSet{{}}, R}}(X0:SortSet{{}}, X:SortSet{{}}),
                        \and{{R}}(\in{{SortSet{{}}, R}}(Y0:SortSet{{}}, Y:SortSet{{}}), \top{{R}}()))),
                    \equals{{SortSet{{}}, R}}(
                        {head}{{}}(X0:SortSet{{}}, Y0:SortSet{{}}),
                        \and{{SortSet{{}}}}({rhs}, \top{{SortSet{{}}}}())))
                    [label{{}}("{head}-eq")]"#
        )
    }

    /// Whether the equation of `head` in `definition` gives every instance a value.
    fn head_gives_a_value(definition: &BackendDefinition, head: &str) -> bool {
        let rule = definition
            .function_theory()
            .values()
            .flat_map(std::collections::BTreeMap::values)
            .flatten()
            .find(|rule| {
                matches!(rule.lhs.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == head)
            })
            .unwrap_or_else(|| panic!("{head}'s equation is loaded"));
        definition.equation_gives_a_value(rule)
    }

    /// The disjoint concatenation of the library's Set: `X (Y -Set X)` and `(Y -Set X) X` owe
    /// nothing of their own (the difference shares no item with `X`,
    /// kk:t503-set-difference-intersection; a concatenation of sets with no item in common has a
    /// value, kk:t35-set-concat-overlap), so DOMAINS' `X |Set Y = X (Y -Set X)` gives every
    /// instance a value. The contrasts differ only in the shape: `X Y` (no difference) and
    /// `X (X -Set Y)` (a difference whose subtrahend is not the other operand) are not shown;
    /// nor is `X (Y -Set X)` at a `SET.Set` sort that is not the library's, where K's text does
    /// not state the hooks' values.
    #[test]
    fn a_concatenation_of_a_set_and_a_difference_by_it_gives_a_value() {
        let concat = |left: &str, right: &str| format!("setConcat{{}}({left}, {right})");
        let difference = |left: &str, right: &str| format!("setDiff{{}}({left}, {right})");
        let (x, y) = ("X:SortSet{}", "Y:SortSet{}");
        let cases = [
            ("un", concat(x, &difference(y, x)), true),
            ("wn", concat(&difference(y, x), x), true),
            ("vn", concat(x, y), false),
            ("xn", concat(x, &difference(x, y)), false),
        ];
        let equations: String = cases
            .iter()
            .map(|(head, rhs, _)| set_equation(head, rhs))
            .collect::<Vec<_>>()
            .join("\n");
        let source = format!(
            r#"[]
            module MAIN
                sort SortKItem{{}} []
                hooked-sort SortSet{{}}
                    [hook{{}}("SET.Set"), unit{{}}(setUnit{{}}()), element{{}}(setItem{{}}()), concat{{}}(setConcat{{}}())]
                hooked-symbol setUnit{{}}() : SortSet{{}}
                    [function{{}}(), total{{}}(), hook{{}}("SET.unit")]
                hooked-symbol setItem{{}}(SortKItem{{}}) : SortSet{{}}
                    [function{{}}(), total{{}}(), hook{{}}("SET.element")]
                hooked-symbol setConcat{{}}(SortSet{{}}, SortSet{{}}) : SortSet{{}}
                    [function{{}}(), hook{{}}("SET.concat"), assoc{{}}(), comm{{}}()]
                hooked-symbol setDiff{{}}(SortSet{{}}, SortSet{{}}) : SortSet{{}}
                    [function{{}}(), total{{}}(), hook{{}}("SET.difference")]
                {equations}
            endmodule []"#
        );
        let syntax = parse_definition(&source).expect("the set equations' text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the set equations' text loads");
        for (head, _, gives) in &cases {
            assert_eq!(head_gives_a_value(&definition, head), *gives, "{head}");
        }
        // The shape is `SET.concat`'s row of `builtin::HOST_HOOK_DOMAINS` (kk:t35-set-concat-overlap
        // (1), (2)), so the walk states nothing of it outside an equation's instance too: its own
        // definedness is no obligation, where the contrasts' stays the opaque `\ceil`.
        for (head, rhs, gives) in &cases {
            let subject = definition
                .internalize_term(&parse_pattern(rhs).unwrap(), &[])
                .unwrap();
            let own = apply_ceil_equation(&definition, &subject);
            assert_eq!(own.as_deref() == Some(&[][..]), *gives, "{head}: {own:?}");
            let walked = ceil_term(&definition, &subject).unwrap();
            assert_eq!(
                walked.contains(&Predicate::Ceil(subject.clone())),
                !*gives,
                "{head}: {walked:?}"
            );
        }
        // The same shape at `collection_definition`'s `SortSet`, whose element is `SortKey`.
        let other = collection_definition(&format!(
            r#"hooked-symbol setDiff{{}}(SortSet{{}}, SortSet{{}}) : SortSet{{}}
                    [function{{}}(), total{{}}(), hook{{}}("SET.difference")]
                {}"#,
            set_equation("un", &cases[0].1)
        ));
        assert!(!head_gives_a_value(&other, "un"), "un at another Set sort");
    }

    /// A text with the library's Map and Set (elements at `SortKItem`), Int keys injected.
    fn library_collections_definition() -> BackendDefinition {
        let source = r#"[]
            module MAIN
                sort SortKItem{} []
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                symbol inj{From, To}(From) : To [sortInjection{}()]
                axiom{R} \exists{R}(Y:SortKItem{}, \equals{SortKItem{}, R}(Y:SortKItem{}, inj{SortInt{}, SortKItem{}}(X:SortInt{})))
                    [subsort{SortInt{}, SortKItem{}}()]
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                hooked-symbol mapUnit{}() : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                hooked-sort SortSet{}
                    [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
                hooked-symbol setUnit{}() : SortSet{}
                    [function{}(), total{}(), hook{}("SET.unit")]
                hooked-symbol setItem{}(SortKItem{}) : SortSet{}
                    [function{}(), total{}(), hook{}("SET.element")]
                hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{}
                    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}()]
            endmodule []"#;
        let syntax = parse_definition(source).expect("the library collections' text parses");
        BackendDefinition::internalize(&syntax, "MAIN")
            .expect("the library collections' text loads")
    }

    /// `MAP.concat`'s row of `builtin::HOST_HOOK_DOMAINS` (kk:t36-map-concat: a value exactly
    /// where the two maps have no key in common). The shared key test, [`keys_disjoint`], shows
    /// two maps that list their keys pairwise apart disjoint (`1 |-> 2` and `3 |-> 4`), not two
    /// with a key in common (`1 |-> 2` and `1 |-> 3`), and never an operand of unknown keys (a
    /// map variable); sets alike. The term builder merges the first two concatenations into one
    /// map each, so their definedness is the map's own, which the walk states: nothing at apart
    /// keys, and no value at the repeated key `1`. The row meets only `M N`, two operands of
    /// unknown keys, where it gives no domain and the walk leaves the opaque `\ceil`. At a Map sort
    /// whose element is not at `KItem` (`collection_definition`'s) the row is not read: the
    /// contrast differs only in the sort.
    #[test]
    fn map_concatenation_is_defined_where_its_listed_keys_are_apart() {
        let definition = library_collections_definition();
        let term = |source: &str| {
            definition
                .internalize_term(&parse_pattern(source).unwrap(), &[])
                .unwrap()
        };
        let key =
            |n: u8| format!(r#"inj{{SortInt{{}}, SortKItem{{}}}}(\dv{{SortInt{{}}}}("{n}"))"#);
        let binding = |k: u8, v: u8| format!("mapItem{{}}({}, {})", key(k), key(v));
        let concat = |left: &str, right: &str| format!("mapConcat{{}}({left}, {right})");
        let map_variable = term("M:SortMap{}");
        assert!(keys_disjoint(
            &definition,
            &term(&binding(1, 2)),
            &term(&binding(3, 4))
        ));
        assert!(!keys_disjoint(
            &definition,
            &term(&binding(1, 2)),
            &term(&binding(1, 3))
        ));
        assert!(!keys_disjoint(
            &definition,
            &term(&binding(1, 2)),
            &map_variable
        ));
        let item = |n: u8| term(&format!("setItem{{}}({})", key(n)));
        assert!(keys_disjoint(&definition, &item(1), &item(2)));
        assert!(!keys_disjoint(&definition, &item(1), &item(1)));
        assert!(!keys_disjoint(&definition, &item(1), &term("S:SortSet{}")));

        let apart = term(&concat(&binding(1, 2), &binding(3, 4)));
        assert!(
            matches!(apart.kind(), TermKind::Map { rest: None, .. }),
            "{apart:?}"
        );
        assert_eq!(ceil_term(&definition, &apart).unwrap(), Vec::new());
        let shared = term(&concat(&binding(1, 2), &binding(1, 3)));
        assert!(
            matches!(shared.kind(), TermKind::Map { rest: None, .. }),
            "{shared:?}"
        );
        // The repeated key's disequality with itself, `\not(1 = 1)`: false at every valuation.
        let one = term(&key(1));
        let walked = ceil_term(&definition, &shared).unwrap();
        assert!(
            walked.contains(&Predicate::Not(Arc::new(Predicate::Equals(
                one.clone(),
                one
            )))),
            "{walked:?}"
        );

        let opaque = term(&concat("M:SortMap{}", "N:SortMap{}"));
        let TermKind::Application { symbol, .. } = opaque.kind() else {
            panic!("two map variables stay one application: {opaque:?}");
        };
        assert_eq!(
            crate::builtin::host_hook_row(&definition, symbol).map(|row| row.hook),
            Some("MAP.concat")
        );
        assert!(crate::builtin::host_hook_domain(&definition, &opaque).is_none());
        assert!(!disjoint_map_concatenation(&definition, &opaque));
        let walked = ceil_term(&definition, &opaque).unwrap();
        assert!(
            walked.contains(&Predicate::Ceil(opaque.clone())),
            "{walked:?}"
        );

        let other = collection_definition("");
        let other_opaque = other
            .internalize_term(
                &parse_pattern("mapConcat{}(M:SortMap{}, N:SortMap{})").unwrap(),
                &[],
            )
            .unwrap();
        let TermKind::Application { symbol, .. } = other_opaque.kind() else {
            panic!("two map variables stay one application: {other_opaque:?}");
        };
        assert!(crate::builtin::host_hook_row(&other, symbol).is_none());
    }

    /// A text with a Map cell collection `<accts>` of `<acct>` instances keyed on an Int, and a
    /// Set cell collection `<items>` of `<item>` instances, in the shapes the reader's test of
    /// kk:t405-hook-attribute [ruling.kore] (5) reads (`query::cell_collection_sort`); beside
    /// them `SortZMap` and `SortZSet`, the same declarations at sorts no collection cell holds.
    fn cell_collections_definition() -> BackendDefinition {
        let source = r#"[]
            module MAIN
                sort SortKItem{} []
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortAcctCell{} [] sort SortAcctsCell{} []
                sort SortItemCell{} [] sort SortItemsCell{} []
                symbol acct{}(SortInt{}) : SortAcctCell{}
                    [cell{}(), constructor{}(), functional{}(), injective{}()]
                symbol accts{}(SortAcctCellMap{}) : SortAcctsCell{}
                    [cell{}(), constructor{}(), functional{}(), injective{}()]
                symbol item{}(SortInt{}) : SortItemCell{}
                    [cell{}(), constructor{}(), functional{}(), injective{}()]
                symbol items{}(SortItemCellSet{}) : SortItemsCell{}
                    [cell{}(), constructor{}(), functional{}(), injective{}()]
                hooked-sort SortAcctCellMap{}
                    [hook{}("MAP.Map"), unit{}(cmUnit{}()), element{}(cmItem{}()), concat{}(cmConcat{}())]
                hooked-symbol cmUnit{}() : SortAcctCellMap{} [function{}(), hook{}("MAP.unit")]
                hooked-symbol cmItem{}(SortInt{}, SortAcctCell{}) : SortAcctCellMap{}
                    [function{}(), hook{}("MAP.element")]
                hooked-symbol cmConcat{}(SortAcctCellMap{}, SortAcctCellMap{}) : SortAcctCellMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                hooked-sort SortItemCellSet{}
                    [hook{}("SET.Set"), unit{}(csUnit{}()), element{}(csItem{}()), concat{}(csConcat{}())]
                hooked-symbol csUnit{}() : SortItemCellSet{} [function{}(), hook{}("SET.unit")]
                hooked-symbol csItem{}(SortItemCell{}) : SortItemCellSet{}
                    [function{}(), hook{}("SET.element")]
                hooked-symbol csConcat{}(SortItemCellSet{}, SortItemCellSet{}) : SortItemCellSet{}
                    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}()]
                hooked-sort SortZMap{}
                    [hook{}("MAP.Map"), unit{}(zmUnit{}()), element{}(zmItem{}()), concat{}(zmConcat{}())]
                hooked-symbol zmUnit{}() : SortZMap{} [function{}(), hook{}("MAP.unit")]
                hooked-symbol zmItem{}(SortInt{}, SortAcctCell{}) : SortZMap{}
                    [function{}(), hook{}("MAP.element")]
                hooked-symbol zmConcat{}(SortZMap{}, SortZMap{}) : SortZMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                hooked-sort SortZSet{}
                    [hook{}("SET.Set"), unit{}(zsUnit{}()), element{}(zsItem{}()), concat{}(zsConcat{}())]
                hooked-symbol zsUnit{}() : SortZSet{} [function{}(), hook{}("SET.unit")]
                hooked-symbol zsItem{}(SortItemCell{}) : SortZSet{}
                    [function{}(), hook{}("SET.element")]
                hooked-symbol zsConcat{}(SortZSet{}, SortZSet{}) : SortZSet{}
                    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}()]
            endmodule []"#;
        let syntax = parse_definition(source).expect("the cell collections' text parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the cell collections' text loads")
    }

    /// `MAP.concat`'s and `SET.concat`'s rows of `builtin::HOST_HOOK_DOMAINS` at a cell
    /// collection's sort (kk:t405-hook-attribute [ruling] A, [ruling.kore] (5)): the concatenation
    /// of two Map collections with no key in common is the collection of both, and of two Set
    /// collections with no instance in common likewise, so the rows are read there and give a
    /// value exactly where their evaluators show the operands disjoint ([`keys_disjoint`]:
    /// `1 |-> _` and `2 |-> _` apart, `1 |-> _` twice not). The term builder merges two operands
    /// that list their keys into one collection, whose definedness the walk states (nothing at
    /// apart keys, no value at a shared Map key); the row meets `L R`, two operands of unknown
    /// keys, where it shows nothing and gives no domain. The contrast differs only in the sort:
    /// `SortZMap` and `SortZSet` pass no reader's test, K's text does not state the hooks there
    /// (t207 (7)), and no row is read.
    #[test]
    fn cell_collection_concatenation_is_defined_where_its_listed_keys_are_apart() {
        let definition = cell_collections_definition();
        let term = |source: &str| {
            definition
                .internalize_term(&parse_pattern(source).unwrap(), &[])
                .unwrap()
        };
        let int = |n: u8| format!(r#"\dv{{SortInt{{}}}}("{n}")"#);
        let binding =
            |item: &str, n: u8| term(&format!("{item}{{}}({}, acct{{}}({}))", int(n), int(n)));
        // `concat(L, R)` of two variables: one application, its symbol the row's.
        let opaque = |concat: &str, sort: &str| {
            let opaque = term(&format!("{concat}{{}}(L:{sort}{{}}, R:{sort}{{}})"));
            let TermKind::Application { symbol, .. } = opaque.kind() else {
                panic!("two variables stay one application: {opaque:?}");
            };
            (symbol.clone(), opaque)
        };
        assert!(keys_disjoint(
            &definition,
            &binding("cmItem", 1),
            &binding("cmItem", 2)
        ));
        assert!(!keys_disjoint(
            &definition,
            &binding("cmItem", 1),
            &binding("cmItem", 1)
        ));
        let apart = term(&format!(
            "cmConcat{{}}({}, {})",
            format_args!("cmItem{{}}({}, acct{{}}({}))", int(1), int(1)),
            format_args!("cmItem{{}}({}, acct{{}}({}))", int(2), int(2))
        ));
        assert!(
            matches!(apart.kind(), TermKind::Map { rest: None, .. }),
            "{apart:?}"
        );
        assert_eq!(ceil_term(&definition, &apart).unwrap(), Vec::new());
        for (concat, sort, hook) in [
            ("cmConcat", "SortAcctCellMap", "MAP.concat"),
            ("csConcat", "SortItemCellSet", "SET.concat"),
        ] {
            let (symbol, opaque) = opaque(concat, sort);
            assert_eq!(
                crate::builtin::host_hook_row(&definition, &symbol).map(|row| row.hook),
                Some(hook),
                "{concat}"
            );
            assert!(
                crate::builtin::host_hook_domain(&definition, &opaque).is_none(),
                "{concat}"
            );
        }
        for (concat, sort) in [("zmConcat", "SortZMap"), ("zsConcat", "SortZSet")] {
            let (symbol, _) = opaque(concat, sort);
            assert!(
                crate::builtin::host_hook_row(&definition, &symbol).is_none(),
                "{concat}"
            );
        }
    }

    /// A total head `{head}(X) = rhs` over `SortInt`, of result sort `result`, for
    /// [`selector_text`].
    fn spine_equation(head: &str, rhs: &str, result: &str) -> String {
        format!(
            r#"symbol {head}{{}}(SortInt{{}}) : {result} [function{{}}(), total{{}}()]
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(
                        \in{{SortInt{{}}, R}}(X0:SortInt{{}}, X:SortInt{{}}), \top{{R}}())),
                    \equals{{{result}, R}}(
                        {head}{{}}(X0:SortInt{{}}),
                        \and{{{result}}}({rhs}, \top{{{result}}}())))
                    [label{{}}("{head}-eq")]"#
        )
    }

    /// A kompiled-style text: the prelude's `kseq` and `dotk`, a sort `SortS` below `SortKItem`,
    /// the checked selector `pj` (K's cast `{_}:>S`) with its forward equation, its image-domain
    /// row and its guarded inverse, as kompile writes them for `project:S`; `q`, a partial
    /// function with the same image-domain row as its only sentence (no selector); `lk`, a
    /// partial function with no sentence (standing for a hooked lookup); `t`, a total one; and
    /// `extra`.
    fn selector_text(extra: &str) -> BackendDefinition {
        let inj = |term: &str| format!("inj{{SortS{{}}, SortKItem{{}}}}({term})");
        let singleton = |term: &str| format!("kseq{{}}({}, dotk{{}}())", inj(term));
        let domain_row = |head: &str, label: &str| {
            format!(
                r#"axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{R, R}}(
                    \ceil{{SortS{{}}, R}}({head}{{}}(I:SortK{{}})),
                    \exists{{R}}(V:SortS{{}}, \equals{{SortK{{}}, R}}(I:SortK{{}}, {}))))
                    [label{{}}("{label}")]"#,
                singleton("V:SortS{}")
            )
        };
        let source = format!(
            r#"[]
            module MAIN
                sort SortK{{}} []
                sort SortKItem{{}} []
                sort SortS{{}} []
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
                symbol kseq{{}}(SortKItem{{}}, SortK{{}}) : SortK{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol dotk{{}}() : SortK{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol z{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol lk{{}}(SortInt{{}}) : SortKItem{{}} [function{{}}()]
                symbol t{{}}(SortInt{{}}) : SortKItem{{}} [function{{}}(), total{{}}()]
                symbol pj{{}}(SortK{{}}) : SortS{{}} [function{{}}()]
                symbol q{{}}(SortK{{}}) : SortS{{}} [function{{}}()]
                axiom{{R}} \exists{{SortKItem{{}}}}(Y:SortKItem{{}}, \equals{{SortKItem{{}}, SortKItem{{}}}}(Y:SortKItem{{}}, {}))
                    [subsort{{SortS{{}}, SortKItem{{}}}}()]
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(
                        \in{{SortK{{}}, R}}(X0:SortK{{}}, {}), \top{{R}}())),
                    \equals{{SortS{{}}, R}}(pj{{}}(X0:SortK{{}}), \and{{SortS{{}}}}(K:SortS{{}}, \top{{SortS{{}}}}())))
                    [label{{}}("pj-forward")]
                {}
                axiom{{R}} \implies{{R}}(\ceil{{SortS{{}}, R}}(pj{{}}(I:SortK{{}})),
                    \equals{{SortK{{}}, R}}({}, \and{{SortK{{}}}}(I:SortK{{}}, \top{{SortK{{}}}}())))
                    [label{{}}("pj-inverse"), simplification{{}}()]
                {}
                {}
                {}
                {}
                {}
            endmodule []"#,
            inj("X:SortS{}"),
            singleton("K:SortS{}"),
            domain_row("pj", "pj-domain"),
            singleton("pj{}(I:SortK{})"),
            domain_row("q", "q-domain"),
            spine_equation("ka", "kseq{}(t{}(X:SortInt{}), dotk{}())", "SortK{}"),
            spine_equation("kb", "pj{}(kseq{}(lk{}(X:SortInt{}), dotk{}()))", "SortS{}"),
            spine_equation("kc", "q{}(kseq{}(lk{}(X:SortInt{}), dotk{}()))", "SortS{}"),
            extra,
        );
        let syntax = parse_definition(&source).expect("the selector text parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the selector text loads")
    }

    /// The report of why the equation of `head` is not shown to give a value: the cause, and
    /// for an answered point the readings a default-mode walk takes.
    fn spine_report(definition: &BackendDefinition, head: &str) -> String {
        let rule = definition
            .function_theory()
            .values()
            .flat_map(std::collections::BTreeMap::values)
            .flatten()
            .find(|rule| {
                matches!(rule.lhs.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == head)
            })
            .unwrap_or_else(|| panic!("{head}'s equation is loaded"));
        match definition.equation_value_not_shown(rule) {
            None => "-".to_owned(),
            Some(ValueNotShown::AnsweredOpenPoint(readings)) => format!(
                "answered-open-point {}",
                readings
                    .iter()
                    .map(|reading| format!("{}#{}", reading.parameter, reading.reading))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
            Some(other) => other.name().to_owned(),
        }
    }

    /// An existence obligation asks of a K-sequence constructor only its at least one value.
    /// `kseq(t(X), dotk)` at a total head, `t` total, gives a value with nothing asked. The cast
    /// `pj(kseq(lk(X), dotk))` at a checked selector owes only what its domain row leaves of
    /// `lk(X)` (`spine_counts`: `\exists V. lk(X) = inj(V)`), with no reading of
    /// kk:t400-ctor-functional or kk:t397-functional-attribute-alone, since `kseq` and `dotk` pass
    /// the free-constructor test of kk:t396-ctor-attribute-alone (kompile's prelude). Contrasts
    /// that differ only in the cause: the same row at `q`, no checked selector, writes the bound
    /// `kseq` term into a predicate and asks its count (the pair of t400's `one-value` and t397's
    /// `functional-axiom`). The failing side of the free-constructor test (t396's default asked)
    /// is not pinned yet: a variable-left equation does not load (`MalformedEquation`).
    ///
    /// The step from the row's exact `\equals(X, kseq(a, dotk))` to `\exists V. a = inj(V)` needs
    /// `a`'s at most one value. At `lk`, written `function{}()`, it is
    /// kk:t244-eq-many-valued-no-functional's convention ([ruling.kore] (1), (5)), under every
    /// reading: kb records nothing. Contrasts that differ only in that cause: `lf`, written
    /// `functional{}()` alone, has it (and its value) by kk:t397's `functional-axiom` alone, which
    /// kd records; `lp`, written with neither, has none: the row gives `pj(kseq(lp(X), dotk))` no
    /// condition (its instance is not used), so ke is owed as kb is, but not by the row.
    #[test]
    fn a_cast_on_the_k_sequence_spine_asks_no_value_count() {
        let pj = |head: &str| format!("pj{{}}(kseq{{}}({head}{{}}(X:SortInt{{}}), dotk{{}}()))");
        let extra = format!(
            "symbol lf{{}}(SortInt{{}}) : SortKItem{{}} [functional{{}}()]
             symbol lp{{}}(SortInt{{}}) : SortKItem{{}} []
             {}
             {}",
            spine_equation("kd", &pj("lf"), "SortS{}"),
            spine_equation("ke", &pj("lp"), "SortS{}"),
        );
        let definition = selector_text(&extra);
        assert_eq!(spine_report(&definition, "ka"), "-");
        assert_eq!(spine_report(&definition, "kb"), "owed");
        assert_eq!(
            spine_report(&definition, "kc"),
            "answered-open-point constructor-term-value-count#one-value,\
             functional-attribute-meaning#functional-axiom"
        );
        assert_eq!(
            spine_report(&definition, "kd"),
            "answered-open-point functional-attribute-meaning#functional-axiom"
        );
        assert_eq!(spine_report(&definition, "ke"), "owed");
        let condition = |head: &str| {
            let term = definition
                .internalize_term(&parse_pattern(&pj(head)).unwrap(), &[])
                .unwrap();
            ceil_theory_condition(&definition, &term)
        };
        assert!(condition("lk").is_some());
        assert!(condition("lp").is_none());
    }

    const QUOTIENT: &str = "divInt{}(X:SortInt{}, Y:SortInt{})";

    /// `QUOTIENT >Int bound` as a predicate atom over the sort `SortInt`.
    fn quotient_above(bound: &str) -> String {
        format!(
            r#"\equals{{SortBool{{}}, SortInt{{}}}}(\dv{{SortBool{{}}}}("true"), gtInt{{}}({QUOTIENT}, \dv{{SortInt{{}}}}("{bound}")))"#
        )
    }

    fn division_predicate(definition: &BackendDefinition, source: &str) -> Predicate {
        definition
            .internalize_predicate(&parse_pattern(source).unwrap(), &[])
            .unwrap_or_else(|error| panic!("{source}: {error}"))
            .0
    }

    /// The predicates over `X /Int Y` the fixed-point tests below rewrite: a negated atom, a
    /// disjunction, a negated conjunction, and a positive atom.
    fn division_cases() -> Vec<(&'static str, String)> {
        vec![
            (
                "negated atom",
                format!(r"\not{{SortInt{{}}}}({})", quotient_above("5")),
            ),
            (
                "disjunction",
                format!(
                    r"\or{{SortInt{{}}}}({}, {})",
                    quotient_above("5"),
                    quotient_above("-5")
                ),
            ),
            (
                "nested conjunction",
                format!(
                    r"\not{{SortInt{{}}}}(\and{{SortInt{{}}}}({}, \not{{SortInt{{}}}}({})))",
                    quotient_above("5"),
                    quotient_above("0")
                ),
            ),
            ("positive atom", quotient_above("0")),
        ]
    }

    /// `condition_definedness` applied to its own output returns it unchanged: an atom under a
    /// conjunction does not restate an obligation that is a sibling conjunct, and an obligation
    /// among the members of a conjunction of the conditions is not hoisted again. So a
    /// definedness-explicit predicate, as a list or as the conjunction of that list, is a fixed
    /// point.
    #[test]
    fn condition_definedness_is_a_fixed_point_of_its_own_output() {
        let definition = division_definition();
        for (case, source) in division_cases() {
            let predicate = division_predicate(&definition, &source);
            let once = condition_definedness(&definition, vec![predicate.clone()], &[]).unwrap();
            assert_ne!(once, vec![predicate], "{case}: no obligation was stated");
            let twice = condition_definedness(&definition, once.clone(), &[]).unwrap();
            assert_eq!(twice, once, "{case}");
            let conjunction = if once.len() == 1 {
                once[0].clone()
            } else {
                Predicate::And(once.clone().into())
            };
            let again = condition_definedness(&definition, vec![conjunction.clone()], &[]).unwrap();
            assert_eq!(again, vec![conjunction], "{case}: as one conjunction");
        }
    }

    /// `X /Int Y = X /Int Y +Int 1`, which holds exactly where `Y = 0`, where both sides are
    /// undefined.
    fn undefined_equality() -> String {
        format!(
            r#"\equals{{SortInt{{}}, SortInt{{}}}}({QUOTIENT}, plusInt{{}}({QUOTIENT}, \dv{{SortInt{{}}}}("1")))"#
        )
    }

    /// A request's equality of two terms neither of which is shown defined is stated as
    /// `(⌈a⌉ /\ ⌈b⌉ /\ a = b) \/ (\not ⌈a⌉ /\ \not ⌈b⌉)`, here with `⌈a⌉ = ⌈b⌉`, while a rule
    /// condition keeps it as written (`condition_definedness`).
    #[test]
    fn a_request_equality_of_two_undefined_terms_is_stated_in_its_faithful_form() {
        let definition = division_definition();
        let equality = division_predicate(&definition, &undefined_equality());
        let defined = ceil_term(
            &definition,
            &definition
                .internalize_term(&parse_pattern(QUOTIENT).unwrap(), &[])
                .unwrap(),
        )
        .unwrap();
        assert!(!defined.is_empty());
        let mut both = defined.clone();
        both.push(equality.clone());
        let neither = Predicate::Not(Arc::new(if defined.len() == 1 {
            defined[0].clone()
        } else {
            Predicate::And(defined.clone().into())
        }));
        assert_eq!(
            request_definedness(&definition, vec![equality.clone()]).unwrap(),
            vec![Predicate::Or(
                vec![Predicate::And(both.into()), neither].into()
            )]
        );
        assert_eq!(
            condition_definedness(&definition, vec![equality.clone()], &[]).unwrap(),
            vec![equality]
        );
    }

    /// A condition's equality has its both-empty case before either the general path or the
    /// ground-evaluation shortcut can simplify it. Request admission and axiom conditions
    /// therefore agree, including under negation and after literal instantiation.
    #[test]
    fn instantiated_conditions_state_partial_equalities_before_any_decision() {
        use crate::{condition::Condition, substitution::Substitution};
        let definition = division_definition();
        let equality = undefined_equality();
        let ground = equality
            .replace("X:SortInt{}", r#"\dv{SortInt{}}("1")"#)
            .replace("Y:SortInt{}", r#"\dv{SortInt{}}("0")"#);
        for source in [
            equality.clone(),
            format!(r"\not{{SortInt{{}}}}({equality})"),
            ground.clone(),
            format!(r"\not{{SortInt{{}}}}({ground})"),
        ] {
            let raw = division_predicate(&definition, &source);
            let expected = request_definedness(&definition, vec![raw.clone()]).unwrap();
            assert_ne!(expected, vec![raw.clone()]);
            let condition = Condition::new(vec![raw]);
            assert_eq!(
                condition
                    .instantiate(&Substitution::new())
                    .with_definedness(&definition, &[])
                    .unwrap(),
                expected
            );
            let mut called = false;
            let actual = condition
                .instantiate(&Substitution::new())
                .simplify(&definition, &[], &[], |conditions, _, _| {
                    called = true;
                    assert_eq!(conditions, expected, "{source}");
                    Ok(Ok(conditions))
                })
                .unwrap()
                .unwrap();
            assert!(called);
            assert_eq!(actual, expected);
        }
    }

    /// GAP K30: an instantiated condition with an atom over a term-level `\and` states the
    /// atom's definedness before a callback can decide it, as any other atom's: the equality of
    /// the conjunction's sides (`X = Y` for `X /\ Y`), which is all of its definedness beside
    /// their own obligations, so the callback sees the condition with it.
    #[test]
    fn instantiated_condition_states_a_term_conjunctions_definedness_before_simplification() {
        use crate::{condition::Condition, substitution::Substitution};
        let definition = division_definition();
        let raw = division_predicate(
            &definition,
            r#"\equals{SortInt{}, SortInt{}}(
            plusInt{}(\and{SortInt{}}(X:SortInt{}, Y:SortInt{}), \dv{SortInt{}}("0")), \dv{SortInt{}}("1"))"#,
        );
        let sides = division_predicate(
            &definition,
            r#"\equals{SortInt{}, SortInt{}}(X:SortInt{}, Y:SortInt{})"#,
        );
        let condition = Condition::new(vec![raw.clone()]);
        let stated = condition
            .instantiate(&Substitution::new())
            .with_definedness(&definition, &[])
            .unwrap();
        assert!(stated.contains(&raw), "{stated:?}");
        assert!(stated.contains(&sides), "{stated:?}");
        let mut seen = None;
        let result = condition.instantiate(&Substitution::new()).simplify(
            &definition,
            &[],
            &[],
            |conditions, _, _| {
                seen = Some(conditions.clone());
                Ok(Ok(conditions))
            },
        );
        assert!(matches!(result, Ok(Ok(_))), "{result:?}");
        let seen = seen.expect("the condition reached simplification");
        assert!(seen.contains(&raw) && seen.contains(&sides), "{seen:?}");
    }

    /// `request_definedness` applied to its own output returns it unchanged, as a list or as
    /// the conjunction of that list, for the atoms of `division_cases` and for an equality of
    /// two undefined terms, plain and negated.
    #[test]
    fn request_definedness_is_a_fixed_point_of_its_own_output() {
        let definition = division_definition();
        let mut cases = division_cases();
        cases.push(("equality", undefined_equality()));
        cases.push((
            "negated equality",
            format!(r"\not{{SortInt{{}}}}({})", undefined_equality()),
        ));
        for (case, source) in cases {
            let predicate = division_predicate(&definition, &source);
            let once = request_definedness(&definition, vec![predicate.clone()]).unwrap();
            assert_ne!(once, vec![predicate], "{case}: no obligation was stated");
            let twice = request_definedness(&definition, once.clone()).unwrap();
            assert_eq!(twice, once, "{case}");
            let conjunction = if once.len() == 1 {
                once[0].clone()
            } else {
                Predicate::And(once.clone().into())
            };
            let again = request_definedness(&definition, vec![conjunction.clone()]).unwrap();
            assert_eq!(again, vec![conjunction], "{case}: as one conjunction");
        }
    }

    /// GAP K30: an atom over a term that holds a term-level `\and` has a definedness-explicit
    /// form. `⌈Y /\ t⌉` is more than the obligations of `Y` and `t`, and `ceil_term` states the
    /// rest, the equality of the sides' first conjuncts: `Y /\ Z` of two variables, `ceil_free`
    /// on each side, owes `Y = Z`, stated where the atom stands (under its negation), and an
    /// equality with partial sides states it inside the faithful form. The form is a fixed point.
    #[test]
    fn an_atom_over_a_term_conjunction_states_the_equality_of_its_sides() {
        let definition = division_definition();
        let equals = |left: &str, right: &str| {
            division_predicate(
                &definition,
                &format!(r#"\equals{{SortInt{{}}, SortInt{{}}}}({left}, {right})"#),
            )
        };
        fn mentions(predicate: &Predicate, wanted: &Predicate) -> bool {
            predicate == wanted
                || match predicate {
                    Predicate::Not(inner)
                    | Predicate::Exists(_, inner)
                    | Predicate::Forall(_, inner) => mentions(inner, wanted),
                    Predicate::And(inner) | Predicate::Or(inner) => {
                        inner.iter().any(|predicate| mentions(predicate, wanted))
                    }
                    Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
                        mentions(left, wanted) || mentions(right, wanted)
                    }
                    _ => false,
                }
        }
        for (source, sides) in [
            (
                format!(
                    r#"\equals{{SortInt{{}}, SortInt{{}}}}(plusInt{{}}(\and{{SortInt{{}}}}(Z:SortInt{{}}, {QUOTIENT}), \dv{{SortInt{{}}}}("0")), plusInt{{}}({QUOTIENT}, \dv{{SortInt{{}}}}("1")))"#
                ),
                equals("Z:SortInt{}", QUOTIENT),
            ),
            (
                r#"\not{SortInt{}}(\equals{SortInt{}, SortInt{}}(plusInt{}(\and{SortInt{}}(Y:SortInt{}, Z:SortInt{}), \dv{SortInt{}}("0")), \dv{SortInt{}}("0")))"#.to_owned(),
                equals("Y:SortInt{}", "Z:SortInt{}"),
            ),
        ] {
            let predicate = division_predicate(&definition, &source);
            let once = request_definedness(&definition, vec![predicate.clone()]).unwrap();
            assert!(
                once.iter().any(|stated| mentions(stated, &sides)),
                "{predicate:?} {once:?}"
            );
            let twice = request_definedness(&definition, once.clone()).unwrap();
            assert_eq!(twice, once, "{predicate:?}");
        }
    }

    /// An equality with only one side shown defined by the conjuncts beside it is not kept as
    /// written: the other side would be read as a total value where it is undefined. With
    /// `⌈X /Int Z⌉` beside `\not(X /Int Z = X /Int Y)`, the equality takes its faithful form,
    /// which is a fixed point.
    #[test]
    fn a_request_equality_with_one_side_shown_defined_takes_its_faithful_form() {
        let definition = division_definition();
        let by_z = definition
            .internalize_term(
                &parse_pattern("divInt{}(X:SortInt{}, Z:SortInt{})").unwrap(),
                &[],
            )
            .unwrap();
        let mut predicates = ceil_term(&definition, &by_z).unwrap();
        assert!(!predicates.is_empty());
        let negated = division_predicate(
            &definition,
            &format!(
                r"\not{{SortInt{{}}}}(\equals{{SortInt{{}}, SortInt{{}}}}(divInt{{}}(X:SortInt{{}}, Z:SortInt{{}}), {QUOTIENT}))"
            ),
        );
        predicates.push(negated.clone());
        let once = request_definedness(&definition, predicates.clone()).unwrap();
        let Some(Predicate::Not(inner)) = once.last() else {
            panic!("{once:?}");
        };
        assert!(matches!(inner.as_ref(), Predicate::Or(_)), "{once:?}");
        assert_eq!(
            request_definedness(&definition, once.clone()).unwrap(),
            once
        );
    }
}

/// The key (element) pairs of a rest-free map (set): the disequalities [`KeyGroups`] states, in
/// its order, cached on a ground collection's node.
///
/// Every walk of a collection held in an equation's arguments states its pairs again, and an
/// execution walks the same nodes many times (a kore.k run past its first phase walks a few
/// thousand collections millions of times). The pairs are a function of what the walk reads to
/// decide them, and the cache serves an entry only where all of it is as when it was computed:
///
/// - the node: its keys, shared and immutable (an entry lives on the node, [`PairMemo`]); only a
///   ground node (no variable of either kind) is cached, so no pair reads a path condition or a
///   binding;
/// - the definition, by [`crate::definition::DefinitionIdentity`], never reused in a process;
/// - the open points the decision asked: each [`ReadingPair::separates`] ask (the one route by
///   which apartness takes a reading) is recorded with its answer, in order, and every other
///   counter an answer moves ([`crate::open_point::answer_counters`], the unread pairs and the
///   unread hookless answers) must have moved by exactly what those asks moved, so that the
///   recorded asks are the only answers the computation gave; otherwise nothing is kept;
/// - what an answer reads besides its point: [`crate::open_point::AnswerScope`] and whether
///   readings outside scopes are collected, part of the entry's key.
///
/// A hit asks the recorded points again, in order. Under an equal answer scope the same ask gives
/// the same answer, moves the same counters and writes the same records
/// ([`crate::open_point::AnswerScope`]), so the walk's trace is the one the computation would have
/// left, and with the same answers the computation, deterministic in the node, the definition and
/// those answers, would return the same pairs: the entry's. An answer that differs (which an
/// equal answer scope rules out) makes the hit a miss, in debug builds an assertion.
///
/// `KRUST_CEIL_PAIR_CACHE=off` turns the cache off; `=check` also recomputes on every hit and
/// asserts the same pairs and the same asks.
pub(crate) mod pair_cache {
    use std::cell::{Cell, RefCell};
    use std::sync::{Arc, Mutex};

    use super::{AlgebraicPair, BackendDefinition, KeyGroups, Predicate, Term};
    use crate::term::head::ReadingPair;

    /// [`crate::open_point::answer_counters`], then the unread reading pairs and the unread
    /// hookless answers.
    type Counters = [u64; 12];

    fn counters() -> Counters {
        let mut all = [0; 12];
        all[..10].copy_from_slice(&crate::open_point::answer_counters());
        all[10] = crate::term::head::unread_pair_mark();
        all[11] = crate::hookless::unread_mark();
        all
    }

    fn moved(after: &Counters, before: &Counters) -> Counters {
        std::array::from_fn(|index| after[index].wrapping_sub(before[index]))
    }

    fn add(into: &mut Counters, more: &Counters) {
        for (into, more) in into.iter_mut().zip(more) {
            *into = into.wrapping_add(*more);
        }
    }

    /// Recorded asks, in order: the pair asked and whether it was read.
    type Asks = Vec<(ReadingPair, bool)>;

    /// The asks of the computation under way on this thread, and what they moved.
    struct Capture {
        asks: Asks,
        attributed: Counters,
    }

    thread_local! {
        static CAPTURE: RefCell<Option<Capture>> = const { RefCell::new(None) };
        static CAPTURING: Cell<bool> = const { Cell::new(false) };
    }

    /// The counters before an ask, where a computation records its asks.
    pub(crate) struct AskStart(Counters);

    /// Called by [`ReadingPair::separates`] before it asks.
    #[inline]
    pub(crate) fn ask_starts() -> Option<AskStart> {
        CAPTURING.get().then(|| AskStart(counters()))
    }

    /// Called by [`ReadingPair::separates`] after it asked, with its answer.
    pub(crate) fn ask_ends(start: AskStart, pair: ReadingPair, read: bool) {
        let by_ask = moved(&counters(), &start.0);
        CAPTURE.with_borrow_mut(|capture| {
            if let Some(capture) = capture {
                capture.asks.push((pair, read));
                add(&mut capture.attributed, &by_ask);
            }
        });
    }

    struct Entry {
        definition: u64,
        scope: crate::open_point::AnswerScope,
        outside: bool,
        pairs: Vec<Predicate>,
        asks: Asks,
        coverage_open: bool,
        tie_matched: Vec<String>,
        definedness_trusted: Vec<String>,
    }

    /// A collection node's cached pairs, one entry per key ([`Entry`]), the latest few.
    #[derive(Default)]
    pub(crate) struct PairMemo(Mutex<Vec<Arc<Entry>>>);

    /// Entries a node keeps: the scopes a run walks one collection in are few.
    const ENTRIES: usize = 4;

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Mode {
        Off,
        On,
        Check,
    }

    fn mode() -> Mode {
        static MODE: std::sync::OnceLock<Mode> = std::sync::OnceLock::new();
        *MODE.get_or_init(|| match std::env::var("KRUST_CEIL_PAIR_CACHE").as_deref() {
            Ok("off") => Mode::Off,
            Ok("check") => Mode::Check,
            _ => Mode::On,
        })
    }

    /// The pairs, computed ([`KeyGroups`]) in the walk's order.
    fn compute(
        definition: &BackendDefinition,
        keys: &[&Term],
    ) -> Result<Vec<Predicate>, AlgebraicPair> {
        let groups = KeyGroups::new(definition.sort_graph(), keys);
        let mut after = Vec::new();
        for position in 0..keys.len() {
            groups.push_disequalities(definition, position, &mut after)?;
        }
        Ok(after)
    }

    /// Restores the enclosing computation's capture on every exit, handing it this one's asks:
    /// a replay of the enclosing computation asks them too.
    struct Restore {
        outer: Option<Option<Capture>>,
        was: bool,
    }

    impl Drop for Restore {
        fn drop(&mut self) {
            CAPTURING.set(self.was);
            if let Some(outer) = self.outer.take() {
                let inner = CAPTURE.replace(outer);
                if let Some(inner) = inner {
                    CAPTURE.with_borrow_mut(|capture| {
                        if let Some(capture) = capture {
                            capture.asks.extend(inner.asks.iter().copied());
                            add(&mut capture.attributed, &inner.attributed);
                        }
                    });
                }
            }
        }
    }

    /// [`compute`], with its asks where they are the only answers it gave, plus coverage
    /// telemetry captured during the walk.
    #[allow(clippy::type_complexity)]
    fn captured(
        definition: &BackendDefinition,
        keys: &[&Term],
    ) -> (
        Result<Vec<Predicate>, AlgebraicPair>,
        Option<Asks>,
        (bool, Vec<String>, Vec<String>),
    ) {
        let restore = Restore {
            outer: Some(CAPTURE.replace(Some(Capture {
                asks: Vec::new(),
                attributed: [0; 12],
            }))),
            was: CAPTURING.replace(true),
        };
        let telemetry = crate::coverage::TelemetryCapture::start();
        let before = counters();
        let result = compute(definition, keys);
        let total = moved(&counters(), &before);
        let asks = CAPTURE.with_borrow(|capture| {
            capture
                .as_ref()
                .filter(|capture| capture.attributed == total)
                .map(|capture| capture.asks.clone())
        });
        let captured_telemetry = telemetry.finish();
        drop(restore);
        (result, asks, captured_telemetry)
    }

    /// Ask the recorded points again, in order; whether each answer is the recorded one.
    fn replay(asks: &[(ReadingPair, bool)]) -> bool {
        asks.iter()
            .all(|&(pair, read)| pair.separates().is_some() == read)
    }

    /// The pairs of the rest-free collection `term` of `len` keys (elements) `keys`.
    pub(crate) fn pairs<'t>(
        definition: &BackendDefinition,
        term: &Term,
        len: usize,
        keys: impl FnOnce() -> Vec<&'t Term>,
    ) -> Result<Vec<Predicate>, AlgebraicPair> {
        let mode = mode();
        // Fewer keys than the grouping takes cost no more to decide than to look up.
        if mode == Mode::Off || len < super::GROUPED_KEYS || !term.attributes().variables.is_empty()
        {
            return compute(definition, &keys());
        }
        let definition_id = definition.identity();
        let scope = crate::open_point::answer_scope();
        let outside = crate::open_point::outside_scopes_collected();
        let memo = term.pair_memo();
        let collecting = crate::coverage::collecting_telemetry();
        let found = memo.0.lock().ok().and_then(|entries| {
            entries
                .iter()
                .find(|entry| {
                    entry.definition == definition_id
                        && entry.outside == outside
                        && entry.scope == scope
                        && (entry.coverage_open || !collecting)
                })
                .cloned()
        });
        if let Some(entry) = found {
            if replay(&entry.asks) {
                if mode == Mode::Check {
                    check(definition, &keys(), &entry);
                }
                if collecting {
                    crate::coverage::note_tie_matched_many(&entry.tie_matched);
                    crate::coverage::note_definedness_trusted_many(&entry.definedness_trusted);
                }
                return Ok(entry.pairs.clone());
            }
            debug_assert!(
                false,
                "a cached ask answered otherwise under an equal answer scope"
            );
            return compute(definition, &keys());
        }
        let (result, asks, (coverage_open, tie_matched, definedness_trusted)) =
            captured(definition, &keys());
        if let (Ok(pairs), Some(asks)) = (&result, asks)
            && let Ok(mut entries) = memo.0.lock()
        {
            if entries.len() >= ENTRIES {
                entries.remove(0);
            }
            entries.push(Arc::new(Entry {
                definition: definition_id,
                scope,
                outside,
                pairs: pairs.clone(),
                asks,
                coverage_open,
                tie_matched,
                definedness_trusted,
            }));
        }
        result
    }

    /// `KRUST_CEIL_PAIR_CACHE=check`: the hit's pairs and asks are those a computation now gives.
    fn check(definition: &BackendDefinition, keys: &[&Term], entry: &Entry) {
        let (result, asks, _) = captured(definition, keys);
        assert_eq!(
            result.as_ref().ok(),
            Some(&entry.pairs),
            "cached pairs differ from a recomputation"
        );
        if let Some(asks) = asks {
            assert_eq!(asks, entry.asks, "cached asks differ from a recomputation");
        }
        static VERIFIED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let verified = VERIFIED.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
        if verified.is_power_of_two() {
            eprintln!("KRUST_CEIL_PAIR_CACHE=check: {verified} hits verified");
        }
    }
}
