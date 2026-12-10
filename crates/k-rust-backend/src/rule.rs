//! ```toml algorithm
//! id = "backend.rule.select"
//! name = "single-symbol rule selection"
//! sites = ["applicable_groups", "applicable_rewrite_groups", "term_index", "rule_index", "subject_index", "fetch_k_cell", "k_cell_is_exact", "first_with_k_cell", "find_k_cells"]
//! variable = "k = index keys; c = candidate rules returned for one step; r = rules stored under the subject's key and the Variable key for rigid subjects, or all rules for a non-rigid subject; d = depth of the subject's one <k> cell; a = children of a node on the path to it"
//! counters = []
//! span = "per call"
//! no_counter = "rule selection has no dedicated counter; RewriteRuleAttempts is bumped by apply_rule_with_match for each candidate the caller tries"
//!
//! [[cost]]
//! mode = "rigid subject"
//! bound = "O(log k) index lookups plus O(r) covers checks plus O(c) candidate clones"
//!
//! [[cost]]
//! mode = "non-rigid subject"
//! bound = "O(k log k) index lookups plus O(r) covers checks plus O(c) candidate clones"
//!
//! [[cost]]
//! mode = "subject_index"
//! bound = "O(1) when the subject's stored k_cells count is 0; for 1, O(d x a) to check (k_cell_is_exact) and fetch the cell, plus the items of each collection on the path when the subject is not constructor_like; for a variable-free subject with several, the same check over every path to a cell, plus O(c log c) to collect and sort the c cells' keys"
//! ```
//!
//! Axiom-shape classification and rule indexes. Every theory uses the top-symbol `TermIndex`;
//! rewrite rules additionally filter by the head of their `<k>` cell and by the item after it
//! (the frozen context a cooling rule waits for). A subject's keys are a `SubjectKey`, built
//! only by `subject_index` from `term::head::classify_value`; a rule's cell keys are built by
//! `rule_index` from `term::head::classify_pattern` with the left-hand side read as written.
//! Candidate count is the exact-symbol then variable-symbol sequence for a subject whose root is
//! fixed, or every term-index bucket for any other subject (`SubjectKey::buckets`), filtered by
//! `rule.index.covers(subject)`. Selection costs O(log k) index lookups plus one `covers` check
//! per rule in the selected buckets; `Counter::RewriteRuleAttempts` is bumped by the caller per
//! candidate tried.
//!
//! The index uses `Anything` for absent or malformed `<k>` cells, variables, functions, macro
//! and alias applications, uninterpreted heads, subject-side `anywhere` heads that
//! are not overloaded or whose root is not fixed, and `anywhere` heads in the item after the
//! head. A fixed overloaded head is `Overloaded`, which covers only `Overloaded`, `Anywhere` and
//! `Anything`; on the subject side an overloaded `anywhere` head is fixed only with evidence
//! that it is a normal form on every instance (the simplifier's certificate or
//! `BackendDefinition::instance_normal`), since an equation may give an instance of any other
//! application another head. A rule's non-overloaded `anywhere` head is `Anywhere`. It strips
//! injections and meets conjunctions (`CellIndex::meet`); `None`, two distinct rigid
//! conjuncts, covers only `Anything`. These
//! conservative cases correspond to the matcher's overload, AC, variable, injection, and
//! symbolic-function paths; a later matcher extension must keep this list sound.
//!
//! A subject's `<k>` cell is keyed only when every instance of the subject has it as its one
//! `<k>` cell (`k_cell_is_exact`): not through a collection with a rest or with an item that is
//! not `constructor_like`, whose instances may hold further cells, nor through a function.
//! A variable-free subject with several `<k>` cells (several threads), each exact in that sense,
//! is keyed by every one of them (`subject_cells`): a rule's one `<k>` cell meets one of them, so
//! a rule is offered when its keys cover those of some cell. `RuleIndex::covers` reads them so.
//!
//! A subject's keys hold for the term they were computed from, and only for it: the matcher
//! refutes a dropped candidate against that term. An `anywhere` head keyed `Overloaded`, a
//! function keyed `Anything`, or the `<k>` cell itself can change when the term is simplified,
//! so a caller that applies rules to a simplified term (the remainder of a step) selects them
//! again for it.

use std::{
    borrow::Cow,
    cell::Cell,
    collections::{BTreeMap, BTreeSet},
    fmt,
    sync::Arc,
};

use k_rust_kore::kore::ast::{self as kore, KoreString};
use k_rust_kore::kore::walk;
use k_rust_kore::measure::{self, Algorithm, Counter};
use k_rust_kore::names::{
    DEFAULT_RULE_PRIORITY, KoreAttribute, MAX_RULE_PRIORITY, MalformedAttribute,
    OWISE_RULE_PRIORITY, WellKnownSymbol,
};

use crate::{
    condition::Condition,
    definition::{
        BackendDefinition, DefinitionError, UnlicensedInjectionSite, UnstatedDefinedness,
    },
    substitution::{Substitution, substitute},
    term::{
        AlgebraicAxioms, HeadRole, MapDefinition, Name, SetDefinition, Sort, Symbol, Term,
        TermKind, Variable, VariableKind, VariableLookup,
        head::{
            CertifiedOrScanned, ConstructorGround, FixedRoot, Head, PatternReading, Shape,
            classify_pattern, classify_value,
        },
        names::{
            FreshMarker, VariableProvenance, encode_variable_name, split_marker, with_fresh_marker,
        },
        variables::disjoint,
    },
};

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Predicate {
    True,
    False,
    Term(Term),
    Equals(Term, Term),
    Ceil(Term),
    Floor(Term),
    In(Term, Term),
    Not(Arc<Predicate>),
    And(Arc<[Predicate]>),
    Or(Arc<[Predicate]>),
    Implies(Arc<Predicate>, Arc<Predicate>),
    Iff(Arc<Predicate>, Arc<Predicate>),
    Exists(Variable, Arc<Predicate>),
    Forall(Variable, Arc<Predicate>),
    /// A key's absence from the keys of a map, or an element's from a set ([`Absence`]).
    Absent(Absence),
    /// A deferred-definedness atom: `\ceil(t)`, stated for an operand of `KEQUAL.ite`,
    /// `BOOL.andThen` or `BOOL.orElse` that is not evaluated (the operand the deciding operand
    /// discards, or any operand while the deciding operand is not a literal).
    ///
    /// It means exactly what `Ceil(t)` means, and is printed as `\ceil(t)`. It differs in how it
    /// is decided: it is created only by the backend's `deferred_obligations` and, as the part of
    /// a list drop's domain that no evaluation outside an execution decides, by the list
    /// observation catalog (`observation::lists::domain`); it is never passed to `ceil_term` or
    /// to the term simplifier, and no definition equation is applied to any part
    /// of `t` but by these bounded steps; only the predicate simplifier decides it, by them
    /// (folding by pure builtin hooks on literals, ceil equations whose instantiated condition
    /// those hooks decide or whose instance over hook arithmetic is stated in its place, the key
    /// condition of a collection of literal keys, one equation step selected by matching alone,
    /// whose instance's atoms are decided in turn within a step budget, a known fact, and the
    /// solver, which reads it as it reads `\ceil(t)`: by the domain plan
    /// of `t`, a term-level `\and`'s included). Those steps are an execution's. The existence
    /// check of an equation (`BackendDefinition::equation_gives_a_value`), a reading of the text
    /// that executes nothing, reads the atom as the `\ceil(t)` it means: by `t`'s own
    /// definedness walk (`definedness::deferred_atoms_walked`).
    Defined(Term),
}

/// The map or set an [`Absence`] is about.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum KeyedCollection {
    Map(Arc<MapDefinition>),
    Set(Arc<SetDefinition>),
}

/// That `key` is not a key of the map `rest`, or not an element of the set `rest`, with `key`
/// and `rest` defined.
///
/// For a map it means `\exists V. \ceil(key |-> V rest)`, for a set `\ceil(SetItem(key) rest)`.
/// The entry constructor is total, and concatenation is defined exactly when its operands bind
/// disjoint keys (hold disjoint elements), so `key |-> V rest` is defined, for any value `V`,
/// exactly when `key` and `rest` are defined and `key` is not a key of `rest`; every sort has
/// an element to bind `V` to. The fact is therefore about `key` and `rest` alone, and the atom
/// carries no value: the absence a map entry `key |-> v` states beside `rest` is the same atom
/// whatever `v` is. A set element is its own key, so the set form needs no binder.
///
/// It is printed as the pattern above (`externalize`), and reading that exact pattern gives the
/// atom again ([`Absence::from_bound_ceil`], [`Absence::from_ceil`]). `joined` is the collection
/// under the `\ceil`, with the variable `binder` as the value of a map's entry; both are built
/// from `key` and `rest`, `binder` named apart from their variables, so two absences are equal
/// exactly when their collections, keys and rests are. A set's pattern reads back as the atom
/// only when its joined set is one element beside a rest, so [`Absence::predicate`] states any
/// other set absence as the `\ceil` of its joined set, which is the same fact.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Absence {
    key: Term,
    rest: Term,
    joined: Term,
    binder: Option<Variable>,
}

impl Absence {
    /// The absence of `key` from `rest`, a collection of `collection`'s sort: the atom, except
    /// for a set whose joined set is not one element beside a rest (`rest` holds elements of
    /// its own, or is empty), where it is the `\ceil` of the joined set.
    pub fn predicate(collection: KeyedCollection, key: Term, rest: Term) -> Predicate {
        let absence = Self::new(collection, key, rest);
        match absence.joined.kind() {
            TermKind::Set {
                elements,
                rest: Some(_),
                ..
            } if elements.len() == 1 => Predicate::Absent(absence),
            TermKind::Set { .. } => Predicate::Ceil(absence.joined),
            _ => Predicate::Absent(absence),
        }
    }

    fn new(collection: KeyedCollection, key: Term, rest: Term) -> Self {
        match collection {
            KeyedCollection::Map(map) => {
                let binder = Self::binder_for(&map, &key, &rest);
                let joined = Term::map(
                    map,
                    vec![(key.clone(), Term::variable(binder.clone()))],
                    Some(rest.clone()),
                );
                Self {
                    key,
                    rest,
                    joined,
                    binder: Some(binder),
                }
            }
            KeyedCollection::Set(set) => {
                let joined = Term::set(set, vec![key.clone()], Some(rest.clone()));
                Self {
                    key,
                    rest,
                    joined,
                    binder: None,
                }
            }
        }
    }

    /// The bound value of a map's entry: `Value!binder{n}` of the value sort for the least `n`
    /// whose spelling no variable of `key` or `rest` has, so the binder captures nothing when
    /// printed and its name depends only on `key` and `rest`.
    fn binder_for(map: &MapDefinition, key: &Term, rest: &Term) -> Variable {
        let taken = key
            .attributes()
            .variables
            .iter()
            .chain(&rest.attributes().variables)
            .map(|variable| encode_variable_name(&variable.name))
            .collect::<BTreeSet<_>>();
        // Invariant: the counter only grows, so at most |taken| + 1 names are tried.
        (0_u64..)
            .map(|counter| {
                Variable::new(
                    with_fresh_marker("Value", FreshMarker::Binder, counter),
                    map.value_sort,
                )
            })
            .find(|binder| !taken.contains(&encode_variable_name(&binder.name)))
            .expect("an unbounded counter leaves a free spelling")
    }

    /// The absence of `transform` of the key from `transform` of the rest
    /// ([`Absence::predicate`]).
    pub fn map_terms(&self, mut transform: impl FnMut(&Term) -> Term) -> Predicate {
        Self::predicate(
            self.collection(),
            transform(&self.key),
            transform(&self.rest),
        )
    }

    pub fn collection(&self) -> KeyedCollection {
        match self.joined.kind() {
            TermKind::Map { definition, .. } => KeyedCollection::Map(definition.clone()),
            TermKind::Set { definition, .. } => KeyedCollection::Set(definition.clone()),
            _ => unreachable!("the joined collection of an absence is a map or a set"),
        }
    }

    pub fn key(&self) -> &Term {
        &self.key
    }

    pub fn rest(&self) -> &Term {
        &self.rest
    }

    /// The collection whose definedness the absence is: `key` joined to `rest`, with
    /// [`Absence::binder`] as a map entry's value.
    pub fn joined(&self) -> &Term {
        &self.joined
    }

    /// The variable bound over a map's [`Absence::joined`]; none for a set.
    pub fn binder(&self) -> Option<&Variable> {
        self.binder.as_ref()
    }

    /// `\exists binder. \ceil(joined)` read as an absence: `joined` is a map with exactly one
    /// entry whose value is the element variable `binder`, which occurs nowhere else in it.
    /// That pattern is the absence of the entry's key from the other entries and the rest.
    pub fn from_bound_ceil(binder: &Variable, body: &Predicate) -> Option<Self> {
        let Predicate::Ceil(joined) = body else {
            return None;
        };
        let TermKind::Map {
            definition,
            entries,
            rest,
        } = joined.kind()
        else {
            return None;
        };
        if binder.kind != VariableKind::Element || binder.sort != definition.value_sort {
            return None;
        }
        let bound = Term::variable(binder.clone());
        let mut keyed = entries.iter().filter(|(_, value)| value == &bound);
        let (Some((key, _)), None) = (keyed.next(), keyed.next()) else {
            return None;
        };
        let others = entries
            .iter()
            .filter(|(_, value)| value != &bound)
            .cloned()
            .collect::<Vec<_>>();
        let mentions = |term: &Term| term.attributes().variables.contains(binder);
        if mentions(key)
            || rest.as_ref().is_some_and(mentions)
            || others
                .iter()
                .any(|(key, value)| mentions(key) || mentions(value))
        {
            return None;
        }
        let rest = Term::map(definition.clone(), others, rest.clone());
        Some(Self::new(
            KeyedCollection::Map(definition.clone()),
            key.clone(),
            rest,
        ))
    }

    /// `\ceil(joined)` read as an absence: `joined` is a set with exactly one element beside a
    /// rest, which is that element's absence from the rest.
    pub fn from_ceil(joined: &Term) -> Option<Self> {
        let TermKind::Set {
            definition,
            elements,
            rest: Some(rest),
        } = joined.kind()
        else {
            return None;
        };
        let (Some(element), 1) = (elements.first(), elements.len()) else {
            return None;
        };
        Some(Self::new(
            KeyedCollection::Set(definition.clone()),
            element.clone(),
            rest.clone(),
        ))
    }
}

impl Predicate {
    /// Visit every term carried by this predicate, including nested logical predicates.
    pub fn visit_terms(&self, visitor: &mut impl FnMut(&Term)) {
        match self {
            Self::True | Self::False => {}
            Self::Term(term) | Self::Ceil(term) | Self::Defined(term) | Self::Floor(term) => {
                visitor(term)
            }
            Self::Equals(left, right) | Self::In(left, right) => {
                visitor(left);
                visitor(right);
            }
            Self::Absent(absence) => {
                visitor(absence.key());
                visitor(absence.rest());
            }
            Self::Not(inner) | Self::Exists(_, inner) | Self::Forall(_, inner) => {
                inner.visit_terms(visitor);
            }
            Self::And(inner) | Self::Or(inner) => {
                for predicate in inner.iter() {
                    predicate.visit_terms(visitor);
                }
            }
            Self::Implies(left, right) | Self::Iff(left, right) => {
                left.visit_terms(visitor);
                right.visit_terms(visitor);
            }
        }
    }

    pub fn free_variables(&self) -> BTreeSet<Variable> {
        measure::bump(Counter::SimplifyPredicateNodesVisited);
        match self {
            Self::True | Self::False => BTreeSet::new(),
            Self::Term(term) | Self::Ceil(term) | Self::Defined(term) | Self::Floor(term) => {
                term.attributes().variables.to_btree_set()
            }
            Self::Equals(left, right) | Self::In(left, right) => {
                let mut variables = left.attributes().variables.to_btree_set();
                variables.extend(right.attributes().variables.iter().cloned());
                variables
            }
            Self::Absent(absence) => {
                let mut variables = absence.key().attributes().variables.to_btree_set();
                variables.extend(absence.rest().attributes().variables.iter().cloned());
                variables
            }
            Self::Not(inner) => inner.free_variables(),
            Self::And(inner) | Self::Or(inner) => inner
                .iter()
                .flat_map(Self::free_variables)
                .collect::<BTreeSet<_>>(),
            Self::Implies(left, right) | Self::Iff(left, right) => {
                let mut variables = left.free_variables();
                variables.extend(right.free_variables());
                variables
            }
            Self::Exists(variable, inner) | Self::Forall(variable, inner) => {
                let mut variables = inner.free_variables();
                variables.remove(variable);
                variables
            }
        }
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ComputedRuleAttributes {
    pub contains_ac_symbols: bool,
    pub undefined_symbols: BTreeSet<Name>,
    /// Every variable of the rule, free or bound by a quantifier of a condition.
    pub variables: BTreeSet<Variable>,
    /// The free variables of the right-hand side, requires and ensures that the left-hand side
    /// does not bind and that are not existentials.
    pub unbound_variables: BTreeSet<Variable>,
    /// For an equation (function, simplification or ceil), the free variables of its
    /// right-hand side and `ensures` that its left-hand side does not bind, in the definition's
    /// spelling (`equation_unbound_result_variables`); empty for a rewrite rule. An instance
    /// of such an equation is not used (`ConditionIndeterminacy::UnboundResultVariables`).
    pub unbound_result_variables: Vec<String>,
    /// The rests of the left-hand side's map or set patterns that no part of the rule reads: each
    /// occurs once in the left-hand side and nowhere else in the rule, and no concreteness
    /// attribute constrains it (`unread_map_frames`). An equation's match leaves them unbound
    /// when the subject collection is `ceil_free` (`matching::match_equation_in_definition`).
    pub unread_map_frames: BTreeSet<Variable>,
    /// The variables of the left-hand side whose binding no part of the rule reads
    /// (`unread_variables`): each occurs once in the left-hand side and nowhere else in the rule,
    /// and no concreteness attribute constrains it. An instance binds such a variable only to
    /// carry its value past or drop it, so it is no operand of the instance's step
    /// (`crate::coverage::bindings`). `unread_map_frames` is the part of it that rests a map or
    /// set pattern.
    pub unread_variables: BTreeSet<Variable>,
    /// For a rewrite rule whose definedness the definition's load discharged
    /// (`BackendDefinition::discharge_rewrite_definedness`), the coverage of that discharge: in
    /// `applied`, the equations it used (the unconditional ceil equations that stated the rule's
    /// terms defined, and those that simplified or decided their conditions); in `matched`, those
    /// and every equation whose condition it began to decide. Empty for any other rule, and for a
    /// rule declared `preserves-definedness`, whose definedness the author asserted. A run that
    /// begins building a right-hand side alternative of the rule reports both sets as its own
    /// (`crate::coverage::RunCoverage`): the discharge removed the obligations that construction
    /// would otherwise decide, and a change to any of these equations can change the discharge.
    /// Shared, so that renaming the rule apart copies no set.
    pub discharged_by: Arc<crate::coverage::RunCoverage>,
    /// For a rewrite rule, whether the definition's load discharged its definedness
    /// (`BackendDefinition::discharge_rewrite_definedness`): the rule is not declared
    /// `preserves-definedness`, and the load showed its terms defined wherever its left-hand side
    /// and `requires` hold, from the definition's ceil equations and value claims (at once when
    /// its terms hold only total symbols). False for a declared rule, whose definedness is the
    /// author's claim ([`RuleAttributes::preserves_definedness`]) and which the load did not
    /// show; for a rule that keeps a run-time obligation (`undefined_symbols` not empty); and for
    /// every other rule. The load sets it once: a second discharge keeps it.
    pub definedness_discharged: bool,
    /// For a rewrite rule whose definedness the definition's load discharged
    /// ([`Self::definedness_discharged`]), whether that discharge rested on the reading
    /// `kk:t491-anywhere-production-value#is-value`: it showed an irreducible `value-production`
    /// application at a head whose definedness no written sentence states defined
    /// (`BackendDefinition::irreducible_application_is_defined`). A step by such a rule rests on
    /// the reading, so a strict run stops there (`open_point::rests_on_load_reading`,
    /// `rewrite::apply`). False for every other rule.
    pub discharge_rests_on_production_value: bool,
    /// For a rewrite rule whose definedness the definition's load discharged
    /// ([`Self::definedness_discharged`]), whether that discharge rested on the reading
    /// `kk:t397-functional-attribute-alone#functional-axiom`: it showed an application of a
    /// symbol whose one value rests on `functional{}()` alone defined by that reading
    /// (`definedness::apply_ceil_equation`). A step by such a rule rests on the reading, so a
    /// default-mode run records it on the step's results and a strict run stops there
    /// (`open_point::rests_on_functional_axiom`,
    /// `rewrite::apply`). False for every other rule.
    pub discharge_rests_on_functional_axiom: bool,
    /// The rule's shared identity, built at its first use (`path_facts::RuleIdentity::of`).
    pub identity: crate::path_facts::RuleIdentityCell,
    /// For a rewrite rule, whether it is association-open ([`association_open`]): its
    /// right-hand side sets the `<generatedCounter>` cell to something other than the left-hand
    /// side's counter advanced by 0 or 1, read through the left-hand side's bindings of
    /// literals, which covers every compiled rule with two or more distinct `!` names (whose
    /// association of names to counter offsets the definition leaves open) and fails closed on
    /// any other form. False for every other rule. Set when the definition is loaded, on every
    /// route.
    pub association_open: bool,
    /// For a rewrite rule or a term equation (a function's, a simplification's, a ceil axiom's),
    /// the registry rows its `requires` reads where its condition slot's encoding
    /// `\equals{Bool, S}(P, true)` is read as "`P` holds" ([`RequiresReads`]). A rewrite step
    /// asks them (`rewrite::apply`), as does an equation's application and an `smt-lemma`'s
    /// statement in the solver's prelude (`smt::lemma_assertions`). Empty for every other rule.
    /// Set when the definition is loaded, on every route.
    pub requires_reads: RequiresReads,
    /// The literals of the sentence whose element the literal rules leave open, as written, in
    /// first-read order (`crate::literal`): an execution marks every attempt of the rule, and
    /// every other evaluation stops it there. Set when the definition is loaded, for every rule
    /// of the sentence; empty for every other rule.
    pub open_literals: Arc<[Arc<str>]>,
    /// Whether the left-hand side may hold one of [`Self::open_literals`]: the sentence holds one
    /// and the left-hand side holds a domain value of a sort whose literals can be open (a machine
    /// integer, or a sort whose kind is unknown; `crate::literal::may_hold_open_literal`). When false, whether the
    /// left-hand side matches a subject does not depend on any literal's element, so a proof
    /// route decides a failed match before it stops the attempt. Set with `open_literals`.
    pub open_literal_in_lhs: bool,
    /// The variables an instance of the rule uses more than once outside its left side
    /// (`crate::hookless::repeated_variables`): a step binding one to a term holding a hookless
    /// literal reads kk:t440-hookless-token-dv there, and one binding one to a term not known to
    /// denote at most one element withholds (`crate::matching::instance_missing_one_value`).
    /// Set when the definition is loaded.
    pub hookless_repeated: Arc<BTreeSet<Variable>>,
    /// The hookless literals the rule's right-hand side or `ensures` writes that its left side
    /// does not hold (`crate::hookless::written_literals`): a step of it reads
    /// kk:t440-hookless-token-dv there unless a term its match binds holds each of them
    /// (`crate::hookless::written_unheld`). Set when the definition is loaded.
    pub written_hookless_literals: Arc<Vec<Term>>,
    /// For a function or simplification equation, what the arguments of its left-hand side
    /// state about the roots of a matching subject's arguments
    /// (`matching::LeftSideKey`): the term scan does not attempt the equation on a subject the
    /// key refutes. Set when the definition is loaded; empty for every other rule, and for an
    /// equation built outside a load, which is then attempted on every subject it is offered.
    pub left_side_key: crate::matching::LeftSideKey,
    /// The variables the left-hand side names as a conjunct of an `And` (term aliases), once a
    /// step has read them (`rewrite::apply`): a function of `lhs` alone.
    pub lhs_alias_variables: LhsAliasCell,
    /// For a function equation whose premise the load discharged by the function's order
    /// ([`PremiseReading::Discharged`] with `after_siblings`), that it is tried after every group
    /// of its function's other equations: its premise states that none of them applies,
    /// including one whose number is no smaller than its own ([`RewriteRule::rank`]).
    pub ranked_after_siblings: bool,
    /// For an `owise` function equation, whether the load kept a written premise of it
    /// ([`EquationPremise`], discharged or evaluated): where an equation it waits on, or the
    /// premise itself, is undecided at a ground application, the premise is undecided there
    /// (`simplify::scan`).
    pub owise_premise: bool,
    /// For an `owise` function equation, the non-executable equations of its function that its
    /// premise does not exclude ([`NonexecutableSiblings`]); `None` for any other rule.
    pub nonexecutable_siblings: Option<Arc<NonexecutableSiblings>>,
    /// For an unconditional single-entry AC commutative function equation in its symbol's
    /// minimum-rank priority group (`confluence::ac_self_pairs::is_unconditional_commutative_ac_rule`),
    /// concrete matching on a rest-free `Map` or `Set` may stop at the first matching entry in
    /// `O(log n)` rather than enumerating and sorting all `m` matchings.
    pub commutative_ac_fast_path: bool,
}

/// The non-executable equations of a function beside one of its `owise` equations that the
/// `owise` equation's premise does not exclude (kk:t214-eq-nonexec-owise): whether such an
/// equation takes part in the order of the function's equations is the open point
/// equation-nonexecutable-beside-owise, so an application of the `owise` equation where one of
/// them may match answers that point (`simplify::scan`). They are kept for their left-hand sides
/// only and are never applied.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NonexecutableSiblings {
    /// The rules of the siblings the load internalized.
    pub rules: Vec<Arc<RewriteRule>>,
    /// Whether some sibling could not be internalized: it may then match any application.
    pub unread: bool,
}

impl NonexecutableSiblings {
    /// Whether some sibling's left-hand side may match `term`: its matching is not refuted
    /// (an undecided matching may match).
    pub(crate) fn may_match(&self, definition: &BackendDefinition, term: &Term) -> bool {
        if self.unread {
            return true;
        }
        for rule in &self.rules {
            if rule
                .computed_attributes
                .left_side_key
                .refutes(definition, term)
                .is_some()
            {
                continue;
            }
            let facts_before = crate::path_facts::marker();
            let answered_before = crate::open_point::answered();
            let matched = crate::matching::match_terms_in_definition(
                crate::matching::MatchMode::Evaluate,
                definition,
                &rule.lhs,
                term,
            )
            .refutation()
            .is_none();
            if matched
                || crate::path_facts::noted_since(facts_before)
                || crate::open_point::answered() != answered_before
            {
                crate::coverage::note_tie_matched(&rule.attributes.unique_id);
            }
            if matched {
                return true;
            }
        }
        false
    }
}

/// The renaming of one sentence's variables to rule-side variables (`Variable::with_provenance`),
/// remembered per variable and provenance, so that every occurrence of a variable in the
/// sentence's sides and conditions becomes one value sharing one name allocation: `Ord for
/// Variable` then decides two occurrences equal by a pointer test instead of comparing their
/// text, as a substitution's keys (left-hand side) meet its lookups (right-hand side and
/// conditions). Each name is the text `with_provenance` gives, so nothing that reads names
/// sees a difference.
#[derive(Default)]
struct SharedRenaming(
    std::cell::RefCell<std::collections::HashMap<(Variable, VariableProvenance), Variable>>,
);

impl SharedRenaming {
    fn rename(&self, variable: &Variable, provenance: VariableProvenance) -> Variable {
        self.0
            .borrow_mut()
            .entry((variable.clone(), provenance))
            .or_insert_with(|| variable.with_provenance(provenance))
            .clone()
    }
}

/// A rule's left-hand-side alias variables once they have been collected: derived data, so it
/// takes no part in the rule's equality, and a clone of the rule starts without it, since a
/// clone may be changed (renamed apart) before it is used.
#[derive(Default)]
pub struct LhsAliasCell(std::sync::OnceLock<BTreeSet<Variable>>);

impl LhsAliasCell {
    /// The collected set, collecting it with `collect` on the first call.
    pub(crate) fn get_or_init(
        &self,
        collect: impl FnOnce() -> BTreeSet<Variable>,
    ) -> &BTreeSet<Variable> {
        self.0.get_or_init(collect)
    }
}

impl Clone for LhsAliasCell {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl PartialEq for LhsAliasCell {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for LhsAliasCell {}

impl fmt::Debug for LhsAliasCell {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("LhsAliasCell")
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RewriteRule {
    pub lhs: Term,
    /// The position of this rule among the rules of its axiom, when the axiom has several: the
    /// alternatives of a rewrite's disjunctive left-hand side, or a function equation's choices
    /// of one alternative per argument binder. `None` for an axiom internalized as one rule.
    pub lhs_alternative: Option<usize>,
    pub rhs: RuleRhs,
    pub requires: Condition,
    pub ensures: Condition,
    pub attributes: RuleAttributes,
    pub computed_attributes: ComputedRuleAttributes,
    pub existentials: BTreeSet<Variable>,
}

/// The rank of an equation tried after every group of its function's other equations
/// ([`ComputedRuleAttributes::ranked_after_siblings`]): an ordering key no stated number reaches
/// (every number is at most `MAX_RULE_PRIORITY`), not a number of the text. It is below
/// `u64::MAX`, the key the confluence check gives its witness equations, so the two never share
/// a group.
pub const AFTER_SIBLINGS_RANK: u64 = u64::MAX - 1;

impl RewriteRule {
    /// The key that orders the rule among the rules of its theory: its number
    /// (`attributes.priority`), or [`AFTER_SIBLINGS_RANK`] for an equation tried after every
    /// sibling group. A theory's groups are keyed by it ([`insert_theory`]); the rule's number
    /// itself is unchanged.
    #[must_use]
    pub fn rank(&self) -> u64 {
        if self.computed_attributes.ranked_after_siblings {
            AFTER_SIBLINGS_RANK
        } else {
            self.attributes.priority
        }
    }

    /// Exhaustive semantic comparison between two rules from different loaded definitions for
    /// agreement pruning: ignores provenance (`unique_id`, `label`, `origins`, lazy `identity` /
    /// `lhs_alias_variables`) and ignores `Symbol.attributes` inside terms/predicates (already
    /// verified globally by `BackendDefinition::load_analysis_diff`). When `allow_discharge_diff`
    /// is true (rewrite rules whose definedness discharge delta is tracked into `dirty_sentences`),
    /// `preserves_definedness` and the 5 load-time discharge fields are allowed to differ.
    #[must_use]
    pub fn eq_for_prune(&self, other: &Self, allow_discharge_diff: bool) -> bool {
        let Self {
            lhs: lhs_a,
            lhs_alternative: alt_a,
            rhs: rhs_a,
            requires: req_a,
            ensures: ens_a,
            attributes: attr_a,
            computed_attributes: comp_a,
            existentials: ex_a,
        } = self;
        let Self {
            lhs: lhs_b,
            lhs_alternative: alt_b,
            rhs: rhs_b,
            requires: req_b,
            ensures: ens_b,
            attributes: attr_b,
            computed_attributes: comp_b,
            existentials: ex_b,
        } = other;
        alt_a == alt_b
            && ex_a == ex_b
            && lhs_a.eq_ignoring_symbol_attrs(lhs_b)
            && rhs_a.eq_ignoring_symbol_attrs(rhs_b)
            && req_a.eq_ignoring_symbol_attrs(req_b)
            && ens_a.eq_ignoring_symbol_attrs(ens_b)
            && attr_a.eq_for_prune(attr_b, allow_discharge_diff)
            && comp_a.eq_for_prune(comp_b, allow_discharge_diff)
    }

    /// Exhaustive monotonicity check for a paired edited rule (`self` = baseline, `other` = mutant)
    /// verifying that no pre-`matched` refusal condition or dispatch/ranking attribute relaxed
    /// between `self` and `other` (which could let `other` proceed, jump priority, or widen
    /// `left_side_key` on a baseline run where `self` exited before `coverage::note_matched`).
    ///
    /// Note: callers verify `lhs` separately (`lhs.eq_ignoring_symbol_attrs` or `prune_unaliased`
    /// fallback when compiler-synthesized `#as` aliases differ).
    ///
    /// Destructures `RewriteRule`, `RuleAttributes`, `ComputedRuleAttributes`, and `RequiresReads`
    /// exhaustively so any newly added field fails to compile here until explicitly classified.
    #[must_use]
    pub fn pre_matched_monotone_for_prune(&self, other: &Self) -> bool {
        fn predicate_variables(rule: &RewriteRule) -> BTreeSet<Variable> {
            let mut vars = BTreeSet::new();
            let mut visit = |predicate: &Predicate| {
                predicate.visit_terms(&mut |term| {
                    vars.extend(term.attributes().variables.iter().cloned());
                });
            };
            rule.requires.iter().for_each(&mut visit);
            rule.ensures.iter().for_each(&mut visit);
            match &rule.rhs {
                RuleRhs::Disjunction(alternatives) => alternatives
                    .iter()
                    .for_each(|alt| alt.ensures.iter().for_each(&mut visit)),
                RuleRhs::Predicates(predicates) => predicates.iter().for_each(&mut visit),
                RuleRhs::Term(_) | RuleRhs::Top | RuleRhs::Bottom => {}
            }
            vars
        }
        let Self {
            lhs: _,
            lhs_alternative: alt_a,
            rhs: _,
            requires: _,
            ensures: _,
            attributes: attr_a,
            computed_attributes: comp_a,
            existentials: ex_a,
        } = self;
        let Self {
            lhs: _,
            lhs_alternative: alt_b,
            rhs: _,
            requires: _,
            ensures: _,
            attributes: attr_b,
            computed_attributes: comp_b,
            existentials: ex_b,
        } = other;
        self.rank() == other.rank()
            && alt_a == alt_b
            && ex_a.is_empty() == ex_b.is_empty()
            && predicate_variables(self) == predicate_variables(other)
            && attr_a.pre_matched_monotone_for_prune(attr_b)
            && comp_a.pre_matched_monotone_for_prune(comp_b)
    }
}

impl RuleAttributes {
    #[must_use]
    fn pre_matched_monotone_for_prune(&self, other: &Self) -> bool {
        let Self {
            priority: p_a,
            label: _l_a,
            unique_id: _id_a,
            simplification: simp_a,
            preserves_definedness: _pd_a,
            concreteness: conc_a,
            smt_lemma: smt_a,
            executable: exec_a,
            origins: _o_a,
            overload: ov_a,
            numbers: num_a,
            frontend_readings: fr_a,
        } = self;
        let Self {
            priority: p_b,
            label: _l_b,
            unique_id: _id_b,
            simplification: simp_b,
            preserves_definedness: _pd_b,
            concreteness: conc_b,
            smt_lemma: smt_b,
            executable: exec_b,
            origins: _o_b,
            overload: ov_b,
            numbers: num_b,
            frontend_readings: fr_b,
        } = other;
        p_a == p_b
            && simp_a == simp_b
            && conc_a == conc_b
            && smt_a == smt_b
            && exec_a == exec_b
            && ov_a == ov_b
            && num_a == num_b
            && fr_a == fr_b
    }

    #[must_use]
    fn eq_for_prune(&self, other: &Self, allow_discharge_diff: bool) -> bool {
        let Self {
            priority: p_a,
            label: _l_a,
            unique_id: _id_a,
            simplification: simp_a,
            preserves_definedness: pd_a,
            concreteness: conc_a,
            smt_lemma: smt_a,
            executable: exec_a,
            origins: _o_a,
            overload: ov_a,
            numbers: num_a,
            frontend_readings: fr_a,
        } = self;
        let Self {
            priority: p_b,
            label: _l_b,
            unique_id: _id_b,
            simplification: simp_b,
            preserves_definedness: pd_b,
            concreteness: conc_b,
            smt_lemma: smt_b,
            executable: exec_b,
            origins: _o_b,
            overload: ov_b,
            numbers: num_b,
            frontend_readings: fr_b,
        } = other;
        p_a == p_b
            && simp_a == simp_b
            && (allow_discharge_diff || pd_a == pd_b)
            && conc_a == conc_b
            && smt_a == smt_b
            && exec_a == exec_b
            && ov_a == ov_b
            && num_a == num_b
            && fr_a == fr_b
    }
}

impl ComputedRuleAttributes {
    #[must_use]
    fn pre_matched_monotone_for_prune(&self, other: &Self) -> bool {
        let Self {
            contains_ac_symbols: ac_a,
            undefined_symbols: _,
            variables: _,
            unbound_variables: uv_a,
            unbound_result_variables: urv_a,
            unread_map_frames: umf_a,
            unread_variables: uvar_a,
            discharged_by: _,
            definedness_discharged: _,
            discharge_rests_on_production_value: _,
            discharge_rests_on_functional_axiom: _,
            identity: _,
            association_open: ao_a,
            requires_reads:
                RequiresReads {
                    predicate_at_bool: pab_a,
                    several_values: sv_a,
                    negative: neg_a,
                },
            open_literals: ol_a,
            open_literal_in_lhs: olil_a,
            hookless_repeated: hr_a,
            written_hookless_literals: whl_a,
            left_side_key: lsk_a,
            lhs_alias_variables: _,
            ranked_after_siblings: ras_a,
            owise_premise: op_a,
            nonexecutable_siblings: nes_a,
            commutative_ac_fast_path: cafp_a,
        } = self;
        let Self {
            contains_ac_symbols: ac_b,
            undefined_symbols: _,
            variables: _,
            unbound_variables: uv_b,
            unbound_result_variables: urv_b,
            unread_map_frames: umf_b,
            unread_variables: uvar_b,
            discharged_by: _,
            definedness_discharged: _,
            discharge_rests_on_production_value: _,
            discharge_rests_on_functional_axiom: _,
            identity: _,
            association_open: ao_b,
            requires_reads:
                RequiresReads {
                    predicate_at_bool: pab_b,
                    several_values: sv_b,
                    negative: neg_b,
                },
            open_literals: ol_b,
            open_literal_in_lhs: olil_b,
            hookless_repeated: hr_b,
            written_hookless_literals: whl_b,
            left_side_key: lsk_b,
            lhs_alias_variables: _,
            ranked_after_siblings: ras_b,
            owise_premise: op_b,
            nonexecutable_siblings: nes_b,
            commutative_ac_fast_path: cafp_b,
        } = other;
        let nes_ok = match (nes_a, nes_b) {
            (None, None) => true,
            (Some(a), Some(b)) => {
                a.unread == b.unread
                    && a.rules.len() == b.rules.len()
                    && a.rules
                        .iter()
                        .zip(&b.rules)
                        .all(|(ra, rb)| ra.eq_for_prune(rb, false))
            }
            _ => false,
        };
        let requires_reads_monotone =
            !*neg_a || (*neg_b && (!*pab_a || *pab_b) && (!*sv_a || *sv_b));
        nes_ok
            && requires_reads_monotone
            && ac_a == ac_b
            && uv_a == uv_b
            && urv_a == urv_b
            && umf_a == umf_b
            && uvar_a == uvar_b
            && ao_a == ao_b
            && ol_a == ol_b
            && olil_a == olil_b
            && hr_a == hr_b
            && whl_a.len() == whl_b.len()
            && whl_a
                .iter()
                .all(|lit| whl_b.iter().any(|nlit| lit.eq_ignoring_symbol_attrs(nlit)))
            && whl_b
                .iter()
                .all(|nlit| whl_a.iter().any(|lit| lit.eq_ignoring_symbol_attrs(nlit)))
            && lsk_a == lsk_b
            && ras_a == ras_b
            && op_a == op_b
            && cafp_a == cafp_b
    }

    #[must_use]
    fn eq_for_prune(&self, other: &Self, allow_discharge_diff: bool) -> bool {
        let Self {
            contains_ac_symbols: ac_a,
            undefined_symbols: undef_a,
            variables: vars_a,
            unbound_variables: uv_a,
            unbound_result_variables: urv_a,
            unread_map_frames: umf_a,
            unread_variables: uvar_a,
            discharged_by: db_a,
            definedness_discharged: dd_a,
            discharge_rests_on_production_value: drpv_a,
            discharge_rests_on_functional_axiom: drfa_a,
            identity: _id_a,
            association_open: ao_a,
            requires_reads: rr_a,
            open_literals: ol_a,
            open_literal_in_lhs: olil_a,
            hookless_repeated: hr_a,
            written_hookless_literals: whl_a,
            left_side_key: lsk_a,
            lhs_alias_variables: _lav_a,
            ranked_after_siblings: ras_a,
            owise_premise: op_a,
            nonexecutable_siblings: nes_a,
            commutative_ac_fast_path: cafp_a,
        } = self;
        let Self {
            contains_ac_symbols: ac_b,
            undefined_symbols: undef_b,
            variables: vars_b,
            unbound_variables: uv_b,
            unbound_result_variables: urv_b,
            unread_map_frames: umf_b,
            unread_variables: uvar_b,
            discharged_by: db_b,
            definedness_discharged: dd_b,
            discharge_rests_on_production_value: drpv_b,
            discharge_rests_on_functional_axiom: drfa_b,
            identity: _id_b,
            association_open: ao_b,
            requires_reads: rr_b,
            open_literals: ol_b,
            open_literal_in_lhs: olil_b,
            hookless_repeated: hr_b,
            written_hookless_literals: whl_b,
            left_side_key: lsk_b,
            lhs_alias_variables: _lav_b,
            ranked_after_siblings: ras_b,
            owise_premise: op_b,
            nonexecutable_siblings: nes_b,
            commutative_ac_fast_path: cafp_b,
        } = other;
        let discharge_ok = allow_discharge_diff
            || (undef_a == undef_b
                && db_a == db_b
                && dd_a == dd_b
                && drpv_a == drpv_b
                && drfa_a == drfa_b);
        let nes_ok = match (nes_a, nes_b) {
            (None, None) => true,
            (Some(a), Some(b)) => {
                a.unread == b.unread
                    && a.rules.len() == b.rules.len()
                    && a.rules
                        .iter()
                        .zip(&b.rules)
                        .all(|(ra, rb)| ra.eq_for_prune(rb, false))
            }
            _ => false,
        };
        discharge_ok
            && nes_ok
            && ac_a == ac_b
            && vars_a == vars_b
            && uv_a == uv_b
            && urv_a == urv_b
            && umf_a == umf_b
            && uvar_a == uvar_b
            && ao_a == ao_b
            && rr_a == rr_b
            && ol_a == ol_b
            && olil_a == olil_b
            && hr_a == hr_b
            && whl_a.len() == whl_b.len()
            && whl_a
                .iter()
                .zip(whl_b.iter())
                .all(|(ta, tb)| ta.eq_ignoring_symbol_attrs(tb))
            && lsk_a == lsk_b
            && ras_a == ras_b
            && op_a == op_b
            && cafp_a == cafp_b
    }
}

impl PredicateRewriteRule {
    #[must_use]
    pub fn eq_for_prune(&self, other: &Self) -> bool {
        let Self {
            lhs: lhs_a,
            rhs: rhs_a,
            requires: req_a,
            attributes: attr_a,
            unbound_result_variables: urv_a,
            variables: vars_a,
            open_literals: ol_a,
            requires_reads: rr_a,
        } = self;
        let Self {
            lhs: lhs_b,
            rhs: rhs_b,
            requires: req_b,
            attributes: attr_b,
            unbound_result_variables: urv_b,
            variables: vars_b,
            open_literals: ol_b,
            requires_reads: rr_b,
        } = other;
        lhs_a.eq_ignoring_symbol_attrs(lhs_b)
            && rhs_a.len() == rhs_b.len()
            && rhs_a
                .iter()
                .zip(rhs_b.iter())
                .all(|(pa, pb)| pa.eq_ignoring_symbol_attrs(pb))
            && req_a.eq_ignoring_symbol_attrs(req_b)
            && attr_a.eq_for_prune(attr_b, false)
            && urv_a == urv_b
            && vars_a == vars_b
            && ol_a == ol_b
            && rr_a == rr_b
    }
}

impl RuleRhs {
    #[must_use]
    pub fn eq_ignoring_symbol_attrs(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Term(a), Self::Term(b)) => a.eq_ignoring_symbol_attrs(b),
            (Self::Disjunction(a), Self::Disjunction(b)) => {
                a.len() == b.len()
                    && a.iter().zip(b).all(|(x, y)| {
                        x.term.eq_ignoring_symbol_attrs(&y.term)
                            && x.ensures.eq_ignoring_symbol_attrs(&y.ensures)
                    })
            }
            (Self::Top, Self::Top) | (Self::Bottom, Self::Bottom) => true,
            (Self::Predicates(a), Self::Predicates(b)) => {
                a.len() == b.len()
                    && a.iter()
                        .zip(b)
                        .all(|(x, y)| x.eq_ignoring_symbol_attrs(y))
            }
            _ => false,
        }
    }
}

impl Predicate {
    #[must_use]
    pub fn eq_ignoring_symbol_attrs(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::True, Self::True) | (Self::False, Self::False) => true,
            (Self::Term(a), Self::Term(b))
            | (Self::Ceil(a), Self::Ceil(b))
            | (Self::Floor(a), Self::Floor(b))
            | (Self::Defined(a), Self::Defined(b)) => a.eq_ignoring_symbol_attrs(b),
            (Self::Equals(a1, a2), Self::Equals(b1, b2))
            | (Self::In(a1, a2), Self::In(b1, b2)) => {
                a1.eq_ignoring_symbol_attrs(b1) && a2.eq_ignoring_symbol_attrs(b2)
            }
            (Self::Not(a), Self::Not(b)) => a.eq_ignoring_symbol_attrs(b),
            (Self::And(a), Self::And(b)) | (Self::Or(a), Self::Or(b)) => {
                a.len() == b.len()
                    && a.iter()
                        .zip(b.iter())
                        .all(|(x, y)| x.eq_ignoring_symbol_attrs(y))
            }
            (Self::Implies(a1, a2), Self::Implies(b1, b2))
            | (Self::Iff(a1, a2), Self::Iff(b1, b2)) => {
                a1.eq_ignoring_symbol_attrs(b1) && a2.eq_ignoring_symbol_attrs(b2)
            }
            (Self::Exists(va, a), Self::Exists(vb, b))
            | (Self::Forall(va, a), Self::Forall(vb, b)) => {
                va == vb && a.eq_ignoring_symbol_attrs(b)
            }
            (Self::Absent(a), Self::Absent(b)) => {
                a.binder == b.binder
                    && a.key.eq_ignoring_symbol_attrs(&b.key)
                    && a.rest.eq_ignoring_symbol_attrs(&b.rest)
                    && a.joined.eq_ignoring_symbol_attrs(&b.joined)
            }
            _ => false,
        }
    }
}

impl crate::condition::Condition {
    #[must_use]
    pub fn eq_ignoring_symbol_attrs(&self, other: &Self) -> bool {
        self.len() == other.len()
            && self
                .iter()
                .zip(other.iter())
                .all(|(a, b)| a.eq_ignoring_symbol_attrs(b))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PredicateRewriteRule {
    pub lhs: Predicate,
    pub rhs: Vec<Predicate>,
    pub requires: Condition,
    pub attributes: RuleAttributes,
    /// The free variables of `rhs` that `lhs` does not bind, in the definition's spelling, as
    /// [`ComputedRuleAttributes::unbound_result_variables`] states them for a term equation.
    pub unbound_result_variables: Vec<String>,
    /// The variable sets `rename_predicate_rule_apart` tests, computed once from the three
    /// parts above by [`PredicateRewriteRule::new`].
    pub variables: PredicateRuleVariables,
    /// The sentence's open literals, as [`ComputedRuleAttributes::open_literals`] states them for
    /// a term equation; empty from [`PredicateRewriteRule::new`].
    pub open_literals: Arc<[Arc<str>]>,
    /// The registry rows its `requires` reads, its condition slot's encoding
    /// `\equals{Bool, S}(P, true)` read as "`P` holds" ([`RequiresReads`]), as
    /// [`ComputedRuleAttributes::requires_reads`] states them for a term equation; set when the
    /// definition is loaded, empty from [`PredicateRewriteRule::new`].
    pub requires_reads: RequiresReads,
}

/// Every variable a predicate equation mentions, free or bound, and those free variables of
/// its right-hand side and requires that its left-hand side does not bind.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PredicateRuleVariables {
    pub all: BTreeSet<Variable>,
    pub unbound: BTreeSet<Variable>,
}

impl PredicateRewriteRule {
    pub fn new(
        lhs: Predicate,
        rhs: Vec<Predicate>,
        requires: Condition,
        attributes: RuleAttributes,
    ) -> Self {
        let mut all = BTreeSet::new();
        collect_all_variables(std::slice::from_ref(&lhs), &mut all);
        collect_all_variables(&rhs, &mut all);
        collect_all_variables(requires.iter(), &mut all);
        let bound = lhs.free_variables();
        let unbound_result = free_variables_of(&rhs)
            .into_iter()
            .filter(|variable| !bound.contains(variable))
            .collect::<BTreeSet<_>>();
        let unbound_result_variables = definition_spellings(&unbound_result);
        let mut unbound = unbound_result;
        unbound.extend(
            free_variables_of(requires.iter())
                .into_iter()
                .filter(|variable| !bound.contains(variable)),
        );
        Self {
            lhs,
            rhs,
            requires,
            attributes,
            unbound_result_variables,
            variables: PredicateRuleVariables { all, unbound },
            open_literals: Arc::from([]),
            requires_reads: RequiresReads::default(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RhsAlternative {
    pub term: Term,
    pub ensures: Condition,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RuleRhs {
    Term(Term),
    Disjunction(Vec<RhsAlternative>),
    Top,
    Bottom,
    Predicates(Vec<Predicate>),
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum TermIndex {
    Symbol(Name),
    Injection,
    Map,
    List,
    Set,
    DomainValue,
    Variable,
    And,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum CellIndex {
    /// A conjunction of two distinct rigid heads (`meet`): it matches no rigid head, and only a
    /// wildcard (a variable or a function, keyed `Anything`) on the other side leaves the
    /// matcher undecided.
    None,
    Anything,
    Constructor(Name),
    /// A head in some `symbol-overload` relation that the rewrite matcher treats as rigid in
    /// the term the key is computed from: a constructor, or a production with `anywhere`
    /// equations that is not a declared function (on the subject side, in an instance-normal
    /// application only). Overload resolution may lift it to another
    /// production of its relation. An `anywhere` head is rigid only in that term: simplifying
    /// the term (a remainder under a stronger path condition) may rewrite it to any
    /// constructor, so a key computed from one term must not select rules for its simplified
    /// successor (`fold_lower_priority_groups` selects again).
    Overloaded,
    /// A production with `anywhere` equations that is not a declared function and is in no
    /// `symbol-overload` relation. The rewrite matcher reads it as written, fixed
    /// (`matching::matcher_root_policy`), and refutes it against a different rigid head, except
    /// against another non-constructor
    /// head under injections from unrelated sorts that may overlap, which it defers; so it
    /// covers `Overloaded` too. Only a rule's key uses it: a subject's `anywhere` head, which
    /// its equations may still rewrite, is `Anything` (`subject_index`). A function that is
    /// evaluated rather than matched is `Anything` on both sides.
    Anywhere(Name),
    /// A domain value of a hooked sort, by its canonical text: the hook makes two distinct texts
    /// distinct elements, so the matcher refutes a value against another of a different text.
    Value(KoreString),
    /// A hookless literal (`Term::holds_hookless_literal`), keyed without its text. That two
    /// such literals of different texts share no element is a reading of
    /// kk:t440-hookless-token-dv (`crate::hookless`, sentence (a)), which the matcher takes only
    /// where its run does, so the key covers every value key, and a value key covers it: the
    /// index, which selects the same candidates in every reading mode and over every priority
    /// group at once, never drops a rule at a pair of domain values that only a reading makes
    /// apart. The matcher answers the point for the candidates it attempts. Against any other
    /// rigid head it is a value, refuted as one.
    HooklessValue,
    Map,
    List,
    Set,
}

impl CellIndex {
    pub fn covers(&self, subject: &Self) -> bool {
        matches!(self, Self::Anything)
            || matches!(subject, Self::Anything)
            || (self == subject && !matches!(self, Self::None))
            || matches!(
                (self, subject),
                (Self::Overloaded, Self::Anywhere(_))
                    | (Self::Anywhere(_), Self::Overloaded)
                    | (Self::HooklessValue, Self::Value(_))
                    | (Self::Value(_), Self::HooklessValue)
            )
    }

    /// The key of a conjunction `left /\ right`. The matcher matches each conjunct against the
    /// same term, so the conjunction is refuted where either conjunct is, and the key must still
    /// cover every term that both conjuncts' keys cover. A function conjunct is `Anything` and
    /// leaves the other key; two distinct `Overloaded`/`Anywhere` keys both cover `Overloaded`;
    /// two distinct value keys (a hookless literal's among them) both cover `HooklessValue`, and
    /// `HooklessValue` covers what either covers; any other two distinct keys share only
    /// `Anything`, which `None` covers.
    pub fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::None, _) | (_, Self::None) => Self::None,
            (Self::Anything, other) | (other, Self::Anything) => other,
            (left, right) if left == right => left,
            (Self::Overloaded | Self::Anywhere(_), Self::Overloaded | Self::Anywhere(_)) => {
                Self::Overloaded
            }
            (Self::Value(_) | Self::HooklessValue, Self::Value(_) | Self::HooklessValue) => {
                Self::HooklessValue
            }
            _ => Self::None,
        }
    }
}

/// The cell keys of a rule or of one `<k>` cell of a subject, with the root each key was
/// computed from ([`HeadRoot`]), which decides what a separation of two different keys rests on
/// (`RuleIndex::covers`).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RuleIndex {
    keys: Vec<CellIndex>,
    roots: Vec<Option<HeadRoot>>,
}

/// The term a cell key was computed from, below its injections: its sort and, where it is an
/// application, its symbol; `None` where no one root is known (a conjunction of two keyed
/// conjuncts, a variable).
///
/// Two keys that differ at one position separate the rule from the subject only as the matcher
/// would, and the matcher's separation of two such heads rests on what
/// [`ConstructorGround::of_differing_root_symbols`] says of their roots: at two different sorts
/// the injections above them are compared first, refuted by the sort order, or as an
/// application against an injection only where kk:t401-inj-ctor-distinct's convention parts
/// them (`HeadRoot::convention_parts`; elsewhere nothing separates them and the index keeps
/// the rule), which reads nothing of kk:t396; at one sort, two different
/// constructors are apart by a written no-confusion sentence or by `kseq`/`dotk` reading-free,
/// and otherwise (a constructor with no such sentence, or against a domain value, a collection
/// or an `anywhere` head) only by `constructor{}()`'s reading `constructors-unless-equated`.
/// The index takes no reading: it keeps such a rule and the matcher, which records the reading
/// where it is taken, decides it.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum HeadRoot {
    /// One root: its sort and, where it is an application, its symbol; with the source sort of
    /// the outermost injection above it at the key's position, where one is.
    Term {
        sort: Sort,
        symbol: Option<Arc<Symbol>>,
        injected: Option<Sort>,
    },
    /// A conjunction of two terms of one sort whose roots are different free constructors
    /// apart on a written or reading-free ground ([`ConstructorGround::WrittenAxiom`],
    /// [`ConstructorGround::ReadingFree`]): no element has both roots, so the conjunction
    /// denotes nothing and no term is an instance of it. Its separation from any other key
    /// reads nothing of kk:t396 (`\and(inj(a1), inj(b1))` where a written F2 states `a1` and
    /// `b1` apart).
    Empty,
}

impl HeadRoot {
    fn of(term: &Term) -> Option<Self> {
        match term.kind() {
            TermKind::Injection { source, term, .. } => match Self::of(term)? {
                Self::Term { sort, symbol, .. } => Some(Self::Term {
                    sort,
                    symbol,
                    injected: Some(*source),
                }),
                Self::Empty => Some(Self::Empty),
            },
            TermKind::Variable(_) | TermKind::And(..) => None,
            TermKind::Application { symbol, .. } => Some(Self::Term {
                sort: term.sort(),
                symbol: Some(symbol.clone()),
                injected: None,
            }),
            TermKind::DomainValue { .. }
            | TermKind::Map { .. }
            | TermKind::List { .. }
            | TermKind::Set { .. } => Some(Self::Term {
                sort: term.sort(),
                symbol: None,
                injected: None,
            }),
        }
    }

    /// The root of a conjunction of two conjuncts keyed differently, with the roots `left` and
    /// `right`: [`Self::Empty`] where either conjunct denotes nothing or the two roots are
    /// different free constructors of one sort apart on a written or reading-free ground, and
    /// unknown otherwise (the conjunction may denote an element of either root's form).
    fn of_conjunction(left: Option<&Self>, right: Option<&Self>) -> Option<Self> {
        match (left?, right?) {
            (Self::Empty, _) | (_, Self::Empty) => Some(Self::Empty),
            (
                Self::Term {
                    sort: left_sort,
                    symbol: Some(left),
                    ..
                },
                Self::Term {
                    sort: right_sort,
                    symbol: Some(right),
                    ..
                },
            ) if left_sort == right_sort
                && left.attributes.head_role() == HeadRole::FreeConstructor
                && right.attributes.head_role() == HeadRole::FreeConstructor
                && matches!(
                    ConstructorGround::of_differing_root_symbols(Some(left), Some(right)),
                    Some(ConstructorGround::WrittenAxiom | ConstructorGround::ReadingFree)
                ) =>
            {
                Some(Self::Empty)
            }
            _ => None,
        }
    }

    /// Whether kk:t401-inj-ctor-distinct's convention parts the two roots, where one is under
    /// an injection at the key's position and the other is an application there: `Some(true)`
    /// where it holds of the application's symbol at the injection's source
    /// (`SymbolAttributes::apart_from_injection`, settled, reading nothing), `Some(false)`
    /// where it does not, which leaves the two apart in no scope (`head::Apart::of_roots`), and
    /// `None` for every other pair.
    fn convention_parts(rule: &Self, subject: &Self) -> Option<bool> {
        let parts = |injected: &Self, application: &Self| match (injected, application) {
            (
                Self::Term {
                    injected: Some(source),
                    ..
                },
                Self::Term {
                    symbol: Some(symbol),
                    injected: None,
                    ..
                },
            ) => Some(
                symbol.sort_variables.is_empty() && symbol.attributes.apart_from_injection(source),
            ),
            _ => None,
        };
        parts(rule, subject).or_else(|| parts(subject, rule))
    }

    /// Whether the separation of the rule's root `rule` from the subject's root `subject`, whose
    /// keys differ, rests on `constructor{}()`'s reading alone (the type documentation), or on
    /// nothing at all: an application against an injection kk:t401-inj-ctor-distinct's
    /// convention does not part ([`Self::convention_parts`]); an unknown root is taken to. A
    /// root that denotes nothing ([`Self::Empty`]) rests on none.
    fn separation_reads_the_attribute(rule: Option<&Self>, subject: Option<&Self>) -> bool {
        match (rule, subject) {
            (Some(Self::Empty), _) | (_, Some(Self::Empty)) => false,
            (Some(rule), Some(subject))
                if let Some(parted) = Self::convention_parts(rule, subject) =>
            {
                !parted
            }
            (
                Some(Self::Term {
                    sort: rule_sort,
                    symbol: rule_symbol,
                    ..
                }),
                Some(Self::Term {
                    sort: subject_sort,
                    symbol: subject_symbol,
                    ..
                }),
            ) => {
                rule_sort == subject_sort
                    && !ConstructorGround::every_reading(
                        ConstructorGround::of_differing_root_symbols(
                            rule_symbol.as_deref(),
                            subject_symbol.as_deref(),
                        ),
                    )
            }
            (None, _) | (_, None) => true,
        }
    }
}

impl RuleIndex {
    /// The keys of a rule or a cell that keys nothing: `Anything` at the head and the next item.
    fn anything() -> Self {
        Self {
            keys: vec![CellIndex::Anything, CellIndex::Anything],
            roots: vec![None, None],
        }
    }

    /// These keys with every key that reads a domain value's text made `Anything`: a value key,
    /// a `HooklessValue` that a conjunction of two value keys gives, and a `None` that a
    /// conjunction of a value with another rigid head gives. The keys of a
    /// rule holding a literal whose element the definition leaves open (`crate::literal`), whose
    /// value keys hold k-rust's element: in another model the rule may match a subject they
    /// reject, so it is attempted there, and the attempt is marked.
    pub(crate) fn reading_no_value(self) -> Self {
        Self {
            keys: self
                .keys
                .into_iter()
                .map(|key| match key {
                    CellIndex::Value(_) | CellIndex::HooklessValue | CellIndex::None => {
                        CellIndex::Anything
                    }
                    key => key,
                })
                .collect(),
            roots: self.roots,
        }
    }

    /// Whether a rule with these keys may match the subject `subject` was computed from: every
    /// cell key covers the keys of one of the subject's `<k>` cells, or differs from it only
    /// where the separation rests on `constructor{}()`'s reading alone ([`HeadRoot`]), which the
    /// matcher decides.
    pub fn covers(&self, subject: &SubjectKey) -> bool {
        subject.cells.iter().any(|cells| self.covers_cells(cells))
    }

    fn covers_cells(&self, subject: &Self) -> bool {
        self.keys.len() == subject.keys.len()
            && self
                .keys
                .iter()
                .zip(&self.roots)
                .zip(subject.keys.iter().zip(&subject.roots))
                .all(|((rule, rule_root), (key, root))| {
                    rule.covers(key)
                        || HeadRoot::separation_reads_the_attribute(
                            rule_root.as_ref(),
                            root.as_ref(),
                        )
                })
    }

    pub fn cells(&self) -> &[CellIndex] {
        &self.keys
    }

    /// Why these keys are kept for the subject cell `subject` at each position where the key
    /// does not cover the subject's: the index keeps the rule there because the separation rests
    /// on no written or reading-free ground ([`HeadRoot`]). Empty where every key covers. Read by
    /// the tests that classify what the index keeps beyond the keys alone.
    #[must_use]
    pub fn kept_separations(&self, subject: &Self) -> Vec<KeptSeparation> {
        self.keys
            .iter()
            .zip(&self.roots)
            .zip(subject.keys.iter().zip(&subject.roots))
            .filter(|((rule, _), (key, _))| !rule.covers(key))
            .map(|((_, rule), (_, subject))| KeptSeparation::of(rule.as_ref(), subject.as_ref()))
            .collect()
    }
}

/// What separates a rule's key from a subject's key it does not cover where the index keeps the
/// rule ([`RuleIndex::kept_separations`]).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum KeptSeparation {
    /// One side has no one known root (a variable, a conjunction): nothing separates the keys.
    UnknownRoot,
    /// One side denotes nothing (a conjunction of two constructors apart on a written or
    /// reading-free ground): the index drops the candidate there, so a kept rule never has
    /// this separation; it is named only when the separations of a dropped one are asked.
    EmptyConjunction,
    /// A free constructor against a domain value or a collection of its sort: apart by
    /// `constructor{}()` alone, kk:t396's point, which the matcher decides and records.
    ConstructorAgainstValue,
    /// A free constructor against a function or `anywhere{}()` application (ruling a8 on rigid
    /// heads): the matcher withholds it, naming the entry
    /// ([`crate::term::head::UnvaluedHead`]).
    ConstructorAgainstUnvaluedHead(crate::term::head::UnvaluedHead),
    /// A free constructor named by no overload attribute against an application of a production
    /// kk:t818-kore-anywhere-apart's row speaks of (`term::head::reads_anywhere_row`): apart
    /// under the row's
    /// default `congruence-apart`, which the matcher reads and records.
    ConstructorAgainstAnywhereProduction,
    /// Two free constructors of one sort with no written no-confusion sentence between them:
    /// apart by `constructor{}()` alone, kk:t396's point.
    ConstructorsWithoutApartness { rule: Name, subject: Name },
    /// An application against an injection that kk:t401-inj-ctor-distinct's convention does not
    /// part (outside its scope, or in a text with several `sortInjection{}()` symbols,
    /// kk:t841-several-sort-injections (4)): apart in no scope, which the matcher holds back.
    ApplicationAgainstInjection,
    /// Any other pair: the roots' symbols, `None` for a domain value or a collection.
    Other {
        rule: Option<Name>,
        subject: Option<Name>,
    },
}

impl KeptSeparation {
    fn of(rule: Option<&HeadRoot>, subject: Option<&HeadRoot>) -> Self {
        if let (Some(rule), Some(subject)) = (rule, subject)
            && HeadRoot::convention_parts(rule, subject) == Some(false)
        {
            return Self::ApplicationAgainstInjection;
        }
        let (
            Some(HeadRoot::Term {
                sort: rule_sort,
                symbol: rule_symbol,
                ..
            }),
            Some(HeadRoot::Term {
                sort: subject_sort,
                symbol: subject_symbol,
                ..
            }),
        ) = (rule, subject)
        else {
            return if matches!(rule, Some(HeadRoot::Empty))
                || matches!(subject, Some(HeadRoot::Empty))
            {
                Self::EmptyConjunction
            } else {
                Self::UnknownRoot
            };
        };
        let free = |symbol: Option<&Symbol>| {
            symbol.is_some_and(|symbol| symbol.attributes.head_role() == HeadRole::FreeConstructor)
        };
        let (left, right) = (rule_symbol.as_deref(), subject_symbol.as_deref());
        match (left, right) {
            (Some(_), None) | (None, Some(_)) if free(left) || free(right) => {
                return Self::ConstructorAgainstValue;
            }
            (Some(left), Some(right)) => {
                let pair = match (free(Some(left)), free(Some(right))) {
                    (true, false) => Some((right, left)),
                    (false, true) => Some((left, right)),
                    (true, true) => {
                        if rule_sort == subject_sort
                            && !left.attributes.stated_facts().apart_from(&right.name)
                            && !right.attributes.stated_facts().apart_from(&left.name)
                        {
                            return Self::ConstructorsWithoutApartness {
                                rule: left.name.clone(),
                                subject: right.name.clone(),
                            };
                        }
                        None
                    }
                    (false, false) => None,
                };
                if let Some((head, constructor)) = pair {
                    if crate::term::head::reads_anywhere_row(
                        &head.attributes,
                        &constructor.attributes,
                    ) {
                        return Self::ConstructorAgainstAnywhereProduction;
                    }
                    if let Some(case) = crate::term::head::UnvaluedHead::against(
                        &head.attributes,
                        &constructor.attributes,
                    ) {
                        return Self::ConstructorAgainstUnvaluedHead(case);
                    }
                }
            }
            _ => {}
        }
        Self::Other {
            rule: left.map(|symbol| symbol.name.clone()),
            subject: right.map(|symbol| symbol.name.clone()),
        }
    }
}

/// The keys rewrite selection uses for one subject, built only by [`subject_index`]: whether the
/// subject's root is fixed, with its term index, and the cell keys of each of its `<k>` cells
/// (one entry, all `Anything`, when no cell is keyed). Two subjects with equal keys are offered
/// the same candidates, so a caller that reselects rules only when the keys change (the rewrite
/// loop's remainder) compares this whole key, root fixedness included.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SubjectKey {
    top: TopKey,
    /// Sorted and without repeats; never empty.
    cells: Vec<RuleIndex>,
}

/// The subject's term index, and whether its root is the root of every value the subject
/// denotes (`term::head::classify_value`).
#[derive(Clone, Debug, Eq, PartialEq)]
enum TopKey {
    /// The root is fixed: a rule stored under another root's bucket has a left-hand side whose
    /// root differs from the subject's, which the rewrite matcher refutes.
    Fixed(TermIndex),
    /// The root may be the root of another value (a variable, a conjunction, a function
    /// application, an equation head without evidence): every bucket is offered, the own bucket
    /// first.
    Open(TermIndex),
}

impl SubjectKey {
    /// The cell keys of a subject keyed by at most one `<k>` cell: the head of that cell and the
    /// item after it, or `Anything` twice when no cell is keyed.
    ///
    /// # Panics
    ///
    /// If the subject is keyed by several `<k>` cells; read [`SubjectKey::cell_keys`] then.
    pub fn cells(&self) -> &[CellIndex] {
        let [cells] = self.cells.as_slice() else {
            panic!("a subject keyed by several <k> cells has no single cell key");
        };
        cells.cells()
    }

    /// The cell keys of each `<k>` cell the subject is keyed by, sorted and without repeats.
    pub fn cell_keys(&self) -> &[RuleIndex] {
        &self.cells
    }

    /// The term-index buckets this key offers, in trial order: the own bucket, then `Variable`,
    /// then, for an open root only, every other bucket of `theory` in `TermIndex` order. The
    /// single definition of which buckets a subject may match.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn buckets<'r>(&'r self, theory: &'r RewriteTheory) -> impl Iterator<Item = &'r TermIndex> {
        const VARIABLE: &TermIndex = &TermIndex::Variable;
        let (own, open) = match &self.top {
            TopKey::Fixed(own) => (own, false),
            TopKey::Open(own) => (own, true),
        };
        let variable = (own != VARIABLE).then_some(VARIABLE);
        let others = open
            .then(|| {
                theory
                    .keys()
                    .filter(move |key| *key != own && *key != VARIABLE)
            })
            .into_iter()
            .flatten();
        std::iter::once(own).chain(variable).chain(others)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IndexedRewriteRule {
    pub rule: Arc<RewriteRule>,
    pub index: RuleIndex,
}

impl std::ops::Deref for IndexedRewriteRule {
    type Target = RewriteRule;

    fn deref(&self) -> &Self::Target {
        &self.rule
    }
}

pub type Theory = BTreeMap<TermIndex, BTreeMap<u64, Vec<Arc<RewriteRule>>>>;
pub type RewriteTheory = BTreeMap<TermIndex, BTreeMap<u64, Vec<IndexedRewriteRule>>>;
pub type PredicateTheory = BTreeMap<u64, Vec<Arc<PredicateRewriteRule>>>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RuleKind {
    Rewrite,
    Function,
    Simplification,
    Ceil,
}

// A value of the load only, moved once into its theory: boxing the larger variant would cost an
// allocation per rule and save nothing that lasts.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum InternalizedRule {
    Term(RuleKind, RewriteRule),
    Predicate(PredicateRewriteRule),
    /// A ceil axiom the load keeps no rule of ([`UnlicensedCeilAxiom`]).
    UnlicensedCeil(UnlicensedCeilAxiom),
}

/// A ceil axiom whose left-hand side holds an injection `inj{A, B}` at a pair the text writes no
/// subsort for: the load keeps no rule of it, so no reader of the ceil theory sees it, and keeps
/// this record of it for the whole-text answer, which names it unread
/// ([`crate::definedness::CeilEquationUnread::UnlicensedInjection`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnlicensedCeilAxiom {
    /// The axiom's attributes, which name it.
    pub attributes: RuleAttributes,
    /// The written head of its left-hand side, where that side is an application.
    pub head: Option<Name>,
    /// The first injection's two sorts the load found unlicensed, `A` and `B` of `inj{A, B}`.
    pub source: Box<kore::Sort>,
    pub target: Box<kore::Sort>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RulePatternError {
    MissingTerm,
    TermDisjunction,
    UnsupportedPredicate(&'static str),
    /// A function argument binder whose variable, as written, has another sort than a term it
    /// binds. The variable is held in its KORE form, as [`DefinitionError`] holds its sorts.
    BinderSortMismatch(kore::Variable),
    /// A component `\not(φ)` of a rewrite left-hand side, after alias unfolding, with a term
    /// pattern in a predicate position of `φ`: it states that the subject is outside a set of
    /// configurations, which no predicate of a rule expresses, so it would be misread. Carries
    /// the refused axiom's name and position ([`RuleAttributes::written_name`], `None` when it
    /// has neither) and its sentence.
    NegatedConfiguration {
        axiom: Option<String>,
        sentence: Box<SentenceKey>,
    },
    /// A condition conjoined to a term (a non-term conjunct of a side or of a term-level `\and`,
    /// after alias unfolding) that is a matching-logic connective (`connective`) with a term
    /// pattern in a predicate position (`has_term_in_predicate_position`), such as the
    /// `\implies{SortInt{}}(3, 4)` of `\and{SortInt{}}(\implies{SortInt{}}(3, 4), V)` or the
    /// `\not{SortBool{}}(true)` of `\and{SortBool{}}(B, \not{SortBool{}}(true))`. Conjoined to a
    /// term, a connective over terms denotes a set of values of their sort (`(Int ∖ {3}) ∪ {4}`,
    /// `{false}`), not a condition: reading it as a predicate would read each of its terms as
    /// `t = true`. In a rewrite left-hand side a `\not` is [`Self::NegatedConfiguration`]. When
    /// the connective is in a definition's axiom, carries its sentence, and the axiom's name
    /// and position ([`RuleAttributes::written_name`]) if it has either.
    TermConnectiveInConjunction {
        connective: &'static str,
        axiom: Option<String>,
        sentence: Option<Box<SentenceKey>>,
    },
    /// A term of another sort than `SortBool{}` (`sort`, in its KORE form) where a predicate is
    /// read: a term read as a predicate states that it is `true`, which has a meaning only for a
    /// term of a sort named `SortBool`, the Boolean where the sort is hooked `BOOL.Bool` and an
    /// equality with its hookless value `true` where it is not. When the term is in a
    /// definition's axiom, carries its sentence, and the axiom's name and position
    /// ([`RuleAttributes::written_name`]) if it has either.
    NonBoolTermAsPredicate {
        sort: Box<kore::Sort>,
        axiom: Option<String>,
        sentence: Option<Box<SentenceKey>>,
    },
    /// A term of a `SortBool{}` declared with no hook `BOOL.Bool` and no domain values where a
    /// predicate is read. Read as written, the term is compared with the sort's value `true`;
    /// the cause of the refusal is that the sort has no domain values, so there is no `true` to
    /// compare it with. Located as [`Self::NonBoolTermAsPredicate`] is.
    UnhookedBoolTermWithoutTrue {
        axiom: Option<String>,
        sentence: Option<Box<SentenceKey>>,
    },
    /// A request read as a predicate (a pattern that states no term, or one that its operation
    /// reads as a predicate) with a term pattern in a predicate position
    /// (`has_term_in_predicate_position`): the pattern itself when `connective` is `None`, or a
    /// term below its root matching-logic connective `connective`, as in
    /// `\not{SortBool{}}(\dv{SortBool{}}("true"))`. A term denotes a value of its sort and a
    /// connective over terms a set of values (that pattern is `{false}`), so such a pattern is
    /// not a predicate (a pattern that is all of its sort or empty), and reading each of its
    /// terms as `t = true` misreads it.
    TermInPredicatePosition {
        connective: Option<&'static str>,
    },
    /// An executable function or anywhere equation whose right-hand side gives no term, only
    /// `\top` or predicates (`#Top`, `#Top` with an `ensures`, `#Ceil(X)`). Such a right-hand
    /// side denotes every value of its sort or none, so the equation states that the application
    /// is every value wherever it is defined, while an application of a function or anywhere
    /// head has at most one value: it holds only in a model whose result sort has at most one
    /// element, or where the application is undefined. Carries the axiom's
    /// name and position ([`RuleAttributes::diagnostic_name`]), the symbol its left-hand side
    /// applies (which names a generated equation, such as a lambda's, that has no position), and
    /// its sentence.
    TopFunctionEquation {
        axiom: String,
        head: String,
        sentence: Box<SentenceKey>,
    },
    /// An executable rewrite rule holding a free set variable (`variable`, as the definition
    /// spells it) that its left-hand-side term does not bind: in its right-hand side (the term,
    /// a disjunct's term or `ensures`, or its predicates), its `ensures`, or only its
    /// `requires`. A left-hand-side set variable is bound by the match to a subterm of the
    /// state, one element; an unbound one is not, and the step would put a fresh free set
    /// variable in the state (`rewrite::apply::mint_unbound_rule_variables` keeps a variable's
    /// kind), which denotes any set of elements while the simplifier and the solver read each
    /// term as denoting at most one. Carries the axiom's name and position
    /// ([`RuleAttributes::diagnostic_name`]) and its sentence.
    UnboundSetVariable {
        variable: String,
        axiom: String,
        sentence: Box<SentenceKey>,
    },
}

/// What is wrong with a pattern the backend reads as a constrained term (a rule's side, a
/// claim's side, an execution or search state, a search pattern), in terms of what it states.
impl std::fmt::Display for RulePatternError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MissingTerm => formatter
                .write_str("the pattern states no term, only predicates, where a term is needed"),
            Self::TermDisjunction => formatter.write_str(
                "a term of the pattern is a disjunction (\\or) of terms where one term is needed",
            ),
            Self::UnsupportedPredicate(connective) => write!(
                formatter,
                "a predicate of the pattern uses \\{connective}, which the backend does not read \
                 as a predicate"
            ),
            Self::BinderSortMismatch(variable) => write!(
                formatter,
                "the argument binder variable {variable} has another sort than a term it binds"
            ),
            Self::NegatedConfiguration { axiom, sentence } => write!(
                formatter,
                "the left-hand side of the rewrite {} negates (\\not) a pattern with a term in a \
                 predicate position, which states that the subject is outside a set of \
                 configurations, and no rule condition states that",
                located_axiom(axiom.as_deref(), sentence)
            ),
            Self::TermConnectiveInConjunction {
                connective,
                axiom,
                sentence,
            } => {
                match sentence {
                    Some(sentence) => write!(
                        formatter,
                        "the axiom {} ",
                        located_axiom(axiom.as_deref(), sentence)
                    )?,
                    None => formatter.write_str("the pattern ")?,
                }
                write!(
                    formatter,
                    "conjoins to a term a \\{connective} with a term in a predicate position, \
                     which over terms denotes a set of values of their sort, not a condition, \
                     and the backend reads no predicate from it"
                )
            }
            Self::NonBoolTermAsPredicate {
                sort,
                axiom,
                sentence,
            } => {
                write!(
                    formatter,
                    "a term of sort {sort} is read as a predicate, which states that the term is \
                     true and has a meaning only for a term of sort SortBool{{}}"
                )?;
                match sentence {
                    Some(sentence) => write!(
                        formatter,
                        ", in the axiom {}",
                        located_axiom(axiom.as_deref(), sentence)
                    ),
                    None => Ok(()),
                }
            }
            Self::UnhookedBoolTermWithoutTrue { axiom, sentence } => {
                write!(
                    formatter,
                    "a term of sort SortBool{{}} is read as a predicate, which compares the term \
                     with the value true; SortBool{{}} has no domain values (no hook BOOL.Bool \
                     and no hasDomainValues attribute), so there is no value true to compare \
                     the term with"
                )?;
                match sentence {
                    Some(sentence) => write!(
                        formatter,
                        ", in the axiom {}",
                        located_axiom(axiom.as_deref(), sentence)
                    ),
                    None => Ok(()),
                }
            }
            Self::TermInPredicatePosition {
                connective: Some(connective),
            } => write!(
                formatter,
                "the pattern states no term and is a \\{connective} with a term in a predicate \
                 position, which over terms denotes a set of values of their sort, not a \
                 predicate, and the backend reads no predicate from it"
            ),
            Self::TermInPredicatePosition { connective: None } => formatter.write_str(
                "the pattern is a term where a predicate is read; a term denotes a value of its \
                 sort, not a predicate, and the backend reads no predicate from it",
            ),
            Self::TopFunctionEquation { axiom, head, .. } => write!(
                formatter,
                "the function equation {axiom} of {head} gives no term as its right-hand side, \
                 only \\top or predicates, which denote every value of its sort or none, while \
                 a function or anywhere application has at most one value; write it as a \
                 `simplification` lemma or give the value"
            ),
            Self::UnboundSetVariable {
                variable, axiom, ..
            } => write!(
                formatter,
                "the rewrite rule {axiom} holds the set variable `{variable}`, which its \
                 left-hand side does not bind; a step would put it in the state free, where it \
                 may denote several elements or none, while the backend reads each term as \
                 denoting at most one element; use an element variable"
            ),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ConstraintKind {
    Concrete,
    Symbolic,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Concreteness {
    Unconstrained,
    All(ConstraintKind),
    /// Constraints keyed by the variable's name without its provenance marker and its full sort.
    Some(BTreeMap<(Name, Sort), ConstraintKind>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RuleAttributes {
    pub priority: u64,
    pub label: Option<String>,
    pub unique_id: String,
    pub simplification: bool,
    /// The author's claim, as written: the axiom is declared `preserves-definedness`, which
    /// states that its right-hand side is defined wherever its left-hand side and `requires` are.
    /// Never changed after parsing; what the load showed is
    /// [`ComputedRuleAttributes::definedness_discharged`].
    pub preserves_definedness: bool,
    pub concreteness: Concreteness,
    pub smt_lemma: bool,
    pub executable: bool,
    /// Every written axiom sentence this rule was internalized from, in declaration order.
    ///
    /// Parsing one sentence yields one origin. Internalization collapses axioms that are equal
    /// up to their origins and a renaming of variables into one rule
    /// (`collapse_equal_axioms`); the collapsed rule lists each collapsed sentence once, the
    /// first being the representative whose variable names the rule keeps. The list is never
    /// empty, and no other field of these attributes is provenance.
    pub origins: Vec<RuleOrigin>,
    /// The `(greater, lesser)` symbols of the axiom's `symbol-overload` attribute: the axiom
    /// equates an application of the greater symbol with the injected application of the
    /// lesser one. An axiom with this attribute is made by the compiler from the overload
    /// relation, so the pair is what names it.
    pub overload: Option<(Name, Name)>,
    /// The numbers the axiom's marks state, read as K's text reads them; [`Self::priority`] is
    /// the backend's rank, the least of them.
    pub numbers: RuleNumbers,
    /// The readings of KCore's open parameters the axiom rests on, as its
    /// [`KoreAttribute::AxiomReadings`] lists them, in its order: points of the K text its KORE
    /// no longer shows, which the frontend met in writing it (a `#token` of a hookless sort
    /// beyond its token productions, `hookless-token-beyond-regex`). The axiom states what the
    /// K text states under them only, so every step or equation application by it rests on
    /// them, and on nothing else of the axiom's: where the reading gives the axiom no
    /// instance, it applies nowhere, which a refuted match or `requires` already holds. A
    /// default-mode run takes each where the axiom applies and records it, a strict run stops
    /// there naming the first, and work no run answers with withholds the application
    /// ([`Self::readings_answer`]). Empty for an axiom without the attribute.
    pub frontend_readings: Vec<crate::open_point::ParameterReading>,
}

/// The number `owise{}()` states (kk:t02-step-successors [ruling.kore] (1); user_manual.md
/// 1739-1741).
pub const OWISE_NUMBER: u64 = OWISE_RULE_PRIORITY;

/// The number of an axiom no mark gives one (kk:t02-step-successors [ruling.kore] (1)).
pub const UNSTATED_NUMBER: u64 = DEFAULT_RULE_PRIORITY;

/// The numbers an axiom's marks state, as K's text reads them (kk:t02-step-successors
/// [ruling.kore] (1)): each `priority` attribute's decimal numeral of digits only, compared as
/// numbers, [`OWISE_NUMBER`] for `owise{}()`, and [`UNSTATED_NUMBER`] where no mark states one.
///
/// A rule has one number. Marks that state several leave it open which one it has
/// ([`SeveralNumbers`]); a run answers that point only where the order of the rewrite axioms at
/// its sort differs between them (`definition::PriorityOrder`), and elsewhere every candidate
/// gives the one order.
#[derive(Clone, Default, Eq, PartialEq)]
pub struct RuleNumbers {
    /// The numbers the `priority` attributes state, each once.
    pub stated: BTreeSet<u64>,
    /// Whether `owise{}()` is among the marks.
    pub owise: bool,
    /// Whether some number of [`Self::stated`] is read by the registry row
    /// priority-not-a-numeral's pick `as-integer`: its `priority` attribute is a sign and digits
    /// naming a non-negative integer (`crate::open_point::priority_numeral_digits`). Under the
    /// row's other pick, `unstated`, the number is any natural, so the axiom's order against
    /// every other axiom of its group rests on the pick (`crate::rule_order`).
    pub as_integer: bool,
}

/// The form of marks that state more than one number.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum SeveralNumbers {
    /// Two or more `priority` attributes stating different numbers, owise's 200 a candidate
    /// beside them where `owise{}()` is written too (kk:t410-two-priority-attributes; its
    /// ruling's form and kk:t424-rewrite-owise-beside-another-priority (6)).
    TwoNumbers,
    /// `owise{}()` beside `priority` attributes stating one number other than 200
    /// (kk:t424-rewrite-owise-beside-another-priority).
    OwiseBeside,
}

/// On one line, also under `{:#?}`, so that a rendering of a rule lists its numbers in one line.
impl std::fmt::Debug for RuleNumbers {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "RuleNumbers {{ stated: {:?}, owise: {}",
            self.stated, self.owise
        )?;
        // Listed only where set, so that the renderings of the axioms no sign reaches stay as
        // they were.
        if self.as_integer {
            formatter.write_str(", as_integer: true")?;
        }
        formatter.write_str(" }")
    }
}

impl RuleNumbers {
    /// Every number the axiom may have: one where the marks state one.
    pub fn candidates(&self) -> BTreeSet<u64> {
        let mut candidates = self.stated.clone();
        if self.owise {
            candidates.insert(OWISE_NUMBER);
        }
        if candidates.is_empty() {
            candidates.insert(UNSTATED_NUMBER);
        }
        candidates
    }

    /// The form of the marks, where they state more than one number. Marks that state one number
    /// twice (`"40"` and `"040"`, or `owise{}()` with `"200"`) are of no form.
    pub fn several(&self) -> Option<SeveralNumbers> {
        if self.stated.len() >= 2 {
            Some(SeveralNumbers::TwoNumbers)
        } else if self.owise && self.stated.len() == 1 && !self.stated.contains(&OWISE_NUMBER) {
            Some(SeveralNumbers::OwiseBeside)
        } else {
            None
        }
    }
}

/// One axiom sentence: its KORE `Source` and `Location` attributes, each absent when the
/// sentence does not carry it, and its place in the definition.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RuleOrigin {
    pub source: Option<String>,
    pub location: Option<String>,
    /// The declaring module and the sentence's zero-based position in that module's sentence
    /// list (sorts, symbols and imports counted), recorded when a definition internalizes the
    /// axiom; absent for a sentence read on its own, such as a claim.
    pub sentence: Option<SentenceKey>,
}

impl RuleOrigin {
    /// The written position, `path:line:column`, from the `Source` and `Location` attributes;
    /// `None` when the sentence carries neither.
    pub fn written_position(&self) -> Option<String> {
        let source = self.source.as_deref().map(|source| {
            source
                .strip_prefix("Source(")
                .and_then(|path| path.strip_suffix(')'))
                .unwrap_or(source)
        });
        let location = self.location.as_deref().map(|location| {
            let inner = location
                .strip_prefix("Location(")
                .and_then(|inner| inner.strip_suffix(')'));
            match inner.map(|inner| inner.split(',').take(2).collect::<Vec<_>>()) {
                Some(parts) if parts.len() == 2 => format!("{}:{}", parts[0], parts[1]),
                _ => location.to_owned(),
            }
        });
        match (source, location) {
            (Some(source), Some(location)) => Some(format!("{source}:{location}")),
            (Some(source), None) => Some(source.to_owned()),
            (None, Some(location)) => Some(location),
            (None, None) => None,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ArgumentBinder {
    pub variable: kore::Variable,
    pub pattern: kore::Pattern,
}

/// The first conjunct `X` of a function equation's antecedent written
/// `\and(X, \and(REQ, binders))`: a premise of the equation beside its `requires` REQ, which
/// the equation states its value under like any other conjunct of its antecedent.
///
/// The load reads it one of two ways ([`PremiseReading`]): kept as a conjunct of the
/// equation's `requires`, evaluated at each application like the rest of it, or discharged
/// by the order in which the function's equations are tried, where the load shows that the
/// order decides it (`owise_premise`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EquationPremise {
    /// The sort of the antecedent's `\and` that holds the premise.
    pub sort: kore::Sort,
    /// The premise as written.
    pub pattern: kore::Pattern,
    pub reading: PremiseReading,
}

/// How the load reads an [`EquationPremise`].
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum PremiseReading {
    /// A conjunct of the equation's `requires`, evaluated at each application.
    #[default]
    Evaluated,
    /// The premise states that no executable sibling equation of the function applies
    /// (`owise_premise`): the function's scan tries the equation only where every equation of
    /// an earlier group was decided not to apply, so the premise holds wherever the equation is
    /// tried and is not evaluated. `after_siblings` when a sibling the premise names has a
    /// number no smaller than the equation's own: the equation is then tried after every
    /// sibling group ([`ComputedRuleAttributes::ranked_after_siblings`]).
    Discharged { after_siblings: bool },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClassifiedAxiom {
    Rewrite {
        module: Name,
        sort_parameters: Vec<Name>,
        lhs: kore::Pattern,
        rhs: kore::Pattern,
        existentials: Vec<kore::Variable>,
        attributes: RuleAttributes,
    },
    Function {
        module: Name,
        sort_parameters: Vec<Name>,
        /// The premise written before the `requires`, where the antecedent has one.
        premise: Option<EquationPremise>,
        requires: kore::Pattern,
        binders: Vec<ArgumentBinder>,
        lhs: kore::Pattern,
        rhs: kore::Pattern,
        attributes: RuleAttributes,
    },
    Simplification {
        module: Name,
        sort_parameters: Vec<Name>,
        requires: kore::Pattern,
        lhs: kore::Pattern,
        rhs: kore::Pattern,
        attributes: RuleAttributes,
    },
    Ceil {
        module: Name,
        sort_parameters: Vec<Name>,
        requires: kore::Pattern,
        lhs: kore::Pattern,
        rhs: kore::Pattern,
        attributes: RuleAttributes,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AxiomError {
    MalformedEquation,
    MalformedArgumentBinder,
    /// A sentence no arm of the classification reads ([`TheorySentence`]): valid KORE, refused as
    /// unsupported.
    TheorySentence(TheorySentence),
    /// An equation whose `simplification` attribute stands beside a `priority` or `owise` mark:
    /// several numbers on an equation, which no catalogue entry rules.
    ConflictingPriorities(Vec<&'static str>),
    /// A `simplification` attribute whose string is neither empty nor a decimal numeral of
    /// digits only.
    InvalidPriority(String),
    /// A `priority` attribute that states no decimal numeral of digits only, nor a sign and
    /// digits naming a non-negative integer ([`PriorityForm`]): the form of the registry row
    /// priority-not-a-numeral (kk:t409-priority-not-numeral) where its policy picks `unstated`.
    /// The text is valid KORE; k-rust does not yet compute the steps `unstated` leaves
    /// fixed (ticket krust-priority-unstated-follows) and refuses the axiom at load, naming the
    /// row.
    PriorityNotANumeral(PriorityForm),
    /// A `priority` attribute written as a sign and digits naming a non-negative integer
    /// (`"+5"`, `"-0"`), which priority-not-a-numeral's pick `as-integer` reads
    /// ([`RuleNumbers::as_integer`]), on an axiom whose order no step asks that reading of
    /// ([`AsIntegerUnasked`]). Under the row's other pick, `unstated`, the number is any natural,
    /// so the axiom's order against its group rests on the pick; a step that uses a decided
    /// reading records it (ruling a8), and where no step can, the pick is not taken: the axiom
    /// is refused, naming the row, as an unstated priority is (ticket
    /// krust-priority-as-integer-unasked: steps over such axioms that ask the reading).
    PriorityAsIntegerUnasked(AsIntegerUnasked),
    /// A stated number larger than [`MAX_RULE_PRIORITY`], which the wire does not carry exactly
    /// (ticket krust-priority-numbers); the text is valid KORE.
    UnsupportedPriority(String),
    /// An equation whose marks state several numbers ([`SeveralNumbers`]) where no entry rules
    /// them: two stated numbers, on any equation, and owise beside one other number on a
    /// simplification or ceil equation. On a function equation owise beside one other number is
    /// the parameter equation-owise-beside-priority (kk:t425-eq-owise-beside-another-priority),
    /// which the function's scan reads (`simplify::scan`), so it loads.
    EquationSeveralNumbers(Vec<u64>),
    InvalidConcreteness(String),
    ConcretenessOverlap(String),
    MalformedAttribute(String),
    /// A next axiom `\implies{S}(φ, \next{S}(ψ))` ([`next_axiom_sides`]) that the load does not
    /// show the rest of the theory to entail, for the reason given. It is valid KORE and no rule
    /// (kk:t421-next-control [ruling] (2)): a constraint on the models, which may leave the
    /// theory fewer models than its other sentences, or none, so k-rust refuses it.
    NextNotEntailed(NextNotEntailed),
}

/// Why the load does not show a next axiom entailed by the rest of the theory
/// ([`AxiomError::NextNotEntailed`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NextNotEntailed {
    /// No rewrite axiom of the text has the axiom's two sides.
    NoRewriteAxiom,
    /// Another rewrite axiom of the same sort may have a smaller number than the one of the
    /// axiom's sides, so the priority restriction may cut that one's left side.
    Competitor,
    /// The rewrite axiom of the axiom's sides is not executable, or carries a `concrete` or
    /// `symbolic` constraint, so the load does not take every instance of its left side.
    Restricted,
    /// The load does not show the rewrite axiom's right side, with its ensures, defined wherever
    /// its left side holds, so the result restriction may cut its left side.
    RightSideNotShownDefined,
}

/// An axiom that is no rewrite, no equation under an implication, no sentence read as a fact of
/// the theory (`stated_facts_of`), and no sentence its attributes give a role: `\exists Y. z \in
/// Q(..)`, a bare `\equals` with no attributes, an `\or` without `constructor{}()` that is no
/// no-junk listing ([`no_junk_listing`]), a `\not` without `constructor{}()`, an
/// implication whose conclusion is no equation. The load reads it only after validity, so its
/// text is valid KORE (`BackendDefinition::internalize`), and the axiom is a sentence of the
/// theory like any other: it holds in every model and may leave the theory fewer models than its
/// other sentences, or none. The load neither runs it nor reads it as a constraint, so a run
/// beside it would presume a model the sentence may deny; k-rust refuses the axiom as unsupported,
/// naming it (ticket krust-theory-sentence-unread), never as an invalid text.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TheorySentence {
    /// The sentence's form, by its head connective, as the message words it.
    pub form: &'static str,
    /// The sentence's module and index, once the load supplies them
    /// ([`AxiomError::at_sentence`]).
    pub sentence: Option<SentenceKey>,
}

impl TheorySentence {
    fn of(pattern: &kore::Pattern) -> Self {
        let form = match pattern {
            kore::Pattern::Implies { .. } => "an \\implies whose conclusion it does not read",
            kore::Pattern::Exists { .. } => "an \\exists",
            kore::Pattern::Forall { .. } => "a \\forall",
            kore::Pattern::Equals { .. } => "an \\equals",
            kore::Pattern::In { .. } => "an \\in",
            kore::Pattern::Ceil { .. } => "a \\ceil",
            kore::Pattern::Floor { .. } => "a \\floor",
            kore::Pattern::Or { .. } => "an \\or",
            kore::Pattern::Not { .. } => "a \\not",
            kore::Pattern::And { .. } => "an \\and",
            kore::Pattern::Iff { .. } => "an \\iff",
            kore::Pattern::Next { .. } => "a \\next",
            kore::Pattern::Mu { .. } => "a \\mu",
            kore::Pattern::Nu { .. } => "a \\nu",
            kore::Pattern::Top { .. } => "a \\top",
            kore::Pattern::Bottom { .. } => "a \\bottom",
            kore::Pattern::Rewrites { .. } => "a \\rewrites",
            kore::Pattern::Application { .. } | kore::Pattern::AssociativeApplication { .. } => {
                "an application"
            }
            kore::Pattern::Variable(_) => "a variable",
            kore::Pattern::DomainValue { .. } => "a domain value",
            kore::Pattern::String(_) => "a string literal",
        };
        Self {
            form,
            sentence: None,
        }
    }
}

impl AxiomError {
    /// The refusal of the axiom `pattern` as a theory sentence no arm reads ([`TheorySentence`]).
    fn theory_sentence(pattern: &kore::Pattern) -> Self {
        Self::TheorySentence(TheorySentence::of(pattern))
    }

    /// This error, naming the axiom's `sentence` where its message locates the axiom.
    #[must_use]
    pub fn at_sentence(self, sentence: &SentenceKey) -> Self {
        match self {
            Self::TheorySentence(unread) => Self::TheorySentence(TheorySentence {
                sentence: Some(sentence.clone()),
                ..unread
            }),
            other => other,
        }
    }

    /// Whether the axiom is valid KORE that the backend does not run (its message says
    /// `unsupported:` and names a ticket), not a text the backend cannot read.
    #[must_use]
    pub fn is_unsupported(&self) -> bool {
        matches!(
            self,
            Self::TheorySentence(_)
                | Self::ConflictingPriorities(_)
                | Self::UnsupportedPriority(_)
                | Self::PriorityNotANumeral(_)
                | Self::PriorityAsIntegerUnasked(_)
                | Self::EquationSeveralNumbers(_)
                | Self::NextNotEntailed(_)
        )
    }
}

impl From<MalformedAttribute> for AxiomError {
    /// The payload is the attribute's KORE name, as the backend has always reported it.
    fn from(malformed: MalformedAttribute) -> Self {
        Self::MalformedAttribute(malformed.attribute.as_str().into())
    }
}

/// What is wrong with an axiom the backend cannot read, as the author of its KORE would fix it.
impl std::fmt::Display for AxiomError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MalformedEquation => {
                formatter.write_str("the equation does not have a shape the backend reads")
            }
            Self::MalformedArgumentBinder => formatter.write_str(
                "the equation's argument condition is not \\top or \\in memberships of \
                 variables joined by \\and",
            ),
            // Every form no arm of the classification reads: an implication whose conclusion is
            // no equation, and as well a bare `\equals`, `\or` or other pattern whose attributes
            // give it no role the backend reads (kk:t413-inj-no-subsort-pair's two axioms).
            Self::TheorySentence(TheorySentence { form, sentence }) => {
                formatter.write_str("unsupported: the axiom")?;
                if let Some((module, index)) = sentence {
                    write!(formatter, " at sentence {index} of module {module}")?;
                }
                write!(
                    formatter,
                    ", {form}, is a sentence of the theory that k-rust neither runs (it is no \
                     rewrite, no equation under an implication, and no sentence its attributes \
                     give a role) nor reads as a constraint, so it does not show the theory has a \
                     model beside it and refuses the axiom (ticket krust-theory-sentence-unread); \
                     the text is valid KORE"
                )
            }
            Self::ConflictingPriorities(attributes) => write!(
                formatter,
                "unsupported: the attributes {} each state an equation's number, and no catalogue \
                 entry rules an equation of several numbers (ticket equation-several-priorities); \
                 the text is valid KORE",
                attributes.join(", ")
            ),
            Self::InvalidPriority(value) => write!(
                formatter,
                "the simplification priority '{value}' is no decimal numeral of digits only"
            ),
            Self::PriorityNotANumeral(form) => write!(
                formatter,
                "unsupported: {form}, which states no decimal numeral of digits only nor a sign \
                 and digits naming a non-negative integer, so the axiom's number is the \
                 registry row {}'s unstated pick, whose steps k-rust does not compute \
                 (ticket krust-priority-unstated-follows), and it refuses the axiom; the text is \
                 valid KORE",
                crate::registry_rows::PRIORITY_NOT_A_NUMERAL
            ),
            Self::PriorityAsIntegerUnasked(place) => write!(
                formatter,
                "unsupported: a priority written as a sign and digits naming a non-negative \
                 integer on {place}, whose number the registry row {}'s pick as-integer reads; \
                 no step over such an axiom records that pick, so k-rust does not take it and \
                 refuses the axiom (ticket krust-priority-as-integer-unasked); write the digits \
                 alone; the text is valid KORE",
                crate::registry_rows::PRIORITY_NOT_A_NUMERAL
            ),
            Self::UnsupportedPriority(value) => write!(
                formatter,
                "unsupported: the priority '{value}' exceeds {MAX_RULE_PRIORITY}, the largest \
                 number the wire carries exactly (ticket krust-priority-numbers); the text is \
                 valid KORE"
            ),
            Self::EquationSeveralNumbers(numbers) => {
                let stated = numbers
                    .iter()
                    .map(u64::to_string)
                    .collect::<Vec<_>>()
                    .join(", ");
                write!(
                    formatter,
                    "unsupported: the marks of an equation state the numbers {stated}, and no \
                     catalogue entry rules such an equation (owise beside one other number is \
                     ruled on a function equation alone; ticket equation-several-priorities); \
                     the text is valid KORE"
                )
            }
            Self::InvalidConcreteness(text) => write!(
                formatter,
                "the concreteness constraint '{text}' is not a variable name and sort written \
                 name:sort"
            ),
            Self::ConcretenessOverlap(overlap) => write!(
                formatter,
                "the concrete and symbolic attributes overlap ({overlap})"
            ),
            Self::MalformedAttribute(attribute) => {
                write!(formatter, "malformed attribute: {attribute}")
            }
            Self::NextNotEntailed(why) => {
                let why = match why {
                    NextNotEntailed::NoRewriteAxiom => "no rewrite axiom of the text has its sides",
                    NextNotEntailed::Competitor => {
                        "a rewrite axiom of its sort may have a smaller number than the rewrite \
                         axiom of its sides"
                    }
                    NextNotEntailed::Restricted => {
                        "the rewrite axiom of its sides is not executable or carries a concrete \
                         or symbolic constraint"
                    }
                    NextNotEntailed::RightSideNotShownDefined => {
                        "the load does not show the right side of the rewrite axiom of its sides \
                         defined wherever its left side holds"
                    }
                };
                write!(
                    formatter,
                    "unsupported: the axiom \\implies(φ, \\next(ψ)) is no rule but a constraint on \
                     the models (kk:t421-next-control); k-rust reads it only where the rewrite \
                     axiom φ => ψ, by which every element of φ steps, states it too, and here \
                     {why}, so the theory may have fewer models than without it, or none; the \
                     text is valid KORE"
                )
            }
        }
    }
}

/// Records the application roots of equations whose algebraic tags deny structural freeness.
/// Both loading and classification use this predicate so dropping an equation preserves its facts.
pub(crate) fn algebraic_axiom_roots(
    pattern: &kore::Pattern,
    attributes: &kore::Attributes,
) -> Option<Result<(AlgebraicAxioms, Vec<Name>), AxiomError>> {
    let kore::Pattern::Equals { left, right, .. } = pattern else {
        return None;
    };
    // Overload equations are executable, even when they carry an algebraic tag. Preserve
    // their classification priority and record facts only for equations we actually drop.
    if attributes.has(KoreAttribute::SymbolOverload) || attributes.has(KoreAttribute::Overload) {
        return None;
    }
    let mut facts = AlgebraicAxioms::default();
    for (attribute, fact) in [
        (KoreAttribute::Assoc, AlgebraicAxioms::assoc()),
        (KoreAttribute::Comm, AlgebraicAxioms::comm()),
        (KoreAttribute::Idem, AlgebraicAxioms::idem()),
        (KoreAttribute::Unit, AlgebraicAxioms::unit()),
    ] {
        if attributes.has(attribute) {
            facts = facts.union(fact);
        }
    }
    if facts.is_empty() {
        return None;
    }
    let roots = [left.as_ref(), right.as_ref()]
        .into_iter()
        .filter_map(|side| match side {
            kore::Pattern::Application { symbol, .. } => Some(Name::from(symbol.name.as_str())),
            _ => None,
        })
        .collect::<Vec<_>>();
    Some(if roots.is_empty() {
        Err(AxiomError::MalformedEquation)
    } else {
        Ok((facts, roots))
    })
}

/// ```toml algorithm-site
/// id = "backend.definition.internalize"
/// role = "part"
/// sites = ["classify_axiom"]
/// ```
pub fn classify_axiom(
    module: Name,
    sort_parameters: Vec<Name>,
    pattern: &kore::Pattern,
    syntax_attributes: &kore::Attributes,
) -> Result<Option<ClassifiedAxiom>, AxiomError> {
    let attributes = RuleAttributes::parse(syntax_attributes)?;
    if let Some(facts) = algebraic_axiom_roots(pattern, syntax_attributes) {
        return facts.map(|_| None);
    }
    // Marks that state several numbers are ruled for rewrite axioms (`RuleNumbers`). On an
    // equation, owise beside one other number is the registry row equation-owise-beside-priority
    // (kk:t425-eq-owise-beside-another-priority), ruled for function equations: such an equation
    // ranks at the least of the two (its `priority`), and where that order bears the function's
    // scan takes the row's pick or stops (`simplify::scan`). No entry rules an equation of two
    // stated numbers, nor owise beside a number on an equation of another kind.
    let several = attributes.numbers.several();
    let refused = || {
        AxiomError::EquationSeveralNumbers(attributes.numbers.candidates().into_iter().collect())
    };
    if !matches!(pattern, kore::Pattern::Rewrites { .. })
        && several == Some(SeveralNumbers::TwoNumbers)
    {
        return Err(refused());
    }
    let classified = classify_axiom_of(
        module,
        sort_parameters,
        pattern,
        syntax_attributes,
        attributes.clone(),
    )?;
    if several == Some(SeveralNumbers::OwiseBeside)
        && matches!(
            classified,
            Some(ClassifiedAxiom::Simplification { .. } | ClassifiedAxiom::Ceil { .. })
        )
    {
        return Err(refused());
    }
    // A number `as-integer` read is the pick's only where a step that orders the axiom records
    // it (`rule_order`); no step over these axioms does, so the pick is not taken there.
    if attributes.numbers.as_integer {
        let unasked = match &classified {
            Some(ClassifiedAxiom::Rewrite {
                sort_parameters, ..
            }) if !sort_parameters.is_empty() => Some(AsIntegerUnasked::SortParameterizedRewrite),
            Some(ClassifiedAxiom::Ceil { .. }) => Some(AsIntegerUnasked::Ceil),
            _ => None,
        };
        if let Some(unasked) = unasked {
            return Err(AxiomError::PriorityAsIntegerUnasked(unasked));
        }
    }
    Ok(classified)
}

/// The two sides of a next axiom, `\implies{S}(φ, \next{S}(ψ))`, as the rewrite axiom
/// `\rewrites{S}(φ, ψ)` classifies them (its left side wrapped as a bare one is, its right
/// side's `\exists` binders taken as existentials), or `None` for any other axiom.
///
/// Such an axiom holds in a model exactly where every element of φ has a successor in ψ
/// (introduction-to-matching-logic.tex:1965-1970), what φ => ψ states; but it is no rewrite
/// axiom, so it is no rule of the step and no competitor in a guard (kk:t421-next-control
/// [ruling] (2); kk:t02-step-successors [ruling.kore] (2)). The load reads it only as a sentence
/// the rest of the theory entails (`BackendDefinition::check_next_axioms`), and refuses it
/// otherwise. An axiom carrying `simplification{}()` is a claim, no sentence of the theory
/// (kk:t217-simp-ens), and is not one.
pub(crate) fn next_axiom_sides(
    module: Name,
    sort_parameters: Vec<Name>,
    pattern: &kore::Pattern,
    syntax_attributes: &kore::Attributes,
) -> Option<Result<ClassifiedAxiom, AxiomError>> {
    let kore::Pattern::Implies { sort, left, right } = pattern else {
        return None;
    };
    let kore::Pattern::Next { argument, .. } = right.as_ref() else {
        return None;
    };
    if syntax_attributes.has(KoreAttribute::Simplification) {
        return None;
    }
    let sides = kore::Pattern::Rewrites {
        sort: sort.clone(),
        left: left.clone(),
        right: argument.clone(),
    };
    Some(
        RuleAttributes::parse(syntax_attributes).and_then(|attributes| {
            classify_axiom_of(
                module,
                sort_parameters,
                &sides,
                syntax_attributes,
                attributes,
            )?
            .ok_or_else(|| AxiomError::theory_sentence(pattern))
        }),
    )
}

/// Whether two classified rewrite axioms have one sort parameter list and the same two sides,
/// existentials included, under one renaming of their variables ([`collapse_equal_axioms`]'s
/// comparison of the patterns, without the attributes): every element of the one's left side
/// has a successor in its right side exactly where the other's has.
pub(crate) fn same_rewrite_sides(left: &ClassifiedAxiom, right: &ClassifiedAxiom) -> bool {
    let (
        ClassifiedAxiom::Rewrite {
            sort_parameters: left_parameters,
            lhs: left_lhs,
            rhs: left_rhs,
            existentials: left_existentials,
            ..
        },
        ClassifiedAxiom::Rewrite {
            sort_parameters: right_parameters,
            lhs: right_lhs,
            rhs: right_rhs,
            existentials: right_existentials,
            ..
        },
    ) = (left, right)
    else {
        return false;
    };
    let mut renaming = VariableRenaming::default();
    left_parameters == right_parameters
        && left_existentials.len() == right_existentials.len()
        && left_existentials
            .iter()
            .zip(right_existentials)
            .all(|(left, right)| renaming.variable(left, right))
        && renaming.pattern(left_lhs, right_lhs)
        && renaming.pattern(left_rhs, right_rhs)
}

/// [`classify_axiom`] past its check of the marks' numbers, with the axiom's parsed
/// `attributes`.
fn classify_axiom_of(
    module: Name,
    sort_parameters: Vec<Name>,
    pattern: &kore::Pattern,
    syntax_attributes: &kore::Attributes,
    attributes: RuleAttributes,
) -> Result<Option<ClassifiedAxiom>, AxiomError> {
    match pattern {
        kore::Pattern::Rewrites { sort, left, right } => {
            let lhs = match left.as_ref() {
                kore::Pattern::And { .. } => (**left).clone(),
                // A bare left side `L`, of any shape, is the left side `\and{S}(L, \top{S}())`.
                // The two are one pattern: `\and` denotes the intersection of what its operands
                // denote (introduction-to-matching-logic.tex:732-736, kk:t234-lhs-and-pred
                // reason (1)) and `\top{S}` denotes the whole carrier of `S` (:679, :737-741,
                // kk:t124-rule-lhs-top reason (2)), so `L` and `\and{S}(L, \top{S}())` denote
                // the same set at every valuation, whatever `L` is; K's `#And` declares `#Top`
                // its unit (kast.md:148, quoted by t234). A rewrite axiom states that every
                // element its left side denotes at a valuation has a successor in its right side
                // (kk:t02-step-successors reason (4); introduction-to-matching-logic.tex
                // :1965-1970), so it reads its left side only through what it denotes: the two
                // spellings are one axiom, and must share one outcome. The wrapped pattern is
                // built here, at the rewrite's own sort `S`, so every later step reads the rule
                // exactly as it reads the spelling with the conjunct `\top` written
                // ([`ConditionSlot`]): a left side the backend reads (a term) runs as its
                // wrapped spelling runs, and one it does not read (a predicate, `\top`, `\or`, a
                // binder, ...) is refused where and as its wrapped spelling is. Aliases are
                // unfolded before an axiom is classified, so an application here is of a symbol.
                bare => kore::Pattern::And {
                    sort: sort.clone(),
                    arguments: vec![bare.clone(), kore::Pattern::Top { sort: sort.clone() }],
                },
            };
            let (rhs, existentials) = extract_existentials((**right).clone());
            Ok(Some(ClassifiedAxiom::Rewrite {
                module,
                sort_parameters,
                lhs,
                rhs,
                existentials,
                attributes,
            }))
        }
        kore::Pattern::Implies { left, right, .. } => {
            let kore::Pattern::Equals {
                left: equation_left,
                right: equation_right,
                ..
            } = right.as_ref()
            else {
                return if constructor_axiom_set_aside(pattern, syntax_attributes) {
                    Ok(None)
                } else {
                    Err(AxiomError::theory_sentence(pattern))
                };
            };
            if let kore::Pattern::Ceil { argument, .. } = equation_left.as_ref() {
                return Ok(Some(ClassifiedAxiom::Ceil {
                    module,
                    sort_parameters,
                    requires: (**left).clone(),
                    lhs: (**argument).clone(),
                    rhs: (**equation_right).clone(),
                    attributes,
                }));
            }
            if !matches!(equation_right.as_ref(), kore::Pattern::And { .. }) {
                return Err(AxiomError::MalformedEquation);
            }
            if attributes.simplification {
                return Ok(Some(ClassifiedAxiom::Simplification {
                    module,
                    sort_parameters,
                    requires: (**left).clone(),
                    lhs: (**equation_left).clone(),
                    rhs: (**equation_right).clone(),
                    attributes,
                }));
            }
            let kore::Pattern::Application { arguments, .. } = equation_left.as_ref() else {
                return Err(AxiomError::MalformedEquation);
            };
            if !arguments
                .iter()
                .all(|argument| matches!(argument, kore::Pattern::Variable(_)))
            {
                return Err(AxiomError::MalformedEquation);
            }
            let (premise, requires, binders) = function_conditions(left, arguments.is_empty())?;
            Ok(Some(ClassifiedAxiom::Function {
                module,
                sort_parameters,
                premise,
                requires,
                binders,
                lhs: (**equation_left).clone(),
                rhs: (**equation_right).clone(),
                attributes,
            }))
        }
        kore::Pattern::Exists { variable, body, .. }
            if matches!(body.as_ref(), kore::Pattern::Equals { left, .. }
                if matches!(left.as_ref(), kore::Pattern::Variable(found) if found == variable.as_ref()))
                && (syntax_attributes.has(KoreAttribute::Functional)
                    || syntax_attributes.has(KoreAttribute::Total)) =>
        {
            Ok(None)
        }
        kore::Pattern::Exists { .. } if syntax_attributes.has(KoreAttribute::Subsort) => Ok(None),
        kore::Pattern::Or { .. } | kore::Pattern::Bottom { .. } | kore::Pattern::Not { .. }
            if constructor_axiom_set_aside(pattern, syntax_attributes) =>
        {
            Ok(None)
        }
        kore::Pattern::Equals {
            result_sort,
            left,
            right,
            ..
        } if syntax_attributes.has(KoreAttribute::SymbolOverload)
            || syntax_attributes.has(KoreAttribute::Overload) =>
        {
            if !matches!(left.as_ref(), kore::Pattern::Application { .. }) {
                return Err(AxiomError::MalformedEquation);
            }
            Ok(Some(ClassifiedAxiom::Function {
                module,
                sort_parameters,
                premise: None,
                requires: kore::Pattern::Top {
                    sort: result_sort.clone(),
                },
                binders: Vec::new(),
                lhs: (**left).clone(),
                rhs: (**right).clone(),
                attributes,
            }))
        }
        kore::Pattern::Equals { left, right, .. }
            if syntax_attributes.has(KoreAttribute::Simplification)
                && is_injection(left)
                && is_injection(right) =>
        {
            Ok(None)
        }
        _ => Err(AxiomError::theory_sentence(pattern)),
    }
}

impl ClassifiedAxiom {
    pub fn attributes(&self) -> &RuleAttributes {
        match self {
            Self::Rewrite { attributes, .. }
            | Self::Function { attributes, .. }
            | Self::Simplification { attributes, .. }
            | Self::Ceil { attributes, .. } => attributes,
        }
    }

    fn attributes_mut(&mut self) -> &mut RuleAttributes {
        match self {
            Self::Rewrite { attributes, .. }
            | Self::Function { attributes, .. }
            | Self::Simplification { attributes, .. }
            | Self::Ceil { attributes, .. } => attributes,
        }
    }
}

/// Identity of one KORE axiom sentence: the module that declares it and its index among that
/// module's sentences. A sentence reached through two import paths has one key.
pub type SentenceKey = (Name, usize);

/// ```toml algorithm-site
/// id = "backend.definition.internalize"
/// role = "part"
/// sites = ["collapse_equal_axioms"]
/// ```
///
/// Collapses classified axioms that denote one rule into one axiom that lists every origin.
///
/// Two axioms denote one rule when they are equal after erasing their origins and renaming
/// variables: the same variant with the same sort parameters, every other attribute equal
/// (priority, label, `UNIQUE_ID`, simplification, preserves-definedness, concreteness,
/// smt-lemma, executability), and patterns that coincide under one bijection between variable
/// names applied to the whole axiom at once. The one bijection covers the left-hand side, the
/// right-hand side with its ensures, the requires, function argument binders, existentials and
/// the variables that `concrete`/`symbolic` name, so a variable shared between the left-hand
/// side and a side condition or a concreteness constraint is renamed identically in each, and
/// binders keep the variables they capture because the renaming is injective. A `concrete` or
/// `symbolic` entry that names no variable of the patterns constrains nothing and is dropped
/// before the comparison (`VariableRenaming::concreteness`). Sorts, sort
/// parameters, symbols and domain values are compared literally. Under such a renaming the
/// two axioms have the same instances: the same matches, substitutions, side conditions,
/// results and applicability constraints, so no execution fact tells an application of one
/// from an application of the other, and storing both only makes one rule apply twice. The
/// declaring module is not compared because it locates the sentence and does not affect its
/// instances.
///
/// Each axiom's origin records its sentence key first, so a collapsed rule's origins locate
/// every sentence it stands for. The first axiom of a class in declaration order is kept with
/// its variable names and sentence key for load diagnostics, and the origins of the others are appended to its origin list in
/// declaration order. The loader reads each module once (`visit_module`) and each of its
/// sentences once (`rule_sentence_indices`), so no two items share a sentence key and appending
/// never lists a sentence twice (`import_paths.rs` holds that a module reached by two import
/// paths loads to the same classified axioms, origins included, as one reached by one path).
/// Axioms that share a `UNIQUE_ID` but differ in anything compared above stay separate rules.
/// Each axiom is hashed once by its `UNIQUE_ID` and a shape that ignores variable names
/// (`axiom_shape`), and comparisons, each one traversal of the smaller axiom, run only between
/// axioms with one hash key, so a definition without `UNIQUE_ID`s does not compare every pair
/// of its axioms.
pub(crate) fn collapse_equal_axioms(
    axioms: impl IntoIterator<Item = (ClassifiedAxiom, SentenceKey)>,
) -> Vec<(ClassifiedAxiom, SentenceKey)> {
    let mut collapsed = Vec::<ClassifiedAxiom>::new();
    let mut sentences = Vec::<SentenceKey>::new();
    let mut classes = BTreeMap::<(String, u64), Vec<usize>>::new();
    for (mut axiom, sentence) in axioms {
        for origin in &mut axiom.attributes_mut().origins {
            origin.sentence = Some(sentence.clone());
        }
        let candidates = classes
            .entry((axiom.attributes().unique_id.clone(), axiom_shape(&axiom)))
            .or_default();
        match candidates
            .iter()
            .copied()
            .find(|&class| equal_axioms(&collapsed[class], &axiom))
        {
            Some(class) => {
                let origins = std::mem::take(&mut axiom.attributes_mut().origins);
                collapsed[class].attributes_mut().origins.extend(origins);
            }
            None => {
                candidates.push(collapsed.len());
                sentences.push(sentence);
                collapsed.push(axiom);
            }
        }
    }
    collapsed.into_iter().zip(sentences).collect()
}

fn equal_axioms(left: &ClassifiedAxiom, right: &ClassifiedAxiom) -> bool {
    use ClassifiedAxiom::{Ceil, Function, Rewrite, Simplification};
    let mut renaming = VariableRenaming::default();
    let patterns = match (left, right) {
        (
            Rewrite {
                module: _,
                sort_parameters: left_parameters,
                lhs: left_lhs,
                rhs: left_rhs,
                existentials: left_existentials,
                attributes: _,
            },
            Rewrite {
                module: _,
                sort_parameters: right_parameters,
                lhs: right_lhs,
                rhs: right_rhs,
                existentials: right_existentials,
                attributes: _,
            },
        ) => {
            left_parameters == right_parameters
                && left_existentials.len() == right_existentials.len()
                && left_existentials
                    .iter()
                    .zip(right_existentials)
                    .all(|(left, right)| renaming.variable(left, right))
                && renaming.pattern(left_lhs, right_lhs)
                && renaming.pattern(left_rhs, right_rhs)
        }
        (
            Function {
                module: _,
                sort_parameters: left_parameters,
                premise: left_premise,
                requires: left_requires,
                binders: left_binders,
                lhs: left_lhs,
                rhs: left_rhs,
                attributes: _,
            },
            Function {
                module: _,
                sort_parameters: right_parameters,
                premise: right_premise,
                requires: right_requires,
                binders: right_binders,
                lhs: right_lhs,
                rhs: right_rhs,
                attributes: _,
            },
        ) => {
            left_parameters == right_parameters
                && match (left_premise, right_premise) {
                    (None, None) => true,
                    (Some(left), Some(right)) => {
                        left.sort == right.sort
                            && left.reading == right.reading
                            && renaming.pattern(&left.pattern, &right.pattern)
                    }
                    _ => false,
                }
                && left_binders.len() == right_binders.len()
                && left_binders.iter().zip(right_binders).all(|(left, right)| {
                    renaming.variable(&left.variable, &right.variable)
                        && renaming.pattern(&left.pattern, &right.pattern)
                })
                && renaming.pattern(left_requires, right_requires)
                && renaming.pattern(left_lhs, right_lhs)
                && renaming.pattern(left_rhs, right_rhs)
        }
        (
            Simplification {
                module: _,
                sort_parameters: left_parameters,
                requires: left_requires,
                lhs: left_lhs,
                rhs: left_rhs,
                attributes: _,
            },
            Simplification {
                module: _,
                sort_parameters: right_parameters,
                requires: right_requires,
                lhs: right_lhs,
                rhs: right_rhs,
                attributes: _,
            },
        )
        | (
            Ceil {
                module: _,
                sort_parameters: left_parameters,
                requires: left_requires,
                lhs: left_lhs,
                rhs: left_rhs,
                attributes: _,
            },
            Ceil {
                module: _,
                sort_parameters: right_parameters,
                requires: right_requires,
                lhs: right_lhs,
                rhs: right_rhs,
                attributes: _,
            },
        ) => {
            left_parameters == right_parameters
                && renaming.pattern(left_requires, right_requires)
                && renaming.pattern(left_lhs, right_lhs)
                && renaming.pattern(left_rhs, right_rhs)
        }
        _ => false,
    };
    patterns && renaming.attributes(left.attributes(), right.attributes())
}

/// One bijection between the variable names of two axioms, grown while they are compared.
///
/// It is keyed by name alone, and kinds and sorts are compared at every occurrence, so it is a
/// bijection both between names and between `(name, sort)` variables.
#[derive(Default)]
pub(crate) struct VariableRenaming<'a> {
    forward: BTreeMap<&'a str, &'a str>,
    backward: BTreeMap<&'a str, &'a str>,
}

impl<'a> VariableRenaming<'a> {
    pub(crate) fn variable(&mut self, left: &'a kore::Variable, right: &'a kore::Variable) -> bool {
        left.kind == right.kind && left.sort == right.sort && self.name(&left.name, &right.name)
    }

    fn name(&mut self, left: &'a str, right: &'a str) -> bool {
        match (self.forward.get(left), self.backward.get(right)) {
            (None, None) => {
                self.forward.insert(left, right);
                self.backward.insert(right, left);
                true
            }
            (Some(&image), Some(&preimage)) => image == right && preimage == left,
            _ => false,
        }
    }

    pub(crate) fn pattern(&mut self, left: &'a kore::Pattern, right: &'a kore::Pattern) -> bool {
        let mut work = vec![(left, right)];
        // Invariant: every popped pair had equal node scalars under the renaming and equal
        // child counts, and `work` holds the child pairs still to compare; each pair of nodes
        // is pushed once, so the loop ends after at most min(|left|, |right|) pops.
        while let Some((left, right)) = work.pop() {
            if !self.node(left, right) {
                return false;
            }
            let (left, right) = (walk::children(left), walk::children(right));
            if left.len() != right.len() {
                return false;
            }
            work.extend(left.into_iter().zip(right));
        }
        true
    }

    fn node(&mut self, left: &'a kore::Pattern, right: &'a kore::Pattern) -> bool {
        use kore::Pattern as P;
        match (left, right) {
            (P::String(left), P::String(right)) => left == right,
            (P::Variable(left), P::Variable(right)) => self.variable(left, right),
            (P::Application { symbol: left, .. }, P::Application { symbol: right, .. }) => {
                left == right
            }
            (P::Top { sort: left }, P::Top { sort: right })
            | (P::Bottom { sort: left }, P::Bottom { sort: right })
            | (P::And { sort: left, .. }, P::And { sort: right, .. })
            | (P::Or { sort: left, .. }, P::Or { sort: right, .. })
            | (P::Not { sort: left, .. }, P::Not { sort: right, .. })
            | (P::Next { sort: left, .. }, P::Next { sort: right, .. })
            | (P::Implies { sort: left, .. }, P::Implies { sort: right, .. })
            | (P::Iff { sort: left, .. }, P::Iff { sort: right, .. })
            | (P::Rewrites { sort: left, .. }, P::Rewrites { sort: right, .. }) => left == right,
            (
                P::Exists {
                    sort: left_sort,
                    variable: left,
                    ..
                },
                P::Exists {
                    sort: right_sort,
                    variable: right,
                    ..
                },
            )
            | (
                P::Forall {
                    sort: left_sort,
                    variable: left,
                    ..
                },
                P::Forall {
                    sort: right_sort,
                    variable: right,
                    ..
                },
            ) => left_sort == right_sort && self.variable(left, right),
            (
                P::Mu { variable: left, .. },
                P::Mu {
                    variable: right, ..
                },
            )
            | (
                P::Nu { variable: left, .. },
                P::Nu {
                    variable: right, ..
                },
            ) => self.variable(left, right),
            (
                P::Ceil {
                    operand_sort: left_operand,
                    result_sort: left_result,
                    ..
                },
                P::Ceil {
                    operand_sort: right_operand,
                    result_sort: right_result,
                    ..
                },
            )
            | (
                P::Floor {
                    operand_sort: left_operand,
                    result_sort: left_result,
                    ..
                },
                P::Floor {
                    operand_sort: right_operand,
                    result_sort: right_result,
                    ..
                },
            )
            | (
                P::Equals {
                    operand_sort: left_operand,
                    result_sort: left_result,
                    ..
                },
                P::Equals {
                    operand_sort: right_operand,
                    result_sort: right_result,
                    ..
                },
            )
            | (
                P::In {
                    operand_sort: left_operand,
                    result_sort: left_result,
                    ..
                },
                P::In {
                    operand_sort: right_operand,
                    result_sort: right_result,
                    ..
                },
            ) => left_operand == right_operand && left_result == right_result,
            (
                P::DomainValue {
                    sort: left_sort,
                    value: left,
                },
                P::DomainValue {
                    sort: right_sort,
                    value: right,
                },
            ) => left_sort == right_sort && left == right,
            (
                P::AssociativeApplication {
                    associativity: left_associativity,
                    symbol: left,
                    ..
                },
                P::AssociativeApplication {
                    associativity: right_associativity,
                    symbol: right,
                    ..
                },
            ) => left_associativity == right_associativity && left == right,
            _ => false,
        }
    }

    /// Every attribute except the origins, with concreteness constraints read through the
    /// renaming because they name variables.
    fn attributes(&self, left: &RuleAttributes, right: &RuleAttributes) -> bool {
        let RuleAttributes {
            priority,
            label,
            unique_id,
            simplification,
            preserves_definedness,
            concreteness,
            smt_lemma,
            executable,
            origins: _,
            overload,
            numbers,
            frontend_readings,
        } = left;
        *priority == right.priority
            && *numbers == right.numbers
            // What the axiom rests on: two axioms of one pattern that rest on different
            // readings state different things of the K text.
            && *frontend_readings == right.frontend_readings
            && *label == right.label
            && *unique_id == right.unique_id
            && *simplification == right.simplification
            && *preserves_definedness == right.preserves_definedness
            && *smt_lemma == right.smt_lemma
            && *executable == right.executable
            && *overload == right.overload
            && self.concreteness(concreteness, &right.concreteness)
    }

    /// Concreteness constraints compared after dropping the vacuous ones.
    ///
    /// Application reads a `concrete`/`symbolic` entry only for a left-hand-side variable with
    /// the entry's name and sort (`check_concreteness`), and every internalized rule variable is
    /// a variable of the axiom's patterns under a provenance marker. An entry naming no pattern
    /// variable therefore constrains nothing, and a set of such entries is the same as no
    /// constraint. The live entries name pattern variables, which the renaming already relates.
    fn concreteness(&self, left: &Concreteness, right: &Concreteness) -> bool {
        match (left, right) {
            (Concreteness::All(left), Concreteness::All(right)) => left == right,
            (Concreteness::All(_), _) | (_, Concreteness::All(_)) => false,
            (left, right) => {
                let left = live_constraints(left, &self.forward);
                let right = live_constraints(right, &self.backward);
                left.len() == right.len()
                    && left.iter().all(|((name, sort), kind)| {
                        right.get(&(Name::from(self.forward[name.as_ref()]), *sort)) == Some(kind)
                    })
            }
        }
    }
}

/// The entries of `concreteness` that name a variable of the axiom's patterns, whose names are
/// the keys of `pattern_names`.
fn live_constraints<'c>(
    concreteness: &'c Concreteness,
    pattern_names: &BTreeMap<&str, &str>,
) -> BTreeMap<&'c (Name, Sort), &'c ConstraintKind> {
    match concreteness {
        Concreteness::Some(constrained) => constrained
            .iter()
            .filter(|((name, _), _)| pattern_names.contains_key(name.as_ref()))
            .collect(),
        Concreteness::Unconstrained | Concreteness::All(_) => BTreeMap::new(),
    }
}

/// A hash of what [`equal_axioms`] compares literally: the variant, and for every pattern node
/// its variant, symbol, domain value and child count, with variables reduced to their kind.
/// Equal axioms have equal shapes, so only axioms with one shape are compared.
fn axiom_shape(axiom: &ClassifiedAxiom) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    std::mem::discriminant(axiom).hash(&mut hasher);
    let mut patterns = Vec::new();
    match axiom {
        ClassifiedAxiom::Rewrite {
            lhs,
            rhs,
            existentials,
            ..
        } => {
            existentials.len().hash(&mut hasher);
            patterns.extend([lhs, rhs]);
        }
        ClassifiedAxiom::Function {
            premise,
            requires,
            binders,
            lhs,
            rhs,
            ..
        } => {
            binders.len().hash(&mut hasher);
            // Whether a premise is written, then its pattern among the others: two equations
            // that differ only in their premises state different equations.
            premise.is_some().hash(&mut hasher);
            patterns.extend(premise.iter().map(|premise| &premise.pattern));
            patterns.extend(binders.iter().map(|binder| &binder.pattern));
            patterns.extend([requires, lhs, rhs]);
        }
        ClassifiedAxiom::Simplification {
            requires, lhs, rhs, ..
        }
        | ClassifiedAxiom::Ceil {
            requires, lhs, rhs, ..
        } => patterns.extend([requires, lhs, rhs]),
    }
    for pattern in patterns {
        hash_pattern_shape(pattern, &mut hasher);
    }
    hasher.finish()
}

/// Feeds `hasher` what [`VariableRenaming::pattern`] compares literally in `pattern`: for every
/// node its variant, symbol, domain value and child count, with variables reduced to their kind.
/// Patterns equal under a renaming feed it the same sequence.
pub(crate) fn hash_pattern_shape(pattern: &kore::Pattern, hasher: &mut impl std::hash::Hasher) {
    use std::hash::Hash;
    walk::for_each_post_order(pattern, |node| {
        std::mem::discriminant(node).hash(hasher);
        walk::children(node).len().hash(hasher);
        match node {
            kore::Pattern::String(value) | kore::Pattern::DomainValue { value, .. } => {
                value.hash(hasher);
            }
            kore::Pattern::Variable(variable) => {
                matches!(variable.kind, kore::VariableKind::Set).hash(hasher);
            }
            kore::Pattern::Application { symbol, .. }
            | kore::Pattern::AssociativeApplication { symbol, .. } => {
                symbol.name.hash(hasher);
            }
            _ => {}
        }
    });
}

/// Load only alternatives that can match licensed values.
/// A matched unlicensed injection denotes no value under I-INJ; dropping its alternative
/// preserves matching on licensed values and prevents unification from binding junk.
///
/// ```toml algorithm-site
/// id = "backend.definition.internalize"
/// role = "part"
/// sites = ["internalize_axiom"]
/// ```
pub fn internalize_axiom(
    definition: &BackendDefinition,
    axiom: &ClassifiedAxiom,
    sentence: &SentenceKey,
) -> Result<Vec<InternalizedRule>, DefinitionError> {
    // Every predicate of the axiom is read by `internalize_predicate_reading`, as written except
    // in the slots where a frontend writes a condition (`ConditionSlot`): the `requires` of an
    // equation, and the conjunct a side's two-argument root `\and` holds beside the author's
    // pattern, the `requires` of a rewrite and the `ensures` of every side.
    let injection_role = UnlicensedInjectionSite::InAxiom;
    let internalize = || match axiom {
        ClassifiedAxiom::Rewrite {
            sort_parameters,
            lhs,
            rhs,
            existentials,
            attributes,
            ..
        } => {
            let lhs_alternatives = term_disjuncts(lhs);
            let split = lhs_alternatives.len() > 1;
            let mut live = Vec::new();
            for (index, lhs) in lhs_alternatives.into_iter().enumerate() {
                let reads = requires_slot_reads(&lhs);
                if let Some((lhs, requires)) =
                    live_matched(internalize_rule_pattern_with_position(
                        definition,
                        &lhs,
                        sort_parameters,
                        injection_role,
                        Some((attributes, sentence)),
                        ConditionSlot::Last,
                        PredicateReading::Written,
                    ))?
                {
                    live.push((index, lhs, requires, reads));
                }
            }
            if live.is_empty() {
                return Ok(vec![]);
            }
            let (rhs, ensures) = internalize_term_rhs(
                definition,
                rhs,
                sort_parameters,
                injection_role,
                ConditionSlot::RewriteRight,
                PredicateReading::Written,
            )?;
            if matches!(rhs, RuleRhs::Top) {
                return Err(DefinitionError::RulePattern(RulePatternError::MissingTerm));
            }
            let existential_variables = existentials
                .iter()
                .map(|variable| definition.internalize_variable(variable, sort_parameters))
                .collect::<Result<BTreeSet<_>, DefinitionError>>()?;
            let renaming = SharedRenaming::default();
            let rhs_renaming = |variable: &Variable| {
                renaming.rename(
                    variable,
                    if existential_variables.contains(variable) {
                        VariableProvenance::Existential
                    } else {
                        VariableProvenance::Rule
                    },
                )
            };
            let rule_renaming =
                |variable: &Variable| renaming.rename(variable, VariableProvenance::Rule);
            let rhs = rename_rhs(rhs, rhs_renaming);
            let ensures = rename_predicates(&ensures, rhs_renaming);
            let existentials = existential_variables
                .iter()
                .map(|variable| renaming.rename(variable, VariableProvenance::Existential))
                .collect::<BTreeSet<_>>();
            live.into_iter()
                .map(|(index, lhs, requires, reads)| {
                    let mut rule = make_rule(
                        rename_term(&lhs, rule_renaming),
                        rhs.clone(),
                        rename_predicates(&requires, rule_renaming),
                        ensures.clone(),
                        attributes.clone(),
                        existentials.clone(),
                        split.then_some(index),
                    );
                    if let Some(variable) = rule
                        .computed_attributes
                        .unbound_variables
                        .iter()
                        .find(|variable| variable.kind == VariableKind::Set)
                    {
                        return Err(DefinitionError::RulePattern(
                            RulePatternError::UnboundSetVariable {
                                variable: split_marker(
                                    &variable.name,
                                    &[VariableProvenance::Rule, VariableProvenance::Existential],
                                )
                                .1
                                .into_owned(),
                                axiom: attributes.diagnostic_name(str::to_owned),
                                sentence: Box::new(sentence.clone()),
                            },
                        ));
                    }
                    rule.computed_attributes.association_open =
                        association_open(&rule.lhs, &rule.rhs);
                    rule.computed_attributes.requires_reads = reads;
                    Ok(InternalizedRule::Term(RuleKind::Rewrite, rule))
                })
                .collect()
        }
        ClassifiedAxiom::Simplification {
            sort_parameters,
            requires,
            lhs,
            rhs,
            attributes,
            ..
        } => {
            if !is_term_pattern(lhs) {
                // A left-hand side that conjoins terms (`t1 #And t2 => t3`) rewrites a term-level
                // conjunction, and its sides' terms are its conjuncts, of any sort.
                // The left-hand side and the first conjunct of the right-hand side are the
                // author's predicates, read as written; the `ensures` is the right-hand side's
                // condition slot.
                let reading = if is_term_conjunction(lhs) {
                    PredicateReading::Conjunct
                } else {
                    PredicateReading::Written
                };
                let Some(lhs) = live_matched(internalize_predicate_reading(
                    definition,
                    lhs,
                    sort_parameters,
                    UnlicensedInjectionSite::InAxiomMatched,
                    reading,
                ))?
                else {
                    return Ok(vec![]);
                };
                let requires = internalize_predicates_reading(
                    definition,
                    requires,
                    sort_parameters,
                    injection_role,
                    PredicateReading::Slot,
                )?;
                let rhs = internalize_predicate_side(
                    definition,
                    rhs,
                    sort_parameters,
                    injection_role,
                    reading,
                )?;
                let renaming = SharedRenaming::default();
                let rename =
                    |variable: &Variable| renaming.rename(variable, VariableProvenance::Equation);
                let mut lhs = rename_predicates(&[lhs], rename);
                return Ok(vec![InternalizedRule::Predicate(
                    PredicateRewriteRule::new(
                        lhs.pop().expect("one predicate was internalized"),
                        rename_predicates(&rhs, rename),
                        Condition::new(rename_predicates(&requires, rename)),
                        attributes.clone(),
                    ),
                )]);
            }
            if contains_term_or(lhs) {
                return Err(DefinitionError::RulePattern(
                    RulePatternError::TermDisjunction,
                ));
            }
            let Some(lhs) = live_matched(definition.internalize_term_with_validation(
                lhs,
                sort_parameters,
                injection_role,
            ))?
            else {
                return Ok(vec![]);
            };
            let requires =
                internalize_requires(definition, requires, sort_parameters, injection_role)?;
            let (rhs, ensures) = internalize_term_rhs(
                definition,
                rhs,
                sort_parameters,
                injection_role,
                ConditionSlot::Last,
                PredicateReading::Written,
            )?;
            let renaming = SharedRenaming::default();
            let rename =
                |variable: &Variable| renaming.rename(variable, VariableProvenance::Equation);
            Ok(vec![InternalizedRule::Term(
                RuleKind::Simplification,
                make_rule(
                    rename_term(&lhs, rename),
                    rename_rhs(rhs, rename),
                    rename_predicates(&requires, rename),
                    rename_predicates(&ensures, rename),
                    attributes.clone(),
                    BTreeSet::new(),
                    None,
                ),
            )])
        }
        ClassifiedAxiom::Function {
            sort_parameters,
            premise,
            requires,
            binders,
            lhs,
            rhs,
            attributes,
            ..
        } => {
            // A premise the load did not show discharged by the function's order is a conjunct
            // of the antecedent like the `requires`, and is evaluated with it at each application
            // ([`PremiseReading`]).
            let requires = match premise {
                Some(EquationPremise {
                    sort,
                    pattern,
                    reading: PremiseReading::Evaluated,
                }) => Cow::Owned(kore::Pattern::And {
                    sort: sort.clone(),
                    arguments: vec![pattern.clone(), requires.clone()],
                }),
                Some(EquationPremise {
                    reading: PremiseReading::Discharged { .. },
                    ..
                })
                | None => Cow::Borrowed(requires),
            };
            let requires = requires.as_ref();
            if contains_term_or(lhs) {
                return Err(DefinitionError::RulePattern(
                    RulePatternError::TermDisjunction,
                ));
            }
            let Some(lhs) = live_matched(definition.internalize_term_with_validation(
                lhs,
                sort_parameters,
                injection_role,
            ))?
            else {
                return Ok(vec![]);
            };
            // The equation is `requires ∧ ⋀ Xi ∈ Pi → f(X⃗) = rhs`. Every symbol is interpreted
            // pointwise, so a disjunction below a symbol of `Pi`, or below an operand of its
            // `\and`, distributes to the root (`σ(.., A ∨ B, ..) = σ(.., A, ..) ∨ σ(.., B, ..)`,
            // and `\and` distributes over `\or`), and `Xi ∈ (A ∨ B) → φ` is
            // `(Xi ∈ A → φ) ∧ (Xi ∈ B → φ)`: one rule per choice of a disjunct for each argument,
            // all of them with the axiom's attributes. A `\bottom` disjunct at the root is no
            // value of `Xi`, so it gives no rule.
            //
            // Under `Xi ∈ Pi`, `Xi` is the subject's argument at position i. A right-hand side
            // or requires that names `Xi` (an equation whose head carries a root alias states the
            // alias as `f(X⃗)`) means that argument; putting `Pi` in place of `Xi` on the
            // left-hand side only would leave `Xi` free in the other parts, a variable no match
            // binds, and the rule would not state the axiom's equation. Where `Pi` denotes at
            // most one element (`is_functional_pattern`: every symbol is interpreted as a partial
            // function, an element variable denotes one element, and the pattern has no `\and`),
            // `Xi ∈ Pi` is `Xi = Pi`, so the rule states `Pi` for `Xi` in its requires and
            // right-hand side and keeps `f(.., Pi, ..)` as its left-hand side: a match of `Pi`
            // instantiates it to the subject's argument. Otherwise, or where a quantifier of
            // those parts would capture a variable of `Pi`, the left-hand side keeps `Xi` beside
            // `Pi`, as `\and(Pi, Xi)`, and matching binds it to that argument. A rule whose other
            // parts do not name `Xi` keeps `Pi` alone, which states the same equation.
            let named = {
                let mut named = rhs.free_variables();
                named.extend(requires.free_variables());
                named
            };
            let mut readings = vec![BinderReading {
                bindings: Substitution::new(),
                requires: Cow::Borrowed(requires),
                rhs: Cow::Borrowed(rhs),
            }];
            for binder in binders {
                let variable =
                    definition.internalize_variable(&binder.variable, sort_parameters)?;
                let keeps_variable = named.contains(&binder.variable);
                let alternatives = binder_disjuncts(&binder.pattern)
                    .into_iter()
                    .filter_map(|pattern| {
                        let term = live_matched(definition.internalize_term_with_validation(
                            &pattern,
                            sort_parameters,
                            injection_role,
                        ))
                        .transpose()?;
                        Some(term.map(|term| (pattern, term)))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                if alternatives.is_empty() {
                    return Ok(vec![]);
                }
                for (_, alternative) in &alternatives {
                    if variable.sort != alternative.sort() {
                        return Err(DefinitionError::RulePattern(
                            RulePatternError::BinderSortMismatch(binder.variable.clone()),
                        ));
                    }
                }
                let mut extended = Vec::with_capacity(readings.len() * alternatives.len());
                for reading in &readings {
                    for (pattern, term) in &alternatives {
                        extended.push(reading.bind(
                            &binder.variable,
                            &variable,
                            pattern,
                            term,
                            keeps_variable,
                        ));
                    }
                }
                readings = extended;
            }
            // A right-hand side that is `\top`, or `\top` with predicates (`#Top ensures P`),
            // gives the application no term to equal: it states that the application is every
            // value of its sort, which no application of a function or anywhere head is unless
            // the sort has one value, and the evaluator could never use it. It is refused here,
            // naming the axiom; a simplification lemma may have it (it is used on an operand of
            // a term-level conjunction), and a ceil axiom is filed apart.
            let top_function_equation = || {
                DefinitionError::RulePattern(RulePatternError::TopFunctionEquation {
                    axiom: attributes.diagnostic_name(str::to_owned),
                    head: match lhs.kind() {
                        TermKind::Application { symbol, .. } => symbol.name.to_string(),
                        _ => "a left-hand side that is no application".to_owned(),
                    },
                    sentence: Box::new(sentence.clone()),
                })
            };
            let renaming = SharedRenaming::default();
            let rename =
                |variable: &Variable| renaming.rename(variable, VariableProvenance::Equation);
            let stated = |requires: &kore::Pattern,
                          rhs: &kore::Pattern|
             -> Result<(RuleRhs, Vec<Predicate>, Vec<Predicate>), DefinitionError> {
                let requires =
                    internalize_requires(definition, requires, sort_parameters, injection_role)?;
                let (rhs, ensures) = internalize_term_rhs(
                    definition,
                    rhs,
                    sort_parameters,
                    injection_role,
                    ConditionSlot::Last,
                    PredicateReading::Written,
                )
                .map_err(|error| match error {
                    DefinitionError::RulePattern(RulePatternError::MissingTerm) => {
                        top_function_equation()
                    }
                    error => error,
                })?;
                if matches!(rhs, RuleRhs::Top) {
                    return Err(top_function_equation());
                }
                Ok((
                    rename_rhs(rhs, rename),
                    rename_predicates(&requires, rename),
                    rename_predicates(&ensures, rename),
                ))
            };
            // The axiom's own requires and right-hand side, shared by every rule that states no
            // binder pattern in them.
            let written = stated(requires, rhs)?;
            // The rules of one axiom are its alternatives, numbered as a rewrite's left-hand
            // side alternatives are, so the axiom's identity names all of them as one axiom.
            let split = readings.len() > 1;
            readings
                .into_iter()
                .enumerate()
                .map(|(index, reading)| {
                    let (rhs, requires, ensures) = match (&reading.requires, &reading.rhs) {
                        (Cow::Borrowed(_), Cow::Borrowed(_)) => written.clone(),
                        (requires, rhs) => stated(requires, rhs)?,
                    };
                    Ok(InternalizedRule::Term(
                        RuleKind::Function,
                        make_rule(
                            rename_term(&substitute(&lhs, &reading.bindings), rename),
                            rhs,
                            requires,
                            ensures,
                            attributes.clone(),
                            BTreeSet::new(),
                            split.then_some(index),
                        ),
                    ))
                })
                .collect()
        }
        ClassifiedAxiom::Ceil {
            sort_parameters,
            requires,
            lhs,
            rhs,
            attributes,
            ..
        } => {
            // A ceil axiom is a sentence of every model, not only a pattern to match: an injection
            // at a pair the text writes no subsort for is a relation it states nothing of
            // (kk:t413-inj-no-subsort-pair [ruling] (2)), whose application may denote any
            // element of its target sort, and the axiom constrains its head there. The load
            // keeps no rule of it, so no reader takes it for a row it reads, and records it for
            // the whole-text answer, which names it unread.
            let lhs = match definition.internalize_term_with_validation(
                lhs,
                sort_parameters,
                injection_role,
            ) {
                Ok(lhs) => lhs,
                Err(DefinitionError::NotSubsort { source, target }) => {
                    let head = match lhs {
                        kore::Pattern::Application { symbol, .. } => {
                            Some(Name::from(symbol.name.as_str()))
                        }
                        _ => None,
                    };
                    return Ok(vec![InternalizedRule::UnlicensedCeil(
                        UnlicensedCeilAxiom {
                            attributes: attributes.clone(),
                            head,
                            source,
                            target,
                        },
                    )]);
                }
                Err(error) => return Err(error),
            };
            let requires =
                internalize_requires(definition, requires, sort_parameters, injection_role)?;
            let rhs = internalize_predicate_side(
                definition,
                rhs,
                sort_parameters,
                injection_role,
                PredicateReading::Written,
            )?;
            let renaming = SharedRenaming::default();
            let rename =
                |variable: &Variable| renaming.rename(variable, VariableProvenance::Equation);
            let lhs = rename_term(&lhs, rename);
            let requires = rename_predicates(&requires, rename);
            let rhs = rename_predicates(&rhs, rename);
            let mut computed_attributes = computed_attributes([&lhs]);
            let rhs = RuleRhs::Predicates(rhs);
            (
                computed_attributes.variables,
                computed_attributes.unbound_variables,
            ) = rule_variable_sets(&lhs, &rhs, &requires, &[], &BTreeSet::new());
            let requires = Condition::new(requires);
            Ok(vec![InternalizedRule::Term(
                RuleKind::Ceil,
                RewriteRule {
                    lhs,
                    lhs_alternative: None,
                    rhs,
                    requires,
                    ensures: Condition::default(),
                    attributes: attributes.clone(),
                    computed_attributes,
                    existentials: BTreeSet::new(),
                },
            )])
        }
    };
    let (rules, open_literals) = crate::literal::recording(internalize);
    let mut rules =
        rules.map_err(|error| located_axiom_error(error, axiom.attributes(), sentence))?;
    let open_literals = Arc::<[Arc<str>]>::from(open_literals);
    for rule in &mut rules {
        match rule {
            InternalizedRule::Term(_, rule) => {
                rule.computed_attributes.open_literals = Arc::clone(&open_literals);
                rule.computed_attributes.open_literal_in_lhs = !open_literals.is_empty()
                    && crate::literal::may_hold_open_literal(definition, &rule.lhs);
                rule.computed_attributes.hookless_repeated =
                    Arc::new(crate::hookless::repeated_variables(rule));
                rule.computed_attributes.written_hookless_literals =
                    Arc::new(crate::hookless::written_literals(rule));
            }
            InternalizedRule::Predicate(rule) => {
                rule.open_literals = Arc::clone(&open_literals);
                rule.requires_reads = equation_requires_reads(axiom);
            }
            InternalizedRule::UnlicensedCeil(_) => {}
        }
        if let InternalizedRule::Term(
            RuleKind::Function | RuleKind::Simplification | RuleKind::Ceil,
            rule,
        ) = rule
        {
            rule.computed_attributes.unbound_result_variables =
                equation_unbound_result_variables(rule);
            rule.computed_attributes.requires_reads = equation_requires_reads(axiom);
        }
    }
    Ok(rules)
}

/// [`RequiresReads`] of an equation's `requires` (a function's with its evaluated premise
/// conjoined, a simplification's of a term or of a predicate, a ceil axiom's), the condition
/// slot the load reads with [`PredicateReading::Slot`], its root a positive position. Empty for
/// every other axiom.
fn equation_requires_reads(axiom: &ClassifiedAxiom) -> RequiresReads {
    let mut reads = RequiresReads::default();
    match axiom {
        ClassifiedAxiom::Function {
            premise, requires, ..
        } => {
            if let Some(EquationPremise {
                pattern,
                reading: PremiseReading::Evaluated,
                ..
            }) = premise
            {
                visit_condition_encodings(pattern, true, &mut reads);
            }
            visit_condition_encodings(requires, true, &mut reads);
        }
        ClassifiedAxiom::Simplification { requires, .. }
        | ClassifiedAxiom::Ceil { requires, .. } => {
            visit_condition_encodings(requires, true, &mut reads);
        }
        _ => {}
    }
    reads
}

/// The free variables of a term equation's right-hand side and `ensures` that its left-hand
/// side does not bind, in the definition's spelling.
///
/// An equation `l = r requires R ensures E` is an axiom closed over all its variables. A
/// variable `Y` of `r` or `E` that `l` does not bind is not fixed by matching `l`: the axiom
/// states `l = r` for every value of `Y` that satisfies `R` (and `E`). Such an equation is
/// consistent and meaningful when `R` determines `Y` (`f(X) = Y requires Y = X + 1` is
/// `f(X) = X + 1`), but the evaluator has no witness for `Y`; the instance `r` with the
/// equation's own `Y` left free would name no value of the request. The definition is loaded,
/// and an instance of such an equation is not used: once its `requires` is not refuted, the
/// attempt is indeterminate (`ConditionIndeterminacy::UnboundResultVariables`). A variable only
/// of the `requires` never reaches a result and is not listed: the `requires` is decided with
/// it free, so it holds only if it holds for every value of the variable, and it is refuted
/// only if it holds for none.
fn equation_unbound_result_variables(rule: &RewriteRule) -> Vec<String> {
    let mut free = free_variables_of(rule.ensures.iter());
    match &rule.rhs {
        RuleRhs::Term(term) => free.extend(term.attributes().variables.iter().cloned()),
        RuleRhs::Disjunction(alternatives) => {
            for alternative in alternatives {
                free.extend(alternative.term.attributes().variables.iter().cloned());
                free.extend(free_variables_of(alternative.ensures.iter()));
            }
        }
        RuleRhs::Predicates(predicates) => free.extend(free_variables_of(predicates)),
        RuleRhs::Top | RuleRhs::Bottom => {}
    }
    let bound = &rule.lhs.attributes().variables;
    free.retain(|variable| !bound.contains(variable));
    definition_spellings(&free)
}

/// The names of equation variables as the definition spells them, without the backend's
/// equation marker.
fn definition_spellings(variables: &BTreeSet<Variable>) -> Vec<String> {
    variables
        .iter()
        .map(|variable| {
            split_marker(&variable.name, &[VariableProvenance::Equation])
                .1
                .into_owned()
        })
        .collect()
}

/// `error`, found internalizing the axiom with `attributes` at `sentence`, with the axiom named
/// where the error is about what the axiom writes: an injection with no subsort path, and the
/// refusals of the predicate reading ([`internalize_predicate_reading`]): an `\equals` that would
/// read a term as a predicate ([`DefinitionError::AxiomReadsTermAsPredicate`]), a term of
/// another sort than Bool read as a predicate, and a connective over terms conjoined to a term.
pub(crate) fn located_axiom_error(
    error: DefinitionError,
    attributes: &RuleAttributes,
    sentence: &SentenceKey,
) -> DefinitionError {
    let name = || attributes.written_name(str::to_owned);
    let sentence = || Box::new(sentence.clone());
    match error {
        DefinitionError::NotSubsort { source, target } => DefinitionError::UnlicensedInjection {
            source,
            target,
            axiom: attributes.diagnostic_name(str::to_owned),
            sentence: sentence(),
        },
        DefinitionError::UnstatedDefinedness(UnstatedDefinedness::TermReadAsPredicate) => {
            DefinitionError::AxiomReadsTermAsPredicate {
                axiom: name(),
                sentence: sentence(),
            }
        }
        DefinitionError::RulePattern(RulePatternError::NonBoolTermAsPredicate {
            sort,
            sentence: None,
            ..
        }) => DefinitionError::RulePattern(RulePatternError::NonBoolTermAsPredicate {
            sort,
            axiom: name(),
            sentence: Some(sentence()),
        }),
        DefinitionError::RulePattern(RulePatternError::UnhookedBoolTermWithoutTrue {
            sentence: None,
            ..
        }) => DefinitionError::RulePattern(RulePatternError::UnhookedBoolTermWithoutTrue {
            axiom: name(),
            sentence: Some(sentence()),
        }),
        DefinitionError::RulePattern(RulePatternError::TermConnectiveInConjunction {
            connective,
            sentence: None,
            ..
        }) => DefinitionError::RulePattern(RulePatternError::TermConnectiveInConjunction {
            connective,
            axiom: name(),
            sentence: Some(sentence()),
        }),
        error => error,
    }
}

/// A matched pattern containing an unlicensed injection has no licensed instances.
fn live_matched<T>(result: Result<T, DefinitionError>) -> Result<Option<T>, DefinitionError> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(DefinitionError::NotSubsort { .. }) => Ok(None),
        Err(error) => Err(error),
    }
}

pub fn insert_theory(theory: &mut Theory, rule: RewriteRule) {
    theory
        .entry(term_index(&rule.lhs))
        .or_default()
        .entry(rule.rank())
        .or_default()
        .push(Arc::new(rule));
}

pub fn insert_rewrite_theory(theory: &mut RewriteTheory, rule: RewriteRule, index: RuleIndex) {
    let priority = rule.attributes.priority;
    // A left side whose root is a production of a ruled overload family may share a value with
    // a subject of any root (`overload-equal`'s distinctness at uncovered arguments,
    // kk:t407-overload-uncovered, is what would separate them), so the rule is offered to every
    // subject, as a variable-rooted one is, and the matcher reads the family's reading there.
    let bucket = if crate::open_point::ruled_overload_family(&[&rule.lhs]).is_some() {
        TermIndex::Variable
    } else {
        term_index(&rule.lhs)
    };
    theory
        .entry(bucket)
        .or_default()
        .entry(priority)
        .or_default()
        .push(IndexedRewriteRule {
            rule: Arc::new(rule),
            index,
        });
}

/// The keys of a rewrite rule's left-hand side `term`. A left-hand side that applies a free
/// constructor whose injectivity no reading-free fact gives (`ConstructorGround::every_reading`
/// fails of `ConstructorGround::of_decompositions_within`) keys nothing: the matcher takes any
/// refutation after such a decomposition to rest on kk:t396's reading, and the index, which
/// takes no reading, leaves the rule to it.
pub fn rule_index(definition: &BackendDefinition, term: &Term) -> RuleIndex {
    if !ConstructorGround::every_reading(ConstructorGround::of_decompositions_within(term)) {
        return RuleIndex::anything();
    }
    index_of(definition, term, KeySide::Rule)
}

/// The side of the matcher a key is computed for: a rule's left-hand side, matched as written,
/// or a subject, whose `anywhere` applications denote the values of their normal forms.
#[derive(Clone, Copy, Eq, PartialEq)]
enum KeySide {
    Rule,
    Subject,
}

fn index_of(definition: &BackendDefinition, term: &Term, side: KeySide) -> RuleIndex {
    // The index keys on the one `<k>` cell not nested in a `<k>` cell, and on nothing when there
    // are none or several. The stored count, saturated at 2, says which case holds, and the cell
    // is fetched only when it is 1: the same cell as the first that `find_k_cells` collects
    // (`tests::walk_flags`).
    // A subject's cell is keyed only when every instance of the subject has it as its one `<k>`
    // cell (`k_cell_is_exact`): a rule's cell may otherwise match another cell of an instance.
    let cell = match term.attributes().k_cells() {
        1 if side == KeySide::Rule || k_cell_is_exact(term) => fetch_k_cell(term),
        _ => None,
    };
    cell_keys(definition, cell, side)
}

/// The keys of the `<k>` cell `cell`, or `Anything` twice for no cell.
fn cell_keys(definition: &BackendDefinition, cell: Option<&Term>, side: KeySide) -> RuleIndex {
    // The second key is the item after the head, when the cell is `kseq(head, kseq(next, _))`:
    // `kseq` is a constructor, so a pattern and a subject that both have that shape match only
    // if their next items match. The key rejects only a pair of distinct rigid items (a
    // constructor, a domain value, a collection), which the matcher refutes; a function
    // application or an `anywhere` head on either side is a wildcard.
    // Any other tail (`.K`, a variable, a function) keys nothing.
    let (head, head_root) = cell
        .and_then(k_cell_head)
        .map_or((CellIndex::Anything, None), |head| {
            cell_entry(definition, head, side)
        });
    let (next, next_root) = match cell
        .and_then(k_cell_next)
        .map(|next| cell_entry(definition, next, side))
    {
        None | Some((CellIndex::Anywhere(_), _)) => (CellIndex::Anything, None),
        Some(next) => next,
    };
    RuleIndex {
        keys: vec![head, next],
        roots: vec![head_root, next_root],
    }
}

/// The key of `term` ([`cell_index`]) with its root ([`HeadRoot`]): a conjunction's is the root
/// of its one keyed conjunct, the other keyed `Anything`, and where both are keyed differently
/// [`HeadRoot::of_conjunction`]: empty where the two are constructors apart on a written or
/// reading-free ground, unknown otherwise.
fn cell_entry(
    definition: &BackendDefinition,
    term: &Term,
    side: KeySide,
) -> (CellIndex, Option<HeadRoot>) {
    match term.kind() {
        TermKind::Injection { term, .. } => cell_entry(definition, term, side),
        TermKind::And(left, right) => {
            let (left_key, left_root) = cell_entry(definition, left, side);
            let (right_key, right_root) = cell_entry(definition, right, side);
            let root = match (&left_key, &right_key) {
                (CellIndex::Anything, _) => right_root,
                (_, CellIndex::Anything) => left_root,
                _ if left_root == right_root => left_root,
                _ => HeadRoot::of_conjunction(left_root.as_ref(), right_root.as_ref()),
            };
            (left_key.meet(right_key), root)
        }
        _ => (cell_index(definition, term, side), HeadRoot::of(term)),
    }
}

/// The keys of a subject. The top key is fixed exactly when `classify_value`, with the
/// simplifier's certificate and then the instance-normal scan as evidence, fixes the subject's
/// root, or the root is a macro or alias application, which the rewrite matcher compares by its
/// root. The cell keys differ from [`rule_index`] only at equation heads (`anywhere` productions
/// that are not declared functions): such a head is `Overloaded` when it is overloaded and its
/// root is fixed as a value, the case in which the matcher refutes it against a rigid head outside
/// its overload relation, and `Anything` otherwise. An application whose root is not fixed may
/// denote a value with any head an equation of its production produces, so it keys nothing.
pub fn subject_index(definition: &BackendDefinition, term: &Term) -> SubjectKey {
    let index = term_index(term);
    let top = match classify_value(term, &mut CertifiedOrScanned(definition)) {
        // A fixed root of a production of a ruled overload family is apart from the roots of
        // other buckets only by `overload-equal`'s distinctness at uncovered arguments
        // (kk:t407-overload-uncovered), so it sees every bucket and the matcher reads the
        // family's reading.
        Head::Fixed(_) if crate::open_point::ruled_overload_family(&[term]).is_some() => {
            TopKey::Open(index)
        }
        Head::Fixed(_) | Head::Residual => TopKey::Fixed(index),
        Head::Open(_) => TopKey::Open(index),
    };
    SubjectKey {
        top,
        cells: subject_cells(definition, term),
    }
}

/// The cell keys of a subject, one entry per `<k>` cell it is keyed by.
///
/// A rule's left-hand side keys its one `<k>` cell, and a rule with several keys nothing
/// (`index_of`), so a rule that is keyed at all meets the subject through one cell. A subject with
/// several `<k>` cells (several threads) is keyed by every one of them when it has no variable and
/// every cell is exact in the sense of [`k_cell_is_exact`]: then every instance of the subject is
/// the subject itself, its `<k>` cells are the ones written in it, and the rule's cell, which the
/// matcher pairs with a subject `<k>` cell as for one cell, is paired with one of them. A rule
/// whose keys cover none of theirs is refuted against each, so against the subject. Otherwise the
/// subject keeps the single key of `index_of`, which is `Anything` for several cells.
fn subject_cells(definition: &BackendDefinition, term: &Term) -> Vec<RuleIndex> {
    if term.attributes().k_cells() < 2
        || !term.attributes().variables.is_empty()
        || !k_cell_is_exact(term)
    {
        return vec![index_of(definition, term, KeySide::Subject)];
    }
    let mut cells = Vec::new();
    collect_k_cells(term, &mut cells);
    let mut keys = cells
        .into_iter()
        .map(|cell| cell_keys(definition, Some(cell), KeySide::Subject))
        .collect::<Vec<_>>();
    keys.sort();
    keys.dedup();
    keys
}

/// Every `<k>` cell of `term` not nested in a `<k>` cell, descending only into children that hold
/// one by their stored count.
fn collect_k_cells<'a>(term: &'a Term, cells: &mut Vec<&'a Term>) {
    fn visit<'a>(term: &'a Term, cells: &mut Vec<&'a Term>) {
        if term.attributes().k_cells() > 0 {
            collect_k_cells(term, cells);
        }
    }
    match term.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } => {
            if symbol.is(WellKnownSymbol::KCell) {
                cells.push(term);
                return;
            }
            arguments.iter().for_each(|argument| visit(argument, cells));
        }
        TermKind::And(left, right) => {
            visit(left, cells);
            visit(right, cells);
        }
        TermKind::Injection { term, .. } => visit(term, cells),
        TermKind::Map { entries, rest, .. } => {
            for (key, value) in entries.iter() {
                visit(key, cells);
                visit(value, cells);
            }
            rest.iter().for_each(|rest| visit(rest, cells));
        }
        TermKind::List { heads, rest, .. } => {
            heads.iter().for_each(|head| visit(head, cells));
            if let Some((middle, tails)) = rest {
                visit(middle, cells);
                tails.iter().for_each(|tail| visit(tail, cells));
            }
        }
        TermKind::Set { elements, rest, .. } => {
            elements.iter().for_each(|element| visit(element, cells));
            rest.iter().for_each(|rest| visit(rest, cells));
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => {}
    }
}

/// The first `<k>` cell of `term` not nested in a `<k>` cell, in the order of `find_k_cells`, or
/// `None` when there is none: descends only into the first child whose stored `k_cells` count is
/// not zero, a collection's found through its trees' summaries.
pub(crate) fn fetch_k_cell(term: &Term) -> Option<&Term> {
    match term.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } => {
            if symbol.is(WellKnownSymbol::KCell) {
                return Some(term);
            }
            first_with_k_cell(arguments.iter())
        }
        TermKind::And(left, right) => first_with_k_cell([left, right].into_iter()),
        TermKind::Injection { term, .. } => fetch_k_cell(term),
        // A collection's items before the first that holds a `<k>` cell hold none: the trees'
        // summaries lead to that one.
        TermKind::Map { entries, rest, .. } => first_with_k_cell(
            entries
                .first_with_k_cells()
                .into_iter()
                .flat_map(|(key, value)| [key, value])
                .chain(rest.iter()),
        ),
        TermKind::List { heads, rest, .. } => first_with_k_cell(
            heads
                .first_with_k_cells()
                .into_iter()
                .chain(rest.iter().flat_map(|(middle, tails)| {
                    std::iter::once(middle).chain(tails.first_with_k_cells())
                })),
        ),
        TermKind::Set { elements, rest, .. } => {
            first_with_k_cell(elements.first_with_k_cells().into_iter().chain(rest.iter()))
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => None,
    }
}

/// Whether the `<k>` cells written in `term` (whose stored `k_cells` count is not 0) are, in every
/// instance of `term`, the only `<k>` cells a rule's `<k>` cell can be matched against: for one
/// cell, the only one; for several, each through the path that leads to it.
///
/// A rule's left-hand side and the subject hold their `<k>` cells at the cell path the
/// configuration declares. Along that path the matcher pairs a free constructor's arguments with
/// the subject's arguments of the same symbol, position for position, and an injection's operand
/// with the operand; so through those the rule's cell meets exactly the subject's term at the
/// same position. A collection on the path pairs each pattern item with some subject item, or
/// with the part of the subject its rest or a symbolic item denotes: an instance of a rest
/// variable, or of a variable or function in another item, may hold further items with their own
/// `<k>` cells, which the stored count, a count of the cells written in the term, does not see.
/// The rule's cell may then be matched against one of those, whatever the visible cell's head.
/// So the cell is exact only when every collection on the path has no rest and every item of it
/// besides the one leading to the cell is `constructor_like` (it denotes itself, a term without
/// a variable or a non-free root, and the count already says it holds no `<k>` cell), and every
/// application on the path is a free constructor (a function or an equation head may denote a
/// value whose subterms are not its arguments). A `constructor_like` term satisfies all of this
/// below it, which decides a ground configuration at once. A conjunction is matched conjunct by
/// conjunct against the same subject, and is not keyed.
fn k_cell_is_exact(term: &Term) -> bool {
    if term.attributes().constructor_like {
        return true;
    }
    fn holds(term: &Term) -> bool {
        term.attributes().k_cells() > 0
    }
    // The items of a list or a set: the one that leads to the cell is exact, the others rigid.
    fn items_exact<'t>(mut items: impl Iterator<Item = &'t Term>) -> bool {
        items.all(|item| {
            if holds(item) {
                k_cell_is_exact(item)
            } else {
                item.attributes().constructor_like
            }
        })
    }
    match term.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } => {
            if symbol.is(WellKnownSymbol::KCell) {
                return true;
            }
            symbol.attributes.head_role() == HeadRole::FreeConstructor
                && arguments
                    .iter()
                    .filter(|argument| holds(argument))
                    .all(k_cell_is_exact)
        }
        TermKind::Injection { term, .. } => k_cell_is_exact(term),
        TermKind::Map { entries, rest, .. } => {
            // The other part of the entry that leads to the cell (its key, when the cell is in
            // its value) is not read: a pattern entry meets the cell only through this entry.
            rest.is_none()
                && entries
                    .iter()
                    .all(|(key, value)| match (holds(key), holds(value)) {
                        (false, false) => {
                            key.attributes().constructor_like && value.attributes().constructor_like
                        }
                        (true, _) => k_cell_is_exact(key),
                        (false, true) => k_cell_is_exact(value),
                    })
        }
        TermKind::List { heads, rest, .. } => rest.is_none() && items_exact(heads.iter()),
        TermKind::Set { elements, rest, .. } => rest.is_none() && items_exact(elements.iter()),
        TermKind::And(..) | TermKind::DomainValue { .. } | TermKind::Variable(_) => false,
    }
}

/// `fetch_k_cell` of the first child whose stored `k_cells` count is not zero.
fn first_with_k_cell<'a>(mut children: impl Iterator<Item = &'a Term>) -> Option<&'a Term> {
    children
        .find(|child| child.attributes().k_cells() > 0)
        .and_then(fetch_k_cell)
}

/// Every `<k>` cell not nested in a `<k>` cell, stopping after two: the walk that `rule_index`
/// ran before the stored count replaced it, kept as the reference its replacement is tested
/// against.
#[cfg(test)]
pub(crate) fn find_k_cells<'a>(term: &'a Term, cells: &mut Vec<&'a Term>) {
    if cells.len() > 1 {
        return;
    }
    match term.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } => {
            if symbol.is(WellKnownSymbol::KCell) {
                cells.push(term);
                return;
            }
            for argument in arguments {
                find_k_cells(argument, cells);
            }
        }
        TermKind::And(left, right) => {
            find_k_cells(left, cells);
            find_k_cells(right, cells);
        }
        TermKind::Injection { term, .. } => find_k_cells(term, cells),
        TermKind::Map { entries, rest, .. } => {
            for (key, value) in entries {
                find_k_cells(key, cells);
                find_k_cells(value, cells);
            }
            if let Some(rest) = rest {
                find_k_cells(rest, cells);
            }
        }
        TermKind::List { heads, rest, .. } => {
            for head in heads {
                find_k_cells(head, cells);
            }
            if let Some((middle, tails)) = rest {
                find_k_cells(middle, cells);
                for tail in tails {
                    find_k_cells(tail, cells);
                }
            }
        }
        TermKind::Set { elements, rest, .. } => {
            for element in elements {
                find_k_cells(element, cells);
            }
            if let Some(rest) = rest {
                find_k_cells(rest, cells);
            }
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => {}
    }
}

fn k_cell_head(cell: &Term) -> Option<&Term> {
    let TermKind::Application {
        arguments: cell_arguments,
        ..
    } = cell.kind()
    else {
        return None;
    };
    let [contents] = cell_arguments.as_slice() else {
        return None;
    };
    match contents.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } if symbol.is(WellKnownSymbol::KSeq) => {
            let [head, _tail] = arguments.as_slice() else {
                return None;
            };
            Some(head)
        }
        TermKind::Application {
            symbol, arguments, ..
        } if symbol.is(WellKnownSymbol::DotK) && arguments.is_empty() => Some(contents),
        _ => None,
    }
}

/// The item after the head of a `<k>` cell whose contents are `kseq(head, kseq(next, _))`.
fn k_cell_next(cell: &Term) -> Option<&Term> {
    let TermKind::Application {
        arguments: cell_arguments,
        ..
    } = cell.kind()
    else {
        return None;
    };
    let [contents] = cell_arguments.as_slice() else {
        return None;
    };
    let tail = match contents.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } if symbol.is(WellKnownSymbol::KSeq) => match arguments.as_slice() {
            [_head, tail] => tail,
            _ => return None,
        },
        _ => return None,
    };
    match tail.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } if symbol.is(WellKnownSymbol::KSeq) => match arguments.as_slice() {
            [next, _rest] => Some(next),
            _ => None,
        },
        _ => None,
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn cell_index(definition: &BackendDefinition, term: &Term, side: KeySide) -> CellIndex {
    match term.kind() {
        TermKind::Injection { term, .. } => cell_index(definition, term, side),
        TermKind::And(left, right) => {
            cell_index(definition, left, side).meet(cell_index(definition, right, side))
        }
        TermKind::Variable(_) => CellIndex::Anything,
        TermKind::Application { symbol, .. }
            if matches!(
                symbol.attributes.head_role(),
                HeadRole::Uninterpreted | HeadRole::Plain
            ) =>
        {
            CellIndex::Anything
        }
        TermKind::Application { symbol, .. } => {
            let overloaded = definition.overloads().is_overloaded(&symbol.name);
            let head = match side {
                KeySide::Rule => classify_pattern(PatternReading::AsWritten, term),
                // A subject's equation head outside every overload relation keys nothing,
                // whatever its evidence: only a rule's key uses `Anywhere`. Its evidence is
                // therefore not asked for, which would run the instance-normal scan once per
                // rewrite step.
                KeySide::Subject
                    if !overloaded
                        && term.shape() == Shape::Application(HeadRole::EquationHead) =>
                {
                    return CellIndex::Anything;
                }
                KeySide::Subject => classify_value(term, &mut CertifiedOrScanned(definition)),
            };
            match head {
                // An overloaded head meets another overloaded head through a common overload,
                // and a declared function through evaluation. A fixed one is still refuted
                // against a rigid head outside every overload relation: overload resolution
                // needs both heads in one (`Matcher::resolve_overloads`), and the matcher then
                // fails the two distinct roots.
                // A production of a family kk:t407-overload-uncovered rules is refuted against
                // another rigid head only by `overload-equal`'s distinctness at uncovered
                // arguments, which the matcher reads; the key drops nothing for it.
                Head::Fixed(_) if crate::open_point::ruled_overload_family(&[term]).is_some() => {
                    CellIndex::Anything
                }
                Head::Fixed(_) if overloaded => CellIndex::Overloaded,
                Head::Fixed(fixed) => match fixed.root() {
                    FixedRoot::FreeConstructor => CellIndex::Constructor(symbol.name.clone()),
                    // Reached on the rule side only: a subject's non-overloaded equation head
                    // returned above.
                    FixedRoot::EquationHead(_) => CellIndex::Anywhere(symbol.name.clone()),
                    // Not the root of an application; `Anything` drops nothing.
                    FixedRoot::DomainValue | FixedRoot::Injection | FixedRoot::Collection(_) => {
                        CellIndex::Anything
                    }
                },
                // The rewrite matcher evaluates or defers a function application, and an
                // equation head without evidence may denote a value with another head; neither
                // is refuted by its root. A macro or alias application denotes a value the
                // definition does not describe, so it selects no rules by its head.
                Head::Open(_) | Head::Residual => CellIndex::Anything,
            }
        }
        // A hookless literal's text keys nothing: two different texts are apart only under a
        // reading the index does not take (`CellIndex::HooklessValue`). Nor does a Float value
        // whose separation from another rests on a reading (`head::ReadingPair`: a zero token,
        // an above-range literal), which takes the same key: a value key covers it and it
        // covers every value key, so the index drops no rule at such a pair.
        TermKind::DomainValue { .. } if term.holds_reading_pair_value() => CellIndex::HooklessValue,
        TermKind::DomainValue { value, .. } => CellIndex::Value(value.clone()),
        TermKind::Map { .. } => CellIndex::Map,
        TermKind::List { .. } => CellIndex::List,
        TermKind::Set { .. } => CellIndex::Set,
    }
}

pub fn term_index(term: &Term) -> TermIndex {
    match term.kind() {
        TermKind::Application { symbol, .. } => TermIndex::Symbol(symbol.name.clone()),
        TermKind::Injection { .. } => TermIndex::Injection,
        TermKind::Map { .. } => TermIndex::Map,
        TermKind::List { .. } => TermIndex::List,
        TermKind::Set { .. } => TermIndex::Set,
        TermKind::DomainValue { .. } => TermIndex::DomainValue,
        TermKind::Variable(_) => TermIndex::Variable,
        // K's `#as` aliases are emitted as a conjunction between the real pattern and a
        // variable which binds the entire matched subject. Index the rule by the structural
        // conjunct so it remains discoverable for an ordinary subject term.
        TermKind::And(left, right) if matches!(left.kind(), TermKind::Variable(_)) => {
            term_index(right)
        }
        TermKind::And(left, right) if matches!(right.kind(), TermKind::Variable(_)) => {
            term_index(left)
        }
        TermKind::And(..) => TermIndex::And,
    }
}

/// The rules a subject with `index` may match, per priority and in trial order: the rules under `index`, then the rules under `TermIndex::Variable`, each group in declaration order.
/// `Variable` subjects see only the variable-indexed rules.
/// One `Arc` clone is made per candidate; `Counter::RewriteRuleAttempts` counts what the caller does with them (backend.rule.select).
pub(crate) fn applicable_groups(
    theory: &Theory,
    index: &TermIndex,
) -> BTreeMap<u64, Vec<Arc<RewriteRule>>> {
    let _span = measure::algorithm_span(Algorithm::BackendRuleSelect);
    let mut groups = BTreeMap::new();
    let covered = if index == &TermIndex::Variable {
        vec![index]
    } else {
        vec![index, &TermIndex::Variable]
    };
    for covered in covered {
        if let Some(found) = theory.get(covered) {
            for (priority, rules) in found {
                groups
                    .entry(*priority)
                    .or_insert_with(Vec::new)
                    .extend(rules.iter().cloned());
            }
        }
    }
    groups
}

/// Rewrite candidates in priority order: the rules stored under the buckets `subject` offers
/// (`SubjectKey::buckets`: a subject whose root is fixed sees its own bucket and `Variable`, any
/// other subject every bucket), in bucket order within a priority, each filtered by the cell keys.
///
/// The function receives the subject's keys and no term, so whether the subject's root is fixed
/// is read only from the key [`subject_index`] built; handing it the term and a rule-side index
/// does not compile:
///
/// ```compile_fail
/// use k_rust_backend::{
///     definition::BackendDefinition,
///     rule::{applicable_rewrite_groups, rule_index},
///     term::Term,
/// };
/// fn select(definition: &BackendDefinition, term: &Term) -> usize {
///     applicable_rewrite_groups(definition, term, &rule_index(definition, term)).len()
/// }
/// ```
///
/// ```
/// use k_rust_backend::{
///     definition::BackendDefinition,
///     rule::{applicable_rewrite_groups, subject_index},
///     term::Term,
/// };
/// fn select(definition: &BackendDefinition, term: &Term) -> usize {
///     applicable_rewrite_groups(definition, &subject_index(definition, term)).len()
/// }
/// ```
///
/// A rule's index is not a subject's key either:
///
/// ```compile_fail
/// use k_rust_backend::{
///     definition::BackendDefinition,
///     rule::{applicable_rewrite_groups, rule_index},
///     term::Term,
/// };
/// fn select(definition: &BackendDefinition, term: &Term) -> usize {
///     applicable_rewrite_groups(definition, &rule_index(definition, term)).len()
/// }
/// ```
#[deny(clippy::wildcard_enum_match_arm)]
pub fn applicable_rewrite_groups(
    definition: &BackendDefinition,
    subject: &SubjectKey,
) -> BTreeMap<u64, Vec<Arc<RewriteRule>>> {
    let _span = measure::algorithm_span(Algorithm::BackendRuleSelect);
    let theory = definition.rewrite_theory();
    let mut groups = BTreeMap::new();
    for covered in subject.buckets(theory) {
        if let Some(found) = theory.get(covered) {
            for (priority, rules) in found {
                groups.entry(*priority).or_insert_with(Vec::new).extend(
                    rules
                        .iter()
                        .filter(|stored| stored.index.covers(subject))
                        .map(|stored| stored.rule.clone()),
                );
            }
        }
    }
    groups
}

/// A standalone constrained pattern (a request, a search pattern), which has no condition slot:
/// every predicate of it is read as written ([`PredicateReading::Written`]).
pub(crate) fn internalize_rule_pattern(
    definition: &BackendDefinition,
    pattern: &kore::Pattern,
    sort_parameters: &[Name],
    injection_role: UnlicensedInjectionSite,
) -> Result<(Term, Vec<Predicate>), DefinitionError> {
    internalize_side(
        definition,
        pattern,
        sort_parameters,
        injection_role,
        ConditionSlot::None,
        PredicateReading::Written,
    )
}

/// One side of an axiom or a claim (or a standalone pattern, with [`ConditionSlot::None`]),
/// with its condition `slot` read as a frontend's condition and every other predicate with
/// `reading` ([`PredicateReading::Written`], or [`PredicateReading::Unchecked`] for a claim
/// already refused).
pub(crate) fn internalize_side(
    definition: &BackendDefinition,
    pattern: &kore::Pattern,
    sort_parameters: &[Name],
    injection_role: UnlicensedInjectionSite,
    slot: ConditionSlot,
    reading: PredicateReading,
) -> Result<(Term, Vec<Predicate>), DefinitionError> {
    internalize_rule_pattern_with_position(
        definition,
        pattern,
        sort_parameters,
        injection_role,
        None,
        slot,
        reading,
    )
}

fn internalize_rule_pattern_with_position(
    definition: &BackendDefinition,
    pattern: &kore::Pattern,
    sort_parameters: &[Name],
    injection_role: UnlicensedInjectionSite,
    defer_written_conditions_for: Option<(&RuleAttributes, &SentenceKey)>,
    slot: ConditionSlot,
    reading: PredicateReading,
) -> Result<(Term, Vec<Predicate>), DefinitionError> {
    if contains_term_or(pattern) {
        return Err(DefinitionError::RulePattern(
            RulePatternError::TermDisjunction,
        ));
    }
    let components = side_components(pattern, slot);
    // A non-term component of a side with a term is conjoined to that term; a side with no term
    // is a predicate, refused below as no term (`MissingTerm`) or read as one by the caller.
    let conjoined = components
        .iter()
        .any(|(component, _)| is_term_pattern(component));
    let mut terms = Vec::new();
    let mut predicates = Vec::new();
    // The written conditions of a rewrite's left-hand side, each with whether it is the slot.
    let mut deferred_predicates = Vec::new();
    for (component, in_slot) in components {
        if is_term_pattern(component) {
            let mut floated = Vec::new();
            terms.push(definition.internalize_term_collecting(
                component,
                sort_parameters,
                injection_role,
                &mut predicates,
                defer_written_conditions_for.map(|_| &mut floated),
                reading,
            )?);
            deferred_predicates.extend(floated.into_iter().map(|predicate| (predicate, false)));
        } else if defer_written_conditions_for.is_some() {
            deferred_predicates.push((component.clone(), in_slot));
        } else {
            predicates.extend(internalize_component(
                definition,
                component,
                sort_parameters,
                injection_role,
                in_slot,
                conjoined,
                reading,
            )?);
        }
    }
    // A dead matched term is discarded before any written condition is internalized.
    for (predicate, in_slot) in deferred_predicates {
        let (attributes, sentence) =
            defer_written_conditions_for.expect("written conditions were deferred");
        if negates_configuration(&predicate) {
            return Err(DefinitionError::RulePattern(
                RulePatternError::NegatedConfiguration {
                    axiom: attributes.written_name(str::to_owned),
                    sentence: Box::new(sentence.clone()),
                },
            ));
        }
        predicates.extend(
            internalize_component(
                definition,
                &predicate,
                sort_parameters,
                injection_role,
                in_slot,
                conjoined,
                reading,
            )
            .map_err(|error| located_axiom_error(error, attributes, sentence))?,
        );
    }

    let mut terms = terms.into_iter();
    let Some(mut term) = terms.next() else {
        return Err(DefinitionError::RulePattern(RulePatternError::MissingTerm));
    };
    for other in terms {
        term = Term::and(term, other);
    }
    Ok((term, predicates))
}

/// Where a side's condition slot is: the arguments of its root `\and` that a frontend writes
/// beside the author's pattern. Each condition there is `\top`, `\equals{Bool, S}(c, true)`, or
/// `\equals{Bool, S}(true, c)` (pyk's `mlEqualsTrue`), with `c` a Boolean term or a predicate
/// over atoms. The slot shapes are exactly these:
/// - k-rust's compiler (`side_condition`) and the pinned frontend write a rewrite as
///   `\rewrites(\and(L, requires), \and(R, ensures))`, an equation's right-hand side as
///   `\and(R, ensures)`, and a claim as `\implies(\and(requires, L), \and(R, ensures))` under its
///   modality and existentials: the slot is one argument of a two-argument root `\and`;
/// - pyk's `krule_to_kore` writes a rewrite's left-hand side as `\and(L, requires)`, with
///   `requires` one condition or an `\and` of them, and its right-hand side as `R` with no
///   `ensures`, `\and(R, e1)` with one, and `\and(R, e1, …, en)` with one argument per `ensures`
///   conjunct when it has two or more ([`ConditionSlot::RewriteRight`]).
///
/// A rewrite's left-hand side written as a bare term `L`, with no `\and` (a hand-written KORE
/// text), is read at classification as `\and(L, \top)`, the same pattern ([`classify_axiom`]), so
/// it reaches this slot in the first shape above with the condition `\top`.
///
/// pyk also flattens an author's `R #And {P}` into that list of arguments, so in its output an
/// author's condition and the frontend's are not told apart: both are read as a condition. An
/// author's encoding-shaped `{C #Equals true}` there has the bytes of a frontend's condition and
/// is read as `C`, which is not its meaning when `C` is a connective over terms; only a frontend
/// can refuse it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ConditionSlot {
    /// No slot: a standalone pattern, or a hand-written side of another shape.
    None,
    /// The first argument of a two-argument root `\and` (a claim's left-hand side).
    First,
    /// The last argument of a two-argument root `\and` (a rewrite's left-hand side, an equation's
    /// and a claim's right-hand side).
    Last,
    /// As [`Self::Last`], and every argument after the first of a root `\and` with three or more
    /// arguments whose first argument is a term (a rewrite's right-hand side).
    RewriteRight,
}

impl ConditionSlot {
    /// Whether argument `index` of `arguments`, those of a side's root `\and`, is in the slot.
    fn holds(self, arguments: &[kore::Pattern], index: usize) -> bool {
        match (self, arguments.len()) {
            (Self::First, 2) => index == 0,
            (Self::Last | Self::RewriteRight, 2) => index == 1,
            (Self::RewriteRight, 3..) => index > 0 && is_term_pattern(&arguments[0]),
            _ => false,
        }
    }

    /// Whether a side `pattern` has the shape whose slot this is.
    fn fits(self, pattern: &kore::Pattern) -> bool {
        match pattern {
            kore::Pattern::And { arguments, .. } => {
                (0..arguments.len()).any(|index| self.holds(arguments, index))
            }
            _ => false,
        }
    }
}

/// The components of `pattern` (nested `\and` flattened, in written order), each with whether it
/// comes from the condition `slot` of `pattern`'s root `\and`. An argument at the slot is a
/// condition only when it has no term in a predicate position, as every condition a frontend
/// writes there (`\top`, `\equals{Bool, S}(c, true)`, a predicate over such atoms); any other
/// argument there is conjoined to the side's term like the author's pattern.
fn side_components(pattern: &kore::Pattern, slot: ConditionSlot) -> Vec<(&kore::Pattern, bool)> {
    let mut components = Vec::new();
    match pattern {
        kore::Pattern::And { arguments, .. } => {
            for (index, argument) in arguments.iter().enumerate() {
                let in_slot =
                    slot.holds(arguments, index) && !has_term_in_predicate_position(argument);
                let mut flattened = Vec::new();
                flatten_and(argument, &mut flattened);
                components.extend(flattened.into_iter().map(|component| (component, in_slot)));
            }
        }
        _ => components.push((pattern, false)),
    }
    components
}

/// The predicates of `component`, a non-term component of a side: the side's condition slot is
/// read as a frontend's condition ([`PredicateReading::Slot`]); any other component is the
/// author's, and when the side has a term it is conjoined to that term
/// ([`refuse_term_connective`]).
fn internalize_component(
    definition: &BackendDefinition,
    component: &kore::Pattern,
    sort_parameters: &[Name],
    injection_role: UnlicensedInjectionSite,
    in_slot: bool,
    conjoined: bool,
    reading: PredicateReading,
) -> Result<Vec<Predicate>, DefinitionError> {
    let reading = if in_slot && reading != PredicateReading::Unchecked {
        PredicateReading::Slot
    } else {
        if conjoined {
            refuse_term_connective(component, reading)?;
        }
        reading
    };
    internalize_predicates_reading(
        definition,
        component,
        sort_parameters,
        injection_role,
        reading,
    )
}

/// Refuse `condition`, conjoined to a term, when it is a matching-logic connective with a term
/// in a predicate position ([`term_connective`]): conjoined to a term of its sort, such a
/// connective denotes a set of values of that sort (`B #And #Not(true)` is `B` where `B` is
/// `false`), not a condition, and reading its terms as predicates (`t = true`) misreads it.
pub(crate) fn refuse_term_connective(
    condition: &kore::Pattern,
    reading: PredicateReading,
) -> Result<(), DefinitionError> {
    match term_connective(condition) {
        Some(connective) if reading != PredicateReading::Unchecked => Err(
            DefinitionError::RulePattern(RulePatternError::TermConnectiveInConjunction {
                connective,
                axiom: None,
                sentence: None,
            }),
        ),
        _ => Ok(()),
    }
}

/// The predicates of a predicate side `pattern` (a predicate simplification's or a ceil axiom's
/// right-hand side): the first argument of a two-argument root `\and` is the author's, read with
/// `reading`, and the last the frontend's `ensures` slot; any other shape is the author's.
fn internalize_predicate_side(
    definition: &BackendDefinition,
    pattern: &kore::Pattern,
    sort_parameters: &[Name],
    injection_role: UnlicensedInjectionSite,
    reading: PredicateReading,
) -> Result<Vec<Predicate>, DefinitionError> {
    let read = |pattern: &kore::Pattern, reading: PredicateReading| {
        internalize_predicates_reading(
            definition,
            pattern,
            sort_parameters,
            injection_role,
            reading,
        )
    };
    match pattern {
        kore::Pattern::And { arguments, .. } if arguments.len() == 2 => {
            let mut predicates = read(&arguments[0], reading)?;
            predicates.extend(read(&arguments[1], PredicateReading::Slot)?);
            Ok(predicates)
        }
        pattern => read(pattern, reading),
    }
}

/// The predicates of an equation's `requires`, a frontend's condition slot.
fn internalize_requires(
    definition: &BackendDefinition,
    requires: &kore::Pattern,
    sort_parameters: &[Name],
    injection_role: UnlicensedInjectionSite,
) -> Result<Vec<Predicate>, DefinitionError> {
    internalize_predicates_reading(
        definition,
        requires,
        sort_parameters,
        injection_role,
        PredicateReading::Slot,
    )
}

fn internalize_term_rhs(
    definition: &BackendDefinition,
    pattern: &kore::Pattern,
    sort_parameters: &[Name],
    injection_role: UnlicensedInjectionSite,
    slot: ConditionSlot,
    reading: PredicateReading,
) -> Result<(RuleRhs, Vec<Predicate>), DefinitionError> {
    // The split into alternatives keeps a root `\and` and its arity, so each alternative keeps
    // the slot arguments; a side of another shape has no slot.
    let slot = if slot.fits(pattern) {
        slot
    } else {
        ConditionSlot::None
    };
    let side = |pattern: &kore::Pattern| {
        internalize_side(
            definition,
            pattern,
            sort_parameters,
            injection_role,
            slot,
            reading,
        )
    };
    if contains_strict_bottom(pattern) {
        return Ok((RuleRhs::Bottom, Vec::new()));
    }
    let mut components = Vec::new();
    flatten_and(pattern, &mut components);
    if !components.is_empty()
        && components
            .iter()
            .all(|component| matches!(component, kore::Pattern::Top { .. }))
    {
        return Ok((RuleRhs::Top, Vec::new()));
    }
    let alternatives = term_disjuncts(pattern);
    match alternatives.as_slice() {
        [] => Ok((RuleRhs::Bottom, Vec::new())),
        [single] => {
            let (term, predicates) = side(single)?;
            Ok((RuleRhs::Term(term), predicates))
        }
        many => Ok((
            RuleRhs::Disjunction(
                many.iter()
                    .map(|alternative| {
                        let (term, ensures) = side(alternative)?;
                        Ok(RhsAlternative {
                            term,
                            ensures: Condition::new(ensures),
                        })
                    })
                    .collect::<Result<Vec<_>, DefinitionError>>()?,
            ),
            Vec::new(),
        )),
    }
}

fn contains_strict_bottom(pattern: &kore::Pattern) -> bool {
    match pattern {
        kore::Pattern::Bottom { .. } => true,
        kore::Pattern::And { arguments, .. }
        | kore::Pattern::Application { arguments, .. }
        | kore::Pattern::AssociativeApplication { arguments, .. } => {
            arguments.iter().any(contains_strict_bottom)
        }
        _ => false,
    }
}

/// How [`internalize_predicate_reading`], the one reading of KORE as backend predicates on every
/// route, reads a pattern.
///
/// Every reading but [`Self::Unchecked`] reads each connective (`\and`, `\or`, `\not`,
/// `\implies`, `\iff`, `\exists`, `\forall`) as the predicate connective and each atom as
/// written: `\equals` of two terms is their equality; `\equals` of two predicate-shaped
/// operands (no term in a predicate position, [`has_term_in_predicate_position`]) is their
/// `\iff`, since a predicate is all of its sort or empty; and any other `\equals`, whose operand
/// is a term beside a predicate or a connective over terms (a set of values: `B1 ∧ B2` of two
/// Booleans is their intersection, `X = 1 ∨ 2` is `{X} = {1, 2}`), has no reading as a backend
/// predicate and is refused ([`UnstatedDefinedness::TermReadAsPredicate`], located as
/// [`DefinitionError::AxiomReadsTermAsPredicate`] in an axiom).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PredicateReading {
    /// As written, a term in a predicate position being the predicate that it is `true`
    /// ([`Predicate::Term`]), which has a meaning only for a term of sort Bool, so a term of
    /// another sort is refused ([`RulePatternError::NonBoolTermAsPredicate`]). At a `SortBool`
    /// without the hook `BOOL.Bool` the term is read as its equality with the sort's hookless
    /// value `true` ([`Predicate::Equals`]), refused where the sort has no such value
    /// ([`RulePatternError::UnhookedBoolTermWithoutTrue`]).
    Written,
    /// A frontend's condition slot ([`ConditionSlot`], an equation's `requires`): as
    /// [`Self::Written`], and an `\equals{Bool, R}(P, true)` with `P` not a term (as k-rust's
    /// compiler and the pinned frontend write it), or `\equals{Bool, R}(true, P)` (as pyk's
    /// `mlEqualsTrue` writes it), `true` being `\dv{Bool}("true")`, reached from the slot's root
    /// through connectives only, is the encoding of the condition "`P` holds", read as the `\iff`
    /// of `P` and `true = true`, that is `P`. `P` itself is read [`Self::Written`]: an `\equals(P', true)` inside it is the
    /// author's.
    Slot,
    /// The sides of a predicate simplification whose left-hand side conjoins terms
    /// (`t1 #And t2 => t3`, [`is_term_conjunction`]): as [`Self::Written`], with a term of any
    /// sort as a conjunct of the term-level conjunction being rewritten ([`Predicate::Term`]).
    Conjunct,
    /// With no refusal: every `\equals` with an operand that is not a term is the `\iff` of its
    /// operands, every term in a predicate position is [`Predicate::Term`], and no condition
    /// conjoined to a term is refused. Only for the sides of a claim already marked unstated
    /// ([`crate::claim::ReachabilityClaim::unstated`]), which is never proven or applied, so
    /// that it keeps its structure.
    Unchecked,
}

/// Whether `pattern` is a conjunction (`\and`, nested or not) of term patterns and `\top`, with
/// at least one term: a term-level conjunction, which a simplification with it as its left-hand
/// side rewrites.
fn is_term_conjunction(pattern: &kore::Pattern) -> bool {
    fn conjuncts(pattern: &kore::Pattern, terms: &mut bool) -> bool {
        match pattern {
            kore::Pattern::And { arguments, .. } => {
                arguments.iter().all(|argument| conjuncts(argument, terms))
            }
            kore::Pattern::Top { .. } => true,
            pattern if is_term_pattern(pattern) => {
                *terms = true;
                true
            }
            _ => false,
        }
    }
    let mut terms = false;
    matches!(pattern, kore::Pattern::And { .. }) && conjuncts(pattern, &mut terms) && terms
}

fn internalize_predicates_reading(
    definition: &BackendDefinition,
    pattern: &kore::Pattern,
    sort_parameters: &[Name],
    injection_role: UnlicensedInjectionSite,
    reading: PredicateReading,
) -> Result<Vec<Predicate>, DefinitionError> {
    let predicate = |pattern: &kore::Pattern| {
        internalize_predicate_reading(
            definition,
            pattern,
            sort_parameters,
            injection_role,
            reading,
        )
    };
    match pattern {
        kore::Pattern::Top { .. } => Ok(Vec::new()),
        kore::Pattern::Bottom { .. } => Ok(vec![Predicate::False]),
        kore::Pattern::And { arguments, .. } => arguments
            .iter()
            .map(|argument| {
                internalize_predicates_reading(
                    definition,
                    argument,
                    sort_parameters,
                    injection_role,
                    reading,
                )
            })
            .collect::<Result<Vec<_>, _>>()
            .map(|predicates| predicates.into_iter().flatten().collect()),
        kore::Pattern::Or { arguments, .. } => Ok(vec![Predicate::Or(
            (arguments
                .iter()
                .map(predicate)
                .collect::<Result<Vec<_>, _>>()?)
            .into(),
        )]),
        _ => Ok(vec![predicate(pattern)?]),
    }
}

pub(crate) fn internalize_predicate(
    definition: &BackendDefinition,
    pattern: &kore::Pattern,
    sort_parameters: &[Name],
    injection_role: UnlicensedInjectionSite,
) -> Result<Predicate, DefinitionError> {
    internalize_predicate_reading(
        definition,
        pattern,
        sort_parameters,
        injection_role,
        PredicateReading::Written,
    )
}

/// The one reading of a KORE pattern as a backend predicate ([`PredicateReading`]), which every
/// route reaches: the conditions of axioms and claims, the non-term conjuncts of their sides and
/// of term-level conjunctions, and every predicate of a request.
pub(crate) fn internalize_predicate_reading(
    definition: &BackendDefinition,
    pattern: &kore::Pattern,
    sort_parameters: &[Name],
    injection_role: UnlicensedInjectionSite,
    reading: PredicateReading,
) -> Result<Predicate, DefinitionError> {
    let term = |pattern: &kore::Pattern| {
        definition.internalize_term_with_validation(pattern, sort_parameters, injection_role)
    };
    let predicate = |pattern: &kore::Pattern| {
        internalize_predicate_reading(
            definition,
            pattern,
            sort_parameters,
            injection_role,
            reading,
        )
    };
    // Below an `\equals` no equality is a slot's encoding.
    let operand = |pattern: &kore::Pattern| {
        let reading = match reading {
            PredicateReading::Slot => PredicateReading::Written,
            reading => reading,
        };
        internalize_predicate_reading(
            definition,
            pattern,
            sort_parameters,
            injection_role,
            reading,
        )
    };
    // The written form of an absence is the absence (`Absence`), except in the left-hand side
    // of a predicate simplification, which is matched as written: there a `\ceil` of a set
    // also matches a set with more elements than the atom has.
    let reads_absence = injection_role != UnlicensedInjectionSite::InAxiomMatched;
    match pattern {
        kore::Pattern::Top { .. } => Ok(Predicate::True),
        kore::Pattern::Bottom { .. } => Ok(Predicate::False),
        kore::Pattern::Equals { left, right, .. }
            if is_term_pattern(left) && is_term_pattern(right) =>
        {
            Ok(Predicate::Equals(term(left)?, term(right)?))
        }
        kore::Pattern::Equals { left, right, .. }
            if reading == PredicateReading::Unchecked
                || (reading == PredicateReading::Slot && is_condition_encoding(left, right))
                || (!has_term_in_predicate_position(left)
                    && !has_term_in_predicate_position(right)) =>
        {
            Ok(Predicate::Iff(
                Arc::new(operand(left)?),
                Arc::new(operand(right)?),
            ))
        }
        kore::Pattern::Equals { .. } => Err(DefinitionError::UnstatedDefinedness(
            UnstatedDefinedness::TermReadAsPredicate,
        )),
        kore::Pattern::Ceil { argument, .. } => {
            let argument = term(argument)?;
            Ok(match Absence::from_ceil(&argument) {
                Some(absence) if reads_absence => Predicate::Absent(absence),
                _ => Predicate::Ceil(argument),
            })
        }
        kore::Pattern::Floor { argument, .. } => Ok(Predicate::Floor(term(argument)?)),
        kore::Pattern::In { left, right, .. } => {
            let left = term(left)?;
            match term(right) {
                Err(DefinitionError::NotSubsort { .. })
                    if injection_role == UnlicensedInjectionSite::InAxiom =>
                {
                    Ok(Predicate::False)
                }
                right => Ok(Predicate::In(left, right?)),
            }
        }
        kore::Pattern::Not { argument, .. } => Ok(Predicate::Not(Arc::new(predicate(argument)?))),
        kore::Pattern::And { arguments, .. } => Ok(Predicate::And(
            (arguments
                .iter()
                .map(predicate)
                .collect::<Result<Vec<_>, _>>()?)
            .into(),
        )),
        kore::Pattern::Or { arguments, .. } => Ok(Predicate::Or(
            (arguments
                .iter()
                .map(predicate)
                .collect::<Result<Vec<_>, _>>()?)
            .into(),
        )),
        kore::Pattern::Implies { left, right, .. } => Ok(Predicate::Implies(
            Arc::new(predicate(left)?),
            Arc::new(predicate(right)?),
        )),
        kore::Pattern::Iff { left, right, .. } => Ok(Predicate::Iff(
            Arc::new(predicate(left)?),
            Arc::new(predicate(right)?),
        )),
        kore::Pattern::Exists { variable, body, .. } => {
            let variable = definition.internalize_variable(variable, sort_parameters)?;
            let body = predicate(body)?;
            Ok(match Absence::from_bound_ceil(&variable, &body) {
                Some(absence) if reads_absence => Predicate::Absent(absence),
                _ => Predicate::Exists(variable, Arc::new(body)),
            })
        }
        kore::Pattern::Forall { variable, body, .. } => Ok(Predicate::Forall(
            definition.internalize_variable(variable, sort_parameters)?,
            Arc::new(predicate(body)?),
        )),
        // A term read as a predicate states that it is `true`. At a sort the definition hooks
        // `BOOL.Bool` that `true` is the Boolean (kk:t405-hook-attribute D), and the predicate is
        // `Predicate::Term`. At a `SortBool` declared without the hook, `true` is the sort's
        // domain value of that text, a value with no hook, and the predicate is read as written:
        // the equality of the term and that value, an equality of hookless values, which holds
        // by identity and is otherwise left to the equality's own reading. A `SortBool` that
        // declares no domain values has no such value, so the term states nothing there, and a
        // term of any other sort says nothing as a predicate. The readings that take a term of
        // any sort as a conjunct (`Conjunct`, `Unchecked`) keep it as `Predicate::Term` at every
        // sort, an unhooked `SortBool` included, whose truth only a Boolean decides
        // (`rewrite::predicates::bool_term_truth`): no text of an unhooked `SortBool` is read
        // there as the Boolean `false` or `true`.
        pattern if is_term_pattern(pattern) => {
            let term = term(pattern)?;
            let sort = term.sort();
            let any_sort = matches!(
                reading,
                PredicateReading::Conjunct | PredicateReading::Unchecked
            );
            if any_sort || definition.reads_as(&sort, crate::term::DomainKind::Bool) {
                return Ok(Predicate::Term(term));
            }
            if !sort.is_builtin(k_rust_kore::names::BuiltinSort::Bool) {
                return Err(DefinitionError::RulePattern(
                    RulePatternError::NonBoolTermAsPredicate {
                        sort: Box::new(crate::externalize::sort(&sort)),
                        axiom: None,
                        sentence: None,
                    },
                ));
            }
            let truth = kore::Pattern::DomainValue {
                sort: crate::externalize::sort(&sort),
                value: "true".into(),
            };
            match definition.internalize_term_with_validation(
                &truth,
                sort_parameters,
                injection_role,
            ) {
                Ok(truth) => Ok(Predicate::Equals(term, truth)),
                Err(DefinitionError::SortWithoutDomainValues { .. }) => Err(
                    DefinitionError::RulePattern(RulePatternError::UnhookedBoolTermWithoutTrue {
                        axiom: None,
                        sentence: None,
                    }),
                ),
                Err(error) => Err(error),
            }
        }
        kore::Pattern::Next { .. } => Err(DefinitionError::RulePattern(
            RulePatternError::UnsupportedPredicate("next"),
        )),
        kore::Pattern::Rewrites { .. } => Err(DefinitionError::RulePattern(
            RulePatternError::UnsupportedPredicate("rewrites"),
        )),
        kore::Pattern::Mu { .. } => Err(DefinitionError::RulePattern(
            RulePatternError::UnsupportedPredicate("mu"),
        )),
        kore::Pattern::Nu { .. } => Err(DefinitionError::RulePattern(
            RulePatternError::UnsupportedPredicate("nu"),
        )),
        kore::Pattern::AssociativeApplication { .. } => unreachable!(),
        kore::Pattern::String(_)
        | kore::Pattern::Variable(_)
        | kore::Pattern::Application { .. }
        | kore::Pattern::DomainValue { .. } => unreachable!(),
    }
}

/// The predicate part of a get-model request: its atoms (`\equals`, `\ceil`, `\floor`, `\in`, read
/// by [`internalize_predicate`]) under the connectives it is built from, with the term conjuncts
/// of each conjunction in a positive position dropped: the top `\and`, and an `\and` reached
/// from it through `\or`, `\exists` and the right operand of `\implies` only. There `t ∧ φ` is
/// nonempty only where `φ` is (`∃X.(t ∧ φ)` only where `∃X.φ`, `φ1 → (t ∧ φ2)` only where
/// `¬φ1 ∨ φ2`), so a model of the predicate part is one of the pattern wherever `t` is defined.
/// `None` when the pattern has no predicate part, or when a term stands below `\not`, `\forall`,
/// `\iff` or the left operand of `\implies`, where the complement of `t ∧ φ` is not the
/// complement of `φ` (`\not(X ∧ X = true)` at sort Bool is not `X ≠ true`).
pub(crate) fn internalize_model_predicate(
    definition: &BackendDefinition,
    pattern: &kore::Pattern,
    sort_parameters: &[Name],
    injection_role: UnlicensedInjectionSite,
) -> Result<Option<Predicate>, DefinitionError> {
    internalize_model_predicate_below(definition, pattern, sort_parameters, injection_role, false)
}

/// [`internalize_model_predicate`] of `pattern`, with `strict` when `pattern` is below `\not`,
/// `\forall`, `\iff` or the left operand of `\implies`, where no term may be dropped.
fn internalize_model_predicate_below(
    definition: &BackendDefinition,
    pattern: &kore::Pattern,
    sort_parameters: &[Name],
    injection_role: UnlicensedInjectionSite,
    strict: bool,
) -> Result<Option<Predicate>, DefinitionError> {
    let recurse = |pattern: &kore::Pattern, strict: bool| {
        internalize_model_predicate_below(
            definition,
            pattern,
            sort_parameters,
            injection_role,
            strict,
        )
    };
    Ok(match pattern {
        kore::Pattern::Equals { .. }
        | kore::Pattern::Ceil { .. }
        | kore::Pattern::Floor { .. }
        | kore::Pattern::In { .. } => Some(internalize_predicate(
            definition,
            pattern,
            sort_parameters,
            injection_role,
        )?),
        kore::Pattern::And { arguments, .. } => {
            let predicates = arguments
                .iter()
                .map(|argument| recurse(argument, strict))
                .collect::<Result<Vec<_>, _>>()?;
            if strict && predicates.iter().any(Option::is_none) {
                None
            } else {
                let predicates = predicates.into_iter().flatten().collect::<Vec<_>>();
                (!predicates.is_empty()).then_some(Predicate::And(predicates.into()))
            }
        }
        kore::Pattern::Or { arguments, .. } => {
            let predicates = arguments
                .iter()
                .map(|argument| recurse(argument, strict))
                .collect::<Result<Option<Vec<_>>, _>>()?;
            predicates.map(|predicates| Predicate::Or(predicates.into()))
        }
        kore::Pattern::Not { argument, .. } => {
            recurse(argument, true)?.map(|inner| Predicate::Not(Arc::new(inner)))
        }
        kore::Pattern::Implies { left, right, .. } => {
            match (recurse(left, true)?, recurse(right, strict)?) {
                (Some(left), Some(right)) => {
                    Some(Predicate::Implies(Arc::new(left), Arc::new(right)))
                }
                _ => None,
            }
        }
        kore::Pattern::Iff { left, right, .. } => {
            match (recurse(left, true)?, recurse(right, true)?) {
                (Some(left), Some(right)) => Some(Predicate::Iff(Arc::new(left), Arc::new(right))),
                _ => None,
            }
        }
        kore::Pattern::Exists { variable, body, .. } => recurse(body, strict)?
            .map(|inner| {
                definition
                    .internalize_variable(variable, sort_parameters)
                    .map(|variable| Predicate::Exists(variable, Arc::new(inner)))
            })
            .transpose()?,
        kore::Pattern::Forall { variable, body, .. } => recurse(body, true)?
            .map(|inner| {
                definition
                    .internalize_variable(variable, sort_parameters)
                    .map(|variable| Predicate::Forall(variable, Arc::new(inner)))
            })
            .transpose()?,
        _ => None,
    })
}

pub(crate) fn flatten_and<'a>(pattern: &'a kore::Pattern, output: &mut Vec<&'a kore::Pattern>) {
    if let kore::Pattern::And { arguments, .. } = pattern {
        for argument in arguments {
            flatten_and(argument, output);
        }
    } else {
        output.push(pattern);
    }
}

/// Whether `component` is `\not(φ)` with a term pattern in a predicate position of `φ`
/// ([`has_term_in_predicate_position`]), so a negated predicate such as `\not(\equals(..))` is
/// not one.
fn negates_configuration(component: &kore::Pattern) -> bool {
    matches!(component, kore::Pattern::Not { argument, .. } if has_term_in_predicate_position(argument))
}

/// The connective of `component` when it is a matching-logic connective with a term pattern in a
/// predicate position ([`has_term_in_predicate_position`]), so a connective over terms (such as
/// `\implies{SortInt{}}(3, 4)`) rather than over predicates (such as `\not(\equals(..))`).
pub(crate) fn term_connective(component: &kore::Pattern) -> Option<&'static str> {
    let connective = match component {
        kore::Pattern::Not { .. } => "not",
        kore::Pattern::And { .. } => "and",
        kore::Pattern::Or { .. } => "or",
        kore::Pattern::Implies { .. } => "implies",
        kore::Pattern::Iff { .. } => "iff",
        kore::Pattern::Exists { .. } => "exists",
        kore::Pattern::Forall { .. } => "forall",
        _ => return None,
    };
    has_term_in_predicate_position(component).then_some(connective)
}

/// Whether `\equals(left, right)` is a frontend's encoding of the condition "`P` holds": one
/// operand `\dv{SortBool{}}("true")` and the other not a term, `true` on the right as k-rust's
/// compiler and the pinned frontend write it, or on the left as pyk's `mlEqualsTrue` writes it.
///
/// The encoding is read as the `\iff` of `P` and `true` read as a predicate, which needs no hook:
/// at a `SortBool` hooked `BOOL.Bool` that is `true = true` of the Boolean, and at a `SortBool`
/// without the hook it is the equality of the hookless value `true` with itself
/// (`internalize_predicate_reading`), which holds by identity; either way the `\iff` is `P`.
fn is_condition_encoding(left: &kore::Pattern, right: &kore::Pattern) -> bool {
    encoded_condition(left, right).is_some()
}

/// The condition `P` of `\equals(left, right)` where that is a frontend's encoding of "`P`
/// holds" ([`is_condition_encoding`]), `None` elsewhere.
fn encoded_condition<'p>(
    left: &'p kore::Pattern,
    right: &'p kore::Pattern,
) -> Option<&'p kore::Pattern> {
    let is_true = |pattern: &kore::Pattern| {
        matches!(
            pattern,
            kore::Pattern::DomainValue {
                sort: kore::Sort::Application { name, arguments },
                value,
            } if name == "SortBool" && arguments.is_empty() && value.as_utf8().ok() == Some("true")
        )
    };
    if is_true(right) && !is_term_pattern(left) {
        Some(left)
    } else if is_true(left) && !is_term_pattern(right) {
        Some(right)
    } else {
        None
    }
}

/// The registry rows a rewrite rule's `requires` reads where its condition slot encodes a
/// condition `P` as `\equals{Bool, S}(P, true)`, `P` not a term, and krust reads the encoding as
/// "`P` holds" ([`PredicateReading::Slot`]), that is, as holding where `true` is among the values
/// `P` denotes. The written equality holds where `P` denotes `true` and nothing else. The two
/// agree where `P` denotes at most one value ([`denotes_at_most_one_value`]); where `P` may
/// denote two, `true` and `false`, the slot's reading is the reading `can-evaluate-to-true` of:
///
/// - `requires-predicate-at-bool` (kk:t307-req-predicate-at-bool), where `P` has no term in a
///   predicate position: a predicate at Bool, which denotes nothing or the whole of Bool, so the
///   written equality holds nowhere and the slot's reading wherever `P` holds;
/// - `requires-of-several-values-or` (kk:t125-req-or), where `P` is a connective with a term in a
///   predicate position (`\or(X >Int 0, X <Int -5)`, which denotes `true` and `false` where
///   exactly one comparison holds).
///
/// A rewrite step reads these rows only where the rule applies by the slot's reading
/// (`rewrite::apply::requires_reading_answer`): where `P` is refuted, neither reading holds. A
/// term equation's `requires` is the same slot ([`equation_requires_reads`]), and an attempt of
/// it reads them where its `requires` is decided to hold, or, for an encoding in a position that
/// is not positive, decided either way (`simplify::requires_reading_verdict`). A claim's
/// `requires`, the left-hand side's first slot ([`condition_slot_reads`]), selects the claim's
/// instances, so a proof of it reads them at its start, and an application of it as a
/// circularity wherever its match does not fail (`claim::ReachabilityClaim::requires_reads`);
/// its `ensures`, each right-hand disjunct's last slot, states its destination, so a proof's
/// leaf reads them where its outcome rests on the destination
/// (`claim::ReachabilityClaim::ensures_reads`).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct RequiresReads {
    /// An encoding of a predicate at Bool (`requires-predicate-at-bool`).
    pub predicate_at_bool: bool,
    /// An encoding of a connective over terms that may denote several values
    /// (`requires-of-several-values-or`).
    pub several_values: bool,
    /// Whether one of those encodings stands in a position that is not positive: under a
    /// `\not`, in an `\implies`' premise, or under an `\iff`. There the written equality's
    /// failing makes the `requires` hold where the slot's reading may refute it, so an attempt
    /// rests on the rows whatever it decides of its `requires`, not only where the rule applies.
    pub negative: bool,
}

impl RequiresReads {
    /// Whether the `requires` reads a row.
    #[must_use]
    pub fn any(self) -> bool {
        self.predicate_at_bool || self.several_values
    }

    /// The rows either of `self` and `other` reads, an encoding in a position that is not
    /// positive in either being one in the union.
    #[must_use]
    pub fn union(self, other: Self) -> Self {
        Self {
            predicate_at_bool: self.predicate_at_bool || other.predicate_at_bool,
            several_values: self.several_values || other.several_values,
            negative: self.negative || other.negative,
        }
    }

    /// The readings a step or an attempt resting on these rows takes: each row's default,
    /// `can-evaluate-to-true` (a `requires` holds where `true` is among the values it denotes),
    /// which is what the condition slot's reading of `\equals{Bool, S}(P, true)` as "`P` holds"
    /// gives, each with its point; empty where it reads none.
    #[must_use]
    pub(crate) fn readings(
        self,
    ) -> Vec<(
        crate::open_point::OpenPoint,
        crate::open_point::ParameterReading,
    )> {
        use crate::open_point::{CAN_EVALUATE_TO_TRUE, OpenPoint, ParameterReading};
        [
            (
                self.several_values,
                OpenPoint::REQUIRES_OF_SEVERAL_VALUES_OR,
            ),
            (
                self.predicate_at_bool,
                OpenPoint::REQUIRES_PREDICATE_AT_BOOL,
            ),
        ]
        .into_iter()
        .filter(|&(read, _)| read)
        .map(|(_, point)| (point, ParameterReading::of(point, CAN_EVALUATE_TO_TRUE)))
        .collect()
    }

    /// Whether a decision that such a `requires` holds (`holds`) or is refuted rests on these
    /// rows. A decision that it holds rests on every row it reads: the slot's reading holds
    /// wherever `true` is among `P`'s values, the written equality only where `P` denotes `true`
    /// alone. A refutation rests on them only for an encoding in a position that is not positive
    /// ([`Self::negative`]): of a positive one it refutes the written equality too, which holds
    /// only where the slot's reading does.
    #[must_use]
    pub fn decision_rests_on_rows(self, holds: bool) -> bool {
        if holds { self.any() } else { self.negative }
    }

    /// How work answers these rows where it has decided such a `requires` to hold (`holds`) or
    /// to be refuted, with the point of the first row it reads; `None` where the decision rests
    /// on none ([`Self::decision_rests_on_rows`]).
    pub(crate) fn answer(
        self,
        holds: bool,
    ) -> Option<(crate::open_point::OpenPoint, crate::open_point::Answer)> {
        if !self.decision_rests_on_rows(holds) {
            return None;
        }
        let readings = self.readings();
        let &(point, _) = readings.first()?;
        let readings: Vec<_> = readings.iter().map(|&(_, reading)| reading).collect();
        Some((point, crate::open_point::answer(point, &readings)))
    }

    /// Whether a symbolic statement of such a `requires` as "`P` holds" (a fact the solver is
    /// given under it) takes these rows' readings ([`crate::open_point::decides_symbolically`]):
    /// always where it reads none; in a default-mode scope, which records them; and nowhere
    /// else, where the statement is left out, which only weakens what is known and holds in
    /// every reading. The fact rests on every row the `requires` reads, whatever their
    /// positions, since the slot's reading and the written equality part on the antecedent.
    #[cfg(any(feature = "z3", test))]
    pub(crate) fn stated_symbolically(self) -> bool {
        self.readings().into_iter().all(|(point, reading)| {
            crate::open_point::decides_symbolically(point, &[Some(reading.reading)])
        })
    }
}

/// [`RequiresReads`] of a rewrite rule's left-hand side `lhs`, from its condition slot
/// ([`ConditionSlot::Last`], [`side_components`]) as the load reads it.
fn requires_slot_reads(lhs: &kore::Pattern) -> RequiresReads {
    condition_slot_reads(lhs, ConditionSlot::Last)
}

/// [`RequiresReads`] of a side `side` whose condition slot is `slot`, as [`internalize_side`]
/// reads that slot with [`PredicateReading::Slot`] (a rewrite rule's left-hand side at
/// [`ConditionSlot::Last`], a claim's at [`ConditionSlot::First`]).
pub(crate) fn condition_slot_reads(side: &kore::Pattern, slot: ConditionSlot) -> RequiresReads {
    let mut reads = RequiresReads::default();
    for (component, in_slot) in side_components(side, slot) {
        if in_slot {
            visit_condition_encodings(component, true, &mut reads);
        }
    }
    reads
}

/// Note in `reads` each encoding [`PredicateReading::Slot`] reads as "`P` holds" in `pattern`,
/// reached from the slot's root through connectives only, `positive` saying whether `pattern`
/// stands in a positive position.
fn visit_condition_encodings(pattern: &kore::Pattern, positive: bool, reads: &mut RequiresReads) {
    match pattern {
        kore::Pattern::Equals { left, right, .. }
            if !(is_term_pattern(left) && is_term_pattern(right)) =>
        {
            let Some(condition) = encoded_condition(left, right) else {
                return;
            };
            // `#Not(B)` of a term `B` is ruled (kk:t235-req-not-term, settled): the condition
            // holds exactly where `B` denotes `false`, no point of these rows.
            if denotes_at_most_one_value(condition)
                || matches!(condition, kore::Pattern::Not { argument, .. } if is_term_pattern(argument))
            {
                return;
            }
            if has_term_in_predicate_position(condition) {
                reads.several_values = true;
            } else {
                reads.predicate_at_bool = true;
            }
            reads.negative |= !positive;
        }
        kore::Pattern::Not { argument, .. } => visit_condition_encodings(argument, false, reads),
        kore::Pattern::And { arguments, .. } | kore::Pattern::Or { arguments, .. } => {
            for argument in arguments {
                visit_condition_encodings(argument, positive, reads);
            }
        }
        kore::Pattern::Implies { left, right, .. } => {
            visit_condition_encodings(left, false, reads);
            visit_condition_encodings(right, positive, reads);
        }
        kore::Pattern::Iff { left, right, .. } => {
            visit_condition_encodings(left, false, reads);
            visit_condition_encodings(right, false, reads);
        }
        kore::Pattern::Exists { body, .. } | kore::Pattern::Forall { body, .. } => {
            visit_condition_encodings(body, positive, reads);
        }
        _ => {}
    }
}

/// Whether `pattern`, read at Bool, denotes at most one value at every valuation: a term, or an
/// `\and` with such an argument (an intersection with a set of at most one value). A term here is
/// what [`is_term_pattern`] accepts, as the slot reads it; an alias application or a set variable,
/// which may denote more, is taken as one too and reads no row (not yet covered).
fn denotes_at_most_one_value(pattern: &kore::Pattern) -> bool {
    is_term_pattern(pattern)
        || matches!(pattern, kore::Pattern::And { arguments, .. }
            if arguments.iter().any(denotes_at_most_one_value))
}

/// Whether `pattern` has a term pattern in a predicate position: `pattern` itself, or reached
/// through `\not`, `\and`, `\or`, `\implies`, `\iff`, `\exists` and `\forall`. The arguments
/// of `\equals`, `\ceil`, `\floor` and `\in` are in term position. Such a pattern denotes a set
/// of configurations rather than only `\top` or `\bottom`. An alias application counts as a term,
/// whatever its body.
pub(crate) fn has_term_in_predicate_position(pattern: &kore::Pattern) -> bool {
    has_term_in_predicate_position_with(pattern, &mut |_| true)
}

/// As [`has_term_in_predicate_position`], with `application` deciding whether an application
/// in predicate position counts as a term, so a caller that knows what an alias application
/// denotes can say so.
pub(crate) fn has_term_in_predicate_position_with<'p>(
    pattern: &'p kore::Pattern,
    application: &mut dyn FnMut(&'p kore::Pattern) -> bool,
) -> bool {
    match pattern {
        kore::Pattern::Application { .. } => application(pattern),
        kore::Pattern::String(_)
        | kore::Pattern::Variable(_)
        | kore::Pattern::DomainValue { .. }
        | kore::Pattern::AssociativeApplication { .. } => true,
        kore::Pattern::Not { argument, .. } => {
            has_term_in_predicate_position_with(argument, application)
        }
        kore::Pattern::And { arguments, .. } | kore::Pattern::Or { arguments, .. } => arguments
            .iter()
            .any(|argument| has_term_in_predicate_position_with(argument, application)),
        kore::Pattern::Implies { left, right, .. } | kore::Pattern::Iff { left, right, .. } => {
            has_term_in_predicate_position_with(left, application)
                || has_term_in_predicate_position_with(right, application)
        }
        kore::Pattern::Exists { body, .. } | kore::Pattern::Forall { body, .. } => {
            has_term_in_predicate_position_with(body, application)
        }
        kore::Pattern::Top { .. }
        | kore::Pattern::Bottom { .. }
        | kore::Pattern::Next { .. }
        | kore::Pattern::Rewrites { .. }
        | kore::Pattern::Mu { .. }
        | kore::Pattern::Nu { .. }
        | kore::Pattern::Ceil { .. }
        | kore::Pattern::Floor { .. }
        | kore::Pattern::Equals { .. }
        | kore::Pattern::In { .. } => false,
    }
}

pub(crate) fn is_term_pattern(pattern: &kore::Pattern) -> bool {
    matches!(
        pattern,
        kore::Pattern::String(_)
            | kore::Pattern::Variable(_)
            | kore::Pattern::Application { .. }
            | kore::Pattern::DomainValue { .. }
            | kore::Pattern::AssociativeApplication { .. }
    )
}

pub(crate) fn contains_term_component(pattern: &kore::Pattern) -> bool {
    match pattern {
        kore::Pattern::String(_)
        | kore::Pattern::Variable(_)
        | kore::Pattern::Application { .. }
        | kore::Pattern::DomainValue { .. }
        | kore::Pattern::AssociativeApplication { .. } => true,
        kore::Pattern::And { arguments, .. } => arguments.iter().any(contains_term_component),
        kore::Pattern::Exists { body, .. } | kore::Pattern::Forall { body, .. } => {
            contains_term_component(body)
        }
        kore::Pattern::Top { .. }
        | kore::Pattern::Bottom { .. }
        | kore::Pattern::Or { .. }
        | kore::Pattern::Not { .. }
        | kore::Pattern::Next { .. }
        | kore::Pattern::Implies { .. }
        | kore::Pattern::Iff { .. }
        | kore::Pattern::Rewrites { .. }
        | kore::Pattern::Mu { .. }
        | kore::Pattern::Nu { .. }
        | kore::Pattern::Ceil { .. }
        | kore::Pattern::Floor { .. }
        | kore::Pattern::Equals { .. }
        | kore::Pattern::In { .. } => false,
    }
}

fn contains_term_or(pattern: &kore::Pattern) -> bool {
    match pattern {
        kore::Pattern::Or { arguments, .. } => arguments.iter().any(contains_term_component),
        kore::Pattern::And { arguments, .. } => arguments.iter().any(contains_term_or),
        kore::Pattern::Application { arguments, .. }
        | kore::Pattern::AssociativeApplication { arguments, .. } => arguments
            .iter()
            .any(|argument| contains_term_or_in_context(argument, true)),
        _ => false,
    }
}

fn contains_term_or_in_context(pattern: &kore::Pattern, inside_term: bool) -> bool {
    match pattern {
        kore::Pattern::Or { arguments, .. } => {
            inside_term || arguments.iter().any(contains_term_component)
        }
        kore::Pattern::And { arguments, .. } => arguments
            .iter()
            .any(|argument| contains_term_or_in_context(argument, inside_term)),
        kore::Pattern::Application { arguments, .. }
        | kore::Pattern::AssociativeApplication { arguments, .. } => arguments
            .iter()
            .any(|argument| contains_term_or_in_context(argument, true)),
        _ => false,
    }
}

pub(crate) fn distribute_term_or(pattern: &kore::Pattern) -> Vec<kore::Pattern> {
    distribute_term_or_with_context(pattern, false)
}

fn distribute_term_or_with_context(
    pattern: &kore::Pattern,
    inside_term: bool,
) -> Vec<kore::Pattern> {
    match pattern {
        kore::Pattern::Or { arguments, .. }
            if inside_term || arguments.iter().any(contains_term_component) =>
        {
            arguments
                .iter()
                .flat_map(|argument| distribute_term_or_with_context(argument, true))
                .collect()
        }
        kore::Pattern::And { sort, arguments } => distribute_arguments(arguments, inside_term)
            .into_iter()
            .map(|arguments| kore::Pattern::And {
                sort: sort.clone(),
                arguments,
            })
            .collect(),
        kore::Pattern::Application { symbol, arguments } => distribute_arguments(arguments, true)
            .into_iter()
            .map(|arguments| kore::Pattern::Application {
                symbol: symbol.clone(),
                arguments,
            })
            .collect(),
        kore::Pattern::AssociativeApplication {
            associativity,
            symbol,
            arguments,
        } => distribute_arguments(arguments, true)
            .into_iter()
            .map(|arguments| kore::Pattern::AssociativeApplication {
                associativity: *associativity,
                symbol: symbol.clone(),
                arguments,
            })
            .collect(),
        _ => vec![pattern.clone()],
    }
}

/// Every choice of one alternative per argument, as argument lists, the first argument's choice
/// varying slowest.
///
/// The choices form a product: for `n` arguments and `C` choices the lists hold `C * n`
/// patterns, and each list is built once from its chosen alternatives, so building them costs
/// that much and no more. When every argument has a single alternative, as in a wide pattern
/// with no disjunction below it, the one list is built by moving the alternatives.
fn distribute_arguments(arguments: &[kore::Pattern], inside_term: bool) -> Vec<Vec<kore::Pattern>> {
    let mut alternatives = arguments
        .iter()
        .map(|argument| distribute_term_or_with_context(argument, inside_term))
        .collect::<Vec<_>>();
    if alternatives.iter().any(Vec::is_empty) {
        return Vec::new();
    }
    if alternatives.iter().all(|choices| choices.len() == 1) {
        return vec![
            alternatives
                .iter_mut()
                .map(|choices| choices.pop().expect("each argument has one alternative"))
                .collect(),
        ];
    }
    let mut combinations = Vec::new();
    // Invariant: `choice[i] < alternatives[i].len()` for every argument `i`, and the list of
    // every choice that precedes `choice`, in the order where the last argument varies fastest,
    // has been pushed once. Each pass pushes the list of `choice` and advances it to its
    // successor, so the loop returns after one pass per choice.
    let mut choice = vec![0_usize; alternatives.len()];
    loop {
        combinations.push(
            choice
                .iter()
                .zip(&alternatives)
                .map(|(&index, choices)| choices[index].clone())
                .collect(),
        );
        let mut position = choice.len();
        loop {
            let Some(previous) = position.checked_sub(1) else {
                return combinations;
            };
            position = previous;
            choice[position] += 1;
            if choice[position] < alternatives[position].len() {
                break;
            }
            choice[position] = 0;
        }
    }
}

pub(crate) fn term_disjuncts(pattern: &kore::Pattern) -> Vec<kore::Pattern> {
    distribute_term_or(pattern)
        .into_iter()
        .filter(|alternative| !matches!(alternative, kore::Pattern::Bottom { .. }))
        .collect()
}

/// One rule of a function or anywhere axiom `requires ∧ ⋀ Xi ∈ Pi → f(X⃗) = rhs` while its
/// binders are read: the left-hand side's bindings of the binders read so far, and the requires
/// and right-hand side with every `Pi` stated in them for its `Xi`.
struct BinderReading<'a> {
    bindings: Substitution,
    requires: Cow<'a, kore::Pattern>,
    rhs: Cow<'a, kore::Pattern>,
}

impl BinderReading<'_> {
    /// This reading with `variable ∈ pattern` read as well (`internal` and `term` are their
    /// internal forms). Where the requires or right-hand side names `variable` (`named`) and
    /// `pattern` denotes at most one element, `variable ∈ pattern` is `variable = pattern`, so
    /// `pattern` is stated for `variable` in them and `term` alone is bound. Where it names
    /// `variable` otherwise, the binding keeps `variable` beside `term`, so matching binds it to
    /// the subject's argument. Where it does not name `variable`, `term` alone is bound.
    fn bind(
        &self,
        variable: &kore::Variable,
        internal: &Variable,
        pattern: &kore::Pattern,
        term: &Term,
        named: bool,
    ) -> Self {
        // The constructor readings `pattern`'s one element owes are asked once both
        // substitutions are made, where the reading takes `variable = pattern` (ruling a8,
        // which sites ask t400 (3)): a substitution that fails relies on no reading.
        let stated = named
            .then(|| crate::rewrite::functional_pattern_owing(term))
            .flatten()
            .and_then(|owed| {
                let requires = self.requires.substitute_free(variable, pattern)?;
                let rhs = self.rhs.substitute_free(variable, pattern)?;
                owed.read().then_some((requires, rhs))
            });
        let mut bindings = self.bindings.clone();
        let (left, requires, rhs) = match stated {
            Some((requires, rhs)) => (term.clone(), Cow::Owned(requires), Cow::Owned(rhs)),
            None => {
                let left = if named {
                    Term::and(term.clone(), Term::variable(internal.clone()))
                } else {
                    term.clone()
                };
                (left, self.requires.clone(), self.rhs.clone())
            }
        };
        bindings.insert(internal.clone(), left);
        Self {
            bindings,
            requires,
            rhs,
        }
    }
}

/// The disjuncts of a function equation's argument binder `Xi ∈ P`, `\bottom` ones dropped.
///
/// `P` is the set of values of a term variable, so it is read at a term position from its root:
/// every `\or` in it splits, also one at the root whose operands are themselves disjunctions
/// (`\or(\or(a, b), \or(c, d))` is `a`, `b`, `c` and `d`), which [`term_disjuncts`] keeps whole
/// at the root of a pattern that may be a predicate.
fn binder_disjuncts(pattern: &kore::Pattern) -> Vec<kore::Pattern> {
    distribute_term_or_with_context(pattern, true)
        .into_iter()
        .filter(|alternative| !matches!(alternative, kore::Pattern::Bottom { .. }))
        .collect()
}

/// The KORE symbol of the cell compilation adds to a configuration to number fresh values.
const GENERATED_COUNTER: &str = "Lbl'-LT-'generatedCounter'-GT-'";

/// Whether a rewrite rule with left-hand side `lhs` and right-hand side `rhs` is
/// association-open, so that a step building a candidate of it is marked `fresh-association`.
///
/// Compilation lowers a rule with `n` distinct `!` names by matching the `<generatedCounter>`
/// cell on the left-hand side as a variable `V`, the first value not yet minted, giving each
/// name `V` plus a distinct offset below `n`, and setting the counter to `V + n` on the
/// right-hand side (`docs/compatibility.md`, "Compiler-resolved fresh constants"). Which name
/// gets which offset is not fixed, so for `n ≥ 2` the rule denotes one axiom per association;
/// with one name the offset is 0 and there is one axiom, and a rule with none leaves the
/// counter as it is.
///
/// The compiled advance is not always the literal `n`: passes that run after the lowering keep
/// what the right-hand side denotes but not its spelling (term-construction minimization
/// replaces the literal by a variable bound to it on the left-hand side when the left-hand side
/// holds the same token). So the classification reads what the right-hand side's counter
/// denotes and fails closed: some alternative of `rhs` sets a `<generatedCounter>` cell, and
/// that cell's content is not one of the forms that denote an advance by 0 or 1, namely
/// - exactly `V`, the variable `lhs`'s counter cell holds;
/// - `V + k` or `k + V` (an application of the `INT.add` hook), where `k` is the integer
///   literal 0 or 1, or a variable that `lhs` binds to such a literal by a conjunction
///   (`\and(\dv("1"), K)`, the compiled form of `1 #as K`) ([`resolved_literal`]).
///
/// Every other form is open: an advance by another literal, by a variable `lhs` does not bind
/// to one literal, by another function, a counter cell `lhs` holds as anything but a variable
/// or does not hold. Such a form is either a rule with two or more names or one written by an
/// author, whose compiled axiom k-rust cannot tell apart; a mark where none is needed only
/// refuses a comparison, a missing mark lets one association's result count as the
/// definition's. A right-hand side that sets no counter cell (one holding no such cell, or no
/// term) leaves the counter as matched and gives `false`.
pub(crate) fn association_open(lhs: &Term, rhs: &RuleRhs) -> bool {
    let opens = |term: &Term| {
        generated_counter(term).is_some_and(|after| !advances_by_at_most_one(lhs, after))
    };
    match rhs {
        RuleRhs::Term(term) => opens(term),
        RuleRhs::Disjunction(alternatives) => alternatives
            .iter()
            .any(|alternative| opens(&alternative.term)),
        RuleRhs::Top | RuleRhs::Bottom | RuleRhs::Predicates(_) => false,
    }
}

/// Whether `after`, the content of a right-hand side's `<generatedCounter>` cell, is one of the
/// forms [`association_open`] reads as an advance by 0 or 1 of the variable `lhs`'s counter
/// cell holds.
fn advances_by_at_most_one(lhs: &Term, after: &Term) -> bool {
    let Some(before) = generated_counter(lhs) else {
        return false;
    };
    let TermKind::Variable(counter) = before.kind() else {
        return false;
    };
    let is_counter =
        |term: &Term| matches!(term.kind(), TermKind::Variable(variable) if variable == counter);
    if is_counter(after) {
        return true;
    }
    let TermKind::Application {
        symbol, arguments, ..
    } = after.kind()
    else {
        return false;
    };
    if symbol.attributes.hook.as_deref() != Some("INT.add") {
        return false;
    }
    let [left, right] = &arguments[..] else {
        return false;
    };
    let at_most_one = |term: &Term| {
        resolved_literal(lhs, term)
            .is_some_and(|n| n == num_bigint::BigInt::from(0) || n == num_bigint::BigInt::from(1))
    };
    (is_counter(left) && at_most_one(right)) || (is_counter(right) && at_most_one(left))
}

/// The integer `term` denotes wherever a rule with left-hand side `lhs` applies, when that is
/// fixed by its spelling: an integer literal's value; for a variable, the value of the integer
/// literals `lhs` conjoins it with (`\and(\dv("n"), K)`, at any depth and in either order),
/// when there is at least one and they all agree, since a match binds the variable to that
/// value. `None` otherwise.
fn resolved_literal(lhs: &Term, term: &Term) -> Option<num_bigint::BigInt> {
    match term.kind() {
        TermKind::DomainValue { value, .. } => integer_literal(value),
        TermKind::Variable(variable) => {
            let mut literals = Vec::new();
            conjoined_literals(lhs, variable, &mut literals);
            let first = literals.first()?.clone()?;
            literals
                .iter()
                .all(|literal| literal.as_ref() == Some(&first))
                .then_some(first)
        }
        TermKind::And(..)
        | TermKind::Application { .. }
        | TermKind::Injection { .. }
        | TermKind::Map { .. }
        | TermKind::List { .. }
        | TermKind::Set { .. } => None,
    }
}

/// The value of a domain value's text read as an integer, `None` when it is no integer.
fn integer_literal(value: &KoreString) -> Option<num_bigint::BigInt> {
    std::str::from_utf8(value.as_bytes())
        .ok()
        .and_then(|text| text.parse::<num_bigint::BigInt>().ok())
}

/// Push, for each conjunction of `term` (nested conjunctions flattened) with `variable` among
/// its conjuncts, each of its domain-value conjuncts read as an integer (`None` for one that is
/// no integer).
fn conjoined_literals(
    term: &Term,
    variable: &Variable,
    literals: &mut Vec<Option<num_bigint::BigInt>>,
) {
    match term.kind() {
        TermKind::And(..) => {
            let mut conjuncts = Vec::new();
            flatten_term_and(term, &mut conjuncts);
            if conjuncts
                .iter()
                .any(|conjunct| matches!(conjunct.kind(), TermKind::Variable(bound) if bound == variable))
            {
                literals.extend(conjuncts.iter().filter_map(|conjunct| match conjunct.kind() {
                    TermKind::DomainValue { value, .. } => Some(integer_literal(value)),
                    _ => None,
                }));
            }
            for conjunct in conjuncts {
                conjoined_literals(conjunct, variable, literals);
            }
        }
        TermKind::Application { arguments, .. } => {
            for argument in arguments {
                conjoined_literals(argument, variable, literals);
            }
        }
        TermKind::Injection { term, .. } => conjoined_literals(term, variable, literals),
        TermKind::Map { entries, rest, .. } => {
            for (key, value) in entries {
                conjoined_literals(key, variable, literals);
                conjoined_literals(value, variable, literals);
            }
            if let Some(rest) = rest {
                conjoined_literals(rest, variable, literals);
            }
        }
        TermKind::List { heads, rest, .. } => {
            for head in heads {
                conjoined_literals(head, variable, literals);
            }
            if let Some((middle, tails)) = rest {
                conjoined_literals(middle, variable, literals);
                for tail in tails {
                    conjoined_literals(tail, variable, literals);
                }
            }
        }
        TermKind::Set { elements, rest, .. } => {
            for element in elements {
                conjoined_literals(element, variable, literals);
            }
            if let Some(rest) = rest {
                conjoined_literals(rest, variable, literals);
            }
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => {}
    }
}

/// The conjuncts of `term`, nested conjunctions flattened, none of them a conjunction.
fn flatten_term_and<'t>(term: &'t Term, conjuncts: &mut Vec<&'t Term>) {
    match term.kind() {
        TermKind::And(left, right) => {
            flatten_term_and(left, conjuncts);
            flatten_term_and(right, conjuncts);
        }
        _ => conjuncts.push(term),
    }
}

/// The content of the first `<generatedCounter>` cell of `term`, searched through applications,
/// injections and the conjuncts of conjunctions from the root.
fn generated_counter(term: &Term) -> Option<&Term> {
    match term.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } => {
            if &*symbol.name == GENERATED_COUNTER {
                return match &arguments[..] {
                    [content] => Some(content),
                    _ => None,
                };
            }
            arguments.iter().find_map(generated_counter)
        }
        TermKind::Injection { term, .. } => generated_counter(term),
        TermKind::And(left, right) => generated_counter(left).or_else(|| generated_counter(right)),
        _ => None,
    }
}

pub(crate) fn make_rule(
    lhs: Term,
    rhs: RuleRhs,
    requires: Vec<Predicate>,
    ensures: Vec<Predicate>,
    attributes: RuleAttributes,
    existentials: BTreeSet<Variable>,
    lhs_alternative: Option<usize>,
) -> RewriteRule {
    let mut terms = vec![&lhs];
    match &rhs {
        RuleRhs::Term(rhs) => terms.push(rhs),
        RuleRhs::Disjunction(alternatives) => {
            terms.extend(alternatives.iter().map(|alternative| &alternative.term));
        }
        RuleRhs::Top | RuleRhs::Bottom | RuleRhs::Predicates(_) => {}
    }
    let mut computed_attributes = computed_attributes(terms);
    if attributes.preserves_definedness {
        computed_attributes.undefined_symbols.clear();
    }
    (
        computed_attributes.variables,
        computed_attributes.unbound_variables,
    ) = rule_variable_sets(&lhs, &rhs, &requires, &ensures, &existentials);
    computed_attributes.unread_variables = unread_variables(
        &lhs,
        &rhs,
        &requires,
        &ensures,
        &existentials,
        &attributes.concreteness,
    );
    computed_attributes.unread_map_frames =
        unread_map_frames(&lhs, &computed_attributes.unread_variables);
    RewriteRule {
        lhs,
        lhs_alternative,
        rhs,
        requires: Condition::new(requires),
        ensures: Condition::new(ensures),
        attributes,
        computed_attributes,
        existentials,
    }
}

fn computed_attributes<'a>(terms: impl IntoIterator<Item = &'a Term>) -> ComputedRuleAttributes {
    let mut result = ComputedRuleAttributes::default();
    for term in terms {
        term.visit_symbols(&mut |symbol| {
            result.contains_ac_symbols |= !symbol.attributes.algebraic_axioms().is_empty();
            if symbol.attributes.owes_definedness() {
                result.undefined_symbols.insert(symbol.name.clone());
            }
        });
        visit_partial_collections(term, &mut |name| {
            result.undefined_symbols.insert(name.clone());
        });
    }
    result
}

fn visit_partial_collections(term: &Term, visitor: &mut impl FnMut(&Name)) {
    match term.kind() {
        TermKind::Application { arguments, .. } => {
            for argument in arguments {
                visit_partial_collections(argument, visitor);
            }
        }
        TermKind::And(left, right) => {
            visit_partial_collections(left, visitor);
            visit_partial_collections(right, visitor);
        }
        TermKind::Injection { term, .. } => visit_partial_collections(term, visitor),
        TermKind::Map {
            definition,
            entries,
            rest,
        } => {
            visitor(&definition.symbols.concat);
            for (key, value) in entries {
                visit_partial_collections(key, visitor);
                visit_partial_collections(value, visitor);
            }
            if let Some(rest) = rest {
                visit_partial_collections(rest, visitor);
            }
        }
        TermKind::List { heads, rest, .. } => {
            for head in heads {
                visit_partial_collections(head, visitor);
            }
            if let Some((middle, tails)) = rest {
                visit_partial_collections(middle, visitor);
                for tail in tails {
                    visit_partial_collections(tail, visitor);
                }
            }
        }
        TermKind::Set {
            definition,
            elements,
            rest,
        } => {
            visitor(&definition.symbols.concat);
            for element in elements {
                visit_partial_collections(element, visitor);
            }
            if let Some(rest) = rest {
                visit_partial_collections(rest, visitor);
            }
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => {}
    }
}

fn rename_term(term: &Term, rename: impl Fn(&Variable) -> Variable) -> Term {
    let substitution = term
        .attributes()
        .variables
        .iter()
        .cloned()
        .map(|variable| {
            let renamed = Term::variable(rename(&variable));
            (variable, renamed)
        })
        .collect::<Substitution>();
    substitute(term, &substitution)
}

fn rename_rhs(rhs: RuleRhs, rename: impl Copy + Fn(&Variable) -> Variable) -> RuleRhs {
    match rhs {
        RuleRhs::Term(term) => RuleRhs::Term(rename_term(&term, rename)),
        RuleRhs::Disjunction(alternatives) => RuleRhs::Disjunction(
            alternatives
                .into_iter()
                .map(|alternative| RhsAlternative {
                    term: rename_term(&alternative.term, rename),
                    ensures: alternative.ensures.rename(rename),
                })
                .collect(),
        ),
        RuleRhs::Top => RuleRhs::Top,
        RuleRhs::Bottom => RuleRhs::Bottom,
        RuleRhs::Predicates(_) => unreachable!("term rules cannot have predicate RHSs"),
    }
}

pub(crate) fn rename_predicates(
    predicates: &[Predicate],
    rename: impl Copy + Fn(&Variable) -> Variable,
) -> Vec<Predicate> {
    predicates
        .iter()
        .map(|predicate| rename_predicate(predicate, rename))
        .collect()
}

#[deny(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]
fn rename_predicate(
    predicate: &Predicate,
    rename: impl Copy + Fn(&Variable) -> Variable,
) -> Predicate {
    match predicate {
        Predicate::True => Predicate::True,
        Predicate::False => Predicate::False,
        Predicate::Term(term) => Predicate::Term(rename_term(term, rename)),
        Predicate::Equals(left, right) => {
            Predicate::Equals(rename_term(left, rename), rename_term(right, rename))
        }
        Predicate::Ceil(term) => Predicate::Ceil(rename_term(term, rename)),
        Predicate::Defined(term) => Predicate::Defined(rename_term(term, rename)),
        Predicate::Floor(term) => Predicate::Floor(rename_term(term, rename)),
        Predicate::In(left, right) => {
            Predicate::In(rename_term(left, rename), rename_term(right, rename))
        }
        Predicate::Absent(absence) => absence.map_terms(|term| rename_term(term, rename)),
        Predicate::Not(inner) => Predicate::Not(Arc::new(rename_predicate(inner, rename))),
        Predicate::And(inner) => Predicate::And(rename_predicates(inner, rename).into()),
        Predicate::Or(inner) => Predicate::Or(rename_predicates(inner, rename).into()),
        Predicate::Implies(left, right) => Predicate::Implies(
            Arc::new(rename_predicate(left, rename)),
            Arc::new(rename_predicate(right, rename)),
        ),
        Predicate::Iff(left, right) => Predicate::Iff(
            Arc::new(rename_predicate(left, rename)),
            Arc::new(rename_predicate(right, rename)),
        ),
        Predicate::Exists(variable, inner) => {
            Predicate::Exists(rename(variable), Arc::new(rename_predicate(inner, rename)))
        }
        Predicate::Forall(variable, inner) => {
            Predicate::Forall(rename(variable), Arc::new(rename_predicate(inner, rename)))
        }
    }
}

/// A rule whose variables that its scope also mentions were renamed to fresh names, with the
/// renaming it applied (original rule variable to fresh variable).
pub(crate) type RenamedApart<R> = (R, BTreeMap<Variable, Variable>);

thread_local! {
    /// The open `ApartScope`s on this thread and the next `{name}!apart{counter}` counter.
    static APART: Cell<(usize, u64)> = const { Cell::new((0, 0)) };
}

/// One request's allocation scope for `{name}!apart{counter}` names.
///
/// The backend's entry points (an execution, a rewrite step, a simplification, a proof) open a
/// scope. Opening the outermost scope on a thread restarts the counter at 0; nested scopes keep
/// it. Within one outermost scope every name is minted from a counter that only grows, so no
/// two renamings, nested or siblings, share a name, and identical requests mint identical names
/// whatever ran before them. A renamed name that outlives its application is part of the state
/// later scopes are applied to, and every renaming avoids every name of its scope, so a later
/// scope that restarts the counter cannot reuse it either. Outside any scope the counter keeps
/// growing from its last value.
pub(crate) struct ApartScope(());

impl ApartScope {
    pub(crate) fn enter() -> Self {
        APART.with(|state| {
            let (depth, next) = state.get();
            state.set((depth + 1, if depth == 0 { 0 } else { next }));
        });
        Self(())
    }
}

impl Drop for ApartScope {
    fn drop(&mut self) {
        APART.with(|state| {
            let (depth, next) = state.get();
            state.set((depth.saturating_sub(1), next));
        });
    }
}

/// Run `action`, whose renamed terms do not outlive it, and restore the thread's
/// `{name}!apart{counter}` counter afterwards, also when it unwinds: the renamings after it mint
/// the names they would have minted without it, and none of them can meet a name it minted,
/// since those are gone with its terms.
pub(crate) fn with_apart_names_restored<T>(action: impl FnOnce() -> T) -> T {
    struct Restore((usize, u64));
    impl Drop for Restore {
        fn drop(&mut self) {
            APART.with(|state| state.set(self.0));
        }
    }
    let _restore = Restore(APART.with(Cell::get));
    action()
}

/// Whether an [`ApartScope`] is open on this thread, so that the `{name}!apart{counter}` counter
/// only grows until the outermost one closes: no entry point inside restarts it.
pub(crate) fn apart_scope_open() -> bool {
    APART.with(|state| state.get().0 > 0)
}

/// The thread's next `{name}!apart{counter}` counter: the renamings between two readings
/// minted the names numbered from the first to the second.
pub(crate) fn apart_counter() -> u64 {
    APART.with(|state| state.get().1)
}

/// Move the thread's `{name}!apart{counter}` counter on by `minted`, as the renamings of work
/// that minted that many names would, where that work's result is reused in place of doing it
/// again (`simplify::normal_forms`): the renamings after it mint the names they would have
/// minted after the work.
pub(crate) fn skip_apart_names(minted: u64) {
    APART.with(|state| {
        let (depth, next) = state.get();
        state.set((depth, next + minted));
    });
}

/// Whether `variable`'s name was minted by a renaming apart: the `!apart` marker is spelled by
/// no other name source ([`rename_apart`]).
pub(crate) fn is_apart_name(variable: &Variable) -> bool {
    variable.name.contains("!apart")
}

fn next_apart_counter() -> u64 {
    APART.with(|state| {
        let (depth, next) = state.get();
        state.set((depth, next + 1));
        next
    })
}

/// `rule` with every variable that its scope also mentions renamed to a fresh name, or `None`
/// when no rule variable can meet a scope variable.
///
/// A rule's variables are bound by the rule, so renaming them injectively gives the same rule.
/// The scope of one application is the subject term (`subject`, its variables) and the path
/// conditions it is applied under (`constraints`). Two meetings would identify a rule variable
/// with a scope variable of the same name and sort:
/// - any rule variable, free or bound, against a subject variable: the matcher composes its
///   bindings into the subject terms it binds, and a binding's value, which mentions subject
///   variables, is substituted under the rule's quantifiers and next to its other variables;
/// - a free rule variable that the left-hand side does not bind (`unbound_variables`: a
///   variable only of the requires, the right-hand side or the ensures) against a variable of
///   the path conditions, under which the instantiated conditions are then decided.
///
/// Every rule variable that the scope mentions is renamed, at every occurrence: left-hand side,
/// right-hand side with its ensures, requires, quantifier binders, existentials, and
/// `concrete`/`symbolic` constraints. The fresh name is `{name}!apart{counter}`: the `apart`
/// marker is spelled by no other name source (KORE identifiers contain no `!`, and the other
/// backend-minted names use `!{counter}`, `!claim` and `!exists`), the counter is the request's
/// (`ApartScope`), and the name is still checked against every rule variable and every scope
/// variable. So a fresh name captures nothing in scope and is not reused by another renaming of
/// the same request, including a nested one while a condition of this rule is evaluated.
///
/// ```toml algorithm-site
/// id = "backend.fresh.variables"
/// role = "part"
/// sites = ["rename_apart", "fresh_renaming"]
/// ```
pub(crate) fn rename_apart<S>(
    rule: &RewriteRule,
    subject: &S,
    constraints: &[Predicate],
) -> Option<RenamedApart<RewriteRule>>
where
    S: VariableLookup + ?Sized,
{
    let computed = &rule.computed_attributes;
    let term_clash = !disjoint(&computed.variables, subject);
    if !term_clash && computed.unbound_variables.is_empty() {
        return None;
    }
    let constraint_variables = free_variables_of(constraints);
    if !term_clash
        && computed
            .unbound_variables
            .is_disjoint(&constraint_variables)
    {
        return None;
    }
    let mut scope = constraint_variables;
    // Every variable of `subject`: a test that never holds visits them all. (A bound
    // `for<'a> &'a S: IntoIterator` would also do, but rustc's search for it recurses through
    // wasmtime's regalloc2 `impl IntoIterator for &UnsafeSendSync<T>` when that crate is linked.)
    subject.any_variable(&mut |variable| {
        scope.insert(variable.clone());
        false
    });
    let renaming = fresh_renaming(&computed.variables, &scope);
    let rename = |variable: &Variable| {
        renaming
            .get(variable)
            .cloned()
            .unwrap_or_else(|| variable.clone())
    };
    let rhs = match &rule.rhs {
        RuleRhs::Predicates(predicates) => {
            RuleRhs::Predicates(rename_predicates(predicates, rename))
        }
        rhs => rename_rhs(rhs.clone(), rename),
    };
    let rename_set = |variables: &BTreeSet<Variable>| variables.iter().map(rename).collect();
    let renamed = RewriteRule {
        lhs: rename_term(&rule.lhs, rename),
        lhs_alternative: rule.lhs_alternative,
        rhs,
        requires: rule.requires.rename(rename),
        ensures: rule.ensures.rename(rename),
        attributes: rename_concreteness(&rule.attributes, &renaming),
        computed_attributes: ComputedRuleAttributes {
            contains_ac_symbols: computed.contains_ac_symbols,
            undefined_symbols: computed.undefined_symbols.clone(),
            variables: rename_set(&computed.variables),
            unbound_variables: rename_set(&computed.unbound_variables),
            unbound_result_variables: computed.unbound_result_variables.clone(),
            unread_map_frames: rename_set(&computed.unread_map_frames),
            unread_variables: rename_set(&computed.unread_variables),
            discharged_by: computed.discharged_by.clone(),
            definedness_discharged: computed.definedness_discharged,
            discharge_rests_on_production_value: computed.discharge_rests_on_production_value,
            discharge_rests_on_functional_axiom: computed.discharge_rests_on_functional_axiom,
            // A renaming of variables keeps the rule's id, label, origin and claim.
            identity: computed.identity.sharing(),
            association_open: computed.association_open,
            requires_reads: computed.requires_reads,
            open_literals: Arc::clone(&computed.open_literals),
            open_literal_in_lhs: computed.open_literal_in_lhs,
            hookless_repeated: Arc::new(rename_set(computed.hookless_repeated.as_ref())),
            // Domain values hold no variables.
            written_hookless_literals: Arc::clone(&computed.written_hookless_literals),
            // The key reads the left-hand side's symbols and sorts, none of its variables.
            left_side_key: computed.left_side_key.clone(),
            lhs_alias_variables: LhsAliasCell::default(),
            ranked_after_siblings: computed.ranked_after_siblings,
            owise_premise: computed.owise_premise,
            nonexecutable_siblings: computed.nonexecutable_siblings.clone(),
            commutative_ac_fast_path: computed.commutative_ac_fast_path,
        },
        existentials: rename_set(&rule.existentials),
    };
    Some((renamed, renaming))
}

/// [`rename_apart`] for a predicate equation. Its left-hand side is a predicate that is matched
/// under quantifiers, so the subject's bound variables are in scope too: a rule variable must
/// not meet any variable of `subject`, free or bound.
pub(crate) fn rename_predicate_rule_apart(
    rule: &PredicateRewriteRule,
    subject: &Predicate,
    constraints: &[Predicate],
) -> Option<RenamedApart<PredicateRewriteRule>> {
    let PredicateRuleVariables {
        all: variables,
        unbound,
    } = &rule.variables;
    // The subject is walked for a clash without collecting its variables; its scope is
    // collected only when a renaming is needed.
    let term_clash = mentions_any(subject, variables);
    if !term_clash && unbound.is_empty() {
        return None;
    }
    let constraint_variables = free_variables_of(constraints);
    if !term_clash && unbound.is_disjoint(&constraint_variables) {
        return None;
    }
    let mut scope = BTreeSet::new();
    collect_all_variables(std::slice::from_ref(subject), &mut scope);
    scope.extend(constraint_variables);
    let renaming = fresh_renaming(variables, &scope);
    let rename = |variable: &Variable| {
        renaming
            .get(variable)
            .cloned()
            .unwrap_or_else(|| variable.clone())
    };
    let rename_set = |variables: &BTreeSet<Variable>| variables.iter().map(rename).collect();
    let renamed = PredicateRewriteRule {
        lhs: rename_predicate(&rule.lhs, rename),
        rhs: rename_predicates(&rule.rhs, rename),
        requires: rule.requires.rename(rename),
        attributes: rename_concreteness(&rule.attributes, &renaming),
        unbound_result_variables: rule.unbound_result_variables.clone(),
        variables: PredicateRuleVariables {
            all: rename_set(variables),
            unbound: rename_set(unbound),
        },
        open_literals: Arc::clone(&rule.open_literals),
        requires_reads: rule.requires_reads,
    };
    Some((renamed, renaming))
}

/// Whether `predicate` mentions one of `variables`, free or bound: whether the set
/// `collect_all_variables` builds for it meets `variables`.
pub(crate) fn mentions_any(predicate: &Predicate, variables: &BTreeSet<Variable>) -> bool {
    measure::bump(Counter::SimplifyPredicateNodesVisited);
    match predicate {
        Predicate::True | Predicate::False => false,
        Predicate::Term(term)
        | Predicate::Ceil(term)
        | Predicate::Defined(term)
        | Predicate::Floor(term) => !term.attributes().variables.is_disjoint(variables),
        Predicate::Equals(left, right) | Predicate::In(left, right) => {
            !left.attributes().variables.is_disjoint(variables)
                || !right.attributes().variables.is_disjoint(variables)
        }
        Predicate::Absent(absence) => {
            !absence.key().attributes().variables.is_disjoint(variables)
                || !absence.rest().attributes().variables.is_disjoint(variables)
        }
        Predicate::Not(inner) => mentions_any(inner, variables),
        Predicate::And(inner) | Predicate::Or(inner) => inner
            .iter()
            .any(|predicate| mentions_any(predicate, variables)),
        Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
            mentions_any(left, variables) || mentions_any(right, variables)
        }
        Predicate::Exists(variable, inner) | Predicate::Forall(variable, inner) => {
            variables.contains(variable) || mentions_any(inner, variables)
        }
    }
}

/// Whether `variable` occurs free in `predicate`, without collecting its free variables.
pub(crate) fn mentions_free(predicate: &Predicate, variable: &Variable) -> bool {
    measure::bump(Counter::SimplifyPredicateNodesVisited);
    match predicate {
        Predicate::True | Predicate::False => false,
        Predicate::Term(term)
        | Predicate::Ceil(term)
        | Predicate::Defined(term)
        | Predicate::Floor(term) => term.attributes().variables.contains(variable),
        Predicate::Equals(left, right) | Predicate::In(left, right) => {
            left.attributes().variables.contains(variable)
                || right.attributes().variables.contains(variable)
        }
        Predicate::Absent(absence) => {
            absence.key().attributes().variables.contains(variable)
                || absence.rest().attributes().variables.contains(variable)
        }
        Predicate::Not(inner) => mentions_free(inner, variable),
        Predicate::And(inner) | Predicate::Or(inner) => inner
            .iter()
            .any(|predicate| mentions_free(predicate, variable)),
        Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
            mentions_free(left, variable) || mentions_free(right, variable)
        }
        Predicate::Exists(bound, inner) | Predicate::Forall(bound, inner) => {
            bound != variable && mentions_free(inner, variable)
        }
    }
}

fn free_variables_of<'a>(
    predicates: impl IntoIterator<Item = &'a Predicate>,
) -> BTreeSet<Variable> {
    predicates
        .into_iter()
        .flat_map(Predicate::free_variables)
        .collect()
}

/// Each variable of `rule_variables` that `scope` also has, mapped to a variable of the same
/// kind and sort named `{name}!apart{counter}`, a name no variable of either has.
fn fresh_renaming(
    rule_variables: &BTreeSet<Variable>,
    scope: &BTreeSet<Variable>,
) -> BTreeMap<Variable, Variable> {
    let mut avoid = rule_variables
        .iter()
        .chain(scope)
        .map(|variable| variable.name.clone())
        .collect::<BTreeSet<_>>();
    rule_variables
        .intersection(scope)
        .map(|variable| {
            // Invariant: the counter only grows, so at most |avoid| + 1 names are tried.
            let name = loop {
                let counter = next_apart_counter();
                let name = crate::term::names::with_fresh_marker(
                    &variable.name,
                    crate::term::names::FreshMarker::Apart,
                    counter,
                );
                if avoid.insert(name.as_str().into()) {
                    break name;
                }
            };
            (variable.clone(), variable.with_name(name))
        })
        .collect()
}

/// Every variable a rule mentions, free or bound, and those of its free variables that its
/// left-hand side does not bind and that are not existentials: the sets `rename_apart` tests.
pub(crate) fn rule_variable_sets(
    lhs: &Term,
    rhs: &RuleRhs,
    requires: &[Predicate],
    ensures: &[Predicate],
    existentials: &BTreeSet<Variable>,
) -> (BTreeSet<Variable>, BTreeSet<Variable>) {
    let mut free = BTreeSet::new();
    let mut all = BTreeSet::new();
    match rhs {
        RuleRhs::Term(term) => free.extend(term.attributes().variables.iter().cloned()),
        RuleRhs::Disjunction(alternatives) => {
            for alternative in alternatives {
                free.extend(alternative.term.attributes().variables.iter().cloned());
                free.extend(free_variables_of(alternative.ensures.iter()));
                collect_all_variables(alternative.ensures.iter(), &mut all);
            }
        }
        RuleRhs::Predicates(predicates) => {
            free.extend(free_variables_of(predicates));
            collect_all_variables(predicates, &mut all);
        }
        RuleRhs::Top | RuleRhs::Bottom => {}
    }
    free.extend(free_variables_of(requires));
    free.extend(free_variables_of(ensures));
    collect_all_variables(requires, &mut all);
    collect_all_variables(ensures, &mut all);
    all.extend(free.iter().cloned());
    all.extend(lhs.attributes().variables.iter().cloned());
    all.extend(existentials.iter().cloned());
    let bound = &lhs.attributes().variables;
    let unbound = free
        .into_iter()
        .filter(|variable| !bound.contains(variable) && !existentials.contains(variable))
        .collect();
    (all, unbound)
}

/// The variables of `lhs` whose binding no part of the rule reads: each occurs once in `lhs`,
/// and occurs nowhere in `rhs`, `requires`, `ensures` or `existentials`, free or bound, and no
/// concreteness attribute constrains it.
///
/// The instance the rule takes at a match is the same whatever such a variable is bound to: the
/// step neither compares its value with anything, nor decides a condition on it, nor puts it in
/// its result. One occurrence matters: a second occurrence in `lhs` compares the two values, and
/// that comparison reads the binding. A concreteness attribute reads it too, as
/// `rewrite::predicates::check_concreteness` does, and `Concreteness::All` constrains every
/// variable of `lhs`.
fn unread_variables(
    lhs: &Term,
    rhs: &RuleRhs,
    requires: &[Predicate],
    ensures: &[Predicate],
    existentials: &BTreeSet<Variable>,
    concreteness: &Concreteness,
) -> BTreeSet<Variable> {
    if matches!(concreteness, Concreteness::All(_)) || lhs.attributes().variables.is_empty() {
        return BTreeSet::new();
    }
    let mut read = existentials.clone();
    match rhs {
        RuleRhs::Term(term) => read.extend(term.attributes().variables.iter().cloned()),
        RuleRhs::Disjunction(alternatives) => {
            for alternative in alternatives {
                read.extend(alternative.term.attributes().variables.iter().cloned());
                collect_all_variables(alternative.ensures.iter(), &mut read);
            }
        }
        RuleRhs::Predicates(predicates) => collect_all_variables(predicates, &mut read),
        RuleRhs::Top | RuleRhs::Bottom => {}
    }
    collect_all_variables(requires, &mut read);
    collect_all_variables(ensures, &mut read);
    let constrained = |variable: &Variable| match concreteness {
        Concreteness::Unconstrained => false,
        Concreteness::All(_) => true,
        Concreteness::Some(constrained) => {
            let unmarked = split_marker(
                &variable.name,
                &[VariableProvenance::Rule, VariableProvenance::Equation],
            )
            .1
            .into_owned();
            constrained.contains_key(&(Name::from(unmarked), variable.sort))
        }
    };
    variables_once_and_unread(lhs, &read, constrained)
}

/// The variables that occur once in `lhs`, are not in `read` (the variables of every other part
/// of the sentence, free or bound) and are not `constrained`: those whose binding no part of the
/// sentence reads ([`unread_variables`] for a rule; a claim's, `proof::claim_unread_variables`).
pub(crate) fn variables_once_and_unread(
    lhs: &Term,
    read: &BTreeSet<Variable>,
    constrained: impl Fn(&Variable) -> bool,
) -> BTreeSet<Variable> {
    fn visit(term: &Term, occurrences: &mut BTreeMap<Variable, usize>) {
        if let TermKind::Variable(variable) = term.kind() {
            *occurrences.entry(variable.clone()).or_default() += 1;
        }
        for child in crate::term::immediate_children(term.kind()) {
            visit(child, occurrences);
        }
    }
    let mut occurrences = BTreeMap::new();
    visit(lhs, &mut occurrences);
    occurrences
        .into_iter()
        .filter(|(variable, count)| {
            *count == 1 && !read.contains(variable) && !constrained(variable)
        })
        .map(|(variable, _)| variable)
        .collect()
}

/// The variables of `lhs` that are the rest of one of its map or set patterns and whose binding
/// no part of the rule reads: each has the sort of the collection it is the rest of and is one of
/// `unread`, the rule's [`unread_variables`].
///
/// Such a variable `M` in `(K1 |-> V1) ... (Kn |-> Vn) M` or `SetItem(X1) ... SetItem(Xn) S`
/// stands for "the rest of the collection", which exists, of the collection's sort, for every
/// collection that holds the items the pattern names; the instance the rule takes at a match is
/// the same whatever `M` / `S` is bound to. A match that has found those items therefore need not
/// build the rest to bind it.
fn unread_map_frames(lhs: &Term, unread: &BTreeSet<Variable>) -> BTreeSet<Variable> {
    fn visit(term: &Term, unread: &BTreeSet<Variable>, frames: &mut BTreeSet<Variable>) {
        let rest = match term.kind() {
            TermKind::Map { rest: Some(rest), .. } | TermKind::Set { rest: Some(rest), .. } => {
                Some(rest)
            }
            _ => None,
        };
        if let Some(rest) = rest
            && let TermKind::Variable(variable) = rest.kind()
            && variable.sort == term.sort()
            && unread.contains(variable)
        {
            frames.insert(variable.clone());
        }
        for child in crate::term::immediate_children(term.kind()) {
            visit(child, unread, frames);
        }
    }
    let mut frames = BTreeSet::new();
    if !unread.is_empty() {
        visit(lhs, unread, &mut frames);
    }
    frames
}

/// Every variable of `predicates`, free or bound by a quantifier.
pub(crate) fn collect_all_variables<'a>(
    predicates: impl IntoIterator<Item = &'a Predicate>,
    variables: &mut BTreeSet<Variable>,
) {
    for predicate in predicates {
        predicate.visit_terms(&mut |term| {
            variables.extend(term.attributes().variables.iter().cloned());
        });
        collect_binders(predicate, variables);
    }
}

fn collect_binders(predicate: &Predicate, variables: &mut BTreeSet<Variable>) {
    measure::bump(Counter::SimplifyPredicateNodesVisited);
    match predicate {
        Predicate::Exists(variable, inner) | Predicate::Forall(variable, inner) => {
            variables.insert(variable.clone());
            collect_binders(inner, variables);
        }
        Predicate::Not(inner) => collect_binders(inner, variables),
        Predicate::And(inner) | Predicate::Or(inner) => {
            for predicate in inner.iter() {
                collect_binders(predicate, variables);
            }
        }
        Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
            collect_binders(left, variables);
            collect_binders(right, variables);
        }
        Predicate::True
        | Predicate::False
        | Predicate::Term(_)
        | Predicate::Equals(..)
        | Predicate::Ceil(_)
        | Predicate::Defined(_)
        | Predicate::Floor(_)
        | Predicate::In(..)
        | Predicate::Absent(_) => {}
    }
}

/// `attributes` with each `concrete`/`symbolic` constraint that names a renamed variable naming
/// its new name. A constraint names a rule variable by its name without the `Rule#`/`Eq#`
/// marker and by its full sort, as `check_concreteness` reads it.
fn rename_concreteness(
    attributes: &RuleAttributes,
    renaming: &BTreeMap<Variable, Variable>,
) -> RuleAttributes {
    let mut attributes = attributes.clone();
    let Concreteness::Some(constrained) = &mut attributes.concreteness else {
        return attributes;
    };
    let unmarked = |variable: &Variable| {
        crate::term::names::split_marker(
            &variable.name,
            &[VariableProvenance::Rule, VariableProvenance::Equation],
        )
        .1
        .into_owned()
    };
    let mut renamed = BTreeMap::new();
    for (variable, fresh) in renaming {
        let key = (Name::from(unmarked(variable)), variable.sort);
        if let Some(kind) = constrained.remove(&key) {
            renamed.insert((Name::from(unmarked(fresh)), fresh.sort), kind);
        }
    }
    constrained.extend(renamed);
    attributes
}

/// The number a `priority` (or `simplification`) attribute's string states: a decimal numeral of
/// digits only, compared as a number, a leading zero changing nothing
/// (kk:t420-priority-numerals). Any other string states no number: [`AxiomError::InvalidPriority`]
/// here, which a `priority` attribute never reaches, since [`priority_number`] refuses its other
/// forms first, naming their registry row. A number larger than [`MAX_RULE_PRIORITY`], the largest the
/// wire carries exactly, is valid KORE the backend does not run (ticket krust-priority-numbers).
fn stated_number(value: &str) -> Result<u64, AxiomError> {
    if value.is_empty() || !value.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(AxiomError::InvalidPriority(value.to_owned()));
    }
    value
        .parse()
        .ok()
        .filter(|&number| number <= MAX_RULE_PRIORITY)
        .ok_or_else(|| AxiomError::UnsupportedPriority(value.to_owned()))
}

/// A `priority` attribute that states no decimal numeral of digits only, nor a sign and digits
/// naming a non-negative integer: the forms of the registry row priority-not-a-numeral
/// (kk:t409-priority-not-numeral, its [ruling.kore] and reason (4)) at which its policy
/// `nonnegative-numeral-else-unstated` takes `unstated`, the axiom's number being unstated
/// ([`AxiomError::PriorityNotANumeral`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PriorityForm {
    /// One string argument that is neither one or more of the digits 0 to 9 and nothing else
    /// nor a sign followed by them naming a non-negative integer
    /// (`crate::open_point::priority_numeral_digits`), the empty string included (`"-1"`,
    /// `"x1"`, a lone `"+"`); a string that is no UTF-8 is written with replacement characters.
    NotDigits(String),
    /// Sort parameters, whatever the argument (`priority{S}("7")`).
    SortParameters,
    /// No argument, or several.
    Arguments(usize),
    /// One argument that is no string literal.
    NotAString,
}

impl std::fmt::Display for PriorityForm {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotDigits(value) => write!(formatter, "the priority '{value}'"),
            Self::SortParameters => {
                formatter.write_str("a priority attribute with sort parameters")
            }
            Self::Arguments(count) => {
                write!(formatter, "a priority attribute of {count} arguments")
            }
            Self::NotAString => {
                formatter.write_str("a priority attribute whose argument is no string literal")
            }
        }
    }
}

/// The axioms whose number priority-not-a-numeral's pick `as-integer` may read but no step over
/// them asks it ([`AxiomError::PriorityAsIntegerUnasked`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AsIntegerUnasked {
    /// A rewrite axiom with sort parameters: it stands for its instances, of any sort, which the
    /// order of a sort's rewrite axioms (`crate::rule_order`), where a step asks the pick, does
    /// not form.
    SortParameterizedRewrite,
    /// A ceil axiom `\ceil(φ) = ψ`, whose number no step's order asks of the pick.
    Ceil,
}

impl std::fmt::Display for AsIntegerUnasked {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(match self {
            Self::SortParameterizedRewrite => "a rewrite axiom with sort parameters",
            Self::Ceil => "a ceil axiom",
        })
    }
}

/// The number one `priority` attribute, the application `symbol(arguments)`, states: a decimal
/// numeral of digits only, read by [`stated_number`], and, where the registry row
/// priority-not-a-numeral's policy picks `as-integer`, a sign followed by digits naming a
/// non-negative integer, read the same from its digits (`"+5"` states 5, `"-0"` 0;
/// `crate::open_point::priority_numeral_digits`). Any other form is the row's, where the policy
/// picks `unstated` ([`PriorityForm`]), refused. Beside the number, whether the pick `as-integer`
/// read it ([`RuleNumbers::as_integer`]).
fn priority_number(
    symbol: &kore::Symbol,
    arguments: &[kore::Pattern],
) -> Result<(u64, bool), AxiomError> {
    let refused = |form| Err(AxiomError::PriorityNotANumeral(form));
    if !symbol.sort_parameters.is_empty() {
        return refused(PriorityForm::SortParameters);
    }
    let [argument] = arguments else {
        return refused(PriorityForm::Arguments(arguments.len()));
    };
    let kore::Pattern::String(value) = argument else {
        return refused(PriorityForm::NotAString);
    };
    match value.as_utf8() {
        Ok(text) => match crate::open_point::priority_numeral_digits(text) {
            // The digits are the text itself exactly where it is a numeral of digits only, no
            // point of the row; a signed text is read by the pick.
            Some(digits) => Ok((stated_number(digits)?, digits.len() != text.len())),
            None => refused(PriorityForm::NotDigits(text.to_owned())),
        },
        Err(_) => refused(PriorityForm::NotDigits(
            String::from_utf8_lossy(value.as_bytes()).into_owned(),
        )),
    }
}

impl RuleAttributes {
    pub fn parse(attributes: &kore::Attributes) -> Result<Self, AxiomError> {
        let priorities = attributes
            .0
            .iter()
            .filter_map(|pattern| match pattern {
                kore::Pattern::Application { symbol, arguments }
                    if symbol.name == KoreAttribute::Priority.as_str() =>
                {
                    Some(priority_number(symbol, arguments))
                }
                _ => None,
            })
            .collect::<Result<Vec<(u64, bool)>, _>>()?;
        let as_integer = priorities.iter().any(|&(_, as_integer)| as_integer);
        let priorities = priorities
            .into_iter()
            .map(|(number, _)| number)
            .collect::<Vec<u64>>();
        let simplification_priority = attributes.string_or_empty(KoreAttribute::Simplification)?;
        let owise = attributes.has(KoreAttribute::Owise);
        // A simplification's number is its own attribute's; beside a priority or owise mark it
        // is an equation with several numbers, which no catalogue entry rules.
        if simplification_priority.is_some() && (!priorities.is_empty() || owise) {
            let present = [
                (!priorities.is_empty()).then_some(KoreAttribute::Priority.as_str()),
                Some(KoreAttribute::Simplification.as_str()),
                owise.then_some(KoreAttribute::Owise.as_str()),
            ]
            .into_iter()
            .flatten()
            .collect::<Vec<_>>();
            return Err(AxiomError::ConflictingPriorities(present));
        }
        let stated = priorities.into_iter().collect::<BTreeSet<_>>();
        let numbers = RuleNumbers {
            stated,
            owise,
            as_integer,
        };
        let priority = match simplification_priority {
            Some("") => DEFAULT_RULE_PRIORITY,
            Some(value) => stated_number(value)?,
            // Every stated number was read above, within the bound; owise contributes its 200.
            None => *numbers.candidates().first().expect("an axiom has a number"),
        };
        let label = attributes.string(KoreAttribute::Label)?.map(str::to_owned);
        let unique_id = attributes
            .string(KoreAttribute::UniqueId)?
            .map(str::to_owned)
            .or_else(|| label.clone())
            .unwrap_or_else(|| UNKNOWN_UNIQUE_ID.into());
        Ok(Self {
            priority,
            numbers,
            label,
            unique_id,
            simplification: attributes.has(KoreAttribute::Simplification),
            preserves_definedness: attributes.has(KoreAttribute::PreservesDefinedness),
            concreteness: parse_concreteness(attributes)?,
            smt_lemma: attributes.has(KoreAttribute::SmtLemma),
            executable: !attributes.has(KoreAttribute::NonExecutable),
            origins: vec![RuleOrigin {
                source: attributes.string(KoreAttribute::Source)?.map(str::to_owned),
                location: attributes
                    .string(KoreAttribute::Location)?
                    .map(str::to_owned),
                sentence: None,
            }],
            overload: overload_pair(attributes)
                .map_err(|_| AxiomError::MalformedAttribute(MALFORMED_OVERLOAD.into()))?,
            frontend_readings: axiom_readings(attributes)?,
        })
    }

    /// How a step or an equation application by the axiom answers the readings it rests on
    /// ([`Self::frontend_readings`]), with the point of the first; `None` where it rests on
    /// none. Asked only where the axiom applies.
    pub(crate) fn readings_answer(
        &self,
    ) -> Option<(crate::open_point::OpenPoint, crate::open_point::Answer)> {
        let first = self.frontend_readings.first()?;
        let point = crate::open_point::OpenPoint::listed(first);
        Some((
            point,
            crate::open_point::answer(point, &self.frontend_readings),
        ))
    }

    /// Whether an application by the axiom, asked where it applies, takes no reading it rests on
    /// ([`Self::readings_answer`] is not `Read`): a strict run stops there, and work no run
    /// answers with withholds. The caller then concludes nothing from the instance.
    pub(crate) fn readings_withheld(&self) -> bool {
        self.readings_answer()
            .is_some_and(|(_, answer)| answer != crate::open_point::Answer::Read)
    }

    /// Whether a symbolic statement of the axiom (a fact the solver or a definedness walk is
    /// given, asked of no single application) takes the readings it rests on
    /// ([`crate::open_point::decides_symbolically`]): always where it rests on none; in a
    /// default-mode scope, which records them; nowhere else, where the statement is left out,
    /// which only weakens what is known and holds in every reading. The twin of
    /// [`RequiresReads::stated_symbolically`].
    #[cfg(any(feature = "z3", test))]
    pub(crate) fn readings_stated_symbolically(&self) -> bool {
        self.frontend_readings.iter().all(|reading| {
            crate::open_point::decides_symbolically(
                crate::open_point::OpenPoint::listed(reading),
                &[Some(reading.reading)],
            )
        })
    }

    /// Whether the axiom rests on a reading of its K text ([`Self::frontend_readings`]): work
    /// that uses it outside a run's step or equation application, and asks no reading there
    /// (the load's own analyses, the critical-pair check, the hook-law sampling), concludes
    /// nothing from it.
    #[must_use]
    pub fn rests_on_readings(&self) -> bool {
        !self.frontend_readings.is_empty()
    }

    /// The axiom's unique id when it picks out this axiom alone: `None` when the axiom carries
    /// neither a `UNIQUE_ID` nor a label (a compiler-generated axiom, for one), whose
    /// [`unique_id`](Self::unique_id) `UNKNOWN` it shares with every other such axiom. A
    /// finding keyed by unique id names no axiom by `None`.
    pub fn identifier(&self) -> Option<&str> {
        (self.unique_id != UNKNOWN_UNIQUE_ID).then_some(self.unique_id.as_str())
    }

    /// How a diagnostic names the axiom: what calls it — its label, else its own `UNIQUE_ID`,
    /// else, for an axiom the compiler made from the overload relation, the overloaded pair,
    /// each symbol written by `symbol` from its KORE name — followed by where its first
    /// sentence is written; the position alone when nothing calls it; and its module and
    /// sentence index when it has neither.
    ///
    /// A label and a `UNIQUE_ID` each name one axiom of a definition, and a definition has
    /// one overload axiom per overloaded pair. The equations internalized from one axiom share
    /// its name, as they share its attributes.
    pub fn diagnostic_name(&self, symbol: impl Fn(&str) -> String) -> String {
        self.written_name(symbol).unwrap_or_else(|| {
            match self
                .origins
                .first()
                .and_then(|origin| origin.sentence.as_ref())
            {
                Some(sentence) => sentence_location(sentence),
                None => "with no name, position or sentence index".to_owned(),
            }
        })
    }

    /// [`Self::diagnostic_name`] without its last resort: what calls the axiom and where its
    /// first sentence is written, `None` when it has neither. A diagnostic that states the
    /// axiom's sentence itself names the axiom by this ([`located_axiom`]), so an axiom with
    /// neither name nor position is located once.
    pub fn written_name(&self, symbol: impl Fn(&str) -> String) -> Option<String> {
        let called = self
            .label
            .clone()
            .or_else(|| self.identifier().map(str::to_owned))
            .or_else(|| {
                self.overload.as_ref().map(|(greater, lesser)| {
                    format!(
                        "overload axiom of {} over {}",
                        symbol(greater),
                        symbol(lesser)
                    )
                })
            });
        let origin = self.origins.first();
        let position = origin.and_then(RuleOrigin::written_position);
        match (called, position) {
            (Some(called), Some(position)) => Some(format!("{called} at {position}")),
            (Some(called), None) => Some(called),
            (None, Some(position)) => Some(format!("at {position}")),
            (None, None) => None,
        }
    }
}

/// Where the sentence `sentence` is: its zero-based index in its module's sentence list.
fn sentence_location((module, index): &SentenceKey) -> String {
    format!("at sentence index {index} (zero-based) of module {module}")
}

/// An axiom as a diagnostic that carries its sentence names it: what calls it and where it is
/// written (`name`, [`RuleAttributes::written_name`]), if anything, then its sentence, once.
pub(crate) fn located_axiom(name: Option<&str>, sentence: &SentenceKey) -> String {
    match name {
        Some(name) => format!("{name} {}", sentence_location(sentence)),
        None => sentence_location(sentence),
    }
}

/// The `unique_id` of an axiom that carries neither a `UNIQUE_ID` nor a label.
const UNKNOWN_UNIQUE_ID: &str = "UNKNOWN";

/// Why a `symbol-overload` attribute is malformed.
pub(crate) const MALFORMED_OVERLOAD: &str = "symbol-overload must contain two nullary symbols";

/// The readings an axiom's [`KoreAttribute::AxiomReadings`] lists
/// ([`RuleAttributes::frontend_readings`]): string arguments in pairs, the name of a registry
/// row a list may carry, a parameter or a frontend row ([`crate::open_point::Parameter::listed`]),
/// and one of its entry's readings at its point. Empty without the attribute; an error where it
/// is written twice or a pair names no such reading, since what the axiom rests on is then
/// unknown.
pub(crate) fn axiom_readings(
    attributes: &kore::Attributes,
) -> Result<Vec<crate::open_point::ParameterReading>, AxiomError> {
    fn text(argument: &kore::Pattern) -> Result<&str, &'static str> {
        match argument {
            kore::Pattern::String(text) => text
                .as_utf8()
                .map_err(|_| "has an argument that is not UTF-8"),
            _ => Err("has an argument that is not a string"),
        }
    }
    let malformed = |problem: &str| {
        AxiomError::MalformedAttribute(format!(
            "{} {problem}",
            KoreAttribute::AxiomReadings.as_str()
        ))
    };
    let mut lists = attributes.0.iter().filter_map(|attribute| match attribute {
        kore::Pattern::Application { symbol, arguments }
            if symbol.name == KoreAttribute::AxiomReadings.as_str() =>
        {
            Some(arguments)
        }
        _ => None,
    });
    let Some(arguments) = lists.next() else {
        return Ok(Vec::new());
    };
    if lists.next().is_some() {
        return Err(malformed("is written twice"));
    }
    let (pairs, remainder) = arguments.as_chunks::<2>();
    if !remainder.is_empty() {
        return Err(malformed("has arguments that are not in pairs"));
    }
    pairs
        .iter()
        .map(|[parameter, reading]| {
            let (name, reading) = (
                text(parameter).map_err(malformed)?,
                text(reading).map_err(malformed)?,
            );
            let parameter = crate::open_point::Parameter::listed(name)
                .ok_or_else(|| malformed(&format!("names {name}, no registry parameter")))?;
            let reading = parameter
                .readings
                .iter()
                .find(|known| **known == reading)
                .ok_or_else(|| malformed(&format!("names {reading}, no reading of {name}")))?;
            Ok(crate::open_point::ParameterReading {
                parameter: parameter.name,
                reading,
            })
        })
        .collect()
}

/// The `(greater, lesser)` symbols of a `symbol-overload` (or `overload`) attribute, `None`
/// without one; `Err` when its arguments are not two nullary symbol applications.
pub(crate) fn overload_pair(attributes: &kore::Attributes) -> Result<Option<(Name, Name)>, ()> {
    let Some(arguments) = attributes
        .arguments(KoreAttribute::SymbolOverload)
        .or_else(|| attributes.arguments(KoreAttribute::Overload))
    else {
        return Ok(None);
    };
    match arguments {
        [
            kore::Pattern::Application {
                symbol: greater,
                arguments: greater_arguments,
            },
            kore::Pattern::Application {
                symbol: lesser,
                arguments: lesser_arguments,
            },
        ] if greater_arguments.is_empty() && lesser_arguments.is_empty() => Ok(Some((
            greater.name.as_str().into(),
            lesser.name.as_str().into(),
        ))),
        _ => Err(()),
    }
}

/// The parts of a function equation's antecedent: its premise, where one is written before the
/// `requires` (`\and(X, \and(REQ, binders))`), the `requires`, and the argument binders. Every
/// part is a conjunct of the antecedent, so none is dropped: the premise is returned to be read
/// with the rest ([`EquationPremise`]).
#[allow(clippy::type_complexity)]
fn function_conditions(
    condition: &kore::Pattern,
    nullary: bool,
) -> Result<(Option<EquationPremise>, kore::Pattern, Vec<ArgumentBinder>), AxiomError> {
    let kore::Pattern::And { sort, arguments } = condition else {
        return Err(AxiomError::MalformedEquation);
    };
    let [first, second] = arguments.as_slice() else {
        return Err(AxiomError::MalformedEquation);
    };
    if nullary && matches!(second, kore::Pattern::Top { .. }) {
        return Ok((None, first.clone(), Vec::new()));
    }
    if let kore::Pattern::And { arguments, .. } = second
        && arguments
            .first()
            .is_some_and(|pattern| matches!(pattern, kore::Pattern::In { .. }))
    {
        return Ok((None, first.clone(), extract_binders(second)?));
    }
    if let kore::Pattern::And { arguments, .. } = second
        && let [requires, binders] = arguments.as_slice()
    {
        let premise = EquationPremise {
            sort: sort.clone(),
            pattern: first.clone(),
            reading: PremiseReading::Evaluated,
        };
        return Ok((Some(premise), requires.clone(), extract_binders(binders)?));
    }
    Err(AxiomError::MalformedEquation)
}

fn extract_binders(pattern: &kore::Pattern) -> Result<Vec<ArgumentBinder>, AxiomError> {
    match pattern {
        kore::Pattern::Top { .. } => Ok(Vec::new()),
        kore::Pattern::In { left, right, .. } => {
            let kore::Pattern::Variable(variable) = left.as_ref() else {
                return Err(AxiomError::MalformedArgumentBinder);
            };
            Ok(vec![ArgumentBinder {
                variable: variable.clone(),
                pattern: (**right).clone(),
            }])
        }
        kore::Pattern::And { arguments, .. } => {
            let [first, rest] = arguments.as_slice() else {
                return Err(AxiomError::MalformedArgumentBinder);
            };
            let kore::Pattern::In { left, right, .. } = first else {
                return Err(AxiomError::MalformedArgumentBinder);
            };
            let kore::Pattern::Variable(variable) = left.as_ref() else {
                return Err(AxiomError::MalformedArgumentBinder);
            };
            let mut result = vec![ArgumentBinder {
                variable: variable.clone(),
                pattern: (**right).clone(),
            }];
            result.extend(extract_binders(rest)?);
            Ok(result)
        }
        _ => Err(AxiomError::MalformedArgumentBinder),
    }
}

fn extract_existentials(mut pattern: kore::Pattern) -> (kore::Pattern, Vec<kore::Variable>) {
    let mut variables = Vec::new();
    while let kore::Pattern::Exists { variable, body, .. } = &mut pattern {
        variables.push(variable.as_ref().clone());
        pattern = std::mem::replace(body.as_mut(), kore::Pattern::String(String::new().into()));
    }
    (pattern, variables)
}

fn parse_concreteness(attributes: &kore::Attributes) -> Result<Concreteness, AxiomError> {
    let concrete = attribute_constrained_variables(attributes, KoreAttribute::Concrete)?;
    let symbolic = attribute_constrained_variables(attributes, KoreAttribute::Symbolic)?;
    match (concrete, symbolic) {
        (None, None) => Ok(Concreteness::Unconstrained),
        (Some(concrete), Some(_)) if concrete.is_empty() => {
            Err(AxiomError::ConcretenessOverlap("all concrete".into()))
        }
        (Some(_), Some(symbolic)) if symbolic.is_empty() => {
            Err(AxiomError::ConcretenessOverlap("all symbolic".into()))
        }
        (Some(concrete), None) if concrete.is_empty() => {
            Ok(Concreteness::All(ConstraintKind::Concrete))
        }
        (None, Some(symbolic)) if symbolic.is_empty() => {
            Ok(Concreteness::All(ConstraintKind::Symbolic))
        }
        (concrete, symbolic) => {
            let concrete = concrete.unwrap_or_default();
            let symbolic = symbolic.unwrap_or_default();
            let concrete = parse_constrained_variables(concrete, ConstraintKind::Concrete);
            let symbolic = parse_constrained_variables(symbolic, ConstraintKind::Symbolic);
            let overlap = concrete
                .keys()
                .collect::<BTreeSet<_>>()
                .intersection(&symbolic.keys().collect())
                .next()
                .cloned();
            if let Some((name, sort)) = overlap {
                return Err(AxiomError::ConcretenessOverlap(format!(
                    "{name}:{}",
                    crate::externalize::sort(sort)
                )));
            }
            Ok(Concreteness::Some(
                concrete.into_iter().chain(symbolic).collect(),
            ))
        }
    }
}

fn attribute_constrained_variables(
    attributes: &kore::Attributes,
    attribute: KoreAttribute,
) -> Result<Option<Vec<(Name, Sort)>>, AxiomError> {
    let Some(arguments) = attributes.arguments(attribute) else {
        return Ok(None);
    };
    arguments
        .iter()
        .map(|argument| match argument {
            kore::Pattern::Variable(variable) => Ok((
                Name::from(variable.name.as_str()),
                attribute_sort(&variable.sort)
                    .ok_or_else(|| AxiomError::MalformedAttribute(attribute.as_str().into()))?,
            )),
            // Older generated definitions encoded the same pair as a string.
            kore::Pattern::String(value) => {
                let text = value
                    .as_utf8()
                    .map_err(|_| AxiomError::MalformedAttribute(attribute.as_str().into()))?;
                let invalid = || AxiomError::InvalidConcreteness(text.to_owned());
                let (name, sort) = text.split_once(':').ok_or_else(invalid)?;
                let sort = if sort.contains('{') {
                    let kore::Pattern::Top { ref sort } =
                        k_rust_kore::kore::parser::parse_pattern(&format!("\\top{{{sort}}}()"))
                            .map_err(|_| invalid())?
                    else {
                        return Err(invalid());
                    };
                    attribute_sort(sort).ok_or_else(invalid)?
                } else {
                    Sort::simple(sort)
                };
                Ok((Name::from(name), sort))
            }
            _ => Err(AxiomError::MalformedAttribute(attribute.as_str().into())),
        })
        .collect::<Result<Vec<_>, _>>()
        .map(Some)
}

fn attribute_sort(sort: &kore::Sort) -> Option<Sort> {
    match sort {
        kore::Sort::Application { name, arguments } => Some(Sort::application(
            name.as_str(),
            arguments
                .iter()
                .map(attribute_sort)
                .collect::<Option<_>>()?,
        )),
        kore::Sort::Variable(_) => None,
    }
}

fn parse_constrained_variables(
    variables: Vec<(Name, Sort)>,
    kind: ConstraintKind,
) -> BTreeMap<(Name, Sort), ConstraintKind> {
    variables
        .into_iter()
        .map(|variable| (variable, kind))
        .collect()
}

/// Whether the load sets aside the axiom `pattern` carrying `attributes`: it carries
/// `constructor{}()` and is an `\or`, a `\bottom`, a `\not`, or an `\implies` whose conclusion is
/// no `\equals` (kompile's no-junk, no-confusion and injectivity sentences are of these shapes),
/// or, without it, it is a no-junk listing ([`no_junk_listing`]). An attribute-less `\or` with
/// any other operand (a diagonal, a free or fixed argument) is no such listing and is refused
/// at the load as a sentence of the theory it does not read (k-rust-a8's ruling (b) of
/// 2026-12-05, NOJUNKFORM-2: listings only).
/// No rule is built from such an axiom, so the backend reads none of it: whether the text's
/// other readers read what it states is the whole text's matter (`k_rust::whole_text`, the
/// `constructor-axiom-unread` form), which asks this same test so the two never part.
#[must_use]
pub fn constructor_axiom_set_aside(pattern: &kore::Pattern, attributes: &kore::Attributes) -> bool {
    if !attributes.has(KoreAttribute::Constructor) {
        return no_junk_listing(pattern, attributes).is_some();
    }
    match pattern {
        kore::Pattern::Or { .. } | kore::Pattern::Bottom { .. } | kore::Pattern::Not { .. } => true,
        kore::Pattern::Implies { right, .. } => {
            !matches!(right.as_ref(), kore::Pattern::Equals { .. })
        }
        _ => false,
    }
}

/// The sort `S` and the generators' heads, left to right with their sort parameters, of the
/// axiom `pattern` carrying `attributes` where it is a no-junk listing: with no `\forall`
/// prefix, an `\or{S}` whose operands, nested `\or`s at `S` flattened, are each `\bottom{S}()`
/// or a generator listing, at least one a listing. A listing is `\exists{S} X1. .. \exists{S}
/// Xk. g(Y1, .., Yk)` whose arguments are pairwise distinct element variables and whose binders
/// bind exactly those variables, each once, in any order (`\exists` binders commute). It denotes
/// the union of `g`'s values over every argument tuple, `g`'s whole image
/// (introduction-to-matching-logic.tex:704-715); a repeated argument (a diagonal), a free
/// variable, a binder no argument uses or an argument that is no variable each denote less, or
/// other, than that image, and the `\or` is then no listing.
///
/// An axiom holds where its pattern denotes the whole carrier, and `\or` is associative with
/// unit `\bottom` (introduction-to-matching-logic.tex:732-741), so a listing states that every
/// element of `S` is in some generator's image, with or without a `\bottom` operand, and
/// whatever its attributes (kk:t396-ctor-attribute-alone (3)); it equates no two terms, each
/// generator ranging over all its arguments (KCore's ruling Q-O6 (4) of 2026-12-04). An axiom
/// carrying `simplification{}()` is a claim, not a sentence (kk:t217), and is no listing here.
///
/// This is the one predicate by which every reader selects a no-junk sentence (k-rust-a8's
/// ruling (a) of 2026-12-05, NOJUNKFORM-2): the load's setting aside
/// ([`constructor_axiom_set_aside`]), the overload-cleanliness exemption and its completeness
/// check (`definition::overload_unclean_by`, `incomplete_no_junk`), the finite constructor
/// domains (`definition::collect_finite_sort_constructors`), and the whole text's confinement
/// readers (`k_rust::whole_text`), so no sentence is exempt where it is not also counted.
#[must_use]
pub fn no_junk_listing<'p>(
    pattern: &'p kore::Pattern,
    attributes: &kore::Attributes,
) -> Option<(&'p kore::Sort, Vec<&'p kore::Symbol>)> {
    fn operands<'p>(
        pattern: &'p kore::Pattern,
        sort: &kore::Sort,
        out: &mut Vec<&'p kore::Pattern>,
    ) {
        match pattern {
            kore::Pattern::Or {
                sort: own,
                arguments,
            } if own == sort => {
                for argument in arguments {
                    operands(argument, sort, out);
                }
            }
            other => out.push(other),
        }
    }
    fn listing<'p>(operand: &'p kore::Pattern, sort: &kore::Sort) -> Option<&'p kore::Symbol> {
        let mut binders = Vec::<&kore::Variable>::new();
        let mut body = operand;
        while let kore::Pattern::Exists {
            sort: own,
            variable,
            body: inner,
        } = body
        {
            if own != sort || binders.iter().any(|seen| seen.name == variable.name) {
                return None;
            }
            binders.push(variable);
            body = inner;
        }
        let kore::Pattern::Application { symbol, arguments } = body else {
            return None;
        };
        let mut seen = Vec::<&kore::Variable>::new();
        for argument in arguments {
            let kore::Pattern::Variable(variable) = argument else {
                return None;
            };
            if variable.kind != kore::VariableKind::Element
                || seen.contains(&variable)
                || !binders.contains(&variable)
            {
                return None;
            }
            seen.push(variable);
        }
        (seen.len() == binders.len()).then_some(symbol)
    }
    if attributes.has(KoreAttribute::Simplification) {
        return None;
    }
    let kore::Pattern::Or { sort, .. } = pattern else {
        return None;
    };
    let mut flat = Vec::new();
    operands(pattern, sort, &mut flat);
    let mut heads = Vec::new();
    for operand in flat {
        match operand {
            kore::Pattern::Bottom { sort: own } if own == sort => {}
            operand => heads.push(listing(operand, sort)?),
        }
    }
    (!heads.is_empty()).then_some((sort, heads))
}

fn is_injection(pattern: &kore::Pattern) -> bool {
    matches!(pattern, kore::Pattern::Application { symbol, .. } if symbol.is(WellKnownSymbol::Inj))
}

#[cfg(test)]
mod tests {
    use k_rust_kore::kore::parser::{parse_definition, parse_sentence};

    use super::*;

    fn classify(source: &str) -> Result<Option<ClassifiedAxiom>, AxiomError> {
        let sentence = parse_sentence(source).expect("axiom should parse");
        let kore::Sentence::Axiom {
            parameters,
            pattern,
            attributes,
        } = sentence
        else {
            panic!("expected axiom");
        };
        classify_axiom(
            "MAIN".into(),
            parameters.into_iter().map(Into::into).collect(),
            &pattern,
            &attributes,
        )
    }

    /// The rule index's roots read a clash where a root is an overload member as resting on a
    /// reading (kk:t407-overload-uncovered's, `ConstructorGround::OverloadMember`), never as
    /// written or reading-free: a conjunction of `p` and `s`, or of `p` and `e`, is not empty,
    /// and a separation of such roots is left to the matcher. The contrast differs only in the
    /// roots: `c` and `e`, constructors outside every family no sentence equates, make an empty
    /// conjunction and a separation that reads nothing. A ruled member keys `Anything` on both
    /// sides, so the index reaches these roots only through another key.
    #[test]
    fn an_overload_member_root_is_kept_for_the_matcher() {
        for (name, text) in [
            (
                "not_closed",
                include_str!("../tests/fixtures/overload-lift-arguments.kore"),
            ),
            (
                "closed",
                include_str!("../tests/fixtures/overload-lift-arguments-meet-closed.kore"),
            ),
        ] {
            let syntax = parse_definition(text).expect("the definition parses");
            let definition =
                BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
            let term = |source: &str| {
                definition
                    .internalize_term(
                        &k_rust_kore::kore::parser::parse_pattern(source).expect("the term parses"),
                        &[],
                    )
                    .expect("the term internalizes")
            };
            let p = term("p{}(X:SortInt{}, c{}(), a{}())");
            let s = term("s{}(Y:SortKey{}, c{}(), a{}())");
            let e = term("e{}()");
            let c = term("c{}()");
            let [p_root, s_root, e_root, c_root] = [&p, &s, &e, &c].map(HeadRoot::of);
            let (p_root, s_root, e_root, c_root) = (
                p_root.as_ref(),
                s_root.as_ref(),
                e_root.as_ref(),
                c_root.as_ref(),
            );
            assert_eq!(HeadRoot::of_conjunction(p_root, s_root), None, "{name}");
            assert_eq!(HeadRoot::of_conjunction(p_root, e_root), None, "{name}");
            assert_eq!(
                HeadRoot::of_conjunction(c_root, e_root),
                Some(HeadRoot::Empty),
                "{name}"
            );
            assert!(
                HeadRoot::separation_reads_the_attribute(p_root, s_root),
                "{name}"
            );
            assert!(
                HeadRoot::separation_reads_the_attribute(e_root, p_root),
                "{name}"
            );
            assert!(
                HeadRoot::separation_reads_the_attribute(p_root, e_root),
                "{name}"
            );
            assert!(
                !HeadRoot::separation_reads_the_attribute(c_root, e_root),
                "{name}"
            );
            for side in [KeySide::Rule, KeySide::Subject] {
                assert_eq!(cell_entry(&definition, &p, side).0, CellIndex::Anything);
                assert_eq!(
                    cell_entry(&definition, &e, side).0,
                    CellIndex::Constructor("e".into())
                );
            }
        }
    }

    #[test]
    fn overload_classification_precedes_algebraic_tags() {
        for overload in ["overload", "symbol-overload"] {
            let source = format!(
                r"axiom{{R}} \equals{{SortS{{}}, R}}(g{{}}(X:SortS{{}}), h{{}}(X:SortS{{}})) [{overload}{{}}(g{{}}(), h{{}}()), idem{{}}()]"
            );
            let kore::Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = parse_sentence(&source).expect("overload axiom should parse")
            else {
                panic!("expected axiom");
            };
            assert_eq!(algebraic_axiom_roots(&pattern, &attributes), None);
            let classified = classify(&source).expect("overload axiom should classify");
            assert!(matches!(classified, Some(ClassifiedAxiom::Function { .. })));
            assert_eq!(
                classified.expect("classified").attributes().overload,
                Some((Name::from("g"), Name::from("h")))
            );
        }
    }

    #[test]
    fn algebraic_classification_uses_the_recorded_roots_and_tags() {
        for (sides, expected_roots) in [
            (
                "g{}(X:SortS{}), h{}(X:SortS{})",
                vec![Name::from("g"), Name::from("h")],
            ),
            ("g{}(X:SortS{}), X:SortS{}", vec![Name::from("g")]),
            ("X:SortS{}, h{}(X:SortS{})", vec![Name::from("h")]),
        ] {
            for (tag, expected_fact) in [
                ("assoc", AlgebraicAxioms::assoc()),
                ("comm", AlgebraicAxioms::comm()),
                ("idem", AlgebraicAxioms::idem()),
                ("unit", AlgebraicAxioms::unit()),
            ] {
                let source = format!(r"axiom{{R}} \equals{{SortS{{}}, R}}({sides}) [{tag}{{}}()]");
                let sentence = parse_sentence(&source).expect("algebraic axiom should parse");
                let kore::Sentence::Axiom {
                    pattern,
                    attributes,
                    ..
                } = sentence
                else {
                    panic!("expected axiom");
                };
                assert_eq!(
                    algebraic_axiom_roots(&pattern, &attributes),
                    Some(Ok((expected_fact, expected_roots.clone())))
                );
                assert!(
                    classify(&source)
                        .expect("tagged equation should classify")
                        .is_none()
                );
            }
        }
        assert!(matches!(
            classify(r"axiom{R} \equals{SortS{}, R}(X:SortS{}, Y:SortS{}) [comm{}()]"),
            Err(AxiomError::MalformedEquation)
        ));
    }

    fn top_rhs_definition(axiom: &str) -> Result<BackendDefinition, DefinitionError> {
        let source = format!(
            r#"[]
            module MAIN
                sort SortS{{}} []
                symbol f{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
                symbol a{{}}() : SortS{{}} [constructor{{}}()]
                {axiom}
            endmodule []"#
        );
        BackendDefinition::internalize(
            &parse_definition(&source).expect("definition should parse"),
            "MAIN",
        )
    }

    fn function_binder_definition() -> BackendDefinition {
        BackendDefinition::internalize(
            &parse_definition(
                r#"[]
                module MAIN
                    sort SortS{} []
                    sort SortT{} []
                    symbol unary{}(SortS{}) : SortS{} [function{}()]
                    symbol binary{}(SortS{}, SortS{}) : SortS{} [function{}()]
                    symbol wrap{}(SortS{}) : SortS{} [constructor{}()]
                    symbol a{}() : SortS{} [constructor{}()]
                    symbol b{}() : SortS{} [constructor{}()]
                    symbol c{}() : SortS{} [constructor{}()]
                    symbol d{}() : SortS{} [constructor{}()]
                    symbol e{}() : SortS{} [constructor{}()]
                    symbol other{}() : SortT{} [constructor{}()]
                    symbol result{}() : SortS{} [constructor{}()]
                    axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, wrap{}(K0:SortS{}))) []
                    axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, a{}())) []
                    axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, b{}())) []
                    axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, c{}())) []
                    axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, d{}())) []
                    axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, e{}())) []
                    axiom{R} \exists{R}(Val:SortT{}, \equals{SortT{}, R}(Val:SortT{}, other{}())) []
                    axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, result{}())) []
                endmodule []"#,
            )
            .expect("definition should parse"),
            "MAIN",
        )
        .expect("definition should internalize")
    }

    fn internalize_function(source: &str) -> Result<Vec<InternalizedRule>, DefinitionError> {
        let classified = classify(source)
            .expect("axiom should classify")
            .expect("axiom should be executable");
        internalize_axiom(
            &function_binder_definition(),
            &classified,
            &("MAIN".into(), 0),
        )
    }

    fn function_lhs_argument_names(rules: &[InternalizedRule]) -> Vec<Vec<String>> {
        rules
            .iter()
            .map(|rule| {
                let InternalizedRule::Term(RuleKind::Function, rule) = rule else {
                    panic!("expected function rule");
                };
                let TermKind::Application { arguments, .. } = rule.lhs.kind() else {
                    panic!("expected function application lhs");
                };
                arguments
                    .iter()
                    .map(|argument| {
                        let TermKind::Application { symbol, .. } = argument.kind() else {
                            panic!("expected constructor application argument");
                        };
                        symbol.name.to_string()
                    })
                    .collect()
            })
            .collect()
    }

    #[test]
    fn nested_written_conditions_internalize_like_top_level_requires() {
        let definition = function_binder_definition();
        for condition in [
            r"\top{SortS{}}()",
            r"\and{SortS{}}(\top{SortS{}}(), \equals{SortS{},SortS{}}(a{}(), b{}()))",
        ] {
            let internalize = |lhs: &str| {
                let axiom = classify(&format!(
                    r"axiom{{}} \rewrites{{SortS{{}}}}({lhs}, result{{}}()) []",
                ))
                .unwrap()
                .unwrap();
                internalize_axiom(&definition, &axiom, &("MAIN".into(), 0)).unwrap()
            };
            let nested = internalize(&format!(
                r"\and{{SortS{{}}}}(wrap{{}}(\and{{SortS{{}}}}(a{{}}(), {condition})), \top{{SortS{{}}}}())",
            ));
            let top_level = internalize(&format!(
                r"\and{{SortS{{}}}}(wrap{{}}(a{{}}()), {condition})",
            ));
            assert_eq!(nested, top_level);
        }
    }

    #[test]
    fn internalizes_top_right_hand_sides_of_simplifications() {
        let definition = top_rhs_definition(
            r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    f{}(X:SortS{}),
                    \and{SortS{}}(\top{SortS{}}(), \top{SortS{}}())
                )
            ) [label{}("erase-f"), simplification{}()]
            "#,
        )
        .expect("a simplification equation may have a top RHS");
        let rule = definition
            .simplification_theory()
            .values()
            .flat_map(|groups| groups.values())
            .flatten()
            .next()
            .expect("simplification rule should be indexed");

        assert!(matches!(rule.rhs, RuleRhs::Top));
    }

    /// A function equation whose right-hand side is `\top`, with or without predicates, or only a
    /// predicate, states that the application is every value of its sort or none; it is refused
    /// at load, naming the equation by its label, written position and head. Its simplification
    /// counterpart loads
    /// (`internalizes_top_right_hand_sides_of_simplifications`).
    #[test]
    fn top_right_hand_sides_are_rejected_on_function_equations() {
        for (case, right) in [
            ("top", r"\and{SortS{}}(\top{SortS{}}(), \top{SortS{}}())"),
            (
                "top-ensures",
                r"\and{SortS{}}(\top{SortS{}}(), \equals{SortS{}, SortS{}}(X0:SortS{}, a{}()))",
            ),
            (
                "predicate",
                r"\and{SortS{}}(\ceil{SortS{}, SortS{}}(X0:SortS{}), \top{SortS{}}())",
            ),
        ] {
            let error = top_rhs_definition(&format!(
                r#"
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortS{{}}, R}}(X0:SortS{{}}, a{{}}()), \top{{R}}())),
                    \equals{{SortS{{}}, R}}(f{{}}(X0:SortS{{}}), {right})
                ) [label{{}}("top-f"),
                   org'Stop'kframework'Stop'attributes'Stop'Location{{}}("Location(7,3,7,30)"),
                   org'Stop'kframework'Stop'attributes'Stop'Source{{}}("Source(/src/skip.k)")]
                "#
            ))
            .expect_err("a function equation must give its application a term");
            assert!(
                matches!(error, DefinitionError::RulePattern(_)),
                "{case}: {error:?}"
            );
            let message = error.to_string();
            assert!(
                message.contains("function equation top-f at /src/skip.k:7:3 of f gives no term"),
                "{case}: {message}"
            );
            assert!(
                message.contains("every value of its sort or none"),
                "{case}: {message}"
            );
        }
    }

    #[test]
    fn top_right_hand_sides_are_rejected_on_rewrite_axioms() {
        let error = top_rhs_definition(
            r#"
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(a{}(), \top{SortS{}}()),
                \and{SortS{}}(\top{SortS{}}(), \top{SortS{}}())
            ) [label{}("invalid-top-rewrite")]
            "#,
        )
        .expect_err("an executable rewrite still requires a term RHS");

        assert_eq!(
            error,
            DefinitionError::RulePattern(RulePatternError::MissingTerm)
        );
    }

    #[test]
    fn classifies_rewrites_and_extracts_rhs_existentials() {
        let classified = classify(
            r#"axiom{} \rewrites{S{}}(
                \and{S{}}(lhs{}(X:S{}), \top{S{}}()),
                \exists{S{}}(Y:S{}, rhs{}(Y:S{}))
            ) [label{}("step"), priority{}("42")]"#,
        )
        .expect("axiom should classify")
        .expect("axiom should be executable");

        let ClassifiedAxiom::Rewrite {
            existentials,
            attributes,
            ..
        } = classified
        else {
            panic!("expected rewrite");
        };
        assert_eq!(existentials.len(), 1);
        assert_eq!(existentials[0].name, "Y");
        assert_eq!(attributes.priority, 42);
        assert_eq!(attributes.label.as_deref(), Some("step"));
        assert_eq!(attributes.unique_id, "step");
    }

    /// A bare term left side `L` and `\and{S}(L, \top{S}())` denote one pattern, so the two
    /// spellings classify as one axiom, for every term shape: an application with arguments, a
    /// constant, a variable, a domain value and an associative application.
    #[test]
    fn bare_term_rewrite_left_sides_classify_as_their_conjunction_with_top() {
        for left in [
            r"lhs{}(X:S{}, c{}())",
            r"c{}()",
            r"X:S{}",
            r#"\dv{S{}}("1")"#,
            r"\left-assoc{}(cons{}(c{}(), X:S{}, c{}()))",
        ] {
            let attributes = r#"[label{}("step"), priority{}("42")]"#;
            let bare = classify(&format!(
                r"axiom{{}} \rewrites{{S{{}}}}({left}, \exists{{S{{}}}}(Y:S{{}}, rhs{{}}(Y:S{{}}))) {attributes}"
            ))
            .unwrap_or_else(|error| panic!("{left}: the bare left side classifies: {error}"))
            .expect("the axiom is executable");
            let wrapped = classify(&format!(
                r"axiom{{}} \rewrites{{S{{}}}}(\and{{S{{}}}}({left}, \top{{S{{}}}}()), \exists{{S{{}}}}(Y:S{{}}, rhs{{}}(Y:S{{}}))) {attributes}"
            ))
            .expect("the wrapped left side classifies")
            .expect("the axiom is executable");
            assert_eq!(bare, wrapped, "{left}");
            let ClassifiedAxiom::Rewrite { lhs, .. } = &bare else {
                panic!("{left}: expected a rewrite");
            };
            assert!(
                matches!(lhs, kore::Pattern::And { arguments, .. }
                    if matches!(arguments.as_slice(), [_, kore::Pattern::Top { .. }])),
                "{left}: {lhs:?}"
            );
        }
    }

    /// A rewrite reads its left side only through what it denotes, so a bare left side that is
    /// no term and its conjunction with `\top` give one result: the same classified axiom, whose
    /// left side is the conjunction. Whatever a later step does with the wrapped left side, it
    /// does with the bare one.
    #[test]
    fn bare_non_term_rewrite_left_sides_classify_as_their_conjunction_with_top() {
        for left in [
            r"\top{S{}}()",
            r"\bottom{S{}}()",
            r"\equals{S{}, S{}}(X:S{}, c{}())",
            r"\or{S{}}(c{}(), d{}())",
            r"\not{S{}}(c{}())",
            r"\exists{S{}}(X:S{}, lhs{}(X:S{}))",
        ] {
            let bare = classify(&format!(
                r"axiom{{}} \rewrites{{S{{}}}}({left}, rhs{{}}()) []"
            ));
            let wrapped = classify(&format!(
                r"axiom{{}} \rewrites{{S{{}}}}(\and{{S{{}}}}({left}, \top{{S{{}}}}()), rhs{{}}()) []"
            ));
            assert_eq!(bare, wrapped, "{left}");
            assert!(
                matches!(&bare, Ok(Some(ClassifiedAxiom::Rewrite { lhs: kore::Pattern::And { arguments, .. }, .. }))
                    if matches!(arguments.as_slice(), [_, kore::Pattern::Top { .. }])),
                "{left}: {bare:?}"
            );
        }
        assert!(matches!(
            classify(r"axiom{} \rewrites{S{}}(c{}(), rhs{}()) []"),
            Ok(Some(ClassifiedAxiom::Rewrite { .. }))
        ));
    }

    #[test]
    fn rewrite_axioms_keep_their_concreteness_attribute() {
        let classified = classify(
            r#"axiom{} \rewrites{S{}}(
                \and{S{}}(lhs{}(X:S{}), \top{S{}}()), rhs{}()
            ) [symbolic{}()]"#,
        )
        .expect("axiom should classify")
        .expect("axiom should be executable");

        let ClassifiedAxiom::Rewrite { attributes, .. } = classified else {
            panic!("expected rewrite");
        };
        assert_eq!(
            attributes.concreteness,
            Concreteness::All(ConstraintKind::Symbolic)
        );
    }

    #[test]
    fn classifies_function_argument_binders() {
        let classified = classify(
            r#"axiom{R} \implies{R}(
                \and{R}(
                    \top{R}(),
                    \and{R}(
                        \in{S{}, R}(X:S{}, arg{}()),
                        \top{R}()
                    )
                ),
                \equals{S{}, R}(
                    f{}(X:S{}),
                    \and{S{}}(result{}(), \top{S{}}())
                )
            ) [concrete{}(X:S{})]"#,
        )
        .expect("axiom should classify")
        .expect("axiom should be executable");

        let ClassifiedAxiom::Function {
            binders,
            attributes,
            ..
        } = classified
        else {
            panic!("expected function equation");
        };
        assert_eq!(binders.len(), 1);
        assert_eq!(binders[0].variable.name, "X");
        assert_eq!(
            attributes.concreteness,
            Concreteness::Some(BTreeMap::from([(
                (Name::from("X"), Sort::simple("S")),
                ConstraintKind::Concrete,
            )]))
        );
    }

    #[test]
    fn classifies_concreteness_constraints_with_full_sorts() {
        let classified = classify_parametric_concreteness("concrete{}(X:SortM{SortA{}})")
            .expect("a closed parametric constraint should classify");
        let ClassifiedAxiom::Simplification { attributes, .. } = classified else {
            panic!("expected simplification equation");
        };
        assert_eq!(
            attributes.concreteness,
            Concreteness::Some(BTreeMap::from([(
                (
                    Name::from("X"),
                    Sort::application("SortM", vec![Sort::simple("SortA")]),
                ),
                ConstraintKind::Concrete,
            )]))
        );
    }

    fn classify_parametric_concreteness(attribute: &str) -> Result<ClassifiedAxiom, AxiomError> {
        let source = format!(
            r#"[]
            module MAIN
                sort SortM{{W}} []
                sort SortA{{}} []
                sort SortS{{}} []
                symbol f{{}}(SortM{{SortA{{}}}}) : SortS{{}} [function{{}}()]
                symbol a{{}}() : SortS{{}} [constructor{{}}()]
                axiom{{R, S}} \implies{{R}}(
                    \top{{R}}(),
                    \equals{{SortS{{}}, R}}(
                        f{{}}(X:SortM{{SortA{{}}}}),
                        \and{{SortS{{}}}}(a{{}}(), \top{{SortS{{}}}}())
                    )
                ) [simplification{{}}(), {attribute}]
            endmodule []"#
        );
        let definition = parse_definition(&source).expect("definition should parse");
        let kore::Sentence::Axiom {
            parameters,
            pattern,
            attributes,
        } = definition.modules[0].sentences.last().unwrap()
        else {
            panic!("expected axiom");
        };
        classify_axiom(
            "MAIN".into(),
            parameters.iter().cloned().map(Into::into).collect(),
            pattern,
            attributes,
        )
        .map(|classified| classified.expect("axiom should be executable"))
    }

    #[test]
    fn legacy_concreteness_strings_keep_full_sorts() {
        for (attribute, sort) in [
            (
                r#"concrete{}("X:SortM{SortA{}}")"#,
                Sort::application("SortM", vec![Sort::simple("SortA")]),
            ),
            (r#"concrete{}("X:SortS")"#, Sort::simple("SortS")),
        ] {
            let ClassifiedAxiom::Simplification { attributes, .. } =
                classify_parametric_concreteness(attribute).expect("legacy entry should classify")
            else {
                panic!("expected simplification equation");
            };
            assert_eq!(
                attributes.concreteness,
                Concreteness::Some(BTreeMap::from([(
                    (Name::from("X"), sort),
                    ConstraintKind::Concrete,
                )]))
            );
        }
    }

    #[test]
    fn concreteness_constraints_reject_sort_variables() {
        assert_eq!(
            classify_parametric_concreteness("symbolic{}(X:SortM{S})").unwrap_err(),
            AxiomError::MalformedAttribute("symbolic".into())
        );
    }

    #[test]
    fn malformed_legacy_concreteness_strings_are_rejected() {
        for text in ["X", "X:SortM{SortA{}", "X:SortM{S}"] {
            assert_eq!(
                classify_parametric_concreteness(&format!(r#"concrete{{}}("{text}")"#))
                    .unwrap_err(),
                AxiomError::InvalidConcreteness(text.into())
            );
        }
    }

    #[test]
    fn concreteness_overlap_reports_the_full_sort() {
        assert_eq!(
            classify_parametric_concreteness(
                "concrete{}(X:SortM{SortA{}}), symbolic{}(X:SortM{SortA{}})"
            )
            .unwrap_err(),
            AxiomError::ConcretenessOverlap("X:SortM{SortA{}}".into())
        );
    }

    #[test]
    fn expands_a_disjunctive_function_argument_binder() {
        let rules = internalize_function(
            r#"axiom{R} \implies{R}(
                \and{R}(
                    \equals{SortS{}, R}(a{}(), a{}()),
                    \and{R}(
                        \in{SortS{}, R}(
                            X:SortS{},
                            \or{SortS{}}(a{}(), b{}())
                        ),
                        \top{R}()
                    )
                ),
                \equals{SortS{}, R}(
                    unary{}(X:SortS{}),
                    \and{SortS{}}(
                        result{}(),
                        \ceil{SortS{}, SortS{}}(a{}())
                    )
                )
            ) [
                label{}("disjunctive-binder"),
                priority{}("17"),
                org'Stop'kframework'Stop'attributes'Stop'Source{}("Source(fixture.k)"),
                org'Stop'kframework'Stop'attributes'Stop'Location{}("Location(3,1,7,2)")
            ]"#,
        )
        .expect("each binder disjunct should produce a function rule");

        assert_eq!(
            function_lhs_argument_names(&rules),
            vec![vec![String::from("a")], vec![String::from("b")]]
        );
        let first = match &rules[0] {
            InternalizedRule::Term(_, rule) => rule,
            InternalizedRule::Predicate(_) | InternalizedRule::UnlicensedCeil(_) => unreachable!(),
        };
        let second = match &rules[1] {
            InternalizedRule::Term(_, rule) => rule,
            InternalizedRule::Predicate(_) | InternalizedRule::UnlicensedCeil(_) => unreachable!(),
        };
        assert_eq!(first.rhs, second.rhs);
        assert_eq!(first.requires, second.requires);
        assert_eq!(first.ensures, second.ensures);
        assert_eq!(first.requires.len(), 1);
        assert_eq!(first.ensures.len(), 1);
        assert_eq!(first.attributes, second.attributes);
        assert_eq!(first.attributes.priority, 17);
        assert_eq!(first.attributes.unique_id, "disjunctive-binder");
        assert_eq!(
            first.attributes.origins,
            [RuleOrigin {
                source: Some("Source(fixture.k)".into()),
                location: Some("Location(3,1,7,2)".into()),
                sentence: None,
            }]
        );
    }

    #[test]
    fn expands_nested_disjuncts_across_independent_function_binders() {
        let rules = internalize_function(
            r#"axiom{R} \implies{R}(
                \and{R}(
                    \top{R}(),
                    \and{R}(
                        \in{SortS{}, R}(
                            X:SortS{},
                            \or{SortS{}}(a{}(), \or{SortS{}}(b{}(), c{}()))
                        ),
                        \and{R}(
                            \in{SortS{}, R}(
                                Y:SortS{},
                                \or{SortS{}}(d{}(), e{}())
                            ),
                            \top{R}()
                        )
                    )
                ),
                \equals{SortS{}, R}(
                    binary{}(X:SortS{}, Y:SortS{}),
                    \and{SortS{}}(result{}(), \top{SortS{}}())
                )
            ) [label{}("binder-product")]"#,
        )
        .expect("nested binder disjuncts should form a Cartesian product");

        assert_eq!(
            function_lhs_argument_names(&rules),
            vec![
                vec![String::from("a"), String::from("d")],
                vec![String::from("a"), String::from("e")],
                vec![String::from("b"), String::from("d")],
                vec![String::from("b"), String::from("e")],
                vec![String::from("c"), String::from("d")],
                vec![String::from("c"), String::from("e")],
            ]
        );
    }

    #[test]
    fn rejects_a_wrong_sort_in_a_disjunctive_function_binder() {
        let error = internalize_function(
            r#"axiom{R} \implies{R}(
                \and{R}(
                    \top{R}(),
                    \and{R}(
                        \in{SortS{}, R}(
                            X:SortS{},
                            \or{SortS{}}(a{}(), other{}())
                        ),
                        \top{R}()
                    )
                ),
                \equals{SortS{}, R}(
                    unary{}(X:SortS{}),
                    \and{SortS{}}(result{}(), \top{SortS{}}())
                )
            ) [label{}("wrong-sort-disjunct")]"#,
        )
        .expect_err("every disjunct must match the binder variable sort");

        assert!(matches!(
            error,
            DefinitionError::RulePattern(RulePatternError::BinderSortMismatch(variable))
                if variable.name == "X"
        ));
    }

    /// The rules of the one-argument equation of `unary` whose argument binder is `pattern`.
    fn unary_equation_rules(pattern: &str) -> Vec<InternalizedRule> {
        internalize_function(&format!(
            r#"axiom{{R}} \implies{{R}}(
                \and{{R}}(
                    \top{{R}}(),
                    \and{{R}}(
                        \in{{SortS{{}}, R}}(X:SortS{{}}, {pattern}),
                        \top{{R}}()
                    )
                ),
                \equals{{SortS{{}}, R}}(
                    unary{{}}(X:SortS{{}}),
                    \and{{SortS{{}}}}(result{{}}(), \top{{SortS{{}}}}())
                )
            ) [label{{}}("nested-term-or")]"#
        ))
        .unwrap_or_else(|error| panic!("{pattern}: {error:?}"))
    }

    /// A binder that loaded before nested disjunctions were distributed has a disjunction at
    /// most at its root, nested only in further root disjunctions, and every alternative is a
    /// term (the term reader refused anything else). On such a binder the distribution gives the
    /// alternatives the root split gave, in the same order: the binder is read at a term
    /// position, so its root disjunctions, disjunctions of disjunctions included, are flattened
    /// left to right, and an alternative with no `\or` below its root is its own one
    /// distribution. So every definition that loaded before gets the same function rules.
    #[test]
    fn distribution_of_a_root_disjunction_is_the_former_root_split() {
        // The split of a binder's root disjunction before nested ones were distributed.
        fn root_split(pattern: &kore::Pattern) -> Vec<&kore::Pattern> {
            let kore::Pattern::Or { arguments, .. } = pattern else {
                return vec![pattern];
            };
            if arguments.is_empty() {
                return vec![pattern];
            }
            arguments.iter().flat_map(root_split).collect()
        }
        for binder in [
            r"a{}()",
            r"X:SortS{}",
            r"wrap{}(\and{SortS{}}(Y:SortS{}, a{}()))",
            r"\or{SortS{}}(a{}(), b{}())",
            r"\or{SortS{}}(a{}(), \or{SortS{}}(b{}(), c{}()))",
            r"\or{SortS{}}(\or{SortS{}}(a{}(), b{}()), c{}())",
            r"\or{SortS{}}(\or{SortS{}}(a{}(), wrap{}(b{}())), \or{SortS{}}(\and{SortS{}}(Y:SortS{}, c{}()), Z:SortS{}))",
            r#"\or{SortS{}}(wrap{}(wrap{}(a{}())), \dv{SortS{}}("1"), \and{SortS{}}(Y:SortS{}, wrap{}(Z:SortS{})))"#,
        ] {
            let pattern = k_rust_kore::kore::parser::parse_pattern(binder).unwrap();
            let before = root_split(&pattern)
                .into_iter()
                .cloned()
                .collect::<Vec<_>>();
            assert_eq!(binder_disjuncts(&pattern), before, "{binder}");
        }
    }

    /// A disjunction below a symbol of an argument binder, or below its `\and`, is distributed
    /// to the binder's root: the equation gives the rules of the binder's disjunction of
    /// distributed terms, in the same order.
    #[test]
    fn distributes_a_disjunction_nested_below_a_binder_term_head() {
        for (nested, distributed) in [
            (
                r"wrap{}(\or{SortS{}}(a{}(), b{}()))",
                r"\or{SortS{}}(wrap{}(a{}()), wrap{}(b{}()))",
            ),
            (
                r"wrap{}(wrap{}(\or{SortS{}}(a{}(), \or{SortS{}}(b{}(), c{}()))))",
                r"\or{SortS{}}(wrap{}(wrap{}(a{}())), \or{SortS{}}(wrap{}(wrap{}(b{}())), wrap{}(wrap{}(c{}()))))",
            ),
            (
                r"\and{SortS{}}(Y:SortS{}, \or{SortS{}}(a{}(), b{}()))",
                r"\or{SortS{}}(\and{SortS{}}(Y:SortS{}, a{}()), \and{SortS{}}(Y:SortS{}, b{}()))",
            ),
            (
                r"wrap{}(\and{SortS{}}(Y:SortS{}, \or{SortS{}}(a{}(), b{}())))",
                r"\or{SortS{}}(wrap{}(\and{SortS{}}(Y:SortS{}, a{}())), wrap{}(\and{SortS{}}(Y:SortS{}, b{}())))",
            ),
        ] {
            let rules = unary_equation_rules(nested);
            assert_eq!(
                rules.len(),
                2 + usize::from(nested.contains("c{}")),
                "{nested}"
            );
            assert_eq!(rules, unary_equation_rules(distributed), "{nested}");
        }
    }

    /// A `\bottom` disjunct of an argument binder is no value of its variable, so it gives no
    /// rule.
    #[test]
    fn a_bottom_disjunct_of_a_binder_gives_no_rule() {
        assert_eq!(
            unary_equation_rules(r"\or{SortS{}}(\bottom{SortS{}}(), a{}())"),
            unary_equation_rules(r"a{}()"),
        );
        assert_eq!(
            unary_equation_rules(r"wrap{}(\or{SortS{}}(\or{SortS{}}(), a{}()))"),
            unary_equation_rules(r"wrap{}(a{}())"),
        );
    }

    /// An equation whose right-hand side names its argument variable `X` (an alias of the
    /// matched application, `f(X) #as V`, states `V` as `f(X)`) means by `X` the subject's
    /// argument, and each rule has no unbound variable. Under `X ∈ P` with `P` denoting at most
    /// one element, `X` is `P`: the rule states `P` for `X` in its right-hand side and keeps `P`
    /// alone as the argument. Under a conjunction `P`, the rule binds `X` beside it, as
    /// `\and(P, X)`. An equation whose right-hand side does not name `X` keeps the pattern
    /// alone.
    ///
    /// `wrap`, `a` and the other constructors here have no written one-value sentence, so `P`
    /// holding one denotes at most one element only under kk:t400-ctor-functional's
    /// `one-value` (ruling a8, which sites ask t400 (3)). Internalized outside any run, that
    /// reading is withheld, and the rule binds `X` beside such a `P`, which states the equation
    /// in every reading; `P = Y`, a variable, owes nothing and keeps `P` alone (the contrast).
    #[test]
    fn an_argument_variable_the_right_hand_side_names_is_bound_by_the_left_hand_side() {
        let equation = |binder: &str, right: &str| {
            internalize_function(&format!(
                r#"axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        \top{{R}}(),
                        \and{{R}}(
                            \in{{SortS{{}}, R}}(X:SortS{{}}, {binder}),
                            \top{{R}}()
                        )
                    ),
                    \equals{{SortS{{}}, R}}(
                        unary{{}}(X:SortS{{}}),
                        \and{{SortS{{}}}}({right}, \top{{SortS{{}}}}())
                    )
                ) [label{{}}("argument-named")]"#
            ))
            .unwrap_or_else(|error| panic!("{binder} = {right}: {error:?}"))
            .into_iter()
            .map(|rule| {
                let InternalizedRule::Term(RuleKind::Function, rule) = rule else {
                    panic!("expected function rule");
                };
                let TermKind::Application { arguments, .. } = rule.lhs.kind() else {
                    panic!("expected function application lhs");
                };
                let [argument] = arguments.as_slice() else {
                    panic!("expected one argument");
                };
                (
                    matches!(argument.kind(), TermKind::And(..)),
                    rule.computed_attributes.unbound_variables.is_empty(),
                )
            })
            .collect::<Vec<_>>()
        };
        assert_eq!(
            equation(r"wrap{}(Y:SortS{})", r"wrap{}(X:SortS{})"),
            [(true, true)]
        );
        assert_eq!(
            equation(r"Y:SortS{}", r"wrap{}(X:SortS{})"),
            [(false, true)]
        );
        assert_eq!(
            equation(
                r"\or{SortS{}}(a{}(), wrap{}(Y:SortS{}))",
                r"wrap{}(X:SortS{})"
            ),
            [(true, true), (true, true)]
        );
        assert_eq!(
            equation(
                r"\and{SortS{}}(wrap{}(Y:SortS{}), Z:SortS{})",
                r"wrap{}(X:SortS{})"
            ),
            [(true, true)]
        );
        assert_eq!(
            equation(r"wrap{}(Y:SortS{})", r"wrap{}(Y:SortS{})"),
            [(false, true)]
        );
    }

    #[test]
    fn classifies_a_simplification_without_a_priority_at_priority_fifty() {
        let classified = classify(
            r#"axiom{R} \implies{R}(
                \top{R}(),
                \equals{S{}, R}(f{}(X:S{}), \and{S{}}(X:S{}, \top{S{}}()))
            ) [simplification{}()]"#,
        )
        .expect("axiom should classify")
        .expect("axiom should be executable");

        let ClassifiedAxiom::Simplification { attributes, .. } = classified else {
            panic!("expected simplification");
        };
        assert!(attributes.simplification);
        assert_eq!(attributes.priority, 50);
    }

    #[test]
    fn ignores_generated_constructor_axioms() {
        assert_eq!(
            classify(r#"axiom{} \or{S{}}(constructor{}(), \bottom{S{}}()) [constructor{}()]"#),
            Ok(None)
        );
    }

    /// The numbers each mark states (kk:t02-step-successors [ruling.kore] (1)): a rewrite axiom
    /// whose marks state several keeps them all and ranks by the least
    /// (`rule_order` answers where the readings differ); a function equation of owise beside one
    /// other number ranks by the less (`simplify::scan` answers where the readings differ); two
    /// stated numbers on an equation are unsupported; a priority beside `simplification` is
    /// unsupported.
    #[test]
    fn several_numbers_are_kept_on_a_rewrite_and_unsupported_on_an_equation() {
        let rewrite = |attributes: &str| {
            classify(&format!(
                r#"axiom{{}} \rewrites{{S{{}}}}(
                    \and{{S{{}}}}(lhs{{}}(), \top{{S{{}}}}()), rhs{{}}()
                ) [{attributes}]"#
            ))
        };
        let Ok(Some(ClassifiedAxiom::Rewrite { attributes, .. })) =
            rewrite(r#"priority{}("10"), owise{}()"#)
        else {
            panic!("expected a rewrite rule")
        };
        assert_eq!(attributes.priority, 10);
        assert_eq!(
            attributes.numbers.several(),
            Some(SeveralNumbers::OwiseBeside)
        );
        assert_eq!(
            attributes.numbers.candidates(),
            BTreeSet::from([10, OWISE_NUMBER])
        );
        let Ok(Some(ClassifiedAxiom::Rewrite { attributes, .. })) =
            rewrite(r#"priority{}("60"), priority{}("40")"#)
        else {
            panic!("expected a rewrite rule")
        };
        assert_eq!(attributes.priority, 40);
        assert_eq!(
            attributes.numbers.several(),
            Some(SeveralNumbers::TwoNumbers)
        );
        let Ok(Some(ClassifiedAxiom::Rewrite { attributes, .. })) =
            rewrite(r#"priority{}("40"), priority{}("040")"#)
        else {
            panic!("expected a rewrite rule")
        };
        assert_eq!(
            (attributes.priority, attributes.numbers.several()),
            (40, None)
        );
        let Ok(Some(ClassifiedAxiom::Rewrite { attributes, .. })) =
            rewrite(r#"priority{}("200"), owise{}()"#)
        else {
            panic!("expected a rewrite rule")
        };
        assert_eq!(
            (attributes.priority, attributes.numbers.several()),
            (OWISE_NUMBER, None)
        );
        // A function equation of owise beside another number loads and ranks at the less of the
        // two, equation-owise-beside-priority's pick (40 here, 200 beside 300).
        for (stated, rank) in [(40, 40), (300, OWISE_NUMBER)] {
            let classified = classify(&format!(
                r#"axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(\in{{S{{}}, R}}(X:S{{}}, arg{{}}()), \top{{R}}())),
                    \equals{{S{{}}, R}}(f{{}}(X:S{{}}), \and{{S{{}}}}(result{{}}(), \top{{S{{}}}}()))
                ) [priority{{}}("{stated}"), owise{{}}()]"#
            ));
            let Ok(Some(ClassifiedAxiom::Function { attributes, .. })) = classified else {
                panic!("expected a function equation: {classified:?}")
            };
            assert_eq!(
                (attributes.priority, attributes.numbers.several()),
                (rank, Some(SeveralNumbers::OwiseBeside))
            );
        }
        // Two stated numbers on an equation are ruled by no entry.
        assert_eq!(
            classify(
                r#"axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(f{}(), g{}()))
                    [priority{}("40"), priority{}("60")]"#
            ),
            Err(AxiomError::EquationSeveralNumbers(vec![40, 60]))
        );
        let numbers = AxiomError::EquationSeveralNumbers(vec![40, 60]).to_string();
        assert!(!numbers.contains("registry row"), "{numbers}");
        assert_eq!(
            classify(
                r#"axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(f{}(), g{}()))
                    [priority{}("40"), simplification{}()]"#
            ),
            Err(AxiomError::ConflictingPriorities(vec![
                "priority",
                "simplification"
            ]))
        );
        assert!(AxiomError::EquationSeveralNumbers(vec![]).is_unsupported());
    }

    /// An `owise` rule ranks 200, as K's text gives it, and every number up to the largest the
    /// wire carries exactly ranks as stated. A larger number is valid KORE the backend does not
    /// run; a sign and digits naming a non-negative integer state it, as the registry row
    /// priority-not-a-numeral's policy `nonnegative-numeral-else-unstated` picks `as-integer`
    /// there (`"+40"` ranks 40, `"+0"` and `"-0"` rank 0), and every other string states no
    /// number (kk:t409-priority-not-numeral; `"-5"` and a lone `"+"` are the row's `unstated`).
    /// Moved: `"+40"` was refused naming the row while its default was `unstated` (cause:
    /// KCore's rel64).
    #[test]
    fn owise_ranks_200_and_numbers_rank_as_stated() {
        let rank = |attributes: &str| {
            let source = format!(
                r#"axiom{{}} \rewrites{{S{{}}}}(
                    \and{{S{{}}}}(lhs{{}}(), \top{{S{{}}}}()), rhs{{}}()
                ) [{attributes}]"#
            );
            match classify(&source) {
                Ok(Some(ClassifiedAxiom::Rewrite { attributes, .. })) => Ok(attributes.priority),
                Ok(other) => panic!("expected a rewrite rule: {other:?}"),
                Err(error) => Err(error),
            }
        };
        assert_eq!(rank("owise{}()"), Ok(200));
        assert_eq!(rank(r#"priority{}("254")"#), Ok(254));
        assert_eq!(rank(r#"priority{}("255")"#), Ok(255));
        assert_eq!(rank(r#"priority{}("300")"#), Ok(300));
        assert_eq!(rank(r#"priority{}("060")"#), Ok(60));
        assert_eq!(
            rank(r#"priority{}("9007199254740991")"#),
            Ok(MAX_RULE_PRIORITY)
        );
        for unranked in [
            "9007199254740992",
            "18446744073709551616",
            "99999999999999999999999",
        ] {
            let error = rank(&format!(r#"priority{{}}("{unranked}")"#)).unwrap_err();
            assert_eq!(error, AxiomError::UnsupportedPriority(unranked.into()));
            assert!(error.is_unsupported());
        }
        assert_eq!(rank(r#"priority{}("+40")"#), Ok(40));
        assert_eq!(rank(r#"priority{}("+5")"#), Ok(5));
        assert_eq!(rank(r#"priority{}("+05")"#), Ok(5));
        assert_eq!(rank(r#"priority{}("+0")"#), Ok(0));
        assert_eq!(rank(r#"priority{}("-0")"#), Ok(0));
        // A signed numeral reads its digits as a numeral of digits only does, the wire's bound
        // included.
        assert_eq!(
            rank(r#"priority{}("+9007199254740992")"#),
            Err(AxiomError::UnsupportedPriority("9007199254740992".into()))
        );
        for unstated in ["-5", "+", "-", "+-5"] {
            assert_eq!(
                rank(&format!(r#"priority{{}}("{unstated}")"#)),
                Err(AxiomError::PriorityNotANumeral(PriorityForm::NotDigits(
                    unstated.into()
                ))),
                "{unstated}"
            );
        }
        // The load marks the axioms whose number the pick read (`RuleNumbers::as_integer`), so
        // that a step whose order rests on it asks the reading (`rule_order`); a numeral of
        // digits only is no point of the row.
        let as_integer = |attributes: &str| {
            let source = format!(
                r#"axiom{{}} \rewrites{{S{{}}}}(
                    \and{{S{{}}}}(lhs{{}}(), \top{{S{{}}}}()), rhs{{}}()
                ) [{attributes}]"#
            );
            match classify(&source) {
                Ok(Some(ClassifiedAxiom::Rewrite { attributes, .. })) => {
                    attributes.numbers.as_integer
                }
                other => panic!("expected a rewrite rule: {other:?}"),
            }
        };
        for (attributes, read) in [
            (r#"priority{}("+5")"#, true),
            (r#"priority{}("-0")"#, true),
            (r#"priority{}("40"), priority{}("+60")"#, true),
            (r#"priority{}("5")"#, false),
            (r#"priority{}("05")"#, false),
            ("owise{}()", false),
            ("", false),
        ] {
            assert_eq!(as_integer(attributes), read, "{attributes}");
        }
    }

    /// Every form of a priority attribute that states no decimal numeral of digits only, nor a
    /// sign and digits naming a non-negative integer, is the registry row priority-not-a-numeral
    /// where its policy picks `unstated`, which k-rust does not yet compute (ticket
    /// krust-priority-unstated-follows): the axiom is refused at load as valid KORE the backend
    /// does not run, and the refusal names the row. Contrast: the numeral `"7"` ranks 7, and the
    /// same attribute with sort parameters is the row's form too.
    #[test]
    fn a_priority_that_states_no_numeral_is_refused_naming_its_row() {
        let rank = |attributes: &str| {
            let source = format!(
                r#"axiom{{}} \rewrites{{S{{}}}}(
                    \and{{S{{}}}}(lhs{{}}(), \top{{S{{}}}}()), rhs{{}}()
                ) [{attributes}]"#
            );
            match classify(&source) {
                Ok(Some(ClassifiedAxiom::Rewrite { attributes, .. })) => Ok(attributes.priority),
                Ok(other) => panic!("expected a rewrite rule: {other:?}"),
                Err(error) => Err(error),
            }
        };
        assert_eq!(rank(r#"priority{}("7")"#), Ok(7));
        for (attributes, form) in [
            (r#"priority{}("")"#, PriorityForm::NotDigits(String::new())),
            (r#"priority{}("-1")"#, PriorityForm::NotDigits("-1".into())),
            (r#"priority{}("x1")"#, PriorityForm::NotDigits("x1".into())),
            (r#"priority{S{}}("7")"#, PriorityForm::SortParameters),
            ("priority{}()", PriorityForm::Arguments(0)),
            (r#"priority{}("7", "8")"#, PriorityForm::Arguments(2)),
            ("priority{}(lhs{}())", PriorityForm::NotAString),
            // Beside a numeral attribute, the other form still refuses the axiom.
            (
                r#"priority{}("7"), priority{}("")"#,
                PriorityForm::NotDigits(String::new()),
            ),
        ] {
            let error = rank(attributes).unwrap_err();
            assert_eq!(error, AxiomError::PriorityNotANumeral(form), "{attributes}");
            assert!(error.is_unsupported(), "{attributes}");
            assert!(
                error
                    .to_string()
                    .contains(crate::registry_rows::PRIORITY_NOT_A_NUMERAL),
                "{error}"
            );
        }
        // A simplification's number is no priority attribute: its non-numeral is refused
        // without the row.
        let simplification = classify(
            r#"axiom{R} \implies{R}(\top{R}(), \equals{S{}, R}(lhs{}(), rhs{}()))
                [simplification{}("x")]"#,
        )
        .unwrap_err();
        assert_eq!(simplification, AxiomError::InvalidPriority("x".into()));
        assert!(
            !simplification
                .to_string()
                .contains(crate::registry_rows::PRIORITY_NOT_A_NUMERAL),
            "{simplification}"
        );
    }

    /// priority-not-a-numeral's pick `as-integer` is taken only where a step that orders the
    /// axiom records it (ruling a8): no step over a rewrite axiom with sort parameters, nor over
    /// a ceil axiom, does, so a `"+5"` or `"-0"` there is refused as unsupported, naming the row,
    /// and the pick is not taken. Contrast: the numeral `"5"` loads on both, and `"+5"` on a
    /// rewrite axiom without sort parameters loads (its sort's steps ask the pick).
    #[test]
    fn a_signed_priority_no_step_records_is_refused_naming_its_row() {
        let rewrite = |parameters: &str, attributes: &str| {
            classify(&format!(
                r#"axiom{{{parameters}}} \rewrites{{S{{}}}}(
                    \and{{S{{}}}}(lhs{{}}(), \top{{S{{}}}}()), rhs{{}}()
                ) [{attributes}]"#
            ))
        };
        let ceil = |attributes: &str| {
            classify(&format!(
                r#"axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{SortBool{{}}, R}}(
                    \ceil{{S{{}}, SortBool{{}}}}(lhs{{}}()), \top{{SortBool{{}}}}()
                )) [{attributes}]"#
            ))
        };
        for signed in [r#"priority{}("+5")"#, r#"priority{}("-0")"#] {
            for (refusal, place) in [
                (
                    rewrite("R", signed),
                    AsIntegerUnasked::SortParameterizedRewrite,
                ),
                (ceil(signed), AsIntegerUnasked::Ceil),
            ] {
                let error = refusal.unwrap_err();
                assert_eq!(
                    error,
                    AxiomError::PriorityAsIntegerUnasked(place),
                    "{signed}"
                );
                assert!(error.is_unsupported(), "{error}");
                assert!(
                    error
                        .to_string()
                        .contains(crate::registry_rows::PRIORITY_NOT_A_NUMERAL),
                    "{error}"
                );
            }
            assert!(
                matches!(
                    rewrite("", signed),
                    Ok(Some(ClassifiedAxiom::Rewrite { .. }))
                ),
                "{signed}"
            );
        }
        let digits = r#"priority{}("5")"#;
        assert!(matches!(
            rewrite("R", digits),
            Ok(Some(ClassifiedAxiom::Rewrite { .. }))
        ));
        assert!(matches!(
            ceil(digits),
            Ok(Some(ClassifiedAxiom::Ceil { .. }))
        ));
    }

    fn collapse(sources: &[(&str, usize)]) -> Vec<ClassifiedAxiom> {
        collapse_equal_axioms(sources.iter().map(|&(source, sentence)| {
            let axiom = classify(source)
                .expect("axiom should classify")
                .expect("axiom should be a rule");
            (axiom, (Name::from("MAIN"), sentence))
        }))
        .into_iter()
        .map(|(axiom, _)| axiom)
        .collect()
    }

    fn origin_locations(axiom: &ClassifiedAxiom) -> Vec<&str> {
        axiom
            .attributes()
            .origins
            .iter()
            .map(|origin| {
                origin
                    .location
                    .as_deref()
                    .expect("fixture origins have a location")
            })
            .collect()
    }

    /// `pair(L0, L1) /\ C = a() => R`, with the side condition inside the left-hand side.
    fn guarded_rewrite(left: [&str; 2], condition: &str, result: &str, attributes: &str) -> String {
        let [first, second] = left;
        format!(
            r#"axiom{{}} \rewrites{{SortS{{}}}}(
                \and{{SortS{{}}}}(
                    pair{{}}({first}:SortS{{}}, {second}:SortS{{}}),
                    \equals{{SortS{{}}, SortS{{}}}}({condition}:SortS{{}}, a{{}}())
                ),
                \and{{SortS{{}}}}({result}:SortS{{}}, \top{{SortS{{}}}}())
            ) [UNIQUE'Unds'ID{{}}("shared"), {attributes}]"#
        )
    }

    fn location(line: usize) -> String {
        format!(
            r#"org'Stop'kframework'Stop'attributes'Stop'Location{{}}("Location({line},1,{line},9)")"#
        )
    }

    #[test]
    fn equal_axioms_collapse_under_one_renaming_of_the_whole_axiom() {
        let first = guarded_rewrite(["X", "Y"], "X", "Y", &location(1));
        let alpha = guarded_rewrite(["Y", "X"], "Y", "X", &location(2));
        // Equal to `first` if the left-hand side and the side condition were renamed separately.
        let other_guard = guarded_rewrite(["X", "Y"], "Y", "Y", &location(3));
        // `Z` would have to be the image of both `X` and `Y`.
        let merged_variables = guarded_rewrite(["Z", "Z"], "Z", "Z", &location(4));
        let relabelled = guarded_rewrite(
            ["X", "Y"],
            "X",
            "Y",
            &format!(r#"label{{}}("other"), {}"#, location(5)),
        );
        let alpha_again = guarded_rewrite(["A", "B"], "A", "B", &location(6));

        let collapsed = collapse(&[
            (&first, 0),
            (&alpha, 1),
            (&other_guard, 2),
            (&merged_variables, 3),
            (&relabelled, 4),
            (&alpha_again, 5),
        ]);

        assert_eq!(
            collapsed.iter().map(origin_locations).collect::<Vec<_>>(),
            [
                vec![
                    "Location(1,1,1,9)",
                    "Location(2,1,2,9)",
                    "Location(6,1,6,9)"
                ],
                vec!["Location(3,1,3,9)"],
                vec!["Location(4,1,4,9)"],
                vec!["Location(5,1,5,9)"],
            ]
        );
        assert!(
            collapsed
                .iter()
                .all(|axiom| axiom.attributes().unique_id == "shared")
        );
        // The first occurrence is the representative and keeps its variable names.
        let classified_first = classify(&first).unwrap().unwrap();
        let ClassifiedAxiom::Rewrite { lhs, .. } = &collapsed[0] else {
            panic!("expected a rewrite");
        };
        let ClassifiedAxiom::Rewrite { lhs: expected, .. } = &classified_first else {
            panic!("expected a rewrite");
        };
        assert_eq!(lhs, expected);
    }

    /// `unary(Arg) = Result` for `Arg` in `Result`, with `concrete(Constrained)`.
    fn concrete_equation(argument: &str, result: &str, constrained: &str, line: usize) -> String {
        format!(
            r#"axiom{{R}} \implies{{R}}(
                \and{{R}}(
                    \top{{R}}(),
                    \and{{R}}(\in{{SortS{{}}, R}}({argument}:SortS{{}}, {result}:SortS{{}}), \top{{R}}())
                ),
                \equals{{SortS{{}}, R}}(
                    unary{{}}({argument}:SortS{{}}),
                    \and{{SortS{{}}}}({result}:SortS{{}}, \top{{SortS{{}}}}())
                )
            ) [UNIQUE'Unds'ID{{}}("equation"), concrete{{}}({constrained}:SortS{{}}), {}]"#,
            location(line)
        )
    }

    #[test]
    fn concreteness_constraints_are_compared_through_the_renaming() {
        let first = concrete_equation("X0", "VarA", "VarA", 1);
        let alpha = concrete_equation("Y0", "VarB", "VarB", 2);
        let constrains_the_argument = concrete_equation("Y0", "VarB", "Y0", 3);
        let constrains_no_variable = concrete_equation("X0", "VarA", "VarB", 4);

        let collapsed = collapse(&[
            (&first, 0),
            (&alpha, 1),
            (&constrains_the_argument, 2),
            (&constrains_no_variable, 3),
        ]);

        assert!(matches!(collapsed[0], ClassifiedAxiom::Function { .. }));
        assert_eq!(
            collapsed.iter().map(origin_locations).collect::<Vec<_>>(),
            [
                vec!["Location(1,1,1,9)", "Location(2,1,2,9)"],
                vec!["Location(3,1,3,9)"],
                vec!["Location(4,1,4,9)"],
            ]
        );
    }

    #[test]
    fn concreteness_entries_naming_no_pattern_variable_are_vacuous() {
        let constrained_u = guarded_rewrite(
            ["X", "Y"],
            "X",
            "Y",
            &format!("concrete{{}}(U:SortS{{}}), {}", location(1)),
        );
        let constrained_v = guarded_rewrite(
            ["X", "Y"],
            "X",
            "Y",
            &format!("concrete{{}}(V:SortS{{}}), {}", location(2)),
        );
        let unconstrained = guarded_rewrite(["X", "Y"], "X", "Y", &location(3));
        // `X` is a pattern variable, so this constraint is live and keeps the rule apart.
        let constrained_x = guarded_rewrite(
            ["X", "Y"],
            "X",
            "Y",
            &format!("concrete{{}}(X:SortS{{}}), {}", location(4)),
        );

        let collapsed = collapse(&[
            (&constrained_u, 0),
            (&constrained_v, 1),
            (&unconstrained, 2),
            (&constrained_x, 3),
        ]);

        assert_eq!(
            collapsed.iter().map(origin_locations).collect::<Vec<_>>(),
            [
                vec![
                    "Location(1,1,1,9)",
                    "Location(2,1,2,9)",
                    "Location(3,1,3,9)"
                ],
                vec!["Location(4,1,4,9)"],
            ]
        );
    }

    #[test]
    fn axioms_without_unique_ids_collapse_by_content_within_one_shape() {
        let rewrite = |left: [&str; 2], condition: &str, result: &str, line: usize| {
            guarded_rewrite(left, condition, result, &location(line))
                .replace(r#"UNIQUE'Unds'ID{}("shared"), "#, "")
        };
        let first = rewrite(["X", "Y"], "X", "Y", 1);
        let alpha = rewrite(["A", "B"], "A", "B", 2);
        let other = rewrite(["X", "Y"], "Y", "X", 3);
        let shape = |source: &str| axiom_shape(&classify(source).unwrap().unwrap());
        assert_eq!(shape(&first), shape(&alpha));
        assert_eq!(
            classify(&first).unwrap().unwrap().attributes().unique_id,
            "UNKNOWN"
        );

        let collapsed = collapse(&[(&first, 0), (&other, 1), (&alpha, 2)]);

        assert_eq!(
            collapsed.iter().map(origin_locations).collect::<Vec<_>>(),
            [
                vec!["Location(1,1,1,9)", "Location(2,1,2,9)"],
                vec!["Location(3,1,3,9)"],
            ]
        );
    }

    #[test]
    fn renaming_apart_picks_names_that_neither_side_uses() {
        let classified = classify(
            r#"axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortS{}, R}(
                    binary{}(X:SortS{}, Z:SortS{}),
                    \and{SortS{}}(X:SortS{}, \top{SortS{}}())
                )
            ) [simplification{}(), concrete{}(X:SortS{})]"#,
        )
        .expect("axiom should classify")
        .expect("axiom should be a rule");
        let [InternalizedRule::Term(_, rule)] = &internalize_axiom(
            &function_binder_definition(),
            &classified,
            &("MAIN".into(), 0),
        )
        .unwrap()[..] else {
            panic!("expected one term rule");
        };
        let sort = crate::term::Sort::simple("SortS");
        let x = Variable::new("Eq#X", sort);
        let z = Variable::new("Eq#Z", sort);
        assert!(rule.lhs.attributes().variables.contains(&x));
        let subject = BTreeSet::from([x.clone(), Variable::new("Eq#X!0", sort)]);

        let (renamed, renaming) =
            rename_apart(rule, &subject, &[]).expect("the rule shares Eq#X with the subject");

        let [(original, fresh)] = renaming.iter().collect::<Vec<_>>()[..] else {
            panic!("only the shared variable is renamed: {renaming:?}");
        };
        assert_eq!(original, &x);
        assert_eq!((fresh.kind, &fresh.sort), (x.kind, &x.sort));
        let (base, counter) = fresh
            .name
            .split_once("!apart")
            .expect("the fresh name carries the apart marker");
        assert_eq!(base, "Eq#X");
        assert!(counter.bytes().all(|byte| byte.is_ascii_digit()));
        assert_eq!(
            renamed.lhs.attributes().variables.to_btree_set(),
            BTreeSet::from([fresh.clone(), z.clone()])
        );
        assert_eq!(renamed.rhs, RuleRhs::Term(Term::variable(fresh.clone())));
        assert_eq!(
            renamed.attributes.concreteness,
            Concreteness::Some(BTreeMap::from([(
                (
                    Name::from(&fresh.name["Eq#".len()..]),
                    Sort::simple("SortS")
                ),
                ConstraintKind::Concrete
            )]))
        );
        assert_eq!(
            renamed.computed_attributes.variables,
            BTreeSet::from([fresh.clone(), z])
        );
        assert!(rename_apart(&renamed, &subject, &[]).is_none());

        // A second renaming, as a nested evaluation would make, mints a different name.
        let (_, again) = rename_apart(rule, &subject, &[]).expect("still shared");
        assert_ne!(again[&x], *fresh);
    }

    #[test]
    fn a_requires_only_variable_is_renamed_apart_from_the_path_condition() {
        let classified = classify(
            r#"axiom{R} \implies{R}(
                \equals{SortBool{}, R}(g{}(Y:SortS{}), \dv{SortBool{}}("true")),
                \equals{SortS{}, R}(
                    unary{}(X:SortS{}),
                    \and{SortS{}}(a{}(), \top{SortS{}}())
                )
            ) [simplification{}()]"#,
        )
        .expect("axiom should classify")
        .expect("axiom should be a rule");
        let definition = BackendDefinition::internalize(
            &parse_definition(
                r#"[]
                module MAIN
                    sort SortS{} []
                    hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                    symbol unary{}(SortS{}) : SortS{} [function{}()]
                    symbol g{}(SortS{}) : SortBool{} [function{}()]
                    symbol a{}() : SortS{} [constructor{}()]
                endmodule []"#,
            )
            .unwrap(),
            "MAIN",
        )
        .unwrap();
        let [InternalizedRule::Term(_, rule)] =
            &internalize_axiom(&definition, &classified, &("MAIN".into(), 0)).unwrap()[..]
        else {
            panic!("expected one term rule");
        };
        let sort = crate::term::Sort::simple("SortS");
        let y = Variable::new("Eq#Y", sort);
        assert_eq!(
            rule.computed_attributes.unbound_variables,
            BTreeSet::from([y.clone()])
        );
        let subject = BTreeSet::new();
        assert!(rename_apart(rule, &subject, &[]).is_none());
        let path = [Predicate::Equals(
            Term::variable(y.clone()),
            Term::variable(y.clone()),
        )];

        let (renamed, renaming) =
            rename_apart(rule, &subject, &path).expect("the path mentions the rule's Eq#Y");

        assert_eq!(renaming.keys().collect::<Vec<_>>(), [&y]);
        assert!(
            !renamed
                .requires
                .iter()
                .next()
                .expect("one requires")
                .free_variables()
                .contains(&y)
        );
    }

    #[test]
    fn predicate_rule_cached_variables_preserve_renaming() {
        let sort = crate::term::Sort::simple("SortS");
        let x = Variable::new("Eq#X", sort);
        let y = Variable::new("Eq#Y", sort);
        let z = Variable::new("Eq#Z", sort);
        let lhs = Predicate::Equals(Term::variable(x.clone()), Term::variable(x.clone()));
        let rhs = vec![Predicate::Exists(
            z.clone(),
            Arc::new(Predicate::Equals(
                Term::variable(y.clone()),
                Term::variable(z.clone()),
            )),
        )];
        let rule = PredicateRewriteRule::new(
            lhs,
            rhs,
            Condition::default(),
            RuleAttributes {
                priority: 50,
                label: None,
                unique_id: "predicate-apart".into(),
                simplification: true,
                preserves_definedness: false,
                concreteness: Concreteness::Unconstrained,
                smt_lemma: false,
                executable: true,
                origins: vec![],
                overload: None,
                numbers: RuleNumbers::default(),
                frontend_readings: Vec::new(),
            },
        );
        assert_eq!(
            rule.variables.all,
            BTreeSet::from([x.clone(), y.clone(), z.clone()])
        );
        assert_eq!(rule.variables.unbound, BTreeSet::from([y.clone()]));
        assert!(rename_predicate_rule_apart(&rule, &Predicate::True, &[]).is_none());

        let subject = Predicate::Forall(z.clone(), Arc::new(Predicate::True));
        let (renamed, renaming) = rename_predicate_rule_apart(&rule, &subject, &[])
            .expect("a subject binder is in scope");
        assert_eq!(renaming.keys().collect::<Vec<_>>(), [&z]);
        let recomputed = PredicateRewriteRule::new(
            renamed.lhs.clone(),
            renamed.rhs.clone(),
            renamed.requires.clone(),
            renamed.attributes.clone(),
        );
        assert_eq!(renamed.variables, recomputed.variables);
        assert!(rename_predicate_rule_apart(&renamed, &subject, &[]).is_none());

        let path = [Predicate::Equals(
            Term::variable(y.clone()),
            Term::variable(y.clone()),
        )];
        let (_, renaming) = rename_predicate_rule_apart(&rule, &Predicate::True, &path)
            .expect("the path mentions an unbound rule variable");
        assert_eq!(renaming.keys().collect::<Vec<_>>(), [&y]);
        let subject = Predicate::Equals(Term::variable(x.clone()), Term::variable(x.clone()));
        let (_, renaming) = rename_predicate_rule_apart(&rule, &subject, &[])
            .expect("the subject mentions the left-hand side variable");
        assert_eq!(renaming.keys().collect::<Vec<_>>(), [&x]);
    }

    /// Rule selection by `SubjectKey`. `wrap` is an equation head whose equation `wrap(s(z)) =
    /// wrap(z)` rewrites `wrap(s(z))` but reaches no instance of `wrap(s(s(z)))`; `app` is an
    /// equation head overloading the constructor `appv`, whose overload equation rewrites
    /// `app(inj(v), inj(v))`; `f` is a function. Rewrite rules are stored under the buckets
    /// `top`, `other`, `wrap`, `w0` and `Variable`.
    fn selection_definition() -> BackendDefinition {
        let rewrite = |sort: &str, label: &str, lhs: &str, rhs: &str| {
            format!(
                r#"axiom{{}} \rewrites{{{sort}{{}}}}(
                    \and{{{sort}{{}}}}({lhs}, \top{{{sort}{{}}}}()),
                    {rhs}
                  ) [label{{}}("{label}"), priority{{}}("50")]
                "#
            )
        };
        let top =
            |head: &str| format!("top{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}({head}, R:SortK{{}})))");
        let source = r#"[]
            module MAIN
              sort SortK{} []
              sort SortKItem{} []
              sort SortKCell{} []
              sort SortGeneratedTopCell{} []
              sort SortExp{} []
              sort SortVal{} []
              sort SortNat{} []
              sort SortW{} []
              symbol inj{From, To}(From) : To [sortInjection{}()]
              symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), total{}()]
              symbol dotk{}() : SortK{} [constructor{}(), total{}()]
              symbol Lbl'-LT-'k'-GT-'{}(SortK{}) : SortKCell{} [constructor{}(), total{}()]
              symbol top{}(SortKCell{}) : SortGeneratedTopCell{} [constructor{}(), total{}()]
              symbol other{}(SortKCell{}) : SortGeneratedTopCell{} [constructor{}(), total{}()]
              symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
              symbol s{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
              symbol f{}(SortNat{}) : SortGeneratedTopCell{} [function{}(), total{}()]
              symbol wrap{}(SortNat{}) : SortW{} [anywhere{}(), functional{}(), injective{}()]
              symbol w0{}() : SortW{} [constructor{}(), functional{}(), injective{}()]
              symbol v{}() : SortVal{} [constructor{}(), total{}()]
              symbol appv{}(SortVal{}, SortVal{}) : SortVal{} [constructor{}(), total{}()]
              symbol app{}(SortExp{}, SortExp{}) : SortExp{}
                [anywhere{}(), functional{}(), injective{}(), no-evaluators{}()]
              symbol plus{}(SortExp{}, SortExp{}) : SortExp{} [constructor{}(), total{}()]
              axiom{R} \exists{R}(
                  Value:SortExp{},
                  \equals{SortExp{}, R}(Value:SortExp{}, inj{SortVal{}, SortExp{}}(From:SortVal{}))
              ) [subsort{SortVal{}, SortExp{}}()]
              axiom{R} \exists{R}(
                  Value:SortKItem{},
                  \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortExp{}, SortKItem{}}(From:SortExp{}))
              ) [subsort{SortExp{}, SortKItem{}}()]
              axiom{R} \exists{R}(
                  Value:SortKItem{},
                  \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortVal{}, SortKItem{}}(From:SortVal{}))
              ) [subsort{SortVal{}, SortKItem{}}()]
              axiom{} \equals{SortExp{}, SortExp{}}(
                  app{}(inj{SortVal{}, SortExp{}}(V1:SortVal{}), inj{SortVal{}, SortExp{}}(V2:SortVal{})),
                  inj{SortVal{}, SortExp{}}(appv{}(V1:SortVal{}, V2:SortVal{}))
              ) [symbol-overload{}(app{}(), appv{}())]
              axiom{R} \implies{R}(
                  \and{R}(
                      \top{R}(),
                      \and{R}(\in{SortNat{}, R}(X0:SortNat{}, s{}(z{}())), \top{R}())
                  ),
                  \equals{SortW{}, R}(
                      wrap{}(X0:SortNat{}),
                      \and{SortW{}}(wrap{}(z{}()), \top{SortW{}}())
                  )
              ) [label{}("collapse"), anywhere{}()]
            "#
        .to_owned()
            + &rewrite(
                "SortGeneratedTopCell",
                "app",
                &top("inj{SortExp{}, SortKItem{}}(app{}(X:SortExp{}, Y:SortExp{}))"),
                "top{}(Lbl'-LT-'k'-GT-'{}(R:SortK{}))",
            )
            + &rewrite(
                "SortGeneratedTopCell",
                "plus",
                &top("inj{SortExp{}, SortKItem{}}(plus{}(X:SortExp{}, Y:SortExp{}))"),
                "top{}(Lbl'-LT-'k'-GT-'{}(R:SortK{}))",
            )
            + &rewrite(
                "SortGeneratedTopCell",
                "other",
                "other{}(Lbl'-LT-'k'-GT-'{}(R:SortK{}))",
                "top{}(Lbl'-LT-'k'-GT-'{}(R:SortK{}))",
            )
            + &rewrite(
                "SortGeneratedTopCell",
                "any-top",
                "T:SortGeneratedTopCell{}",
                "T:SortGeneratedTopCell{}",
            )
            + &rewrite("SortW", "wrap-z", "wrap{}(z{}())", "w0{}()")
            + &rewrite("SortW", "w0", "w0{}()", "wrap{}(z{}())")
            + "endmodule []";
        BackendDefinition::internalize(
            &parse_definition(&source).expect("definition should parse"),
            "MAIN",
        )
        .expect("definition should internalize")
    }

    fn selection_term(definition: &BackendDefinition, source: &str) -> Term {
        definition
            .internalize_term(
                &k_rust_kore::kore::parser::parse_pattern(source).expect("term should parse"),
                &[],
            )
            .expect("term should internalize")
    }

    fn offered_buckets<'r>(key: &'r SubjectKey, theory: &'r RewriteTheory) -> Vec<&'r TermIndex> {
        key.buckets(theory).collect()
    }

    fn candidate_labels(definition: &BackendDefinition, key: &SubjectKey) -> Vec<String> {
        applicable_rewrite_groups(definition, key)
            .into_values()
            .flatten()
            .map(|rule| rule.attributes.unique_id.clone())
            .collect()
    }

    /// Acceptance (c83f65a7): a variable and a function application may denote a value with any
    /// root, so their top keys are open and they are offered every bucket of the theory, their
    /// own first and `Variable` next.
    #[test]
    fn a_variable_or_function_subject_is_open_and_offered_every_bucket() {
        let definition = selection_definition();
        let theory = definition.rewrite_theory();
        let every: BTreeSet<&TermIndex> = theory.keys().collect();
        assert!(
            every.len() >= 5,
            "the theory has several buckets: {every:?}"
        );
        let all_rules: usize = theory
            .values()
            .flat_map(BTreeMap::values)
            .map(Vec::len)
            .sum();

        let variable = selection_term(&definition, "X:SortK{}");
        let key = subject_index(&definition, &variable);
        assert_eq!(key.top, TopKey::Open(TermIndex::Variable));
        let buckets = offered_buckets(&key, theory);
        assert_eq!(buckets[0], &TermIndex::Variable);
        assert_eq!(buckets.len(), every.len());
        assert_eq!(buckets.iter().copied().collect::<BTreeSet<_>>(), every);
        assert_eq!(candidate_labels(&definition, &key).len(), all_rules);

        let function = selection_term(&definition, "f{}(z{}())");
        let key = subject_index(&definition, &function);
        let own = TermIndex::Symbol(Name::from("f"));
        assert!(!every.contains(&own), "no rule is stored under `f`");
        assert_eq!(key.top, TopKey::Open(own.clone()));
        let buckets = offered_buckets(&key, theory);
        assert_eq!(buckets[..2], [&own, &TermIndex::Variable]);
        assert_eq!(buckets.len(), every.len() + 1);
        assert!(every.iter().all(|bucket| buckets.contains(bucket)));
        assert_eq!(candidate_labels(&definition, &key).len(), all_rules);

        // Control: a free-constructor root is fixed and offered its own bucket and `Variable`.
        let fixed = selection_term(
            &definition,
            "other{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortVal{}, SortKItem{}}(v{}()), dotk{}())))",
        );
        let key = subject_index(&definition, &fixed);
        let own = TermIndex::Symbol(Name::from("other"));
        assert_eq!(key.top, TopKey::Fixed(own.clone()));
        assert_eq!(offered_buckets(&key, theory), [&own, &TermIndex::Variable]);
        assert_eq!(candidate_labels(&definition, &key), ["other", "any-top"]);
    }

    /// Acceptance (d0e0762e): an overloaded equation-head `<k>` head that is neither certified by
    /// the simplifier nor instance-normal may denote a value with another head, so its cell key
    /// is `Anything`; the same head with no equation reaching any instance keys `Overloaded`.
    #[test]
    fn an_uncertified_redex_of_an_overloaded_equation_head_keys_anything() {
        // The fixture's anywhere heads state their one value by `functional{}()` alone: their
        // rigidity is read in a default run, which takes `functional-axiom` (outside every run
        // it withholds, ticket krust-load-claims-carry-readings).
        let _run = crate::open_point::default_run_taking_functional_axiom();
        let definition = selection_definition();
        let in_k = |head: &str| {
            selection_term(
                &definition,
                &format!(
                    "top{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}(inj{{SortExp{{}}, SortKItem{{}}}}({head}), dotk{{}}())))"
                ),
            )
        };
        let redex = "app{}(inj{SortVal{}, SortExp{}}(v{}()), inj{SortVal{}, SortExp{}}(v{}()))";
        let app = selection_term(&definition, redex);
        assert!(definition.overloads().is_overloaded(&Name::from("app")));
        assert!(!app.attributes().evaluated, "uncertified");
        assert!(
            definition.instance_normal(&app).is_none(),
            "not instance-normal"
        );
        assert_eq!(
            subject_index(&definition, &in_k(redex)).cells(),
            &[CellIndex::Anything, CellIndex::Anything]
        );
        assert_eq!(
            candidate_labels(&definition, &subject_index(&definition, &in_k(redex))),
            ["app", "plus", "any-top"]
        );

        let normal = "app{}(plus{}(inj{SortVal{}, SortExp{}}(v{}()), inj{SortVal{}, SortExp{}}(v{}())), inj{SortVal{}, SortExp{}}(v{}()))";
        assert!(
            definition
                .instance_normal(&selection_term(&definition, normal))
                .is_some()
        );
        // `app`'s family of constructor productions is one kk:t407-overload-uncovered rules: its
        // instance-normal head is refuted against `plus` only by `overload-equal`'s
        // distinctness at uncovered arguments, which the matcher reads (and records), so the
        // key drops nothing there either.
        assert_eq!(
            subject_index(&definition, &in_k(normal)).cells(),
            &[CellIndex::Anything, CellIndex::Anything]
        );
        assert_eq!(
            candidate_labels(&definition, &subject_index(&definition, &in_k(normal))),
            ["app", "plus", "any-top"]
        );
    }

    /// Acceptance (finding 0.7): `wrap(s(z))`, which an equation rewrites, and `wrap(s(s(z)))`,
    /// which no equation reaches, have one term index and equal cell keys, but only the second
    /// root is fixed. Their keys differ, so the rewrite loop, which reselects rules only when a
    /// remainder's key changes, does not hand one the groups selected for the other.
    #[test]
    fn subject_keys_differ_in_top_rigidity_alone() {
        // As in `an_uncertified_redex_of_an_overloaded_equation_head_keys_anything`.
        let _run = crate::open_point::default_run_taking_functional_axiom();
        let definition = selection_definition();
        let open = selection_term(&definition, "wrap{}(s{}(z{}()))");
        let fixed = selection_term(&definition, "wrap{}(s{}(s{}(z{}())))");
        let open_key = subject_index(&definition, &open);
        let fixed_key = subject_index(&definition, &fixed);
        let wrap = TermIndex::Symbol(Name::from("wrap"));
        assert_eq!(term_index(&open), term_index(&fixed));
        assert_eq!(open_key.cells(), fixed_key.cells());
        assert_eq!(open_key.top, TopKey::Open(wrap.clone()));
        assert_eq!(fixed_key.top, TopKey::Fixed(wrap));
        assert_ne!(open_key, fixed_key);
        // The two keys select different candidates: only the open root may denote `w0()`.
        assert_eq!(
            candidate_labels(&definition, &fixed_key),
            ["wrap-z", "any-top"]
        );
        assert!(candidate_labels(&definition, &open_key).contains(&"w0".to_owned()));
    }

    /// A wide pattern is distributed in time proportional to the patterns it distributes into: a
    /// conjunction of a disjunction of two constants and 20,000 further constants becomes two
    /// conjunctions of 20,001 constants each. Copying each growing prefix of the argument list once
    /// per argument took 400 million copies of a constant here, which is about a minute unoptimized
    /// (opt-level 0); building each list once takes 40,000 copies. The patterns are flat and take a
    /// few MB.
    #[test]
    fn wide_disjunctions_are_distributed_in_linear_time() {
        let sort = || kore::Sort::Application {
            name: "SortS".into(),
            arguments: Vec::new(),
        };
        let constant = |name: &str| kore::Pattern::Application {
            symbol: kore::Symbol {
                name: name.into(),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        };
        let width = 20_000;
        let mut arguments = vec![kore::Pattern::Or {
            sort: sort(),
            arguments: vec![constant("b"), constant("c")],
        }];
        arguments.extend(std::iter::repeat_with(|| constant("a")).take(width));
        let pattern = kore::Pattern::And {
            sort: sort(),
            arguments,
        };

        let disjuncts = term_disjuncts(&pattern);

        let heads = disjuncts
            .iter()
            .map(|disjunct| {
                let kore::Pattern::And { arguments, .. } = disjunct else {
                    panic!("each disjunct is a conjunction");
                };
                assert_eq!(arguments.len(), width + 1);
                assert!(
                    arguments[1..]
                        .iter()
                        .all(|argument| *argument == constant("a"))
                );
                arguments[0].clone()
            })
            .collect::<Vec<_>>();
        assert_eq!(heads, [constant("b"), constant("c")]);
    }

    /// Distribution chooses one alternative per argument, the first argument's choice varying
    /// slowest, and an argument with no alternative leaves no choice.
    #[test]
    fn distribution_enumerates_every_choice_in_order() {
        let pattern = k_rust_kore::kore::parser::parse_pattern(
            r"p{}(\or{SortS{}}(a{}(), b{}()), c{}(), \or{SortS{}}(d{}(), e{}(), f{}()))",
        )
        .unwrap();
        let printed = distribute_term_or(&pattern)
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>();
        assert_eq!(
            printed,
            [
                "p{}(a{}(), c{}(), d{}())",
                "p{}(a{}(), c{}(), e{}())",
                "p{}(a{}(), c{}(), f{}())",
                "p{}(b{}(), c{}(), d{}())",
                "p{}(b{}(), c{}(), e{}())",
                "p{}(b{}(), c{}(), f{}())",
            ]
        );
        let empty =
            k_rust_kore::kore::parser::parse_pattern(r"p{}(a{}(), \or{SortS{}}())").unwrap();
        assert!(distribute_term_or(&empty).is_empty());
    }
}

#[cfg(test)]
mod unbound_equation_tests {
    use k_rust_kore::kore::parser::parse_definition;

    use super::*;

    fn load(axiom: &str) -> BackendDefinition {
        let source = format!(
            r#"[]
            module MAIN
                sort SortS{{}} []
                symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol c{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol f{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
                symbol p{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
                {axiom}
            endmodule []"#
        );
        BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN")
            .expect("an equation with a variable its left-hand side does not bind is loaded")
    }

    /// The unbound result variables recorded on the one equation of `axiom`.
    fn unbound_result(axiom: &str) -> Vec<String> {
        let definition = load(axiom);
        let term_rules = [
            definition.function_theory(),
            definition.simplification_theory(),
            definition.ceil_theory(),
        ]
        .into_iter()
        .flat_map(|theory| theory.values())
        .flat_map(|groups| groups.values())
        .flatten()
        .map(|rule| rule.computed_attributes.unbound_result_variables.clone());
        let predicate_rules = definition
            .predicate_simplification_theory()
            .values()
            .flatten()
            .map(|rule| rule.unbound_result_variables.clone());
        let recorded = term_rules.chain(predicate_rules).collect::<Vec<_>>();
        let [recorded] = &recorded[..] else {
            panic!("expected one equation: {recorded:?}");
        };
        recorded.clone()
    }

    /// An equation states `l = r` for every value of each of its variables that satisfies its
    /// `requires`. A variable of its right-hand side or `ensures` that `l` does not bind is
    /// recorded, whatever kind of equation it is, and the definition is loaded: the equation can
    /// be consistent and meaningful (`f(X) = Y requires Y = c(X)` is `f(X) = c(X)`), and only
    /// its instances are not used.
    #[test]
    fn an_equation_with_a_variable_its_left_hand_side_does_not_bind_is_loaded_and_recorded() {
        // A function equation, its right-hand side.
        assert_eq!(
            unbound_result(
                r#"axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(K0:SortS{}, X:SortS{}), \top{R}())),
                    \equals{SortS{}, R}(
                        f{}(K0:SortS{}), \and{SortS{}}(c{}(Y:SortS{}), \top{SortS{}}())))
                    [label{}("eq")]"#
            ),
            ["Y"]
        );
        // A function equation whose right-hand-side variable its `requires` determines.
        assert_eq!(
            unbound_result(
                r#"axiom{R} \implies{R}(
                    \and{R}(
                        \equals{SortS{}, R}(Y:SortS{}, c{}(X:SortS{})),
                        \and{R}(\in{SortS{}, R}(K0:SortS{}, X:SortS{}), \top{R}())),
                    \equals{SortS{}, R}(
                        f{}(K0:SortS{}), \and{SortS{}}(Y:SortS{}, \top{SortS{}}())))
                    [label{}("eq")]"#
            ),
            ["Y"]
        );
        // A simplification, its `ensures`.
        assert_eq!(
            unbound_result(
                r#"axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(
                    f{}(X:SortS{}), \and{SortS{}}(X:SortS{},
                        \equals{SortS{}, SortS{}}(X:SortS{}, Y:SortS{}))))
                    [label{}("eq"), simplification{}()]"#
            ),
            ["Y"]
        );
        // A predicate simplification.
        assert_eq!(
            unbound_result(
                r#"axiom{R, Q} \implies{R}(\top{R}(), \equals{Q, R}(
                    \equals{SortS{}, Q}(p{}(X:SortS{}), a{}()),
                    \and{Q}(\equals{SortS{}, Q}(X:SortS{}, Y:SortS{}), \top{Q}())))
                    [label{}("eq"), simplification{}()]"#
            ),
            ["Y"]
        );
    }

    /// A variable only of the `requires` never reaches the result, so nothing is recorded; a
    /// rewrite rule is not an equation, and mints its unbound variables per application.
    #[test]
    fn requires_only_variables_and_rewrite_rules_record_nothing() {
        assert_eq!(
            unbound_result(
                r#"axiom{R} \implies{R}(
                    \and{R}(
                        \equals{SortS{}, R}(p{}(Y:SortS{}), a{}()),
                        \and{R}(\in{SortS{}, R}(K0:SortS{}, X:SortS{}), \top{R}())),
                    \equals{SortS{}, R}(
                        f{}(K0:SortS{}), \and{SortS{}}(X:SortS{}, \top{SortS{}}())))
                    [label{}("eq")]"#,
            ),
            Vec::<String>::new()
        );
        let definition = load(
            r#"axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(a{}(), \top{SortS{}}()), \and{SortS{}}(c{}(Y:SortS{}), \top{SortS{}}()))
                [label{}("eq")]"#,
        );
        let rules = definition
            .rewrite_theory()
            .values()
            .flat_map(|groups| groups.values())
            .flatten()
            .collect::<Vec<_>>();
        assert_eq!(rules.len(), 1);
        assert!(
            rules[0]
                .computed_attributes
                .unbound_result_variables
                .is_empty()
        );
    }
}

#[cfg(test)]
mod association_tests {
    use k_rust_kore::kore::parser::parse_definition;

    use super::*;

    /// Whether the one rewrite rule of `left => right`, two `SortTop` terms, is loaded
    /// association-open.
    fn open(left: &str, right: &str) -> bool {
        let source = format!(
            r#"[]
            module MAIN
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                sort SortCounter{{}} []
                sort SortTop{{}} []
                hooked-symbol add{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.add")]
                hooked-symbol mul{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.mul")]
                symbol Lbl'-LT-'generatedCounter'-GT-'{{}}(SortInt{{}}) : SortCounter{{}}
                    [constructor{{}}(), functional{{}}()]
                symbol top{{}}(SortInt{{}}, SortCounter{{}}) : SortTop{{}}
                    [constructor{{}}(), functional{{}}()]
                symbol other{{}}(SortInt{{}}) : SortTop{{}} [constructor{{}}(), functional{{}}()]
                axiom{{}} \rewrites{{SortTop{{}}}}(
                    \and{{SortTop{{}}}}({left}, \top{{SortTop{{}}}}()),
                    \and{{SortTop{{}}}}({right}, \top{{SortTop{{}}}}())
                ) []
            endmodule []"#
        );
        let definition =
            BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN")
                .unwrap_or_else(|error| panic!("{left} => {right} loads: {error:?}"));
        let rules = definition
            .rewrite_theory()
            .values()
            .flat_map(BTreeMap::values)
            .flatten()
            .map(|rule| rule.computed_attributes.association_open)
            .collect::<Vec<_>>();
        let [open] = rules[..] else {
            panic!("one rewrite rule: {rules:?}");
        };
        open
    }

    /// `top(left, <generatedCounter>(counter))`.
    fn side(left: &str, counter: &str) -> String {
        format!("top{{}}({left}, Lbl'-LT-'generatedCounter'-GT-'{{}}({counter}))")
    }

    const V: &str = "V:SortInt{}";
    const K: &str = "K:SortInt{}";

    fn int(value: &str) -> String {
        format!(r#"\dv{{SortInt{{}}}}("{value}")"#)
    }

    fn add(left: &str, right: &str) -> String {
        format!("add{{}}({left}, {right})")
    }

    /// `\and(literal, K)`, the compiled form of `literal #as K`, in either order.
    fn bound(literal: &str, literal_first: bool) -> String {
        if literal_first {
            format!(r"\and{{SortInt{{}}}}({}, {K})", int(literal))
        } else {
            format!(r"\and{{SortInt{{}}}}({K}, {})", int(literal))
        }
    }

    /// A right-hand side that leaves the counter as matched or advances it by 0 or 1, the
    /// literal written or bound to a variable on the left-hand side, is not association-open;
    /// an advance by a literal of two or more is, also when the literal is bound on the left-hand
    /// side (the form term-construction minimization gives a two-name rule whose left-hand side
    /// holds the advance's token, FZ-FRESH review B1).
    #[test]
    fn an_advance_is_read_through_the_left_hand_sides_bindings_of_literals() {
        let zero = int("0");
        for (left, after, expected) in [
            (side(&zero, V), V.to_owned(), false),
            (side(&zero, V), add(V, &int("1")), false),
            (side(&zero, V), add(&int("1"), V), false),
            (side(&zero, V), add(V, &int("0")), false),
            (side(&bound("1", true), V), add(V, K), false),
            (side(&bound("1", false), V), add(K, V), false),
            (side(&zero, V), add(V, &int("2")), true),
            (side(&zero, V), add(&int("3"), V), true),
            (side(&bound("2", true), V), add(V, K), true),
            (side(&bound("2", false), V), add(K, V), true),
        ] {
            let right = side(&zero, &after);
            assert_eq!(open(&left, &right), expected, "{left} => {right}");
        }
    }

    /// Every other form of the right-hand side's counter is association-open (fail closed): an
    /// advance by a variable the left-hand side does not bind to a literal, or binds to two
    /// different ones, by another function, a counter set to a literal, a left-hand side whose
    /// counter is no variable or that has no counter cell. A right-hand side without a counter
    /// cell leaves the counter as matched and is not.
    #[test]
    fn any_other_form_of_the_counter_is_association_open() {
        let zero = int("0");
        let conflicting = format!(
            r"\and{{SortInt{{}}}}({}, \and{{SortInt{{}}}}({K}, {}))",
            int("1"),
            int("0")
        );
        for (left, right) in [
            (side(K, V), side(&zero, &add(V, K))),
            (side(&conflicting, V), side(&zero, &add(V, K))),
            (
                side(&zero, V),
                side(&zero, &format!("mul{{}}({V}, {})", int("1"))),
            ),
            (side(&zero, V), side(&zero, &int("1"))),
            (side(&zero, V), side(&zero, &add(V, V))),
            (side(&zero, &zero), side(&zero, &zero)),
            (format!("other{{}}({V})"), side(&zero, V)),
        ] {
            assert!(open(&left, &right), "{left} => {right}");
        }
        assert!(!open(&side(&zero, V), &format!("other{{}}({V})")));
    }
}
