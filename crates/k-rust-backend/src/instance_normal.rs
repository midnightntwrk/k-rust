//! ```toml algorithm
//! id = "backend.normality.scan"
//! name = "memoized instance-normality scan by conservative equation exclusion"
//! sites = ["BackendDefinition::instance_normal", "BackendDefinition::irreducible_on_every_instance", "BackendDefinition::instance_normal_memoized", "BackendDefinition::instance_normal_uncached", "BackendDefinition::excluded", "BackendDefinition::matching_refutes", "BackendDefinition::gives_subject_back", "holds_collection", "with_scan_memo", "ScanScope", "may_unify", "SyntacticUnifier"]
//! variable = "D = distinct terms completed in one outer scan memo; E = immediate-child edges visited; Q = candidate equations examined; P = syntactic unifier pairs popped; B = variable-binding links followed by resolve and occurs, counting repeated visits; V = variable references inspected by occurs; C = structural equality, sort, root-classification and variable-set comparison work"
//! counters = []
//! no_counter = "This procedure has no dedicated counter; its callees retain their own measurements."
//! span = "none"
//! invariant = "A token is returned only after the term's shape, its immediate subterms, admitted value claims and complete candidate-equation exclusion justify instance normality; a refusal proves no non-normality. Nested scans share only the current outer scope's memo."
//! consumes = [{ type = "k_rust_backend::matching::MatchResult", role = "match result" }, { type = "k_rust_backend::confluence::ValueClaims", role = "checked value claims" }]
//! produces = [{ type = "k_rust_backend::instance_normal::token::InstanceNormal", role = "instance-normal evidence" }]
//! tests = ["crates/k-rust-backend/src/instance_normal.rs"]
//!
//! [[cost]]
//! mode = "one outer scan or with_scan_memo scope"
//! bound = "O(D + E + Q + P + B + V) expected hash-table operations, plus C and the cost of each nested equation match that matching_refutes asks; a memo hit avoids deciding that term again. The memo is cleared when the outermost scope exits; separate scopes can repeat the scan."
//!
//! [[cost]]
//! mode = "equation exclusion"
//! bound = "one syntactic unifiability test per candidate, then at most two Evaluate-mode matches (the refutation, then, for a left-hand side without collections whose rule ensures nothing, the match whose substitution instantiates the right-hand side once for the gives-back test) when syntactic unifiability remains possible and the variable sets are disjoint; the test follows bindings without path compression and its occurs walk can revisit a dependency, so B and V are traversal counts, not distinct-variable counts"
//! ```
//!
//! Instance normality: whether every instance of a term is a normal form of the equations.
//!
//! A production with `anywhere` equations (an anywhere rule or an overload equation) is not a
//! free constructor. Its equations may identify two of its applications with different
//! arguments: `wrap(s(z)) = wrap(z)` makes `wrap(s(X))` and `wrap(z)` equal for `X = z`. Such an
//! application denotes the value of its normal form under the equations, and the evaluator
//! treats that normal form as a constructor value: distinct normal forms are distinct values.
//! So the arguments of an anywhere head may be compared, and two different arguments may refute
//! an equality, only when the application is known to be a normal form for every valuation of
//! its variables, not merely for the valuation at hand.
//!
//! [`BackendDefinition::instance_normal`] decides that sufficient condition. A term is
//! instance-normal when every ground instance of it (each variable replaced by a normal-form
//! value of its sort) is a normal form:
//!
//! - a domain value or a variable is instance-normal, since a variable ranges over values;
//! - a constructor application or a sort injection is instance-normal when its arguments are:
//!   no equation is headed by a constructor or an injection, so it is normal when its parts are;
//! - an application of an `anywhere` symbol that is not a declared function is instance-normal
//!   when its arguments are and every equation the evaluator may apply to it (headed by that
//!   symbol or by a bare variable, of any priority, `requires` ignored) either does not
//!   syntactically unify with it, is refuted on it by equation matching, or gives every instance
//!   it applies to back unchanged (its instance there is `t = t`, which states nothing more of
//!   the term, as the evaluator, which ends a lineage at such a step, reads it). An equation applies
//!   to an instance only if the instance matches the equation's left-hand side, an instance
//!   matches only if the two terms unify, and a refutation by equation matching holds for every
//!   instance; ignoring `requires` only makes the test report more applications as possibly
//!   rewritten;
//! - a map, list or set term is instance-normal when its elements (keys, values, and the rest)
//!   are and no equation offered its collection index or a bare variable applies to it, as
//!   above: the collection axioms only identify representations of one collection value, which
//!   the matcher's collection matching compares as such, and equations over collection
//!   functions are headed by those functions, not by the collection term;
//! - a declared-function application, any other non-constructor application, and a conjunction
//!   are not instance-normal: their value is whatever their equations make it, so their shape
//!   does not determine their value.
//!
//! The equations scanned for an `anywhere` application or a collection are those equation
//! selection offers it, so the scan answers for every equation of the definition only when
//! selection reaches every term equation that could match an application
//! (`BackendDefinition::equation_selection_complete`). In a definition where it does not (a
//! simplification whose left-hand side is an `\and` of term patterns, filed apart), no
//! `anywhere` application and no collection is instance-normal.
//!
//! [`BackendDefinition::instance_normal`] scans ground terms too. That
//! [`Term::concrete_after_normalization`] holds is a syntactic fact (ground, every head a
//! constructor or an anywhere non-function production), not evidence that no equation applies:
//! the ground `wrap(s(z))` has it and is not a normal form. The answer is an [`InstanceNormal`]
//! token (`token.rs`). This module obtains one only from `InstanceNormal::decide`, which reads
//! the shape of the term it answers for itself and asks this module only for the answers about
//! the term's immediate subterms and for the test that excludes one candidate equation; for an
//! `anywhere` application or a collection it answers only through a scan that enumerates the
//! candidate equations itself, so no path can vouch for such a term without the scan.
//!
//! The syntactic unifiability test asks whether some instance of the subject could match the
//! equation's pattern, not whether two values are equal, so it decomposes every equal-name
//! application purely syntactically and does not recurse into instance normality. It reads the
//! roots through the rigidity classifier (`term::head`): the subject as the values it denotes,
//! and the equation's left-hand side as a step of the normal-form model `M_NF` matches it
//! (`term::head::ScannedPatterns`). A step matches modulo injection composition, the overload
//! axioms and the collection axioms, not modulo the equations, so an equation-head application
//! written in the left-hand side is read by its root where the load-time check admits its head
//! and it is not overloaded: there every equation that mentions the head joined at its
//! positions, so `M_NF` satisfies the equation also at the values that only reduce to an
//! instance of the pattern. Elsewhere it is read up to equations, which leaves its root open.
//! The test treats a pair as possibly unifiable whenever its shape does not settle the question
//! (a function or collection head, an open equation-head root, differing injection sources, a
//! sort mismatch it cannot interpret), so an answer of "does not unify" is always a proof that
//! no instance matches in `M_NF`.

mod token;

use std::{cell::RefCell, collections::HashMap};

use rustc_hash::FxHashMap;

pub(crate) use token::{InstanceNormal, NormalArguments};

use crate::{
    definition::BackendDefinition,
    matching::{MatchMode, MatchResult, match_terms_in_definition},
    rule::{RewriteRule, RuleRhs},
    term::{
        Sort, SortNode, Term, TermKind, Variable,
        head::{
            ConstructorGround, Fixed, FixedRoot, Head, InheritedFromArguments, RootComparison,
            ScannedPatterns, classify_value, compare_roots,
        },
    },
};

impl BackendDefinition {
    /// Whether every instance of `term` is a normal form of this definition's equations; see
    /// the [module documentation](self) for the definition and why it is sound to decompose or
    /// refute an `anywhere` head only on applications for which this holds. Makes no
    /// assumption about how `term` was produced.
    #[must_use]
    pub(crate) fn instance_normal(&self, term: &Term) -> Option<InstanceNormal> {
        let _scope = ScanScope::enter();
        self.instance_normal_memoized(term)
    }

    /// Whether no equation of this definition reduces any instance of `term`, an equation-head
    /// application whose index the load-time critical-pair check leaves untainted, rigid or not
    /// (`token::Irreducible`): its arguments are instance-normal and every equation selection
    /// could offer it is excluded, as for an instance-normal equation-head application. That is
    /// a fact about which equations apply, not a claim that the application's root is its value's
    /// root, so it is also answered at a head whose normal forms are not rigid, for which
    /// [`Self::instance_normal`] mints no token. The definedness discharge of a
    /// `value-production` application reads it (`Self::irreducible_application_is_defined`).
    #[must_use]
    pub(crate) fn irreducible_on_every_instance(&self, term: &Term) -> bool {
        let _scope = ScanScope::enter();
        token::Irreducible::decide(
            self,
            term,
            |subterm| self.instance_normal_memoized(subterm),
            |rule, arguments| self.excluded(rule, arguments),
        )
        .is_some()
    }

    fn instance_normal_memoized(&self, term: &Term) -> Option<InstanceNormal> {
        let collecting = crate::coverage::collecting_telemetry();
        if let Some((known, coverage_open, tie_matched, definedness_trusted)) =
            ScanScope::known(term)
            && (coverage_open || !collecting)
        {
            if collecting {
                crate::coverage::note_tie_matched_many(&tie_matched);
                crate::coverage::note_definedness_trusted_many(&definedness_trusted);
            }
            return known;
        }
        let telemetry = crate::coverage::TelemetryCapture::start();
        let normal = self.instance_normal_uncached(term);
        let (coverage_open, tie_matched, definedness_trusted) = telemetry.finish();
        ScanScope::record(term, normal, coverage_open, tie_matched, definedness_trusted);
        normal
    }

    /// `InstanceNormal::decide` reads the shape of `term`; this module supplies the answers
    /// for its subterms, through the call's memo, and the exclusion test.
    fn instance_normal_uncached(&self, term: &Term) -> Option<InstanceNormal> {
        InstanceNormal::decide(
            self,
            term,
            |subterm| self.instance_normal_memoized(subterm),
            |rule, arguments| self.excluded(rule, arguments),
        )
    }

    /// Whether the equation `rule`, which equation selection offers an application headed like
    /// the scanned subject (`NoEquationReaches::scan` enumerates the candidates), cannot apply
    /// to any instance of that subject. It is excluded when its left-hand side does not
    /// syntactically unify with the subject, or when equation matching, which decides for the
    /// evaluator whether an equation applies to a term, fails on the subject: a failure holds
    /// for every instance of the subject (`matching::match_terms_in_definition`). The second
    /// test knows what the first does not: the sorts of injections and the productions of an
    /// overload family. An equation holding a literal whose element the definition leaves open
    /// (`crate::literal`) is never excluded: both tests read its left-hand side with k-rust's
    /// element of the literal.
    ///
    /// An equation is also excluded where every instance of the subject it applies to is its own
    /// result there ([`Self::gives_subject_back`]): such an instance is `t = t`, which states
    /// nothing more of `t`, so it leaves the instance a normal form, as the evaluator, which
    /// ends a lineage where an equation gives its subject back, leaves it.
    fn excluded(&self, rule: &RewriteRule, arguments: NormalArguments<'_>) -> bool {
        // Nor is one resting on a reading of its K text (`RuleAttributes::frontend_readings`),
        // whose left-hand side both tests read under that reading.
        if !rule.computed_attributes.open_literals.is_empty()
            || rule.attributes.rests_on_readings()
        {
            return false;
        }
        let facts_before = crate::path_facts::marker();
        let answered_before = crate::open_point::answered();
        if !may_unify(self, &rule.lhs, arguments)
            || self.matching_refutes(&rule.lhs, arguments.subject())
        {
            if crate::path_facts::noted_since(facts_before)
                || crate::open_point::answered() != answered_before
            {
                crate::coverage::note_tie_matched(&rule.attributes.unique_id);
            }
            return true;
        }
        if self.gives_subject_back(rule, arguments.subject()) {
            crate::coverage::note_tie_matched(&rule.attributes.unique_id);
            return true;
        }
        false
    }

    /// Whether `rule` gives every instance of `subject` that it applies to back unchanged. It
    /// holds when equation matching matches the left-hand side to `subject` itself, its
    /// variables kept as variables, by one substitution, under which the right-hand side is
    /// `subject`, and the rule `ensures` nothing. An instance `σ(subject)` the left-hand side
    /// matches is then matched by `σ` after that substitution, and its result is `σ(subject)`.
    /// The left-hand side must hold no collection, whose matching modulo its axioms can match
    /// one subject in several ways, so that the substitution is the only match: elsewhere the
    /// rule is not excluded this way. The `requires` is not read: the rule gives the subject
    /// back wherever it holds. A result that is the subject only once its arguments are
    /// evaluated is not recognized, so such an instance still counts as one that applies.
    fn gives_subject_back(&self, rule: &RewriteRule, subject: &Term) -> bool {
        let RuleRhs::Term(result) = &rule.rhs else {
            return false;
        };
        rule.ensures.is_empty()
            && !holds_collection(&rule.lhs)
            && rule
                .lhs
                .attributes()
                .variables
                .is_disjoint(&subject.attributes().variables)
            && matches!(
                match_terms_in_definition(MatchMode::Evaluate, self, &rule.lhs, subject),
                MatchResult::Success(substitution)
                    if crate::substitution::substitute(result, &substitution) == *subject
            )
    }

    /// Whether equation matching refutes the left-hand side `pattern` on `subject`. Matching
    /// needs the two sides' variables apart; renaming the equation would take names from the
    /// request's counter, so a pair that shares a name is not asked.
    fn matching_refutes(&self, pattern: &Term, subject: &Term) -> bool {
        pattern
            .attributes()
            .variables
            .is_disjoint(&subject.attributes().variables)
            && matches!(
                match_terms_in_definition(MatchMode::Evaluate, self, pattern, subject),
                MatchResult::Failed(_)
            )
    }
}

/// Whether `term` holds a map, list or set term, a pattern equation matching reads modulo its
/// collection's axioms.
fn holds_collection(term: &Term) -> bool {
    let mut pending = vec![term];
    // Invariant: every term popped is a subterm of `term`, pushed once by its parent.
    while let Some(term) = pending.pop() {
        match term.kind() {
            TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. } => return true,
            TermKind::And(left, right) => pending.extend([left, right]),
            TermKind::Application { arguments, .. } => pending.extend(arguments),
            TermKind::Injection { term, .. } => pending.push(term),
            TermKind::DomainValue { .. } | TermKind::Variable(_) => {}
        }
    }
    false
}

/// Run `body` with one memo of instance normality open across all the
/// [`BackendDefinition::instance_normal`] calls it makes, so that a walk asking about nested
/// applications decides each subterm once (`data_term`).
pub(crate) fn with_scan_memo<R>(body: impl FnOnce() -> R) -> R {
    let _scope = ScanScope::enter();
    body()
}

type ScanEntry = (Option<InstanceNormal>, bool, Vec<String>, Vec<String>);

thread_local! {
    /// The instance normality of the terms decided during the outermost
    /// [`BackendDefinition::instance_normal`] call on this thread, if one is open. Equation
    /// matching inside the scan asks about the subterms of the scanned term again; the answer
    /// is a function of the term and the definition, so it is kept for the call alongside the
    /// coverage telemetry it relied on.
    static SCAN: RefCell<(usize, FxHashMap<Term, ScanEntry>)> =
        RefCell::new((0, FxHashMap::default()));
}

/// One outermost [`BackendDefinition::instance_normal`] call; nested calls share its memo.
struct ScanScope(());

impl ScanScope {
    fn enter() -> Self {
        SCAN.with(|scan| scan.borrow_mut().0 += 1);
        Self(())
    }

    fn known(term: &Term) -> Option<ScanEntry> {
        SCAN.with(|scan| scan.borrow().1.get(term).cloned())
    }

    fn record(
        term: &Term,
        normal: Option<InstanceNormal>,
        coverage_open: bool,
        tie_matched: Vec<String>,
        definedness_trusted: Vec<String>,
    ) {
        SCAN.with(|scan| {
            scan.borrow_mut().1.insert(
                term.clone(),
                (normal, coverage_open, tie_matched, definedness_trusted),
            );
        });
    }
}

impl Drop for ScanScope {
    fn drop(&mut self) {
        SCAN.with(|scan| {
            let mut scan = scan.borrow_mut();
            scan.0 -= 1;
            if scan.0 == 0 {
                scan.1.clear();
            }
        });
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Side {
    /// The equation's left-hand side.
    Pattern,
    /// The instance-normal subject application and its arguments.
    Subject,
}

/// A subterm together with the side it comes from: the two sides' variables are distinct even
/// when their names coincide, which renames the equation apart without rebuilding it.
type Sided<'a> = (Side, &'a Term);

/// Whether the equation pattern `pattern` and the scanned subject have a common syntactic
/// instance, as far as their shape decides it; `false` is a proof that none exists.
///
/// The subject is the one `arguments` names, and the precondition it carries is that the
/// subject's immediate subterms are instance-normal: a subject subterm headed by an `anywhere`
/// production denotes a value with that head, and the subject's own root is the root the
/// equation is tried on (`InheritedFromArguments`).
fn may_unify<'a>(
    definition: &'a BackendDefinition,
    pattern: &'a Term,
    arguments: NormalArguments<'a>,
) -> bool {
    let subject = arguments.subject();
    if let TermKind::Variable(variable) = pattern.kind()
        && sorts_differ(&variable.sort, &subject.sort())
    {
        return false;
    }
    SyntacticUnifier {
        definition,
        subject_values: InheritedFromArguments(arguments),
        bindings: HashMap::new(),
        pending: Vec::new(),
    }
    .run((Side::Pattern, pattern), (Side::Subject, subject))
}

struct SyntacticUnifier<'a> {
    /// The definition whose sorts and value claims the test reads.
    definition: &'a BackendDefinition,
    /// The oracle that fixes the subject side's equation-head roots.
    subject_values: InheritedFromArguments<'a>,
    bindings: HashMap<(Side, &'a Variable), Sided<'a>>,
    pending: Vec<(Sided<'a>, Sided<'a>)>,
}

impl<'a> SyntacticUnifier<'a> {
    fn run(mut self, left: Sided<'a>, right: Sided<'a>) -> bool {
        self.pending.push((left, right));
        while let Some((left, right)) = self.pending.pop() {
            if !self.unify_one(self.resolve(left), self.resolve(right)) {
                return false;
            }
        }
        true
    }

    /// Follow variable bindings until an unbound variable or a non-variable term.
    fn resolve(&self, mut term: Sided<'a>) -> Sided<'a> {
        while let TermKind::Variable(variable) = term.1.kind()
            && let Some(bound) = self.bindings.get(&(term.0, variable))
        {
            term = *bound;
        }
        term
    }

    /// Whether the variable `(side, variable)` occurs in `term` under the current bindings.
    /// Bindings are only added when this is false, so the bindings never form a cycle and the
    /// walk terminates.
    fn occurs(&self, side: Side, variable: &Variable, (term_side, term): Sided<'a>) -> bool {
        term.attributes().variables.iter().any(|other| {
            (term_side == side && other == variable)
                || self
                    .bindings
                    .get(&(term_side, other))
                    .is_some_and(|bound| self.occurs(side, variable, *bound))
        })
    }

    /// Unify one resolved pair; `false` only when the pair has no common instance. A pair whose
    /// shape does not decide the question is dropped, which keeps the answer an
    /// over-approximation of unifiability.
    ///
    /// The lint below covers a match on a single enum written here; it does not see the
    /// wildcard fallback arm of the `(TermKind, TermKind)` match, whose scrutinee is a tuple,
    /// and that arm is intentionally outside it. The match dispatches on structure only: every
    /// root decision in it is taken by `fixed`, `compared_by_root` and `separated`, which match
    /// one enum each under the same lint.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn unify_one(&mut self, left: Sided<'a>, right: Sided<'a>) -> bool {
        if left.0 == right.0 && left.1 == right.1 {
            return true;
        }
        if let TermKind::Variable(variable) = left.1.kind() {
            return self.bind(left.0, variable, right);
        }
        if let TermKind::Variable(variable) = right.1.kind() {
            return self.bind(right.0, variable, left);
        }
        match (left.1.kind(), right.1.kind()) {
            (TermKind::And(first, second), _) => {
                self.pending.push(((left.0, first), right));
                self.pending.push(((left.0, second), right));
                true
            }
            (_, TermKind::And(first, second)) => {
                self.pending.push((left, (right.0, first)));
                self.pending.push((left, (right.0, second)));
                true
            }
            (
                TermKind::DomainValue {
                    sort: left_sort,
                    value: left_value,
                },
                TermKind::DomainValue {
                    sort: right_sort,
                    value: right_value,
                },
            ) => left_sort != right_sort || left_value == right_value,
            (
                TermKind::Application {
                    symbol: left_symbol,
                    sort_arguments: left_sorts,
                    arguments: left_arguments,
                },
                TermKind::Application {
                    symbol: right_symbol,
                    sort_arguments: right_sorts,
                    arguments: right_arguments,
                },
            ) if left_symbol.name == right_symbol.name => {
                if left_arguments.len() != right_arguments.len()
                    || left_sorts
                        .iter()
                        .zip(right_sorts)
                        .any(|(left, right)| sorts_differ(left, right))
                {
                    return false;
                }
                self.pending
                    .extend(left_arguments.iter().zip(right_arguments).map(
                        |(left_argument, right_argument)| {
                            ((left.0, left_argument), (right.0, right_argument))
                        },
                    ));
                true
            }
            (
                TermKind::Injection {
                    source: left_source,
                    target: left_target,
                    term: left_term,
                },
                TermKind::Injection {
                    source: right_source,
                    target: right_target,
                    term: right_term,
                },
            ) if left_source == right_source && left_target == right_target => {
                self.pending
                    .push(((left.0, left_term), (right.0, right_term)));
                true
            }
            // Two injections into one sort from different sorts denote a common value only
            // through a value of both source sorts, that is of a common subsort. Not where the
            // text declares several `sortInjection{}()` symbols: which of them that convention
            // is about is unstated (kk:t841-several-sort-injections [ruling] (4)), so the two
            // may meet.
            (
                TermKind::Injection {
                    source: left_source,
                    target: left_target,
                    ..
                },
                TermKind::Injection {
                    source: right_source,
                    target: right_target,
                    ..
                },
            ) => {
                left_target != right_target
                    || self.definition.sort_graph().several_sort_injections()
                    || self
                        .definition
                        .sort_graph()
                        .known_overlap(left_source, right_source)
                        != Some(false)
            }
            // An injection denotes a value of its source sort, which no application with a
            // fixed root denotes: a free-constructor application is not an injection, and
            // neither is an equation-head application on the subject side, whose root is fixed
            // by the precondition of `may_unify`.
            (TermKind::Injection { .. }, TermKind::Application { .. })
            | (TermKind::Application { .. }, TermKind::Injection { .. }) => {
                !self
                    .fixed(left)
                    .zip(self.fixed(right))
                    .is_some_and(|(left, right)| separated(left, right))
                    || !crate::open_point::separates_overloaded(left.1, right.1)
            }
            // Two different fixed roots have no common instance. This test separates an
            // injection only from an application (the arm above) and a collection from no root:
            // answering "may unify" is always sound here, and equation matching, the scan's
            // second test, compares those pairs with the sort graph and the collection axioms.
            // Separating an application of a ruled overload family's production from another
            // root is `overload-equal`'s distinctness at uncovered arguments
            // (kk:t407-overload-uncovered), asked last, only where the roots alone separate.
            _ => {
                !self
                    .fixed(left)
                    .zip(self.fixed(right))
                    .is_some_and(|(left, right)| {
                        compared_by_root(left) && compared_by_root(right) && separated(left, right)
                    })
                    || !crate::open_point::separates_overloaded(left.1, right.1)
            }
        }
    }

    /// The root of one side, when fixed: the equation's left-hand side is read as a step of the
    /// normal-form model matches it, so an equation-head root is fixed where the check admits
    /// its head and open elsewhere ([`ScannedPatterns`]); the subject is read as the values it
    /// denotes.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn fixed(&mut self, (side, term): Sided<'a>) -> Option<Fixed<'a>> {
        let head = match side {
            Side::Pattern => classify_value(term, &mut ScannedPatterns(self.definition)),
            Side::Subject => classify_value(term, &mut self.subject_values),
        };
        match head {
            Head::Fixed(fixed) => Some(fixed),
            Head::Open(_) | Head::Residual => None,
        }
    }

    fn bind(&mut self, side: Side, variable: &'a Variable, term: Sided<'a>) -> bool {
        if let TermKind::Variable(other) = term.1.kind()
            && term.0 == side
            && other == variable
        {
            return true;
        }
        // A cyclic binding has no finite syntactic solution, but a function or collection
        // head on the cycle may still denote it; stop and answer "may unify".
        if self.occurs(side, variable, term) {
            self.pending.clear();
            return true;
        }
        self.bindings.insert((side, variable), term);
        true
    }
}

/// Whether this test separates a fixed root from another fixed root by root alone. An injection
/// is separated only from an application, in the arm written for that pair, and a collection
/// from no root.
#[deny(clippy::wildcard_enum_match_arm)]
fn compared_by_root(fixed: Fixed<'_>) -> bool {
    match fixed.root() {
        FixedRoot::DomainValue | FixedRoot::FreeConstructor | FixedRoot::EquationHead(_) => true,
        FixedRoot::Injection | FixedRoot::Collection(_) => false,
    }
}

/// Whether two fixed roots, compared by root, have no common instance.
///
/// Two distinct roots one of which is a free constructor's application are separated on the
/// ground their pair rests on ([`ConstructorGround::of_distinct_roots`], read by
/// [`ConstructorGround::separates`]). That a root is fixed (a value-claimed equation head,
/// admitted by the check) shows that no equation rewrites it to the constructor, not that
/// its application denotes another element: an application no equation covers may denote
/// any element an interpretation gives it (kk:t13-fn-no-equation; kk:t396 (6) states nothing of a symbol
/// without `constructor{}()`). So an anywhere production within kk:t818-kore-anywhere-apart's
/// scope against a constructor is apart only under its row's `congruence-apart`
/// ([`ConstructorGround::AnywhereCongruence`]: recorded in default mode, a stop in strict
/// mode), and a function head, any other equation head, or a domain value against a
/// constructor (t396 (13)) is not separated in any mode and asks nothing
/// ([`ConstructorGround::Unstated`]): the pair may unify.
///
/// Two distinct roots neither of which is a free constructor's are separated on the symbols of
/// kk:t818-kore-anywhere-apart (7), "the anywhere symbol, the sort's constructors and domain
/// values" (ruling a8): an anywhere production in the row's scope
/// (`SymbolAttributes::anywhere_production`, whose equations pass the one scope test the load
/// applies, `definition::anywhere_equation_in_apart_scope`: no requires, no side symbol with
/// an algebraic or overload attribute or a written `function{}()`; a domain value is named
/// by no overload attribute, so the constructor's half of `head::reads_anywhere_row` holds of
/// it) against a domain value of its sort only under
/// `congruence-apart` ([`ConstructorGround::AnywhereCongruence`]), a head no row speaks of
/// against a domain value, and two different equation heads, even both in the row's scope,
/// not at all ([`ConstructorGround::Unstated`]): (7) relates one anywhere symbol to the
/// sort's constructors and values, not two such symbols to each other.
#[deny(clippy::wildcard_enum_match_arm)]
fn separated(left: Fixed<'_>, right: Fixed<'_>) -> bool {
    match compare_roots(left, right) {
        RootComparison::Distinct(witness) => {
            let head_against_value = |head: Fixed<'_>, value: Fixed<'_>| {
                let production = matches!(head.term().kind(), TermKind::Application { symbol, .. }
                    if symbol.attributes.anywhere_production());
                Some(if production && head.term().sort() == value.term().sort() {
                    ConstructorGround::AnywhereCongruence
                } else {
                    ConstructorGround::Unstated
                })
            };
            let ground = match (left.root(), right.root()) {
                (FixedRoot::EquationHead(_), FixedRoot::EquationHead(_)) => {
                    Some(ConstructorGround::Unstated)
                }
                (FixedRoot::EquationHead(_), FixedRoot::DomainValue) => {
                    head_against_value(left, right)
                }
                (FixedRoot::DomainValue, FixedRoot::EquationHead(_)) => {
                    head_against_value(right, left)
                }
                _ => ConstructorGround::of_distinct_roots(witness, left, right),
            };
            ConstructorGround::separates(ground)
        }
        // Equal names, two domain values and two injections have arms of their own in
        // `unify_one`; the root alone separates none of these pairs.
        RootComparison::SameApplication(_)
        | RootComparison::OpenSortArguments
        | RootComparison::ArityMismatch
        | RootComparison::DomainValues
        | RootComparison::Injections
        | RootComparison::Collections(_) => false,
    }
}

/// Whether two sorts are certainly different: both are free of sort variables and unequal.
fn sorts_differ(left: &Sort, right: &Sort) -> bool {
    left != right && !has_sort_variable(left) && !has_sort_variable(right)
}

fn has_sort_variable(sort: &Sort) -> bool {
    match sort.node() {
        SortNode::Variable(_) => true,
        SortNode::Application { arguments, .. } => arguments.iter().any(has_sort_variable),
    }
}

#[cfg(test)]
mod tests {
    use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

    use super::*;
    use crate::{rule::TermIndex, term::HeadRole};

    /// The anywhere heads of these fixtures state their one value by `functional{}()` alone, so
    /// their rigid normal forms are kk:t397's reading `functional-axiom`: a test whose answer
    /// rests on them reads in a default run, which takes and records it (outside every run they
    /// withhold, ticket `krust-load-claims-carry-readings`).
    fn run() -> crate::open_point::TakesFunctionalAxiom {
        crate::open_point::default_run_taking_functional_axiom()
    }

    /// `wrap` has the equation `wrap(s(z)) = wrap(z)`; `twin` the non-linear `twin(X, X) =
    /// wrap(z)`; `any` the unconditional `any(X) = wrap(z)`; `f` is a declared function.
    fn definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortNat{} []
                sort SortAddress{} []
                symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol s{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol f{}(SortNat{}) : SortNat{} [function{}(), total{}(), no-evaluators{}()]
                symbol wrap{}(SortNat{}) : SortAddress{}
                    [anywhere{}(), functional{}(), injective{}()]
                symbol twin{}(SortNat{}, SortNat{}) : SortAddress{}
                    [anywhere{}(), functional{}(), injective{}()]
                symbol any{}(SortNat{}) : SortAddress{}
                    [anywhere{}(), functional{}(), injective{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(\in{SortNat{}, R}(X0:SortNat{}, s{}(z{}())), \top{R}())
                    ),
                    \equals{SortAddress{}, R}(
                        wrap{}(X0:SortNat{}),
                        \and{SortAddress{}}(wrap{}(z{}()), \top{SortAddress{}}())
                    )
                ) [anywhere{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(
                            \in{SortNat{}, R}(X0:SortNat{}, X:SortNat{}),
                            \and{R}(\in{SortNat{}, R}(X1:SortNat{}, X:SortNat{}), \top{R}())
                        )
                    ),
                    \equals{SortAddress{}, R}(
                        twin{}(X0:SortNat{}, X1:SortNat{}),
                        \and{SortAddress{}}(wrap{}(z{}()), \top{SortAddress{}}())
                    )
                ) [anywhere{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(\in{SortNat{}, R}(X0:SortNat{}, X:SortNat{}), \top{R}())
                    ),
                    \equals{SortAddress{}, R}(
                        any{}(X0:SortNat{}),
                        \and{SortAddress{}}(wrap{}(z{}()), \top{SortAddress{}}())
                    )
                ) [anywhere{}(), owise{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    fn normal(definition: &BackendDefinition, source: &str) -> bool {
        let term = definition
            .internalize_term(&parse_pattern(source).expect("term should parse"), &[])
            .expect("term should internalize");
        definition.instance_normal(&term).is_some()
    }

    /// 5104f81b: the ground `wrap(s(z))` is concrete after normalization but not a normal form,
    /// so ground terms are scanned like any other.
    #[test]
    fn ground_terms_are_scanned_whatever_their_shape() {
        let _run = run();
        let definition = definition();
        let term = |source: &str| {
            definition
                .internalize_term(&parse_pattern(source).expect("term should parse"), &[])
                .expect("term should internalize")
        };
        let redex = term("wrap{}(s{}(z{}()))");
        assert!(redex.concrete_after_normalization());
        assert_eq!(definition.instance_normal(&redex), None);
        let normal = definition.instance_normal(&term("wrap{}(s{}(s{}(z{}())))"));
        assert!(normal.is_some());
        // Its subterm `s(s(z))` inherits the token.
        assert_eq!(
            normal.map(InstanceNormal::argument),
            definition.instance_normal(&term("s{}(s{}(z{}()))"))
        );
        assert_eq!(definition.instance_normal(&term("any{}(z{}())")), None);
    }

    /// ece6117d, B4: a simplification whose left-hand side is an `\and` of term patterns is filed
    /// in the predicate theory, which equation selection never offers an application; here
    /// `\and(tag(s(X)), tag(s(X))) = tag(X)` rewrites `tag(s(z))`, which no offered equation
    /// reaches. With selection incomplete no equation head and no collection is instance-normal;
    /// without the axiom `tag(s(z))` is.
    #[test]
    fn an_equation_selection_does_not_offer_leaves_no_equation_head_instance_normal() {
        let _run = run();
        let source = |lemma: &str| {
            format!(
                r#"[]
            module MAIN
                sort SortNat{{}} []
                sort SortAddress{{}} []
                hooked-sort SortMap{{}}
                    [hook{{}}("MAP.Map"), unit{{}}(mapUnit{{}}()), element{{}}(mapItem{{}}()), concat{{}}(mapConcat{{}}())]
                symbol z{{}}() : SortNat{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol s{{}}(SortNat{{}}) : SortNat{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol tag{{}}(SortNat{{}}) : SortAddress{{}} [anywhere{{}}(), functional{{}}()]
                hooked-symbol mapUnit{{}}() : SortMap{{}} [function{{}}(), total{{}}(), hook{{}}("MAP.unit")]
                hooked-symbol mapItem{{}}(SortNat{{}}, SortNat{{}}) : SortMap{{}}
                    [function{{}}(), total{{}}(), hook{{}}("MAP.element")]
                hooked-symbol mapConcat{{}}(SortMap{{}}, SortMap{{}}) : SortMap{{}}
                    [function{{}}(), hook{{}}("MAP.concat"), assoc{{}}(), comm{{}}()]
                {lemma}
            endmodule []"#
            )
        };
        let lemma = r#"axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortAddress{}, R}(
                        \and{SortAddress{}}(tag{}(s{}(X:SortNat{})), tag{}(s{}(X:SortNat{}))),
                        \and{SortAddress{}}(tag{}(X:SortNat{}), \top{SortAddress{}}())
                    )
                ) [simplification{}()]"#;
        let internalize = |source: String| {
            let syntax = parse_definition(&source).expect("definition should parse");
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
        };
        let incomplete = internalize(source(lemma));
        assert!(incomplete.equation_selection_complete().is_none());
        assert!(!normal(&incomplete, "tag{}(s{}(z{}()))"));
        assert!(!normal(&incomplete, "mapItem{}(z{}(), z{}())"));
        assert!(normal(&incomplete, "s{}(z{}())"));
        let complete = internalize(source(""));
        assert!(complete.equation_selection_complete().is_some());
        assert!(normal(&complete, "tag{}(s{}(z{}()))"));
        assert!(normal(&complete, "mapItem{}(z{}(), z{}())"));
    }

    #[test]
    fn values_variables_and_constructors_over_them_are_instance_normal() {
        let definition = definition();
        assert!(normal(&definition, "X:SortNat{}"));
        assert!(normal(&definition, "s{}(s{}(X:SortNat{}))"));
        assert!(!normal(&definition, "s{}(f{}(X:SortNat{}))"));
        assert!(!normal(&definition, "f{}(z{}())"));
    }

    #[test]
    fn an_anywhere_application_is_normal_when_no_equation_unifies_with_it() {
        let _run = run();
        let definition = definition();
        assert!(!normal(&definition, "wrap{}(s{}(X:SortNat{}))"));
        assert!(!normal(&definition, "wrap{}(X:SortNat{})"));
        assert!(normal(&definition, "wrap{}(s{}(s{}(X:SortNat{})))"));
        assert!(normal(&definition, "wrap{}(z{}())"));
        assert!(!normal(&definition, "wrap{}(f{}(X:SortNat{}))"));
    }

    /// An equation that gives the subject back excludes nothing: its instance there is `t = t`,
    /// which leaves `t` a normal form, as the evaluator leaves it. `pair(X, Y) = pair(z, Y)` gives
    /// every instance of `pair(z, Y)` back, so `pair(z, z)` and `pair(z, W)` are normal, while
    /// `pair(s(z), z)`, which it rewrites, and `pair(W, z)`, some of whose instances it rewrites,
    /// are not; `stick(X) = stick(z)` gives back only `stick(z)`.
    #[test]
    fn an_equation_that_gives_the_subject_back_leaves_it_normal() {
        let _run = run();
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortNat{} []
                sort SortAddress{} []
                symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol s{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol pair{}(SortNat{}, SortNat{}) : SortAddress{} [anywhere{}(), functional{}()]
                symbol stick{}(SortNat{}) : SortAddress{} [anywhere{}(), functional{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(
                            \in{SortNat{}, R}(X0:SortNat{}, X:SortNat{}),
                            \and{R}(\in{SortNat{}, R}(X1:SortNat{}, Y:SortNat{}), \top{R}())
                        )
                    ),
                    \equals{SortAddress{}, R}(
                        pair{}(X0:SortNat{}, X1:SortNat{}),
                        \and{SortAddress{}}(pair{}(z{}(), Y:SortNat{}), \top{SortAddress{}}())
                    )
                ) [anywhere{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(\in{SortNat{}, R}(X0:SortNat{}, X:SortNat{}), \top{R}())
                    ),
                    \equals{SortAddress{}, R}(
                        stick{}(X0:SortNat{}),
                        \and{SortAddress{}}(stick{}(z{}()), \top{SortAddress{}}())
                    )
                ) [anywhere{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        assert!(normal(&definition, "pair{}(z{}(), z{}())"));
        assert!(normal(&definition, "pair{}(z{}(), W:SortNat{})"));
        assert!(!normal(&definition, "pair{}(s{}(z{}()), z{}())"));
        assert!(!normal(&definition, "pair{}(W:SortNat{}, z{}())"));
        assert!(normal(&definition, "stick{}(z{}())"));
        assert!(!normal(&definition, "stick{}(s{}(z{}()))"));
        assert!(!normal(&definition, "stick{}(W:SortNat{})"));
    }

    /// The equation variables are renamed apart from the subject's, and a non-linear pattern
    /// binds consistently: `twin(z, s(Y))` has no instance with equal arguments.
    #[test]
    fn non_linear_patterns_bind_consistently_and_apart_from_the_subject() {
        let _run = run();
        let definition = definition();
        assert!(normal(&definition, "twin{}(z{}(), s{}(Y:SortNat{}))"));
        assert!(!normal(&definition, "twin{}(Y:SortNat{}, z{}())"));
        assert!(!normal(&definition, "twin{}(X:SortNat{}, X:SortNat{})"));
    }

    /// A collection argument is a value when its elements are: an anywhere application over a
    /// map stays instance-normal, and a function element in the map does not.
    #[test]
    fn collections_are_instance_normal_when_their_elements_are() {
        let _run = run();
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortNat{} []
                sort SortBox{} []
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol f{}(SortNat{}) : SortNat{} [function{}(), total{}(), no-evaluators{}()]
                symbol box{}(SortMap{}) : SortBox{} [anywhere{}(), functional{}(), injective{}()]
                hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortNat{}, SortNat{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        assert!(normal(&definition, "box{}(mapItem{}(z{}(), z{}()))"));
        assert!(normal(
            &definition,
            "box{}(mapConcat{}(mapItem{}(z{}(), z{}()), M:SortMap{}))"
        ));
        assert!(!normal(&definition, "box{}(mapItem{}(z{}(), f{}(z{}())))"));
    }

    /// Priority and `requires` are ignored: an `owise` equation still rewrites some instances.
    #[test]
    fn every_equation_counts_whatever_its_priority() {
        let definition = definition();
        assert!(!normal(&definition, "any{}(s{}(X:SortNat{}))"));
    }

    /// `lift`, `pick` and `tagged` are anywhere heads with one equation each,
    /// `lift(1) = lift(0)`, `pick(s(X) #as Y) = pick(z)` (an as-pattern is a conjunction) and
    /// `tagged(inj{SortA, SortTop}(X)) = pick(z)`. An application is instance-normal only when
    /// no instance of it is an instance of the equation's left-hand side: a different domain
    /// value, a `z` against `s(X)`, and an injection from a sort with no common subsort with
    /// `SortA`; with `SortC` below both `SortA` and `SortB`, an injection from `SortB` may
    /// denote an injection from `SortA`.
    #[test]
    fn domain_values_conjunctions_and_injection_sources_decide_unifiability() {
        let _run = run();
        let definition = |overlap: bool| {
            let below_both = if overlap {
                [("SortC", "SortA"), ("SortC", "SortB"), ("SortC", "SortTop")]
                    .map(|(sub, sup)| {
                        format!(
                            r"axiom{{R}} \exists{{R}}(V:{sup}{{}},
                                \equals{{{sup}{{}}, R}}(V:{sup}{{}}, inj{{{sub}{{}}, {sup}{{}}}}(F:{sub}{{}})))
                                [subsort{{{sub}{{}}, {sup}{{}}}}()]"
                        )
                    })
                    .join("\n")
            } else {
                String::new()
            };
            let equation = |head: &str, argument_sort: &str, left: &str, right: &str| {
                format!(
                    r"axiom{{R}} \implies{{R}}(
                        \and{{R}}(
                            \top{{R}}(),
                            \and{{R}}(\in{{{argument_sort}{{}}, R}}(X0:{argument_sort}{{}}, {left}), \top{{R}}())
                        ),
                        \equals{{SortAddress{{}}, R}}(
                            {head}{{}}(X0:{argument_sort}{{}}),
                            \and{{SortAddress{{}}}}({right}, \top{{SortAddress{{}}}}())
                        )
                    ) [anywhere{{}}()]"
                )
            };
            let source = format!(
                r#"[]
                module MAIN
                    sort SortNat{{}} []
                    sort SortAddress{{}} []
                    sort SortTop{{}} []
                    sort SortA{{}} []
                    sort SortB{{}} []
                    sort SortC{{}} []
                    hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                    symbol inj{{From, To}}(From) : To [sortInjection{{}}(), injective{{}}()]
                    symbol z{{}}() : SortNat{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                    symbol s{{}}(SortNat{{}}) : SortNat{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                    symbol a{{}}() : SortA{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                    symbol b{{}}() : SortB{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                    symbol c{{}}() : SortC{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                    symbol lift{{}}(SortInt{{}}) : SortAddress{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
                    symbol pick{{}}(SortNat{{}}) : SortAddress{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
                    symbol tagged{{}}(SortTop{{}}) : SortAddress{{}} [anywhere{{}}(), functional{{}}(), injective{{}}()]
                    axiom{{R}} \exists{{R}}(V:SortTop{{}},
                        \equals{{SortTop{{}}, R}}(V:SortTop{{}}, inj{{SortA{{}}, SortTop{{}}}}(F:SortA{{}})))
                        [subsort{{SortA{{}}, SortTop{{}}}}()]
                    axiom{{R}} \exists{{R}}(V:SortTop{{}},
                        \equals{{SortTop{{}}, R}}(V:SortTop{{}}, inj{{SortB{{}}, SortTop{{}}}}(F:SortB{{}})))
                        [subsort{{SortB{{}}, SortTop{{}}}}()]
                    {below_both}
                    {lift}
                    {pick}
                    {tagged}
                endmodule []"#,
                lift = equation(
                    "lift",
                    "SortInt",
                    r#"\dv{SortInt{}}("1")"#,
                    r#"lift{}(\dv{SortInt{}}("0"))"#
                ),
                pick = equation(
                    "pick",
                    "SortNat",
                    r"\and{SortNat{}}(s{}(X:SortNat{}), Y:SortNat{})",
                    "pick{}(z{}())"
                ),
                tagged = equation(
                    "tagged",
                    "SortTop",
                    r"inj{SortA{}, SortTop{}}(X:SortA{})",
                    "pick{}(z{}())"
                ),
            );
            let syntax = parse_definition(&source).expect("definition should parse");
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
        };
        let apart = definition(false);
        assert!(normal(&apart, r#"lift{}(\dv{SortInt{}}("2"))"#));
        assert!(normal(&apart, r#"lift{}(\dv{SortInt{}}("0"))"#));
        assert!(!normal(&apart, r#"lift{}(\dv{SortInt{}}("1"))"#));
        assert!(!normal(&apart, "lift{}(I:SortInt{})"));
        assert!(normal(&apart, "pick{}(z{}())"));
        assert!(!normal(&apart, "pick{}(s{}(z{}()))"));
        assert!(!normal(&apart, "pick{}(N:SortNat{})"));
        let from = |sort: &str| format!("tagged{{}}(inj{{{sort}{{}}, SortTop{{}}}}(V:{sort}{{}}))");
        assert!(normal(&apart, &from("SortB")));
        assert!(!normal(&apart, &from("SortA")));
        assert!(!normal(&apart, "tagged{}(T:SortTop{})"));
        let overlapping = definition(true);
        assert!(!normal(&overlapping, &from("SortB")));
        assert!(!normal(&overlapping, &from("SortC")));

        // Unification decomposes an anywhere head only on instance-normal applications, so it
        // keeps as one equation each pair the equations may identify: `pick(s(N))` is
        // `pick(z)` for every `N`, and `lift(I)` is `lift(0)` for `I = 0` and, through the
        // equation `lift(1) = lift(0)`, for `I = 1`; the substitution `I = 0` alone loses
        // `I = 1`.
        let term = |source: &str| {
            apart
                .internalize_term(&parse_pattern(source).expect("term should parse"), &[])
                .expect("term should internalize")
        };
        for (left, right) in [
            ("pick{}(s{}(N:SortNat{}))", "pick{}(z{}())"),
            ("lift{}(I:SortInt{})", r#"lift{}(\dv{SortInt{}}("0"))"#),
        ] {
            let result = crate::unification::unify_term_pairs(
                &apart,
                crate::substitution::Substitution::new(),
                [(term(left), term(right))],
            );
            let crate::unification::UnificationResult::Unified(unified) = &result else {
                panic!("{left} = {right} is satisfiable: {result:?}");
            };
            assert!(unified.substitution.is_empty(), "{left}: {result:?}");
            assert_eq!(unified.constraints.len(), 1, "{left}: {result:?}");
        }
    }

    /// The classifier arms of the syntactic test separate two roots exactly where the rigidity
    /// predicate `rigid` below holds of both and their pair rests on a ground that separates
    /// (`grounded`): rigid are a domain value, a free-constructor application, an equation-head
    /// application on the subject side, and one on the pattern side exactly when the check
    /// admits its head; an injection is separated only from such an application that
    /// kk:t401-inj-ctor-distinct's convention parts from it (`m1`, with `SortNat` below its
    /// sort), a collection from nothing. Moved (cause: APARTSTEP, ruling a8 (b)): the rigid
    /// anywhere heads `wrap` and `tag`, and the constructors `z` and `s` of `SortNat` against the
    /// `SortAddress` injection (outside the convention: another sort), are no longer separated
    /// from the injection; the text now writes `SortNat < SortAddress`, so that `m1` is in the
    /// convention's scope and stays separated. A free constructor's application is separated from another rigid root
    /// only on the ground of that pair: from another free constructor's of its sort, in every
    /// reading (kk:t396 (4)); from an anywhere production's of its sort under
    /// kk:t818-kore-anywhere-apart's `congruence-apart`, which this default run takes; and from
    /// nothing else, nothing asked: not a domain value (t396 (13)), not an equation head that
    /// is no such production (rigidity says no equation rewrites it to the constructor, not
    /// that it denotes another element, kk:t13-fn-no-equation), not a term of another sort
    /// (t396 (6)). Two equation heads that differ are not separated (kk:t818 (7) relates no two
    /// such symbols), nor a domain value from an equation head unless it is an anywhere
    /// production of its sort (ruling a8). Checked for every pair of root kinds those arms decide, on every combination
    /// of sides a resolved pair can have, in a definition where every head is admitted and in
    /// one where the pair `wrap(z) = m1`, `wrap(X) = m2` withdraws `wrap` and makes it such a
    /// production, so that `m1` against `wrap(z)` is separated there on the subject side only.
    #[test]
    fn the_classifier_arms_separate_the_roots_the_rigidity_predicate_did() {
        let _run = run();
        fn rigid(definition: &BackendDefinition, (side, term): Sided<'_>) -> bool {
            match term.kind() {
                TermKind::DomainValue { .. } => true,
                TermKind::Application { symbol, .. } => match symbol.attributes.head_role() {
                    HeadRole::FreeConstructor => true,
                    HeadRole::EquationHead => {
                        side == Side::Subject
                            || definition
                                .value_claims()
                                .admit(&TermIndex::Symbol(symbol.name.clone()))
                                .is_some()
                    }
                    HeadRole::Function { .. }
                    | HeadRole::Uninterpreted
                    | HeadRole::Plain
                    | HeadRole::Residual => false,
                },
                TermKind::Injection { .. }
                | TermKind::Variable(_)
                | TermKind::And(..)
                | TermKind::Map { .. }
                | TermKind::List { .. }
                | TermKind::Set { .. } => false,
            }
        }
        let wrap_equation = |argument: &str, result: &str| {
            format!(
                r"axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortNat{{}}, R}}(X0:SortNat{{}}, {argument}), \top{{R}}())),
                    \equals{{SortAddress{{}}, R}}(
                        wrap{{}}(X0:SortNat{{}}),
                        \and{{SortAddress{{}}}}({result}, \top{{SortAddress{{}}}}())
                    )
                ) [anywhere{{}}()]"
            )
        };
        let withdrawing = [
            wrap_equation("z{}()", "m1{}()"),
            wrap_equation("X:SortNat{}", "m2{}()"),
        ]
        .join("\n");
        let mut checked = 0;
        for (equations, wrap_admitted) in [("", true), (withdrawing.as_str(), false)] {
            checked += classifier_arms_agree_with(rigid, equations, wrap_admitted);
        }
        // Ten roots on each side, less the two same-kind pairs and the seven same-name pairs, in
        // each of the two definitions.
        assert_eq!(checked, 2 * 4 * (10 * 10 - 2 - 7));
    }

    /// The pairs of `the_classifier_arms_separate_the_roots_the_rigidity_predicate_did` checked
    /// in the definition with the extra axioms `equations`, whose head `wrap` is admitted exactly
    /// when `wrap_admitted`.
    fn classifier_arms_agree_with(
        rigid: fn(&BackendDefinition, Sided<'_>) -> bool,
        equations: &str,
        wrap_admitted: bool,
    ) -> usize {
        let syntax = parse_definition(&format!(
            r#"[]
            module MAIN
                sort SortNat{{}} []
                sort SortAddress{{}} []
                hooked-sort SortMap{{}}
                    [hook{{}}("MAP.Map"), unit{{}}(mapUnit{{}}()), element{{}}(mapItem{{}}()), concat{{}}(mapConcat{{}}())]
                symbol z{{}}() : SortNat{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol s{{}}(SortNat{{}}) : SortNat{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol m1{{}}() : SortAddress{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol m2{{}}() : SortAddress{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol f{{}}(SortNat{{}}) : SortNat{{}} [function{{}}(), total{{}}(), no-evaluators{{}}()]
                symbol wrap{{}}(SortNat{{}}) : SortAddress{{}} [anywhere{{}}(), functional{{}}()]
                symbol tag{{}}(SortNat{{}}) : SortAddress{{}} [anywhere{{}}(), functional{{}}()]
                symbol label{{}}(SortNat{{}}) : SortAddress{{}} [constructor{{}}(), functional{{}}(), macro{{}}()]
                symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
                axiom{{R}} \exists{{R}}(V:SortAddress{{}}, \equals{{SortAddress{{}}, R}}(V:SortAddress{{}},
                    inj{{SortNat{{}}, SortAddress{{}}}}(F:SortNat{{}}))) [subsort{{SortNat{{}}, SortAddress{{}}}}()]
                hooked-symbol mapUnit{{}}() : SortMap{{}} [function{{}}(), total{{}}(), hook{{}}("MAP.unit")]
                hooked-symbol mapItem{{}}(SortNat{{}}, SortNat{{}}) : SortMap{{}}
                    [function{{}}(), total{{}}(), hook{{}}("MAP.element")]
                hooked-symbol mapConcat{{}}(SortMap{{}}, SortMap{{}}) : SortMap{{}}
                    [function{{}}(), hook{{}}("MAP.concat"), assoc{{}}(), comm{{}}()]
                {equations}
            endmodule []"#
        ))
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let admitted = |name: &str| {
            definition
                .value_claims()
                .admit(&TermIndex::Symbol(name.into()))
                .is_some()
        };
        assert_eq!(admitted("wrap"), wrap_admitted);
        assert!(admitted("tag"));
        let term = |source: &str| {
            definition
                .internalize_term(&parse_pattern(source).expect("term should parse"), &[])
                .expect("term should internalize")
        };
        let zero = term("z{}()");
        let terms = [
            Term::raw_domain_value(Sort::simple("SortNat"), "1"),
            Term::injection(
                Sort::simple("SortNat"),
                Sort::simple("SortAddress"),
                zero.clone(),
            ),
            term("mapItem{}(z{}(), z{}())"),
            zero.clone(),
            term("s{}(z{}())"),
            term("wrap{}(z{}())"),
            term("tag{}(z{}())"),
            term("f{}(z{}())"),
            term("label{}(z{}())"),
            term("m1{}()"),
        ];
        let production = |term: &Term| {
            matches!(term.kind(), TermKind::Application { symbol, .. }
                if symbol.attributes.anywhere_production())
        };
        // `wrap` heads anywhere equations exactly where they withdraw it; `tag` heads none.
        assert_eq!(production(&terms[5]), !wrap_admitted);
        assert!(!production(&terms[6]));
        // kk:t401-inj-ctor-distinct's convention, as the text records it on the symbol, parts
        // `application` from `injection`: no sort variables, the injection's target is the
        // symbol's result sort, and its source one the convention holds at.
        let convention_parts =
            |application: &Term, injection: &Term| match (application.kind(), injection.kind()) {
                (
                    TermKind::Application {
                        symbol,
                        sort_arguments,
                        ..
                    },
                    TermKind::Injection { source, target, .. },
                ) => {
                    sort_arguments.is_empty()
                        && symbol.sort_variables.is_empty()
                        && *target == symbol.result_sort
                        && symbol.attributes.apart_from_injection(source)
                }
                _ => false,
            };
        // The convention parts `m1` (a constructor of `SortAddress`, `SortNat` below it) from
        // the injection, and neither the anywhere heads nor the constructors of `SortNat`.
        for (index, parted) in [(9, true), (5, false), (6, false), (3, false), (4, false)] {
            assert_eq!(
                convention_parts(&terms[index], &terms[1]),
                parted,
                "{:?}",
                terms[index]
            );
        }
        // The ground of two rigid roots that differ, as the doc of the test states it.
        let grounded = |left: &Term, right: &Term| {
            let free = |term: &Term| {
                matches!(term.kind(), TermKind::Application { symbol, .. }
                    if symbol.attributes.head_role() == HeadRole::FreeConstructor)
            };
            let application = |term: &Term| matches!(term.kind(), TermKind::Application { .. });
            let value = |term: &Term| matches!(term.kind(), TermKind::DomainValue { .. });
            match (free(left), free(right)) {
                // kk:t818 (7) relates an anywhere production to the domain values of its sort,
                // and no two equation heads to each other (ruling a8).
                (false, false) if application(left) && application(right) => false,
                (false, false) if application(left) && value(right) => {
                    left.sort() == right.sort() && production(left)
                }
                (false, false) if value(left) && application(right) => {
                    left.sort() == right.sort() && production(right)
                }
                (false, false) => true,
                (true, true) => left.sort() == right.sort(),
                (true, false) => left.sort() == right.sort() && production(right),
                (false, true) => left.sort() == right.sort() && production(left),
            }
        };
        let arguments = NormalArguments::of_subterms_for_test(&definition, &zero)
            .expect("a constant has no subterms");
        let sides = [Side::Pattern, Side::Subject];
        let mut checked = 0;
        for left in &terms {
            for right in &terms {
                let other_arm = match (left.kind(), right.kind()) {
                    (TermKind::DomainValue { .. }, TermKind::DomainValue { .. })
                    | (TermKind::Injection { .. }, TermKind::Injection { .. }) => true,
                    (
                        TermKind::Application { symbol: left, .. },
                        TermKind::Application { symbol: right, .. },
                    ) => left.name == right.name,
                    _ => false,
                };
                if other_arm {
                    continue;
                }
                for left_side in sides {
                    for right_side in sides {
                        let (left, right) = ((left_side, left), (right_side, right));
                        let expected = match (left.1.kind(), right.1.kind()) {
                            (TermKind::Injection { .. }, TermKind::Application { .. }) => {
                                !(rigid(&definition, right) && convention_parts(right.1, left.1))
                            }
                            (TermKind::Application { .. }, TermKind::Injection { .. }) => {
                                !(rigid(&definition, left) && convention_parts(left.1, right.1))
                            }
                            _ => {
                                !(rigid(&definition, left)
                                    && rigid(&definition, right)
                                    && grounded(left.1, right.1))
                            }
                        };
                        let mut unifier = SyntacticUnifier {
                            definition: &definition,
                            subject_values: InheritedFromArguments(arguments),
                            bindings: HashMap::new(),
                            pending: Vec::new(),
                        };
                        assert_eq!(
                            unifier.unify_one(left, right),
                            expected,
                            "{left:?} against {right:?}"
                        );
                        checked += 1;
                    }
                }
            }
        }
        checked
    }

    /// `seq` is an anywhere head over the constructors `a`, `b`, `c` of `SortS`; `h` and `wk` are
    /// anywhere heads from `SortS` to `SortH`, whose constructor is `z`. With `withdrawn`, `seq`
    /// has the unit equation `a ; S = S` and the reassociation `(S1 ; S2) ; S3 = S1 ; (S2 ; S3)`,
    /// whose pair with itself the check does not show to join, so `seq` is withdrawn; without,
    /// `seq` has no equation. `h` has the executable equation `h(c) = z`, which mentions no `seq`,
    /// and the simplification lemma `h(seq(X, Y)) = z`, which the check's closure does not read,
    /// so `h` is admitted in both. `wk` has the equation `wk(seq(X, a)) = z`. With
    /// `idempotent_at_c` and not `withdrawn`, `seq` has the one equation `c ; c = c`, which
    /// overlaps no other left side, so `seq` stays admitted and heads an anywhere equation with
    /// no requires.
    ///
    /// `seq` writes `functional{}()` and its one-value sentence ([`SeqWriting::Functional`]), as
    /// `h` and `wk` do: the form the frontend writes on an anywhere base head, so that none of
    /// them is a function and each anywhere equation's sides bound their classes of roots.
    fn nested_heads(withdrawn: bool) -> BackendDefinition {
        nested_heads_with(withdrawn, false, SeqWriting::Functional)
    }

    /// How [`nested_heads_written`] declares `seq`.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    enum SeqWriting {
        /// `[anywhere{}(), function{}(), value-production{}()]`, the pair a text may still
        /// write: kk:t818-kore-anywhere-apart's scope reads it as written, a function, which
        /// the scope leaves out as for [`Self::Function`] (a8, 2026-12-03, docs/compatibility.md
        /// "value-production"), though the role reads it as no function. A function's
        /// application may be any term of its sort, so `seq`'s anywhere equation leaves its
        /// class of roots without bound, and with it every class (`AnywhereRoots::Unbounded`).
        Marked,
        /// `[anywhere{}(), function{}()]`: a function, which kk:t818-kore-anywhere-apart's
        /// scope leaves out (its (7), ruling a8 of 2026-12-01), whatever equations it heads.
        Function,
        /// `[anywhere{}(), functional{}()]` beside its written one-value sentence, so that its
        /// one value rests on no reading of kk:t397, and beside a second anywhere production
        /// `other` with `other(c) = c`: writing neither `function{}()` nor `constructor{}()`,
        /// `seq` is a production kk:t818-kore-anywhere-apart speaks of where it heads anywhere
        /// equations with no requires.
        Functional,
    }

    /// [`nested_heads`] with `c ; c = c` where `idempotent_at_c`, and with `seq` declared as
    /// `seq_writing` says.
    fn nested_heads_with(
        withdrawn: bool,
        idempotent_at_c: bool,
        seq_writing: SeqWriting,
    ) -> BackendDefinition {
        nested_heads_written(withdrawn, idempotent_at_c, seq_writing, "c{}()", "")
    }

    /// [`nested_heads_with`] where `c ; c` equals `idempotent_right` rather than `c`, with the
    /// sentences `side` declared beside the others.
    fn nested_heads_written(
        withdrawn: bool,
        idempotent_at_c: bool,
        seq_writing: SeqWriting,
        idempotent_right: &str,
        side: &str,
    ) -> BackendDefinition {
        let seq = match seq_writing {
            SeqWriting::Marked => {
                "symbol seq{}(SortS{}, SortS{}) : SortS{} [anywhere{}(), function{}(), value-production{}()]"
            }
            SeqWriting::Function => {
                "symbol seq{}(SortS{}, SortS{}) : SortS{} [anywhere{}(), function{}()]"
            }
            SeqWriting::Functional => {
                r"symbol seq{}(SortS{}, SortS{}) : SortS{} [anywhere{}(), functional{}()]
                axiom{R} \exists{R}(
                    Y:SortS{},
                    \equals{SortS{}, R}(seq{}(X0:SortS{}, X1:SortS{}), Y:SortS{})
                ) [functional{}()]
                symbol other{}(SortS{}) : SortS{} [anywhere{}(), functional{}()]
                axiom{R} \exists{R}(
                    Y:SortS{},
                    \equals{SortS{}, R}(other{}(X0:SortS{}), Y:SortS{})
                ) [functional{}()]"
            }
        };
        let seq_writes_function = seq_writing != SeqWriting::Functional;
        // `other`, declared beside a `seq` that writes no `function{}()`, is a second anywhere
        // production of `SortS`: `other(c) = c`.
        let anywhere = |head: &str, result: &str, arguments: &[&str], right: &str| {
            let variables = (0..arguments.len())
                .map(|index| format!("X{index}:SortS{{}}"))
                .collect::<Vec<_>>();
            let memberships = arguments.iter().zip(&variables).rev().fold(
                r"\top{R}()".to_owned(),
                |rest, (pattern, variable)| {
                    format!(r"\and{{R}}(\in{{SortS{{}}, R}}({variable}, {pattern}), {rest})")
                },
            );
            format!(
                r"axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), {memberships}),
                    \equals{{{result}{{}}, R}}(
                        {head}{{}}({}),
                        \and{{{result}{{}}}}({right}, \top{{{result}{{}}}}())
                    )
                ) [anywhere{{}}()]",
                variables.join(", "),
            )
        };
        let other = if seq_writes_function {
            String::new()
        } else {
            anywhere("other", "SortS", &["c{}()"], "c{}()")
        };
        let reassociation = if withdrawn {
            [
                anywhere("seq", "SortS", &["a{}()", "S:SortS{}"], "S:SortS{}"),
                anywhere(
                    "seq",
                    "SortS",
                    &["seq{}(S1:SortS{}, S2:SortS{})", "S3:SortS{}"],
                    "seq{}(S1:SortS{}, seq{}(S2:SortS{}, S3:SortS{}))",
                ),
            ]
            .join("\n")
        } else if idempotent_at_c {
            anywhere("seq", "SortS", &["c{}()", "c{}()"], idempotent_right)
        } else {
            String::new()
        };
        let source = format!(
            r#"[]
            module MAIN
                sort SortS{{}} []
                sort SortH{{}} []
                symbol z{{}}() : SortH{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol b{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                symbol c{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                {seq}
                {side}
                symbol h{{}}(SortS{{}}) : SortH{{}} [anywhere{{}}(), functional{{}}()]
                axiom{{R}} \exists{{R}}(
                    Y:SortH{{}},
                    \equals{{SortH{{}}, R}}(h{{}}(X0:SortS{{}}), Y:SortH{{}})
                ) [functional{{}}()]
                symbol wk{{}}(SortS{{}}) : SortH{{}} [anywhere{{}}(), functional{{}}()]
                axiom{{R}} \exists{{R}}(
                    Y:SortH{{}},
                    \equals{{SortH{{}}, R}}(wk{{}}(X0:SortS{{}}), Y:SortH{{}})
                ) [functional{{}}()]
                {reassociation}
                {other}
                {h}
                {wk}
                axiom{{R}} \implies{{R}}(
                    \top{{R}}(),
                    \equals{{SortH{{}}, R}}(
                        h{{}}(seq{{}}(X:SortS{{}}, Y:SortS{{}})),
                        \and{{SortH{{}}}}(z{{}}(), \top{{SortH{{}}}}())
                    )
                ) [simplification{{}}()]
            endmodule []"#,
            h = anywhere("h", "SortH", &["c{}()"], "z{}()"),
            wk = anywhere("wk", "SortH", &["seq{}(X:SortS{}, a{}())"], "z{}()"),
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    /// An equation-head application written in a scanned left-hand side is read by its root
    /// where the check admits its head: a step of the normal-form model matches `seq(X, a)` only
    /// against a sequence, so `wk(seq(b, c))` is a normal form, its `c` apart from `a`.
    ///
    /// A fixed root against a constructor is apart only on the ground of that pair: rigidity
    /// shows that no equation rewrites `seq(X, a)` to `b`, not that it denotes another element.
    /// Where `seq` heads no equation it is no production kk:t818-kore-anywhere-apart speaks of,
    /// and an application no equation covers may denote any element (kk:t13-fn-no-equation;
    /// kk:t396 (6) states nothing of a symbol without `constructor{}()`): `seq(X, a)` against
    /// `b` is unstated, in every mode and with nothing asked, so neither `wk(b)` nor `h(b)`
    /// (the lemma's `h(seq(X, Y))`) gets a token. Where `seq` heads the anywhere equation
    /// `c ; c = c` and stays admitted, written with `functional{}()` and neither `function{}()`
    /// nor `constructor{}()`, it is such a production: the pair is apart under kk:t818's
    /// `congruence-apart` (the congruence relates no `seq(X, a)` to `b`), which a default run
    /// takes and records, giving `wk(b)` a token, while a strict run stops there. The contrast
    /// is the cause: where `seq` writes `function{}()`, alone or beside `value-production{}()`
    /// (the pair, read as written in the row's scope, a8 2026-12-03), it is a function, which
    /// the row's scope leaves out, and the pair is unstated in every mode, nothing asked.
    ///
    /// Where `seq` is withdrawn, `seq(b, c)` gets no token, and neither does `wk(b)`: `wk`'s
    /// pair with `seq`'s unit equation at `wk(seq(a, a))` (`z` against `wk(a)`) does not join,
    /// so the gate at `wk` itself refuses it. The pattern-side gate at a head that keeps its
    /// claims is pinned by `a_lemma_that_nests_a_withdrawn_head_reads_it_up_to_equations`.
    #[test]
    fn a_pattern_side_equation_head_is_read_by_its_root_where_it_is_admitted() {
        use crate::open_point::{CONGRUENCE_APART, OpenPoint, ReadingMode, ReadingScope};
        let admitted = nested_heads(false);
        assert!(admitted.value_claims().tainted_symbols().is_empty());
        assert!(normal(&admitted, "wk{}(seq{}(b{}(), c{}()))"));
        assert!(!normal(&admitted, "wk{}(seq{}(b{}(), a{}()))"));
        assert!(!normal(&admitted, "wk{}(seq{}(b{}(), X:SortS{}))"));
        assert!(!normal(&admitted, "h{}(c{}())"));
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            assert!(!normal(&admitted, "wk{}(b{}())"), "{mode:?}");
            assert!(!normal(&admitted, "h{}(b{}())"), "{mode:?}");
            assert_eq!(scope.opened(), None);
            assert_eq!(scope.readings(), Vec::new());
        }
        let seq_is_production = |definition: &BackendDefinition| {
            definition
                .symbols()
                .get("seq")
                .expect("seq is declared")
                .attributes
                .anywhere_production()
        };
        for seq_writing in [SeqWriting::Function, SeqWriting::Marked] {
            let written_function = nested_heads_with(false, true, seq_writing);
            assert!(!seq_is_production(&written_function), "{seq_writing:?}");
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let scope = ReadingScope::enter(mode);
                assert!(
                    !normal(&written_function, "wk{}(b{}())"),
                    "{seq_writing:?}, {mode:?}"
                );
                assert_eq!(scope.opened(), None, "{seq_writing:?}, {mode:?}");
                assert_eq!(scope.readings(), Vec::new(), "{seq_writing:?}, {mode:?}");
            }
        }
        let productive = nested_heads_with(false, true, SeqWriting::Functional);
        assert!(productive.value_claims().tainted_symbols().is_empty());
        assert!(seq_is_production(&productive));
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert!(normal(&productive, "wk{}(b{}())"));
            assert_eq!(scope.opened(), None);
            assert_eq!(scope.readings(), vec![CONGRUENCE_APART]);
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            assert!(!normal(&productive, "wk{}(b{}())"));
            assert_eq!(scope.opened(), Some(OpenPoint::KORE_ANYWHERE_APART.into()));
        }
        let withdrawn = nested_heads(true);
        let tainted = withdrawn.value_claims().tainted_symbols();
        assert!(
            tainted.iter().any(|symbol| symbol.as_ref() == "seq"),
            "{tainted:?}"
        );
        assert!(
            tainted.iter().any(|symbol| symbol.as_ref() == "wk"),
            "{tainted:?}"
        );
        assert!(!normal(&withdrawn, "seq{}(b{}(), c{}())"));
        assert!(!normal(&withdrawn, "wk{}(b{}())"));
    }

    /// The gate is asked at the head written in the pattern, not only through the scanned head:
    /// `h` keeps its claims, since its executable equation mentions no `seq` and the closure
    /// does not read the lemma `h(seq(X, Y)) = z`, but `seq` is withdrawn, so the lemma's
    /// `seq(X, Y)` is read up to equations and `h(b)` gets no token. With the gate forced open
    /// at every equation head (`admit_equation_heads`), the lemma's `seq` is read by its root.
    /// The pin shows what that forced gate then asks, not that its answer is right: the switch
    /// overrides the withdrawal, and `seq`'s unit equation relates `seq(a, b)` to `b`. A fixed
    /// root alone does not put `seq(X, Y)` apart from `b`, as it shows that no equation
    /// rewrites it to `b`, not that it denotes another element. Nor does kk:t818-kore-anywhere-
    /// apart, however `seq` is written: the unit equation's right side `S` is a bare variable,
    /// which relates `seq`'s terms to terms of every root (`seq(a, b)` is `b`), so `seq`'s class
    /// of side roots has no bound (`AnywhereRoots::Unbounded`) and `seq` is no production the
    /// row speaks of (`SymbolAttributes::anywhere_production`). The forced pair is unstated: in
    /// every mode `h(b)` gets no token, nothing asked. The contrast is the cause: with the
    /// reassociation alone, every side rooted in `seq`, `seq` stays withdrawn and is such a
    /// production where it writes neither `function{}()` nor `constructor{}()` (not where it
    /// writes `function{}()`, alone or beside `value-production{}()`: the pair is read as
    /// written in the row's scope, a8 2026-12-03), and the forced pair is separated
    /// only under the row's `congruence-apart`: a default run takes and records it and `h(b)`
    /// gets a token, a strict run stops there, and work in no run withholds, leaving `h(b)`
    /// without one. Without the forced gate nothing is asked: the root is open.
    #[test]
    fn a_lemma_that_nests_a_withdrawn_head_reads_it_up_to_equations() {
        use crate::open_point::{CONGRUENCE_APART, OpenPoint, ReadingMode, ReadingScope};
        use crate::term::AnywhereRoots;
        let forced = |definition: &BackendDefinition, mode: Option<ReadingMode>| {
            let scope = mode.map(ReadingScope::enter);
            let normal = crate::confluence::switches::with(
                crate::confluence::switches::Switches {
                    admit_equation_heads: true,
                    ..crate::confluence::switches::Switches::default()
                },
                || normal(definition, "h{}(b{}())"),
            );
            (
                normal,
                scope.as_ref().and_then(ReadingScope::opened),
                scope.as_ref().map(ReadingScope::readings),
            )
        };
        let seq = |definition: &BackendDefinition| {
            let attributes = &definition
                .symbols()
                .get("seq")
                .expect("seq is declared")
                .attributes;
            (attributes.anywhere_roots, attributes.anywhere_production())
        };
        // The reassociation `(S1 ; S2) ; S3 = S1 ; (S2 ; S3)` alone, for the contrast.
        let reassociation = r"axiom{R} \implies{R}(
                \and{R}(
                    \top{R}(),
                    \and{R}(
                        \in{SortS{}, R}(X0:SortS{}, seq{}(S1:SortS{}, S2:SortS{})),
                        \and{R}(\in{SortS{}, R}(X1:SortS{}, S3:SortS{}), \top{R}())
                    )
                ),
                \equals{SortS{}, R}(
                    seq{}(X0:SortS{}, X1:SortS{}),
                    \and{SortS{}}(
                        seq{}(S1:SortS{}, seq{}(S2:SortS{}, S3:SortS{})),
                        \top{SortS{}}()
                    )
                )
            ) [anywhere{}()]";
        for seq_writing in [
            SeqWriting::Marked,
            SeqWriting::Function,
            SeqWriting::Functional,
        ] {
            for unit_law in [true, false] {
                let withdrawn = if unit_law {
                    nested_heads_with(true, false, seq_writing)
                } else {
                    nested_heads_written(false, false, seq_writing, "c{}()", reassociation)
                };
                let case = format!("{seq_writing:?}, unit law {unit_law}");
                let tainted = withdrawn.value_claims().tainted_symbols();
                assert!(
                    tainted.iter().any(|symbol| symbol.as_ref() == "seq"),
                    "{case}: {tainted:?}"
                );
                assert!(
                    !tainted.iter().any(|symbol| symbol.as_ref() == "h"),
                    "{case}: {tainted:?}"
                );
                {
                    let scope = ReadingScope::enter(ReadingMode::Default);
                    assert!(!normal(&withdrawn, "h{}(b{}())"), "{case}");
                    assert_eq!(scope.readings(), Vec::new(), "{case}");
                }
                let production = !unit_law && seq_writing == SeqWriting::Functional;
                if unit_law {
                    assert_eq!(seq(&withdrawn), (AnywhereRoots::Unbounded, false), "{case}");
                } else {
                    assert_eq!(seq(&withdrawn).1, production, "{case}");
                }
                let (default, strict) = if production {
                    (
                        (true, None, Some(vec![CONGRUENCE_APART])),
                        (
                            false,
                            Some(OpenPoint::KORE_ANYWHERE_APART.into()),
                            Some(Vec::new()),
                        ),
                    )
                } else {
                    (
                        (false, None, Some(Vec::new())),
                        (false, None, Some(Vec::new())),
                    )
                };
                assert_eq!(
                    forced(&withdrawn, Some(ReadingMode::Default)),
                    default,
                    "{case}"
                );
                assert_eq!(
                    forced(&withdrawn, Some(ReadingMode::Strict)),
                    strict,
                    "{case}"
                );
                assert_eq!(forced(&withdrawn, None), (false, None, None), "{case}");
            }
        }
    }

    /// kk:t818-kore-anywhere-apart (7)'s symbols are "the anywhere symbol, the sort's
    /// constructors and domain values" (ruling a8). `wk`'s equation reads `seq(X, a)` by its
    /// root (`seq` admitted), so `wk(v)` is a normal form exactly where `seq(X, a)` is apart
    /// from `v`:
    /// - `v` a domain value of `SortS`, `seq` an anywhere production in the row's scope, written
    ///   `functional{}()` and neither `function{}()` nor `constructor{}()`: apart under
    ///   `congruence-apart`, which a default run takes and records, while a strict run stops at
    ///   the row;
    /// - the same `v`, `seq` writing `function{}()`, alone or beside `value-production{}()`
    ///   (the pair, read as written in the row's scope, a8 2026-12-03): a function, no
    ///   production the row speaks of, so unstated, no token in any mode, nothing asked;
    /// - `v` = `other(b)`, an application of a second anywhere production in the row's scope:
    ///   two different equation heads, unstated as well, even both in scope.
    #[test]
    fn an_equation_head_is_apart_from_a_domain_value_only_as_an_anywhere_production() {
        use crate::open_point::{CONGRUENCE_APART, OpenPoint, ReadingMode, ReadingScope};
        use crate::substitution::{Substitution, substitute};
        let sort = Sort::simple("SortS");
        let wk_of = |definition: &BackendDefinition, argument: Term| {
            let template = definition
                .internalize_term(&parse_pattern("wk{}(V:SortS{})").expect("parses"), &[])
                .expect("internalizes");
            let term = substitute(
                &template,
                &Substitution::from([(Variable::new("V", sort), argument)]),
            );
            definition.instance_normal(&term).is_some()
        };
        let in_each_mode = |definition: &BackendDefinition, argument: &Term| {
            [ReadingMode::Default, ReadingMode::Strict].map(|mode| {
                let scope = ReadingScope::enter(mode);
                let normal = wk_of(definition, argument.clone());
                (normal, scope.readings(), scope.opened())
            })
        };
        let value = Term::raw_domain_value(sort, "1");
        let production = nested_heads_with(false, true, SeqWriting::Functional);
        assert_eq!(
            in_each_mode(&production, &value),
            [
                (true, vec![CONGRUENCE_APART], None),
                (
                    false,
                    Vec::new(),
                    Some(OpenPoint::KORE_ANYWHERE_APART.into())
                ),
            ]
        );
        for seq_writing in [SeqWriting::Function, SeqWriting::Marked] {
            let function = nested_heads_with(false, true, seq_writing);
            assert!(
                !function
                    .symbols()
                    .get("seq")
                    .expect("seq is declared")
                    .attributes
                    .anywhere_production(),
                "{seq_writing:?}"
            );
            assert_eq!(
                in_each_mode(&function, &value),
                [(false, Vec::new(), None), (false, Vec::new(), None)],
                "{seq_writing:?}"
            );
        }
        let other = production
            .internalize_term(&parse_pattern("other{}(b{}())").expect("parses"), &[])
            .expect("internalizes");
        assert_eq!(
            in_each_mode(&production, &other),
            [(false, Vec::new(), None), (false, Vec::new(), None)]
        );
    }

    /// kk:t818-kore-anywhere-apart (7)'s bound on the symbols an anywhere equation's sides apply
    /// ("with no assoc, comm, idem, unit or overload attribute", and no function, ruling a8 of
    /// 2026-12-01), read by the domain-value arm of [`separated`] through the one scope test the
    /// load applies (`definition::anywhere_equation_in_apart_scope`, behind
    /// `SymbolAttributes::anywhere_production`). `seq`'s one anywhere equation is `c ; c = R`;
    /// `wk(v)`, `v` a domain value of `SortS`, is a normal form exactly where `seq(X, a)` is
    /// apart from `v`:
    /// - `R = c`: in the row's scope, apart under `congruence-apart` (default takes and records
    ///   it, strict stops at the row);
    /// - `R = u(c, c)`, `u` a symbol written `idem{}()` (no constructor may carry it), or
    ///   `R = g(c)`, `g` written
    ///   `function{}()`: the equation leaves the scope, `seq` is no production the row speaks
    ///   of, and the pair is unstated, no token in any mode, nothing asked.
    ///
    /// Each case differs from the first only in `R` and the side symbol it applies, and `seq`
    /// stays admitted in each, so the cause of the unstated pair is the bound.
    #[test]
    fn the_domain_value_arm_reads_the_side_symbol_bound_of_the_anywhere_scope() {
        use crate::open_point::{CONGRUENCE_APART, OpenPoint, ReadingMode, ReadingScope};
        use crate::substitution::{Substitution, substitute};
        let sort = Sort::simple("SortS");
        let in_each_mode = |definition: &BackendDefinition| {
            let template = definition
                .internalize_term(&parse_pattern("wk{}(V:SortS{})").expect("parses"), &[])
                .expect("internalizes");
            let term = substitute(
                &template,
                &Substitution::from([(
                    Variable::new("V", sort),
                    Term::raw_domain_value(sort, "1"),
                )]),
            );
            [ReadingMode::Default, ReadingMode::Strict].map(|mode| {
                let scope = ReadingScope::enter(mode);
                let normal = definition.instance_normal(&term).is_some();
                (normal, scope.readings(), scope.opened())
            })
        };
        let seq_is_production = |definition: &BackendDefinition| {
            definition
                .symbols()
                .get("seq")
                .expect("seq is declared")
                .attributes
                .anywhere_production()
        };
        let in_scope = nested_heads_written(false, true, SeqWriting::Functional, "c{}()", "");
        assert!(in_scope.value_claims().tainted_symbols().is_empty());
        assert!(seq_is_production(&in_scope));
        assert_eq!(
            in_each_mode(&in_scope),
            [
                (true, vec![CONGRUENCE_APART], None),
                (
                    false,
                    Vec::new(),
                    Some(OpenPoint::KORE_ANYWHERE_APART.into())
                ),
            ]
        );
        for (right, side) in [
            (
                "u{}(c{}(), c{}())",
                "symbol u{}(SortS{}, SortS{}) : SortS{} [functional{}(), idem{}()]",
            ),
            (
                "g{}(c{}())",
                "symbol g{}(SortS{}) : SortS{} [function{}(), functional{}()]",
            ),
        ] {
            let bounded = nested_heads_written(false, true, SeqWriting::Functional, right, side);
            assert!(
                bounded.value_claims().tainted_symbols().is_empty(),
                "{right}"
            );
            assert!(!seq_is_production(&bounded), "{right}");
            assert_eq!(
                in_each_mode(&bounded),
                [(false, Vec::new(), None), (false, Vec::new(), None)],
                "{right}"
            );
        }
    }
}
