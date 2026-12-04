//! ```toml algorithm
//! id = "backend.unification.syntactic"
//! name = "syntactic first-order unification with eager substitution composition"
//! sites = ["unify_term_pairs", "Unifier::run", "Unifier::unify_one", "Unifier::classify", "Unifier::bind"]
//! variable = "n = pairs popped, including decompositions; s = largest substitution binding count; t = largest intermediate term size, not only the written inputs"
//! counters = ["UnificationProblems"]
//! span = "per problem"
//! consumes = [{ type = "k_rust_backend::instance_normal::token::InstanceNormal", role = "instance-normal evidence" }]
//! produces = [{ type = "k_rust_backend::unification::UnificationResult", role = "unification result" }]
//!
//! [[cost]]
//! mode = "symbolic KORE terms"
//! bound = "n pair pops, each substituting both sides with backend.substitution.apply before comparison/decomposition; each new binding composes the current substitution, up to s substitutions, and checks occurrence/rigidity. Residual equations and unsupported pairs are substituted once more on output. Add structural/sort comparisons and backend.normality.scan for the equation-head applications Unifier::classify asks about; unlike SubjectNormalForms, the unifier has no per-problem normality memo spanning its separate scan calls."
//! ```
//!
//! Syntactic first-order unification (Robinson / Martelli-Montanari work queue with eager
//! composition) for symbolic KORE terms: each pop re-substitutes both sides and each bind
//! composes the whole substitution, with the callee costs and normality scans on the card; a
//! variable cycle through free constructors only is bottom, and any other cycle (one through a
//! function or an injection) stays an equation; `Counter::UnificationProblems`.
//!
//! Collection and hook-specific theories remain separate because they may produce more than one
//! solution; the one collection case decided here is two lists of known length, which have at
//! most one (`known_length_lists`). This procedure handles the common syntactic theory, saturates bindings in both
//! orientations, and retains irreducible functional equations as predicates.
//!
//! Both sides of an equation are read as the values they denote (`term::head::classify_value`,
//! with the instance-normal scan as the evidence for an equation-head root). An equal-name
//! application pair is decomposed into its argument pairs only when equal applications of the
//! symbol have equal arguments on every instance: two fixed roots of one symbol (a free
//! constructor, by no-confusion, which rests on no count of its values, or an equation head
//! whose two applications are both instance-normal). A binding `X := t` whose `X` occurs again
//! in the problem reads the occurrences as one element, which at a constructor no written
//! sentence states one value of is kk:t400-ctor-functional's `one-value`, asked there
//! (`Unifier::bind`); a binding whose `X` occurs nowhere else asks nothing. A symbol declared
//! `injective{}()` is decomposed only where kk:t493's default `injectivity-unless-equated`
//! states its injectivity, at a symbol of the row's scope that heads the left side of no
//! equation of the theory, and one side is defined (`injective_decomposition`); at a function
//! written without `anywhere{}()` the row does not reach the attribute and krust reads nothing
//! from it, and at a symbol some equation heads the attribute states nothing beyond the
//! equations. An equation head's equations
//! may identify applications with different arguments (`wrap(s(z)) = wrap(z)` makes
//! `wrap(s(X)) = wrap(z)` true for `X = z`), so decomposing such a pair could turn a
//! satisfiable equation into a false clash; it stays a residual equation instead. The
//! conservative test also keeps an overload-greater `f(X) = f(Y)` as an equation rather than
//! `X = Y`, which costs completeness, not soundness. Only two fixed roots that differ, neither of
//! them an equation head's, clash (a [`HeadClash`]).

use std::collections::VecDeque;

use k_rust_kore::measure::{self, Algorithm, Counter};

use crate::{
    condition::MatchSolution,
    definition::BackendDefinition,
    matching::{InjectionEquality, match_injection_equality},
    rule::Predicate,
    substitution::{Substitution, compose, substitute},
    term::{
        Term, TermKind, Variable,
        head::{
            Apart, ConstructorGround, FixedRoot, Head, HeadClash, NoEvidence, Open, ReleasedRoots,
            RigidCycle, RootComparison, SameApplication, Scanned, classify_value, compare_roots,
            rigid_occurrence,
        },
    },
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Unification {
    pub substitution: Substitution,
    /// The equations the unifier kept because their roots decide nothing, with `substitution` applied.
    /// They hold exactly where the input pairs do, together with the bindings of `substitution`; a
    /// caller that drops a binding of an element variable to a term states that term's definedness.
    pub constraints: Vec<Predicate>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UnificationResult {
    Unified(Unification),
    Bottom(UnificationFailure),
    Unsupported {
        substitution: Substitution,
        /// The equations the unifier kept because their roots decide nothing, with `substitution` applied.
        /// They hold exactly where the input pairs do, together with the bindings of `substitution`; a
        /// caller that drops a binding of an element variable to a term states that term's definedness.
        constraints: Vec<Predicate>,
        remainder: Vec<(Term, Term)>,
    },
}

/// Unification of a match, keeping its conditions under the resulting bindings.
pub(crate) enum MatchUnification {
    Unified(MatchSolution),
    Bottom(UnificationFailure),
    Unsupported {
        solution: MatchSolution,
        remainder: Vec<(Term, Term)>,
    },
}

/// Unify `pairs` from `initial`. Its conditions and the equations the unifier keeps leave
/// under the unifier's final substitution, including bindings found after an equation was kept.
pub(crate) fn unify_from(
    definition: &BackendDefinition,
    initial: MatchSolution,
    pairs: impl IntoIterator<Item = (Term, Term)>,
) -> MatchUnification {
    let (substitution, conditions) = initial.into_parts();
    match unify_term_pairs(definition, substitution, pairs) {
        UnificationResult::Unified(unified) => {
            let mut solution = MatchSolution::from_parts(unified.substitution, conditions);
            solution.conjoin(unified.constraints);
            MatchUnification::Unified(solution)
        }
        UnificationResult::Bottom(failure) => MatchUnification::Bottom(failure),
        UnificationResult::Unsupported {
            substitution,
            constraints,
            remainder,
        } => {
            let mut solution = MatchSolution::from_parts(substitution, conditions);
            solution.conjoin(constraints);
            MatchUnification::Unsupported {
                solution,
                remainder,
            }
        }
    }
}

/// Why two terms have no common instance.
///
/// A clash of roots carries a [`HeadClash`], and a variable that would be bound to a term built
/// around itself a [`RigidCycle`]. The backend builds both only from roots that are the roots of
/// every value their terms denote, so neither can be stated about a bare variable and term:
///
/// ```compile_fail
/// use k_rust_backend::{term::{Term, Variable}, unification::UnificationFailure};
/// fn refute(x: Variable, t: Term) -> UnificationFailure {
///     UnificationFailure::VariableRecursion(x, t)
/// }
/// ```
///
/// ```
/// use k_rust_backend::{term::{Term, Variable}, unification::UnificationFailure};
/// fn refute(x: Variable, t: Term) -> UnificationFailure {
///     UnificationFailure::DifferentValues(t.clone(), t)
/// }
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UnificationFailure {
    DifferentSorts(Term, Term),
    DifferentValues(Term, Term),
    /// Two roots that no one value has.
    DifferentSymbols(HeadClash),
    /// A variable that would be bound to a term built around it by free constructors and
    /// injections.
    VariableRecursion(RigidCycle),
    /// Two applications of one symbol with equal sort arguments and different numbers of
    /// arguments: an ill-formed pair.
    ArgumentLengthsDiffer(Term, Term),
}

/// Unify all `pairs` under an existing partial substitution.
///
/// Bindings are symmetric: variables from either side may be solved. An equal-name application
/// pair is replaced by its argument pairs when its head is a free constructor (one no equation
/// heads: kk:t396 constructors-unless-equated, kk:t400 one-value) or an equation head whose two applications are
/// normal on every instance (derived from the definition's equations), or a symbol whose one way
/// rests on `injective{}()` under kk:t493's default `injectivity-unless-equated` with one side
/// defined (`injective_decomposition`). Every other application of a symbol declared
/// `injective` keeps its equation: at a function written without `anywhere` the row does not
/// reach the attribute, and at a symbol some equation heads the attribute states nothing beyond
/// the equations. Sort injections are also decomposed (injection injectivity,
/// `docs/compatibility.md`). Only distinct free-constructor, domain-value
/// and injection roots clash; other equations are retained as constraints. Two lists of one
/// definition each written as its elements alone are sequences of known length, unified element
/// by element where their lengths agree and bottom where they differ (`known_length_lists`,
/// reading nothing). Other collections are returned as unsupported so their dedicated
/// multi-solution solvers can run.
///
/// A refutation that rests on a free constructor's no confusion that only `constructor{}()`
/// states, no written sentence (`head::ConstructorGround::AttributeOnly`: a clash at that
/// ground, or any refutation once such a constructor was decomposed), holds only under
/// kk:t396-ctor-attribute-alone's `constructors-unless-equated`. The unifier asks that reading
/// once, when the problem is otherwise solved and no refutation that reads nothing was found
/// (`open_point::rests_on_constructors_unless_equated`): a default-mode run records it and the
/// problem is bottom, a strict run stops there, and work no run answers with withholds the
/// problem, returned unsolved (`Unsupported`, with no step taken past the first decomposition
/// at that ground). A clash a written sentence states, or one at `kseq` and `dotk`, asks
/// nothing. A problem solved, or left partly unsolved, past a decomposition at that ground
/// rests on the constructor's injectivity, so the reading is asked there too (ruling a8): read,
/// the result stands; not read, the problem is withheld the same way.
pub fn unify_term_pairs(
    definition: &BackendDefinition,
    initial: Substitution,
    pairs: impl IntoIterator<Item = (Term, Term)>,
) -> UnificationResult {
    let _span = measure::algorithm_span(Algorithm::BackendUnificationSyntactic);
    let mut unifier = Unifier {
        definition,
        substitution: initial,
        pending: pairs.into_iter().collect(),
        equations: Vec::new(),
        unsupported: Vec::new(),
        before_attribute_decomposition: None,
        decomposed: None,
        attribute_clash: None,
        default_silent: false,
    };
    measure::bump(Counter::UnificationProblems);
    if let Err(failure) = unifier.run() {
        return UnificationResult::Bottom(failure);
    }
    // A solution reached past a decomposition at the attribute alone rests on that injectivity
    // too: without it, `f(s̄) = f(t̄)` may hold where `s̄ = t̄` does not, so the solution would
    // not be the problem's. The same reading is asked there (ruling a8). Where a step rests on
    // a no confusion the default states nothing of, it is asked too, and the problem withheld
    // whatever the answer (`ConstructorGround::separates`): over-withholding, in a problem that
    // also holds an attribute-only clash, never a step without the reading. A decomposition
    // whose injectivity no reading states (`ConstructorGround::Unstated`: a member of an
    // overload family without a written sentence of it) withholds the problem asking nothing.
    if unifier.default_silent
        || unifier.attribute_clash.is_some()
        || unifier.before_attribute_decomposition.is_some()
    {
        let read = if unifier.decomposed == Some(ConstructorGround::Unstated) {
            false
        } else if unifier.default_silent {
            ConstructorGround::separates(Some(ConstructorGround::DefaultStatesNothing))
        } else {
            crate::open_point::rests_on_constructors_unless_equated()
        };
        if read {
            if let Some(clash) = unifier.attribute_clash.take() {
                return UnificationResult::Bottom(clash);
            }
            unifier.before_attribute_decomposition = None;
        }
        // Withheld: the problem as it stood before the first decomposition that rests on the
        // attribute alone, every step up to it an equivalence in every reading. Without such a
        // decomposition the state reached is that, the withheld pair among `unsupported`.
        if let Some(before) = unifier.before_attribute_decomposition.take() {
            unifier.substitution = before.substitution;
            unifier.equations = before.equations;
            unifier.unsupported = before.unsupported;
        }
    }
    // A residual equation recorded before a later binding mentions the bound variable; under the
    // final substitution it states the same equation on the unifier's solutions.
    let constraints = unifier
        .equations
        .into_iter()
        .map(|(left, right)| {
            Predicate::Equals(
                substitute(&left, &unifier.substitution),
                substitute(&right, &unifier.substitution),
            )
        })
        .collect();
    if unifier.unsupported.is_empty() {
        UnificationResult::Unified(Unification {
            substitution: unifier.substitution,
            constraints,
        })
    } else {
        UnificationResult::Unsupported {
            substitution: unifier.substitution.clone(),
            constraints,
            remainder: unifier
                .unsupported
                .into_iter()
                .map(|(left, right)| {
                    (
                        substitute(&left, &unifier.substitution),
                        substitute(&right, &unifier.substitution),
                    )
                })
                .collect(),
        }
    }
}

struct Unifier<'a> {
    definition: &'a BackendDefinition,
    substitution: Substitution,
    pending: VecDeque<(Term, Term)>,
    /// The equations whose roots decide nothing, as `(left, right)`. Only equations are kept, so
    /// the one substitution they undergo is the one of their two sides.
    equations: Vec<(Term, Term)>,
    unsupported: Vec<(Term, Term)>,
    /// The problem as it stood when the unifier first decomposed two applications of a free
    /// constructor whose injectivity rests on a reading of kk:t396
    /// (`ConstructorGround::decomposes_short_of_every_reading`), the decomposed pair and the
    /// pairs still pending among its `unsupported`; `None` before. Every later step rests on
    /// that injectivity, so a withheld refutation returns the problem from here.
    before_attribute_decomposition: Option<Withheld>,
    /// The weakest ground of the decompositions made ([`Self::note_decomposition`]).
    decomposed: Option<ConstructorGround>,
    /// The first refutation that rests on `constructor{}()`'s no confusion alone
    /// ([`Unifier::refute`]), its pair kept among `unsupported`. The unifier goes on past it, so
    /// that a refutation that reads nothing wins; it holds only under kk:t396's
    /// `constructors-unless-equated`, asked when the problem is otherwise solved
    /// ([`unify_term_pairs`]).
    attribute_clash: Option<UnificationFailure>,
    /// Some refutation or decomposition rests on a no confusion the default
    /// `constructors-unless-equated` states nothing of
    /// (`ConstructorGround::DefaultStatesNothing`): neither is taken in any scope, so the
    /// problem is withheld from the first decomposition short of every reading, after asking
    /// kk:t396 ([`unify_term_pairs`]).
    default_silent: bool,
}

/// The state a withheld problem is returned in ([`Unifier::before_attribute_decomposition`]).
struct Withheld {
    substitution: Substitution,
    equations: Vec<(Term, Term)>,
    unsupported: Vec<(Term, Term)>,
}

impl Unifier<'_> {
    fn run(&mut self) -> Result<(), UnificationFailure> {
        // Binds strictly reduce the free variables of the pending multiset and decompositions
        // strictly reduce its size, so the loop terminates; a popped pair is re-substituted first;
        // opaque equations are deferred to `constraints`, AC pairs to `unsupported`.
        // Invariant: `substitution` is idempotent and unifies every pair popped so far.
        while let Some((left, right)) = self.pending.pop_front() {
            let left = substitute(&left, &self.substitution);
            let right = substitute(&right, &self.substitution);
            // Past a decomposition at the attribute alone every refutation rests on it, so the
            // pair is kept for `refute` to withhold.
            let pair = self
                .before_attribute_decomposition
                .is_some()
                .then(|| (left.clone(), right.clone()));
            if let Err(failure) = self.unify_one(left, right) {
                match pair {
                    Some(pair) => self.refute(failure, None, pair)?,
                    None => return Err(failure),
                }
            }
        }
        Ok(())
    }

    /// A refutation of `pair` whose leaf rests on the free constructors' no confusion at
    /// `leaf` (`None` where it does not): refuted at once unless it, or a decomposition made
    /// before it, rests on a reading of kk:t396: one on `constructor{}()` alone
    /// (`ConstructorGround::AttributeOnly`) is kept as [`Self::attribute_clash`], one the
    /// default states nothing of (`ConstructorGround::DefaultStatesNothing`) marks
    /// [`Self::default_silent`], and either's pair is kept among `unsupported`.
    fn refute(
        &mut self,
        failure: UnificationFailure,
        leaf: Option<ConstructorGround>,
        pair: (Term, Term),
    ) -> Result<(), UnificationFailure> {
        match leaf.max(self.decomposed) {
            None | Some(ConstructorGround::WrittenAxiom | ConstructorGround::ReadingFree) => {
                return Err(failure);
            }
            Some(ConstructorGround::AttributeOnly) => {
                self.attribute_clash.get_or_insert(failure);
            }
            Some(ConstructorGround::DefaultStatesNothing) => self.default_silent = true,
            // No reading of kk:t396 reaches the pair, or only kk:t818's row does, which the
            // unifier does not ask: the pair is kept unsolved, which holds in every reading. A
            // clash with a member root of a ruled overload family asked kk:t407's row before it
            // was grounded (`unify_one`, whose leaf is then `None`); were one grounded here, it
            // would be kept the same way.
            Some(
                ConstructorGround::AnywhereCongruence
                | ConstructorGround::Unstated
                | ConstructorGround::OverloadMember { .. },
            ) => {}
        }
        self.unsupported.push(pair);
        Ok(())
    }

    /// Note a decomposition of `left = right`, two applications of one symbol: one at a free
    /// constructor whose injectivity rests on a reading of kk:t396 lowers
    /// [`Self::decomposed`], and the first such keeps the problem as it stands
    /// ([`Self::before_attribute_decomposition`]).
    fn note_decomposition(&mut self, left: &Term, right: &Term) {
        let TermKind::Application {
            symbol, arguments, ..
        } = left.kind()
        else {
            return;
        };
        if !ConstructorGround::decomposes_short_of_every_reading(symbol, arguments) {
            return;
        }
        let ground = ConstructorGround::of_decomposition(symbol);
        self.decomposed = self.decomposed.max(Some(ground));
        if ground == ConstructorGround::DefaultStatesNothing {
            self.default_silent = true;
        }
        if self.before_attribute_decomposition.is_some() {
            return;
        }
        let mut unsupported = self.unsupported.clone();
        unsupported.push((left.clone(), right.clone()));
        unsupported.extend(self.pending.iter().cloned());
        self.before_attribute_decomposition = Some(Withheld {
            substitution: self.substitution.clone(),
            equations: self.equations.clone(),
            unsupported,
        });
    }

    fn unify_one(&mut self, left: Term, right: Term) -> Result<(), UnificationFailure> {
        if left == right {
            return Ok(());
        }
        if left.sort() != right.sort() {
            return Err(UnificationFailure::DifferentSorts(left, right));
        }
        if let TermKind::And(first, second) = left.kind() {
            self.pending.push_back((first.clone(), right.clone()));
            self.pending.push_back((second.clone(), right));
            return Ok(());
        }
        if let TermKind::And(first, second) = right.kind() {
            self.pending.push_back((left.clone(), first.clone()));
            self.pending.push_back((left, second.clone()));
            return Ok(());
        }
        if let (TermKind::Variable(left_variable), TermKind::Variable(right_variable)) =
            (left.kind(), right.kind())
        {
            let (variable, term) = if left_variable <= right_variable {
                (left_variable.clone(), right)
            } else {
                (right_variable.clone(), left)
            };
            return self.bind(variable, term);
        }
        if let TermKind::Variable(variable) = left.kind() {
            return self.bind(variable.clone(), right);
        }
        if let TermKind::Variable(variable) = right.kind() {
            return self.bind(variable.clone(), left);
        }
        // kk:t764-array-sort's pair, `arr(.List, 2, 0)` and `arr(ListItem(0), 2, 0)`: apart only
        // under `representations`, which the decided `rest` is not, so the decomposition would
        // refute it on a reading. The equation is kept, as at two values apart only by a reading,
        // and the predicate layer that decides it reads the point there
        // (`head::ReadingPair::ArrayRepresentations`).
        if crate::term::array_pair(&left, &right) {
            self.equations.push((left, right));
            return Ok(());
        }

        match (left.kind(), right.kind()) {
            (
                TermKind::DomainValue {
                    sort: left_sort,
                    value: left_value,
                },
                TermKind::DomainValue {
                    sort: right_sort,
                    value: right_value,
                },
            ) => {
                if left_sort == right_sort && left_value == right_value {
                    Ok(())
                } else if left_sort == right_sort
                    && crate::term::head::ReadingPair::of_domain_values(&left, &right).is_some()
                {
                    // Two values of different texts whose separation rests on a reading
                    // (`head::ReadingPair`): hookless literals share no element only under
                    // sentence (a) of kk:t440-hookless-token-dv, the two zero tokens of a Float
                    // format are two zeros only under `written-sign`, and a pair with an
                    // above-range side is two values only under krust's pick
                    // `overflow-to-infinity`, and never where the pick reads it as one infinity.
                    // The equation is kept, and the predicate
                    // layer that decides it reads the point there (`definedness::terms_apart`).
                    self.equations.push((left, right));
                    Ok(())
                } else {
                    Err(UnificationFailure::DifferentValues(left, right))
                }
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
            ) if left_target == right_target
                && (self
                    .definition
                    .is_cell_collection_of(right_source, left_source)
                    || self
                        .definition
                        .is_cell_collection_of(left_source, right_source)) =>
            {
                // A cell below its collection (registry row `cell-below-its-collection`, decided
                // `one-cell-collection`): the operand at the instance sort is the one-instance
                // collection; where that collection is not built (a Map instance whose key no
                // constructor shows) the equation is kept, not refuted.
                let lifted = if self
                    .definition
                    .is_cell_collection_of(right_source, left_source)
                {
                    self.definition
                        .one_instance_collection(right_source, left_term)
                        .map(|lifted| (lifted, right_term.clone()))
                } else {
                    self.definition
                        .one_instance_collection(left_source, right_term)
                        .map(|lifted| (left_term.clone(), lifted))
                };
                match lifted {
                    Some(pair) => self.pending.push_back(pair),
                    None => self.equations.push((left, right)),
                }
                Ok(())
            }
            (TermKind::Injection { .. }, TermKind::Injection { .. }) => {
                match match_injection_equality(Some(self.definition.sort_graph()), &left, &right) {
                    Some(InjectionEquality::Direct(left, right))
                    | Some(InjectionEquality::Split(left, right)) => {
                        self.pending.push_back((left, right));
                        Ok(())
                    }
                    Some(InjectionEquality::Distinct) | None => {
                        Err(UnificationFailure::DifferentSorts(left, right))
                    }
                    Some(InjectionEquality::Unknown | InjectionEquality::Withheld) => {
                        self.equations.push((left, right));
                        Ok(())
                    }
                }
            }
            // Two lists of one definition, each its elements alone (no middle): sequences of
            // known length ([`known_length_lists`]).
            (
                TermKind::List {
                    definition: left_definition,
                    heads: left_heads,
                    rest: None,
                },
                TermKind::List {
                    definition: right_definition,
                    heads: right_heads,
                    rest: None,
                },
            ) if left_definition == right_definition => {
                match known_length_lists(left_heads, right_heads) {
                    Some(elements) => {
                        self.pending.extend(elements);
                        Ok(())
                    }
                    None => Err(UnificationFailure::DifferentValues(left, right)),
                }
            }
            // Two range map writings (`.RangeMap`, `R r|-> V`, their concatenation) are equal
            // exactly where they denote one map, which another order or split may
            // (`builtin::same_range_map`): solved where they do, refuted where they denote
            // different maps. Neither shown, the pair is left to the caller as one the unifier
            // does not solve: kept as an equation, a solver reading the writing's symbols
            // uninterpreted would find models where two writings of one map differ.
            _ if crate::builtin::range_map_writing(&left)
                && crate::builtin::range_map_writing(&right) =>
            {
                match crate::builtin::same_range_map(
                    &left,
                    &right,
                    Some(self.definition.sort_graph()),
                ) {
                    Some(true) => Ok(()),
                    Some(false) => Err(UnificationFailure::DifferentValues(left, right)),
                    None => {
                        self.unsupported.push((left, right));
                        Ok(())
                    }
                }
            }
            _ => {
                let same_symbol = one_symbol(&left, &right).is_some();
                let (left_head, right_head) = self.classify(&left, &right, same_symbol);
                match unification_root_policy(left_head, right_head) {
                    // Two applications of one overloaded production have equal arguments only
                    // by its injectivity at uncovered arguments (kk:t407-overload-uncovered):
                    // where the family's reading does not separate, the pair stays an equation.
                    UnifierStep::Decompose(Decomposition::SameApplication(_))
                        if !crate::open_point::separates_overloaded(&left, &right) =>
                    {
                        self.equations.push((left, right));
                        Ok(())
                    }
                    UnifierStep::Decompose(decomposition) => {
                        self.note_decomposition(&left, &right);
                        self.decompose(decomposition);
                        Ok(())
                    }
                    UnifierStep::ArgumentLengthsDiffer => {
                        Err(UnificationFailure::ArgumentLengthsDiffer(left, right))
                    }
                    // Two fixed roots one of which is an overloaded production: their clash is
                    // `overload-equal`'s distinctness at uncovered arguments
                    // (kk:t407-overload-uncovered), and where the family's reading does not
                    // separate them the pair stays an equation.
                    UnifierStep::Refute(..)
                        if !crate::open_point::separates_overloaded(&left, &right) =>
                    {
                        self.equations.push((left, right));
                        Ok(())
                    }
                    // The clash's route, the matcher's chooser (`head::Apart`): two constructors
                    // a written sentence states apart, or `kseq` and `dotk`, are refuted reading
                    // nothing; a clash only `constructor{}()` separates rests on kk:t396's
                    // `constructors-unless-equated` (`Self::refute`). A pair an overload row
                    // separated above rests on that row alone.
                    UnifierStep::Refute(witness, ground) => {
                        let leaf = ground.filter(|_| {
                            crate::open_point::ruled_overload_family(&[&left, &right]).is_none()
                        });
                        let pair = (left.clone(), right.clone());
                        self.refute(
                            UnificationFailure::DifferentSymbols(HeadClash::new(
                                witness, left, right,
                            )),
                            leaf,
                            pair,
                        )
                    }
                    UnifierStep::Unsupported => {
                        self.unsupported.push((left, right));
                        Ok(())
                    }
                    UnifierStep::Keep => {
                        if let Some(same) = injective_decomposition(&left, &right) {
                            self.decompose(Decomposition::SameApplication(same));
                        } else {
                            self.equations.push((left, right));
                        }
                        Ok(())
                    }
                }
            }
        }
    }

    /// Classify both sides as the values they denote, with the instance-normal scan as the
    /// oracle for an equation-head root (`Scanned`). The scan runs equation matchers, so it is
    /// asked only where its answer changes the step: for two applications of one symbol with
    /// equal sort arguments (`one_symbol`), which decompose when both roots are fixed, and for
    /// the right one only when the left one is fixed. Every other equation-head root keeps its
    /// equation whether it is fixed or not, since the unifier refutes no equation-head root
    /// (open question Q4 of the classifier's design), so it is classified without evidence.
    fn classify<'t>(
        &self,
        left: &'t Term,
        right: &'t Term,
        one_symbol: bool,
    ) -> (Head<'t>, Head<'t>) {
        if !one_symbol {
            return (
                classify_value(left, &mut NoEvidence),
                classify_value(right, &mut NoEvidence),
            );
        }
        let mut scanned = Scanned(self.definition);
        let left_head = classify_value(left, &mut scanned);
        let right_head = match left_head {
            Head::Fixed(_) => classify_value(right, &mut scanned),
            Head::Open(_) | Head::Residual => classify_value(right, &mut NoEvidence),
        };
        (left_head, right_head)
    }

    /// Replace an equation between two applications of one symbol by the equations between their
    /// arguments, in argument order: the one place the unifier decomposes an application pair.
    fn decompose(&mut self, decomposition: Decomposition<'_>) {
        match decomposition {
            Decomposition::SameApplication(same) => self.pending.extend(
                same.pairs()
                    .map(|(left, right)| (left.clone(), right.clone())),
            ),
        }
    }

    /// Whether `variable` occurs in the problem beyond the pair being bound: in a pending pair,
    /// a kept equation or collection pair, or the range of a binding already made.
    fn occurs_elsewhere(&self, variable: &Variable) -> bool {
        let mentions = |term: &Term| term.attributes().variables.contains(variable);
        self.pending
            .iter()
            .chain(&self.equations)
            .chain(&self.unsupported)
            .any(|(left, right)| mentions(left) || mentions(right))
            || self.substitution.values().any(mentions)
    }

    fn bind(&mut self, variable: Variable, term: Term) -> Result<(), UnificationFailure> {
        let term = substitute(&term, &self.substitution);
        if term.attributes().variables.contains(&variable) {
            // A free constructor builds a value strictly larger than each of its arguments, so
            // no finite value equals one built around itself through such roots only. Below any
            // other root (a function, an equation head, a collection) the occurrence may vanish
            // when that root is evaluated (`X = incPos(X -Int 1)` holds for every `X`), so the
            // equation is kept for evaluation to decide: it is neither a binding nor a
            // contradiction. A cycle through an injection is kept so too, withheld pending KRS's
            // entry on it (`rigid_occurrence`). Every rigid cycle refutes only where the step
            // reads the finiteness it rests on (`RigidCycle::refutes`): `k-sequence-freeness`
            // through `kseq` alone, `constructor-terms-finite` through any other free constructor
            // (beside `k-sequence-freeness` where the path also passes a `kseq`), with the no
            // junk and the overload members' no confusion it needs; otherwise the equation is
            // kept so.
            if let Some(cycle) = rigid_occurrence(&variable, &term)
                && cycle.refutes(Some(self.definition))
            {
                return Err(UnificationFailure::VariableRecursion(cycle));
            }
            self.equations.push((Term::variable(variable), term));
            return Ok(());
        }
        // A binding `X := t` that `X` meets nowhere else in the problem carries each element `t`
        // denotes through on its own, and the problem's answer is the same under both readings
        // of the count of `t`'s values: it asks nothing (ruling a8, which sites ask t400).
        // Where `X` occurs again (another pending pair, a kept equation or collection pair, or
        // a binding already made), substituting `t` there states that every occurrence is the
        // same element, an identity which a term holding a constructor no written sentence
        // states one value of has only under kk:t400-ctor-functional's `one-value`
        // (`Term::constructor_resting_on_one_value`): asked there; not read, the equation is
        // kept, which holds in every reading.
        if self.occurs_elsewhere(&variable)
            && term
                .constructor_resting_on_one_value()
                .is_some_and(|symbol| !symbol.attributes.constructor_one_value_read())
        {
            self.equations.push((Term::variable(variable), term));
            return Ok(());
        }
        let binding = Substitution::from([(variable, term)]);
        self.substitution = compose(&binding, &self.substitution);
        Ok(())
    }
}

/// The argument slices of two applications of one symbol name with equal sort arguments, or
/// `None`.
fn one_symbol<'t>(left: &'t Term, right: &'t Term) -> Option<(&'t [Term], &'t [Term])> {
    match (left.kind(), right.kind()) {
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
        ) if left_symbol.name == right_symbol.name && left_sorts == right_sorts => {
            Some((left_arguments, right_arguments))
        }
        _ => None,
    }
}

/// The element pairs of `ListItem(a1) ... ListItem(an) = ListItem(b1) ... ListItem(bm)`, two
/// lists of one definition each written as its elements alone, with no middle: `Some` of the
/// pairs `(ai, bi)` in order where `n = m`, and `None` where the lengths differ.
///
/// It rests on the List hook's own structure and reads nothing: a list is a finite sequence,
/// concatenation is associative with the unit `.List` the sequence of length 0, and
/// `ListItem(a)` is the sequence of length 1 holding `a`. So a list written as `n` elements and
/// no other part denotes the sequence of length `n` of the values its elements denote, and two
/// sequences are equal exactly when they have one length and are equal at each position. With
/// equal lengths the equation is the conjunction of the `n` element equations (each of which the
/// unifier then solves, refutes or keeps on its own), and with different lengths no valuation
/// makes the two equal, so the equation is bottom. The elements are read as the values they
/// denote, as the unifier reads a free constructor's arguments. A list with a middle (a variable
/// of the list sort, a function application, a raw concatenation of opaque parts) has no known
/// length and is not decided here.
fn known_length_lists(
    left: &crate::term::Items<Term>,
    right: &crate::term::Items<Term>,
) -> Option<Vec<(Term, Term)>> {
    (left.len() == right.len()).then(|| left.iter().cloned().zip(right.iter().cloned()).collect())
}

/// What the roots of the two sides of an equation decide in unification
/// ([`unification_root_policy`]).
#[derive(Clone, Copy, Debug)]
enum UnifierStep<'t> {
    /// Replace the equation by the equations between the arguments.
    Decompose(Decomposition<'t>),
    /// Two applications of one symbol with different numbers of arguments.
    ArgumentLengthsDiffer,
    /// The roots differ: no value has both. The ground of the free constructors' no confusion
    /// the separation rests on, where it does ([`Apart::constructor_ground`]).
    Refute(ReleasedRoots, Option<ConstructorGround>),
    /// A collection, left to the collection solvers.
    Unsupported,
    /// The roots decide nothing: the equation is kept as a constraint.
    Keep,
}

/// The argument pairs of `left = right` where both are applications of one symbol whose one way
/// rests on `injective{}()` alone (`SymbolAttributes::one_way_rests_on_injective_attribute`,
/// kk:t493's default `injectivity-unless-equated`, where no equation of the theory has the
/// symbol's application as its left side) and one side denotes an element on every valuation.
///
/// The attribute states `f(x̄) ∧ f(ȳ) → f(x̄ ∧ ȳ)`. Where `f(s̄)` denotes an element `e`,
/// `f(s̄) = f(t̄)` puts `e` in both, so in `f(s̄ ∧ t̄)`, which is empty unless every `si` and `ti`
/// share an element: the equation gives `s̄ = t̄`, read as the unifier reads every argument
/// pair, as the values the terms denote; and `s̄ = t̄` gives it back. Without a defined side
/// both applications may be empty at different arguments, so the equation is kept. The
/// definedness is asked as [`crate::term::with_one_side_defined`] asks it (kk:t397's reading
/// where it rests on `functional{}()` alone), and then the injectivity reading
/// (`open_point::rests_on_injectivity_unless_equated`): a default-mode run records both, a
/// strict run stops at the first it needs, and work that must hold in every reading keeps the
/// equation.
fn injective_decomposition<'t>(left: &'t Term, right: &'t Term) -> Option<SameApplication<'t>> {
    let same = SameApplication::of_injective_attribute(left, right)?;
    crate::term::with_one_side_defined(left, right, || Some(same))
        .filter(|_| crate::open_point::rests_on_injectivity_unless_equated())
}

/// Why an equation between two applications of one symbol may be replaced by the equations
/// between their arguments ([`Unifier::decompose`]).
#[derive(Clone, Copy, Debug)]
enum Decomposition<'t> {
    /// Two fixed roots of one free symbol (`compare_roots`): the values are equal exactly when
    /// the arguments are.
    SameApplication(SameApplication<'t>),
}

/// The unifier's root policy: what the roots of two terms, each classified as the value it
/// denotes, decide. Pure.
///
/// Two fixed roots that differ refute the equation, unless one of them is an equation head's
/// (open question Q4: an instance-normal equation head against another root stays an
/// equation). Two fixed roots of one symbol decompose; with different numbers of arguments they
/// are an ill-formed pair. A free constructor's applications are equal exactly when their
/// arguments are by the constructor readings krust takes (kk:t396 constructors-unless-equated,
/// kk:t400 one-value); an instance-normal equation head's by its normal forms. A function
/// application, declared `injective{}()` or not, is no fixed root, so it keeps its equation
/// (krust reads no injectivity from the attribute, kk:t493). A collection is left to the
/// collection solvers, and every other pair, among them a macro or alias root, keeps its
/// equation.
#[must_use]
#[deny(clippy::wildcard_enum_match_arm)]
fn unification_root_policy<'t>(left: Head<'t>, right: Head<'t>) -> UnifierStep<'t> {
    if matches!(left, Head::Open(Open::Uninterpreted))
        || matches!(right, Head::Open(Open::Uninterpreted))
    {
        return UnifierStep::Keep;
    }
    if is_collection_root(left) || is_collection_root(right) {
        return UnifierStep::Unsupported;
    }
    match left {
        Head::Fixed(left_root) => match right {
            Head::Fixed(right_root) => match compare_roots(left_root, right_root) {
                RootComparison::Distinct(witness) => {
                    if is_equation_head(left) || is_equation_head(right) {
                        UnifierStep::Keep
                    } else {
                        let ground =
                            Apart::of_roots(witness, left_root, right_root).constructor_ground();
                        UnifierStep::Refute(witness.release(), ground)
                    }
                }
                RootComparison::SameApplication(same) => {
                    UnifierStep::Decompose(Decomposition::SameApplication(same))
                }
                RootComparison::ArityMismatch => UnifierStep::ArgumentLengthsDiffer,
                // One symbol whose sort arguments are one only on some instances of their sort
                // variables: unifying them needs a sort substitution, which this unifier lacks.
                RootComparison::OpenSortArguments => UnifierStep::Unsupported,
                // Compared by their own arms in `Unifier::unify_one` before any classification.
                RootComparison::DomainValues | RootComparison::Injections => UnifierStep::Keep,
                RootComparison::Collections(_) => UnifierStep::Unsupported,
            },
            Head::Open(_) | Head::Residual => UnifierStep::Keep,
        },
        // A function application keeps its equation against every root, its own symbol's
        // included: the policy reads no injectivity from a declared `injective{}()`, so
        // `f(a) = f(b)` is no `a = b`, and `f(a)` against `f(b, c)` is no ill-formed pair either.
        // The registry row `injective-attribute-meaning` (kcore/open-points.toml, entry
        // kk:t493-injective-attribute-alone, default `injectivity-unless-equated`) does not
        // reach the attribute at a function written without `anywhere{}()` (its scope, ruling
        // a8 2026-11-28), and krust reads nothing from it there; at a symbol of its scope that
        // heads the left side of no equation, `Unifier::unify_one` decomposes a kept pair
        // (`injective_decomposition`), and elsewhere the equations alone say which
        // applications share a value. So `state("l") = state("x")` with
        // `"l"` and `"x"` distinct has models: those where `state` takes one value at both. The
        // equation is then neither refuted nor decomposed, and a rule whose left side is
        // `state("l")` applies to `state("x")` under it as a path condition, which is exact
        // narrowing. An explore run need not end when such conditional steps cycle, since in some
        // of those models the program loops.
        Head::Open(
            Open::Function { .. }
            | Open::Variable
            | Open::And
            | Open::EquationHead
            | Open::Uninterpreted,
        )
        | Head::Residual => UnifierStep::Keep,
    }
}

/// A collection root.
#[deny(clippy::wildcard_enum_match_arm)]
fn is_collection_root(head: Head<'_>) -> bool {
    match head {
        Head::Fixed(fixed) => match fixed.root() {
            FixedRoot::Collection(_) => true,
            FixedRoot::DomainValue
            | FixedRoot::Injection
            | FixedRoot::FreeConstructor
            | FixedRoot::EquationHead(_) => false,
        },
        Head::Open(_) | Head::Residual => false,
    }
}

/// An equation-head root.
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

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use k_rust_kore::kore::parser::parse_definition;

    use crate::term::{FunctionType, HeadRole, Name, Sort, Symbol, SymbolType};

    use super::*;

    fn definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} []
            endmodule []"#,
        )
        .expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    fn sort() -> Sort {
        Sort::simple("SortS")
    }

    fn variable(name: &str) -> Variable {
        Variable::new(name, sort())
    }

    fn var(name: &str) -> Term {
        Term::variable(variable(name))
    }

    /// An ordinary constructor's application, its one value stated (form F1) as a kompiled text
    /// states it, so no binding to it rests on kk:t400-ctor-functional's reading.
    fn constructor(name: &str, arguments: Vec<Term>) -> Term {
        let sorts = vec![sort(); arguments.len()];
        let mut symbol = Symbol::constructor(name, sorts, sort());
        symbol.attributes =
            symbol
                .attributes
                .with_stated_facts(crate::term::StatedSymbolFacts::new(
                    true,
                    false,
                    Default::default(),
                ));
        Term::application(Arc::new(symbol), Vec::new(), arguments)
    }

    /// [`constructor`]'s application of a constructor a written equation of the theory equates
    /// with a variable of its sort (`X = c(...)`), heading no equation's left side: by
    /// kk:t396-ctor-attribute-alone (4) its injectivity and its distinctness from the sort's
    /// other constructors hold only under the default `constructors-unless-equated`
    /// (`ConstructorGround::AttributeOnly`).
    fn equated_constructor(name: &str, arguments: Vec<Term>) -> Term {
        let sorts = vec![sort(); arguments.len()];
        let mut symbol = Symbol::constructor(name, sorts, sort());
        symbol.attributes =
            symbol
                .attributes
                .with_stated_facts(crate::term::StatedSymbolFacts::new(
                    true,
                    false,
                    Default::default(),
                ));
        symbol.attributes.equated_with_variable = true;
        Term::application(Arc::new(symbol), Vec::new(), arguments)
    }

    /// A constructor's application whose no confusion written sentences state as kompiled
    /// texts state it: one value (F1), one way (F3), and apart from each of `apart` (F2).
    fn written_constructor(name: &str, arguments: Vec<Term>, apart: &[&str]) -> Term {
        let sorts = vec![sort(); arguments.len()];
        let mut symbol = Symbol::constructor(name, sorts, sort());
        symbol.attributes =
            symbol
                .attributes
                .with_stated_facts(crate::term::StatedSymbolFacts::new(
                    true,
                    true,
                    apart.iter().map(|name| Name::from(*name)).collect(),
                ));
        Term::application(Arc::new(symbol), Vec::new(), arguments)
    }

    /// `a = b` and `f(X, a) = f(Y, b)` over constructors a written equation equates with a
    /// variable rest on kk:t396-ctor-attribute-alone (4): no written sentence states them apart
    /// or one way, and the readings part there (ruling a8), so a default-mode run refutes them
    /// and records `constructors-unless-equated`, a strict run stops there, and work no run
    /// answers with withholds the problem, returned unsolved. Written sentences refute the same
    /// pairs reading nothing, and so do constructors no sentence equates, whose no confusion
    /// holds in every reading (t396 (4)): the equating is the cause.
    #[test]
    fn a_clash_on_the_constructor_attribute_alone_reads_constructors_unless_equated() {
        use crate::open_point::{
            CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ReadingMode, ReadingScope,
        };
        let definition = definition();
        let attribute_only = [
            (
                equated_constructor("a", Vec::new()),
                equated_constructor("b", Vec::new()),
            ),
            (
                equated_constructor("f", vec![var("X"), constructor("a", Vec::new())]),
                equated_constructor("f", vec![var("Y"), constructor("b", Vec::new())]),
            ),
        ];
        for (left, right) in attribute_only {
            let unify = || {
                unify_term_pairs(
                    &definition,
                    Substitution::new(),
                    [(left.clone(), right.clone())],
                )
            };
            let UnificationResult::Unsupported {
                substitution,
                remainder,
                ..
            } = unify()
            else {
                panic!("withheld outside a run: {left:?} = {right:?}");
            };
            assert!(substitution.is_empty(), "{substitution:?}");
            assert_eq!(remainder, [(left.clone(), right.clone())]);
            {
                let scope = ReadingScope::enter(ReadingMode::Strict);
                let result = unify();
                assert!(
                    !matches!(result, UnificationResult::Bottom(_)),
                    "{result:?}"
                );
                assert_eq!(
                    scope.opened(),
                    Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into())
                );
            }
            let scope = ReadingScope::enter(ReadingMode::Default);
            let result = unify();
            assert!(
                matches!(
                    result,
                    UnificationResult::Bottom(UnificationFailure::DifferentSymbols(_))
                ),
                "{result:?}"
            );
            assert_eq!(scope.readings(), [CONSTRUCTORS_UNLESS_EQUATED]);
        }
        let a = written_constructor("a", Vec::new(), &["b"]);
        let b = written_constructor("b", Vec::new(), &["a"]);
        let written = [
            (a.clone(), b.clone()),
            (
                written_constructor("f", vec![var("X"), a], &[]),
                written_constructor("f", vec![var("Y"), b], &[]),
            ),
            (constructor("a", Vec::new()), constructor("b", Vec::new())),
            (
                constructor("f", vec![var("X"), constructor("a", Vec::new())]),
                constructor("f", vec![var("Y"), constructor("b", Vec::new())]),
            ),
        ];
        for (left, right) in written {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let result = unify_term_pairs(&definition, Substitution::new(), [(left, right)]);
            assert!(
                matches!(
                    result,
                    UnificationResult::Bottom(UnificationFailure::DifferentSymbols(_))
                ),
                "{result:?}"
            );
            assert!(scope.readings().is_empty());
            assert_eq!(scope.opened(), None);
        }
    }

    /// `f(X) = f(a)` is solved by `X := a` only by `f`'s injectivity: where no written sentence
    /// states `f` one way and one equates it with a variable, only `constructor{}()`'s reading
    /// `constructors-unless-equated` gives it (kk:t396-ctor-attribute-alone (4), ruling a8), so
    /// the solution is asked there as a refutation would be: a default-mode run records it and
    /// keeps the solution, a strict run stops there, and work no run answers with withholds
    /// the problem, returned unsolved. The same problem over an `f` a written sentence states
    /// one way, or over one no sentence equates (injective in every reading, t396 (4)), is
    /// solved reading nothing.
    #[test]
    fn a_solution_past_a_decomposition_on_the_attribute_alone_reads_constructors_unless_equated() {
        use crate::open_point::{
            CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ReadingMode, ReadingScope,
        };
        let definition = definition();
        let a = || written_constructor("a", Vec::new(), &[]);
        let solved = |result: &UnificationResult| {
            matches!(
                result,
                UnificationResult::Unified(Unification { substitution, constraints })
                    if constraints.is_empty()
                        && substitution.get(&variable("X")) == Some(&a())
            )
        };
        let left = equated_constructor("f", vec![var("X")]);
        let right = equated_constructor("f", vec![a()]);
        let unify = || {
            unify_term_pairs(
                &definition,
                Substitution::new(),
                [(left.clone(), right.clone())],
            )
        };
        let UnificationResult::Unsupported {
            substitution,
            remainder,
            ..
        } = unify()
        else {
            panic!("withheld outside a run");
        };
        assert!(substitution.is_empty(), "{substitution:?}");
        assert_eq!(remainder, [(left.clone(), right.clone())]);
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let result = unify();
            assert!(!solved(&result), "{result:?}");
            assert_eq!(
                scope.opened(),
                Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into())
            );
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            let result = unify();
            assert!(solved(&result), "{result:?}");
            assert_eq!(scope.readings(), [CONSTRUCTORS_UNLESS_EQUATED]);
        }
        for (left, right) in [
            (
                written_constructor("f", vec![var("X")], &[]),
                written_constructor("f", vec![a()], &[]),
            ),
            (
                constructor("f", vec![var("X")]),
                constructor("f", vec![a()]),
            ),
        ] {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let result = unify_term_pairs(&definition, Substitution::new(), [(left, right)]);
            assert!(solved(&result), "{result:?}");
            assert!(scope.readings().is_empty());
            assert_eq!(scope.opened(), None);
        }
    }

    /// `dotk` a constructor no written sentence states one value of. The lone binding
    /// `X := dotk` carries each element `dotk` denotes through, the same under both readings of
    /// kk:t400-ctor-functional: it asks nothing and binds `X` outside a run too (ruling a8,
    /// which sites ask t400). With `X` occurring again (`X = dotk` beside `f(X) = f(dotk)`), the
    /// two occurrences are one element, `one-value`, which a default-mode scope takes and
    /// records; outside a run the equations are kept.
    #[test]
    fn a_repeated_binding_to_a_constructor_without_a_one_value_sentence_reads_one_value() {
        use crate::open_point::{ONE_VALUE, ReadingMode, ReadingScope};
        let dotk = Term::application(
            Arc::new(Symbol::constructor("dotk", Vec::new(), sort())),
            Vec::new(),
            Vec::new(),
        );
        let definition = definition();
        let UnificationResult::Unified(lone) =
            unify_term_pairs(&definition, Substitution::new(), [(var("X"), dotk.clone())])
        else {
            panic!("X is bound");
        };
        assert_eq!(lone.substitution.get(&variable("X")), Some(&dotk));
        assert!(lone.constraints.is_empty());
        let unify = || {
            unify_term_pairs(
                &definition,
                Substitution::new(),
                [
                    (var("X"), dotk.clone()),
                    (
                        constructor("f", vec![var("X")]),
                        constructor("f", vec![dotk.clone()]),
                    ),
                ],
            )
        };
        let UnificationResult::Unified(kept) = unify() else {
            panic!("the equations are kept");
        };
        assert!(kept.substitution.is_empty(), "{kept:?}");
        assert_eq!(kept.constraints.len(), 2, "{kept:?}");
        let scope = ReadingScope::enter(ReadingMode::Default);
        let UnificationResult::Unified(bound) = unify() else {
            panic!("X is bound");
        };
        assert_eq!(bound.substitution.get(&variable("X")), Some(&dotk));
        assert!(bound.constraints.is_empty());
        assert_eq!(scope.readings(), [ONE_VALUE]);
    }

    fn function(name: &str, arguments: Vec<Term>) -> Term {
        let sorts = vec![sort(); arguments.len()];
        let mut symbol = Symbol::constructor(name, sorts, sort());
        symbol
            .attributes
            .set_symbol_type(SymbolType::Function(FunctionType::Total));
        symbol.attributes.has_evaluators = true;
        Term::application(Arc::new(symbol), Vec::new(), arguments)
    }

    #[test]
    fn saturates_non_linear_first_order_bindings() {
        // `f` is stated one way by a written sentence, as a kompiled text states it: the
        // solution rests on its injectivity, which then reads nothing of kk:t396.
        let a = constructor("a", Vec::new());
        let left = written_constructor(
            "f",
            vec![written_constructor("g", vec![var("X")], &[]), var("X")],
            &[],
        );
        let right = written_constructor("f", vec![var("Y"), a.clone()], &[]);

        let UnificationResult::Unified(result) =
            unify_term_pairs(&definition(), Substitution::new(), [(left, right)])
        else {
            panic!("first-order terms should unify");
        };

        assert_eq!(result.substitution[&variable("X")], a.clone());
        assert_eq!(
            result.substitution[&variable("Y")],
            written_constructor("g", vec![a], &[])
        );
        assert!(result.constraints.is_empty());
    }

    /// A default-mode run refutes `X = g(X)`, reading kk:t710-ctor-terms-finite's `generated`
    /// (`a_cycle_through_a_free_constructor_reads_constructor_terms_finite`).
    #[test]
    fn rejects_occurs_check_cycles() {
        let _scope =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        let result = unify_term_pairs(
            &definition(),
            Substitution::new(),
            [(var("X"), constructor("g", vec![var("X")]))],
        );

        assert!(matches!(
            result,
            UnificationResult::Bottom(UnificationFailure::VariableRecursion(cycle))
                if cycle.variable().name.as_ref() == "X"
        ));
    }

    /// `X = c(inj(X))` is no rigid cycle: that a value built through an injection is never one
    /// of its own parts is withheld pending KRS's catalogue entry on it, and no registry
    /// parameter covers it, so default, strict and no-scope work alike keep the equation,
    /// reading nothing and opening nothing. `X = g(X)`, through a free constructor only, is
    /// refuted in a default-mode run, reading kk:t710-ctor-terms-finite's `generated`, as is
    /// `X = p(X, kseq(inj(X), a))` without reading `k-sequence-freeness`.
    #[test]
    fn keeps_a_cycle_through_an_injection_as_an_equation() {
        use crate::open_point::{ReadingMode, ReadingScope};
        let sub = Sort::simple("SortSub");
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} []
                sort SortSub{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                axiom{R} \exists{R}(Value:SortS{},
                    \equals{SortS{}, R}(Value:SortS{}, inj{SortSub{}, SortS{}}(From:SortSub{})))
                    [subsort{SortSub{}, SortS{}}()]
            endmodule []"#,
        )
        .expect("subsort definition should parse");
        let subsorted = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("subsort definition should internalize");
        let x = Term::variable(Variable::new("X", sub));
        let cycle = Term::application(
            Arc::new(Symbol::constructor("c", vec![sort()], sub)),
            Vec::new(),
            vec![Term::injection(sub, sort(), x.clone())],
        );
        let check = || {
            let UnificationResult::Unified(result) = unify_term_pairs(
                &subsorted,
                Substitution::new(),
                [(x.clone(), cycle.clone())],
            ) else {
                panic!("X = c(inj(X)) is not refuted");
            };
            assert!(result.substitution.is_empty(), "{result:?}");
            assert_eq!(
                result.constraints,
                [Predicate::Equals(x.clone(), cycle.clone())]
            );
            // Rooted at the injection: `Y = inj(c'(Y))` is kept as well.
            let y = Term::variable(variable("Y"));
            let rooted = Term::injection(
                sub,
                sort(),
                Term::application(
                    Arc::new(Symbol::constructor("c'", vec![sort()], sub)),
                    Vec::new(),
                    vec![y.clone()],
                ),
            );
            let UnificationResult::Unified(result) = unify_term_pairs(
                &subsorted,
                Substitution::new(),
                [(y.clone(), rooted.clone())],
            ) else {
                panic!("Y = inj(c'(Y)) is not refuted");
            };
            assert!(result.substitution.is_empty(), "{result:?}");
            assert_eq!(result.constraints, [Predicate::Equals(y, rooted)]);
        };
        // The refutations through free constructors alone, `X = g(X)` and `X = p(X,
        // kseq(inj(X), a))`, whose occurrence below `kseq` lies under an injection (no path of
        // the cycle), so that it reads `generated` and nothing of `k-sequence-freeness`.
        let refuted = || {
            assert!(matches!(
                unify_term_pairs(
                    &definition(),
                    Substitution::new(),
                    [(var("X"), constructor("g", vec![var("X")]))],
                ),
                UnificationResult::Bottom(UnificationFailure::VariableRecursion(_))
            ));
            // `X = p(X, kseq(inj(X), a))` is a cycle through `p` alone; the occurrence below
            // `kseq` lies under an injection, so it is no path of the cycle and the refutation
            // reads nothing of `k-sequence-freeness`.
            let beside_kseq = Term::application(
                Arc::new(Symbol::constructor("p", vec![sub, sort()], sub)),
                Vec::new(),
                vec![
                    x.clone(),
                    constructor(
                        "kseq",
                        vec![
                            Term::injection(sub, sort(), x.clone()),
                            constructor("a", Vec::new()),
                        ],
                    ),
                ],
            );
            assert!(matches!(
                unify_term_pairs(&subsorted, Substitution::new(), [(x.clone(), beside_kseq)]),
                UnificationResult::Bottom(UnificationFailure::VariableRecursion(_))
            ));
        };

        check();
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            check();
            assert!(scope.readings().is_empty(), "{mode:?}");
            assert_eq!(scope.opened(), None, "{mode:?}");
        }
        let scope = ReadingScope::enter(ReadingMode::Default);
        refuted();
        // `p`'s sort writes no no junk, so the refutation rests on t396's
        // `constructors-unless-equated` beside `generated` (`RigidCycle::refutes`).
        assert_eq!(
            scope.readings(),
            [
                crate::open_point::CONSTRUCTORS_UNLESS_EQUATED,
                crate::open_point::CONSTRUCTOR_TERMS_GENERATED,
            ]
        );
    }

    /// `X = kseq(a, X)` has no solution only among finite sequences, sentence (c) of
    /// kk:t104-kseq-attributes, which no attribute of the written KORE carries: a default-mode
    /// run refutes it and records `free-sequences`, a strict run stops there, and work no run
    /// answers with keeps the equation.
    #[test]
    fn a_cycle_through_kseq_reads_k_sequence_freeness() {
        use crate::open_point::{K_SEQUENCE_FREE_SEQUENCES, OpenPoint, ReadingMode, ReadingScope};
        let cycle = || {
            unify_term_pairs(
                &definition(),
                Substitution::new(),
                [(
                    var("X"),
                    constructor("kseq", vec![constructor("a", Vec::new()), var("X")]),
                )],
            )
        };
        let refuted = |result: &UnificationResult| {
            matches!(
                result,
                UnificationResult::Bottom(UnificationFailure::VariableRecursion(_))
            )
        };

        assert!(!refuted(&cycle()), "no run's scope: the equation is kept");

        let default = ReadingScope::enter(ReadingMode::Default);
        assert!(refuted(&cycle()));
        assert_eq!(default.readings(), [K_SEQUENCE_FREE_SEQUENCES]);
        drop(default);

        let strict = ReadingScope::enter(ReadingMode::Strict);
        assert!(!refuted(&cycle()));
        assert_eq!(strict.opened(), Some(OpenPoint::K_SEQUENCE_FREENESS.into()));
        drop(strict);

        // A cycle through another free constructor reads nothing of the row: its refutation
        // rests on kk:t710-ctor-terms-finite's `generated` instead
        // (`a_cycle_through_a_free_constructor_reads_constructor_terms_finite`).
        let default = ReadingScope::enter(ReadingMode::Default);
        let other = unify_term_pairs(
            &definition(),
            Substitution::new(),
            [(var("X"), constructor("g", vec![var("X")]))],
        );
        assert!(refuted(&other));
        assert!(!default.readings().contains(&K_SEQUENCE_FREE_SEQUENCES));
    }

    /// `X = g(X)` at a free constructor `g` has no solution only where `g`'s terms are finite,
    /// kk:t710-ctor-terms-finite's `generated`, which no attribute of the written KORE carries
    /// (under `one-step` an element `e = g(e)` satisfies every written pattern): a default-mode
    /// run refutes it and records `generated`, a strict run stops there, and work no run answers
    /// with keeps the equation. `generated` restricts a no junk (kk:t710-ctor-terms-finite (5)):
    /// where the sort writes none, the refutation rests on the no junk of
    /// kk:t396-ctor-attribute-alone's `constructors-unless-equated` too, asked with it as one (a
    /// default run records both, a strict run stops at both together); where the sort writes a
    /// no-junk sentence, on `generated` alone.
    #[test]
    fn a_cycle_through_a_free_constructor_reads_constructor_terms_finite() {
        use crate::open_point::{
            CONSTRUCTOR_TERMS_GENERATED, CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, OpenPoints,
            ReadingMode, ReadingScope,
        };
        let written_no_junk = {
            let syntax = parse_definition(
                r#"[]
                module MAIN
                    sort SortS{} []
                    symbol Lblg{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
                    symbol Lblc{}() : SortS{} [constructor{}(), functional{}()]
                    axiom{} \or{SortS{}} (\exists{SortS{}} (X0:SortS{}, Lblg{}(X0:SortS{})), Lblc{}(), \bottom{SortS{}}()) [constructor{}()]
                endmodule []"#,
            )
            .expect("definition should parse");
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
        };
        assert!(written_no_junk.finite_constructor_heads(&sort()).is_some());
        let cycle = |definition: &BackendDefinition| {
            unify_term_pairs(
                definition,
                Substitution::new(),
                [(var("X"), constructor("g", vec![var("X")]))],
            )
        };
        let refuted = |result: &UnificationResult| {
            matches!(
                result,
                UnificationResult::Bottom(UnificationFailure::VariableRecursion(_))
            )
        };
        let unwritten = definition();

        for definition in [&unwritten, &written_no_junk] {
            assert!(
                !refuted(&cycle(definition)),
                "no run's scope: the equation is kept"
            );
        }

        let default = ReadingScope::enter(ReadingMode::Default);
        assert!(refuted(&cycle(&unwritten)));
        let mut readings = default.readings();
        readings.sort();
        let mut both = vec![CONSTRUCTORS_UNLESS_EQUATED, CONSTRUCTOR_TERMS_GENERATED];
        both.sort();
        assert_eq!(readings, both);
        drop(default);
        let default = ReadingScope::enter(ReadingMode::Default);
        assert!(refuted(&cycle(&written_no_junk)));
        assert_eq!(default.readings(), [CONSTRUCTOR_TERMS_GENERATED]);
        drop(default);

        let strict = ReadingScope::enter(ReadingMode::Strict);
        assert!(!refuted(&cycle(&unwritten)));
        assert_eq!(
            strict.opened(),
            OpenPoints::joint([
                OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING,
                OpenPoint::CONSTRUCTOR_TERMS_FINITE,
            ])
        );
        drop(strict);
        let strict = ReadingScope::enter(ReadingMode::Strict);
        assert!(!refuted(&cycle(&written_no_junk)));
        assert_eq!(
            strict.opened(),
            Some(OpenPoint::CONSTRUCTOR_TERMS_FINITE.into())
        );
    }

    /// AUDIT396 (a8's ruling from KCore): a refutation by a cycle is a decision, so it reads the
    /// whole generator set of kk:t396-ctor-attribute-alone's no junk (its (14)), the sort's
    /// domain values among them wherever the sort has any: by a sort hook (`INT.Int`) or by
    /// `hasDomainValues{}()` with no hook. No reading states a constructor apart from a domain
    /// value (t396 (13)), so `g(v) = v` at a domain value `v` keeps everything the default
    /// states and `X = v` solves `X = g(X)`: a default run withholds the refutation, recording
    /// nothing, where it refuted before. The contrast: `SortS` with neither keeps the refutation
    /// (`a_cycle_through_a_free_constructor_reads_constructor_terms_finite`).
    ///
    /// The loader refuses a `constructor{}()` symbol whose result sort is hooked or declares
    /// `hasDomainValues{}()`, so no loaded text reaches that withholding through a declared
    /// attribute today; the guard stays as the decision's side of the rule, and this pins the
    /// refusal it rests on beside the contrast. A domain value written at a plain sort is
    /// CYCINJ-K's case.
    #[test]
    fn a_cycle_constructor_at_a_sort_with_domain_values_is_refused_at_load() {
        use crate::open_point::{ReadingMode, ReadingScope};
        // A sort hook is declared by `hooked-sort`; a plain `sort` takes no `hook{}()`.
        let syntax_of = |attributes: &str| {
            let keyword = if attributes.starts_with("hook{}") {
                "hooked-sort"
            } else {
                "sort"
            };
            parse_definition(&format!(
                r#"[]
                module MAIN
                    {keyword} SortS{{}} [{attributes}]
                    symbol g{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
                endmodule []"#
            ))
            .expect("definition should parse")
        };
        let text = |attributes: &str| {
            BackendDefinition::internalize(&syntax_of(attributes), "MAIN")
                .expect("definition should internalize")
        };
        let refuted = |definition: &BackendDefinition| {
            matches!(
                unify_term_pairs(
                    definition,
                    Substitution::new(),
                    [(var("X"), constructor("g", vec![var("X")]))],
                ),
                UnificationResult::Bottom(UnificationFailure::VariableRecursion(_))
            )
        };
        for attributes in [r#"hook{}("INT.Int")"#, "hasDomainValues{}()"] {
            let refused = BackendDefinition::internalize(&syntax_of(attributes), "MAIN")
                .err()
                .map(|error| format!("{error:?}"));
            assert!(
                refused
                    .as_deref()
                    .is_some_and(|error| error.contains("must not be hooked or have domain values")),
                "{attributes}: {refused:?}"
            );
        }
        let _default = ReadingScope::enter(ReadingMode::Default);
        assert!(refuted(&text("")));
    }

    /// A text over `SortS` with the constructors `a()` and `k(S)`, the binary
    /// constructor `g` declared with `g_attributes` beside `constructor{}(), functional{}()`,
    /// and `extra` sentences.
    fn cycle_text(g_attributes: &str, extra: &str) -> BackendDefinition {
        let source = format!(
            r#"[]
            module MAIN
                sort SortS{{}} []
                symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol k{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol g{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(){g_attributes}]
                {extra}
            endmodule []"#
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    /// `Y = head(arguments)` over `definition`'s own symbols, in a scope of `mode`: whether the
    /// occurs check refuted it, the readings recorded, and the points opened.
    fn cycle_in(
        definition: &BackendDefinition,
        head: &str,
        arguments: Vec<Term>,
        mode: crate::open_point::ReadingMode,
    ) -> (
        bool,
        Vec<crate::open_point::ParameterReading>,
        Option<crate::open_point::OpenPoints>,
    ) {
        let term = Term::application(
            definition.symbols()[&Name::from(head)].clone(),
            Vec::new(),
            arguments,
        );
        let scope = crate::open_point::ReadingScope::enter(mode);
        let result = unify_term_pairs(definition, Substitution::new(), [(var("Y"), term)]);
        let refuted = matches!(
            result,
            UnificationResult::Bottom(UnificationFailure::VariableRecursion(_))
        );
        let mut readings = scope.readings();
        readings.sort();
        (refuted, readings, scope.opened())
    }

    /// `Y = g(Y, a)` where `g` carries `unit{}(a())`: the unit law `g(K, a()) = K`
    /// (kk:t100-ctor-unit [ruling.kore] (2)) makes the equation hold at every `Y`, and the
    /// default `constructors-unless-equated` of kk:t396-ctor-attribute-alone states no no
    /// confusion of `g` (t396 (11)), without which `generated` gives no acyclicity
    /// (kk:t710-ctor-terms-finite (1)). So the cycle refutes nothing, in either mode, and asks
    /// nothing: the undecided pair holds in every reading. Contrast, differing only in the
    /// cause: the same `g` without `unit{}()` is refuted in a default run, which records both
    /// readings, and a strict run stops at them together. A `g` declared `comm{}()` heads its
    /// commutativity law, so it is no free constructor and the pair is no cycle.
    #[test]
    fn a_cycle_through_a_unit_constructor_refutes_nothing() {
        use crate::open_point::{
            CONSTRUCTOR_TERMS_GENERATED, CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, OpenPoints,
            ReadingMode,
        };
        let a = |definition: &BackendDefinition| {
            Term::application(
                definition.symbols()[&Name::from("a")].clone(),
                Vec::new(),
                Vec::new(),
            )
        };
        let free = cycle_text("", "");
        let mut both = vec![CONSTRUCTORS_UNLESS_EQUATED, CONSTRUCTOR_TERMS_GENERATED];
        both.sort();
        assert_eq!(
            cycle_in(&free, "g", vec![var("Y"), a(&free)], ReadingMode::Default),
            (true, both, None)
        );
        assert_eq!(
            cycle_in(&free, "g", vec![var("Y"), a(&free)], ReadingMode::Strict),
            (
                false,
                Vec::new(),
                OpenPoints::joint([
                    OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING,
                    OpenPoint::CONSTRUCTOR_TERMS_FINITE,
                ])
            )
        );
        for attributes in [", unit{}(a{}())", ", comm{}()"] {
            let equated = cycle_text(attributes, "");
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    cycle_in(&equated, "g", vec![var("Y"), a(&equated)], mode),
                    (false, Vec::new(), None),
                    "{attributes} {mode:?}"
                );
            }
        }
    }

    /// `Y = head(arguments)` over `definition`'s own symbols, in a scope of `mode`: whether the
    /// result is a `Bottom` of any kind, the readings recorded, and the points opened.
    fn cycle_any_bottom_in(
        definition: &BackendDefinition,
        head: &str,
        arguments: Vec<Term>,
        mode: crate::open_point::ReadingMode,
    ) -> (
        bool,
        Vec<crate::open_point::ParameterReading>,
        Option<crate::open_point::OpenPoints>,
    ) {
        let term = Term::application(
            definition.symbols()[&Name::from(head)].clone(),
            Vec::new(),
            arguments,
        );
        let scope = crate::open_point::ReadingScope::enter(mode);
        let result = unify_term_pairs(definition, Substitution::new(), [(var("Y"), term)]);
        let bottom = matches!(result, UnificationResult::Bottom(_));
        let mut readings = scope.readings();
        readings.sort();
        (bottom, readings, scope.opened())
    }

    /// CYCLEWITH (KCore Q-Y1, 2026-12-04): `Y = k(Y)` at a sort `S` whose constructors are `a`,
    /// `e`, `k` and `g : S, S -> S` carrying `unit{}(e())`. The cycle passes `k` only, but `g`
    /// heads its unit law (kk:t100-ctor-unit [ruling.kore] (2)), so the default
    /// `constructors-unless-equated` of kk:t396-ctor-attribute-alone states no no confusion
    /// between `g` and `k` (its (11)), and `generated` (kk:t710-ctor-terms-finite (1)) gives no
    /// acyclicity without it. KCore's countermodel: the terms over `a`, `e`, `k`, `g` modulo both
    /// unit laws, plus `g(a, a) = k(g(a, a))`, keep everything the default states (`k`
    /// injective, apart from `a` and `e`, no junk, generated), and `Y = g(a, a)` solves the
    /// cycle. So a default run withholds and records nothing, whether or not the sort writes
    /// its no junk, and a strict run still stops at the points the refutation would ask,
    /// jointly. Contrast: the same text with `g` carrying no `unit{}()` is refuted, recording
    /// `constructors-unless-equated` with `generated`.
    ///
    /// A written no confusion between `g` and `k` in t100 (4)(a)'s erratum form, in either
    /// order, is dropped and restores nothing; in another form (here `axiom{R}`, outside the
    /// form) it contradicts `g`'s unit law at `g(k(a), e) = k(a)`, so the text has no model,
    /// which this step does not reach: it withholds.
    #[test]
    fn a_cycle_beside_a_unit_constructor_of_its_sort_is_withheld() {
        use crate::open_point::{
            CONSTRUCTOR_TERMS_GENERATED, CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, OpenPoints,
            ReadingMode,
        };
        let e = r"symbol e{}() : SortS{} [constructor{}(), functional{}()]";
        let no_junk = r"axiom{} \or{SortS{}} (\exists{SortS{}} (X0:SortS{}, k{}(X0:SortS{})), a{}(), e{}(), \exists{SortS{}} (X0:SortS{}, \exists{SortS{}} (X1:SortS{}, g{}(X0:SortS{}, X1:SortS{}))), \bottom{SortS{}}()) [constructor{}()]";
        let unwritten = cycle_text(", unit{}(e{}())", e);
        let written_no_junk = cycle_text(", unit{}(e{}())", &format!("{e} {no_junk}"));
        assert!(unwritten.symbols()[&Name::from("g")].attributes.unit_law());
        assert!(unwritten.finite_constructor_heads(&sort()).is_none());
        assert!(written_no_junk.finite_constructor_heads(&sort()).is_some());
        let joint = |definition: &BackendDefinition| {
            if definition.finite_constructor_heads(&sort()).is_some() {
                Some(OpenPoint::CONSTRUCTOR_TERMS_FINITE.into())
            } else {
                OpenPoints::joint([
                    OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING,
                    OpenPoint::CONSTRUCTOR_TERMS_FINITE,
                ])
            }
        };
        let withheld = |name: &str, definition: &BackendDefinition| {
            assert_eq!(
                cycle_any_bottom_in(definition, "k", vec![var("Y")], ReadingMode::Default),
                (false, Vec::new(), None),
                "{name} default"
            );
            assert_eq!(
                cycle_any_bottom_in(definition, "k", vec![var("Y")], ReadingMode::Strict),
                (false, Vec::new(), joint(definition)),
                "{name} strict"
            );
        };
        withheld("unwritten no junk", &unwritten);
        withheld("written no junk", &written_no_junk);
        for (name, f2) in [
            (
                "erratum, g first",
                r"axiom{} \not{SortS{}}(\and{SortS{}}(g{}(X0:SortS{}, X1:SortS{}), k{}(Y0:SortS{}))) [constructor{}()]",
            ),
            (
                "erratum, k first",
                r"axiom{} \not{SortS{}}(\and{SortS{}}(k{}(Y0:SortS{}), g{}(X0:SortS{}, X1:SortS{}))) [constructor{}()]",
            ),
            (
                "non-erratum",
                r"axiom{R} \not{SortS{}}(\and{SortS{}}(g{}(X0:SortS{}, X1:SortS{}), k{}(Y0:SortS{}))) []",
            ),
        ] {
            withheld(name, &cycle_text(", unit{}(e{}())", &format!("{e} {f2}")));
        }

        // Contrast: no unit law, nothing heads an equation, and the cycle is refuted.
        let free = cycle_text("", e);
        let mut both = vec![CONSTRUCTORS_UNLESS_EQUATED, CONSTRUCTOR_TERMS_GENERATED];
        both.sort();
        assert_eq!(
            cycle_in(&free, "k", vec![var("Y")], ReadingMode::Default),
            (true, both, None)
        );
        assert_eq!(
            cycle_in(&free, "k", vec![var("Y")], ReadingMode::Strict),
            (false, Vec::new(), joint(&free))
        );
    }

    /// CYCLEWITH beside the other no-claim equation heads (KCore Q-Y1): `Y = k(Y)` at a sort
    /// with a constructor `c` a written equation `c(a()) = a()` heads, or a constructor `h`
    /// declared `comm{}()` (its convention adds the commutativity law, kk:t406 [ruling.kore]
    /// (5)). Either heads an equation that is no claim, so the default
    /// `constructors-unless-equated` states no no confusion between it and `k`, and the cycle
    /// is withheld in a default run, recording nothing. The load refuses a written `c(a()) =
    /// a()` at a constructor with no algebraic or overload attribute
    /// (`verify::verify_function_head`), so `c`'s mark is built
    /// (`BackendDefinition::with_constructors_equated`). A subsort below `S` does not withhold:
    /// kk:t401-inj-ctor-distinct's convention holds `k` apart from the injection, and the cycle
    /// is refuted as without it.
    #[test]
    fn a_cycle_beside_an_equation_head_of_its_sort_is_withheld() {
        use crate::open_point::{
            CONSTRUCTOR_TERMS_GENERATED, CONSTRUCTORS_UNLESS_EQUATED, ReadingMode,
        };
        let written_equation = cycle_text(
            "",
            r"symbol c{}(SortS{}) : SortS{} [constructor{}(), functional{}()]",
        )
        .with_constructors_equated(&["c"]);
        let comm = cycle_text(
            "",
            r"symbol h{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}(), comm{}()]",
        );
        let attributes = |definition: &BackendDefinition, name: &str| {
            definition.symbols()[&Name::from(name)].attributes.clone()
        };
        assert!(attributes(&written_equation, "c").constructor_equated());
        assert!(attributes(&comm, "h").constructor_equated());
        for (name, definition) in [("written equation", &written_equation), ("comm", &comm)] {
            assert_eq!(
                cycle_any_bottom_in(definition, "k", vec![var("Y")], ReadingMode::Default),
                (false, Vec::new(), None),
                "{name}"
            );
        }

        let subsorted = cycle_text(
            "",
            r"sort SortB{} []
            symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
            axiom{R} \exists{R}(Value:SortS{}, \equals{SortS{}, R}(Value:SortS{}, inj{SortB{}, SortS{}}(From:SortB{}))) [subsort{SortB{}, SortS{}}()]",
        );
        assert!(attributes(&subsorted, "k").apart_from_injection(&Sort::simple("SortB")));
        let mut both = vec![CONSTRUCTORS_UNLESS_EQUATED, CONSTRUCTOR_TERMS_GENERATED];
        both.sort();
        assert_eq!(
            cycle_in(&subsorted, "k", vec![var("Y")], ReadingMode::Default),
            (true, both, None)
        );
    }

    /// PROBEC-2: the subsorted text of [`a_cycle_beside_an_equation_head_of_its_sort_is_withheld`]
    /// with a second symbol declared `sortInjection{}()`, `inj2`, which no sentence names. Which
    /// of the two kk:t401-inj-ctor-distinct's convention is about is unstated, with no reading
    /// (kk:t841-several-sort-injections [ruling] (4)), so the convention adds no sentence and
    /// nothing parts `k`'s terms from the injected elements of `SortB`: an injected element
    /// that is its own `k`-value keeps every other sentence, whatever t396 and t710 read (the
    /// cycle passes no injection, but its element may be one). `Y = k(Y)` is withheld in a
    /// default run, recording nothing, where with `inj` alone it is refuted.
    #[test]
    fn a_cycle_beside_several_sort_injections_is_withheld() {
        use crate::open_point::ReadingMode;
        let several = cycle_text(
            "",
            r"sort SortB{} []
            symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
            symbol inj2{From, To}(From) : To [sortInjection{}()]
            axiom{R} \exists{R}(Value:SortS{}, \equals{SortS{}, R}(Value:SortS{}, inj{SortB{}, SortS{}}(From:SortB{}))) [subsort{SortB{}, SortS{}}()]",
        );
        assert!(several.sort_graph().several_sort_injections());
        assert!(
            !several.symbols()[&Name::from("k")]
                .attributes
                .apart_from_injection(&Sort::simple("SortB"))
        );
        assert_eq!(
            cycle_any_bottom_in(&several, "k", vec![var("Y")], ReadingMode::Default),
            (false, Vec::new(), None)
        );
        assert!(!cycle_any_bottom_in(&several, "k", vec![var("Y")], ReadingMode::Strict).0);
    }

    /// `Y = k(Y)` where a written sentence equates `k` with a variable of its sort (no loaded
    /// text writes one yet, so the mark is built,
    /// `BackendDefinition::with_constructors_equated_with_variable`): `k`'s no confusion is
    /// stated only by the default `constructors-unless-equated` of kk:t396-ctor-attribute-alone
    /// (its (4)), so the refutation rests on it beside `generated` even where the sort writes
    /// its no junk: a default run records both, a strict run stops at both together. Contrast:
    /// the same text with `k` unmarked records `generated` alone.
    #[test]
    fn a_cycle_through_a_variable_equated_constructor_reads_constructors_unless_equated() {
        use crate::open_point::{
            CONSTRUCTOR_TERMS_GENERATED, CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, OpenPoints,
            ReadingMode,
        };
        let written_no_junk = cycle_text(
            "",
            r"axiom{} \or{SortS{}} (\exists{SortS{}} (X0:SortS{}, k{}(X0:SortS{})), a{}(), \exists{SortS{}} (X0:SortS{}, \exists{SortS{}} (X1:SortS{}, g{}(X0:SortS{}, X1:SortS{}))), \bottom{SortS{}}()) [constructor{}()]",
        );
        assert!(written_no_junk.finite_constructor_heads(&sort()).is_some());
        assert_eq!(
            cycle_in(&written_no_junk, "k", vec![var("Y")], ReadingMode::Default),
            (true, vec![CONSTRUCTOR_TERMS_GENERATED], None)
        );
        let equated = written_no_junk.with_constructors_equated_with_variable(&["k"]);
        let mut both = vec![CONSTRUCTORS_UNLESS_EQUATED, CONSTRUCTOR_TERMS_GENERATED];
        both.sort();
        assert_eq!(
            cycle_in(&equated, "k", vec![var("Y")], ReadingMode::Default),
            (true, both, None)
        );
        assert_eq!(
            cycle_in(&equated, "k", vec![var("Y")], ReadingMode::Strict),
            (
                false,
                Vec::new(),
                OpenPoints::joint([
                    OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING,
                    OpenPoint::CONSTRUCTOR_TERMS_FINITE,
                ])
            )
        );
    }

    /// `Y = head(arguments)` over `definition`'s own symbols, in a scope of `mode`: whether the
    /// result is any `Bottom` at all (not only the occurs check's), the readings recorded, and
    /// the points opened.
    fn cycle_bottom_in(
        definition: &BackendDefinition,
        head: &str,
        arguments: Vec<Term>,
        mode: crate::open_point::ReadingMode,
    ) -> (
        bool,
        Vec<crate::open_point::ParameterReading>,
        Option<crate::open_point::OpenPoints>,
    ) {
        let term = Term::application(
            definition.symbols()[&Name::from(head)].clone(),
            Vec::new(),
            arguments,
        );
        let scope = crate::open_point::ReadingScope::enter(mode);
        let result = unify_term_pairs(definition, Substitution::new(), [(var("Y"), term)]);
        let bottom = matches!(result, UnificationResult::Bottom(_));
        let mut readings = scope.readings();
        readings.sort();
        (bottom, readings, scope.opened())
    }

    /// `Y = g(Y, a())` and `Y = g(a(), Y)` where `g : S, S -> S` carries `unit{}(e())` and `a()`
    /// is a constructor apart from `e()`: once by a written `\not(\and(a(), e()))`
    /// (`ConstructorGround::WrittenAxiom`), once only by kk:t396-ctor-attribute-alone's
    /// reasons (4) and (11), neither `a` nor `e` heading an equation
    /// (`ConstructorGround::ReadingFree`). The cycle is NOT refuted, in either mode, and asks
    /// nothing: no reading is recorded in a default run, and a strict run stops at neither
    /// `constructors-unless-equated` nor `generated`. Do not decide; t396 (11): `g` heads the
    /// unit convention's equations (kk:t100-ctor-unit [ruling.kore] (2)), so the default
    /// `constructors-unless-equated` states no no confusion of `g`, and `generated`
    /// (kk:t710-ctor-terms-finite (1)) gives no acyclicity without it.
    ///
    /// KCore's countermodel (2026-12-04), under the default: the carrier `{e, a}`; both unit
    /// laws; `g(a, a) = a`; generated (every element the finite term `e()` or `a()`); `a` and
    /// `e` apart. It satisfies every sentence and every fact the default states, and `Y = a`
    /// solves `Y = g(Y, a())`. The dropped branch krust-cycleeq2 refuted this pair; this test
    /// guards against that decision coming back.
    #[test]
    fn a_cycle_through_a_unit_constructor_at_an_apart_argument_stays_silent() {
        use crate::open_point::{OpenPoint, ReadingMode};
        use crate::term::head::ConstructorGround;
        let e = r"symbol e{}() : SortS{} [constructor{}(), functional{}()]";
        let reading_free = cycle_text(", unit{}(e{}())", e);
        let written = cycle_text(
            ", unit{}(e{}())",
            &format!(r"{e} axiom{{}} \not{{SortS{{}}}}(\and{{SortS{{}}}}(a{{}}(), e{{}}())) []"),
        );
        let symbol = |definition: &BackendDefinition, name: &str| {
            definition.symbols()[&Name::from(name)].clone()
        };
        assert_eq!(
            ConstructorGround::of_clash(&symbol(&reading_free, "a"), &symbol(&reading_free, "e")),
            ConstructorGround::ReadingFree
        );
        assert_eq!(
            ConstructorGround::of_clash(&symbol(&written, "a"), &symbol(&written, "e")),
            ConstructorGround::WrittenAxiom
        );
        for (name, definition) in [("reading-free", &reading_free), ("written", &written)] {
            let a = Term::application(symbol(definition, "a"), Vec::new(), Vec::new());
            for arguments in [vec![var("Y"), a.clone()], vec![a.clone(), var("Y")]] {
                assert_eq!(
                    cycle_bottom_in(definition, "g", arguments.clone(), ReadingMode::Default),
                    (false, Vec::new(), None),
                    "{name} default"
                );
                let (bottom, readings, opened) =
                    cycle_bottom_in(definition, "g", arguments, ReadingMode::Strict);
                assert!(!bottom, "{name} strict");
                assert_eq!(readings, Vec::new(), "{name} strict");
                assert!(
                    opened.as_ref().is_none_or(|opened| {
                        !opened.contains(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING)
                            && !opened.contains(OpenPoint::CONSTRUCTOR_TERMS_FINITE)
                    }),
                    "{name} strict: {opened:?}"
                );
            }
        }
    }

    /// Contrast to [`a_cycle_through_a_unit_constructor_at_an_apart_argument_stays_silent`]:
    /// the same cycle `Y = g(Y, a())` through a `g` that carries no `unit{}()` and heads no
    /// equation, in a text where no symbol carries `unit{}()` and no no-confusion sentence is
    /// written. It is refuted in a default run, which records kk:t396-ctor-attribute-alone's
    /// `constructors-unless-equated` (the sort writes no no junk) with
    /// kk:t710-ctor-terms-finite's `generated`; a strict run stops at both together. Where the
    /// sort writes its no junk, the run records `generated` alone: `g`'s injectivity and its
    /// distinctness from `a` and `k` hold under every reading of kk:t396 (its (4) and (11)),
    /// no sentence equating their terms (`ConstructorGround::ReadingFree`).
    #[test]
    fn a_cycle_through_a_constructor_heading_no_equation_is_refuted() {
        use crate::open_point::{
            CONSTRUCTOR_TERMS_GENERATED, CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, OpenPoints,
            ReadingMode,
        };
        let free = cycle_text("", "");
        let written_no_junk = cycle_text(
            "",
            r"axiom{} \or{SortS{}} (\exists{SortS{}} (X0:SortS{}, k{}(X0:SortS{})), a{}(), \exists{SortS{}} (X0:SortS{}, \exists{SortS{}} (X1:SortS{}, g{}(X0:SortS{}, X1:SortS{}))), \bottom{SortS{}}()) [constructor{}()]",
        );
        assert!(free.finite_constructor_heads(&sort()).is_none());
        assert!(written_no_junk.finite_constructor_heads(&sort()).is_some());
        let a = |definition: &BackendDefinition| {
            Term::application(
                definition.symbols()[&Name::from("a")].clone(),
                Vec::new(),
                Vec::new(),
            )
        };
        let mut both = vec![CONSTRUCTORS_UNLESS_EQUATED, CONSTRUCTOR_TERMS_GENERATED];
        both.sort();
        for arguments in [vec![var("Y"), a(&free)], vec![a(&free), var("Y")]] {
            assert_eq!(
                cycle_in(&free, "g", arguments.clone(), ReadingMode::Default),
                (true, both.clone(), None)
            );
            assert_eq!(
                cycle_in(&free, "g", arguments, ReadingMode::Strict),
                (
                    false,
                    Vec::new(),
                    OpenPoints::joint([
                        OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING,
                        OpenPoint::CONSTRUCTOR_TERMS_FINITE,
                    ])
                )
            );
        }
        assert_eq!(
            cycle_in(
                &written_no_junk,
                "g",
                vec![var("Y"), a(&written_no_junk)],
                ReadingMode::Default
            ),
            (true, vec![CONSTRUCTOR_TERMS_GENERATED], None)
        );
    }

    /// regression-new spec-rule-application def62: after `Y2 := X2 -Int 1` the deferred pair
    /// `incPos(Y2) ~ X2` becomes `X2 ~ incPos(X2 -Int 1)`, a cycle through a function symbol.
    /// Such an equation can hold, since a function application may denote any value of its
    /// sort, `X2`'s included (`incPos(X2 -Int 1)` evaluates to `X2`). It is no contradiction,
    /// and a substitution cannot bind `X2` to a term containing `X2`, so it stays an equality
    /// for evaluation to discharge. Only a cycle through free constructors alone is bottom: a
    /// value they build is never one of its own proper parts.
    #[test]
    fn retains_a_function_cycle_as_an_equality() {
        let cycle = function("f", vec![var("X")]);
        let result = unify_term_pairs(
            &definition(),
            Substitution::new(),
            [(var("X"), cycle.clone())],
        );

        let UnificationResult::Unified(result) = result else {
            panic!("a cycle through a function symbol is a predicate, not bottom: {result:?}");
        };
        assert!(result.substitution.is_empty(), "{result:?}");
        assert_eq!(result.constraints, [Predicate::Equals(var("X"), cycle)]);
    }

    /// An equation kept before a later pair binds one of its variables comes out under the final
    /// substitution: `f(X) = a` is kept, `X = b` then binds `X`, and the result states `f(b) = a`.
    #[test]
    fn states_kept_equations_under_the_final_substitution() {
        let a = constructor("a", Vec::new());
        let b = constructor("b", Vec::new());
        let result = unify_term_pairs(
            &definition(),
            Substitution::new(),
            [
                (function("f", vec![var("X")]), a.clone()),
                (var("X"), b.clone()),
            ],
        );
        let UnificationResult::Unified(result) = result else {
            panic!("an opaque function equation and a binding should unify: {result:?}");
        };
        assert_eq!(result.substitution[&variable("X")], b);
        assert_eq!(
            result.constraints,
            [Predicate::Equals(function("f", vec![b]), a)]
        );
    }

    #[test]
    fn decomposes_conjunctions_before_binding_variables() {
        // `a` and `b` are apart only by kk:t396's reading, which a default-mode run takes.
        let _scope =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        let a = constructor("a", Vec::new());
        let result = unify_term_pairs(
            &definition(),
            Substitution::new(),
            [(var("X"), Term::and(a.clone(), a.clone()))],
        );

        let UnificationResult::Unified(result) = result else {
            panic!("identical conjunction operands should unify");
        };
        assert_eq!(result.substitution[&variable("X")], a);

        assert!(matches!(
            unify_term_pairs(
                &definition(),
                Substitution::new(),
                [(
                    var("X"),
                    Term::and(constructor("a", Vec::new()), constructor("b", Vec::new()),),
                )],
            ),
            UnificationResult::Bottom(UnificationFailure::DifferentSymbols(_))
        ));
    }

    #[test]
    fn retains_opaque_function_equalities_as_constraints() {
        let left = function("left", vec![var("X")]);
        let right = function("right", vec![var("Y")]);

        let UnificationResult::Unified(result) = unify_term_pairs(
            &definition(),
            Substitution::new(),
            [(left.clone(), right.clone())],
        ) else {
            panic!("opaque functions should produce a constraint");
        };

        assert!(result.substitution.is_empty());
        assert_eq!(result.constraints, [Predicate::Equals(left, right)]);
    }

    /// `injective{}()` alone on a declared function licenses no decomposition and no clash: the
    /// registry row `injective-attribute-meaning` (kk:t493) does not reach the attribute at a
    /// function written without `anywhere{}()` (ruling a8, 2026-11-28), and krust reads nothing
    /// from it there; `f(a) = f(b)` implies `a = b` only if the attribute is read as
    /// injectivity, which krust does nowhere.
    /// Cause: `f` (`function`, `total`, `injective`) keeps every equation exactly as `g`, the same
    /// declaration without `injective`, does; `f(a) = f(b)` over two distinct constructors is
    /// neither decomposed nor refuted. Contrast: a free constructor `c` (kk:t396
    /// constructors-unless-equated, kk:t400 one-value) and a sort injection (injection injectivity)
    /// still decompose, and `c(a) = c(b)` is refuted.
    #[test]
    fn keeps_a_declared_injective_function_and_decomposes_constructors_and_injections() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} []
                sort SortSub{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                symbol a{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
                symbol b{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
                symbol c{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
                symbol f{}(SortS{}) : SortS{}
                    [function{}(), total{}(), injective{}()]
                symbol g{}(SortS{}) : SortS{}
                    [function{}(), total{}()]
                axiom{R} \exists{R}(Value:SortS{},
                    \equals{SortS{}, R}(Value:SortS{}, inj{SortSub{}, SortS{}}(From:SortSub{})))
                    [subsort{SortSub{}, SortS{}}()]
            endmodule []"#,
        )
        .expect("injective function definition should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("injective function definition should internalize");
        // The text writes no no-confusion sentence: `c(a) = c(b)` is refuted by kk:t396's
        // reading, which a default-mode run takes.
        let _scope =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        let unify = |left: &str, right: &str| {
            unify_term_pairs(
                &definition,
                Substitution::new(),
                [(
                    anywhere_term(&definition, left),
                    anywhere_term(&definition, right),
                )],
            )
        };
        let kept = |result: UnificationResult| {
            let UnificationResult::Unified(unified) = result else {
                panic!("the equation should be kept, neither decomposed nor refuted: {result:?}");
            };
            assert!(unified.substitution.is_empty(), "{unified:?}");
            assert_eq!(unified.constraints.len(), 1, "{unified:?}");
        };

        // Cause.
        kept(unify("f{}(X:SortS{})", "f{}(Y:SortS{})"));
        kept(unify("g{}(X:SortS{})", "g{}(Y:SortS{})"));
        kept(unify("f{}(a{}())", "f{}(b{}())"));
        kept(unify("g{}(a{}())", "g{}(b{}())"));

        // Contrast: a free constructor decomposes, and refutes at distinct constructor arguments.
        let UnificationResult::Unified(constructor) = unify("c{}(X:SortS{})", "c{}(Y:SortS{})")
        else {
            panic!("a free constructor should decompose c(X) = c(Y)");
        };
        assert_eq!(
            constructor.substitution,
            Substitution::from([(variable("X"), var("Y"))])
        );
        assert!(constructor.constraints.is_empty());
        assert!(matches!(
            unify("c{}(a{}())", "c{}(b{}())"),
            UnificationResult::Bottom(UnificationFailure::DifferentSymbols(_))
        ));
        // Contrast: a sort injection decomposes.
        let UnificationResult::Unified(injection) = unify(
            "inj{SortSub{}, SortS{}}(X:SortSub{})",
            "inj{SortSub{}, SortS{}}(Y:SortSub{})",
        ) else {
            panic!("a sort injection should decompose inj(X) = inj(Y)");
        };
        assert_eq!(injection.substitution.len(), 1, "{injection:?}");
        assert!(injection.constraints.is_empty());
    }

    #[test]
    fn binds_a_supersort_variable_to_the_injected_subsort_term() {
        let sub = Sort::simple("SortSub");
        let sup = Sort::simple("SortSup");
        let variable = Variable::new("Y", sup);
        let injected = Term::injection(sub, sup, Term::variable(Variable::new("X", sub)));
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} []
                sort SortSub{} []
                sort SortSup{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                axiom{R} \exists{R}(Value:SortSup{},
                    \equals{SortSup{}, R}(Value:SortSup{}, inj{SortSub{}, SortSup{}}(From:SortSub{})))
                    [subsort{SortSub{}, SortSup{}}()]
            endmodule []"#,
        )
        .expect("subsort definition should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("subsort definition should internalize");

        let UnificationResult::Unified(result) = unify_term_pairs(
            &definition,
            Substitution::new(),
            [(injected.clone(), Term::variable(variable.clone()))],
        ) else {
            panic!("a sort-aligned injection and supersort variable should unify");
        };

        assert_eq!(
            result.substitution,
            Substitution::from([(variable, injected)])
        );
        assert!(result.constraints.is_empty());
    }

    #[test]
    fn preserves_overlapping_incomparable_injections_as_an_equality() {
        let item = Sort::simple("SortItem");
        let left_sort = Sort::simple("SortLeft");
        let right_sort = Sort::simple("SortRight");
        let disjoint_sort = Sort::simple("SortDisjoint");
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} []
                sort SortItem{} []
                sort SortLeft{} []
                sort SortRight{} []
                sort SortCommon{} []
                sort SortDisjoint{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                axiom{R} \exists{R}(Value:SortItem{},
                    \equals{SortItem{}, R}(Value:SortItem{}, inj{SortLeft{}, SortItem{}}(From:SortLeft{})))
                    [subsort{SortLeft{}, SortItem{}}()]
                axiom{R} \exists{R}(Value:SortItem{},
                    \equals{SortItem{}, R}(Value:SortItem{}, inj{SortRight{}, SortItem{}}(From:SortRight{})))
                    [subsort{SortRight{}, SortItem{}}()]
                axiom{R} \exists{R}(Value:SortItem{},
                    \equals{SortItem{}, R}(Value:SortItem{}, inj{SortDisjoint{}, SortItem{}}(From:SortDisjoint{})))
                    [subsort{SortDisjoint{}, SortItem{}}()]
                axiom{R} \exists{R}(Value:SortLeft{},
                    \equals{SortLeft{}, R}(Value:SortLeft{}, inj{SortCommon{}, SortLeft{}}(From:SortCommon{})))
                    [subsort{SortCommon{}, SortLeft{}}()]
                axiom{R} \exists{R}(Value:SortRight{},
                    \equals{SortRight{}, R}(Value:SortRight{}, inj{SortCommon{}, SortRight{}}(From:SortCommon{})))
                    [subsort{SortCommon{}, SortRight{}}()]
            endmodule []"#,
        )
        .expect("overlapping subsort definition should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("overlapping subsort definition should internalize");

        let left = Term::injection(
            left_sort,
            item,
            Term::variable(Variable::new("LEFT", left_sort)),
        );
        let right = Term::injection(
            right_sort,
            item,
            Term::variable(Variable::new("RIGHT", right_sort)),
        );
        let separate = Term::injection(
            disjoint_sort,
            item,
            Term::variable(Variable::new("DISJOINT", disjoint_sort)),
        );

        let UnificationResult::Unified(result) = unify_term_pairs(
            &definition,
            Substitution::new(),
            [(left.clone(), right.clone())],
        ) else {
            panic!("overlapping injection sources should remain symbolic");
        };
        assert!(result.substitution.is_empty());
        assert_eq!(result.constraints, [Predicate::Equals(left.clone(), right)]);

        assert!(matches!(
            unify_term_pairs(&definition, Substitution::new(), [(left, separate)]),
            UnificationResult::Bottom(UnificationFailure::DifferentSorts(_, _))
        ));
    }

    /// `wrap` is an `anywhere` production (injective as kompile emits it today) with the
    /// equation `wrap(s(z)) = wrap(z)`, bound through `\in` as kompile emits it; `pair` is an
    /// `anywhere` production without equations; `f` is a declared function.
    fn anywhere_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortNat{} []
                sort SortAddress{} []
                symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol s{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
                axiom{R} \exists{R}(Val:SortNat{}, \equals{SortNat{}, R}(Val:SortNat{}, z{}())) []
                axiom{R} \exists{R}(Val:SortNat{}, \equals{SortNat{}, R}(Val:SortNat{}, s{}(K0:SortNat{}))) []
                symbol f{}(SortNat{}) : SortNat{} [function{}(), total{}(), no-evaluators{}()]
                symbol wrap{}(SortNat{}) : SortAddress{}
                    [anywhere{}(), functional{}(), injective{}()]
                symbol pair{}(SortNat{}, SortNat{}) : SortAddress{}
                    [anywhere{}(), functional{}(), injective{}(), no-evaluators{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(\in{SortNat{}, R}(X0:SortNat{}, s{}(z{}())), \top{R}())
                    ),
                    \equals{SortAddress{}, R}(
                        wrap{}(X0:SortNat{}),
                        \and{SortAddress{}}(wrap{}(z{}()), \top{SortAddress{}}())
                    )
                ) [label{}("collapse"), anywhere{}()]
            endmodule []"#,
        )
        .expect("anywhere definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    fn anywhere_term(definition: &BackendDefinition, source: &str) -> Term {
        definition
            .internalize_term(
                &k_rust_kore::kore::parser::parse_pattern(source).expect("term should parse"),
                &[],
            )
            .expect("term should internalize")
    }

    fn unify_anywhere(left: &str, right: &str) -> UnificationResult {
        let definition = anywhere_definition();
        let left = anywhere_term(&definition, left);
        let right = anywhere_term(&definition, right);
        unify_term_pairs(&definition, Substitution::new(), [(left, right)])
    }

    /// `X = z` makes `wrap(s(X))` equal to `wrap(z)` through the equation, so the pair must stay
    /// an equation rather than clash `s(X)` with `z`.
    #[test]
    fn keeps_an_anywhere_pair_an_equation_may_identify() {
        let left = "wrap{}(s{}(X:SortNat{}))";
        let right = "wrap{}(z{}())";
        let UnificationResult::Unified(result) = unify_anywhere(left, right) else {
            panic!(
                "an instance of wrap(s(X)) equals wrap(z): {:?}",
                unify_anywhere(left, right)
            );
        };
        let definition = anywhere_definition();
        assert!(result.substitution.is_empty(), "{result:?}");
        assert_eq!(
            result.constraints,
            [Predicate::Equals(
                anywhere_term(&definition, left),
                anywhere_term(&definition, right)
            )]
        );
    }

    /// No instance of `wrap(s(s(X)))` matches the equation `wrap(s(z))`, so every instance is a
    /// normal form distinct from `wrap(z)`.
    #[test]
    fn refutes_an_anywhere_pair_no_equation_reaches() {
        // `wrap` states its one value by `functional{}()` alone: its rigid normal forms are read
        // in a default run, which takes `functional-axiom` (outside every run they withhold,
        // ticket krust-load-claims-carry-readings).
        let _run = crate::open_point::default_run_taking_functional_axiom();
        assert!(matches!(
            unify_anywhere("wrap{}(s{}(s{}(X:SortNat{})))", "wrap{}(z{}())"),
            UnificationResult::Bottom(UnificationFailure::DifferentSymbols(_))
        ));
    }

    /// A ground application no equation reaches is refuted by the scan.
    #[test]
    fn refutes_ground_anywhere_applications_no_equation_reaches() {
        // As in `refutes_an_anywhere_pair_no_equation_reaches`.
        let _run = crate::open_point::default_run_taking_functional_axiom();
        assert!(matches!(
            unify_anywhere("wrap{}(s{}(s{}(z{}())))", "wrap{}(z{}())"),
            UnificationResult::Bottom(UnificationFailure::DifferentSymbols(_))
        ));
    }

    /// The ground `wrap(s(z))` is concrete after normalization but is the equation's redex, and
    /// equals `wrap(z)`: unification must not refute it, whether it arrives ground or is built
    /// by the unifier's own substitution (`X := s(z)` into `wrap(X)`).
    #[test]
    fn keeps_a_ground_anywhere_redex_an_equation() {
        // `s` and `z` are constructors kk:t400's reader's test selects, their F1 sentences
        // written, so binding `X` to `s(z)` rests on t400's `one-value`, which a default run
        // takes; outside every run it withholds and keeps `X = s(z)` an equation. The subject
        // here is the anywhere redex, not that count.
        let _scope =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        let result = unify_anywhere("wrap{}(s{}(z{}()))", "wrap{}(z{}())");
        let UnificationResult::Unified(unified) = &result else {
            panic!("wrap(s(z)) equals wrap(z): {result:?}");
        };
        assert_eq!(unified.constraints.len(), 1, "{result:?}");

        let definition = anywhere_definition();
        let pairs = [
            (
                anywhere_term(&definition, "X:SortNat{}"),
                anywhere_term(&definition, "s{}(z{}())"),
            ),
            (
                anywhere_term(&definition, "wrap{}(X:SortNat{})"),
                anywhere_term(&definition, "wrap{}(z{}())"),
            ),
        ];
        let result = unify_term_pairs(&definition, Substitution::new(), pairs);
        let UnificationResult::Unified(unified) = &result else {
            panic!("X = s(z) and wrap(X) = wrap(z) are satisfiable: {result:?}");
        };
        assert_eq!(unified.constraints.len(), 1, "{result:?}");
    }

    /// Instance-normal applications of an equal `anywhere` head decompose into their arguments.
    #[test]
    fn decomposes_instance_normal_anywhere_applications() {
        // As in `refutes_an_anywhere_pair_no_equation_reaches`, for `pair`.
        let _run = crate::open_point::default_run_taking_functional_axiom();
        let UnificationResult::Unified(result) = unify_anywhere(
            "pair{}(X:SortNat{}, s{}(s{}(Y:SortNat{})))",
            "pair{}(z{}(), s{}(s{}(z{}())))",
        ) else {
            panic!("pair has no equations and should decompose");
        };
        let definition = anywhere_definition();
        assert!(result.constraints.is_empty(), "{result:?}");
        assert_eq!(
            result.substitution[&Variable::new("X", Sort::simple("SortNat"))],
            anywhere_term(&definition, "z{}()")
        );
        assert_eq!(
            result.substitution[&Variable::new("Y", Sort::simple("SortNat"))],
            anywhere_term(&definition, "z{}()")
        );
        assert!(matches!(
            unify_anywhere(
                "pair{}(X:SortNat{}, z{}())",
                "pair{}(Y:SortNat{}, s{}(Y:SortNat{}))"
            ),
            UnificationResult::Bottom(UnificationFailure::DifferentSymbols(_))
        ));
    }

    /// A function argument is not instance-normal: `f(X)` may evaluate to `s(z)`, so neither
    /// `wrap(f(X))` nor `pair(f(X), z)` exposes its arguments to a clash.
    #[test]
    fn keeps_anywhere_pairs_over_function_arguments_as_equations() {
        for (left, right) in [
            ("wrap{}(f{}(X:SortNat{}))", "wrap{}(z{}())"),
            (
                "pair{}(f{}(X:SortNat{}), z{}())",
                "pair{}(z{}(), s{}(z{}()))",
            ),
        ] {
            let result = unify_anywhere(left, right);
            let UnificationResult::Unified(result) = &result else {
                panic!("{left} = {right} should stay an equation: {result:?}");
            };
            assert_eq!(result.constraints.len(), 1, "{result:?}");
        }
    }

    /// The declared `injective` on `wrap` is ignored: its equation matches the instance
    /// `X = s(z)`, so `wrap(X) = wrap(Y)` remains a constraint rather than `X = Y`.
    #[test]
    fn ignores_injective_on_an_anywhere_symbol() {
        let definition = anywhere_definition();
        let left = anywhere_term(&definition, "wrap{}(X:SortNat{})");
        let right = anywhere_term(&definition, "wrap{}(Y:SortNat{})");
        let UnificationResult::Unified(result) = unify_term_pairs(
            &definition,
            Substitution::new(),
            [(left.clone(), right.clone())],
        ) else {
            panic!("wrap(X) = wrap(Y) should stay an equation");
        };
        assert!(result.substitution.is_empty(), "{result:?}");
        assert_eq!(result.constraints, [Predicate::Equals(left, right)]);
    }

    #[test]
    fn keeps_constructor_pairs_unchanged_beside_anywhere_symbols() {
        // `s` and `z` are apart by kk:t396's reading alone, which a default-mode run takes;
        // `X := z` is a lone binding here, which asks nothing of t400's count (ruling a8, which
        // sites ask t400).
        let _scope =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        assert!(matches!(
            unify_anywhere("s{}(X:SortNat{})", "z{}()"),
            UnificationResult::Bottom(UnificationFailure::DifferentSymbols(_))
        ));
        let UnificationResult::Unified(result) = unify_anywhere("s{}(X:SortNat{})", "s{}(z{}())")
        else {
            panic!("s(X) = s(z) should unify");
        };
        assert!(result.constraints.is_empty(), "{result:?}");
        assert_eq!(result.substitution.len(), 1, "{result:?}");
    }

    #[test]
    fn rejects_distinct_constructors() {
        // No written sentence states `left` and `right` apart, and none equates them, so they
        // are apart in every reading of kk:t396 (t396 (4)) and nothing is read. Where one of
        // them is equated with a variable, the readings part there: a default-mode run takes
        // `constructors-unless-equated` and records it.
        for (equated, readings) in [
            (false, Vec::new()),
            (true, vec![crate::open_point::CONSTRUCTORS_UNLESS_EQUATED]),
        ] {
            let scope =
                crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
            let left = constructor("left", Vec::new());
            let right = if equated {
                equated_constructor("right", Vec::new())
            } else {
                constructor("right", Vec::new())
            };

            let result = unify_term_pairs(
                &definition(),
                Substitution::new(),
                [(left.clone(), right.clone())],
            );
            let UnificationResult::Bottom(UnificationFailure::DifferentSymbols(clash)) = result
            else {
                panic!("two free constructors with different names clash: {result:?}");
            };
            assert_eq!(clash.into_terms(), (left, right));
            assert_eq!(scope.readings(), readings, "{equated}");
        }
    }

    /// Two applications of one free constructor with different numbers of arguments are an
    /// ill-formed pair, not a clash of roots.
    #[test]
    fn reports_an_arity_mismatch_of_one_symbol() {
        let injective = {
            let mut symbol = Symbol::constructor("inj", vec![sort()], sort());
            symbol.attributes = symbol
                .attributes
                .clone()
                .with_declared_function(true)
                .with_injective(true);
            symbol
                .attributes
                .set_symbol_type(SymbolType::Function(FunctionType::Total));
            Arc::new(symbol)
        };
        let injective_application =
            |arguments| Term::application(injective.clone(), Vec::new(), arguments);
        let (left, right) = (
            constructor("f", vec![var("X")]),
            constructor("f", vec![var("Y"), var("Z")]),
        );
        assert_eq!(
            unify_term_pairs(
                &definition(),
                Substitution::new(),
                [(left.clone(), right.clone())]
            ),
            UnificationResult::Bottom(UnificationFailure::ArgumentLengthsDiffer(left, right))
        );
        // A function declared `injective` is never compared by its arguments (krust reads no
        // injectivity from the attribute, kk:t493), so the pair is not even read as ill-formed:
        // it keeps its equation.
        let (left, right) = (
            injective_application(vec![var("X")]),
            injective_application(vec![var("Y"), var("Z")]),
        );
        let result = unify_term_pairs(&definition(), Substitution::new(), [(left, right)]);
        let UnificationResult::Unified(unified) = result else {
            panic!("a function declared injective keeps its equation: {result:?}");
        };
        assert!(unified.substitution.is_empty());
        assert_eq!(unified.constraints.len(), 1);
    }

    /// `tag` is declared `constructor` and `anywhere`, `label` `constructor` and `macro`. An
    /// equation makes `tag(s(z))` equal `tag(z)` (a simplification, since an equation headed by
    /// a symbol declared constructor is otherwise rejected), and a macro application denotes a
    /// value the definition does not describe; neither symbol is free.
    fn unfree_constructor_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortNat{} []
                sort SortAddress{} []
                symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol s{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol tag{}(SortNat{}) : SortAddress{}
                    [constructor{}(), anywhere{}(), functional{}(), injective{}()]
                symbol label{}(SortNat{}) : SortAddress{}
                    [constructor{}(), functional{}(), injective{}(), macro{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(\in{SortNat{}, R}(X0:SortNat{}, s{}(z{}())), \top{R}())
                    ),
                    \equals{SortAddress{}, R}(
                        tag{}(X0:SortNat{}),
                        \and{SortAddress{}}(tag{}(z{}()), \top{SortAddress{}}())
                    )
                ) [label{}("collapse"), anywhere{}(), simplification{}()]
            endmodule []"#,
        )
        .expect("unfree constructor definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    fn unify_unfree(left: &str, right: &str) -> UnificationResult {
        let definition = unfree_constructor_definition();
        let left = anywhere_term(&definition, left);
        let right = anywhere_term(&definition, right);
        unify_term_pairs(&definition, Substitution::new(), [(left, right)])
    }

    /// B1: a `constructor` symbol that also carries `anywhere` is an equation head, so
    /// `tag(s(z)) = tag(z)`, which its equation makes true, stays an equation instead of being
    /// decomposed into the clash `s(z) = z`.
    #[test]
    fn keeps_an_anywhere_constructor_pair_an_equation() {
        let result = unify_unfree("tag{}(s{}(z{}()))", "tag{}(z{}())");
        let UnificationResult::Unified(unified) = &result else {
            panic!("tag(s(z)) equals tag(z) by the anywhere equation: {result:?}");
        };
        assert!(unified.substitution.is_empty(), "{result:?}");
        assert_eq!(unified.constraints.len(), 1, "{result:?}");
    }

    /// B2: a constructor-typed macro is residual, so `label(s(z)) = label(z)` stays an equation
    /// instead of being decomposed into the clash `s(z) = z`.
    #[test]
    fn keeps_a_constructor_macro_pair_an_equation() {
        let result = unify_unfree("label{}(s{}(z{}()))", "label{}(z{}())");
        let UnificationResult::Unified(unified) = &result else {
            panic!("label is not free, so its applications are not refuted: {result:?}");
        };
        assert!(unified.substitution.is_empty(), "{result:?}");
        assert_eq!(unified.constraints.len(), 1, "{result:?}");
    }

    fn uninterpreted_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} []
                symbol a{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
                symbol b{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
                symbol c{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
                symbol g{}(SortS{}, SortS{}) : SortS{} [functional{}()]
                axiom{R} \equals{SortS{}, R}(
                    g{}(X:SortS{}, Y:SortS{}), g{}(Y:SortS{}, X:SortS{})
                ) [comm{}()]
            endmodule []"#,
        )
        .expect("uninterpreted definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    /// Without injectivity, an equation between `g` applications does not imply an equation
    /// between their arguments, even when one argument pair consists of distinct constructors.
    #[test]
    fn keeps_an_uninterpreted_pair_without_an_argument_clash() {
        let definition = uninterpreted_definition();
        let left = anywhere_term(&definition, "g{}(a{}(), X:SortS{})");
        let right = anywhere_term(&definition, "g{}(g{}(a{}(), b{}()), c{}())");
        let result = unify_term_pairs(
            &definition,
            Substitution::new(),
            [(left.clone(), right.clone())],
        );
        let UnificationResult::Unified(unified) = result else {
            panic!("an uninterpreted root cannot justify an argument clash: {result:?}");
        };
        assert!(unified.substitution.is_empty());
        assert_eq!(unified.constraints, vec![Predicate::Equals(left, right)]);
    }

    #[test]
    fn an_identical_uninterpreted_pair_needs_no_constraint() {
        let definition = uninterpreted_definition();
        let term = anywhere_term(&definition, "g{}(a{}(), X:SortS{})");
        assert_eq!(
            unify_term_pairs(&definition, Substitution::new(), [(term.clone(), term)]),
            UnificationResult::Unified(Unification {
                substitution: Substitution::new(),
                constraints: Vec::new(),
            })
        );
    }

    /// An uninterpreted application may identify its argument with the whole application,
    /// so a variable occurrence through that root cannot certify a rigid cycle.
    #[test]
    fn keeps_an_uninterpreted_cycle_as_an_equation() {
        let definition = uninterpreted_definition();
        let left = anywhere_term(&definition, "X:SortS{}");
        let right = anywhere_term(&definition, "g{}(X:SortS{}, a{}())");
        let result = unify_term_pairs(
            &definition,
            Substitution::new(),
            [(left.clone(), right.clone())],
        );
        let UnificationResult::Unified(unified) = result else {
            panic!("an uninterpreted occurrence is not a rigid cycle: {result:?}");
        };
        assert!(unified.substitution.is_empty());
        assert_eq!(unified.constraints, vec![Predicate::Equals(left, right)]);
    }

    /// A hooked list sort over the hooked `SortInt`, and a list function with no equations.
    fn list_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortList{}
                    [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
                hooked-symbol listUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
                hooked-symbol listItem{}(SortInt{}) : SortList{} [function{}(), total{}(), hook{}("LIST.element")]
                hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{}
                    [function{}(), total{}(), hook{}("LIST.concat"), assoc{}(), unit{}(listUnit{}()), element{}(listItem{}())]
                symbol fl{}(SortInt{}) : SortList{} [function{}(), total{}(), no-evaluators{}()]
            endmodule []"#,
        )
        .expect("list definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    /// `listItem(e1) ... listItem(en)`, its elements written in order, `.List` for none.
    fn list_source(elements: &[&str]) -> String {
        match elements.split_last() {
            None => "listUnit{}()".to_owned(),
            Some((last, init)) => init
                .iter()
                .rev()
                .fold(format!("listItem{{}}({last})"), |tail, element| {
                    format!("listConcat{{}}(listItem{{}}({element}), {tail})")
                }),
        }
    }

    fn unify_lists(left: &str, right: &str) -> (BackendDefinition, Term, Term, UnificationResult) {
        let definition = list_definition();
        let left = anywhere_term(&definition, left);
        let right = anywhere_term(&definition, right);
        let result = unify_term_pairs(
            &definition,
            Substitution::new(),
            [(left.clone(), right.clone())],
        );
        (definition, left, right, result)
    }

    const ONE: &str = r#"\dv{SortInt{}}("1")"#;
    const TWO: &str = r#"\dv{SortInt{}}("2")"#;

    /// Two lists each written as their elements alone are sequences of known length: of one
    /// length they are equal exactly where their elements are, so the problem is the element
    /// problems', solved here by bindings with no constraint left.
    #[test]
    fn lists_of_one_known_length_unify_element_by_element() {
        let (definition, left, right, result) = unify_lists(
            &list_source(&["X:SortInt{}", ONE, "Z:SortInt{}"]),
            &list_source(&["A:SortInt{}", "B:SortInt{}", TWO]),
        );
        // Written without a middle, each side is a list of its elements alone.
        for side in [&left, &right] {
            assert!(
                matches!(side.kind(), TermKind::List { heads, rest: None, .. } if heads.len() == 3),
                "{side:?}"
            );
        }
        let UnificationResult::Unified(unified) = result else {
            panic!("two 3-element lists unify by their elements: {result:?}");
        };
        assert!(unified.constraints.is_empty(), "{unified:?}");
        assert_eq!(
            substitute(&left, &unified.substitution),
            substitute(&right, &unified.substitution)
        );
        assert_eq!(
            unified
                .substitution
                .get(&Variable::new("B", Sort::simple("SortInt"))),
            Some(&anywhere_term(&definition, ONE))
        );
        assert_eq!(
            unified
                .substitution
                .get(&Variable::new("Z", Sort::simple("SortInt"))),
            Some(&anywhere_term(&definition, TWO))
        );
    }

    /// Sequences of different lengths are never equal, whatever their elements: bottom. `.List`
    /// is the sequence of length 0. The contrast of one length is
    /// `lists_of_one_known_length_unify_element_by_element`.
    #[test]
    fn lists_of_different_known_lengths_are_bottom() {
        for (left, right) in [
            (vec!["X:SortInt{}"], vec!["A:SortInt{}", "B:SortInt{}"]),
            (vec![], vec!["A:SortInt{}"]),
            (
                vec!["X:SortInt{}", "Y:SortInt{}", ONE],
                vec![ONE, "B:SortInt{}"],
            ),
        ] {
            let (_, left_term, _, result) = unify_lists(&list_source(&left), &list_source(&right));
            if left.is_empty() {
                assert!(
                    matches!(left_term.kind(), TermKind::List { heads, rest: None, .. } if heads.is_empty()),
                    "{left_term:?}"
                );
            }
            assert!(
                matches!(
                    result,
                    UnificationResult::Bottom(UnificationFailure::DifferentValues(..))
                ),
                "{left:?} against {right:?}: {result:?}"
            );
        }
        let (_, _, _, empty) = unify_lists(&list_source(&[]), &list_source(&[]));
        assert!(matches!(empty, UnificationResult::Unified(_)), "{empty:?}");
    }

    /// Of one length, two lists whose elements at one position clash are bottom by that clash;
    /// the contrast with equal elements there is solved.
    #[test]
    fn lists_of_one_length_with_clashing_elements_are_bottom() {
        let (definition, _, _, result) = unify_lists(
            &list_source(&["X:SortInt{}", ONE]),
            &list_source(&["A:SortInt{}", TWO]),
        );
        assert_eq!(
            result,
            UnificationResult::Bottom(UnificationFailure::DifferentValues(
                anywhere_term(&definition, ONE),
                anywhere_term(&definition, TWO)
            ))
        );
        let (_, _, _, result) = unify_lists(
            &list_source(&["X:SortInt{}", ONE]),
            &list_source(&["A:SortInt{}", ONE]),
        );
        assert!(
            matches!(result, UnificationResult::Unified(_)),
            "{result:?}"
        );
    }

    /// A list with an opaque part (a variable of the list sort, a function application) has no
    /// known length, so the pair stays with the collection solvers; the contrast in which an
    /// element stands in its place is solved.
    #[test]
    fn a_list_with_an_opaque_part_stays_unsupported() {
        let right = list_source(&["A:SortInt{}", "B:SortInt{}", "C:SortInt{}"]);
        for opaque in ["L:SortList{}", "fl{}(Y:SortInt{})"] {
            let (_, _, _, result) = unify_lists(
                &format!("listConcat{{}}(listItem{{}}(X:SortInt{{}}), {opaque})"),
                &right,
            );
            assert!(
                matches!(result, UnificationResult::Unsupported { .. }),
                "{opaque}: {result:?}"
            );
        }
        let (_, _, _, result) = unify_lists(
            &format!(
                "listConcat{{}}(listItem{{}}(X:SortInt{{}}), {})",
                list_source(&["Y:SortInt{}", "W:SortInt{}"])
            ),
            &right,
        );
        assert!(
            matches!(result, UnificationResult::Unified(_)),
            "{result:?}"
        );
    }

    /// The step `Unifier::unify_one` took, after its variable and conjunction arms, at the
    /// integration base (`c11e4adb`): each arm as written there, with its `decomposable` and
    /// `rigid`, over the roles. One departure: two free-constructor roots of one symbol whose
    /// sort arguments differ only where a sort variable stands (`f{S}` against `f{SortInt}`)
    /// are unsupported, where the base refuted them as a clash. Some instance of the sort
    /// variable makes the two roots one root, so no clash refutes the pair; unifying it needs a
    /// sort substitution, which the unifier does not compute. Two equation-head applications of
    /// one symbol at different sort arguments keep their equation, as at the base: the unifier
    /// refutes no equation-head root and decomposes one only at equal sort arguments, so it
    /// asks no instance-normal evidence for such a pair and the root is open.
    fn transcribed_step(definition: &BackendDefinition, left: &Term, right: &Term) -> &'static str {
        let decomposable = |symbol: &Symbol| match symbol.attributes.head_role() {
            HeadRole::FreeConstructor => true,
            HeadRole::EquationHead => {
                definition.instance_normal(left).is_some()
                    && definition.instance_normal(right).is_some()
            }
            // Second departure: the base decomposed two applications of a function declared
            // `injective`, which reads the attribute as injectivity; krust reads no injectivity
            // from it (kk:t493 does not reach a function without `anywhere`, and its
            // unique-output beside `anywhere` states one value), so the pair keeps its equation.
            HeadRole::Function { .. } => false,
            HeadRole::Uninterpreted | HeadRole::Plain | HeadRole::Residual => false,
        };
        let rigid = |kind: &TermKind| match kind {
            TermKind::DomainValue { .. } | TermKind::Injection { .. } => true,
            TermKind::Application { symbol, .. } => {
                symbol.attributes.head_role() == HeadRole::FreeConstructor
            }
            _ => false,
        };
        let is_collection = |kind: &TermKind| {
            matches!(
                kind,
                TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. }
            )
        };
        match (left.kind(), right.kind()) {
            (TermKind::DomainValue { .. }, TermKind::DomainValue { .. }) => "domain values",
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
            ) if left_symbol.name == right_symbol.name
                && left_sorts == right_sorts
                && decomposable(left_symbol) =>
            {
                // `DifferentSymbols` at the base; `ArgumentLengthsDiffer` since CBC-02-T4.
                if left_arguments.len() != right_arguments.len() {
                    "argument lengths differ"
                } else {
                    "decompose"
                }
            }
            (
                TermKind::Application {
                    symbol: left_symbol,
                    sort_arguments: left_sorts,
                    ..
                },
                TermKind::Application {
                    symbol: right_symbol,
                    sort_arguments: right_sorts,
                    ..
                },
            ) if left_symbol.name == right_symbol.name
                && crate::matching::sort_list_relation(left_sorts, right_sorts)
                    == crate::matching::SortRelation::Open
                && left_symbol.attributes.head_role() == HeadRole::FreeConstructor =>
            {
                "unsupported"
            }
            (
                TermKind::Application {
                    symbol: left_symbol,
                    ..
                },
                TermKind::Application {
                    symbol: right_symbol,
                    ..
                },
            ) if left_symbol.attributes.head_role() == HeadRole::FreeConstructor
                && right_symbol.attributes.head_role() == HeadRole::FreeConstructor =>
            {
                "clash"
            }
            (TermKind::Injection { .. }, TermKind::Injection { .. }) => "injections",
            (left_kind, right_kind) if is_collection(left_kind) || is_collection(right_kind) => {
                "unsupported"
            }
            (left_kind, right_kind) if rigid(left_kind) && rigid(right_kind) => "clash",
            _ => "keep",
        }
    }

    /// The step the unifier takes now, by the same labels.
    fn policy_step(unifier: &Unifier<'_>, left: &Term, right: &Term) -> &'static str {
        match (left.kind(), right.kind()) {
            (TermKind::DomainValue { .. }, TermKind::DomainValue { .. }) => "domain values",
            (TermKind::Injection { .. }, TermKind::Injection { .. }) => "injections",
            _ => {
                let same_symbol = one_symbol(left, right).is_some();
                let (left_head, right_head) = unifier.classify(left, right, same_symbol);
                match unification_root_policy(left_head, right_head) {
                    UnifierStep::Decompose(_) => "decompose",
                    UnifierStep::ArgumentLengthsDiffer => "argument lengths differ",
                    UnifierStep::Refute(witness, _) => {
                        let clash = HeadClash::new(witness, left.clone(), right.clone());
                        assert_eq!(clash.into_terms(), (left.clone(), right.clone()));
                        "clash"
                    }
                    UnifierStep::Unsupported => "unsupported",
                    UnifierStep::Keep => "keep",
                }
            }
        }
    }

    /// Over the terms of the shared term generators, the unifier's root policy takes the step
    /// the integration base took for every pair that reaches it, the arity mismatch of one
    /// symbol now reported as such. The generated symbols are not declared by the definition,
    /// so an equation-head application is instance-normal exactly when its arguments are.
    /// B4 exempts an uninterpreted root from the transcription and requires its equation to stay.
    #[test]
    fn the_root_policy_takes_the_steps_of_the_arms_it_replaced() {
        use std::{cell::RefCell, collections::BTreeMap};

        use proptest::{
            prelude::*,
            test_runner::{Config, TestRunner},
        };

        use crate::tests::generators;

        let definition = anywhere_definition();
        let unifier = Unifier {
            definition: &definition,
            substitution: Substitution::new(),
            pending: VecDeque::new(),
            equations: Vec::new(),
            unsupported: Vec::new(),
            before_attribute_decomposition: None,
            decomposed: None,
            attribute_clash: None,
            default_silent: false,
        };
        let counts = RefCell::new(BTreeMap::<&'static str, usize>::new());
        let mut runner = TestRunner::new(Config {
            cases: 4096,
            ..Config::default()
        });
        runner
            .run(
                &(generators::term(), generators::term(), any::<bool>()),
                |(left, right, share)| {
                    // One symbol per name, as in a definition, and frequent pairs of one symbol.
                    let right = match (left.kind(), right.kind()) {
                        (
                            TermKind::Application { symbol, .. },
                            TermKind::Application {
                                symbol: other,
                                sort_arguments,
                                arguments,
                            },
                        ) if share || symbol.name == other.name => {
                            Term::application(symbol.clone(), *sort_arguments, arguments.clone())
                        }
                        _ => right,
                    };
                    // Pairs decided before the roots: equal or of different sorts, a
                    // conjunction or a variable on either side.
                    let before = |term: &Term| {
                        matches!(term.kind(), TermKind::Variable(_) | TermKind::And(..))
                    };
                    if left == right
                        || left.sort() != right.sort()
                        || before(&left)
                        || before(&right)
                    {
                        return Ok(());
                    }
                    let step = policy_step(&unifier, &left, &right);
                    let uninterpreted = |term: &Term| {
                        matches!(
                            term.kind(),
                            TermKind::Application { symbol, .. }
                                if matches!(symbol.attributes.head_role(), HeadRole::Uninterpreted | HeadRole::Plain)
                        )
                    };
                    if uninterpreted(&left) || uninterpreted(&right) {
                        // B4: no axiom individuates an uninterpreted root, so it cannot
                        // justify decomposition or a clash against any other root.
                        prop_assert_eq!(step, "keep");
                    } else {
                        prop_assert_eq!(step, transcribed_step(&definition, &left, &right));
                    }
                    *counts.borrow_mut().entry(step).or_default() += 1;
                    Ok(())
                },
            )
            .unwrap();
        let counts = counts.into_inner();
        for step in [
            "decompose",
            "argument lengths differ",
            "clash",
            "unsupported",
            "keep",
        ] {
            assert!(counts.contains_key(step), "no case took {step}: {counts:?}");
        }
    }
}
