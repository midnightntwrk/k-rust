//! The validator of ceil claims at heads no hook carries (ruling a8 Q49, Q-M1, Q-M3).
//!
//! A ceil equation `\ceil(f(X1, ..., Xn)) = \top [simplification]` at a function `f` the text
//! defines by equations is a claim (kk:t217-simp-ens), outside the text's theory: no reading
//! trusts it, and a false claim is no basis. It passes [`super::ceil_claim_gate`] only where this
//! module proves it from `f`'s own equations, axioms of the text. `f(a1, ..., an)` denotes at an
//! instance where some equation of `f` applies and its right side denotes there (the equation
//! states that its two sides are equal where its `requires` holds), so the proof has these
//! obligations, each shown or the claim is withheld:
//!
//! 1. Coverage: at every instance some equation applies. The cases are
//!    [`BackendDefinition::equation_cases_covered`]'s over the claim's left side: a catch-all
//!    equation, an implied `requires`, guards over hooked sorts that cover, one case per
//!    constructor, or the list shapes, every list being the empty one or an element followed by a
//!    list (kk:t405-hook-attribute (D), kk:t34-collection-values). A cover that rests on the
//!    attribute `constructor{}()` alone is not taken here (it would need kk:t396's reading).
//! 2. Each case's right side denotes at the case's instances, under the equation's `requires`
//!    and, for a catch-all equation, the facts that no higher equation applies: the existence
//!    walk ([`super::right_side_left_owing`]) with the case's facts, its own partial calls shown by
//!    a further split over their equations ([`BackendDefinition::split_case_defined`]); what the
//!    walk leaves at `f` itself is a recursive call, step 3. The walk's left side is the case's
//!    first argument, which denotes: it equals the value of the claim's element variable there.
//! 3. Well-founded recursion: every recursive call `f(b1, ..., bn)` the walk leaves is at
//!    arguments that denote, and at one argument position, the same for every call, strictly
//!    smaller than the case's instance. Two orders are taken:
//!    - the length of a finite sequence: the case binds the claim's list variable to one element
//!      or more followed by a rest `L`, and the call's argument there is `L`. Induction on that
//!      length is valid because the list sort's values are the finite sequences
//!      (kk:t405-hook-attribute (D)), and records nothing;
//!    - the depth of a constructor term, only where the cases are one per constructor of the
//!      variable's sort, by a written no-junk sentence ([`super::CaseCover::Constructors`],
//!      not on the attribute alone): the case binds the variable to `c(Y1, ..., Yk)` at a free
//!      constructor `c`, and the call's argument there is one of the `Yi`. Take an element `x`
//!      and a finite constructor term `t = c(t1, ..., tk)` of least depth that denotes it; the
//!      case of `c` applies at `x` with `Yi` the value of `ti`, whose least depth is below
//!      `t`'s, so the induction hypothesis reaches the call. That every element is the value of
//!      a finite constructor term is kk:t710-ctor-terms-finite's `generated` (under `one-step`
//!      an element `e = s(e)` may exist, and the order is not well founded), so the proof rests
//!      on it ([`Induction::generated`]). The descent also rests on the no confusion of each
//!      constructor it passes, the ground of its decomposition
//!      ([`ConstructorGround::of_decomposition`]): a written sentence or no reading states it,
//!      or kk:t396-ctor-attribute-alone's default does ([`ConstructorGround::AttributeOnly`]);
//!      where that default states nothing ([`ConstructorGround::DefaultStatesNothing`]) the
//!      claim is withheld;
//!    - the integers bounded below: the case's facts imply that the instance's argument there is
//!      at least a literal `k` they write, and that the call's argument there is strictly below
//!      it ([`below_at_integer_bound`]). A chain descending by `y < x ∧ k <= x` is finite, the
//!      sort's values being the integers (kk:t405-hook-attribute (D)), and records nothing.
//!
//!    Any other recursion is withheld.
//! 4. Readings: the proof's walk takes none. The walk runs reading-free; a walk that answered an
//!    open point, rested on a reading of the load or on kk:t397's `functional-axiom`, met a stop,
//!    or applied anything but an axiom of the text
//!    ([`BackendDefinition::applied_beyond_axioms`]) shows nothing, and the claim is withheld.
//!    What the induction rests on ([`Induction`]) is not asked here, where no scope answers:
//!    the gate carries it ([`super::CeilClaimGate::Validated`]) and every site that applies the
//!    claim asks it in its own scope ([`Induction::read`]), so a run records exactly the
//!    readings of the claims it applied (Q56), and a strict run stops where it would apply one.
//!
//! No claim is used in a proof, this one included: while a validation runs, every claim at a
//! head no hook carries is withheld at every site ([`VALIDATING`]), so the proof cannot rest on
//! itself or on another unproved claim, and its result does not depend on which site asked
//! first.

use std::cell::Cell;
use std::collections::BTreeSet;

use super::{
    BackendDefinition, CaseCover, Predicate, Requires, RewriteRule, RuleRhs, SPLIT_DEPTH,
    SplitCase, SplitUse, Term, TermKind, collecting_claims, distinct_element_variables,
    right_side_left_owing, substitute,
};
use crate::term::head::ConstructorGround;

thread_local! {
    /// Whether a validation runs on this thread: every claim at a head no hook carries is then
    /// withheld ([`validated`]).
    static VALIDATING: Cell<bool> = const { Cell::new(false) };
}

/// What a validated claim's induction rests on beyond its head's equations (obligation 3), asked
/// where the claim is applied ([`Self::read`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Induction {
    /// Whether the proof descends through constructor terms, which rests on
    /// kk:t710-ctor-terms-finite's `generated`. `false` where no call recurs or the descent is
    /// along a list (kk:t405-hook-attribute (D), no reading).
    pub(crate) generated: bool,
    /// The weakest ground of the no confusion of the constructors the descent passes
    /// ([`ConstructorGround::of_decomposition`], [`ConstructorGround::weakest`]); `None` where it
    /// passes none.
    pub(crate) ground: Option<ConstructorGround>,
}

impl Induction {
    /// An induction that rests on no reading: no recursive call, or a descent along a list.
    const READING_FREE: Self = Self {
        generated: false,
        ground: None,
    };

    /// Whether the work's scope takes what the induction rests on, asking each: `generated`
    /// ([`crate::open_point::CONSTRUCTOR_TERMS_GENERATED`]) and the constructors' ground
    /// ([`ConstructorGround::separates`]). A default-mode run records them, a strict run stops
    /// at the first, and work no run answers withholds. An induction that rests on nothing asks
    /// nothing.
    pub(crate) fn read(self) -> bool {
        use crate::open_point::{Answer, CONSTRUCTOR_TERMS_GENERATED, OpenPoint, answer};
        if self.generated
            && answer(
                OpenPoint::CONSTRUCTOR_TERMS_FINITE,
                &[CONSTRUCTOR_TERMS_GENERATED],
            ) != Answer::Read
        {
            return false;
        }
        ConstructorGround::separates(self.ground)
    }
}

/// What the induction of the ceil claim `claim`, at a head no hook carries, rests on, where its
/// head's equations prove it (the module's obligations); `None` where they are not shown to,
/// and while another validation runs on this thread.
pub(super) fn validated(definition: &BackendDefinition, claim: &RewriteRule) -> Option<Induction> {
    if VALIDATING.get() {
        return None;
    }
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            VALIDATING.set(false);
        }
    }
    VALIDATING.set(true);
    let _restore = Restore;
    let arity = claim_arity(claim)?;
    let answered = crate::open_point::rested_mark();
    let (((proof, coverage), stops), claims) = collecting_claims(|| {
        crate::path_facts::discarded(|| {
            crate::stop::detached(|| {
                crate::confluence::budgeted(|| {
                    crate::coverage::suspend(|| {
                        crate::coverage::collect(|| {
                            crate::open_point::reading_free(|| {
                                crate::evaluation::with_evaluation(
                                    crate::evaluation::EvaluationMode::Proof,
                                    || prove(definition, claim, arity),
                                )
                            })
                        })
                    })
                })
            })
        })
    });
    if stops.any()
        || answered.answered_otherwise_besides(claims.answered)
        || answered.rested()
        || answered.rested_on_functional_axiom()
        || !claims.pending.is_empty()
        || claims.functional_axiom
    {
        return None;
    }
    let (mut applied, induction) = proof?;
    applied.extend(coverage.applied);
    definition
        .applied_beyond_axioms(claim, &applied)
        .is_none()
        .then_some(induction)
}

/// The arity of the claim's head where the claim has the shape the validator reads: its left
/// side an application of a function the text defines by equations (computed, no hook) at
/// distinct element variables, one or more; its right side `\top`; no `requires` or `ensures`
/// beyond `\top`; no open literal and no reading of its K text.
fn claim_arity(claim: &RewriteRule) -> Option<usize> {
    let TermKind::Application {
        symbol, arguments, ..
    } = claim.lhs.kind()
    else {
        return None;
    };
    let top = match &claim.rhs {
        RuleRhs::Top => true,
        RuleRhs::Predicates(predicates) => predicates.iter().all(|p| *p == Predicate::True),
        RuleRhs::Term(_) | RuleRhs::Disjunction(_) | RuleRhs::Bottom => false,
    };
    (top && symbol.attributes.is_computed()
        && symbol.attributes.hook.is_none()
        && !arguments.is_empty()
        && distinct_element_variables(arguments)
        && claim.requires.iter().all(|p| *p == Predicate::True)
        && claim.ensures.iter().all(|p| *p == Predicate::True)
        && claim.computed_attributes.open_literals.is_empty()
        && !claim.attributes.rests_on_readings())
    .then_some(arguments.len())
}

/// The proof of obligations 1 to 3 over the claim's left side: the ids of the equations the
/// further splits used and what the induction rests on, where every case is shown; `None`
/// otherwise.
fn prove(
    definition: &BackendDefinition,
    claim: &RewriteRule,
    arity: usize,
) -> Option<(BTreeSet<String>, Induction)> {
    let scope: crate::term::Variables = claim.lhs.attributes().variables.iter().cloned().collect();
    let (cases, cover) = definition.equation_cases_covered(&claim.lhs, &scope, &[])?;
    if cover.attribute_no_junk() {
        return None;
    }
    let mut ids = BTreeSet::new();
    // The recursive calls the walks leave, each beside the instance of its case and the case's
    // facts.
    let mut recursive: Vec<(Term, Term, Vec<Predicate>)> = Vec::new();
    for case in &cases {
        let instance = substitute(&claim.lhs, &case.substitution);
        let TermKind::Application { arguments, .. } = instance.kind() else {
            return None;
        };
        let mut facts = case.requires.clone();
        if let Some(higher) = &case.passed_over {
            facts.extend(definition.passed_over_facts(&instance, higher));
        }
        let leaf = RewriteRule {
            lhs: arguments.first()?.clone(),
            rhs: RuleRhs::Term(case.value.clone()),
            requires: crate::condition::Condition::new(facts.clone()),
            ensures: crate::condition::Condition::default(),
            ..claim.clone()
        };
        let owed = right_side_left_owing(definition, &leaf, &case.value, Requires::Holds).ok()?;
        for obligation in owed {
            let Predicate::Ceil(subject) = obligation else {
                return None;
            };
            if same_head(&subject, &claim.lhs) {
                recursive.push((instance.clone(), subject, facts.clone()));
                continue;
            }
            let mut used = SplitUse::default();
            let start = SplitCase {
                lhs: leaf.lhs.clone(),
                subject,
                facts: facts.clone(),
                passed_over: Vec::new(),
            };
            if !definition.split_case_defined(&leaf, start, SPLIT_DEPTH, &mut used)
                || used.attribute_no_junk
            {
                return None;
            }
            ids.extend(used.ids);
        }
    }
    let along_list = recursive.is_empty()
        || (0..arity).any(|position| {
            recursive
                .iter()
                .all(|(instance, call, _)| shorter_list_at(instance, call, position))
        });
    let along_integers = || {
        (0..arity).any(|position| {
            recursive.iter().all(|(instance, call, facts)| {
                below_at_integer_bound(definition, instance, call, facts, position)
            })
        })
    };
    if along_list || along_integers() {
        return Some((ids, Induction::READING_FREE));
    }
    // The cases are one per constructor of the variable's sort by a written no-junk sentence
    // (the attribute's cover was set aside above): only there is a case at every constructor
    // the least-depth term of an element may have.
    if !matches!(cover, CaseCover::Constructors { .. }) {
        return None;
    }
    let ground = (0..arity).find_map(|position| {
        recursive
            .iter()
            .try_fold(None, |ground, (instance, call, _)| {
                let next = subterm_at(instance, call, position)?;
                Some(ConstructorGround::weakest(ground, Some(next)))
            })
    })?;
    // Where kk:t396's default states nothing of a constructor's no confusion, the claim is
    // withheld; no other ground arises of a decomposition.
    if !matches!(
        ground,
        Some(
            ConstructorGround::WrittenAxiom
                | ConstructorGround::ReadingFree
                | ConstructorGround::AttributeOnly
        )
    ) {
        return None;
    }
    Some((
        ids,
        Induction {
            generated: true,
            ground,
        },
    ))
}

/// Whether the recursive call `call` is below the case's `instance` along the integers bounded
/// below at `position`, under the case's `facts`: every argument of the call owes nothing (as in
/// [`shorter_list_at`]), the facts imply that the instance's argument there is at least a
/// literal `k` written in them, and that the call's argument there is strictly below the
/// instance's, both by the integer readers (`confluence::conditions::implied_by_integers`) over
/// comparisons the definition declares with their hooks ([`super::int_at_least`],
/// [`super::int_comparison`]: `None`, and so false, where the argument is not of a sort hooked
/// `INT.Int`). The relation `y < x ∧ k <= x` on the integers is well founded: a chain descending
/// by it is strictly decreasing and, but for its last element, at least `k`, so finite. The sort's
/// values being the integers is kk:t405-hook-attribute (D), and the induction records nothing.
fn below_at_integer_bound(
    definition: &BackendDefinition,
    instance: &Term,
    call: &Term,
    facts: &[Predicate],
    position: usize,
) -> bool {
    let (
        TermKind::Application {
            arguments: bound, ..
        },
        TermKind::Application {
            arguments: called, ..
        },
    ) = (instance.kind(), call.kind())
    else {
        return false;
    };
    if bound.len() != called.len()
        || !called
            .iter()
            .all(|argument| argument.attributes().ceil_free())
    {
        return false;
    }
    let (Some(bound), Some(called)) = (bound.get(position), called.get(position)) else {
        return false;
    };
    let implied = |predicate: &Predicate| {
        crate::confluence::conditions::implied_by_integers(definition, facts, predicate)
    };
    if !super::int_comparison(definition, "INT.lt", called, bound).is_some_and(|p| implied(&p)) {
        return false;
    }
    let mut literals = BTreeSet::new();
    for fact in facts {
        fact_literals(fact, &bound.sort(), &mut literals);
    }
    literals.iter().any(|k| {
        super::int_at_least(definition, bound, k).is_some_and(|at_least| implied(&at_least))
    })
}

/// The domain values of sort `sort` written in `fact`, beneath its applications and conjunctions
/// ([`below_at_integer_bound`]'s candidate bounds).
fn fact_literals(fact: &Predicate, sort: &crate::term::Sort, literals: &mut BTreeSet<String>) {
    fn term_literals(term: &Term, sort: &crate::term::Sort, literals: &mut BTreeSet<String>) {
        match term.kind() {
            TermKind::DomainValue { sort: of, value } if of == sort => {
                if let Ok(text) = value.as_utf8() {
                    literals.insert(text.to_owned());
                }
            }
            TermKind::Application { arguments, .. } => {
                for argument in arguments {
                    term_literals(argument, sort, literals);
                }
            }
            _ => {}
        }
    }
    match fact {
        Predicate::Term(term) => term_literals(term, sort, literals),
        Predicate::Equals(left, right) => {
            term_literals(left, sort, literals);
            term_literals(right, sort, literals);
        }
        Predicate::And(facts) => {
            for fact in facts.iter() {
                fact_literals(fact, sort, literals);
            }
        }
        _ => {}
    }
}

/// The ground of the decomposition of the free constructor at which the recursive call `call`
/// descends below the case's `instance` at `position`, where it does: every argument of the call
/// owes nothing (as in [`shorter_list_at`]), the instance's argument there is an application of
/// a free constructor `c(Y1, ..., Yk)`, and the call's argument there is a variable among the
/// `Yi` (a proper subterm, obligation 3's constructor-term depth).
fn subterm_at(instance: &Term, call: &Term, position: usize) -> Option<ConstructorGround> {
    let (
        TermKind::Application {
            arguments: bound, ..
        },
        TermKind::Application {
            arguments: called, ..
        },
    ) = (instance.kind(), call.kind())
    else {
        return None;
    };
    if bound.len() != called.len()
        || !called
            .iter()
            .all(|argument| argument.attributes().ceil_free())
    {
        return None;
    }
    let (bound, called) = (bound.get(position)?, called.get(position)?);
    let TermKind::Application {
        symbol, arguments, ..
    } = bound.kind()
    else {
        return None;
    };
    (symbol.attributes.head_role() == crate::term::HeadRole::FreeConstructor
        && matches!(called.kind(), TermKind::Variable(_))
        && arguments.contains(called))
    .then(|| ConstructorGround::of_decomposition(symbol))
}

/// Whether `term` is an application of the head of `lhs`.
fn same_head(term: &Term, lhs: &Term) -> bool {
    match (term.kind(), lhs.kind()) {
        (TermKind::Application { symbol, .. }, TermKind::Application { symbol: head, .. }) => {
            symbol.name == head.name
        }
        _ => false,
    }
}

/// Whether the recursive call `call` is below the case's `instance` by the length of a finite
/// sequence at `position`: every argument of the call owes nothing (each denotes, so the
/// induction hypothesis, stated at every element, reaches the call), and the instance's
/// argument there is a list of one element or more followed by a rest variable, which is the
/// call's argument there. The rest is a finite sequence strictly shorter than the list
/// (kk:t405-hook-attribute (D), kk:t34-collection-values).
fn shorter_list_at(instance: &Term, call: &Term, position: usize) -> bool {
    let (
        TermKind::Application {
            arguments: bound, ..
        },
        TermKind::Application {
            arguments: called, ..
        },
    ) = (instance.kind(), call.kind())
    else {
        return false;
    };
    if bound.len() != called.len()
        || !called
            .iter()
            .all(|argument| argument.attributes().ceil_free())
    {
        return false;
    }
    let (Some(bound), Some(called)) = (bound.get(position), called.get(position)) else {
        return false;
    };
    let TermKind::List { heads, rest, .. } = bound.kind() else {
        return false;
    };
    matches!(rest, Some((rest, tails))
        if heads.len() + tails.len() > 0
            && matches!(rest.kind(), TermKind::Variable(_))
            && rest == called)
}
