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
//!    list (kk:t405-hook-attribute (D), kk:t34-collection-values). One case per constructor
//!    covers by a written no-junk sentence of the sort, which asks nothing, or by the attribute
//!    `constructor{}()` alone, which states the no junk only under kk:t396-ctor-attribute-alone's
//!    default `constructors-unless-equated` (ruling a8 Q-CV3): the proof then rests on it
//!    ([`Proof::no_junk_attribute`]), as it does where a further split of step 2 covers so. That
//!    cover is complete only at a sort whose elements are built from its constructors alone, no
//!    injection, domain value, sort parameter or hook beside them
//!    ([`BackendDefinition::equation_cases_covered`]'s `sort_constructors`).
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
//!    - the structure of a finite constructor term, only where the cases are one per constructor
//!      of the variable's sort ([`super::CaseCover::Constructors`]): the case binds the variable
//!      to `c(Y1, ..., Yk)` at a free constructor `c`, and the call's argument there is one of
//!      the `Yi`. The induction runs on terms, not on elements: every element `v` is in the
//!      value of some finite term `t` of the sort's constructors, and by induction on `t`, `f`
//!      denotes at every element of its value. Where `t = c(t1, ..., tk)`, `v` is in
//!      `c(a1, ..., ak)` with each `ai` in the value of `ti`; the case of `c` applies at `v`
//!      with `Yi = ai` (its equation holds at every instance), and the hypothesis at `ti`
//!      reaches the call. The step uses only the theory's equations, and induction on the
//!      terms is well founded with no order on elements, so it consumes no confusion of the
//!      constructors (ruling a8 Q-CV3). That every element is in the value of a finite
//!      constructor term is kk:t710-ctor-terms-finite's `generated` (under `one-step` an
//!      element `e = s(e)` may exist and be in no such value), so the proof rests on it
//!      ([`Proof::generated`]);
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
//!    What the cover and the induction rest on ([`Proof`]) is not asked here, where no scope
//!    answers: the gate carries it ([`super::CeilClaimGate::Validated`]) and every site that
//!    applies the claim asks it in its own scope ([`Proof::read`]), so a run records exactly the
//!    readings of the claims it applied (Q56), and a strict run stops where it would apply one,
//!    at every point the proof needs together.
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

thread_local! {
    /// Whether a validation runs on this thread: every claim at a head no hook carries is then
    /// withheld ([`validated`]).
    static VALIDATING: Cell<bool> = const { Cell::new(false) };
}

/// What a validated claim's proof rests on beyond its head's equations (obligations 1 to 3),
/// asked where the claim is applied ([`Self::read`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Proof {
    /// Whether a cover of one case per constructor rests on the attribute `constructor{}()`
    /// alone, no written no-junk sentence of the sort stating it (obligation 1, or a further
    /// split of obligation 2): kk:t396-ctor-attribute-alone's `constructors-unless-equated`.
    pub(crate) no_junk_attribute: bool,
    /// Whether the induction descends through constructor terms, which rests on
    /// kk:t710-ctor-terms-finite's `generated`. `false` where no call recurs or the descent is
    /// along a list or the integers (kk:t405-hook-attribute (D), no reading).
    pub(crate) generated: bool,
}

impl Proof {
    /// Whether the work's scope takes what the proof rests on, asking each point it needs:
    /// kk:t396's `constructors-unless-equated`
    /// ([`crate::open_point::CONSTRUCTORS_UNLESS_EQUATED`]) and kk:t710's `generated`
    /// ([`crate::open_point::CONSTRUCTOR_TERMS_GENERATED`]). The proof needs both together, so
    /// they are asked as one: a default-mode run records each, a strict run stops once, at the
    /// joint set of the points it does not take
    /// ([`crate::open_point::PendingReads::stop_jointly`]), and work no run answers withholds.
    /// A proof that rests on nothing asks nothing.
    pub(crate) fn read(self) -> bool {
        use crate::open_point::{
            Answer, CONSTRUCTOR_TERMS_GENERATED, CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, answer,
            provisionally,
        };
        // Both points are asked, whatever the first gives, so a strict run stops at them together.
        let (taken, asks) = provisionally(|| {
            let no_junk = !self.no_junk_attribute
                || answer(
                    OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING,
                    &[CONSTRUCTORS_UNLESS_EQUATED],
                ) == Answer::Read;
            let generated = !self.generated
                || answer(
                    OpenPoint::CONSTRUCTOR_TERMS_FINITE,
                    &[CONSTRUCTOR_TERMS_GENERATED],
                ) == Answer::Read;
            no_junk && generated
        });
        !asks.stop_jointly() && asks.record() && taken
    }
}

/// What the proof of the ceil claim `claim`, at a head no hook carries, rests on, where its
/// head's equations prove it (the module's obligations); `None` where they are not shown to,
/// and while another validation runs on this thread.
pub(super) fn validated(definition: &BackendDefinition, claim: &RewriteRule) -> Option<Proof> {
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
    if crate::coverage::collecting_telemetry() {
        let mut tie_ids: Vec<String> = coverage
            .applied
            .iter()
            .chain(coverage.matched.iter())
            .chain(coverage.tie_matched.iter())
            .chain(proof.iter().flat_map(|(ids, _)| ids.iter()))
            .cloned()
            .collect();
        tie_ids.sort();
        tie_ids.dedup();
        crate::coverage::note_tie_matched_many(&tie_ids);
        let def_syms: Vec<String> = coverage.definedness_trusted.iter().cloned().collect();
        crate::coverage::note_definedness_trusted_many(&def_syms);
    }
    if stops.any()
        || answered.answered_otherwise_besides(claims.answered)
        || answered.rested()
        || answered.rested_on_functional_axiom()
        || !claims.pending.is_empty()
        || claims.functional_axiom
    {
        return None;
    }
    let (mut applied, rests_on) = proof?;
    applied.extend(coverage.applied);
    definition
        .applied_beyond_axioms(claim, &applied)
        .is_none()
        .then_some(rests_on)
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
/// further splits used and what the proof rests on, where every case is shown; `None`
/// otherwise.
fn prove(
    definition: &BackendDefinition,
    claim: &RewriteRule,
    arity: usize,
) -> Option<(BTreeSet<String>, Proof)> {
    let scope: crate::term::Variables = claim.lhs.attributes().variables.iter().cloned().collect();
    let (cases, cover) = definition.equation_cases_covered(&claim.lhs, &scope, &[])?;
    let mut no_junk_attribute = cover.attribute_no_junk();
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
            if !definition.split_case_defined(&leaf, start, SPLIT_DEPTH, &mut used) {
                return None;
            }
            no_junk_attribute |= used.attribute_no_junk;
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
        return Some((
            ids,
            Proof {
                no_junk_attribute,
                generated: false,
            },
        ));
    }
    // The cases are one per constructor of the variable's sort: only there is a case at every
    // constructor a finite term's root may be. The induction on terms consumes no confusion of
    // the constructors (the module's obligation 3), so no ground of their decomposition is read.
    if !matches!(cover, CaseCover::Constructors { .. })
        || !(0..arity).any(|position| {
            recursive
                .iter()
                .all(|(instance, call, _)| subterm_at(instance, call, position))
        })
    {
        return None;
    }
    Some((
        ids,
        Proof {
            no_junk_attribute,
            generated: true,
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
            .all(|argument| argument.ceil_free())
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

/// Whether the recursive call `call` descends below the case's `instance` at `position` through
/// a constructor term: every argument of the call owes nothing (as in [`shorter_list_at`]), the
/// instance's argument there is an application of a free constructor `c(Y1, ..., Yk)`, and the
/// call's argument there is a variable among the `Yi` (obligation 3's induction on terms).
fn subterm_at(instance: &Term, call: &Term, position: usize) -> bool {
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
            .all(|argument| argument.ceil_free())
    {
        return false;
    }
    let (Some(bound), Some(called)) = (bound.get(position), called.get(position)) else {
        return false;
    };
    let TermKind::Application {
        symbol, arguments, ..
    } = bound.kind()
    else {
        return false;
    };
    symbol.attributes.head_role() == crate::term::HeadRole::FreeConstructor
        && matches!(called.kind(), TermKind::Variable(_))
        && arguments.contains(called)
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
            .all(|argument| argument.ceil_free())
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
