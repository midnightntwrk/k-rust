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
//!    smaller than the case's instance. The order taken is the length of a finite sequence: the
//!    case binds the claim's list variable to one element or more followed by a rest `L`, and
//!    the call's argument there is `L`. Induction on that length is valid because the list
//!    sort's values are the finite sequences (kk:t405-hook-attribute (D)), and records nothing.
//!    Structural induction over constructor terms (which would record kk:t710-ctor-terms-finite's
//!    `generated`) and integer measures are not made yet: such a claim is withheld.
//! 4. Readings: the proof takes none. The walk runs reading-free; a walk that answered an open
//!    point, rested on a reading of the load or on kk:t397's `functional-axiom`, met a stop, or
//!    applied anything but an axiom of the text ([`BackendDefinition::applied_beyond_axioms`])
//!    shows nothing, and the claim is withheld.
//!
//! No claim is used in a proof, this one included: while a validation runs, every claim at a
//! head no hook carries is withheld at every site ([`VALIDATING`]), so the proof cannot rest on
//! itself or on another unproved claim, and its result does not depend on which site asked
//! first.

use std::cell::Cell;
use std::collections::BTreeSet;

use super::{
    BackendDefinition, Predicate, Requires, RewriteRule, RuleRhs, SPLIT_DEPTH, SplitCase, SplitUse,
    Term, TermKind, collecting_claims, distinct_element_variables, right_side_left_owing,
    substitute,
};

thread_local! {
    /// Whether a validation runs on this thread: every claim at a head no hook carries is then
    /// withheld ([`validated`]).
    static VALIDATING: Cell<bool> = const { Cell::new(false) };
}

/// Whether the ceil claim `claim`, at a head no hook carries, is proved by its head's equations
/// (the module's obligations). `false` while another validation runs on this thread.
pub(super) fn validated(definition: &BackendDefinition, claim: &RewriteRule) -> bool {
    if VALIDATING.get() {
        return false;
    }
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            VALIDATING.set(false);
        }
    }
    VALIDATING.set(true);
    let _restore = Restore;
    let Some(arity) = claim_arity(claim) else {
        return false;
    };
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
        return false;
    }
    let Some(mut applied) = proof else {
        return false;
    };
    applied.extend(coverage.applied);
    definition.applied_beyond_axioms(claim, &applied).is_none()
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
/// further splits used, where every case is shown; `None` otherwise.
fn prove(
    definition: &BackendDefinition,
    claim: &RewriteRule,
    arity: usize,
) -> Option<BTreeSet<String>> {
    let scope: crate::term::Variables = claim.lhs.attributes().variables.iter().cloned().collect();
    let (cases, cover) = definition.equation_cases_covered(&claim.lhs, &scope, &[])?;
    if cover.attribute_no_junk() {
        return None;
    }
    let mut ids = BTreeSet::new();
    // The recursive calls the walks leave, each beside the instance of its case.
    let mut recursive: Vec<(Term, Term)> = Vec::new();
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
                recursive.push((instance.clone(), subject));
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
    let decreasing = recursive.is_empty()
        || (0..arity).any(|position| {
            recursive
                .iter()
                .all(|(instance, call)| shorter_list_at(instance, call, position))
        });
    decreasing.then_some(ids)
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
