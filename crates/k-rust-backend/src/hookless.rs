//! Hookless literals: the parameter `hookless-token-literal` (kk:t440-hookless-token-dv,
//! `crate::open_point`).
//!
//! A domain value of a sort declared with `hasDomainValues{}()`, no `hook{}()` and no sort
//! argument (an unhooked token sort, `Id`, `KConfigVar`) is built at the kind
//! [`DomainKind::Token`](crate::term::DomainKind::Token) and marked
//! ([`Term::holds_hookless_literal`](crate::term::Term::holds_hookless_literal)). The written
//! text states nothing of what such a value denotes ([ruling] (2) of the entry); its readings
//! differ on two sentences:
//!
//! - (a) two such values of different decoded strings share no element;
//! - (b) each such value is exactly one element, which splits into "has an element" and
//!   "at most one element".
//!
//! The mark is a shape fact, as `constructor_like` is: no attribute answers the point. A step that
//! concludes something from a hookless literal answers it where it concludes, through [`answer`]:
//!
//! - (a): two literals of different texts are apart (`Term::apart_with`, which tries every
//!   reading-free pair first), a match or a unification fails at them, a hook finds a key absent,
//!   `KEQUAL` is `false`.
//! - at most one element: a collection with the literal as a key twice is `\bottom`, `KEQUAL` of
//!   a literal with itself is `true`, a found key is updated or removed in place, a variable bound
//!   to a term holding a literal is used more than once.
//! - has an element: covered for the literals of a run's start by the request's premise; a
//!   literal a rule or an equation writes in its right side needs it at that step.
//!
//! In default mode the step takes the registry default, `distinct-elements` (sentences (a) and
//! (b)), records it, and decides as k-rust always did. A strict run stops there, taking no reading
//! (the `open(hookless-token-literal)` halt), and work no run answers with (a load analysis, a
//! `Proof` judgement, a probe) leaves the decision undecided.

use crate::open_point::{self, Answer, DISTINCT_ELEMENTS, OpenPoint, ParameterReading};

/// The reading a default-mode run takes of every hookless literal: `distinct-elements`, the
/// registry default.
fn distinct_elements() -> ParameterReading {
    open_point::parameter_reading!(OpenPoint::HOOKLESS_TOKEN_LITERAL, DISTINCT_ELEMENTS)
}

/// How work answers where what it decides rests on what a hookless literal denotes ([`Answer`]).
pub(crate) fn answer() -> Answer {
    open_point::answer(OpenPoint::HOOKLESS_TOKEN_LITERAL, &[distinct_elements()])
}

/// Evidence that the work took the reading `distinct-elements` here: minted only by [`decides`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct Read(());

/// The evidence of a reading where the work takes one ([`answer`] is [`Answer::Read`]); `None`
/// where it stops there or withholds the decision, which the caller then leaves undecided.
pub(crate) fn decides() -> Option<Read> {
    let read = answer() == Answer::Read;
    if !read {
        UNREAD.set(UNREAD.get().wrapping_add(1));
    }
    read.then_some(Read(()))
}

/// Whether a decider whose negative answer is the weaker statement takes the reading
/// `distinct-elements` here (`open_point::decides_symbolically`): a check that a term holding a
/// hookless literal denotes at most one element, a collection placement binding one variable to
/// it twice. Answering no holds in every reading (the term is taken as a pattern that may denote
/// several elements, the placement is left open), and every caller reads it as "not known" and
/// falls to a weaker answer, so no step depends on the point there: a default-mode scope reads
/// and records it, and anywhere else the decider answers no without stopping. An SMT translation
/// is no such decider: a query not posed keeps branches it would refute, so it answers the point
/// through [`decides`] (`smt`'s `translate_term_node`).
pub(crate) fn decides_symbolically() -> bool {
    open_point::decides_symbolically(
        OpenPoint::HOOKLESS_TOKEN_LITERAL,
        &[Some(DISTINCT_ELEMENTS)],
    )
}

thread_local! {
    /// How many times work on this thread took no reading of the point where it asked
    /// ([`decides`] gave `None`): it stopped there or withheld the decision.
    static UNREAD: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// A mark of the unread answers on this thread so far ([`unread_since`]).
pub(crate) fn unread_mark() -> u64 {
    UNREAD.get()
}

/// Whether work on this thread took no reading of the point since `mark` ([`unread_mark`]):
/// what it left undecided may then be decided by a reading of the point.
pub(crate) fn unread_since(mark: u64) -> bool {
    UNREAD.get() != mark
}

/// Count `times` unread answers again, as work answering equally would (a memo serving work
/// that left them, `simplify::scan`'s sibling memo).
pub(crate) fn note_unread_times(times: u64) {
    UNREAD.set(UNREAD.get().wrapping_add(times));
}

/// The variables of `rule` that one of its instances uses more than once outside its left side:
/// in two of its `requires`, a right-hand side alternative and the `ensures` that go with it, or
/// twice in one of them. A step that binds such a variable to a term holding a hookless literal
/// and uses both copies reads both as one element, which they are only where the literal denotes
/// at most one (kk:t440-hookless-token-dv, sentence (b)); a left side that binds a variable twice
/// is the matcher's (`matching`).
pub(crate) fn repeated_variables(
    rule: &crate::rule::RewriteRule,
) -> std::collections::BTreeSet<crate::term::Variable> {
    use std::collections::BTreeMap;
    let mut base = BTreeMap::<crate::term::Variable, usize>::new();
    for predicate in rule.requires.iter().chain(rule.ensures.iter()) {
        count_predicate(predicate, &mut base);
    }
    let alternatives: Vec<(Vec<&crate::term::Term>, Vec<&crate::rule::Predicate>)> = match &rule.rhs
    {
        crate::rule::RuleRhs::Term(term) => vec![(vec![term], Vec::new())],
        crate::rule::RuleRhs::Disjunction(alternatives) => alternatives
            .iter()
            .map(|alternative| {
                (
                    vec![&alternative.term],
                    alternative.ensures.iter().collect(),
                )
            })
            .collect(),
        crate::rule::RuleRhs::Predicates(predicates) => {
            vec![(Vec::new(), predicates.iter().collect())]
        }
        crate::rule::RuleRhs::Top | crate::rule::RuleRhs::Bottom => vec![(Vec::new(), Vec::new())],
    };
    let mut repeated = std::collections::BTreeSet::new();
    for (terms, predicates) in alternatives {
        let mut counts = base.clone();
        for term in terms {
            count_term(term, &mut counts);
        }
        for predicate in predicates {
            count_predicate(predicate, &mut counts);
        }
        repeated.extend(
            counts
                .into_iter()
                .filter(|(_, count)| *count > 1)
                .map(|(variable, _)| variable),
        );
    }
    repeated
}

fn count_predicate(
    predicate: &crate::rule::Predicate,
    counts: &mut std::collections::BTreeMap<crate::term::Variable, usize>,
) {
    predicate.visit_terms(&mut |term| count_term(term, counts));
}

fn count_term(
    term: &crate::term::Term,
    counts: &mut std::collections::BTreeMap<crate::term::Variable, usize>,
) {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if term.attributes().variables.is_empty() {
            continue;
        }
        if let crate::term::TermKind::Variable(variable) = term.kind() {
            *counts.entry(variable.clone()).or_default() += 1;
        }
        pending.extend(crate::term::immediate_children(term.kind()));
    }
}

/// The hookless literals a right-hand side or an `ensures` of `rule` writes that its left side
/// does not hold, sorted and without repeats: a step of the rule states such a literal's
/// definedness, which it has only where the literal denotes an element
/// (kk:t440-hookless-token-dv, sentence (b)), unless the matched instance already holds it
/// ([`written_unheld`]). A literal of the left side matched one of the subject, which the
/// subject's own premise covers.
pub(crate) fn written_literals(rule: &crate::rule::RewriteRule) -> Vec<crate::term::Term> {
    let mut held = std::collections::BTreeSet::new();
    literals(&rule.lhs, &mut |literal| {
        held.insert(literal.clone());
    });
    let mut written = std::collections::BTreeSet::new();
    let mut visit = |term: &crate::term::Term| {
        literals(term, &mut |literal| {
            if !held.contains(literal) {
                written.insert(literal.clone());
            }
        });
    };
    match &rule.rhs {
        crate::rule::RuleRhs::Term(term) => visit(term),
        crate::rule::RuleRhs::Disjunction(alternatives) => {
            for alternative in alternatives {
                visit(&alternative.term);
                for predicate in alternative.ensures.iter() {
                    predicate.visit_terms(&mut visit);
                }
            }
        }
        crate::rule::RuleRhs::Predicates(predicates) => {
            for predicate in predicates {
                predicate.visit_terms(&mut visit);
            }
        }
        crate::rule::RuleRhs::Top | crate::rule::RuleRhs::Bottom => {}
    }
    for predicate in rule.ensures.iter() {
        predicate.visit_terms(&mut visit);
    }
    written.into_iter().collect()
}

/// Whether one of `written` (a rule's [`written_literals`]) is held by no term `substitution`
/// binds: the step then states the definedness of a literal the subject does not hold, which
/// rests on sentence (b). A literal a bound term holds is a subterm of the subject, which has an
/// element where the subject has one (every application is empty where an argument is, so a
/// defined subject has defined subterms): the subject's premise covers it, as it covers a literal
/// of the left side, and the written copy, the same pattern, denotes the same set in every
/// reading. Where the literal had no element, the subject and the step's instance would both be
/// empty, so writing it again decides nothing of the point.
pub(crate) fn written_unheld(
    written: &[crate::term::Term],
    substitution: &crate::substitution::Substitution,
) -> bool {
    written.iter().any(|literal| {
        !substitution.iter().any(|(_, bound)| {
            let mut held = false;
            literals(bound, &mut |found| held |= found == literal);
            held
        })
    })
}

/// Call `found` on each hookless literal of `term`.
fn literals(term: &crate::term::Term, found: &mut impl FnMut(&crate::term::Term)) {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if !term.holds_hookless_literal() {
            continue;
        }
        if matches!(term.kind(), crate::term::TermKind::DomainValue { .. }) {
            found(term);
        }
        pending.extend(crate::term::immediate_children(term.kind()));
    }
}
