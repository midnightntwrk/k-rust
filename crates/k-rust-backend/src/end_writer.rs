//! The writing convention of a conditioned end (`krs/semantics/kore/SCHEMA.md` 2.3, "The normal
//! form of a conditioned end", "The writing convention", W1 to W3; k-rust-a8's CONDNF): how a
//! search writes the condition a step left on a state it reports.
//!
//! **What a step knows.** By the rewrite axiom `L => R` and the closure of the rules at the
//! state's sort (kk:t02-step-successors), an element of the subject `T` steps by the rule
//! exactly when it lies in the rule's left side `L`. A step whose match the theory leaves
//! undecided therefore knows two things, and no more:
//! - the instances it takes are where the subject meets `L`: the successor `T'` holds under
//!   `\ceil{S, S}(\and{S}(Lσ, T))` (W2), `σ` the match's bindings of `L`'s variables to parts of
//!   `T`;
//! - the instances it leaves are the elements of `T` outside every instance of `L`:
//!   `\and{S}(T, \not{S}(\exists X. L))` (W1), `X` the variables of `L`.
//!
//! **What the backend keeps.** The unifier states the match as the residual pairs it could not
//! decide (`\equals(u, v)`), which the later steps, the simplifier and the solver reason with.
//! Those say more than the step knows: `\equals(L, T)` also holds where both sides denote
//! nothing, and fails where a many-valued `L` merely meets `T`. They are equivalent to the
//! step's knowledge only under facts of the theory the unifier read (one-element constants,
//! a function's at most one value, constructor injectivity), never in every model of matching
//! logic. So the backend keeps its residual for reasoning, and each step records beside it
//! what it knows ([`WrittenCondition`]); a search writes that record in place of the residual
//! when it reports a state ([`written_end`]).
//!
//! **When a record is written.** Only where the record is about the residual the reported
//! state still holds, so that the written condition and the residual are two spellings of the
//! one step's knowledge:
//! - the rule has no `requires` and no `#as` alias, so the applicability is the match alone
//!   (a `requires` the theory leaves undecided is W3's, and the backend already writes it as the
//!   axiom's own predicate, instantiated, at the end's sort);
//! - the residual is present, exactly, among the reported state's constraints (all of a taken
//!   match's residual pairs, or the remainder's negated applicability);
//! - for W1, the reported state's term is the step's subject itself: `\not(L)` cuts the
//!   final's own term, so after a later step changed the term it states something else;
//! - for W2, `Lσ` has no variable the subject lacks, and the two share their sort.
//!
//! Anything else is written as the backend keeps it. A remainder whose condition the
//! simplifier rewrote, a residual a substitution changed, a match mixed with an undecided
//! `requires`: each keeps its own spelling, which denotes the same states under the theory.

use std::sync::Arc;

use k_rust_kore::kore::ast as kore;

use crate::{
    externalize,
    rewrite::{Pattern, Truth, predicates_truth},
    rule::{Predicate, RewriteRule},
    term::{Term, Variable},
};

/// What one step knows of the match it left undecided, beside the residual the backend reasons
/// with (module documentation).
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum WrittenCondition {
    /// W2: the step took the match. `residual` is the unifier's residual pairs the step added to
    /// its successor; the step knows that `start`, its subject's term, meets `left`, the rule's
    /// left side under the match's bindings.
    Taken {
        residual: Vec<Predicate>,
        left: Term,
        start: Term,
    },
    /// W1: the step left the instances the match does not take. `remainder` is the negated
    /// applicability the backend added to its remainder; the step knows that those instances
    /// are the elements of `subject` outside every instance of `left`, the rule's left side
    /// with its variables, which the written form binds.
    NotTaken {
        remainder: Predicate,
        subject: Term,
        left: Term,
    },
}

impl WrittenCondition {
    /// What a step of `rule` on `subject` knows of its match, where its match left `residual`
    /// undecided and `requires` nothing (module documentation, "When a record is written"):
    /// the taken match's record and the remainder's, or none. `aliased` tells whether the
    /// rule's left side binds an alias (`P #as X`).
    pub(crate) fn of_undecided_match(
        rule: &RewriteRule,
        aliased: bool,
        subject: &Term,
        bound_left: &Term,
        residual: &[Predicate],
        unclear_requires: &[Predicate],
        remainder: &Predicate,
    ) -> Vec<Arc<Self>> {
        if residual.is_empty()
            || aliased
            || !unclear_requires.is_empty()
            || !rule.requires.is_empty()
            || !rule.existentials.is_empty()
            || rule.lhs.sort() != subject.sort()
        {
            return Vec::new();
        }
        let mut written = Vec::with_capacity(2);
        if bound_left
            .attributes()
            .variables
            .iter()
            .all(|variable| subject.attributes().variables.contains(variable))
        {
            written.push(Arc::new(Self::Taken {
                residual: residual.to_vec(),
                left: bound_left.clone(),
                start: subject.clone(),
            }));
        }
        if !matches!(remainder, Predicate::True | Predicate::False) {
            written.push(Arc::new(Self::NotTaken {
                remainder: remainder.clone(),
                subject: subject.clone(),
                left: rule.lhs.clone(),
            }));
        }
        written
    }

    pub(crate) fn is_taken(&self) -> bool {
        matches!(self, Self::Taken { .. })
    }
}

/// The KORE of `pattern`, a state a search reports, with the conditions `written` records
/// spelled by the writing convention in place of the residuals they stand for; `None` when no
/// record applies, so the state is written as the backend keeps it
/// ([`externalize::constrained_pattern`]'s form).
#[must_use]
pub fn written_end(pattern: &Pattern, written: &[Arc<WrittenCondition>]) -> Option<kore::Pattern> {
    if written.is_empty() || predicates_truth(&pattern.constraints) == Truth::False {
        return None;
    }
    let sort = pattern.term.sort();
    let mut replaced = vec![false; pattern.constraints.len()];
    let mut conditions = Vec::new();
    let position = |predicate: &Predicate| {
        pattern
            .constraints
            .iter()
            .position(|constraint| constraint == predicate)
    };
    for record in written {
        match record.as_ref() {
            WrittenCondition::Taken {
                residual,
                left,
                start,
            } => {
                let Some(positions) = residual.iter().map(position).collect::<Option<Vec<_>>>()
                else {
                    continue;
                };
                for index in positions {
                    replaced[index] = true;
                }
                let operand_sort = externalize::sort(&start.sort());
                conditions.push(kore::Pattern::Ceil {
                    operand_sort: Box::new(operand_sort.clone()),
                    result_sort: externalize::sort(&sort),
                    argument: Box::new(kore::Pattern::And {
                        sort: operand_sort,
                        arguments: vec![externalize::term(left), externalize::term(start)],
                    }),
                });
            }
            WrittenCondition::NotTaken {
                remainder,
                subject,
                left,
            } => {
                if *subject != pattern.term {
                    continue;
                }
                let Some(index) = position(remainder) else {
                    continue;
                };
                replaced[index] = true;
                conditions.push(kore::Pattern::Not {
                    sort: externalize::sort(&sort),
                    argument: Box::new(bound_left(left)),
                });
            }
        }
    }
    if conditions.is_empty() {
        return None;
    }
    let mut arguments = vec![externalize::term(&pattern.term)];
    for (constraint, replaced) in pattern.constraints.iter().zip(replaced) {
        if !replaced {
            let apart = externalize::apart_binders(constraint);
            arguments.push(externalize::predicate_pattern(
                apart.as_ref().unwrap_or(constraint),
                &sort,
            ));
        }
    }
    for condition in conditions {
        if !arguments.contains(&condition) {
            arguments.push(condition);
        }
    }
    Some(kore::Pattern::And {
        sort: externalize::sort(&sort),
        arguments,
    })
}

/// `\exists X. L`, `X` the variables of `left` (W1's binders), each bound at `left`'s sort.
fn bound_left(left: &Term) -> kore::Pattern {
    let sort = externalize::sort(&left.sort());
    let variables: Vec<Variable> = left.attributes().variables.iter().cloned().collect();
    variables
        .iter()
        .rev()
        .fold(externalize::term(left), |body, variable| kore::Pattern::Exists {
            sort: sort.clone(),
            variable: Box::new(externalize::variable_pattern(variable)),
            body: Box::new(body),
        })
}
