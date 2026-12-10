//! ```toml algorithm
//! id = "backend.rewrite.recover"
//! name = "recovery from an indeterminate one-way match"
//! sites = ["recover_indeterminate_match", "solve_collection_remainders_with_narrowing", "recover_general_unification", "recover_functional_symbolic_match", "recover_function_equality_match", "recover_symbolic_map_key_matches", "recover_boolean_matches", "recover_map_not_in_keys_matches", "recover_equality_matches", "recover_ite_matches", "recover_overload_symbolic_match"]
//! variable = "k = symbolic map-key pattern entries; n = subject entries"
//! counters = ["RewriteIndeterminateRecoveries"]
//! span = "per call"
//! consumes = [
//!   { type = "k_rust_backend::matching::MatchResult", role = "match result" },
//!   { type = "k_rust_backend::matching::collections::CollectionSolution", role = "collection solution" },
//!   { type = "k_rust_backend::unification::UnificationResult", role = "unification result" },
//! ]
//!
//! [[cost]]
//! mode = "ordered recovery ladder"
//! bound = "each strategy either declines or returns matches with an empty or strictly shorter remainder, except symbolic map key, whose remainder is the other pairs plus the indeterminate pairs of its nested matches"
//!
//! [[cost]]
//! mode = "symbolic map key"
//! bound = "O(n^k)"
//! ```
//!
//! The recovery ladder of the one-rule step, tried in order when matching a rule against the
//! configuration is indeterminate (neither a match nor a failure): simplification of the
//! remainder pairs (`Counter::RewriteIndeterminateRecoveries`), the six splitting strategies
//! (boolean, symbolic map key, map-not-in-keys, equality, ite, collection narrowing), overload
//! and general unification, functional-symbolic and function-equality witnesses. Each strategy
//! either produces partial matches with an empty or strictly shorter remainder or declines; the
//! symbolic-map-key search is O(n^k) for k pattern entries against n subject entries.

use std::{collections::BTreeSet, sync::Arc};

use k_rust_kore::measure::{self, Algorithm, Counter};

use crate::{
    condition::MatchSolution,
    definedness::ceil_term,
    definition::BackendDefinition,
    fresh::{FreshCounter, fresh_variable},
    ite::{IteSplit, SplitSide, split_ite_pair},
    matching::{
        Bindings, CollectionSolution, FailReason, MatchMode, MatchResult, Narrowing,
        OverloadedDecomposition, UndecidedReason, match_terms_in_definition,
        match_terms_noting_overloads, solve_collection_pairs_in_definition,
    },
    rule::{Predicate, RewriteRule},
    simplify::{SimplificationError, SimplificationOptions, simplify_with_solver},
    smt::SmtSolver,
    stop::{Layered, Stoppable, Unwind},
    substitution::{Substitution, compose, substitute},
    term::{
        ConstructorCountAsks, HeadRole, Sort, Sorts, Symbol, Term, TermKind, Variable,
        VariableKind, Variables,
        names::{VariableProvenance, split_marker},
    },
    unification::{
        MatchUnification, UnificationFailure, UnificationResult, unify_from, unify_term_pairs,
    },
};

use super::{
    BooleanSplit, EqualitySplit, MapNotInKeysSplit, PartialRuleMatch, Pattern, Truth,
    extend_unique, pattern_variable_names, predicates_truth,
};

/// A failed match or its bindings and normalized conditions, with any pairs still unresolved.
/// An empty remainder means the match is complete.
pub(crate) enum RecoveredMatch {
    Failed(FailReason),
    /// A pair of the remainder asks a question the matcher does not answer
    /// ([`MatchResult::Undecided`]): the match is neither refuted nor reduced to pairs.
    Undecided(UndecidedReason),
    Matched {
        solution: MatchSolution,
        remainder: Vec<(Term, Term)>,
    },
}

/// Conservatively resolve a match that matching left indeterminate.
///
/// Both sides of each remainder are simplified after applying the partial substitution, and any
/// conditions produced by simplification are retained. For a function pattern with one unbound
/// result-sorted variable, the concrete subject is also tried as a witness; the match is accepted
/// only when evaluating that witness reproduces the subject exactly. A failed witness remains
/// indeterminate because it does not prove that no other witness exists.
///
/// A failed simplification of a pair is the recovery's failure; a stop leaves the match without
/// an answer and is returned on the outer layer.
///
/// A pair matched one way through two applications of one production of a ruled overload family
/// binds what suffices; that the bindings are the only ones is the production's injectivity at
/// uncovered arguments (`matching::OverloadedDecomposition`). Each such decomposition is merged
/// into `overloaded`, whatever the recovery's answer (a later pair refuted under those bindings
/// rests on it too), for the caller to ask the row by.
#[allow(clippy::too_many_arguments)]
pub(crate) fn recover_indeterminate_match(
    definition: &BackendDefinition,
    pattern_variables: &Variables,
    substitution: Substitution,
    remainder: Vec<(Term, Term)>,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
    overloaded: &mut Option<OverloadedDecomposition>,
) -> Stoppable<Result<RecoveredMatch, SimplificationError>> {
    let _span = measure::algorithm_span(Algorithm::BackendRewriteRecover);
    measure::bump(Counter::RewriteIndeterminateRecoveries);
    recover_by_simplifying_pairs(
        definition,
        pattern_variables,
        substitution,
        remainder,
        known_predicates,
        options,
        solver,
        overloaded,
    )
    .layered()
}

#[allow(clippy::too_many_arguments)]
fn recover_by_simplifying_pairs(
    definition: &BackendDefinition,
    pattern_variables: &Variables,
    substitution: Substitution,
    remainder: Vec<(Term, Term)>,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
    overloaded: &mut Option<OverloadedDecomposition>,
) -> Result<RecoveredMatch, Unwind<SimplificationError>> {
    let mut unresolved = Vec::new();
    let mut matched = MatchSolution::new(substitution);
    for (pattern, subject) in remainder {
        let pattern = substitute(&pattern, matched.substitution());
        let subject = substitute(&subject, matched.substitution());
        let mut knowledge = known_predicates.to_vec();
        extend_unique(&mut knowledge, matched.conditions().iter().cloned());
        let simplified_pattern =
            simplify_with_solver(definition, &pattern, &knowledge, options, solver)??.into_parts();
        matched.conjoin(simplified_pattern.conditions);
        let simplified_pattern = simplified_pattern.term;
        let mut knowledge = known_predicates.to_vec();
        extend_unique(&mut knowledge, matched.conditions().iter().cloned());
        let simplified_subject =
            simplify_with_solver(definition, &subject, &knowledge, options, solver)??.into_parts();
        matched.conjoin(simplified_subject.conditions);
        let simplified_subject = simplified_subject.term;

        // One-way matching of the simplified pair comes first when the two sides share no
        // variable (a shared variable is unified below instead). Its success is a complete
        // match: the pattern's instance under its bindings is the subject, so nothing is left
        // to state. A source observation (a list view or a known-key map frame) would bind the
        // same variables to observations of the subject's parts and state their definedness
        // and equality to those parts, all entailed by that success but, over a typed
        // projection, decided only by a solver. The observations recover a pair that matching
        // leaves open; they are offered only when it does not succeed.
        let disjoint = simplified_pattern
            .attributes()
            .variables
            .is_disjoint(&simplified_subject.attributes().variables);
        let mut plain = disjoint.then(|| {
            match_terms_noting_overloads(
                MatchMode::Rewrite,
                definition,
                &simplified_pattern,
                &simplified_subject,
                overloaded,
            )
        });
        if let Some(MatchResult::Success(found)) = &plain {
            matched.bind(found);
            continue;
        }

        let observation = if let Some(view) = crate::observation::lists::match_view(
            definition,
            &simplified_pattern,
            &simplified_subject,
        )? {
            Some(view)
        } else {
            crate::observation::frames::map_match(
                definition,
                &simplified_pattern,
                &simplified_subject,
                pattern_variables,
            )?
        };
        if let Some((witness, mut guards)) = observation {
            let mut structural = Vec::new();
            // Earlier bindings can put subject variables into supplied keys/values.
            // Match in the shared scope, but retain every proposed subject binding as
            // an equality obligation: recovery may bind only the original pattern.
            let mut retain_pattern_bindings = |found: &mut Substitution| {
                found.retain(|variable, value| {
                    if pattern_variables.contains(variable) {
                        true
                    } else {
                        let source = Term::variable(variable.clone());
                        guards.extend([
                            Predicate::Ceil(source.clone()),
                            Predicate::Ceil(value.clone()),
                            Predicate::Equals(source, value.clone()),
                        ]);
                        false
                    }
                });
            };
            let found = match match_terms_noting_overloads(
                MatchMode::Implies,
                definition,
                &simplified_pattern,
                &witness,
                overloaded,
            ) {
                MatchResult::Success(mut found) => {
                    retain_pattern_bindings(&mut found);
                    Some(found)
                }
                MatchResult::Indeterminate {
                    substitution: mut found,
                    remainder,
                } => {
                    retain_pattern_bindings(&mut found);
                    let mut complete = true;
                    // The constructor readings the pairs owe are asked once every pair is
                    // taken, never on a decline (ruling a8, which sites ask t400 (3)).
                    let mut owed = ConstructorCountAsks::default();
                    for (left, right) in remainder {
                        let left = substitute(&left, &found);
                        let right = substitute(&right, &found);
                        let unknown = left
                            .attributes()
                            .variables
                            .iter()
                            .chain(right.attributes().variables.iter())
                            .any(|v| pattern_variables.contains(v));
                        let (Some(left_owed), Some(right_owed)) = (
                            functional_pattern_owing(&left),
                            functional_pattern_owing(&right),
                        ) else {
                            complete = false;
                            break;
                        };
                        owed = owed.join(left_owed).join(right_owed);
                        if unknown {
                            if is_collection_term(&left) || is_collection_term(&right) {
                                complete = false;
                                break;
                            }
                            structural.push((left, right));
                            continue;
                        }
                        guards.extend([
                            Predicate::Ceil(left.clone()),
                            Predicate::Ceil(right.clone()),
                            Predicate::Equals(left, right),
                        ]);
                    }
                    (complete && owed.read()).then_some(found)
                }
                MatchResult::Failed(_) | MatchResult::Undecided(_) => None,
            };
            if let Some(found) = found {
                matched.bind(&found);
                matched.conjoin(guards);
                unresolved.extend(structural);
                continue;
            }
        }

        if !disjoint {
            match unify_from(
                definition,
                matched.clone(),
                [(simplified_pattern.clone(), simplified_subject.clone())],
            ) {
                MatchUnification::Unified(solution) => {
                    matched = solution;
                    continue;
                }
                MatchUnification::Bottom(failure) => {
                    let reason = match failure {
                        UnificationFailure::VariableRecursion(cycle) => {
                            FailReason::VariableRecursion(cycle)
                        }
                        UnificationFailure::DifferentSorts(left, right) => {
                            FailReason::DifferentSorts(left, right)
                        }
                        UnificationFailure::DifferentValues(left, right) => {
                            FailReason::DifferentValues(left, right)
                        }
                        UnificationFailure::DifferentSymbols(clash) => {
                            FailReason::DifferentSymbols(clash)
                        }
                        UnificationFailure::ArgumentLengthsDiffer(left, right) => {
                            FailReason::ArgumentLengthsDiffer(left, right)
                        }
                    };
                    return Ok(RecoveredMatch::Failed(reason));
                }
                MatchUnification::Unsupported { .. } => {}
            }
        }

        // A disjoint pair's matching result is the one computed above: nothing since has
        // changed the pair.
        let pair_remainder = match plain.take().unwrap_or_else(|| {
            match_terms_noting_overloads(
                MatchMode::Rewrite,
                definition,
                &simplified_pattern,
                &simplified_subject,
                overloaded,
            )
        }) {
            MatchResult::Success(found) => {
                matched.bind(&found);
                continue;
            }
            MatchResult::Failed(reason) => {
                return Ok(RecoveredMatch::Failed(reason));
            }
            MatchResult::Undecided(reason) => {
                return Ok(RecoveredMatch::Undecided(reason));
            }
            MatchResult::Indeterminate {
                substitution: found,
                remainder,
            } => {
                matched.bind(&found);
                remainder
            }
        };

        let TermKind::Application { symbol, .. } = simplified_pattern.kind() else {
            unresolved.extend(pair_remainder);
            continue;
        };
        if !symbol.attributes.is_computed() || !simplified_subject.attributes().constructor_like {
            unresolved.extend(pair_remainder);
            continue;
        }
        let candidates = simplified_pattern
            .attributes()
            .variables
            .iter()
            .filter(|variable| {
                !matched.substitution().contains_key(*variable)
                    && variable.sort == simplified_subject.sort()
            })
            .cloned()
            .collect::<Vec<_>>();
        let [candidate] = candidates.as_slice() else {
            unresolved.extend(pair_remainder);
            continue;
        };
        let witness = Substitution::from([(candidate.clone(), simplified_subject.clone())]);
        let candidate_substitution = compose(&witness, matched.substitution());
        let candidate_pattern = substitute(&pattern, &candidate_substitution);
        let mut witness_knowledge = known_predicates.to_vec();
        extend_unique(&mut witness_knowledge, matched.conditions().iter().cloned());
        let candidate_pattern = simplify_with_solver(
            definition,
            &candidate_pattern,
            &witness_knowledge,
            options,
            solver,
        )??
        .into_parts();
        matched.conjoin(candidate_pattern.conditions);
        match match_terms_noting_overloads(
            MatchMode::Rewrite,
            definition,
            &candidate_pattern.term,
            &simplified_subject,
            overloaded,
        ) {
            MatchResult::Success(found) => {
                matched.bind(&witness);
                matched.bind(&found);
                continue;
            }
            MatchResult::Failed(_)
            | MatchResult::Indeterminate { .. }
            | MatchResult::Undecided(_) => {}
        }
        unresolved.extend(pair_remainder);
    }

    Ok(RecoveredMatch::Matched {
        solution: matched,
        remainder: unresolved,
    })
}

pub(super) enum GeneralUnificationRecovery {
    /// The solutions, and the head of the first collection solution among them matched by one
    /// instance whose open variables the rule reads (`CollectionSolution::read_instance_head`):
    /// the rule applies by it, and its other instances are not shown not to match. An instance
    /// whose open variables the rule reads none of gives every instance's conditions and
    /// successor, and names no head.
    ///
    /// With them, where some collection solution among them was matched through a
    /// decomposition of an overloaded production whose open variables the rule reads
    /// (`CollectionSolution::read_overloaded_family`), whether every family so decomposed is
    /// closed under meets: the solutions are every way the rule matches only by that
    /// production's injectivity at uncovered arguments, whose row the attempt asks
    /// (`rewrite::apply`'s `overloaded_answer`).
    Unified {
        solutions: Vec<(Substitution, Vec<Predicate>)>,
        instance_head: Option<crate::term::Name>,
        overloaded: Option<crate::open_point::OverloadSteps>,
    },
    /// A solution's definedness depends on an impure application in an operand a conditional
    /// never evaluates (`crate::deferred`): the attempt's unsupported-hook outcome.
    Outcome(crate::deferred::DeferredOutcome),
    Bottom,
    Unsupported,
}

pub(super) fn solve_collection_remainders_with_narrowing(
    definition: &BackendDefinition,
    pattern: &Pattern,
    substitution: Substitution,
    remainder: &[(Term, Term)],
    fresh_counter: &mut FreshCounter,
) -> Option<Vec<CollectionSolution>> {
    let mut names_to_avoid = pattern_variable_names(pattern);
    let mut fresh_frame = |sort: &Sort| {
        let seed = Variable::new("Frame", *sort).with_provenance(VariableProvenance::Existential);
        let fresh = fresh_variable(&seed, &mut names_to_avoid, fresh_counter);
        let TermKind::Variable(variable) = fresh.kind() else {
            unreachable!("fresh terms are variables")
        };
        variable.clone()
    };
    let mut narrowing = Narrowing {
        fresh_frame: &mut fresh_frame,
    };
    let solutions = solve_collection_pairs_in_definition(
        MatchMode::Rewrite,
        definition,
        substitution,
        remainder,
        Some(&mut narrowing),
    );
    // In `Rewrite` mode only a pair compared as one instance, or two applications of one
    // overloaded production decomposed, leave bindings that merely suffice (an equation's
    // algebraic decomposition is `Evaluate` mode's), so each such solution names the cause its
    // caller withholds or asks under: the instance's head, reported as the missing fact, or the
    // overloaded decomposition, whose row it asks (`rewrite::apply`'s `overloaded_answer`).
    debug_assert!(
        solutions.iter().flatten().all(|solution| {
            solution.bindings == Bindings::Forced
                || solution.instance.is_some()
                || solution.overloaded.is_some()
        }),
        "a rewrite collection solution whose bindings only suffice names what they rest on"
    );
    solutions
}

pub(super) fn recover_general_unification(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    pattern: &Pattern,
    substitution: Substitution,
    remainder: &[(Term, Term)],
    fresh_counter: &mut FreshCounter,
    one_state: bool,
) -> GeneralUnificationRecovery {
    match unify_term_pairs(definition, substitution, remainder.iter().cloned()) {
        UnificationResult::Bottom(_) => GeneralUnificationRecovery::Bottom,
        UnificationResult::Unsupported {
            substitution,
            constraints,
            remainder,
        } => {
            let Some(solutions) = solve_collection_remainders_with_narrowing(
                definition,
                pattern,
                substitution,
                &remainder,
                fresh_counter,
            ) else {
                return GeneralUnificationRecovery::Unsupported;
            };
            // As in `rewrite::apply`: an empty set is a refutation, since the solver leaves
            // undecided what it could not continue past a solution by one instance.
            if solutions.is_empty() {
                return GeneralUnificationRecovery::Bottom;
            }
            let unread = &rule.computed_attributes.unread_variables;
            let instance_head = CollectionSolution::read_instance_head(&solutions, unread);
            let overloaded = CollectionSolution::read_overloaded_family(&solutions, unread);
            match finalize_general_unification(
                definition,
                rule,
                pattern,
                solutions,
                &constraints,
                &remainder,
                fresh_counter,
                one_state,
            ) {
                Ok(solutions) => GeneralUnificationRecovery::Unified {
                    solutions,
                    instance_head,
                    overloaded,
                },
                Err(outcome) => GeneralUnificationRecovery::Outcome(outcome),
            }
        }
        UnificationResult::Unified(unified) => {
            match finalize_general_unification(
                definition,
                rule,
                pattern,
                vec![CollectionSolution {
                    matched: MatchSolution::new(unified.substitution),
                    fresh: BTreeSet::new(),
                    bindings: Bindings::Forced,
                    instance: None,
                    overloaded: None,
                }],
                &unified.constraints,
                &[],
                fresh_counter,
                one_state,
            ) {
                Ok(solutions) => GeneralUnificationRecovery::Unified {
                    solutions,
                    instance_head: None,
                    overloaded: None,
                },
                Err(outcome) => GeneralUnificationRecovery::Outcome(outcome),
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn finalize_general_unification(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    pattern: &Pattern,
    solutions: Vec<CollectionSolution>,
    constraints: &[Predicate],
    collection_pairs: &[(Term, Term)],
    fresh_counter: &mut FreshCounter,
    one_state: bool,
) -> Result<Vec<(Substitution, Vec<Predicate>)>, crate::deferred::DeferredOutcome> {
    solutions
        .into_iter()
        .map(|solution| {
            let (substitution, conditions) = solution.matched.into_parts();
            let (substitution, _) = freshen_unbound_rule_variables(
                rule,
                pattern,
                substitution,
                fresh_counter,
                one_state,
            );
            let mut matched = MatchSolution::from_parts(substitution, constraints.to_vec());
            matched.conjoin(conditions);
            let (substitution, mut constraints) = matched.into_parts();
            extend_unique(
                &mut constraints,
                collection_unification_definedness(definition, collection_pairs, &substitution)?,
            );
            Ok((substitution, constraints))
        })
        .collect()
}

pub(crate) fn collection_unification_definedness(
    definition: &BackendDefinition,
    pairs: &[(Term, Term)],
    substitution: &Substitution,
) -> Result<Vec<Predicate>, crate::deferred::DeferredOutcome> {
    let mut conditions = Vec::new();
    for (left, right) in pairs {
        extend_unique(
            &mut conditions,
            ceil_term(definition, &substitute(left, substitution))?,
        );
        extend_unique(
            &mut conditions,
            ceil_term(definition, &substitute(right, substitution))?,
        );
    }
    Ok(conditions)
}

/// Recover first-order narrowing when a functional pattern is matched by a symbolic
/// configuration variable.
///
/// Rule variables left unbound by ordinary matching become fresh variables in the successor. The
/// resulting condition is retained on the applied branch and negated on its complementary branch.
/// Function-like fragments additionally retain the definedness conditions produced by their
/// `ceil` theory.
///
/// The configuration variable `X` denotes one element, and the rule's term `t` matches it exactly
/// where that element is one of `t`'s: `X ∈ t`, which holds in every reading of the count of
/// `t`'s values. `X = t` says more, that `t` denotes `X` alone, and is `X ∈ t` only where `t`
/// denotes at most one element. Where that rests on a reading of a constructor's count
/// (kk:t400-ctor-functional's `one-value`, or kk:t397's `functional-axiom`), which condition
/// the branch keeps is the site's ask of that reading (ruling a8, which sites ask t400 (1)):
/// taken (and recorded) by a default-mode run, the branch keeps `X = t`, which the solver
/// reasons with; elsewhere it keeps `X ∈ t`, opaque to the solver, so a query holding it is
/// `Approximate`, and nothing stops. The reading is asked once every pair is otherwise
/// recovered, so a decline asks nothing.
pub(super) fn recover_functional_symbolic_match(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    pattern: &Pattern,
    substitution: Substitution,
    remainder: &[(Term, Term)],
    fresh_counter: &mut FreshCounter,
    one_state: bool,
) -> Option<(Substitution, Vec<Predicate>)> {
    for (rule_term, configuration_term) in remainder {
        let rule_term = substitute(rule_term, &substitution);
        let configuration_term = substitute(configuration_term, &substitution);
        let TermKind::Variable(configuration_variable) = configuration_term.kind() else {
            return None;
        };
        if functional_pattern_owing(&rule_term).is_none()
            || rule_term
                .attributes()
                .variables
                .contains(configuration_variable)
            || !definition
                .sort_graph()
                .check_subsort(&rule_term.sort(), &configuration_variable.sort)
                .ok()?
        {
            return None;
        }
    }

    let (substitution, fresh_variables) =
        freshen_unbound_rule_variables(rule, pattern, substitution, fresh_counter, one_state);

    let mut recovered = Vec::new();
    for (rule_term, configuration_term) in remainder {
        let rule_term = substitute(rule_term, &substitution);
        let configuration_term = substitute(configuration_term, &substitution);
        if rule_term == configuration_term {
            continue;
        }
        let TermKind::Variable(configuration_variable) = configuration_term.kind() else {
            return None;
        };
        let owed = functional_pattern_owing(&rule_term)?;
        debug_assert!(
            definition
                .sort_graph()
                .check_subsort(&rule_term.sort(), &configuration_variable.sort)
                .unwrap_or(false)
        );
        let definedness = if contains_function_pattern(&rule_term) {
            ceil_term(definition, &rule_term).ok()?
        } else {
            Vec::new()
        };
        recovered.push((configuration_term, rule_term, owed, definedness));
    }

    let mut conditions = Vec::new();
    for (configuration_term, rule_term, owed, definedness) in recovered {
        conditions.push(if owed.read_symbolically() {
            Predicate::Equals(configuration_term, rule_term)
        } else {
            Predicate::In(configuration_term, rule_term)
        });
        for predicate in definedness {
            if matches!(
                &predicate,
                Predicate::Ceil(term)
                    if matches!(term.kind(), TermKind::Variable(variable) if fresh_variables.contains(variable))
            ) || conditions.contains(&predicate)
            {
                continue;
            }
            conditions.push(predicate);
        }
    }
    (!conditions.is_empty()).then_some((substitution, conditions))
}

pub(super) fn freshen_unbound_rule_variables(
    rule: &RewriteRule,
    pattern: &Pattern,
    mut substitution: Substitution,
    fresh_counter: &mut FreshCounter,
    one_state: bool,
) -> (Substitution, BTreeSet<Variable>) {
    // Narrowing turns a rule variable the match left unbound into an existential constrained by
    // the match's remaining conditions, so the successor covers every value that makes them hold
    // for some instance of the configuration. A configuration that is one state (`one_state`,
    // `RuleContext::one_state` in apply.rs) fixes each of the rule's variables wherever the rule
    // applies, so an unbound one only means the matcher has not computed it, and an existential
    // would stand for a value the state already determines. Keep such variables free for a
    // `requires` equality to bind; apply_rule_with_match reports the step as undetermined when
    // the substitution still leaves one unbound: an undecided match naming the pairs of the match
    // that hold it (`IndeterminateReason::Match`), or `IndeterminateReason::Instantiation` where
    // none does (`instantiate` in apply.rs).
    if one_state {
        return (substitution, BTreeSet::new());
    }
    let mut names_to_avoid = pattern_variable_names(pattern)
        .into_iter()
        .chain(
            substitution
                .values()
                .flat_map(|term| term.attributes().variables.iter())
                .map(|variable| variable.name.clone()),
        )
        .collect::<BTreeSet<_>>();
    let unbound = rule
        .lhs
        .attributes()
        .variables
        .iter()
        .filter(|variable| !substitution.contains_key(*variable))
        .cloned()
        .collect::<Vec<_>>();
    let mut fresh_variables = BTreeSet::new();
    for variable in unbound {
        let (_, base_name) = split_marker(
            &variable.name,
            &[VariableProvenance::Rule, VariableProvenance::Equation],
        );
        let existential = variable
            .with_name(base_name)
            .with_provenance(VariableProvenance::Existential);
        let fresh = fresh_variable(&existential, &mut names_to_avoid, fresh_counter);
        let TermKind::Variable(fresh_variable) = fresh.kind() else {
            unreachable!("fresh terms are variables")
        };
        fresh_variables.insert(fresh_variable.clone());
        substitution = compose(&Substitution::from([(variable, fresh)]), &substitution);
    }
    (substitution, fresh_variables)
}

/// Preserve unresolved functional unification as equality conditions after simplification reaches
/// a fixed point. AC collection equations are deliberately excluded because they require their
/// own multi-solution theory rather than one opaque equality.
pub(super) fn recover_function_equality_match(
    rule: &RewriteRule,
    pattern: &Pattern,
    substitution: Substitution,
    remainder: &[(Term, Term)],
    fresh_counter: &mut FreshCounter,
    one_state: bool,
) -> Option<(Substitution, Vec<Predicate>)> {
    if remainder.is_empty()
        || remainder.iter().any(|(left, right)| {
            left.sort() != right.sort()
                || is_collection_term(left)
                || is_collection_term(right)
                || (!contains_function_pattern(left) && !contains_function_pattern(right))
        })
    {
        return None;
    }
    let (substitution, _) =
        freshen_unbound_rule_variables(rule, pattern, substitution, fresh_counter, one_state);
    let conditions = remainder
        .iter()
        .filter_map(|(left, right)| {
            let left = substitute(left, &substitution);
            let right = substitute(right, &substitution);
            (left != right).then_some(Predicate::Equals(left, right))
        })
        .collect::<Vec<_>>();
    (!conditions.is_empty()).then_some((substitution, conditions))
}

fn is_collection_term(term: &Term) -> bool {
    matches!(
        term.kind(),
        TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. }
    )
}

/// The local part of functional-pattern checking, shared with memoized query walks: `None`
/// where the node does not denote at most one element, else what its reading as at most one
/// element owes. A constructor whose at most one value rests on a reading
/// ([`crate::term::SymbolAttributes::one_value_rests_on_constructor_reading`]) is not asked
/// here: it is owed ([`ConstructorCountAsks`]), and the site asks it only where it takes the
/// answer that rests on one value (ruling a8, which sites ask t400 (3)). The caller must also
/// establish this property for every immediate subterm.
pub(crate) fn functional_pattern_node_owing(term: &Term) -> Option<ConstructorCountAsks> {
    let functional = match term.kind() {
        TermKind::Application { symbol, .. }
            if symbol.attributes.one_value_rests_on_constructor_reading() =>
        {
            return Some(ConstructorCountAsks::of_symbol(&symbol.attributes));
        }
        TermKind::Application { symbol, .. } => {
            let ok = symbol
                .attributes
                .has_one_value(crate::term::OneValue::AtMost);
            if ok {
                symbol.note_definedness_trusted();
            }
            ok
        }
        TermKind::Variable(variable) => variable.kind == VariableKind::Element,
        TermKind::And(..) => false,
        // A hookless literal denotes at most one element only under kk:t440-hookless-token-dv's
        // sentence (b). Answering no takes the literal as a pattern that may denote several
        // elements, which holds in every reading, so a strict run does not stop here: a
        // default-mode run reads and records the point, and other work answers no
        // ([`crate::hookless::decides_symbolically`]).
        TermKind::DomainValue { .. } if term.holds_hookless_literal() => {
            crate::hookless::decides_symbolically()
        }
        TermKind::DomainValue { .. }
        | TermKind::Injection { .. }
        | TermKind::Map { .. }
        | TermKind::List { .. }
        | TermKind::Set { .. } => true,
    };
    functional.then(ConstructorCountAsks::default)
}

/// Whether `term` denotes at most one element: every symbol is interpreted as a partial function
/// (a constructor as a total one), a collection literal is an application of its partial
/// concatenation and element symbols, and an element variable denotes one element. It answers
/// no at an `\and`, which also denotes at most one element when an operand does, because a
/// conjunction is no term a caller can state in place of a variable or bind a variable to.
///
/// [`functional_pattern_owing`] read: the constructor readings are asked only once the whole
/// term is otherwise functional. A site that may still decline after this answer uses
/// [`functional_pattern_owing`] and asks where it takes the answer.
pub(crate) fn is_functional_pattern(term: &Term) -> bool {
    functional_pattern_owing(term).is_some_and(ConstructorCountAsks::read)
}

/// [`is_functional_pattern`] asking no constructor reading: `None` where `term` does not denote
/// at most one element whatever those readings say, else what reading it as at most one element
/// owes ([`functional_pattern_node_owing`]).
pub(crate) fn functional_pattern_owing(term: &Term) -> Option<ConstructorCountAsks> {
    fn all<'a>(terms: impl IntoIterator<Item = &'a Term>) -> Option<ConstructorCountAsks> {
        terms
            .into_iter()
            .try_fold(ConstructorCountAsks::default(), |asks, term| {
                functional_pattern_owing(term).map(|owed| asks.join(owed))
            })
    }
    let node = functional_pattern_node_owing(term)?;
    let below = match term.kind() {
        TermKind::Application { arguments, .. } => all(arguments),
        TermKind::Map { entries, rest, .. } => all(entries
            .iter()
            .flat_map(|(key, value)| [key, value])
            .chain(rest.as_ref())),
        TermKind::List { heads, rest, .. } => all(heads.iter().chain(
            rest.iter()
                .flat_map(|(middle, tails)| std::iter::once(middle).chain(tails.iter())),
        )),
        TermKind::Set { elements, rest, .. } => all(elements.iter().chain(rest.as_ref())),
        // A hookless literal was answered by `functional_pattern_node_owing` above.
        TermKind::DomainValue { .. } => Some(ConstructorCountAsks::default()),
        // An element variable denotes one element; a set variable denotes an arbitrary pattern.
        TermKind::Variable(_) => Some(ConstructorCountAsks::default()),
        TermKind::Injection { term, .. } => functional_pattern_owing(term),
        TermKind::And(..) => unreachable!("rejected by functional_pattern_node_owing"),
    }?;
    Some(node.join(below))
}

fn contains_function_pattern(term: &Term) -> bool {
    match term.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } => symbol.attributes.is_computed() || arguments.iter().any(contains_function_pattern),
        TermKind::Injection { term, .. } => contains_function_pattern(term),
        TermKind::And(left, right) => {
            contains_function_pattern(left) || contains_function_pattern(right)
        }
        TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. } => true,
        TermKind::DomainValue { .. } | TermKind::Variable(_) => false,
    }
}

/// Narrow a concrete rule-map key against symbolic keys in a closed configuration map.
///
/// Matching cannot tell which symbolic key the rule's key denotes. The keys of a map are distinct,
/// so the rule's key equals at most one of them: each possible key selection becomes an applied
/// branch guarded by equality, and ordinary rule remainder construction preserves the
/// complementary disequalities on the original configuration, the case that it equals none.
///
/// The decompositions of overloaded productions the branches' one-way matches make are merged
/// into `overloaded` (as [`recover_indeterminate_match`]).
pub(super) fn recover_symbolic_map_key_matches(
    definition: &BackendDefinition,
    substitution: Substitution,
    remainder: &[(Term, Term)],
    overloaded: &mut Option<OverloadedDecomposition>,
) -> Option<Vec<PartialRuleMatch>> {
    let protected_variables = substitution
        .values()
        .flat_map(|term| term.attributes().variables.iter().cloned())
        .collect::<BTreeSet<_>>();
    let (pair_index, map_definition, pattern_entries, pattern_rest, subject_entries) = remainder
        .iter()
        .enumerate()
        .find_map(|(index, (pattern, subject))| {
            let pattern = substitute(pattern, &substitution);
            let subject = substitute(subject, &substitution);
            let (
                TermKind::Map {
                    definition: pattern_definition,
                    entries: pattern_entries,
                    rest: Some(pattern_rest),
                },
                TermKind::Map {
                    definition: subject_definition,
                    entries: subject_entries,
                    rest: None,
                },
            ) = (pattern.kind(), subject.kind())
            else {
                return None;
            };
            // Pairing constructor-like pattern keys with the subject's variable keys alone reads
            // the subject's constructor-like keys as different values from them, which keys
            // holding a domain value whose separation rests on a reading (`head::ReadingPair`)
            // are only under it: such a pair is not recovered here.
            if pattern_definition != subject_definition
                || pattern_entries.is_empty()
                || (subject_entries.summary().extra.holds_reading_pair_key()
                    && pattern_entries
                        .iter()
                        .any(|(key, _)| key.holds_reading_pair_value()))
                || !pattern_entries.iter().all(|(key, _)| {
                    key.attributes().constructor_like
                        || (!key.attributes().variables.is_empty()
                            && key
                                .attributes()
                                .variables
                                .iter()
                                .all(|variable| protected_variables.contains(variable)))
                })
                || !matches!(pattern_rest.kind(), TermKind::Variable(variable)
                    if !protected_variables.contains(variable))
                // A variable key is not constructor-like, so the summary's count of such keys
                // bounds the variable keys, and only those keys are read to count them.
                || pattern_entries.len() > subject_entries.symbolic_keys()
                || pattern_entries.len()
                    > subject_entries
                        .symbolic_keyed()
                        .filter(|(key, _)| matches!(key.kind(), TermKind::Variable(_)))
                        .count()
            {
                return None;
            }
            Some((
                index,
                pattern_definition.clone(),
                pattern_entries.clone(),
                pattern_rest.clone(),
                subject_entries.clone(),
            ))
        })?;
    let branch_remainder = remainder
        .iter()
        .enumerate()
        .filter(|(index, _)| *index != pair_index)
        .map(|(_, pair)| pair.clone())
        .collect::<Vec<_>>();
    let mut matches = Vec::new();
    search_symbolic_map_key_matches(
        definition,
        &map_definition,
        &pattern_entries,
        &pattern_rest,
        0,
        subject_entries,
        substitution,
        Vec::new(),
        branch_remainder,
        &mut matches,
        overloaded,
    );
    Some(matches)
}

#[allow(clippy::too_many_arguments)]
fn search_symbolic_map_key_matches(
    definition: &BackendDefinition,
    map_definition: &Arc<crate::term::MapDefinition>,
    pattern_entries: &crate::term::Items<(Term, Term)>,
    pattern_rest: &Term,
    index: usize,
    remaining_subject: crate::term::Items<(Term, Term)>,
    substitution: Substitution,
    conditions: Vec<Predicate>,
    unresolved: Vec<(Term, Term)>,
    matches: &mut Vec<PartialRuleMatch>,
    overloaded: &mut Option<OverloadedDecomposition>,
) {
    if index == pattern_entries.len() {
        let rest = substitute(pattern_rest, &substitution);
        let subject_rest = Term::map_of_items(map_definition.clone(), remaining_subject, None);
        let (substitution, unresolved) = match match_terms_noting_overloads(
            MatchMode::Rewrite,
            definition,
            &rest,
            &subject_rest,
            overloaded,
        ) {
            MatchResult::Failed(_) => return,
            // Not refuted: the branch keeps the pair, which the attempt leaves undecided.
            MatchResult::Undecided(_) => {
                let mut unresolved = unresolved;
                unresolved.push((rest, subject_rest));
                (substitution, unresolved)
            }
            MatchResult::Success(found) => (compose(&found, &substitution), unresolved),
            MatchResult::Indeterminate {
                substitution: found,
                remainder,
            } => {
                let mut unresolved = unresolved;
                unresolved.extend(remainder);
                (compose(&found, &substitution), unresolved)
            }
        };
        matches.push(PartialRuleMatch {
            substitution,
            conditions,
            remainder: unresolved,
        });
        return;
    }

    let (pattern_key, pattern_value) = pattern_entries
        .get(index)
        .expect("the index is below the number of pattern entries");
    let pattern_key = substitute(pattern_key, &substitution);
    // Invariant: each level drops one `remaining_subject` entry and extends the assignment.
    // The candidates are the variable keys, among the keys that are not constructor-like, which
    // the tree's summaries lead to; a candidate's remaining entries are one removal.
    for (subject_index, (subject_key, subject_value)) in remaining_subject.symbolic_keyed_at() {
        if !matches!(subject_key.kind(), TermKind::Variable(_)) {
            continue;
        }
        let condition = Predicate::Equals(subject_key.clone(), pattern_key.clone());
        if predicates_truth(std::slice::from_ref(&condition)) == Truth::False {
            continue;
        }
        let pattern_value = substitute(pattern_value, &substitution);
        let (next_substitution, next_unresolved) = match match_terms_noting_overloads(
            MatchMode::Rewrite,
            definition,
            &pattern_value,
            subject_value,
            overloaded,
        ) {
            MatchResult::Failed(_) => continue,
            MatchResult::Undecided(_) => {
                let mut next_unresolved = unresolved.clone();
                next_unresolved.push((pattern_value, subject_value.clone()));
                (substitution.clone(), next_unresolved)
            }
            MatchResult::Success(found) => (compose(&found, &substitution), unresolved.clone()),
            MatchResult::Indeterminate {
                substitution: found,
                remainder,
            } => {
                let mut next_unresolved = unresolved.clone();
                next_unresolved.extend(remainder);
                (compose(&found, &substitution), next_unresolved)
            }
        };
        let mut next_conditions = conditions.clone();
        if predicates_truth(std::slice::from_ref(&condition)) == Truth::Unknown
            && !next_conditions.contains(&condition)
        {
            next_conditions.push(condition);
        }
        search_symbolic_map_key_matches(
            definition,
            map_definition,
            pattern_entries,
            pattern_rest,
            index + 1,
            remaining_subject.remove_at(subject_index).0,
            next_substitution,
            next_conditions,
            next_unresolved,
            matches,
            overloaded,
        );
    }
}

/// Decompose the Boolean equations that are equivalent to equations on their operands:
/// a conjunction is `true` exactly when every operand is, a disjunction is `false` exactly when
/// every operand is, and a negation is a Boolean value exactly when its operand is the other.
pub(super) fn recover_boolean_matches(
    definition: &BackendDefinition,
    mut substitution: Substitution,
    remainder: &[(Term, Term)],
) -> Option<Vec<PartialRuleMatch>> {
    let (index, split) = remainder
        .iter()
        .enumerate()
        .find_map(|(index, (left, right))| {
            let left = substitute(left, &substitution);
            let right = substitute(right, &substitution);
            split_boolean_pair(definition, &left, &right).map(|split| (index, split))
        })?;
    let mut branch_remainder = remainder
        .iter()
        .enumerate()
        .filter(|(candidate, _)| *candidate != index)
        .map(|(_, pair)| pair.clone())
        .collect::<Vec<_>>();
    let expected = Term::bool(split.expected);

    if matches!(split.side, SplitSide::Pattern) {
        for operand in split.operands {
            let operand = substitute(&operand, &substitution);
            match match_terms_in_definition(MatchMode::Implies, definition, &operand, &expected) {
                MatchResult::Failed(_) => return Some(Vec::new()),
                MatchResult::Undecided(_) => branch_remainder.push((operand, expected.clone())),
                MatchResult::Success(found) => {
                    substitution = compose(&found, &substitution);
                }
                MatchResult::Indeterminate {
                    substitution: found,
                    remainder,
                } => {
                    substitution = compose(&found, &substitution);
                    branch_remainder.extend(remainder);
                }
            }
        }
        return Some(vec![PartialRuleMatch {
            substitution,
            conditions: Vec::new(),
            remainder: branch_remainder,
        }]);
    }

    let mut conditions = Vec::new();
    for operand in split.operands {
        let condition = Predicate::Equals(operand, expected.clone());
        match predicates_truth(std::slice::from_ref(&condition)) {
            Truth::False => return Some(Vec::new()),
            Truth::True => {}
            Truth::Unknown => conditions.push(condition),
        }
    }
    Some(vec![PartialRuleMatch {
        substitution,
        conditions,
        remainder: branch_remainder,
    }])
}

fn split_boolean_pair(
    definition: &BackendDefinition,
    left: &Term,
    right: &Term,
) -> Option<BooleanSplit> {
    if let Some(value) = bool_domain_value(definition, right)
        && let Some((expected, operands)) = boolean_operands(left, value)
    {
        return Some(BooleanSplit {
            side: SplitSide::Pattern,
            expected,
            operands,
        });
    }
    let value = bool_domain_value(definition, left)?;
    let (expected, operands) = boolean_operands(right, value)?;
    Some(BooleanSplit {
        side: SplitSide::Subject,
        expected,
        operands,
    })
}

fn boolean_operands(term: &Term, value: bool) -> Option<(bool, Vec<Term>)> {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return None;
    };
    match (
        symbol.attributes.hook.as_deref(),
        value,
        arguments.as_slice(),
    ) {
        (Some("BOOL.and"), true, [left, right]) => Some((true, vec![left.clone(), right.clone()])),
        (Some("BOOL.or"), false, [left, right]) => Some((false, vec![left.clone(), right.clone()])),
        (Some("BOOL.not"), value, [operand]) => Some((!value, vec![operand.clone()])),
        _ => None,
    }
}

/// Decompose `MAP.in_keys(key, map) = false` over the known entries of a normalized map.
pub(super) fn recover_map_not_in_keys_matches(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    pattern: &Pattern,
    substitution: Substitution,
    remainder: &[(Term, Term)],
    fresh_counter: &mut FreshCounter,
    one_state: bool,
) -> Option<Vec<PartialRuleMatch>> {
    let (index, split) = remainder
        .iter()
        .enumerate()
        .find_map(|(index, (left, right))| {
            let left = substitute(left, &substitution);
            let right = substitute(right, &substitution);
            split_map_not_in_keys_pair(definition, &left, &right).map(|split| (index, split))
        })?;
    let substitution = if matches!(split.side, SplitSide::Pattern) {
        freshen_unbound_rule_variables(rule, pattern, substitution, fresh_counter, one_state).0
    } else {
        substitution
    };
    let key = substitute(&split.key, &substitution);
    let map = substitute(&split.map, &substitution);
    let TermKind::Map { entries, rest, .. } = map.kind() else {
        return None;
    };
    if entries.is_empty() && rest.is_some() {
        return None;
    }

    let untouched = remainder
        .iter()
        .enumerate()
        .filter(|(candidate, _)| *candidate != index)
        .map(|(_, pair)| pair.clone())
        .collect::<Vec<_>>();
    if entries.is_empty() {
        return Some(vec![PartialRuleMatch {
            substitution,
            conditions: Vec::new(),
            remainder: untouched,
        }]);
    }

    let mut conditions = ceil_term(definition, &key).ok()?;
    extend_unique(&mut conditions, ceil_term(definition, &map).ok()?);
    for (map_key, _) in entries {
        extend_unique(
            &mut conditions,
            [Predicate::Not(Arc::new(Predicate::Equals(
                key.clone(),
                map_key.clone(),
            )))],
        );
    }
    if let Some(rest) = rest {
        let membership =
            Term::application(split.symbol, split.sort_arguments, vec![key, rest.clone()]);
        extend_unique(
            &mut conditions,
            [Predicate::Equals(membership, Term::bool(false))],
        );
    }
    conditions.retain(|condition| {
        !matches!(
            predicates_truth(std::slice::from_ref(condition)),
            Truth::True
        )
    });
    if matches!(predicates_truth(&conditions), Truth::False) {
        return Some(Vec::new());
    }
    Some(vec![PartialRuleMatch {
        substitution,
        conditions,
        remainder: untouched,
    }])
}

fn split_map_not_in_keys_pair(
    definition: &BackendDefinition,
    left: &Term,
    right: &Term,
) -> Option<MapNotInKeysSplit> {
    if bool_domain_value(definition, right) == Some(false)
        && let Some((symbol, sort_arguments, key, map)) = map_in_keys_arguments(left)
    {
        return Some(MapNotInKeysSplit {
            side: SplitSide::Pattern,
            symbol,
            sort_arguments,
            key,
            map,
        });
    }
    if bool_domain_value(definition, left) != Some(false) {
        return None;
    }
    let (symbol, sort_arguments, key, map) = map_in_keys_arguments(right)?;
    Some(MapNotInKeysSplit {
        side: SplitSide::Subject,
        symbol,
        sort_arguments,
        key,
        map,
    })
}

fn map_in_keys_arguments(term: &Term) -> Option<(Arc<Symbol>, Sorts, Term, Term)> {
    let TermKind::Application {
        symbol,
        sort_arguments,
        arguments,
    } = term.kind()
    else {
        return None;
    };
    if symbol.attributes.hook.as_deref() != Some("MAP.in_keys") {
        return None;
    }
    let [key, map] = arguments.as_slice() else {
        return None;
    };
    Some((symbol.clone(), *sort_arguments, key.clone(), map.clone()))
}

/// Normalize unification of a hooked equality application with a Boolean domain value.
///
/// The true case delegates to ordinary unification of the operands so useful substitutions are
/// retained. The false case is the complement of operand equality and therefore remains a path
/// condition.
///
/// An equality of the subject consumed here is replaced by a condition over its operands, which
/// is weaker than the equation it replaces where an operand is undefined: the equality is strict,
/// so `(a ==Int b) = false` holds only where both operands are defined, while `\not(a = b)` also
/// holds where `a` is undefined and `b` is not, and `a = b` holds where both are undefined, since
/// `\equals(\bottom, \bottom)` is `\top`. So the condition states both operands' definedness
/// (`ceil_term`, nothing for a `ceil_free` operand), as the step does for what it binds. Where
/// `ceil_term` cannot state it (`crate::deferred`), the strategy declines.
///
/// The decomposition of an overloaded production the true case's one-way match makes is merged
/// into `overloaded` (as [`recover_indeterminate_match`]).
#[allow(clippy::too_many_arguments)]
pub(super) fn recover_equality_matches(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    pattern: &Pattern,
    substitution: Substitution,
    remainder: &[(Term, Term)],
    fresh_counter: &mut FreshCounter,
    one_state: bool,
    overloaded: &mut Option<OverloadedDecomposition>,
) -> Option<Vec<PartialRuleMatch>> {
    // The first pair that splits. Reading the equality as its operands' equation rests on
    // each operand denoting at most one element (`equality_arguments`); the constructor
    // readings that owes are asked once the pair splits and the strategy does not decline for
    // a cause resting on no reading (an operand's definedness `ceil_term` cannot state), where
    // the strategy takes the split (ruling a8, which sites ask t400 (3)). Not read, the pair
    // does not split.
    let mut found = None;
    for (index, (left, right)) in remainder.iter().enumerate() {
        let left = substitute(left, &substitution);
        let right = substitute(right, &substitution);
        let Some((split, owed)) = split_equality_pair(definition, &left, &right) else {
            continue;
        };
        let obligations = if matches!(split.side, SplitSide::Subject) {
            let left = substitute(&split.left, &substitution);
            let right = substitute(&split.right, &substitution);
            let mut obligations = ceil_term(definition, &left).ok()?;
            extend_unique(&mut obligations, ceil_term(definition, &right).ok()?);
            obligations
        } else {
            Vec::new()
        };
        if owed.read() {
            found = Some((index, split, obligations));
            break;
        }
    }
    let (index, split, obligations) = found?;
    let mut untouched = remainder
        .iter()
        .enumerate()
        .filter(|(candidate, _)| *candidate != index)
        .map(|(_, pair)| pair.clone())
        .collect::<Vec<_>>();

    if split.value && matches!(split.side, SplitSide::Pattern) {
        return Some(
            match match_terms_noting_overloads(
                MatchMode::Implies,
                definition,
                &split.left,
                &split.right,
                overloaded,
            ) {
                MatchResult::Failed(_) => Vec::new(),
                MatchResult::Undecided(_) => {
                    untouched.push((split.left, split.right));
                    vec![PartialRuleMatch {
                        substitution,
                        conditions: Vec::new(),
                        remainder: untouched,
                    }]
                }
                MatchResult::Success(found) => vec![PartialRuleMatch {
                    substitution: compose(&found, &substitution),
                    conditions: Vec::new(),
                    remainder: untouched,
                }],
                MatchResult::Indeterminate {
                    substitution: found,
                    remainder,
                } => {
                    untouched.extend(remainder);
                    vec![PartialRuleMatch {
                        substitution: compose(&found, &substitution),
                        conditions: Vec::new(),
                        remainder: untouched,
                    }]
                }
            },
        );
    }

    let substitution = if matches!(split.side, SplitSide::Pattern) {
        freshen_unbound_rule_variables(rule, pattern, substitution, fresh_counter, one_state).0
    } else {
        substitution
    };
    let left = substitute(&split.left, &substitution);
    let right = substitute(&split.right, &substitution);
    let mut conditions = obligations;
    let equality = Predicate::Equals(left, right);
    let condition = if split.value {
        equality
    } else {
        Predicate::Not(Arc::new(equality))
    };
    match predicates_truth(std::slice::from_ref(&condition)) {
        Truth::False => return Some(Vec::new()),
        Truth::True => {}
        Truth::Unknown => conditions.push(condition),
    }
    Some(vec![PartialRuleMatch {
        substitution,
        conditions,
        remainder: untouched,
    }])
}

fn split_equality_pair(
    definition: &BackendDefinition,
    left: &Term,
    right: &Term,
) -> Option<(EqualitySplit, ConstructorCountAsks)> {
    if let Some((operand1, operand2, owed)) = equality_arguments(left)
        && let Some(value) = bool_domain_value(definition, right)
    {
        return Some((
            EqualitySplit {
                side: SplitSide::Pattern,
                value,
                left: operand1,
                right: operand2,
            },
            owed,
        ));
    }
    let (operand1, operand2, owed) = equality_arguments(right)?;
    Some((
        EqualitySplit {
            side: SplitSide::Subject,
            value: bool_domain_value(definition, left)?,
            left: operand1,
            right: operand2,
        },
        owed,
    ))
}

/// The operands of a hooked equality whose application is a functional pattern, with the
/// constructor readings that reading owes, asked by the caller where it takes the split
/// ([`functional_pattern_owing`]).
fn equality_arguments(term: &Term) -> Option<(Term, Term, ConstructorCountAsks)> {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return None;
    };
    if !matches!(
        symbol.attributes.hook.as_deref(),
        Some("INT.eq" | "STRING.eq" | "KEQUAL.eq")
    ) {
        return None;
    }
    let owed = functional_pattern_owing(term)?;
    let [left, right] = arguments.as_slice() else {
        return None;
    };
    Some((left.clone(), right.clone(), owed))
}

/// The Boolean of a domain value of a sort the definition hooks `BOOL.Bool`
/// ([`BackendDefinition::reads_as`]); the same text at a sort without that hook is no Boolean
/// (kk:t405-hook-attribute D).
fn bool_domain_value(definition: &BackendDefinition, term: &Term) -> Option<bool> {
    let TermKind::DomainValue { sort, value } = term.kind() else {
        return None;
    };
    if !definition.reads_as(sort, crate::term::DomainKind::Bool) {
        return None;
    }
    match value.as_utf8().ok()? {
        "true" => Some(true),
        "false" => Some(false),
        _ => None,
    }
}

/// Split symbolic `KEQUAL.ite` applications at the unification boundary.
///
/// Concrete conditions are handled by the builtin evaluator. When the condition remains
/// symbolic, each ITE branch is matched independently and guarded by the Boolean value which
/// selects it: an `ite` application denotes its first branch where the condition is `true` and
/// its second where it is `false`, so the two guarded matches cover exactly its values, without
/// teaching the syntax-directed matcher about branching.
///
/// Each branch's condition is decided under the path first (`refuted`), and a branch it refutes
/// is dropped before its operand is matched: the operand of a branch the path excludes is an
/// operand the conditional never evaluates (`crate::deferred`), and matching it re-enters the
/// rule attempt, which simplifies it. A feasible branch's operand is that branch's taken operand.
///
/// A conditional of the subject split here is consumed: each branch replaces it by its
/// condition's value and its taken operand, and says nothing of the other operand. The
/// conditional is strict in every operand (`#if true #then T #else E #fi` is `T` only where `E`
/// is defined), so each branch of a subject-side split also states the conditional's definedness
/// (`ceil_term`, whose obligations for the operands it does not evaluate are deferred atoms,
/// `crate::deferred`); where `ceil_term` cannot state it, the strategy declines.
///
/// The decompositions of overloaded productions the branches' one-way matches make are merged
/// into `overloaded` (as [`recover_indeterminate_match`]).
pub(super) fn recover_ite_matches(
    definition: &BackendDefinition,
    substitution: Substitution,
    remainder: &[(Term, Term)],
    refuted: &mut dyn FnMut(&Predicate) -> Stoppable<bool>,
    overloaded: &mut Option<OverloadedDecomposition>,
) -> Option<Stoppable<Vec<PartialRuleMatch>>> {
    let (index, side, condition, then_pair, else_pair, subject) = remainder
        .iter()
        .enumerate()
        .find_map(|(index, (pattern, subject))| {
            let pattern = substitute(pattern, &substitution);
            let subject = substitute(subject, &substitution);
            split_ite_pair(&pattern, &subject).map(
                |IteSplit {
                     side,
                     condition,
                     then_pair,
                     else_pair,
                 }| { (index, side, condition, then_pair, else_pair, subject) },
            )
        })?;
    // The definedness of the subject's conditional, which every branch consumes.
    let consumed = if matches!(side, SplitSide::Subject) {
        ceil_term(definition, &subject).ok()?
    } else {
        Vec::new()
    };
    let untouched = remainder
        .iter()
        .enumerate()
        .filter(|(candidate, _)| *candidate != index)
        .map(|(_, pair)| pair.clone())
        .collect::<Vec<_>>();

    let mut recovered = Vec::new();
    for (value, (pattern, subject)) in [(true, then_pair), (false, else_pair)] {
        if matches!(side, SplitSide::Subject) {
            let condition =
                Predicate::Equals(substitute(&condition, &substitution), Term::bool(value));
            match refuted(&condition) {
                Ok(true) => continue,
                Ok(false) => {}
                Err(stop) => return Some(Err(stop)),
            }
        }
        let matched = match_terms_noting_overloads(
            MatchMode::Rewrite,
            definition,
            &pattern,
            &subject,
            overloaded,
        );
        let (found, mut branch_remainder) = match matched {
            MatchResult::Failed(_) => continue,
            MatchResult::Undecided(_) => (Substitution::new(), vec![(pattern, subject)]),
            MatchResult::Success(found) => (found, Vec::new()),
            MatchResult::Indeterminate {
                substitution,
                remainder,
            } => (substitution, remainder),
        };
        let mut substitution = compose(&found, &substitution);
        branch_remainder.extend(untouched.iter().cloned());
        let value = Term::bool(value);
        let mut condition = substitute(&condition, &substitution);
        let mut conditions = Vec::new();
        if matches!(side, SplitSide::Pattern) {
            match match_terms_noting_overloads(
                MatchMode::Rewrite,
                definition,
                &condition,
                &value,
                overloaded,
            ) {
                MatchResult::Failed(_) => continue,
                MatchResult::Undecided(_) => branch_remainder.push((condition.clone(), value)),
                MatchResult::Success(found) => {
                    substitution = compose(&found, &substitution);
                }
                MatchResult::Indeterminate {
                    substitution: found,
                    remainder,
                } => {
                    substitution = compose(&found, &substitution);
                    branch_remainder.extend(remainder);
                    condition = substitute(&condition, &substitution);
                    conditions.push(Predicate::Equals(condition, value));
                }
            }
        } else {
            conditions.extend(consumed.iter().cloned());
            conditions.push(Predicate::Equals(condition, value));
        }
        recovered.push(PartialRuleMatch {
            substitution,
            conditions,
            remainder: branch_remainder,
        });
    }
    Some(Ok(recovered))
}

pub(super) fn recover_overload_symbolic_match(
    definition: &BackendDefinition,
    state: &Pattern,
    substitution: Substitution,
    remainder: &[(Term, Term)],
    fresh_counter: &mut FreshCounter,
) -> Option<(Substitution, Vec<Predicate>)> {
    let [(rule_term, configuration_term)] = remainder else {
        return None;
    };
    let rule_term = substitute(rule_term, &substitution);
    let configuration_term = substitute(configuration_term, &substitution);
    let rule_application = match rule_term.kind() {
        TermKind::Application { .. } => &rule_term,
        TermKind::Injection { term, .. } => term,
        _ => return None,
    };
    let TermKind::Application {
        symbol: rule_symbol,
        ..
    } = rule_application.kind()
    else {
        return None;
    };
    let TermKind::Injection {
        target,
        term: configuration_inner,
        ..
    } = configuration_term.kind()
    else {
        return None;
    };
    let TermKind::Variable(configuration_variable) = configuration_inner.kind() else {
        return None;
    };

    let mut candidates = definition
        .overloads()
        .overloaded_by(&rule_symbol.name)
        .into_iter()
        .filter_map(|name| definition.symbols().get(&name).cloned())
        .filter(|symbol| {
            symbol.sort_variables.is_empty()
                && symbol.attributes.head_role() == HeadRole::FreeConstructor
                && definition
                    .sort_graph()
                    .check_subsort(&symbol.result_sort, &configuration_variable.sort)
                    .unwrap_or(false)
        })
        .collect::<Vec<_>>();
    let exact = candidates
        .iter()
        .filter(|symbol| symbol.result_sort == configuration_variable.sort)
        .cloned()
        .collect::<Vec<_>>();
    if !exact.is_empty() {
        candidates = exact;
    }
    let [candidate] = candidates.as_slice() else {
        return None;
    };

    let mut names_to_avoid = pattern_variable_names(state)
        .into_iter()
        .chain(
            substitution
                .values()
                .flat_map(|term| term.attributes().variables.iter())
                .map(|variable| variable.name.clone()),
        )
        .collect::<BTreeSet<_>>();
    let arguments = candidate
        .argument_sorts
        .iter()
        .enumerate()
        .map(|(index, sort)| {
            fresh_variable(
                &Variable::new(format!("Overload{index}"), *sort)
                    .with_provenance(VariableProvenance::Existential),
                &mut names_to_avoid,
                fresh_counter,
            )
        })
        .collect::<Vec<_>>();
    let candidate_term = Term::application(candidate.clone(), Vec::new(), arguments);
    let configuration_value = if candidate.result_sort == configuration_variable.sort {
        candidate_term.clone()
    } else {
        Term::injection(
            candidate.result_sort,
            configuration_variable.sort,
            candidate_term.clone(),
        )
    };
    let lifted = if candidate.result_sort == *target {
        candidate_term
    } else {
        Term::injection(candidate.result_sort, *target, candidate_term)
    };
    // The candidate's arguments are fresh existentials, so a decomposition of an overloaded
    // production here binds the rule's variables to them: the narrowed configuration is every
    // application of the candidate, and each assignment of the arguments that makes it equal the
    // configuration's value is one instance of those existentials. That the bindings are the only
    // ones is not read, and no row is asked.
    let found = match match_terms_in_definition(MatchMode::Rewrite, definition, &rule_term, &lifted)
    {
        MatchResult::Success(found) => found,
        MatchResult::Failed(_) | MatchResult::Indeterminate { .. } | MatchResult::Undecided(_) => {
            return None;
        }
    };
    Some((
        compose(&found, &substitution),
        vec![Predicate::Equals(
            Term::variable(configuration_variable.clone()),
            configuration_value,
        )],
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// "Is a functional pattern" of a term holding a hookless literal rests on sentence (b) of
    /// kk:t440-hookless-token-dv. Every caller reads a "no" as "not known to denote at most one
    /// element" and falls to a weaker answer (scratchpad audit "decides_symbolically audit"), so
    /// only a default-mode scope reads the point, and records it; a strict run answers no without
    /// stopping, and so does work that withholds the point or runs in no scope. The cause is the
    /// literal's sort: the same text at a sort with an unknown hook (outside the point) is
    /// functional in every scope with no reading. A strict "no" asked first leaves no trace a
    /// default-mode scope then reuses: it still answers yes and records the reading.
    ///
    /// The constructors `c` and `o` take their arguments to `SortK`, which kk:t400-ctor-functional's
    /// reader's test does not select, so their written one-value sentences state their count
    /// whatever t400 reads and no t400 reading enters the answer: the literal's sort alone
    /// differs between the two terms. (At another result sort the test selects them, and their
    /// one element rests on t400's `one-value` too, `open_point::value_count_reading`.)
    #[test]
    fn a_hookless_literal_is_a_functional_pattern_only_where_a_default_scope_reads_the_point() {
        use crate::open_point::{ReadingMode, ReadingScope, stopped_since, stops};
        let syntax = k_rust_kore::kore::parser::parse_definition(
            r#"[]
            module MAIN
                sort SortKey{} [hasDomainValues{}()]
                hooked-sort SortOdd{} [hook{}("ODD.Odd"), hasDomainValues{}()]
                sort SortK{} []
                symbol c{}(SortKey{}) : SortK{} [constructor{}()]
                symbol o{}(SortOdd{}) : SortK{} [constructor{}()]
                axiom{R} \exists{R}(Val:SortK{}, \equals{SortK{}, R}(Val:SortK{}, c{}(K0:SortKey{}))) []
                axiom{R} \exists{R}(Val:SortK{}, \equals{SortK{}, R}(Val:SortK{}, o{}(K0:SortOdd{}))) []
            endmodule []"#,
        )
        .expect("the definition parses");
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
        let hookless = term(r#"c{}(\dv{SortKey{}}("a"))"#);
        let opaque = term(r#"o{}(\dv{SortOdd{}}("a"))"#);
        assert!(hookless.holds_hookless_literal() && !opaque.holds_hookless_literal());
        let distinct = |scope: &ReadingScope| {
            scope
                .readings()
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>()
        };
        let mark = stops();
        assert!(!is_functional_pattern(&hookless));
        assert!(is_functional_pattern(&opaque));
        {
            let scope = ReadingScope::withholding();
            assert!(!is_functional_pattern(&hookless));
            assert!(is_functional_pattern(&opaque));
            assert!(distinct(&scope).is_empty() && scope.opened().is_none());
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            assert!(!is_functional_pattern(&hookless));
            assert!(is_functional_pattern(&opaque));
            assert!(distinct(&scope).is_empty() && scope.opened().is_none());
        }
        assert_eq!(stopped_since(&mark), None);
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert!(is_functional_pattern(&opaque));
            assert!(distinct(&scope).is_empty());
            assert!(is_functional_pattern(&hookless));
            assert_eq!(
                distinct(&scope),
                [("hookless-token-literal", "distinct-elements")]
            );
        }
    }

    #[test]
    fn set_variables_are_not_functional_patterns() {
        let sort = Sort::simple("SortS");
        let element = Term::variable(Variable::new("X", sort));
        let set = Term::variable(Variable::set("Y", sort));
        // An ordinary constructor, its one value stated (form F1) as a kompiled text states it.
        let mut pair_symbol = Symbol::constructor("pair", vec![sort, sort], sort);
        pair_symbol.attributes =
            pair_symbol
                .attributes
                .with_stated_facts(crate::term::StatedSymbolFacts::new(
                    true,
                    false,
                    BTreeSet::new(),
                ));
        let pair_symbol = Arc::new(pair_symbol);
        let pair = |left: Term, right: Term| {
            Term::application(Arc::clone(&pair_symbol), Vec::new(), vec![left, right])
        };

        assert!(is_functional_pattern(&element));
        assert!(is_functional_pattern(&pair(
            element.clone(),
            element.clone()
        )));
        assert!(!is_functional_pattern(&set));
        assert!(!is_functional_pattern(&pair(element, set)));
    }

    /// A constructor whose at most one value rests on kk:t400-ctor-functional's `one-value`
    /// (no written sentence states it) is asked only where the whole term is taken as a
    /// functional pattern (ruling a8, which sites ask t400 (3)). Beside a set variable the term
    /// is no functional pattern whatever the reading says: that "no" relies on nothing, so a
    /// default-mode scope records nothing and a strict one does not stop. Alone, the term's
    /// "yes" rests on the reading: a default-mode scope records it, a strict one stops.
    #[test]
    fn a_constructor_reading_is_asked_only_where_the_term_is_taken_as_functional() {
        use crate::open_point::{ReadingMode, ReadingScope, stopped_since, stops};
        let sort = Sort::simple("SortS");
        let set = Term::variable(Variable::set("Y", sort));
        let pair_symbol = Arc::new(Symbol::constructor("pair", vec![sort, sort], sort));
        let unit_symbol = Arc::new(Symbol::constructor("unit", vec![], sort));
        let unit = Term::application(unit_symbol, Vec::new(), Vec::new());
        let declined = Term::application(pair_symbol, Vec::new(), vec![unit.clone(), set]);
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert!(!is_functional_pattern(&declined));
            assert!(scope.readings().is_empty());
            assert!(is_functional_pattern(&unit));
            assert!(!scope.readings().is_empty());
        }
        {
            let mark = stops();
            let _scope = ReadingScope::enter(ReadingMode::Strict);
            assert!(!is_functional_pattern(&declined));
            assert_eq!(stopped_since(&mark), None);
            assert!(!is_functional_pattern(&unit));
            assert!(stopped_since(&mark).is_some());
        }
    }

    /// A configuration variable `X` matched by the rule's constructor term `c(Y)` keeps
    /// `X = c(Y)` only where `c(Y)` is read as one element, which for `c`, a constructor no
    /// written sentence states one value of, is kk:t400-ctor-functional's `one-value` (ruling
    /// a8, which sites ask t400 (1)): a default-mode run takes it and records it. A strict run,
    /// and work outside a run, keep `X ∈ c(Y)`, which holds in every reading, and stop nowhere.
    /// The contrast differs only in the head: `w`'s one value is written (form F1) at a sort the
    /// reader's test does not select, so `X = w(Y)` is kept in every scope, asking nothing.
    #[test]
    fn a_variable_matched_by_a_constructor_term_is_equal_to_it_only_where_its_count_is_read() {
        use crate::open_point::{ONE_VALUE, ReadingMode, ReadingScope, stopped_since, stops};
        let syntax = k_rust_kore::kore::parser::parse_definition(
            r#"[]
            module MAIN
                sort SortK{} []
                symbol c{}(SortK{}) : SortK{} [constructor{}()]
                symbol w{}(SortK{}) : SortK{} [constructor{}()]
                axiom{R} \exists{R}(Val:SortK{}, \equals{SortK{}, R}(Val:SortK{}, w{}(K0:SortK{}))) []
                axiom{} \rewrites{SortK{}}(
                    \and{SortK{}}(c{}(Y:SortK{}), \top{SortK{}}()),
                    Y:SortK{}
                ) []
            endmodule []"#,
        )
        .expect("the definition parses");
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
        let rule = definition
            .rewrite_theory()
            .values()
            .flat_map(|groups| groups.values())
            .flatten()
            .next()
            .map(|stored| stored.rule.clone())
            .expect("the rewrite rule is indexed");
        let x = term("X:SortK{}");
        let pattern = Pattern {
            term: x.clone(),
            constraints: Vec::new(),
        };
        let recovered = |rule_term: &Term| {
            recover_functional_symbolic_match(
                &definition,
                &rule,
                &pattern,
                Substitution::new(),
                &[(rule_term.clone(), x.clone())],
                &mut crate::fresh::FreshCounter::default(),
                true,
            )
            .expect("the match is recovered")
            .1
        };
        let resting = term("c{}(Y:SortK{})");
        let written = term("w{}(Y:SortK{})");
        let equal = |rule_term: &Term| vec![Predicate::Equals(x.clone(), rule_term.clone())];
        let member = |rule_term: &Term| vec![Predicate::In(x.clone(), rule_term.clone())];

        let mark = stops();
        {
            let strict = ReadingScope::enter(ReadingMode::Strict);
            assert_eq!(recovered(&resting), member(&resting));
            assert_eq!(recovered(&written), equal(&written));
            assert!(strict.readings().is_empty() && strict.opened().is_none());
        }
        {
            let withholding = ReadingScope::withholding();
            assert_eq!(recovered(&resting), member(&resting));
            assert!(withholding.readings().is_empty());
        }
        assert_eq!(stopped_since(&mark), None);
        {
            let default = ReadingScope::enter(ReadingMode::Default);
            assert_eq!(recovered(&written), equal(&written));
            assert!(default.readings().is_empty());
            assert_eq!(recovered(&resting), equal(&resting));
            assert_eq!(default.readings(), [ONE_VALUE]);
        }
    }
}
