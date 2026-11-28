//! The premise of an `owise` function equation, read against its function's other equations.
//!
//! A function equation may write a premise `X` before its `requires` (`\and(X, \and(REQ,
//! binders))`, [`EquationPremise`]). `X` is a conjunct of the equation's antecedent: the
//! equation states its value only where `X` holds, as it does for `REQ`. Kept, it is evaluated at
//! each application with the `requires` ([`PremiseReading::Evaluated`], the default). This module
//! decides where the function's order already decides it.
//!
//! The *siblings* of a function equation ε are the other function equations of its head symbol
//! that are not marked `owise`. The *applicability components* of a sibling σ are its written
//! antecedent's conjuncts in written order, nested `\and` flattened and `\top`s removed: those of
//! its own premise, then of its `requires`, then its binders `Xi ∈ Pi`, then `Xi ∈ P` for each
//! argument `P` of its left-hand side at a position i that is no variable a binder binds (an
//! equation stated `\equals(f(.., P, ..), _)`); σ applies to an argument tuple exactly where some valuation of its
//! other variables satisfies all of them. A disjunct δ
//! of `X = \not(D)` (`D`'s arguments after flattening nested `\or`, `\bottom`s discarded)
//! *names* σ when:
//! 1. δ is `\exists w1 .. \exists wn. B` (n ≥ 0) with `{w1..wn}` exactly the free variables of
//!    `B` other than ε's argument variables (no binder repeated), so δ denotes "σ applies at ε's
//!    arguments";
//! 2. the components of `B` (nested `\and` flattened, `\top`s removed) equal σ's applicability
//!    components in order under one bijective, sort- and kind-preserving renaming of variables
//!    that pairs ε's argument variables with σ's position by position (with itself where σ's
//!    argument is no variable a binder binds, which σ then may not name), everything else compared literally as
//!    written ([`VariableRenaming`]); a binder component `Xi ∈ Pi` is equal to a component
//!    `\in(v, P)` when `v` is renamed to `Xi` and `P` to `Pi`, and an argument component
//!    `Xi ∈ P` when `v` is ε's argument variable at position i and `P` is renamed to `P`;
//! 3. σ has the sort parameters ε has, at most one (the antecedent's sort), and the head symbol
//!    has no sort variable among its sort arguments.
//!
//! The premise of an `owise` equation ε of number p is *discharged* when every disjunct names an
//! executable sibling and every executable sibling it does not name has a number below p. Then
//! `X` states exactly that none of the named siblings applies, and, under kk:t12's restriction
//! (an equation of number p states its value only where no equation of a smaller number
//! applies), the equation states its value exactly where `REQ` holds and no executable sibling
//! applies. The function's scan tries ε only where every equation of every earlier group was
//! decided not to apply under every matching (`simplify::scan`: an undecided or set-aside
//! equation blocks the groups after it), so `X` holds wherever ε is tried, and it is not
//! evaluated. Where a named sibling has a number no smaller than p, ε is tried after every
//! sibling group ([`RewriteRule::rank`]): that order is the one `X` states, since ε states nothing
//! where such a sibling applies, and, ε not applying there, kk:t12 does not restrict the sibling.
//! Any other premise is evaluated as written. The check is sufficient, not complete: a premise it
//! does not discharge keeps its meaning and only costs its evaluation.
//!
//! An `owise` equation beside a non-executable sibling its premise does not name (none, without a
//! premise) meets the open point equation-nonexecutable-beside-owise (kk:t214-eq-nonexec-owise):
//! whether that sibling takes part in the order of the function's equations decides whether the
//! `owise` equation states its value where the sibling applies. Those siblings are returned for
//! the load to keep beside the equation ([`crate::rule::NonexecutableSiblings`]).
//!
//! [`RewriteRule::rank`]: crate::rule::RewriteRule::rank
use std::collections::{BTreeMap, BTreeSet};

use k_rust_kore::kore::ast as kore;

use crate::rule::{
    ArgumentBinder, ClassifiedAxiom, EquationPremise, PremiseReading, SeveralNumbers,
    VariableRenaming, flatten_and,
};

/// One of a function equation's applicability components.
enum Component<'a> {
    Pattern(&'a kore::Pattern),
    Binder(&'a ArgumentBinder),
    /// An argument `P` of the left-hand side at position `i` that is no variable a binder binds
    /// (an equation stated `\equals(f(.., P, ..), _)`, `P` a variable or not): the equation
    /// applies where argument i is in `P`.
    Argument(usize, &'a kore::Pattern),
}

/// The parts of a function equation the reading compares.
struct Equation<'a> {
    index: usize,
    sort_parameters: &'a [crate::term::Name],
    premise: Option<&'a EquationPremise>,
    /// Each argument of its left-hand side, with the variable that stands for the argument
    /// where the argument is a variable a binder binds.
    head: Vec<Option<&'a kore::Variable>>,
    components: Vec<Component<'a>>,
    owise: bool,
    /// Whether the marks state `owise{}()` beside one other number ([`SeveralNumbers`]): its
    /// `priority` is the least of the two, equation-owise-beside-priority's pick.
    owise_beside: bool,
    executable: bool,
    priority: u64,
}

fn components(pattern: &kore::Pattern) -> Vec<&kore::Pattern> {
    let mut output = Vec::new();
    flatten_and(pattern, &mut output);
    output.retain(|component| !matches!(component, kore::Pattern::Top { .. }));
    output
}

fn flatten_or<'a>(pattern: &'a kore::Pattern, output: &mut Vec<&'a kore::Pattern>) {
    match pattern {
        kore::Pattern::Or { arguments, .. } => {
            for argument in arguments {
                flatten_or(argument, output);
            }
        }
        kore::Pattern::Bottom { .. } => {}
        other => output.push(other),
    }
}

/// The function equations of `axioms`, by head symbol.
fn by_head(axioms: &[ClassifiedAxiom]) -> BTreeMap<&kore::Symbol, Vec<Equation<'_>>> {
    let mut heads = BTreeMap::<_, Vec<_>>::new();
    for (index, axiom) in axioms.iter().enumerate() {
        let ClassifiedAxiom::Function {
            sort_parameters,
            premise,
            requires,
            binders,
            lhs,
            attributes,
            ..
        } = axiom
        else {
            continue;
        };
        let kore::Pattern::Application { symbol, arguments } = lhs else {
            continue;
        };
        let mut parts = Vec::new();
        if let Some(premise) = premise {
            parts.extend(
                components(&premise.pattern)
                    .into_iter()
                    .map(Component::Pattern),
            );
        }
        parts.extend(components(requires).into_iter().map(Component::Pattern));
        parts.extend(binders.iter().map(Component::Binder));
        let head = arguments
            .iter()
            .map(|argument| match argument {
                kore::Pattern::Variable(variable)
                    if binders.iter().any(|binder| binder.variable == *variable) =>
                {
                    Some(variable)
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        parts.extend(
            arguments
                .iter()
                .zip(&head)
                .enumerate()
                .filter(|(_, (_, bound))| bound.is_none())
                .map(|(position, (argument, _))| Component::Argument(position, argument)),
        );
        heads.entry(symbol).or_default().push(Equation {
            index,
            sort_parameters,
            premise: premise.as_ref(),
            head,
            components: parts,
            owise: attributes.numbers.owise,
            owise_beside: attributes.numbers.several() == Some(SeveralNumbers::OwiseBeside),
            executable: attributes.executable,
            priority: attributes.priority,
        });
    }
    heads
}

/// Whether `disjunct` of `own`'s premise names `sibling` (conditions 1 to 3 of the module
/// documentation; the head symbol's sort arguments are checked by the caller).
fn names(own: &Equation<'_>, disjunct: &kore::Pattern, sibling: &Equation<'_>) -> bool {
    let Some(own_head) = own.head.iter().copied().collect::<Option<Vec<_>>>() else {
        return false;
    };
    if own_head.len() != sibling.head.len()
        || own.sort_parameters.len() > 1
        || own.sort_parameters != sibling.sort_parameters
    {
        return false;
    }
    let (body, binders) = disjunct.leading_existentials();
    let binder_set = binders.iter().copied().cloned().collect::<BTreeSet<_>>();
    let mut free = body.free_variables();
    for variable in &own_head {
        free.remove(*variable);
    }
    if binder_set.len() != binders.len() || binder_set != free {
        return false;
    }
    let body = components(body);
    if body.len() != sibling.components.len() {
        return false;
    }
    // An argument of the equation at a position where the sibling's argument is no variable a
    // binder binds is renamed to itself, and the sibling may not name it: only the disjunct's
    // own binders are renamed to the sibling's other variables.
    let sibling_variables = sibling
        .components
        .iter()
        .flat_map(|component| match component {
            Component::Pattern(pattern) | Component::Argument(_, pattern) => {
                pattern.free_variables()
            }
            Component::Binder(binder) => {
                let mut variables = binder.pattern.free_variables();
                variables.insert(binder.variable.clone());
                variables
            }
        })
        .collect::<BTreeSet<_>>();
    let mut renaming = VariableRenaming::default();
    own_head
        .iter()
        .zip(&sibling.head)
        .all(|(mine, theirs)| match theirs {
            Some(theirs) => renaming.variable(mine, theirs),
            None => !sibling_variables.contains(*mine) && renaming.variable(mine, mine),
        })
        && body
            .iter()
            .zip(&sibling.components)
            .all(|(component, theirs)| match theirs {
                Component::Pattern(pattern) => renaming.pattern(component, pattern),
                Component::Binder(binder) => match component {
                    kore::Pattern::In { left, right, .. } => {
                        matches!(left.as_ref(), kore::Pattern::Variable(variable)
                            if renaming.variable(variable, &binder.variable))
                            && renaming.pattern(right, &binder.pattern)
                    }
                    _ => false,
                },
                Component::Argument(position, argument) => match component {
                    kore::Pattern::In { left, right, .. } => {
                        matches!(left.as_ref(), kore::Pattern::Variable(variable)
                            if variable == own_head[*position])
                            && renaming.pattern(right, argument)
                    }
                    _ => false,
                },
            })
}

/// What the reading decided for one `owise` equation.
struct Decision {
    index: usize,
    discharged: Option<bool>,
    nonexecutable: Vec<usize>,
}

/// Reads the premise of every executable `owise` function equation of `axioms` (module
/// documentation): a discharged premise's reading becomes [`PremiseReading::Discharged`] in
/// place. Returns, for each `owise` equation beside a non-executable sibling its premise does not
/// name, that equation's index with those siblings' indices.
pub(crate) fn read_premises(axioms: &mut [ClassifiedAxiom]) -> BTreeMap<usize, Vec<usize>> {
    let mut decisions = Vec::new();
    for (symbol, equations) in by_head(axioms) {
        let sort_variable = symbol
            .sort_parameters
            .iter()
            .any(|sort| matches!(sort, kore::Sort::Variable(_)));
        for own in equations.iter().filter(|equation| equation.owise) {
            if !own.executable {
                continue;
            }
            let siblings = equations
                .iter()
                .filter(|sibling| sibling.index != own.index && !sibling.owise)
                .collect::<Vec<_>>();
            let mut named = BTreeSet::new();
            // Whether every disjunct names an executable sibling.
            let mut every_disjunct_named = false;
            if let Some(premise) = own.premise
                && let kore::Pattern::Not { argument, .. } = &premise.pattern
                && !sort_variable
            {
                let mut disjuncts = Vec::new();
                flatten_or(argument, &mut disjuncts);
                every_disjunct_named = true;
                for disjunct in disjuncts {
                    let hits = siblings
                        .iter()
                        .filter(|sibling| names(own, disjunct, sibling))
                        .collect::<Vec<_>>();
                    every_disjunct_named &= hits.iter().any(|sibling| sibling.executable);
                    named.extend(hits.iter().map(|sibling| sibling.index));
                }
            }
            let discharged = (own.premise.is_some()
                && every_disjunct_named
                && siblings.iter().all(|sibling| {
                    !sibling.executable
                        || named.contains(&sibling.index)
                        || sibling.priority < own.priority
                }))
            .then(|| {
                siblings.iter().any(|sibling| {
                    sibling.executable
                        && named.contains(&sibling.index)
                        && sibling.priority >= own.priority
                })
            })
            // An equation of owise beside another number ranks at the less of the two (its
            // `priority`, equation-owise-beside-priority's pick), so under kk:t12 it restricts
            // every equation of a larger number where it applies, another `owise` equation
            // included. Tried after every sibling group it would be tried after such an equation
            // too, an order its premise, which is about the siblings alone, does not state: its
            // premise is then evaluated as written, at its rank.
            .filter(|&after_siblings| {
                !(own.owise_beside
                    && after_siblings
                    && equations.iter().any(|other| {
                        other.index != own.index
                            && other.owise
                            && other.executable
                            && other.priority >= own.priority
                    }))
            });
            let nonexecutable = siblings
                .iter()
                .filter(|sibling| !sibling.executable && !named.contains(&sibling.index))
                .map(|sibling| sibling.index)
                .collect();
            decisions.push(Decision {
                index: own.index,
                discharged,
                nonexecutable,
            });
        }
    }
    let mut marks = BTreeMap::new();
    for decision in decisions {
        if let Some(after_siblings) = decision.discharged
            && let ClassifiedAxiom::Function {
                premise: Some(premise),
                ..
            } = &mut axioms[decision.index]
        {
            premise.reading = PremiseReading::Discharged { after_siblings };
        }
        if !decision.nonexecutable.is_empty() {
            marks.insert(decision.index, decision.nonexecutable);
        }
    }
    marks
}
