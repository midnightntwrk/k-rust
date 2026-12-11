//! ```toml algorithm
//! id = "backend.substitution.apply"
//! name = "simultaneous substitution with attribute-guided skipping"
//! sites = ["substitute", "compose"]
//! variable = "t = term size; v = variables of a visited subterm; s = bindings of the applied substitution; o = bindings of the old substitution in compose; n = items of a collection; u = items of a collection that mention a bound variable"
//! counters = []
//! no_counter = "TermConstructed measures resulting term construction only and is not dedicated to substitution"
//! span = "none"
//!
//! [[cost]]
//! mode = "one term"
//! bound = "per entered subterm, the variable-set meet test probes the smaller of its variables and the s substitution keys in the larger ordered set, at most O(min(v, s) x log(v + s + 1)) variable comparisons; plus variable binding lookups, the visited term nodes and reconstruction/attribute costs. Variable-free subtrees skip in O(1); collection traversal/rebuild work is stated separately below. This is not a bound linear in written term size alone."
//!
//! [[cost]]
//! mode = "the items of a map, set or list of n items (rebuild_where, map_where)"
//! bound = "O(u log n) nodes for the u items that mention a bound variable, plus a meet test of each entered node's variable multiset with the substitution; a subtree whose variables the substitution does not bind is not entered"
//!
//! [[cost]]
//! mode = "compose"
//! bound = "o calls of substitute, each bounded as one term"
//! ```
//!
//! ```toml algorithm
//! id = "backend.substitution.extract"
//! name = "substitution extraction with strongly connected component cycle breaking"
//! sites = ["extract_substitution_with", "extract_substitution", "extract_substitution_for", "saturate_with"]
//! variable = "c = input constraints; r = graph-build/SCC rounds, including the final acyclic round; V = candidate bindings before cycle removal; A = variable references in candidate values, including references to unbound variables; E = dependency edges, at most A; s = surviving bindings; t = largest intermediate term size; v = largest visited subterm variable count"
//! counters = []
//! no_counter = "substitution extraction has no dedicated counter"
//! span = "per call"
//! produces = [{ type = "k_rust_backend::substitution::Substitution", role = "extracted substitution" }]
//! invariant = "During saturation, the round snapshot is restored before each binding; the callback sees exactly the previous round with its own key removed. SCC acyclicity is needed for convergence, not for remove/restore equivalence."
//! tests = ["crates/k-rust-backend/src/substitution/saturation_tests.rs"]
//!
//! [[cost]]
//! mode = "cycle breaking"
//! bound = "empty constraints return in O(1); otherwise classify c constraints into ordered binding buckets, charging the binding extractor's term/injection/sort work; then r graph rounds, at most V + 1. Each round builds ordered candidate indexes and checks A value-variable references, O((V + A) log(V + 1)) key comparisons, runs Kosaraju in O(V + E), and removes the least variable of each cyclic SCC with ordered-set operations. r includes a graph build even when no cycle is broken."
//!
//! [[cost]]
//! mode = "saturation"
//! bound = "at most s rounds of s substitutions at the current intermediate size, each charged backend.substitution.apply, plus O(s^2) binding/term-handle copies from one snapshot clone per round and restoring each removed key, O(s^2 log(s + 1)) key comparisons for removals/restorations, and structural equality when checking convergence; filter c remaining constraints through the selected-index set afterwards. t can exceed input term size."
//! ```
//!
//! Simultaneous substitution with attribute-guided skipping and ordered variable lookups, with
//! O(1) skipping of variable-free subterms. Extraction rebuilds the dependency graph and uses
//! Kosaraju SCC cycle breaking (petgraph), retaining the least variable of each cycle as an
//! equality, then saturates within the binding count; the cards charge graph construction,
//! one map copy per round, removal/restoration and substitutions at intermediate sizes. No counter of its own,
//! `Counter::TermConstructed` indirectly.

use std::collections::{BTreeMap, BTreeSet};

use petgraph::{algo::kosaraju_scc, graph::DiGraph};
use rustc_hash::FxHashMap;

use k_rust_kore::measure::{self, Algorithm};

use crate::{
    matching::SortGraph,
    rule::Predicate,
    simplify::{OperandReading, comparison_operands, equation_comparison},
    term::{DomainKind, Term, TermKind, Variable},
};

pub type Substitution = BTreeMap<Variable, Term>;

pub fn substitute(term: &Term, substitution: &Substitution) -> Term {
    if term.attributes().variables.is_disjoint(substitution) {
        return term.clone();
    }
    let mut visited = 0usize;
    let mut memo: Option<FxHashMap<usize, Term>> = None;
    substitute_memo(term, substitution, &mut visited, &mut memo)
}

/// Simultaneous substitution with lazy DAG memoization: small terms avoid allocating a hash map,
/// while large shared DAGs (for example repeated subterms from a duplicating rule) stay linear in
/// distinct reachable nodes rather than exponential in tree paths.
fn substitute_memo(
    term: &Term,
    substitution: &Substitution,
    visited: &mut usize,
    memo: &mut Option<FxHashMap<usize, Term>>,
) -> Term {
    if term.attributes().variables.is_disjoint(substitution) {
        return term.clone();
    }
    let address = term.node_address();
    if let Some(cached) = memo.as_ref().and_then(|map| map.get(&address)) {
        return cached.clone();
    }
    *visited += 1;
    if *visited == 64 && memo.is_none() {
        *memo = Some(FxHashMap::default());
    }

    let result = match term.kind() {
        TermKind::And(left, right) => Term::and(
            substitute_memo(left, substitution, visited, memo),
            substitute_memo(right, substitution, visited, memo),
        ),
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } => Term::application(
            symbol.clone(),
            *sort_arguments,
            arguments
                .iter()
                .map(|argument| substitute_memo(argument, substitution, visited, memo))
                .collect(),
        ),
        TermKind::DomainValue { .. } => term.clone(),
        TermKind::Variable(variable) => substitution
            .get(variable)
            .cloned()
            .unwrap_or_else(|| term.clone()),
        TermKind::Injection {
            source,
            target,
            term,
        } => Term::injection(
            *source,
            *target,
            substitute_memo(term, substitution, visited, memo),
        ),
        // Only the entries that mention a bound variable change: the tree is entered where the
        // variables of a subtree (its group summary) meet the substitution, and an entry whose key
        // changes is moved to its place (`Items::rebuild_where`), so the work is that of the
        // entries reached, not of the map.
        TermKind::Map {
            definition,
            entries,
            rest,
        } => Term::map_of_items(
            definition.clone(),
            entries.rebuild_where(
                |summary| !crate::term::variables::disjoint(&summary.group, substitution),
                // Within an admitted subtree, `substitute_memo` itself returns a term that
                // mentions no bound variable at once, and such an entry is kept.
                |_| true,
                |(key, value)| {
                    let (new_key, new_value) = (
                        substitute_memo(key, substitution, visited, memo),
                        substitute_memo(value, substitution, visited, memo),
                    );
                    (!new_key.ptr_eq(key) || !new_value.ptr_eq(value))
                        .then_some((new_key, new_value))
                },
            ),
            rest.as_ref()
                .map(|term| substitute_memo(term, substitution, visited, memo)),
        ),
        // As for a map, but by position: only the items that mention a bound variable are
        // reached, and each is replaced where it stands (`Items::map_where`); a middle that
        // becomes a list is joined in.
        TermKind::List {
            definition,
            heads,
            rest,
        } => {
            let new_heads = heads.map_where(
                |summary| !crate::term::variables::disjoint(&summary.group, substitution),
                |_| true,
                |item| {
                    let new_item = substitute_memo(item, substitution, visited, memo);
                    (!new_item.ptr_eq(item)).then_some(new_item)
                },
            );
            let new_rest = rest.as_ref().map(|(middle, tails)| {
                let new_middle = substitute_memo(middle, substitution, visited, memo);
                let new_tails = tails.map_where(
                    |summary| !crate::term::variables::disjoint(&summary.group, substitution),
                    |_| true,
                    |item| {
                        let new_item = substitute_memo(item, substitution, visited, memo);
                        (!new_item.ptr_eq(item)).then_some(new_item)
                    },
                );
                (new_middle, new_tails)
            });
            Term::list_of_items(definition.clone(), new_heads, new_rest)
        }
        // As for a map: only the elements that mention a bound variable are reached, and one
        // that changes is moved to its place.
        TermKind::Set {
            definition,
            elements,
            rest,
        } => Term::set_of_items(
            definition.clone(),
            elements.rebuild_where(
                |summary| !crate::term::variables::disjoint(&summary.group, substitution),
                |_| true,
                |element| {
                    let new_element = substitute_memo(element, substitution, visited, memo);
                    (!new_element.ptr_eq(element)).then_some(new_element)
                },
            ),
            rest.as_ref()
                .map(|term| substitute_memo(term, substitution, visited, memo)),
        ),
    };
    if let Some(map) = memo.as_mut() {
        map.insert(address, result.clone());
    }
    result
}

/// Compose substitutions so new bindings take priority and saturate old values.
pub fn compose(new: &Substitution, old: &Substitution) -> Substitution {
    let mut result = old
        .iter()
        .map(|(variable, term)| (variable.clone(), substitute(term, new)))
        .collect::<Substitution>();
    result.extend(new.clone());
    result
}

/// Extract every unambiguous, acyclic variable equality as a saturated substitution.
///
/// Duplicate bindings remain predicates. A dependency cycle cannot be all bindings of an
/// idempotent substitution, so for each cycle the lexicographically first variable is retained
/// as an equality: choosing by name makes the result independent of the order of the
/// constraints, and the rest of the component becomes substitutions.
pub fn extract_substitution(
    constraints: &[Predicate],
    sorts: &SortGraph,
) -> (Substitution, Vec<Predicate>) {
    extract_substitution_with(constraints, |predicate| {
        substitution_binding(predicate, sorts)
    })
}

fn extract_substitution_with(
    constraints: &[Predicate],
    mut binding: impl FnMut(&Predicate) -> Option<(Variable, Term)>,
) -> (Substitution, Vec<Predicate>) {
    // No constraint binds nothing and leaves nothing; a ground state's constraint list is empty
    // at every one of its several normalizations per step.
    if constraints.is_empty() {
        return (Substitution::new(), Vec::new());
    }
    let _span = measure::algorithm_span(Algorithm::BackendSubstitutionExtract);
    let mut potential = BTreeMap::<Variable, Vec<(usize, Term)>>::new();
    for (index, constraint) in constraints.iter().enumerate() {
        if let Some((variable, value)) = binding(constraint) {
            potential.entry(variable).or_default().push((index, value));
        }
    }
    let mut candidates = potential
        .into_iter()
        .filter_map(|(variable, bindings)| {
            let [(index, value)] = bindings.as_slice() else {
                return None;
            };
            Some((variable, (*index, value.clone())))
        })
        .collect::<BTreeMap<_, _>>();

    // Invariant: every removed candidate lay on a cycle of its round's graph; exit when none is.
    loop {
        let variables = candidates.keys().cloned().collect::<Vec<_>>();
        let indexes = variables
            .iter()
            .cloned()
            .enumerate()
            .map(|(index, variable)| (variable, index))
            .collect::<BTreeMap<_, _>>();
        let mut graph = DiGraph::<(), ()>::new();
        let nodes = variables
            .iter()
            .map(|_| graph.add_node(()))
            .collect::<Vec<_>>();
        for (variable, (_, value)) in &candidates {
            let source = nodes[indexes[variable]];
            for dependency in &value.attributes().variables {
                if let Some(index) = indexes.get(dependency) {
                    graph.add_edge(source, nodes[*index], ());
                }
            }
        }
        let mut removed = BTreeSet::new();
        for component in kosaraju_scc(&graph) {
            let cyclic = component.len() > 1
                || component
                    .first()
                    .is_some_and(|node| graph.contains_edge(*node, *node));
            if cyclic {
                let variable = component
                    .iter()
                    .map(|node| variables[node.index()].clone())
                    .min()
                    .expect("a strongly connected component is nonempty");
                removed.insert(variable);
            }
        }
        if removed.is_empty() {
            break;
        }
        candidates.retain(|variable, _| !removed.contains(variable));
    }

    let mut substitution = candidates
        .iter()
        .map(|(variable, (_, value))| (variable.clone(), value.clone()))
        .collect::<Substitution>();
    // SCC breaking above makes the candidates acyclic, so the bounded saturation converges.
    saturate_with(&mut substitution, substitute);

    let selected = candidates
        .values()
        .map(|(index, _)| *index)
        .collect::<BTreeSet<_>>();
    let remaining = constraints
        .iter()
        .enumerate()
        .filter(|(index, _)| !selected.contains(index))
        .map(|(_, predicate)| predicate.clone())
        .collect();
    (substitution, remaining)
}

/// Saturate with simultaneous rounds, preserving the previous round's bindings at every call.
///
/// Removing and then restoring one entry gives `apply` exactly the map that clone-and-remove
/// gave it, with one map clone per round. This is valid for any callback result; the optimization
/// does not rely on SCC acyclicity. The caller's acyclicity establishes saturation's convergence.
/// `saturation_tests::restoring_saturation_has_exact_old_trace` compares the complete call
/// schedule and result with the clone-and-remove loop under arbitrary callback results.
pub(crate) fn saturate_with(
    substitution: &mut Substitution,
    mut apply: impl FnMut(&Term, &Substitution) -> Term,
) {
    for _ in 0..substitution.len() {
        let mut previous = substitution.clone();
        // Invariant: previous is the unchanged round snapshot at each iteration boundary.
        // Both maps retain the same keys, in the same order, throughout this round.
        for (variable, value) in substitution.iter_mut() {
            let old_value = previous
                .remove(variable)
                .expect("the round snapshot has every substitution key");
            *value = apply(&old_value, &previous);
            previous.insert(variable.clone(), old_value);
        }
        if *substitution == previous {
            break;
        }
    }
}

/// Extract substitutions whose keys are restricted to `bindable` variables.
///
/// An injection is injective, so `inj{S,T}(a) = inj{S,T}(b)` holds exactly when `a = b`. Equal
/// sort injections are peeled before orientation, so a variable under one binds at its own sort
/// (`X:S = b`) and implication and claim witnesses bind the variable itself rather than leaving
/// the equality unoriented. Predicates which cannot define a bindable variable are preserved
/// unchanged.
pub(crate) fn extract_substitution_for(
    constraints: &[Predicate],
    bindable: &BTreeSet<Variable>,
    sorts: &SortGraph,
) -> (Substitution, Vec<Predicate>) {
    extract_substitution_with(constraints, |predicate| {
        let (left, right) = substitution_equality(predicate, sorts)?;
        let (left, right) = peel_equal_injections(left, right);
        restricted_binding(&left, &right, bindable, sorts)
            .or_else(|| restricted_binding(&right, &left, bindable, sorts))
    })
}

fn restricted_binding(
    candidate: &Term,
    value: &Term,
    bindable: &BTreeSet<Variable>,
    sorts: &SortGraph,
) -> Option<(Variable, Term)> {
    let TermKind::Variable(variable) = candidate.kind() else {
        return None;
    };
    (bindable.contains(variable) && !value.attributes().variables.contains(variable))
        .then(|| align_binding_value(variable, value, sorts))
        .flatten()
        .map(|value| (variable.clone(), value))
}

fn peel_equal_injections(mut left: Term, mut right: Term) -> (Term, Term) {
    // Invariant: on exit the two heads are not injections with equal source and target sorts.
    loop {
        let children = match (left.kind(), right.kind()) {
            (
                TermKind::Injection {
                    source: left_source,
                    target: left_target,
                    term: left_child,
                },
                TermKind::Injection {
                    source: right_source,
                    target: right_target,
                    term: right_child,
                },
            ) if left_source == right_source && left_target == right_target => {
                Some((left_child.clone(), right_child.clone()))
            }
            _ => None,
        };
        let Some((left_child, right_child)) = children else {
            return (left, right);
        };
        left = left_child;
        right = right_child;
    }
}

pub(crate) fn substitution_binding(
    predicate: &Predicate,
    sorts: &SortGraph,
) -> Option<(Variable, Term)> {
    let (left, right) = substitution_equality(predicate, sorts)?;
    if let TermKind::Variable(variable) = left.kind()
        && !right.attributes().variables.contains(variable)
        && let Some(value) = align_binding_value(variable, &right, sorts)
    {
        return Some((variable.clone(), value));
    }
    if let TermKind::Variable(variable) = right.kind()
        && !left.attributes().variables.contains(variable)
        && let Some(value) = align_binding_value(variable, &left, sorts)
    {
        return Some((variable.clone(), value));
    }
    None
}

fn align_binding_value(variable: &Variable, value: &Term, sorts: &SortGraph) -> Option<Term> {
    let value_sort = value.sort();
    if value_sort == variable.sort {
        return Some(value.clone());
    }
    sorts
        .check_subsort(&value_sort, &variable.sort)
        .ok()
        .filter(|is_subsort| *is_subsort)
        .map(|_| Term::injection(value_sort, variable.sort, value.clone()))
}

/// The two sides of the equation `predicate` states, for extraction to orient: the operands of
/// a comparison that `crate::simplify::equation_comparison` reads, where its value states their
/// equality (`==Int` or `==K` equal to `true`, `=/=Int` or `=/=K` equal to `false`), read by
/// `crate::simplify::comparison_operands`; else the two sides of any other equation.
///
/// Extraction reads two `KEQUAL` operands neither of which is a one-item K sequence as they are
/// (`OperandReading::SequenceItemsOrTerms`), where the goal side reads none: a binding is made
/// only where one side is a variable, and replacing the variable by the other side is
/// equivalent to the equation whatever the other side's shape.
fn substitution_equality(predicate: &Predicate, sorts: &SortGraph) -> Option<(Term, Term)> {
    let Predicate::Equals(left, right) = predicate else {
        return None;
    };
    // `true` and `false` are the Booleans only at a `SortBool` the definition hooks `BOOL.Bool`
    // (kk:t405-hook-attribute D), which the sort graph records.
    let boolean = |term: &Term| match term.kind() {
        TermKind::DomainValue { sort, value } if sorts.reads_as(sort, DomainKind::Bool) => {
            match value.as_utf8().ok()? {
                "true" => Some(true),
                "false" => Some(false),
                _ => None,
            }
        }
        _ => None,
    };
    if let Some(expected) = boolean(right)
        && let Some(operands) = stated_equation(left, expected, sorts)
    {
        return Some(operands);
    }
    if let Some(expected) = boolean(left)
        && let Some(operands) = stated_equation(right, expected, sorts)
    {
        return Some(operands);
    }
    Some((left.clone(), right.clone()))
}

/// The operands whose equality `term = expected` states, where `term` is a comparison that
/// `crate::simplify::equation_comparison` reads and `expected` is its value on equal operands.
fn stated_equation(term: &Term, expected: bool, sorts: &SortGraph) -> Option<(Term, Term)> {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return None;
    };
    let hook = symbol.attributes.hook.as_deref()?;
    if equation_comparison(hook)? != expected {
        return None;
    }
    comparison_operands(sorts, hook, arguments, OperandReading::SequenceItemsOrTerms)
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use crate::{
        matching::SortGraph,
        term::{CollectionSymbols, ListDefinition, Sort, Symbol},
    };

    use super::*;

    fn sort() -> Sort {
        Sort::simple("SomeSort")
    }

    /// The sort graph of a definition whose `SortBool` carries the hook `BOOL.Bool`, so that its
    /// `true` and `false` are the Booleans the comparisons below are equal to.
    fn booleans() -> SortGraph {
        SortGraph::default().with_builtin_readings([(
            Sort::builtin(k_rust_kore::names::BuiltinSort::Bool),
            DomainKind::Bool,
        )])
    }

    fn variable(name: &str) -> Variable {
        Variable::new(name, sort())
    }

    fn var(name: &str) -> Term {
        Term::variable(variable(name))
    }

    fn con1(argument: Term) -> Term {
        Term::application(
            Arc::new(Symbol::constructor("con1", vec![sort()], sort())),
            Vec::new(),
            vec![argument],
        )
    }

    fn integer_equality(left: Term, right: Term) -> Predicate {
        let int_sort = sort();
        let bool_sort = Sort::simple("SortBool");
        let mut symbol = Symbol::constructor("intEq", vec![int_sort, int_sort], bool_sort);
        symbol.attributes.hook = Some("INT.eq".into());
        Predicate::Equals(
            Term::application(Arc::new(symbol), Vec::new(), vec![left, right]),
            Term::raw_domain_value(bool_sort, "true"),
        )
    }

    fn k_sequence(item: Term) -> Term {
        let item_sort = item.sort();
        let k_item_sort = Sort::simple("SortKItem");
        let k_sort = Sort::simple("SortK");
        Term::application(
            Arc::new(Symbol::constructor(
                "kseq",
                vec![k_item_sort, k_sort],
                k_sort,
            )),
            Vec::new(),
            vec![
                Term::injection(item_sort, k_item_sort, item),
                Term::application(
                    Arc::new(Symbol::constructor("dotk", Vec::new(), k_sort)),
                    Vec::new(),
                    Vec::new(),
                ),
            ],
        )
    }

    fn k_equality(hook: &str, expected: bool, left: Term, right: Term) -> Predicate {
        let k_sort = Sort::simple("SortK");
        let bool_sort = Sort::simple("SortBool");
        let mut symbol = Symbol::constructor(
            if hook == "KEQUAL.eq" {
                "kEqual"
            } else {
                "kNotEqual"
            },
            vec![k_sort, k_sort],
            bool_sort,
        );
        symbol.attributes.hook = Some(hook.into());
        Predicate::Equals(
            Term::application(
                Arc::new(symbol),
                Vec::new(),
                vec![k_sequence(left), k_sequence(right)],
            ),
            Term::raw_domain_value(bool_sort, expected.to_string()),
        )
    }

    #[test]
    fn substitutes_through_applications_and_conjunctions() {
        let substitution = Substitution::from([(variable("X"), con1(var("Y")))]);
        assert_eq!(
            substitute(&con1(var("X")), &substitution),
            con1(con1(var("Y")))
        );
        assert_eq!(
            substitute(&Term::and(con1(var("X")), con1(var("Y"))), &substitution),
            Term::and(con1(con1(var("Y"))), con1(var("Y")))
        );
    }

    #[test]
    fn composition_is_idempotent() {
        let substitution = Substitution::from([(variable("X"), con1(var("Y")))]);
        assert_eq!(compose(&substitution, &substitution), substitution);
    }

    #[test]
    fn composition_is_transitive_and_saturating() {
        let new = Substitution::from([(variable("X"), var("Z"))]);
        let old = Substitution::from([(variable("Y"), var("X"))]);
        assert_eq!(
            compose(&new, &old),
            Substitution::from([(variable("X"), var("Z")), (variable("Y"), var("Z")),])
        );
    }

    #[test]
    fn extracts_and_saturates_acyclic_constraint_substitutions() {
        let value = Term::raw_domain_value(sort(), "value");
        let constraints = vec![
            Predicate::Equals(var("Y"), con1(var("X"))),
            Predicate::Equals(var("X"), value.clone()),
        ];

        let (substitution, remaining) = extract_substitution(&constraints, &booleans());

        assert!(remaining.is_empty());
        assert_eq!(substitution[&variable("X")], value.clone());
        assert_eq!(substitution[&variable("Y")], con1(value));
    }

    #[test]
    fn extracts_substitutions_from_hooked_integer_equalities() {
        let value = Term::raw_domain_value(sort(), "value");
        let constraint = integer_equality(var("X"), value.clone());

        let (substitution, remaining) =
            extract_substitution(std::slice::from_ref(&constraint), &booleans());

        assert_eq!(substitution, Substitution::from([(variable("X"), value)]));
        assert!(remaining.is_empty());
        // The same comparison where `SortBool` has no hook (a graph that records none): its
        // `true` is no Boolean (kk:t405-hook-attribute D), so it states no equation.
        let (substitution, remaining) =
            extract_substitution(std::slice::from_ref(&constraint), &SortGraph::default());
        assert!(substitution.is_empty());
        assert_eq!(remaining, [constraint]);
    }

    #[test]
    fn extract_substitution_for_orients_toward_bindable_variables() {
        let x = variable("X");
        let z = variable("Z");
        let value = Term::raw_domain_value(sort(), "value");
        let injected_z =
            Term::injection(sort(), Sort::simple("SortKItem"), Term::variable(z.clone()));
        let injected_value = Term::injection(sort(), Sort::simple("SortKItem"), value.clone());
        let constraints = vec![
            Predicate::Equals(Term::variable(x.clone()), Term::variable(z.clone())),
            Predicate::Equals(injected_z, injected_value),
        ];

        let (substitution, remaining) =
            extract_substitution_for(&constraints, &BTreeSet::from([z.clone()]), &booleans());

        assert!(
            substitution.is_empty(),
            "duplicate definitions stay predicates"
        );
        assert_eq!(remaining, constraints);

        let (substitution, remaining) = extract_substitution_for(
            &constraints[1..],
            &BTreeSet::from([variable("Z")]),
            &booleans(),
        );
        assert_eq!(
            substitution,
            Substitution::from([(variable("Z"), Term::raw_domain_value(sort(), "value"))])
        );
        assert!(remaining.is_empty());
    }

    #[test]
    fn extract_substitution_for_never_binds_unselected_variables() {
        let constraint = Predicate::Equals(var("X"), con1(var("Y")));

        let (substitution, remaining) = extract_substitution_for(
            std::slice::from_ref(&constraint),
            &BTreeSet::from([variable("Z")]),
            &booleans(),
        );

        assert!(substitution.is_empty());
        assert_eq!(remaining, [constraint]);
    }

    #[test]
    fn extracts_substitutions_from_kequal_kseq_equalities() {
        let value = con1(var("X"));
        for constraint in [
            k_equality("KEQUAL.eq", true, var("Y"), value.clone()),
            k_equality("KEQUAL.eq", true, value.clone(), var("Y")),
            k_equality("KEQUAL.ne", false, var("Y"), value.clone()),
        ] {
            let (substitution, remaining) = extract_substitution(&[constraint], &booleans());

            assert_eq!(
                substitution,
                Substitution::from([(variable("Y"), value.clone())])
            );
            assert!(remaining.is_empty());
        }
    }

    #[test]
    fn reinjects_a_subsort_operand_of_a_kequal_binding() {
        let int_sort = Sort::simple("SortInt");
        let exp_sort = Sort::simple("SortExp");
        let variable = Variable::new("X", exp_sort);
        let value = Term::raw_domain_value(int_sort, "5");
        let constraint = k_equality(
            "KEQUAL.eq",
            true,
            Term::variable(variable.clone()),
            value.clone(),
        );
        let mut sorts = booleans();
        sorts.insert("SortExp", [Arc::<str>::from("SortInt")]);

        let (substitution, remaining) = extract_substitution(&[constraint], &sorts);

        assert_eq!(
            substitution,
            Substitution::from([(variable, Term::injection(int_sort, exp_sort, value),)])
        );
        assert!(remaining.is_empty());
    }

    #[test]
    fn keeps_kequal_bindings_with_incomparable_sorts_as_predicates() {
        let foo_sort = Sort::simple("SortFoo");
        let bar_sort = Sort::simple("SortBar");
        let variable = Variable::new("X", foo_sort);
        let value = Term::raw_domain_value(bar_sort, "bar");
        let constraint = k_equality("KEQUAL.eq", true, Term::variable(variable), value);
        let mut sorts = booleans();
        sorts.insert("SortFoo", std::iter::empty());

        let (substitution, remaining) =
            extract_substitution(std::slice::from_ref(&constraint), &sorts);

        assert!(substitution.is_empty());
        assert_eq!(remaining, [constraint]);
    }

    /// `hook(left, right) = expected`, of a Boolean function hooked `hook` whose two operands
    /// are of `left`'s sort.
    fn hooked_comparison(hook: &str, expected: bool, left: Term, right: Term) -> Predicate {
        let operand_sort = left.sort();
        let bool_sort = Sort::simple("SortBool");
        let mut symbol =
            Symbol::constructor("compare", vec![operand_sort, operand_sort], bool_sort);
        symbol.attributes.hook = Some(hook.into());
        Predicate::Equals(
            Term::application(Arc::new(symbol), Vec::new(), vec![left, right]),
            Term::raw_domain_value(bool_sort, expected.to_string()),
        )
    }

    /// An item of a one-item K sequence that is a `KItem` itself, not an injection into
    /// `KItem`, is read as the item: `kseq(Y:KItem, dotk) ==K kseq(inj(con1(X)), dotk)` binds
    /// `Y` to the injection of `con1(X)`.
    #[test]
    fn reads_a_kitem_item_of_a_kequal_operand_as_it_is() {
        let k_item_sort = Sort::simple("SortKItem");
        let k_sort = Sort::simple("SortK");
        let item = Variable::new("Y", k_item_sort);
        let value = con1(var("X"));
        let one_item = Term::application(
            Arc::new(Symbol::constructor(
                "kseq",
                vec![k_item_sort, k_sort],
                k_sort,
            )),
            Vec::new(),
            vec![
                Term::variable(item.clone()),
                Term::application(
                    Arc::new(Symbol::constructor("dotk", Vec::new(), k_sort)),
                    Vec::new(),
                    Vec::new(),
                ),
            ],
        );
        let constraint = hooked_comparison("KEQUAL.eq", true, one_item, k_sequence(value.clone()));
        let mut sorts = booleans();
        sorts.insert("SortKItem", [Arc::<str>::from("SomeSort")]);

        let (substitution, remaining) = extract_substitution(&[constraint], &sorts);

        assert_eq!(
            substitution,
            Substitution::from([(item, Term::injection(sort(), k_item_sort, value))])
        );
        assert!(remaining.is_empty());
    }

    /// A pair of a one-item K sequence and an operand that is none is not read: a function
    /// hooked `KEQUAL` on `KItem` and `K` compares `Y:KItem` with `kseq(inj(con1(X)), dotk)`, two
    /// terms of different sorts, which states no `\equals` of terms of one sort, and the
    /// constraint stays a predicate. The cause is the bare `Y`: the same comparison with `Y` in
    /// its one-item sequence binds it.
    #[test]
    fn reads_no_kequal_pair_of_a_one_item_sequence_and_an_operand_that_is_none() {
        let k_item_sort = Sort::simple("SortKItem");
        let k_sort = Sort::simple("SortK");
        let bool_sort = Sort::simple("SortBool");
        let item = Variable::new("Y", k_item_sort);
        let value = con1(var("X"));
        let comparison = |left: Term| {
            let mut symbol =
                Symbol::constructor("kItemEqual", vec![left.sort(), k_sort], bool_sort);
            symbol.attributes.hook = Some("KEQUAL.eq".into());
            Predicate::Equals(
                Term::application(
                    Arc::new(symbol),
                    Vec::new(),
                    vec![left, k_sequence(value.clone())],
                ),
                Term::raw_domain_value(bool_sort, "true"),
            )
        };
        let in_sequence = Term::application(
            Arc::new(Symbol::constructor(
                "kseq",
                vec![k_item_sort, k_sort],
                k_sort,
            )),
            Vec::new(),
            vec![
                Term::variable(item.clone()),
                Term::application(
                    Arc::new(Symbol::constructor("dotk", Vec::new(), k_sort)),
                    Vec::new(),
                    Vec::new(),
                ),
            ],
        );
        let mut sorts = booleans();
        sorts.insert("SortKItem", [Arc::<str>::from("SomeSort")]);

        let (substitution, remaining) = extract_substitution(&[comparison(in_sequence)], &sorts);
        assert_eq!(
            substitution,
            Substitution::from([(
                item.clone(),
                Term::injection(sort(), k_item_sort, value.clone())
            )])
        );
        assert!(remaining.is_empty());

        let bare = comparison(Term::variable(item));
        let (substitution, remaining) = extract_substitution(std::slice::from_ref(&bare), &sorts);
        assert!(substitution.is_empty());
        assert_eq!(remaining, [bare]);
    }

    /// The operands of a function hooked `KEQUAL` that are no one-item K sequences, of one sort,
    /// are read as they are: `Y ==K con1(X)` on `SomeSort`, and `=/=K` of the two being `false`,
    /// bind `Y` to `con1(X)`.
    #[test]
    fn reads_kequal_operands_of_one_sort_that_are_no_sequences_as_they_are() {
        let value = con1(var("X"));
        for constraint in [
            hooked_comparison("KEQUAL.eq", true, var("Y"), value.clone()),
            hooked_comparison("KEQUAL.ne", false, value.clone(), var("Y")),
        ] {
            let (substitution, remaining) = extract_substitution(&[constraint], &booleans());

            assert_eq!(
                substitution,
                Substitution::from([(variable("Y"), value.clone())])
            );
            assert!(remaining.is_empty());
        }
    }

    /// Extraction reads the `INT` and `KEQUAL` comparisons only, not every hook whose value is
    /// its operands' (dis)equality: `X ==String v` and `X ==Bool v` stay predicates, and the
    /// cause is the hook alone, since the same constraint hooked `INT.eq` binds `X` to `v`.
    #[test]
    fn extracts_no_binding_from_a_string_or_bool_comparison() {
        let value = Term::raw_domain_value(sort(), "value");
        let integer = hooked_comparison("INT.eq", true, var("X"), value.clone());
        let (substitution, remaining) = extract_substitution(&[integer], &booleans());
        assert_eq!(
            substitution,
            Substitution::from([(variable("X"), value.clone())])
        );
        assert!(remaining.is_empty());

        for hook in ["STRING.eq", "BOOL.eq"] {
            let constraint = hooked_comparison(hook, true, var("X"), value.clone());
            let (substitution, remaining) =
                extract_substitution(std::slice::from_ref(&constraint), &booleans());
            assert!(substitution.is_empty(), "{hook}");
            assert_eq!(remaining, [constraint], "{hook}");
        }
    }

    #[test]
    fn round_trips_backend_substitution_predicates() {
        let int_sort = Sort::simple("SortInt");
        let exp_sort = Sort::simple("SortExp");
        let list_sort = Sort::simple("SortList");
        let element_sort = Sort::simple("SortElement");
        let list_definition = Arc::new(ListDefinition {
            symbols: CollectionSymbols {
                unit: "listUnit".into(),
                element: "listItem".into(),
                concat: "listConcat".into(),
            },
            element_sort: Sort::simple("SortElement"),
            list_sort: "SortList".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let substitution = Substitution::from([
            (
                Variable::new("EXP", exp_sort),
                Term::injection(int_sort, exp_sort, Term::raw_domain_value(int_sort, "5")),
            ),
            (
                Variable::new("LIST", list_sort),
                Term::list(
                    list_definition,
                    vec![Term::raw_domain_value(element_sort, "item")],
                    None,
                ),
            ),
        ]);
        let predicates = substitution
            .iter()
            .map(|(variable, value)| {
                Predicate::Equals(Term::variable(variable.clone()), value.clone())
            })
            .collect::<Vec<_>>();

        assert_eq!(
            extract_substitution(&predicates, &booleans()),
            (substitution, Vec::new())
        );
    }

    #[test]
    fn breaks_cycles_and_retains_one_equation_per_component() {
        let constraints = vec![
            Predicate::Equals(var("Y"), con1(var("X"))),
            Predicate::Equals(var("X"), var("Y")),
        ];

        let (substitution, remaining) = extract_substitution(&constraints, &booleans());

        assert_eq!(
            substitution,
            Substitution::from([(variable("Y"), con1(var("X")))])
        );
        assert_eq!(remaining, [Predicate::Equals(var("X"), var("Y"))]);
    }

    #[test]
    fn retains_ambiguous_bindings_as_predicates() {
        let constraints = vec![
            Predicate::Equals(var("X"), var("Y")),
            Predicate::Equals(var("X"), con1(var("Y"))),
        ];

        let (substitution, remaining) = extract_substitution(&constraints, &booleans());

        assert!(substitution.is_empty());
        assert_eq!(remaining, constraints);
    }

    #[test]
    fn shared_dag_substitution_stays_linear_instead_of_exponential() {
        let sort = Sort::simple("SortS");
        let pair = Arc::new(Symbol::constructor("pair", vec![sort, sort], sort));
        let mut dag = Term::variable(Variable::new("X", sort));
        // 40-level binary DAG: 41 unique nodes, 2^40 (~10^12) tree paths.
        for _ in 0..40 {
            dag = Term::application(Arc::clone(&pair), Vec::new(), vec![dag.clone(), dag]);
        }
        let replacement = Term::raw_domain_value(sort, "42");
        let substitution = Substitution::from([(Variable::new("X", sort), replacement.clone())]);
        let started = std::time::Instant::now();
        let substituted = substitute(&dag, &substitution);
        assert!(
            started.elapsed() < std::time::Duration::from_secs(1),
            "DAG substitution took {:?}",
            started.elapsed()
        );
        // Verify structure by walking down the left spine to depth 40: outer levels share the
        // memoized `Arc`, and every level has identical left/right children.
        let mut cursor = &substituted;
        for depth in 0..40 {
            let TermKind::Application { arguments, .. } = cursor.kind() else {
                panic!("expected application");
            };
            if depth < 20 {
                assert!(arguments[0].ptr_eq(&arguments[1]), "depth {depth}");
            }
            assert_eq!(arguments[0], arguments[1]);
            cursor = &arguments[0];
        }
        assert_eq!(cursor, &replacement);
    }
}

#[cfg(test)]
pub(crate) mod saturation_tests;
