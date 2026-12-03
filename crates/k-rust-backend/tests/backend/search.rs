//! Public contracts of `k_rust_backend::search`: the diagnostics of search result entries, and
//! the identity of results, which a state-set execution shares.

use k_rust_backend::{
    definition::BackendDefinition,
    diagnostic::{self, BackendDiagnostic},
    rewrite::{ExecutionOptions, Pattern, TraceKind, execute},
    rule::Predicate,
    search::{
        IncompleteSearch, PathWitness, SearchEnd, SearchOptions, SearchResult, SearchState,
        SearchType, search_graph, search_graph_disjunction_with_solver_and_observer,
        search_graph_with_solver, search_paths, search_paths_with_solver, search_pattern,
        search_pattern_paths,
    },
    simplify::BudgetSubject,
    smt::{NoSolver, SmtSolver},
    term::TermKind,
};
use k_rust_kore::kore::parser::parse_definition;
#[cfg(feature = "z3")]
use k_rust_kore::kore::{ast as kore, parser::parse_pattern};

use crate::support::{
    ceil_div_definition, condition_exhausted, internal_term, rule, search_definition,
};

/// `start => held(g(a))`, and `start => b` when `branching`.
fn growing_definition(branching: bool) -> BackendDefinition {
    let mut rules = rule("to-g", "start{}()", "held{}(g{}(a{}()))");
    if branching {
        rules.push_str(&rule("to-b", "start{}()", "b{}()"));
    }
    search_definition(&rules)
}

fn start(definition: &BackendDefinition) -> Pattern {
    Pattern {
        term: internal_term(definition, "start{}()"),
        constraints: Vec::new(),
    }
}

fn options(search_type: SearchType) -> SearchOptions {
    SearchOptions {
        search_type,
        max_simplification_iterations: 3,
        ..SearchOptions::default()
    }
}

fn term_exhausted(limit: usize) -> BackendDiagnostic {
    BackendDiagnostic::SimplificationBudgetExhausted {
        limit,
        subject: BudgetSubject::Term,
    }
}

/// The reading a default search records where its work uses a constructor term of these
/// fixtures as at most one element: each is a constructor the reader's test selects with its
/// one-value sentence (form F1) written, so kk:t400's `one-value` fixes its count, whatever
/// `functional{}()` says (ruling a8 (1)). The step itself asks no successor count.
fn one_value() -> BackendDiagnostic {
    BackendDiagnostic::ParameterReading(crate::support::ONE_VALUE)
}

/// The readings a default search records where its work (a step's normalization, a match) uses
/// a constructor term of these fixtures as at most one element: the constructors are also
/// written `functional{}()`, so that count rests on the pair, t400's `one-value` or kk:t397's
/// `functional-axiom`, either sufficing, at every site that asks it (ruling a8, 2026-12-02, (c):
/// the pair comes from the symbol), not only at an end.
///
/// Re-recorded (ruling a8 (c)): the work other than the end read `one-value` alone before the
/// pair reached every site.
fn pair() -> Vec<BackendDiagnostic> {
    vec![
        one_value(),
        BackendDiagnostic::ParameterReading(crate::support::FUNCTIONAL_AXIOM),
    ]
}

/// [`pair`] followed by `diagnostics`: the path facts of a path whose work read it, with the
/// readings first.
fn counted(diagnostics: impl IntoIterator<Item = BackendDiagnostic>) -> Vec<BackendDiagnostic> {
    pair().into_iter().chain(diagnostics).collect()
}

/// `diagnostics` followed by [`pair`]: what a result reports whose path's steps wrote a
/// constructor term of these fixtures, its path's diagnostics and then the count asked as it is
/// retained, a result claiming each element of its pattern is reached (ruling a8, which sites
/// ask t400: search results are ends). A depth-bound entry reports its reached term, the claim
/// a result makes, and asks too (ruling a8, 2026-12-02); other incomplete entries ask nothing.
///
/// Re-recorded (ruling a8, 2026-12-02): these constructors are also written `functional{}()`, so
/// an end's count rests on the pair, t400's `one-value` or kk:t397's `functional-axiom`, either
/// sufficing, and a default search records both (`one-value` first, the point its strict stop
/// names), as other work at these constructors does ([`counted`]).
fn owing(diagnostics: impl IntoIterator<Item = BackendDiagnostic>) -> Vec<BackendDiagnostic> {
    diagnostics.into_iter().chain(pair()).collect()
}

fn head(pattern: &Pattern) -> &str {
    match pattern.term.kind() {
        TermKind::Application { symbol, .. } => symbol.name.as_ref(),
        term => panic!("expected an application, found {term:?}"),
    }
}

fn state_headed<'a>(states: &'a [SearchState], name: &str) -> &'a SearchState {
    states
        .iter()
        .find(|state| head(&state.pattern) == name)
        .unwrap_or_else(|| panic!("no state headed by {name}: {states:?}"))
}

fn witness_headed<'a>(witnesses: &'a [PathWitness], name: &str) -> &'a PathWitness {
    witnesses
        .iter()
        .find(|witness| head(&witness.pattern) == name)
        .unwrap_or_else(|| panic!("no witness headed by {name}: {witnesses:?}"))
}

/// The rewrite rule the path of `trace` took last.
fn last_rule(trace: &[k_rust_backend::rewrite::TraceEntry]) -> &str {
    trace
        .iter()
        .rev()
        .find(|entry| entry.kind == TraceKind::Rewrite)
        .map(|entry| entry.unique_id.as_str())
        .expect("the path took a rewrite rule")
}

/// A pattern `X:SortS{}` constrained by `symbol(X) == ok`.
fn target_where(definition: &BackendDefinition, symbol: &str) -> Pattern {
    Pattern {
        term: internal_term(definition, "X:SortS{}"),
        constraints: vec![Predicate::Equals(
            internal_term(definition, &format!("{symbol}{{}}(X:SortS{{}})")),
            internal_term(definition, "ok{}()"),
        )],
    }
}

/// A Final search whose only result exhausted the budget returns that state with the
/// exhaustion, with no collector around the call, and reports no incompleteness: exhaustion
/// loses no successor.
#[test]
fn a_final_state_carries_the_budget_exhaustion_of_its_path() {
    let definition = growing_definition(false);

    let result = search_graph(&definition, start(&definition), options(SearchType::Final));

    let [state] = result.states.as_slice() else {
        panic!("expected one final state, found {:?}", result.states);
    };
    assert_eq!(head(&state.pattern), "held");
    assert_eq!(state.diagnostics, owing([term_exhausted(3)]));
    assert_eq!(result.incomplete, []);
}

/// Only the state whose path reached the exhausting equation carries its diagnostic.
#[test]
fn state_search_attributes_a_diagnostic_to_the_branch_that_emitted_it_only() {
    let definition = growing_definition(true);

    let result = search_graph(&definition, start(&definition), options(SearchType::Final));

    assert_eq!(result.states.len(), 2, "{:?}", result.states);
    assert_eq!(
        state_headed(&result.states, "held").diagnostics,
        owing([term_exhausted(3)])
    );
    assert_eq!(state_headed(&result.states, "b").diagnostics, owing([]));
    assert_eq!(result.incomplete, []);
}

/// Each path witness carries its own path's diagnostics.
#[test]
fn path_search_attributes_a_diagnostic_to_the_witness_that_emitted_it_only() {
    let definition = growing_definition(true);

    let result = search_paths(&definition, start(&definition), options(SearchType::Final));

    assert_eq!(result.witnesses.len(), 2, "{:?}", result.witnesses);
    assert_eq!(
        witness_headed(&result.witnesses, "held").diagnostics,
        owing([term_exhausted(3)])
    );
    assert_eq!(
        witness_headed(&result.witnesses, "b").diagnostics,
        owing([])
    );
    assert_eq!(result.incomplete, []);
}

/// A caller collecting around a search, as a same-thread adapter does, receives every
/// diagnostic in emission order under the collection's rules, although the search now collects
/// per unit of work inside. The expected lists are the ones these collections returned before
/// search collected per state (8377a862): for the growing branches, one exhaustion for each
/// simplification of the `g` state (its normalization, which the step that produced it does to
/// settle its successor's count, `step::with_successor_count`, and the state takes as its own
/// instead of simplifying itself again; its externalisation as a result). The t400 reading is a
/// path fact, not an emitted diagnostic, so a collector does not receive it from a step. For the
/// pattern searches, `norm-c`'s exhaustion on the path to `c`, then the `one-value` that work
/// emits where it uses a constructor term of these fixtures as at most one element (their F1
/// sentences written, ruling a8 (1)), then the match conditions' `check-ok` (or `stall-ok`)
/// exhaustion, each recorded once.
#[test]
fn a_collector_around_search_sees_every_diagnostic_of_every_path() {
    let definition = growing_definition(true);

    let (states, collected_states) = diagnostic::collect(|| {
        search_graph(&definition, start(&definition), options(SearchType::Final))
    });
    let (paths, collected_paths) = diagnostic::collect(|| {
        search_paths(&definition, start(&definition), options(SearchType::Final))
    });

    let growing = [term_exhausted(3), term_exhausted(3)];
    assert_eq!(collected_states, growing);
    assert_eq!(collected_paths, growing);
    assert_eq!(
        state_headed(&states.states, "held").diagnostics,
        owing([term_exhausted(3)])
    );
    assert_eq!(
        witness_headed(&paths.witnesses, "held").diagnostics,
        owing([term_exhausted(3)])
    );

    let definition = normalizing_definition();
    for (symbol, rule_id) in [("check", "check-ok"), ("stall", "stall-ok")] {
        let target = target_where(&definition, symbol);
        let (_, collected_states) = diagnostic::collect(|| {
            search_pattern(
                &definition,
                start(&definition),
                &target,
                options(SearchType::Final),
            )
        });
        let (_, collected_paths) = diagnostic::collect(|| {
            search_pattern_paths(
                &definition,
                start(&definition),
                &target,
                options(SearchType::Final),
            )
        });
        let expected = [
            &condition_exhausted(&definition, "norm-c", 3)[..],
            &pair(),
            &condition_exhausted(&definition, rule_id, 3),
        ]
        .concat();
        assert_eq!(collected_states, expected, "{symbol}");
        assert_eq!(collected_paths, expected, "{symbol}");
    }
}

/// Two paths reach `c` at depth 1: `to-c` directly, `to-norm` through `norm(a)`, whose
/// simplification to `c` exhausts the budget on `norm-c`'s condition. State-set search keeps one
/// of the converging states: whichever it keeps reports the diagnostics of the path its trace
/// records, and the dropped duplicate takes its own with it; a collector around the search still
/// receives them.
#[test]
fn a_deduplicated_state_keeps_the_diagnostics_of_its_recorded_path() {
    for rules in [["to-c", "to-norm"], ["to-norm", "to-c"]] {
        let definition = search_definition(
            &rules
                .iter()
                .map(|label| match *label {
                    "to-c" => rule("to-c", "start{}()", "c{}()"),
                    _ => rule("to-norm", "start{}()", "norm{}(a{}())"),
                })
                .collect::<String>(),
        );

        let (result, collected) = diagnostic::collect(|| {
            search_graph(&definition, start(&definition), options(SearchType::Final))
        });

        let [state] = result.states.as_slice() else {
            panic!("expected one deduplicated state, found {:?}", result.states);
        };
        assert_eq!(head(&state.pattern), "c");
        match last_rule(&state.trace) {
            "to-c" => assert_eq!(state.diagnostics, counted([]), "{rules:?}"),
            "to-norm" => assert_eq!(
                state.diagnostics,
                counted(condition_exhausted(&definition, "norm-c", 3)),
                "{rules:?}"
            ),
            other => panic!("unexpected rule {other}"),
        }
        // The collector also receives the readings the search reads ([`pair`]), once.
        assert_eq!(
            collected,
            [&condition_exhausted(&definition, "norm-c", 3)[..], &pair(),].concat(),
            "{rules:?}"
        );
    }
}

/// `start => b` and `start => norm(b)`: the second path reaches `c` through `norm-c`, whose
/// condition exhausts the budget when the state is simplified.
fn normalizing_definition() -> BackendDefinition {
    search_definition(
        &[
            rule("to-b", "start{}()", "b{}()"),
            rule("to-norm", "start{}()", "norm{}(b{}())"),
        ]
        .concat(),
    )
}

/// Matching a state against a target whose condition exhausts the budget (`check-ok`) records
/// the exhaustion on the match, not on the state or witness it matched, which keeps its own
/// path's list (`norm-c` on the path to `c`).
#[test]
fn a_match_records_its_own_diagnostics_apart_from_its_state() {
    let definition = normalizing_definition();
    let target = target_where(&definition, "check");

    let states = search_pattern(
        &definition,
        start(&definition),
        &target,
        options(SearchType::Final),
    );
    let paths = search_pattern_paths(
        &definition,
        start(&definition),
        &target,
        options(SearchType::Final),
    );

    assert_eq!(states.incomplete, []);
    assert_eq!(states.matches.len(), 2, "{:?}", states.matches);
    for found in &states.matches {
        let path = match head(&found.state.pattern) {
            "b" => counted([]),
            "c" => counted(condition_exhausted(&definition, "norm-c", 3)),
            other => panic!("unexpected match on {other}"),
        };
        assert_eq!(found.state.diagnostics, path);
        assert_eq!(found.diagnostics, matched(&definition));
    }

    assert_eq!(paths.incomplete, []);
    assert_eq!(paths.matches.len(), 2, "{:?}", paths.matches);
    for found in &paths.matches {
        let path = match head(&found.witness.pattern) {
            "b" => counted([]),
            "c" => counted(condition_exhausted(&definition, "norm-c", 3)),
            other => panic!("unexpected match on {other}"),
        };
        assert_eq!(found.witness.diagnostics, path);
        assert_eq!(found.diagnostics, matched(&definition));
    }
}

/// The match's own diagnostics: `check-ok`'s exhaustion, then the readings the match reads
/// where it uses a constructor term of these fixtures as at most one element ([`pair`]).
fn matched(definition: &BackendDefinition) -> Vec<BackendDiagnostic> {
    [&condition_exhausted(definition, "check-ok", 3)[..], &pair()].concat()
}

/// A match left undecided (`stall-ok`'s condition exhausts the budget and stays open) is
/// reported as an incomplete entry, which has no match entry: its state carries the path's
/// diagnostics followed by those of the undecided match, each distinct diagnostic once.
#[test]
fn an_undecided_match_reports_its_diagnostics_on_the_incomplete_entry() {
    let definition = normalizing_definition();
    let target = target_where(&definition, "stall");

    let states = search_pattern(
        &definition,
        start(&definition),
        &target,
        options(SearchType::Final),
    );
    let paths = search_pattern_paths(
        &definition,
        start(&definition),
        &target,
        options(SearchType::Final),
    );

    let [stall_predicates, stall_rule] = condition_exhausted(&definition, "stall-ok", 3);
    let [_, norm_rule] = condition_exhausted(&definition, "norm-c", 3);
    for (matches, incomplete) in [
        (states.matches.len(), &states.incomplete),
        (paths.matches.len(), &paths.incomplete),
    ] {
        assert_eq!(matches, 0);
        assert_eq!(incomplete.len(), 2, "{incomplete:?}");
        for entry in incomplete {
            let (IncompleteSearch::Smt { state, .. } | IncompleteSearch::Match { state, .. }) =
                entry
            else {
                panic!("expected an undecided match, found {entry:?}");
            };
            let expected = match head(&state.pattern) {
                "b" => counted([stall_predicates.clone(), stall_rule.clone()]),
                "c" => counted([
                    stall_predicates.clone(),
                    norm_rule.clone(),
                    stall_rule.clone(),
                ]),
                other => panic!("unexpected undecided match on {other}"),
            };
            assert_eq!(state.diagnostics, expected);
        }
    }
}

/// `start => b requires g(a) == g(a)` and `start => c`: deciding `to-b`'s condition exhausts
/// the budget in the rewrite step. The step attributes that work to the candidate it produced,
/// so only the path through `to-b` carries it, in state-set and path search alike.
#[test]
fn a_step_candidates_work_is_on_that_candidates_path_only() {
    let definition = search_definition(
        &[
            r#"
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(
                        start{}(),
                        \equals{SortS{}, SortS{}}(g{}(a{}()), g{}(a{}()))
                    ),
                    \and{SortS{}}(b{}(), \top{SortS{}}())
                ) [label{}("to-b")]"#
                .to_owned(),
            rule("to-c", "start{}()", "c{}()"),
        ]
        .concat(),
    );

    let states = search_graph(&definition, start(&definition), options(SearchType::Final));
    let paths = search_paths(&definition, start(&definition), options(SearchType::Final));

    assert_eq!(states.states.len(), 2, "{:?}", states.states);
    let condition = [BackendDiagnostic::SimplificationBudgetExhausted {
        limit: 3,
        subject: BudgetSubject::Predicates,
    }];
    assert_eq!(
        state_headed(&states.states, "b").diagnostics,
        owing(condition.clone())
    );
    assert_eq!(state_headed(&states.states, "c").diagnostics, owing([]));
    assert_eq!(
        witness_headed(&paths.witnesses, "b").diagnostics,
        owing(condition)
    );
    assert_eq!(witness_headed(&paths.witnesses, "c").diagnostics, owing([]));
}

/// An incomplete entry reports its state with the diagnostics of that state's path.
#[test]
fn an_incomplete_entry_carries_its_states_path_diagnostics() {
    let definition = growing_definition(false);

    let result = search_graph(
        &definition,
        start(&definition),
        SearchOptions {
            max_depth: 1,
            ..options(SearchType::Star)
        },
    );

    assert_eq!(
        state_headed(&result.states, "held").diagnostics,
        owing([term_exhausted(3)])
    );
    let [IncompleteSearch::DepthBound { state: bounded, .. }] = result.incomplete.as_slice() else {
        panic!(
            "expected one depth-bound entry, found {:?}",
            result.incomplete
        );
    };
    assert_eq!(head(&bounded.pattern), "held");
    // Re-recorded (ruling a8, 2026-12-02): the depth-bound entry reports `held`, which its
    // path's step wrote, so it asks the count as the result `held` does.
    assert_eq!(bounded.diagnostics, owing([term_exhausted(3)]));
}

/// `pair(X, X /Int 0)` denotes `⌈X /Int 0⌉ ∧ pair(X, X /Int 0)`, and the ceil axiom makes
/// `⌈X /Int 0⌉` the false `0 =/=Int 0`: the initial state has no instance, so it is neither a
/// result nor explored, and the one result the bound admits is `pair(1, 2)`. A path search from
/// it has no witness.
#[test]
fn an_initial_state_empty_by_its_term_definedness_is_no_result() {
    let definition = ceil_div_definition();
    let state = |term: &str| Pattern {
        term: internal_term(&definition, term),
        constraints: Vec::new(),
    };
    let empty = r#"pair{}(X:SortInt{}, divInt{}(X:SortInt{}, \dv{SortInt{}}("0")))"#;
    let defined = state(r#"pair{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2"))"#);

    let result = search_graph_disjunction_with_solver_and_observer(
        &definition,
        vec![state(empty), defined.clone()],
        SearchOptions {
            search_type: SearchType::Star,
            max_results: Some(1),
            ..SearchOptions::default()
        },
        &NoSolver,
        |_| {},
    );
    let patterns = result
        .states
        .iter()
        .map(|state| &state.pattern)
        .collect::<Vec<_>>();
    assert_eq!(patterns, [&defined]);

    let paths = search_paths_with_solver(
        &definition,
        state(empty),
        SearchOptions {
            search_type: SearchType::Star,
            ..SearchOptions::default()
        },
        &NoSolver,
    );
    assert!(paths.witnesses.is_empty(), "{:#?}", paths.witnesses);
}

/// A rewrite rule `left => \exists Y. held(Y)` labelled `label`.
fn existential_rule(label: &str, left: &str) -> String {
    existential_rule_into(label, left, "held")
}

/// A rewrite rule `left => \exists Y. head(Y)` labelled `label`.
fn existential_rule_into(label: &str, left: &str, head: &str) -> String {
    format!(
        r#"
                axiom{{}} \rewrites{{SortS{{}}}}(
                    \and{{SortS{{}}}}({left}, \top{{SortS{{}}}}()),
                    \exists{{SortS{{}}}}(Y:SortS{{}}, {head}{{}}(Y:SortS{{}}))
                ) [label{{}}("{label}")]"#
    )
}

/// Every step of `held(X) => \exists Y. held(Y)` from `held(c)` reaches `held(Y')` for a new
/// variable `Y'`, which denotes the configurations `held(Y)` denotes: the second step closes a
/// cycle, so the path search ends exhausted with the witnesses `held(c)` and `held(Y)`, well
/// inside the depth bound, although the request's counter names each step's variable apart.
/// A few states of a few nodes each: kilobytes, well under a second.
#[test]
fn a_path_through_a_right_hand_side_existential_ends_at_its_cycle() {
    let definition = search_definition(&existential_rule("again", "held{}(X:SortS{})"));
    let initial = Pattern {
        term: internal_term(&definition, "held{}(c{}())"),
        constraints: Vec::new(),
    };
    let result = search_paths(
        &definition,
        initial,
        SearchOptions {
            max_depth: 30,
            ..options(SearchType::Star)
        },
    );
    assert!(
        matches!(result.end, k_rust_backend::search::SearchEnd::Exhausted(_)),
        "{:?}",
        result.end
    );
    assert!(result.incomplete.is_empty(), "{:?}", result.incomplete);
    let depths = result
        .witnesses
        .iter()
        .map(|witness| witness.depth)
        .collect::<Vec<_>>();
    assert_eq!(depths, [0, 1], "{:?}", result.witnesses);
}

/// `start => l`, `start => r`, and both `l` and `r` rewrite to `\exists Y. held(Y)`: the two
/// branches reach `held(Y0)` and `held(Y1)` for two new variables, one state up to their names,
/// so the state search reports it once. A chain of n such diamonds therefore has n + 1 final
/// states at most, not 2^n. Kilobytes, well under a second.
#[test]
fn a_state_search_merges_branches_that_introduce_their_own_variables() {
    let rules = [
        rule("to-a", "start{}()", "a{}()"),
        rule("to-b", "start{}()", "b{}()"),
        existential_rule("a-held", "a{}()"),
        existential_rule("b-held", "b{}()"),
    ]
    .concat();
    let definition = search_definition(&rules);
    let result = search_graph(&definition, start(&definition), options(SearchType::Final));
    let [state] = result.states.as_slice() else {
        panic!("expected one merged final state, found {:?}", result.states);
    };
    assert_eq!(head(&state.pattern), "held");
    assert_eq!(state.depth, 2);
}

/// A variable of the initial pattern is a name of the request, shared by every state, so a
/// state that holds it is not merged with one that holds a variable a rewrite introduced:
/// from `held(X)`, `held(Z) => held(Z)` and `held(Z) => \exists Y. held(Y)` reach two
/// different states at depth 1. Kilobytes, well under a second.
#[test]
fn a_state_search_keeps_a_request_variable_apart_from_an_introduced_one() {
    let rules = [
        rule("same", "held{}(Z:SortS{})", "held{}(Z:SortS{})"),
        existential_rule("other", "held{}(Z:SortS{})"),
    ]
    .concat();
    let definition = search_definition(&rules);
    let request = internal_term(&definition, "X:SortS{}");
    let initial = Pattern {
        term: internal_term(&definition, "held{}(X:SortS{})"),
        constraints: Vec::new(),
    };
    let result = search_graph(
        &definition,
        initial,
        SearchOptions {
            max_depth: 1,
            ..options(SearchType::Star)
        },
    );
    // Both states sit at the depth bound; merging them would list one.
    let at_bound = result
        .incomplete
        .iter()
        .filter_map(|entry| match entry {
            IncompleteSearch::DepthBound { state, .. } => Some(state),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(at_bound.len(), 2, "{at_bound:?}");
    let TermKind::Variable(request) = request.kind() else {
        panic!("a variable");
    };
    assert_eq!(
        at_bound
            .iter()
            .filter(|state| state.pattern.term.attributes().variables.contains(request))
            .count(),
        1,
        "{at_bound:?}"
    );
}

/// The definition of the solution tests: constructors `s`, `d(SortS)`, `e`, `g`, `h`, `h2`, `k`
/// and the rules
///
/// ```text
/// s => \exists Y. d(Y)    d(Y) => e    e => g    g => \exists Y. d(Y)
/// e => h                  h => h2      h2 => d(k)
/// ```
///
/// From `s`, the states `d(Y)` for a new `Y` arise at depths 1 and 4 (the second through
/// `e => g => d(Y')`), and `d(k)` at depth 5.
fn solution_definition() -> BackendDefinition {
    let rules = [
        existential_rule_into("s-d", "s{}()", "d"),
        rule("d-e", "d{}(Y:SortS{})", "e{}()"),
        rule("e-g", "e{}()", "g{}()"),
        existential_rule_into("g-d", "g{}()", "d"),
        rule("e-h", "e{}()", "h{}()"),
        rule("h-h2", "h{}()", "h2{}()"),
        rule("h2-d", "h2{}()", "d{}(k{}())"),
    ]
    .concat();
    let source = format!(
        r#"[]
            module MAIN
                sort SortS{{}} []
                symbol s{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol d{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol e{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol g{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol h{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol h2{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol k{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                {rules}
            endmodule []"#
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// The solutions of a pattern search for `d(V)` from `s`, each as the printed value of `V`
/// with the variables the request does not name shown as `?`.
fn solutions(definition: &BackendDefinition, max_results: Option<usize>) -> Vec<String> {
    let target = Pattern {
        term: internal_term(definition, "d{}(VarV:SortS{})"),
        constraints: Vec::new(),
    };
    let result = search_pattern(
        definition,
        Pattern {
            term: internal_term(definition, "s{}()"),
            constraints: Vec::new(),
        },
        &target,
        SearchOptions {
            max_depth: 7,
            max_results,
            ..options(SearchType::Star)
        },
    );
    // Only the depth bound leaves work behind.
    assert!(
        result
            .incomplete
            .iter()
            .all(|entry| matches!(entry, IncompleteSearch::DepthBound { .. })),
        "{:?}",
        result.incomplete
    );
    result
        .matches
        .iter()
        .map(|found| {
            let [(variable, value)] = found.substitution.iter().collect::<Vec<_>>()[..] else {
                panic!("one binding: {:?}", found.substitution);
            };
            assert_eq!(variable.name.as_ref(), "VarV");
            match value.kind() {
                TermKind::Variable(_) => "?".to_owned(),
                TermKind::Application { symbol, .. } => symbol.name.to_string(),
                other => panic!("unexpected value {other:?}"),
            }
        })
        .collect()
}

/// `V = Y` for a variable `Y` the rewrite introduced is one solution, whichever name the
/// request's counter gave `Y`: the copy of `d(Y)` reached again at depth 4 is not a second
/// solution, so it takes no result slot from `V = k`, and an unbounded search lists it once.
/// A few states of a few nodes each: kilobytes, well under a second.
#[test]
fn a_solution_reached_again_under_another_name_is_one_solution() {
    let definition = solution_definition();
    assert_eq!(solutions(&definition, Some(2)), ["?", "k"]);
    assert_eq!(solutions(&definition, None), ["?", "k"]);
}

/// A state search reports a state once whatever names its introduced variables have: from
/// `start`, `start => held(a)` and `held(X) => \exists Y. held(Y)` reach `held(Y)` for a new
/// `Y` at every depth after the first, which is one state. A few states of a few nodes each:
/// kilobytes, well under a second.
#[test]
fn a_state_search_reports_a_state_reached_again_under_another_name_once() {
    let rules = [
        rule("to-held", "start{}()", "held{}(a{}())"),
        existential_rule("again", "held{}(X:SortS{})"),
    ]
    .concat();
    let definition = search_definition(&rules);
    let result = search_graph(
        &definition,
        start(&definition),
        SearchOptions {
            max_depth: 6,
            ..options(SearchType::Star)
        },
    );
    let depths = result
        .states
        .iter()
        .map(|state| state.depth)
        .collect::<Vec<_>>();
    assert_eq!(depths, [0, 1, 2], "{:?}", result.states);
}

/// A state-set execution reports two branches that end in one state up to the names of the
/// variables each introduced as one leaf: `start => a`, `start => b`, and both `a` and `b`
/// rewrite to `\exists Y. held(Y)`. Kilobytes, well under a second.
#[test]
fn a_state_set_execution_merges_leaves_equal_up_to_introduced_names() {
    let rules = [
        rule("to-a", "start{}()", "a{}()"),
        rule("to-b", "start{}()", "b{}()"),
        existential_rule("a-held", "a{}()"),
        existential_rule("b-held", "b{}()"),
    ]
    .concat();
    let definition = search_definition(&rules);
    let result = execute(
        &definition,
        start(&definition),
        ExecutionOptions {
            max_depth: 4,
            ..ExecutionOptions::default()
        },
    );
    let [leaf] = result.leaves.as_slice() else {
        panic!("expected one merged leaf, found {:?}", result.leaves);
    };
    assert_eq!(head(&leaf.pattern), "held");
}

/// `MAIN` with `rules`, each `(label, left, right)` a rewrite rule. The symbols `a`, `b` and
/// `c` are plain: a sentence states that each denotes exactly one element, and none states two
/// of them apart, nor any attribute their applications free. `start` and `s` are constructors.
fn cycle_definition(rules: &[(&str, &str, &str)]) -> BackendDefinition {
    cycle_definition_stating("", rules)
}

/// [`cycle_definition`] with the further sentences `stated` written before its rules.
fn cycle_definition_stating(stated: &str, rules: &[(&str, &str, &str)]) -> BackendDefinition {
    let source = format!(
        r#"[]
            module MAIN
                sort SortS{{}} []
                symbol a{{}}() : SortS{{}} []
                symbol b{{}}() : SortS{{}} []
                symbol c{{}}() : SortS{{}} []
                symbol start{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                symbol s{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
                axiom{{R}} \exists{{R}}(V:SortS{{}}, \equals{{SortS{{}}, R}}(V:SortS{{}}, a{{}}())) []
                axiom{{R}} \exists{{R}}(V:SortS{{}}, \equals{{SortS{{}}, R}}(V:SortS{{}}, b{{}}())) []
                axiom{{R}} \exists{{R}}(V:SortS{{}}, \equals{{SortS{{}}, R}}(V:SortS{{}}, c{{}}())) []
                {stated}
                {rules}
            endmodule []"#,
        rules = rules
            .iter()
            .map(|(label, left, right)| rule(label, left, right))
            .collect::<String>(),
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// A `Final` search from `initial` with the depth bound `max_depth`: a test bound, so that a
/// search that fails to close a cycle fails the test rather than hangs it.
fn bounded_final_search(
    definition: &BackendDefinition,
    initial: &str,
    max_depth: u64,
    solver: &dyn SmtSolver,
) -> SearchResult {
    let initial = Pattern {
        term: internal_term(definition, initial),
        constraints: Vec::new(),
    };
    let options = SearchOptions {
        search_type: SearchType::Final,
        max_depth,
        ..SearchOptions::default()
    };
    search_graph_with_solver(definition, initial, options, solver)
}

/// The finals of `result`, each as its constrained KORE pattern.
#[cfg(feature = "z3")]
fn final_patterns(result: &SearchResult) -> Vec<kore::Pattern> {
    result
        .states
        .iter()
        .map(|state| k_rust_backend::externalize::constrained_pattern(&state.pattern))
        .collect()
}

#[cfg(feature = "z3")]
fn kore_pattern(source: &str) -> kore::Pattern {
    parse_pattern(source).expect("pattern should parse")
}

/// `start => start` rewrites its only state to itself: the run never ends, so the state is
/// no final, and the search, having met every state there is, is complete. The state
/// re-derived at depth 1 was expanded at depth 0, which is how the cycle closes: no state
/// reaches the depth bound.
#[test]
fn a_final_search_closes_a_cycle_instead_of_running_to_its_depth_bound() {
    let definition = cycle_definition(&[("loop", "start{}()", "start{}()")]);
    let result = bounded_final_search(&definition, "start{}()", 50, &NoSolver);

    assert_eq!(result.states, []);
    assert_eq!(result.incomplete, []);
    assert!(
        matches!(result.end, SearchEnd::Exhausted(_)),
        "{:?}",
        result.end
    );
}

/// From the plain constant `a`, `a => b` gives `b`; at `b` the rule applies where
/// `\equals(a, b)`, which nothing in the text decides, so the step splits. Its rewritten
/// branch is `b ∧ a = b`, which steps to `b ∧ a = b` again (conjoining the condition it holds
/// adds nothing): a cycle, whose runs never end. Its remainder `b ∧ ¬(a = b)` is the one final.
/// Before cycles closed, the rewritten branch stepped to the depth bound.
#[cfg(feature = "z3")]
#[test]
fn a_final_search_closes_a_conditional_branch_that_re_derives_its_state() {
    let definition = cycle_definition(&[("r", "a{}()", "b{}()")]);
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
    let result = bounded_final_search(&definition, "a{}()", 50, &solver);

    assert_eq!(
        final_patterns(&result),
        [kore_pattern(
            r"\and{SortS{}}(b{}(), \not{SortS{}}(\equals{SortS{}, SortS{}}(a{}(), b{}())))"
        )]
    );
    assert_eq!(result.incomplete, []);
    assert!(
        matches!(result.end, SearchEnd::Exhausted(_)),
        "{:?}",
        result.end
    );
}

/// The contrast of [`a_final_search_closes_a_conditional_branch_that_re_derives_its_state`]
/// that differs only in a sentence stating `a` and `b` apart (kk:t410's line 12): `a` and `b`
/// are then two elements in every model, the rule `a => b` does not apply at `b`, and the one
/// final is bare `b`.
#[cfg(feature = "z3")]
#[test]
fn a_final_search_reads_two_constants_stated_apart_as_two_elements() {
    let definition = cycle_definition_stating(
        r"axiom{} \not{SortS{}}(\and{SortS{}}(a{}(), b{}())) []",
        &[("r", "a{}()", "b{}()")],
    );
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
    let result = bounded_final_search(&definition, "a{}()", 50, &solver);

    assert_eq!(final_patterns(&result), [kore_pattern("b{}()")]);
    assert_eq!(result.incomplete, []);
    assert!(
        matches!(result.end, SearchEnd::Exhausted(_)),
        "{:?}",
        result.end
    );
}

/// kk:t423-unstated-fact-conditional-end: `a` and `c` stated apart, `a => c`, from `b`. Where
/// `a` and `b` are one element `b` steps to `c`, which is no `a`, so `c ∧ a = b` is final;
/// where they are two, `b` is. No sentence decides which, so both finals hold the condition,
/// and the `c` final holds no `¬(a = c)`: the text states it.
#[cfg(feature = "z3")]
#[test]
fn a_final_search_reads_a_stated_disjointness_beside_an_unstated_equation() {
    let definition = cycle_definition_stating(
        r"axiom{} \not{SortS{}}(\and{SortS{}}(a{}(), c{}())) []",
        &[("r", "a{}()", "c{}()")],
    );
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
    let result = bounded_final_search(&definition, "b{}()", 50, &solver);

    let finals = final_patterns(&result);
    let expected = [
        kore_pattern(
            r"\and{SortS{}}(b{}(), \not{SortS{}}(\equals{SortS{}, SortS{}}(a{}(), b{}())))",
        ),
        kore_pattern(r"\and{SortS{}}(c{}(), \equals{SortS{}, SortS{}}(a{}(), b{}()))"),
    ];
    assert!(
        finals.len() == expected.len() && expected.iter().all(|end| finals.contains(end)),
        "{finals:#?}"
    );
    assert_eq!(result.incomplete, []);
    assert!(
        matches!(result.end, SearchEnd::Exhausted(_)),
        "{:?}",
        result.end
    );
}

/// The text of the native control c94-alias-capture-read
/// (krs/semantics/kore/native/controls/c94-alias-capture-read), whose rule reads an alias with
/// a binder of its argument's name: `cap(Y)` is `∃Y'. Y`, which is `Y`, so `c => cap(Y)` steps
/// `c` to every element of `SortT`.
#[cfg(feature = "z3")]
const ALIAS_CAPTURE_READ: &str = r"[]
module C94-ALIAS-CAPTURE-READ
  sort SortS{} []
  sort SortT{} []
  symbol Lbla{}() : SortS{} []
  symbol Lblb{}() : SortS{} []
  symbol Lblc{}() : SortT{} []
  alias cap{}(SortT{}) : SortT{} where cap{}(X:SortT{}) := \exists{SortT{}}(Y:SortT{}, X:SortT{}) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lbla{}())) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblb{}())) []
  axiom{} \not{SortS{}}(\and{SortS{}}(Lbla{}(), Lblb{}())) []
  axiom{} \rewrites{SortS{}}(Lbla{}(), Lblb{}()) []
  axiom{} \rewrites{SortT{}}(Lblc{}(), cap{}(Y:SortT{})) []
endmodule []";

/// From `c`, the rule `c => cap(Y)` gives a fresh `Y0`; at `Y0` the rule applies where
/// `Y0 = c`, giving a fresh `Y1` beside that equation, whose remainder `Y0 ∧ ¬(Y0 = c)` is a
/// final; at `Y1` it applies again, giving `Y2 ∧ Y0 = c ∧ Y1 = c`. That state is `Y1 ∧ Y0 = c`
/// renamed, but for `Y1 = c`, which `Y0 = c` implies once `Y1`, which nothing else mentions, is
/// quantified: the two denote the same configurations, so the cycle closes there, with the two
/// stuck remainders as its finals. Before the key read that equation as redundant, each step
/// added one and the search ran to its depth bound. Neither `c` nor `cap(Y)` is stated
/// defined, so the start's instances are those where `\ceil(c)` holds, which each final's path
/// names.
#[cfg(feature = "z3")]
#[test]
fn a_final_search_closes_the_cycle_of_an_alias_whose_binder_captures_its_argument() {
    let syntax = parse_definition(ALIAS_CAPTURE_READ).expect("definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "C94-ALIAS-CAPTURE-READ")
        .expect("definition should internalize");
    let solver = k_rust_backend::smt::Z3Solver::new(&definition).expect("Z3 should initialize");
    let result = bounded_final_search(&definition, "Lblc{}()", 50, &solver);

    assert_eq!(result.incomplete, []);
    assert!(
        matches!(result.end, SearchEnd::Exhausted(_)),
        "{:?}",
        result.end
    );
    assert_eq!(result.states.len(), 2, "{:#?}", final_patterns(&result));
    for state in &result.states {
        assert!(
            matches!(state.pattern.term.kind(), TermKind::Variable(_)),
            "{:#?}",
            final_patterns(&result)
        );
        assert!(
            state.diagnostics.iter().any(|diagnostic| matches!(
                diagnostic,
                BackendDiagnostic::UndefinedInitialInstances { .. }
            )),
            "{:?}",
            state.diagnostics
        );
    }
}

/// A cycle whose step takes a reading: `start => start` with two priority attributes, a rule
/// whose priority is an open point, so its step records a reading on the path. A re-derived
/// state then holds a path fact its kept ancestor's path may not; the cycle still closes, with
/// no final and nothing incomplete.
#[test]
fn a_final_search_closes_a_cycle_whose_step_takes_a_reading() {
    let mut definition_rules = String::new();
    definition_rules.push_str(
        r#"
                axiom{} \rewrites{SortS{}}(start{}(), start{}()) [priority{}("40"), priority{}("60")]"#,
    );
    let source = format!(
        r#"[]
            module MAIN
                sort SortS{{}} []
                symbol start{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                {definition_rules}
            endmodule []"#
    );
    let syntax = parse_definition(&source).expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");

    let result = bounded_final_search(&definition, "start{}()", 50, &NoSolver);

    assert_eq!(result.states, []);
    assert_eq!(result.incomplete, []);
    assert!(
        matches!(result.end, SearchEnd::Exhausted(_)),
        "{:?}",
        result.end
    );
}

/// A run that never repeats a state, `start => s(start)` and `s(X) => s(s(X))`, still reaches
/// the depth bound: closing cycles drops only states already expanded.
#[test]
fn a_final_search_still_reports_the_depth_bound_of_a_run_that_never_repeats() {
    let definition = cycle_definition(&[
        ("first", "start{}()", "s{}(start{}())"),
        ("grow", "s{}(X:SortS{})", "s{}(s{}(X:SortS{}))"),
    ]);
    let result = bounded_final_search(&definition, "start{}()", 5, &NoSolver);

    let [IncompleteSearch::DepthBound { state: cut, .. }] = result.incomplete.as_slice() else {
        panic!(
            "expected one depth-bound entry, found {:?}",
            result.incomplete
        );
    };
    assert_eq!(cut.depth, 5);
    assert_eq!(result.states.len(), 1, "{:?}", result.states);
    assert_eq!(result.states[0].depth, 5);
}
