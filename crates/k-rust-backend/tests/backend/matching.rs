//! Public contracts of `k_rust_backend::matching`.

use std::sync::Arc;

use k_rust_backend::evaluation::{EvaluationMode, with_evaluation};
use k_rust_backend::{
    definition::BackendDefinition,
    matching::*,
    open_point::{ReadingMode, ReadingScope},
    simplify::SimplificationOptions,
    substitution::Substitution,
    term::{
        CollectionSymbols, FunctionType, HeadRole, ListDefinition, MapDefinition, Name, Sort,
        SortNode, StatedSymbolFacts, Symbol, SymbolAttributes, SymbolType, Term, Variable,
    },
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::{ground_overload_definition, internal_term, unstopped::simplify};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Outcome {
    Success,
    Failed,
    Indeterminate,
    Undecided,
}

fn outcome(result: MatchResult) -> Outcome {
    match result {
        MatchResult::Success(_) => Outcome::Success,
        MatchResult::Failed(_) => Outcome::Failed,
        MatchResult::Indeterminate { .. } => Outcome::Indeterminate,
        MatchResult::Undecided(_) => Outcome::Undecided,
    }
}

fn sort() -> Sort {
    Sort::simple("SomeSort")
}

fn subsort() -> Sort {
    Sort::simple("ASubsort")
}

fn variable(name: &str, sort: Sort) -> Variable {
    Variable::new(name, sort)
}

fn var(name: &str, sort: Sort) -> Term {
    Term::variable(variable(name, sort))
}

fn domain_value(sort: Sort, value: &str) -> Term {
    Term::raw_domain_value(sort, value)
}

/// An ordinary constructor, its one value stated as a kompiled text states it (form F1), so no
/// match over it rests on kk:t400-ctor-functional's reading.
fn constructor() -> Arc<Symbol> {
    let mut symbol = Symbol::constructor("con1", vec![sort()], sort());
    let one_way = symbol.attributes.stated_facts().one_way();
    // In kk:t401-inj-ctor-distinct's scope at `ASubsort`, as a text with one `sortInjection{}()`
    // symbol and `ASubsort < SomeSort` records it.
    symbol.attributes = symbol
        .attributes
        .with_stated_facts(StatedSymbolFacts::new(
            true,
            one_way,
            std::collections::BTreeSet::new(),
        ))
        .with_injection_sources_apart(std::collections::BTreeSet::from([subsort()]));
    Arc::new(symbol)
}

/// A constructor whose injectivity is stated as a kompiled text states it (form F3), so a match
/// decided below it, its arguments against each other's, rests on no reading of kk:t396.
fn injective_constructor(name: &str, argument_sorts: Vec<Sort>, result_sort: Sort) -> Arc<Symbol> {
    let mut symbol = Symbol::constructor(name, argument_sorts, result_sort);
    let one_value = symbol.attributes.stated_facts().one_value();
    symbol.attributes = symbol.attributes.with_stated_facts(StatedSymbolFacts::new(
        one_value,
        true,
        std::collections::BTreeSet::new(),
    ));
    Arc::new(symbol)
}

fn function() -> Arc<Symbol> {
    Arc::new(Symbol {
        name: "f1".into(),
        sort_variables: Vec::new(),
        argument_sorts: vec![sort()],
        result_sort: sort(),
        attributes: {
            let mut attributes = SymbolAttributes::constructor().with_declared_function(true);
            attributes.set_symbol_type(SymbolType::Function(FunctionType::Total));
            attributes
        },
    })
}

fn injective_function() -> Arc<Symbol> {
    let mut symbol = (*function()).clone();
    symbol.name = "injective".into();
    symbol.attributes = symbol.attributes.with_injective(true);
    Arc::new(symbol)
}

fn application(symbol: Arc<Symbol>, argument: Term) -> Term {
    Term::application(symbol, Vec::new(), vec![argument])
}

fn collection_symbols(prefix: &str) -> CollectionSymbols {
    CollectionSymbols {
        unit: format!("{prefix}Unit").into(),
        element: format!("{prefix}Element").into(),
        concat: format!("{prefix}Concat").into(),
    }
}

fn map_definition() -> Arc<MapDefinition> {
    Arc::new(MapDefinition {
        symbols: collection_symbols("map"),
        key_sort: Sort::simple("MapKey"),
        value_sort: Sort::simple("MapValue"),
        map_sort: "MapSort".into(),
        map_kind: k_rust_backend::term::CollectionSortKind::Library,
    })
}

fn list_definition() -> Arc<ListDefinition> {
    Arc::new(ListDefinition {
        symbols: collection_symbols("list"),
        element_sort: Sort::simple("SomeSort"),
        list_sort: "ListSort".into(),
        set_kind: k_rust_backend::term::SetSortKind::Library,
    })
}

fn list_update_pattern(index: Term, value: Term, hooked: bool) -> Term {
    let mut symbol = (*function()).clone();
    symbol.argument_sorts = vec![Sort::simple("ListSort"), index.sort(), sort()];
    symbol.result_sort = Sort::simple("ListSort");
    symbol
        .attributes
        .set_symbol_type(SymbolType::Function(FunctionType::Partial));
    symbol.attributes.hook = hooked.then(|| "LIST.update".into());
    Term::application(
        Arc::new(symbol),
        Vec::new(),
        vec![
            Term::variable(variable("LIST", Sort::simple("ListSort"))),
            index,
            value,
        ],
    )
}

/// Updating a list at one of its indices preserves its length and fixes the selected element,
/// whatever the base list, so no such update is the subject. An update outside the indices of
/// the base list is the open point list-off-range (kk:t356-list-off-range), so under a reading
/// where the update of a shorter base list is the subject, the pattern matches it: only a
/// default-mode run, which takes the default `no-value` there and records it, refutes the
/// match, in either evaluation mode; a strict run and work outside every run leave it
/// undecided.
#[test]
fn list_update_matching_rejects_impossible_results() {
    use k_rust_backend::open_point::{ReadingMode, ReadingScope};
    let subject = Term::list(
        list_definition(),
        vec![domain_value(sort(), "a"), domain_value(sort(), "b")],
        None,
    );
    for index in ["0", "-1", "2", "184467440737095516160"] {
        let pattern = list_update_pattern(
            domain_value(Sort::simple("SortInt"), index),
            domain_value(sort(), "b"),
            true,
        );
        for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
            let result = |evaluation, reading: Option<ReadingMode>| {
                let _scope = reading.map(ReadingScope::enter);
                with_evaluation(evaluation, || {
                    match_terms(mode, &SortGraph::default(), &pattern, &subject)
                })
            };
            for evaluation in [EvaluationMode::Execution, EvaluationMode::Proof] {
                assert!(
                    matches!(
                        result(evaluation, Some(ReadingMode::Default)),
                        MatchResult::Failed(_)
                    ),
                    "{mode:?} {evaluation:?}, index {index}"
                );
                for reading in [Some(ReadingMode::Strict), None] {
                    assert!(
                        !matches!(result(evaluation, reading), MatchResult::Failed(_)),
                        "{mode:?} {evaluation:?} {reading:?}, index {index}"
                    );
                }
            }
        }
    }
}

#[test]
fn list_update_matching_defers_results_it_cannot_refute() {
    let a = domain_value(sort(), "a");
    let b = domain_value(sort(), "b");
    let index = domain_value(Sort::simple("SortInt"), "0");
    let concrete = Term::list(list_definition(), vec![a.clone()], None);
    let symbolic = Term::list(
        list_definition(),
        vec![Term::variable(variable("ITEM", sort()))],
        None,
    );
    let open = Term::list(
        list_definition(),
        Vec::new(),
        Some((
            Term::variable(variable("REST", Sort::simple("ListSort"))),
            vec![a.clone()],
        )),
    );
    for (pattern, subject) in [
        (
            list_update_pattern(index.clone(), a, true),
            concrete.clone(),
        ),
        (
            list_update_pattern(
                index.clone(),
                Term::variable(variable("VALUE", sort())),
                true,
            ),
            concrete.clone(),
        ),
        (
            list_update_pattern(
                Term::variable(variable("INDEX", Sort::simple("SortInt"))),
                b.clone(),
                true,
            ),
            concrete.clone(),
        ),
        (
            list_update_pattern(index.clone(), b.clone(), true),
            symbolic,
        ),
        (list_update_pattern(index.clone(), b.clone(), true), open),
        (list_update_pattern(index, b, false), concrete),
    ] {
        for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
            assert!(matches!(
                match_terms(mode, &SortGraph::default(), &pattern, &subject),
                MatchResult::Indeterminate { .. }
            ));
        }
    }
}

fn set_definition() -> Arc<k_rust_backend::term::SetDefinition> {
    Arc::new(k_rust_backend::term::SetDefinition {
        symbols: collection_symbols("set"),
        element_sort: Sort::simple("SetElement"),
        list_sort: "SetSort".into(),
        set_kind: k_rust_backend::term::SetSortKind::Library,
    })
}

fn kinds() -> Vec<(&'static str, Term, Term)> {
    let subject_constructor = application(constructor(), domain_value(sort(), "constructor"));
    let map_definition = map_definition();
    let list_definition = list_definition();
    let set_definition = set_definition();
    vec![
        (
            "And",
            Term::and(var("P1", sort()), var("P2", sort())),
            Term::and(subject_constructor.clone(), subject_constructor.clone()),
        ),
        (
            "DomainValue",
            domain_value(sort(), "domain"),
            domain_value(sort(), "domain"),
        ),
        (
            "Injection",
            Term::injection(subsort(), sort(), var("PI", subsort())),
            Term::injection(subsort(), sort(), domain_value(subsort(), "injected")),
        ),
        (
            "Map",
            Term::map(map_definition.clone(), Vec::new(), None),
            Term::map(map_definition, Vec::new(), None),
        ),
        (
            "List",
            Term::list(list_definition.clone(), Vec::new(), None),
            Term::list(list_definition, Vec::new(), None),
        ),
        (
            "Set",
            Term::set(set_definition.clone(), Vec::new(), None),
            Term::set(set_definition, Vec::new(), None),
        ),
        (
            "Constructor",
            application(constructor(), var("PC", sort())),
            subject_constructor,
        ),
        (
            "Function",
            application(function(), var("PF", sort())),
            application(function(), domain_value(sort(), "function")),
        ),
        ("Variable", var("PX", sort()), var("SY", sort())),
    ]
}

fn sort_graph() -> SortGraph {
    let mut graph = SortGraph::default();
    graph.insert("SomeSort", [Name::from("ASubsort")]);
    graph.insert("ASubsort", []);
    for name in ["MapKey", "MapValue", "MapSort", "ListSort", "SetSort"] {
        graph.insert(name, []);
    }
    graph
}

#[test]
fn differing_symbolic_injections_preserve_a_common_subsort_match() {
    let item = Sort::simple("SortItem");
    let left = Sort::simple("SortLeft");
    let right = Sort::simple("SortRight");
    let common = Name::from("SortCommon");
    let disjoint = Sort::simple("SortDisjoint");
    let mut graph = SortGraph::default();
    graph.insert(
        "SortItem",
        [
            Name::from("SortLeft"),
            Name::from("SortRight"),
            common.clone(),
            Name::from("SortDisjoint"),
        ],
    );
    graph.insert("SortLeft", [common.clone()]);
    graph.insert("SortRight", [common]);
    graph.insert("SortCommon", []);
    graph.insert("SortDisjoint", []);

    let pattern = Term::injection(left, item, var("PATTERN", left));
    let overlapping = Term::injection(right, item, var("SUBJECT", right));
    let separate = Term::injection(disjoint, item, var("SEPARATE", disjoint));

    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        assert_eq!(
            outcome(match_terms(mode, &graph, &pattern, &overlapping)),
            Outcome::Indeterminate,
            "{mode:?}",
        );
        assert_eq!(
            outcome(match_terms(mode, &graph, &pattern, &separate)),
            Outcome::Failed,
            "{mode:?}",
        );

        let concrete_left = Term::injection(left, item, domain_value(left, "left"));
        let concrete_right = Term::injection(right, item, domain_value(right, "right"));
        assert_eq!(
            outcome(match_terms(mode, &graph, &concrete_left, &overlapping)),
            Outcome::Failed,
            "{mode:?}, constructor-like pattern",
        );
        assert_eq!(
            outcome(match_terms(mode, &graph, &pattern, &concrete_right)),
            Outcome::Failed,
            "{mode:?}, constructor-like subject",
        );
    }

    let parameter = Sort::simple("SortParameter");
    let parametric = |name| Sort::application(Name::from(name), vec![parameter]);
    let parametric_left = parametric("SortLeft");
    let parametric_right = parametric("SortRight");
    assert_eq!(
        outcome(match_terms(
            MatchMode::Evaluate,
            &graph,
            &Term::injection(
                parametric_left,
                Sort::simple("SortItem"),
                var("PARAMETRIC_PATTERN", parametric_left),
            ),
            &Term::injection(
                parametric_right,
                Sort::simple("SortItem"),
                var("PARAMETRIC_SUBJECT", parametric_right),
            ),
        )),
        Outcome::Failed,
    );
}

#[test]
fn collection_heads_fix_the_source_sort_of_differing_injections() {
    let item = Sort::simple("SortItem");
    let left = Sort::simple("SortLeft");
    let right = Sort::simple("SortRight");
    let mut graph = SortGraph::default();
    graph.insert(
        "SortItem",
        [
            Name::from("SortLeft"),
            Name::from("SortRight"),
            Name::from("SortCommon"),
        ],
    );
    graph.insert("SortLeft", [Name::from("SortCommon")]);
    graph.insert("SortRight", [Name::from("SortCommon")]);
    graph.insert("SortCommon", []);

    let open_map = |prefix: &str, source: &Sort| {
        let definition = Arc::new(MapDefinition {
            symbols: collection_symbols(prefix),
            key_sort: Sort::simple("SomeSort"),
            value_sort: Sort::simple("SomeSort"),
            map_sort: match source.node() {
                SortNode::Application { name, .. } => name.clone(),
                SortNode::Variable(_) => unreachable!(),
            },
            map_kind: k_rust_backend::term::CollectionSortKind::Library,
        });
        Term::map(
            definition,
            vec![(domain_value(sort(), "key"), domain_value(sort(), "value"))],
            Some(var(&format!("{prefix}_REST"), *source)),
        )
    };
    let pattern = Term::injection(left, item, open_map("left", &left));
    let subject = Term::injection(right, item, open_map("right", &right));

    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        assert_eq!(
            outcome(match_terms(mode, &graph, &pattern, &subject)),
            Outcome::Failed,
            "{mode:?}",
        );
    }
}

/// The overload family with its overload-greater productions `upper` and `common` declared
/// `constructor{}()`. Each heads its overload axiom, so each is equated
/// (rel53's `constructors-unless-equated`, a8's left-side test, overload axioms counted) and is
/// no free constructor: its applications are not decomposed and no lift ends at it. kompile
/// never writes this shape ([`kompiled_overload_definition`]).
fn overload_definition() -> BackendDefinition {
    overload_definition_with("constructor{}()")
}

/// The overload family as kompile writes it: an overload-greater production is no constructor
/// but `anywhere{}(), functional{}(), injective{}()`, so its overload axioms are its equations.
fn kompiled_overload_definition() -> BackendDefinition {
    overload_definition_with("anywhere{}(), functional{}(), injective{}()")
}

/// The overload family of `upper` over the function `lower` and of `common` over the
/// constructors `left` and `right`, the overload-greater productions declared `greater`.
fn overload_definition_with(greater: &str) -> BackendDefinition {
    let source = [
        r#"[]
            module MAIN
                sort SortSub{} [hasDomainValues{}()]
                sort SortLeft{} []
                sort SortRight{} []
                sort SortTop{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                symbol lower{}(SortSub{}) : SortSub{}
                    [function{}(), total{}(), injective{}(), no-evaluators{}()]
                symbol upper{}(SortTop{}) : SortTop{} ["#,
        greater,
        r#"]
                symbol left{}(SortLeft{}) : SortLeft{} [constructor{}()]
                symbol right{}(SortRight{}) : SortRight{} [constructor{}()]
                symbol common{}(SortTop{}) : SortTop{} ["#,
        greater,
        r#"]
                axiom{R} \exists{R}(Val:SortLeft{},
                    \equals{SortLeft{}, R}(Val:SortLeft{},
                        inj{SortSub{}, SortLeft{}}(From:SortSub{})))
                    [subsort{SortSub{}, SortLeft{}}()]
                axiom{R} \exists{R}(Val:SortRight{},
                    \equals{SortRight{}, R}(Val:SortRight{},
                        inj{SortSub{}, SortRight{}}(From:SortSub{})))
                    [subsort{SortSub{}, SortRight{}}()]
                axiom{R} \exists{R}(Val:SortTop{},
                    \equals{SortTop{}, R}(Val:SortTop{},
                        inj{SortLeft{}, SortTop{}}(From:SortLeft{})))
                    [subsort{SortLeft{}, SortTop{}}()]
                axiom{R} \exists{R}(Val:SortTop{},
                    \equals{SortTop{}, R}(Val:SortTop{},
                        inj{SortRight{}, SortTop{}}(From:SortRight{})))
                    [subsort{SortRight{}, SortTop{}}()]
                axiom{R} \equals{SortTop{}, R}(
                    upper{}(inj{SortSub{}, SortTop{}}(Y:SortSub{})),
                    inj{SortSub{}, SortTop{}}(lower{}(Y:SortSub{}))
                ) [symbol-overload{}(upper{}(), lower{}())]
                axiom{R} \equals{SortTop{}, R}(
                    common{}(inj{SortLeft{}, SortTop{}}(Y:SortLeft{})),
                    inj{SortLeft{}, SortTop{}}(left{}(Y:SortLeft{}))
                ) [symbol-overload{}(common{}(), left{}())]
                axiom{R} \equals{SortTop{}, R}(
                    common{}(inj{SortRight{}, SortTop{}}(Y:SortRight{})),
                    inj{SortRight{}, SortTop{}}(right{}(Y:SortRight{}))
                ) [symbol-overload{}(common{}(), right{}())]
            endmodule []"#,
    ]
    .concat();
    let syntax = parse_definition(&source).expect("overload definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("overload definition should internalize")
}

fn expected(mode: MatchMode) -> [[Outcome; 9]; 9] {
    use Outcome::{Failed as F, Indeterminate as I, Success as S, Undecided as U};
    match mode {
        MatchMode::Rewrite => [
            [S, S, S, F, F, F, S, S, S],
            [U, S, F, F, F, F, U, I, I],
            [F, F, S, F, F, F, F, I, I],
            [F, F, F, S, F, F, F, I, I],
            [F, F, F, F, S, F, F, I, I],
            [F, F, F, F, F, S, F, I, I],
            [S, U, F, F, F, F, S, I, I],
            [I, I, I, I, I, I, I, I, I],
            [S, S, S, F, F, F, S, S, S],
        ],
        MatchMode::Evaluate => [
            [I, S, S, F, F, F, S, S, I],
            [I, S, F, F, F, F, U, I, I],
            [I, F, S, I, I, I, F, I, I],
            [I, F, I, S, F, F, F, I, I],
            [I, F, I, F, S, F, F, I, I],
            [I, F, I, F, F, S, F, I, I],
            [I, U, F, F, F, F, S, I, I],
            [I, I, I, I, I, I, I, S, I],
            [I, S, S, F, F, F, S, S, S],
        ],
        MatchMode::Implies => [
            [S, S, S, F, F, F, S, S, S],
            [U, S, F, F, F, F, U, I, I],
            [F, F, S, F, F, F, F, I, I],
            [F, F, F, S, F, F, F, I, I],
            [F, F, F, F, S, F, F, I, I],
            [F, F, F, F, F, S, F, I, I],
            [S, U, F, F, F, F, S, I, I],
            [I, I, I, I, I, I, I, I, I],
            [S, S, S, F, F, F, S, S, S],
        ],
    }
}

#[test]
fn matching_outcomes_follow_the_term_kind_grid_in_every_mode() {
    use k_rust_backend::open_point::{ReadingMode, ReadingScope};
    // The grid is the same in every scope, and no cell reads anything. The hand-built
    // constructor against a domain value of its sort is apart under no reading of
    // kk:t396-ctor-attribute-alone: nothing makes a constructor apart from a domain value
    // (t396 (13)). Those cells are undecided for that cause
    // (`UndecidedReason::UnstatedApartness`), asking nothing; where a mode leaves a cell
    // indeterminate before that pair is met (an `And` subject under `Evaluate`), it stays so.
    // The contrast is the cause: the collections are of sorts of their own, distinct from the
    // constructor's, so no instance of one is the other and those cells fail by the sorts alone
    // (`FailReason::DifferentSorts`), reading nothing.
    let kinds = kinds();
    let sorts = sort_graph();
    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        let mut unstated_cells = Vec::new();
        for ((pattern_name, pattern, _), expected_row) in kinds.iter().zip(expected(mode)) {
            for ((subject_name, _, subject), expected) in kinds.iter().zip(expected_row) {
                for reading_mode in [None, Some(ReadingMode::Default), Some(ReadingMode::Strict)] {
                    let scope = reading_mode.map(ReadingScope::enter);
                    let result = match_terms(mode, &sorts, pattern, subject);
                    assert_eq!(
                        outcome(result.clone()),
                        expected,
                        "{mode:?} in {reading_mode:?}: {pattern_name} vs {subject_name}"
                    );
                    if let Some(scope) = scope {
                        assert!(
                            scope.readings().is_empty() && scope.opened().is_none(),
                            "{mode:?} in {reading_mode:?}: {pattern_name} vs {subject_name}"
                        );
                    }
                    let collection = ["Map", "List", "Set"];
                    if (collection.contains(pattern_name) && *subject_name == "Constructor")
                        || (*pattern_name == "Constructor" && collection.contains(subject_name))
                    {
                        assert!(
                            matches!(result, MatchResult::Failed(FailReason::DifferentSorts(..))),
                            "{mode:?}: {pattern_name} vs {subject_name}: {result:?}"
                        );
                    }
                    if expected == Outcome::Undecided {
                        assert_eq!(
                            result,
                            MatchResult::Undecided(UndecidedReason::UnstatedApartness),
                            "{mode:?}: {pattern_name} vs {subject_name}"
                        );
                        if reading_mode.is_none() {
                            unstated_cells.push((*pattern_name, *subject_name));
                        }
                    }
                }
            }
        }
        let constructor = if mode == MatchMode::Evaluate {
            &["Constructor"][..]
        } else {
            &["And", "Constructor"][..]
        };
        let mut by_meaning = constructor
            .iter()
            .map(|constructor| ("DomainValue", *constructor))
            .chain([("Constructor", "DomainValue")])
            .collect::<Vec<_>>();
        by_meaning.sort_unstable();
        unstated_cells.sort_unstable();
        assert_eq!(unstated_cells, by_meaning, "{mode:?}");
    }
}

#[test]
fn rewrite_matching_binds_the_pattern_variable_to_the_subject() {
    let pattern = application(constructor(), var("X", sort()));
    let subject = application(constructor(), domain_value(sort(), "value"));
    assert_eq!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Success(Substitution::from([(
            variable("X", sort()),
            domain_value(sort(), "value"),
        )]))
    );
}

#[test]
fn signed_and_unsigned_int_literals_match_as_the_same_domain_value() {
    // The definition reads both spellings by the kind of `SortInt`, so they are one term.
    let syntax = parse_definition(
        r#"[]
        module MAIN
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
        endmodule []"#,
    )
    .unwrap();
    let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let int_sort = Sort::simple("SortInt");
    let pattern = definition.domain_value(int_sort, "3").unwrap();
    let subject = definition.domain_value(int_sort, "+3").unwrap();

    assert_eq!(
        match_terms(
            MatchMode::Rewrite,
            &SortGraph::default(),
            &pattern,
            &subject
        ),
        MatchResult::Success(Substitution::new())
    );
}

#[test]
fn identical_shared_variables_match_without_a_binding() {
    let term = Term::variable(variable("X", sort()));

    assert_eq!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &term, &term),
        MatchResult::Success(Substitution::new())
    );
}

/// t493 unique-output: a declared function's injective licenses no decomposition. `f(X)`
/// against `f(value)` of a total function declared `injective` is kept as the pair itself, not
/// bound by `X = value`: another argument may give `f` the same value. (Under the
/// injectivity-axiom reading the pattern matched with that binding.)
#[test]
fn keeps_matching_injective_functions_undecomposed_during_rewriting() {
    let symbol = injective_function();
    let variable = variable("X", sort());
    let value = domain_value(sort(), "value");
    let pattern = application(symbol.clone(), Term::variable(variable.clone()));
    let subject = application(symbol, value);

    assert_eq!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Indeterminate {
            substitution: Substitution::new(),
            remainder: vec![(pattern, subject)],
        }
    );
}

#[test]
fn anywhere_heads_are_rigid_only_for_rewrite_matching() {
    // The anywhere head's rigid normal forms rest on `functional{}()` alone: outside a run they
    // withhold (krust-load-claims-carry-readings); a default run takes `functional-axiom`.
    let _run = crate::support::default_run_taking_functional_axiom();
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortS{} []
                symbol value{}() : SortS{} [constructor{}(), total{}()]
                symbol anywhereHead{}(SortS{}) : SortS{} [anywhere{}()]
                axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(anywhereHead{}(X0:SortS{}), Val:SortS{})) []
                symbol rigidAnywhereHead{}(SortS{}) : SortS{} [functional{}(), anywhere{}()]
                symbol constructorHead{}(SortS{}) : SortS{}
                    [constructor{}(), total{}()]
                symbol functionHead{}(SortS{}) : SortS{}
                    [function{}(), total{}()]
                symbol anywhereFunction{}(SortS{}) : SortS{}
                    [anywhere{}(), function{}(), total{}()]
            endmodule []"#,
    )
    .expect("anywhere definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN")
        .expect("anywhere definition should internalize");
    let value = Term::application(
        definition.symbols()["value"].clone(),
        Vec::new(),
        Vec::new(),
    );
    let variable = Variable::new("X", Sort::simple("SortS"));
    let application = |name: &str, argument: Term| {
        Term::application(
            definition.symbols()[name].clone(),
            Vec::new(),
            vec![argument],
        )
    };
    // Re-expected under the never-rigid ruling: `anywhereHead` is plain (`anywhere{}()` beside
    // a one-value sentence, no attribute stating a value), and `anywhere{}()` adds no sentence
    // (`kk:t490`), so its normal forms are not rigid. Its application is read as a plain one:
    // the rewrite matcher neither decomposes it (another argument may give the same value) nor
    // refutes it by its root. The contrast, `rigidAnywhereHead` with `functional{}()`, keeps the
    // rigid reading: decomposed, and refuted by a constructor root.
    for head in ["anywhereHead", "rigidAnywhereHead"] {
        let rigid = head == "rigidAnywhereHead";
        let attributes = &definition.symbols()[head].attributes;
        assert_eq!(attributes.head_role(), HeadRole::EquationHead);
        assert_eq!(attributes.has_rigid_normal_forms(), rigid);
        let pattern = application(head, Term::variable(variable.clone()));
        let same = match_terms_in_definition(
            MatchMode::Rewrite,
            &definition,
            &pattern,
            &application(head, value.clone()),
        );
        let other = match_terms_in_definition(
            MatchMode::Rewrite,
            &definition,
            &pattern,
            &application("constructorHead", value.clone()),
        );
        if rigid {
            assert_eq!(
                same,
                MatchResult::Success(Substitution::from([(variable.clone(), value.clone())]))
            );
            // Ruling a8, case (d): `rigidAnywhereHead` is a hand-written `anywhere{}()` symbol
            // at which no equation applies; no sentence states its value apart from
            // `constructorHead`'s, so the clash is withheld naming the ticket, not refuted.
            assert!(
                matches!(
                    &other,
                    MatchResult::Undecided(k_rust_backend::matching::UndecidedReason::UnstatedFact(
                        k_rust_backend::matching::MissingFact::Apartness {
                            ground: k_rust_backend::term::head::UnvaluedHead::UnstatedAnywhereApartness,
                            ..
                        }
                    ))
                ),
                "{other:?}"
            );
        } else {
            assert!(
                matches!(same, MatchResult::Indeterminate { .. }),
                "{same:?}"
            );
            assert!(
                matches!(other, MatchResult::Indeterminate { .. }),
                "{other:?}"
            );
        }
    }
    let pattern = application("anywhereHead", Term::variable(variable.clone()));

    for subject in [
        application("functionHead", value.clone()),
        Term::variable(Variable::new("SUBJECT", Sort::simple("SortS"))),
    ] {
        assert!(matches!(
            match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject,),
            MatchResult::Indeterminate { .. }
        ));
    }
    for mode in [MatchMode::Evaluate, MatchMode::Implies] {
        assert!(matches!(
            match_terms_in_definition(
                mode,
                &definition,
                &pattern,
                &application("constructorHead", value.clone()),
            ),
            MatchResult::Indeterminate { .. }
        ));
    }
    assert!(matches!(
        match_terms_in_definition(
            MatchMode::Rewrite,
            &definition,
            &application(
                "anywhereFunction",
                Term::variable(Variable::new("Y", Sort::simple("SortS"))),
            ),
            &application("constructorHead", value),
        ),
        MatchResult::Indeterminate { .. }
    ));
}

/// B3: `injective` on a declared function that also carries `anywhere` does not make the
/// matcher compare its applications by arguments. The `anywhere` equation makes `f(s(z))` equal
/// `f(z)`, so the pattern `f(z)` is not refuted against the subject `f(s(z))` by the clash of
/// `z` with `s(z)`. Re-expected for `g`, the same declaration without `anywhere`, with its
/// cause: t493 unique-output: a declared function's injective licenses no decomposition, so
/// `g(z)` against `g(s(z))` is not refuted by that clash either. (Under the injectivity-axiom
/// reading the declared `injective` decided it as a clash.)
#[test]
fn injective_anywhere_function_is_not_decomposed_by_the_matcher() {
    let syntax = parse_definition(
        r#"[]
            module MAIN
                sort SortNat{} []
                symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol s{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol f{}(SortNat{}) : SortNat{}
                    [anywhere{}(), function{}(), total{}(), injective{}()]
                symbol g{}(SortNat{}) : SortNat{} [function{}(), total{}(), injective{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(\in{SortNat{}, R}(X0:SortNat{}, s{}(z{}())), \top{R}())
                    ),
                    \equals{SortNat{}, R}(
                        f{}(X0:SortNat{}),
                        \and{SortNat{}}(f{}(z{}()), \top{SortNat{}}())
                    )
                ) [label{}("collapse"), anywhere{}()]
            endmodule []"#,
    )
    .expect("injective anywhere function definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN")
        .expect("injective anywhere function definition should internalize");
    let constant =
        |name: &str| Term::application(definition.symbols()[name].clone(), Vec::new(), Vec::new());
    let application = |name: &str, argument: Term| {
        Term::application(
            definition.symbols()[name].clone(),
            Vec::new(),
            vec![argument],
        )
    };
    let z = constant("z");
    let s_z = application("s", z.clone());

    for mode in [MatchMode::Rewrite, MatchMode::Implies] {
        let result = match_terms_in_definition(
            mode,
            &definition,
            &application("f", z.clone()),
            &application("f", s_z.clone()),
        );
        assert!(
            matches!(result, MatchResult::Indeterminate { .. }),
            "{mode:?}: f(s(z)) equals f(z) by the anywhere equation: {result:?}"
        );
        let result = match_terms_in_definition(
            mode,
            &definition,
            &application("g", z.clone()),
            &application("g", s_z.clone()),
        );
        assert!(
            matches!(result, MatchResult::Indeterminate { .. }),
            "{mode:?}: g's injective licenses no clash: {result:?}"
        );
    }
}

/// Re-expected under the never-rigid ruling: the plain `anywhereHead` (`anywhere{}()` and
/// `injective{}()` beside a one-value sentence, no attribute stating a value) has no rigid
/// normal forms, since `anywhere{}()` adds no sentence (`kk:t490`). The rewrite matcher reads
/// its application as a plain one: under the widening injection it is neither refuted against
/// an injected integer nor decomposed against an application of its own, and a domain value is
/// not refuted against it. The contrast, the same head with `functional{}()` beside
/// `anywhere{}()`, decomposes against an application of its own.
///
/// Moved (cause: APARTSTEP, ruling a8): an `anywhere` head against an injection is unstated
/// under either attribute set, since `anywhere{}()` puts the symbol outside
/// kk:t401-inj-ctor-distinct's scope; before, the rigid head was refuted against the injected
/// integer in both directions.
#[test]
fn rewrite_matching_leaves_an_anywhere_head_against_a_widening_injection_undecided() {
    for anywhere_attributes in [
        "anywhere{}(), injective{}()",
        "functional{}(), anywhere{}()",
    ] {
        widening_injection_case(anywhere_attributes);
    }
}

fn widening_injection_case(anywhere_attributes: &str) {
    let syntax = parse_definition(
        &r#"[]
            module MAIN
                sort SortInt{} [hasDomainValues{}()]
                sort SortExp{} []
                sort SortKItem{} []
                symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
                symbol first{}() : SortExp{} [constructor{}(), total{}()]
                symbol second{}() : SortExp{} [constructor{}(), total{}()]
                symbol anywhereHead{}(SortExp{}, SortExp{}) : SortExp{}
                    [ANYWHERE_ATTRIBUTES]
                axiom{R} \exists{R}(Val:SortExp{}, \equals{SortExp{}, R}(anywhereHead{}(X0:SortExp{}, X1:SortExp{}), Val:SortExp{})) []
                symbol declaredHead{}(SortExp{}, SortExp{}) : SortExp{}
                    [function{}(), total{}(), injective{}()]
                axiom{R} \exists{R}(E:SortExp{}, \equals{SortExp{}, R}(
                    E:SortExp{}, inj{SortInt{}, SortExp{}}(I:SortInt{})
                )) [subsort{SortInt{}, SortExp{}}()]
                axiom{R} \exists{R}(K:SortKItem{}, \equals{SortKItem{}, R}(
                    K:SortKItem{}, inj{SortExp{}, SortKItem{}}(E:SortExp{})
                )) [subsort{SortExp{}, SortKItem{}}()]
            endmodule []"#
            .replace("ANYWHERE_ATTRIBUTES", anywhere_attributes),
    )
    .expect("widening-injection definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN")
        .expect("widening-injection definition should internalize");
    let rigid = definition.symbols()["anywhereHead"]
        .attributes
        .has_rigid_normal_forms();
    assert_eq!(rigid, anywhere_attributes.contains("functional"));
    let pattern = internal_term(
        &definition,
        "inj{SortExp{}, SortKItem{}}(anywhereHead{}(HOLE:SortExp{}, K1:SortExp{}))",
    );
    let unlike = internal_term(
        &definition,
        r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("0"))"#,
    );

    // Left undecided: neither refuted nor matched (`Indeterminate`, or `Undecided` for the
    // unstated apartness of an application against an injection).
    let undecided = |result: &MatchResult| {
        matches!(
            result,
            MatchResult::Indeterminate { .. }
                | MatchResult::Undecided(UndecidedReason::UnstatedApartness)
        )
    };
    let refuted = match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &unlike);
    assert!(undecided(&refuted), "{refuted:?}");
    for mode in [MatchMode::Evaluate, MatchMode::Implies] {
        assert!(matches!(
            match_terms_in_definition(mode, &definition, &pattern, &unlike),
            MatchResult::Indeterminate { .. }
        ));
    }

    let positive = internal_term(
        &definition,
        "inj{SortExp{}, SortKItem{}}(anywhereHead{}(first{}(), second{}()))",
    );
    let matched = match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &positive);
    if rigid {
        assert_eq!(
            matched,
            MatchResult::Success(Substitution::from([
                (
                    Variable::new("HOLE", Sort::simple("SortExp")),
                    internal_term(&definition, "first{}()"),
                ),
                (
                    Variable::new("K1", Sort::simple("SortExp")),
                    internal_term(&definition, "second{}()"),
                ),
            ]))
        );
    } else {
        assert!(
            matches!(matched, MatchResult::Indeterminate { .. }),
            "{matched:?}"
        );
    }

    let declared = internal_term(
        &definition,
        "inj{SortExp{}, SortKItem{}}(declaredHead{}(HOLE:SortExp{}, K1:SortExp{}))",
    );
    assert!(matches!(
        match_terms_in_definition(MatchMode::Rewrite, &definition, &declared, &unlike),
        MatchResult::Indeterminate { .. }
    ));

    let narrow_pattern = internal_term(
        &definition,
        r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("0"))"#,
    );
    let narrow =
        match_terms_in_definition(MatchMode::Rewrite, &definition, &narrow_pattern, &positive);
    assert!(undecided(&narrow), "{narrow:?}");
    assert!(matches!(
        match_terms_in_definition(MatchMode::Evaluate, &definition, &narrow_pattern, &positive,),
        MatchResult::Indeterminate { .. }
    ));
}

/// An overload lift cannot replace an uninterpreted root by a free common head
/// and then bind arguments that the uninterpreted application's role leaves opaque.
#[test]
fn overload_lifting_preserves_uninterpreted_applications() {
    let syntax = parse_definition(
        r#"[]
        module MAIN
            sort SortS{} []
            symbol a{}() : SortS{} [constructor{}(), functional{}()]
            symbol lower{}(SortS{}) : SortS{} [functional{}()]
            symbol upper{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
            axiom{R} \equals{SortS{}, R}(upper{}(Y:SortS{}), lower{}(Y:SortS{}))
                [symbol-overload{}(upper{}(), lower{}())]
        endmodule []"#,
    )
    .expect("overload definition parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("definition loads");
    let opaque_variable = internal_term(&definition, "lower{}(X:SortS{})");
    let opaque_value = internal_term(&definition, "lower{}(a{}())");
    let free_variable = internal_term(&definition, "upper{}(X:SortS{})");
    let free_value = internal_term(&definition, "upper{}(a{}())");
    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        // Q2 may refute an overloaded pattern against a rigid root; it never binds
        // the uninterpreted pattern's arguments by lifting to a common production.
        assert!(matches!(
            match_terms_in_definition(mode, &definition, &opaque_variable, &free_value),
            MatchResult::Indeterminate { .. }
                | MatchResult::Failed(FailReason::DifferentSymbols(..))
        ));
        // An uninterpreted subject always reaches the identity/defer gate.
        assert!(matches!(
            match_terms_in_definition(mode, &definition, &free_variable, &opaque_value),
            MatchResult::Indeterminate { .. }
        ));
    }
}

#[test]
fn lifts_a_direct_overload_across_a_sort_injection() {
    let definition = kompiled_overload_definition();
    let variable = Variable::new("X", Sort::simple("SortTop"));
    let pattern = Term::application(
        definition.symbols()["upper"].clone(),
        Vec::new(),
        vec![Term::variable(variable.clone())],
    );
    let value = Term::raw_domain_value(Sort::simple("SortSub"), "value");
    let subject = Term::injection(
        Sort::simple("SortSub"),
        Sort::simple("SortTop"),
        Term::application(
            definition.symbols()["lower"].clone(),
            Vec::new(),
            vec![value.clone()],
        ),
    );

    // `upper` as `ground-overload.kore`'s `exps` is declared, `anywhere{}(), functional{}()`: the
    // lifted subject `upper(inj(value))` is compared as a rigid normal form of that anywhere
    // head, which rests on `functional{}()` alone, so the default scope records kk:t397's
    // `functional-axiom`. The lift itself is an instance of the written overload sentence
    // `upper(inj(Y)) = inj(lower(Y))`, which quantifies `Y` at `lower`'s argument sort: a written
    // axiom holds at every valuation and no reading narrows it (kk:t330-ovl-fun-ctor
    // [ruling.kore]; k-rust-a8's rulings Q38b, Q48 (b) of 2026-12-04), so the lift records no
    // reading of `constructor-overloading-function` (re-expected from its `overload-equal`
    // beside `functional-axiom`). Nor does the answer lean on kk:t330's other half, `lower`'s
    // constructor sentences at covered arguments: the match refutes nothing and never compares
    // `lower(value)` with another `lower` application or another root, so neither its
    // injectivity nor its distinctness is a step of it; the binding is the decomposition of the
    // lifted pair at `upper`, whose rigidity is the recorded `functional-axiom` (k-rust-a8's
    // rulings Q35, Q58 of 2026-12-04).
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert_eq!(
        match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject),
        MatchResult::Success(Substitution::from([(
            variable,
            Term::injection(Sort::simple("SortSub"), Sort::simple("SortTop"), value,),
        )]))
    );
    assert_eq!(scope.readings(), [crate::support::FUNCTIONAL_AXIOM]);
    drop(scope);

    // `upper` declared a constructor heads its overload axiom, so it is equated (a8's left-side
    // test counts overload axioms) and no free constructor (rel53's
    // `constructors-unless-equated`): no lift ends at it, and the pair is left open.
    let definition = overload_definition();
    let pattern = Term::application(
        definition.symbols()["upper"].clone(),
        Vec::new(),
        vec![Term::variable(Variable::new("X", Sort::simple("SortTop")))],
    );
    let subject = Term::injection(
        Sort::simple("SortSub"),
        Sort::simple("SortTop"),
        Term::application(
            definition.symbols()["lower"].clone(),
            Vec::new(),
            vec![Term::raw_domain_value(Sort::simple("SortSub"), "value")],
        ),
    );
    let _scope = ReadingScope::enter(ReadingMode::Default);
    assert!(matches!(
        match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject),
        MatchResult::Indeterminate { .. }
    ));
}

/// `upper(X)` on a rule's left side against `inj(value)`: `upper` is a constructor overloading
/// the function `lower`, and whether `upper(X)` is `inj(value)` for some `X` turns on whether
/// `lower` takes some element of `Sub` to `value`: under kk:t332-ovl-fun-lhs-int's default
/// `terms-only`, some element its terms build, which the text does not state here and krust
/// would have to invert `lower` to find. So the pair is not refuted by its roots: the match is
/// left indeterminate, outside every scope as in one.
#[test]
fn leaves_an_overloading_constructor_pattern_against_a_rigid_domain_value_open() {
    let definition = overload_definition();
    let pattern = Term::application(
        definition.symbols()["upper"].clone(),
        Vec::new(),
        vec![Term::variable(Variable::new("X", Sort::simple("SortTop")))],
    );
    let subject = Term::injection(
        Sort::simple("SortSub"),
        Sort::simple("SortTop"),
        Term::raw_domain_value(Sort::simple("SortSub"), "value"),
    );

    assert!(matches!(
        match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject),
        MatchResult::Indeterminate { .. }
    ));
}

#[test]
fn lowers_a_normalized_ground_overload_for_sort_membership() {
    let definition = ground_overload_definition();
    let variable = Variable::new("X", Sort::simple("SortKResult"));
    let pattern = Term::injection(
        Sort::simple("SortKResult"),
        Sort::simple("SortKItem"),
        Term::variable(variable.clone()),
    );
    let subject = internal_term(
        &definition,
        "inj{SortExps{}, SortKItem{}}(exps{}(inj{SortVal{}, SortExp{}}(val{}()), inj{SortVals{}, SortExps{}}(dotVals{}())))",
    );

    assert_eq!(
        match_terms_in_definition(MatchMode::Evaluate, &definition, &pattern, &subject),
        MatchResult::Success(Substitution::from([(
            variable,
            internal_term(
                &definition,
                "inj{SortVals{}, SortKResult{}}(vals{}(val{}(), dotVals{}()))",
            ),
        )]))
    );
}

#[test]
fn refutes_sort_membership_when_a_ground_overload_cannot_lower() {
    let definition = ground_overload_definition();
    let pattern = internal_term(
        &definition,
        "inj{SortKResult{}, SortKItem{}}(X:SortKResult{})",
    );
    let subject = internal_term(
        &definition,
        "inj{SortExps{}, SortKItem{}}(exps{}(fun{}(), inj{SortVals{}, SortExps{}}(dotVals{}())))",
    );

    // That `exps(fun(), .Vals)` is no `KResult` is its distinctness at arguments no lesser
    // production covers, overload-equal of overload-uncovered-arguments (kk:t407, a family
    // closed under meets): a default-mode scope, as a run's, refutes and records it; outside
    // every scope the pair is withheld.
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(matches!(
        match_terms_in_definition(MatchMode::Evaluate, &definition, &pattern, &subject),
        MatchResult::Failed(FailReason::DifferentSorts(..))
    ));
    // As in `anywhere_heads_are_rigid_only_for_rewrite_matching`, the refutation also uses the
    // rigid normal forms of an anywhere head, which rest on `functional{}()` alone, so the
    // default scope records kk:t397's `functional-axiom` beside it; outside every scope both
    // withhold.
    assert_eq!(
        scope.readings(),
        [
            crate::support::FUNCTIONAL_AXIOM,
            k_rust_backend::open_point::ParameterReading {
                parameter: "overload-uncovered-arguments",
                reading: "overload-equal",
            }
        ]
    );
    drop(scope);
    assert!(matches!(
        match_terms_in_definition(MatchMode::Evaluate, &definition, &pattern, &subject),
        MatchResult::Indeterminate { .. }
    ));
}

/// Lowering an overload is also argument decomposition. A ground uninterpreted
/// member must retain the sort-membership condition instead of becoming a lower constructor.
#[test]
fn overload_lowering_preserves_an_uninterpreted_subject() {
    let mut syntax = parse_definition(include_str!("../fixtures/ground-overload.kore"))
        .expect("overload fixture parses");
    for module in &mut syntax.modules {
        for sentence in &mut module.sentences {
            if let k_rust_kore::kore::ast::Sentence::SymbolDeclaration {
                symbol, attributes, ..
            } = sentence
                && symbol.name == "exps"
            {
                *attributes = k_rust_kore::kore::ast::Attributes(vec![
                    k_rust_kore::kore::parser::parse_pattern("functional{}()")
                        .expect("functional attribute parses"),
                ]);
            }
        }
    }
    let definition = BackendDefinition::internalize(&syntax, "GROUND-OVERLOAD")
        .expect("uninterpreted overload definition loads");
    let pattern = internal_term(
        &definition,
        "inj{SortKResult{}, SortKItem{}}(X:SortKResult{})",
    );
    let subject = internal_term(
        &definition,
        "inj{SortExps{}, SortKItem{}}(exps{}(inj{SortVal{}, SortExp{}}(val{}()), inj{SortVals{}, SortExps{}}(dotVals{}())))",
    );
    assert!(matches!(
        match_terms_in_definition(MatchMode::Evaluate, &definition, &pattern, &subject),
        MatchResult::Indeterminate { .. }
    ));
}

#[test]
fn keeps_symbolic_and_ordinary_function_overload_membership_indeterminate() {
    let definition = ground_overload_definition();
    let pattern = internal_term(
        &definition,
        "inj{SortKResult{}, SortKItem{}}(X:SortKResult{})",
    );
    for subject in [
        "inj{SortExps{}, SortKItem{}}(exps{}(E:SortExp{}, inj{SortVals{}, SortExps{}}(dotVals{}())))",
        "inj{SortExps{}, SortKItem{}}(exps{}(ordinary{}(fun{}()), inj{SortVals{}, SortExps{}}(dotVals{}())))",
    ] {
        let subject = internal_term(&definition, subject);
        assert!(matches!(
            match_terms_in_definition(MatchMode::Evaluate, &definition, &pattern, &subject),
            MatchResult::Indeterminate { .. }
        ));
    }
}

/// `inj(lower(X))` against `upper(inj(value))`, the lift in the pattern orientation: the subject
/// is an application of the overload-greater `upper` at arguments `lower` covers, which is
/// `inj(lower(value))` by `upper`'s overload axiom. That axiom has `upper` on its left, so
/// `upper` is equated (a8's left-side test counts overload axioms) and the match withholds in
/// both declarations of it:
/// - declared a constructor, `upper` is no free constructor (rel53's
///   `constructors-unless-equated`), so no lift ends at it;
/// - declared `anywhere{}(), functional{}(), injective{}()` (as `ground-overload.kore`'s `exps`),
///   the subject is an equation head's application its equation rewrites, no normal form, and
///   the matcher evaluates nothing.
///
/// (Re-expected from `X = value`, which decomposed two applications of `upper` read as a free
/// constructor. That binding is right by meaning, through the overload axiom and `lower`'s
/// injectivity, but no lift reaches it at an equated `upper`. In the kompile shape the
/// pattern-orientation lift at covered arguments has no normal-form subject.)
#[test]
fn leaves_a_direct_overload_in_the_pattern_orientation_open_at_an_equated_greater() {
    for definition in [overload_definition(), kompiled_overload_definition()] {
        let pattern = Term::injection(
            Sort::simple("SortSub"),
            Sort::simple("SortTop"),
            Term::application(
                definition.symbols()["lower"].clone(),
                Vec::new(),
                vec![Term::variable(Variable::new("X", Sort::simple("SortSub")))],
            ),
        );
        let subject = Term::application(
            definition.symbols()["upper"].clone(),
            Vec::new(),
            vec![Term::injection(
                Sort::simple("SortSub"),
                Sort::simple("SortTop"),
                Term::raw_domain_value(Sort::simple("SortSub"), "value"),
            )],
        );

        let _scope = ReadingScope::enter(ReadingMode::Default);
        assert!(matches!(
            match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject),
            MatchResult::Indeterminate { .. }
        ));
    }
}

#[test]
fn defers_sort_aligned_injection_pairs_for_a_supersort_subject_variable() {
    let sub = Sort::simple("SortSub");
    let sup = Sort::simple("SortSup");
    let top = Sort::simple("SortTop");
    let pattern_child = var("X", sub);
    let subject_child = var("Y", sup);
    let pattern = Term::injection(sub, top, pattern_child.clone());
    let subject = Term::injection(sup, top, subject_child.clone());
    let mut sorts = SortGraph::default();
    sorts.insert("SortSub", []);
    sorts.insert("SortSup", [Name::from("SortSub")]);
    sorts.insert("SortTop", [Name::from("SortSub"), Name::from("SortSup")]);

    assert_eq!(
        match_terms(MatchMode::Rewrite, &sorts, &pattern, &subject),
        MatchResult::Indeterminate {
            substitution: Substitution::new(),
            remainder: vec![(Term::injection(sub, sup, pattern_child), subject_child,)],
        }
    );
}

#[test]
fn defers_sort_aligned_injection_pairs_for_a_supersort_pattern_function() {
    let sub = Sort::simple("SortSub");
    let sup = Sort::simple("SortSup");
    let top = Sort::simple("SortTop");
    let mut function = Symbol::constructor("f", vec![sub], sup);
    function
        .attributes
        .set_symbol_type(SymbolType::Function(FunctionType::Total));
    function.attributes.has_evaluators = true;
    let pattern_child = Term::application(Arc::new(function), Vec::new(), vec![var("X", sub)]);
    let subject_child = domain_value(sub, "a");
    let pattern = Term::injection(sup, top, pattern_child.clone());
    let subject = Term::injection(sub, top, subject_child.clone());
    let mut sorts = SortGraph::default();
    sorts.insert("SortSub", []);
    sorts.insert("SortSup", [Name::from("SortSub")]);
    sorts.insert("SortTop", [Name::from("SortSub"), Name::from("SortSup")]);

    assert_eq!(
        match_terms(MatchMode::Rewrite, &sorts, &pattern, &subject),
        MatchResult::Indeterminate {
            substitution: Substitution::new(),
            remainder: vec![(pattern_child, Term::injection(sub, sup, subject_child),)],
        }
    );
}

#[test]
fn lifts_incomparable_symbols_to_their_unique_common_overload() {
    let definition = kompiled_overload_definition();
    let variable = Variable::new("X", Sort::simple("SortSub"));
    let pattern = Term::injection(
        Sort::simple("SortLeft"),
        Sort::simple("SortTop"),
        Term::application(
            definition.symbols()["left"].clone(),
            Vec::new(),
            vec![Term::injection(
                Sort::simple("SortSub"),
                Sort::simple("SortLeft"),
                Term::variable(variable.clone()),
            )],
        ),
    );
    let value = Term::raw_domain_value(Sort::simple("SortSub"), "value");
    let subject = Term::injection(
        Sort::simple("SortRight"),
        Sort::simple("SortTop"),
        Term::application(
            definition.symbols()["right"].clone(),
            Vec::new(),
            vec![Term::injection(
                Sort::simple("SortSub"),
                Sort::simple("SortRight"),
                value.clone(),
            )],
        ),
    );

    assert_eq!(
        match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject),
        MatchResult::Success(Substitution::from([(variable, value)]))
    );
}

#[test]
fn matches_concrete_list_heads() {
    let definition = list_definition();
    let first = domain_value(sort(), "first");
    let second = domain_value(sort(), "second");
    let pattern = Term::list(
        definition.clone(),
        vec![first.clone(), var("X", sort())],
        None,
    );
    let subject = Term::list(definition, vec![first, second.clone()], None);

    assert_eq!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Success(Substitution::from([(variable("X", sort()), second,)]))
    );
}

#[test]
fn extracts_a_list_remainder() {
    let definition = list_definition();
    let first = domain_value(sort(), "first");
    let second = domain_value(sort(), "second");
    let remainder = variable("REST", Sort::simple("ListSort"));
    let pattern = Term::list(
        definition.clone(),
        Vec::new(),
        Some((Term::variable(remainder.clone()), Vec::new())),
    );
    let expected = Term::list(
        definition.clone(),
        vec![first.clone(), second.clone()],
        None,
    );
    let subject = Term::list(definition, vec![first, second], None);

    assert_eq!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Success(Substitution::from([(remainder, expected)]))
    );
}

fn list_function() -> Arc<Symbol> {
    let mut symbol = (*function()).clone();
    symbol.name = "listFunction".into();
    symbol.result_sort = Sort::simple("ListSort");
    Arc::new(symbol)
}

/// A closed list pattern against a subject with a middle: the middle denotes any list, the
/// empty one among them, so where the items the subject fixes agree with the pattern's the
/// match is open in every mode, the mode deciding only what the caller does with the open pair.
/// It is refuted where the subject fixes more items than the closed pattern holds.
#[test]
fn defers_a_closed_list_pattern_against_a_variable_frame_in_every_mode() {
    let definition = list_definition();
    let first = domain_value(sort(), "first");
    let frame = variable("FRAME", Sort::simple("ListSort"));
    let pattern = Term::list(definition.clone(), vec![first.clone()], None);
    let subject = Term::list(
        definition.clone(),
        vec![first.clone()],
        Some((Term::variable(frame.clone()), Vec::new())),
    );

    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        let result = match_terms(mode, &sort_graph(), &pattern, &subject);
        assert!(
            matches!(
                &result,
                MatchResult::Indeterminate { substitution, remainder }
                    if substitution.is_empty()
                        && *remainder == vec![(
                            Term::list(definition.clone(), Vec::new(), None),
                            Term::list(
                                definition.clone(),
                                Vec::new(),
                                Some((Term::variable(frame.clone()), Vec::new())),
                            ),
                        )]
            ),
            "{mode:?}: {result:?}"
        );
    }

    let empty = Term::list(definition.clone(), Vec::new(), None);
    let longer_subject = Term::list(
        definition,
        vec![first],
        Some((Term::variable(frame), Vec::new())),
    );
    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        assert!(matches!(
            match_terms(mode, &sort_graph(), &empty, &longer_subject),
            MatchResult::Failed(FailReason::DifferentContents(_))
        ));
    }
}

/// `[first, second]` against `[first] M`: `M = [second]` makes them equal. With the subject's
/// tail `[first] M [second]`, the tail is paired with the pattern's last item and `M` may be
/// empty; against `[first] M [third]` the paired tail refutes the match, and against
/// `[first] M [second]` the one-item pattern `[first]` holds fewer items than the subject fixes.
/// A middle that is a function application is as open as a variable.
#[test]
fn a_closed_list_pattern_leaves_its_items_to_the_subject_middle_in_every_mode() {
    let definition = list_definition();
    let first = domain_value(sort(), "first");
    let second = domain_value(sort(), "second");
    let third = domain_value(sort(), "third");
    let frame = var("FRAME", Sort::simple("ListSort"));
    let list = |heads: Vec<Term>, rest: Option<(Term, Vec<Term>)>| {
        Term::list(definition.clone(), heads, rest)
    };
    let pattern = list(vec![first.clone(), second.clone()], None);
    let applied = application(list_function(), var("X", sort()));

    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        for middle in [frame.clone(), applied.clone()] {
            let result = match_terms(
                mode,
                &sort_graph(),
                &pattern,
                &list(vec![first.clone()], Some((middle.clone(), Vec::new()))),
            );
            assert!(
                matches!(
                    &result,
                    MatchResult::Indeterminate { substitution, remainder }
                        if substitution.is_empty()
                            && *remainder == vec![(
                                list(vec![second.clone()], None),
                                list(Vec::new(), Some((middle.clone(), Vec::new()))),
                            )]
                ),
                "{mode:?}: {middle:?}: {result:?}"
            );

            let result = match_terms(
                mode,
                &sort_graph(),
                &pattern,
                &list(
                    vec![first.clone()],
                    Some((middle.clone(), vec![second.clone()])),
                ),
            );
            assert!(
                matches!(
                    &result,
                    MatchResult::Indeterminate { substitution, remainder }
                        if substitution.is_empty()
                            && *remainder == vec![(
                                list(Vec::new(), None),
                                list(Vec::new(), Some((middle.clone(), Vec::new()))),
                            )]
                ),
                "{mode:?}: {middle:?}: {result:?}"
            );

            let result = match_terms(
                mode,
                &sort_graph(),
                &pattern,
                &list(
                    vec![first.clone()],
                    Some((middle.clone(), vec![third.clone()])),
                ),
            );
            assert!(
                matches!(result, MatchResult::Failed(FailReason::DifferentValues(..))),
                "{mode:?}: {middle:?}: {result:?}"
            );

            let result = match_terms(
                mode,
                &sort_graph(),
                &list(vec![first.clone()], None),
                &list(
                    vec![first.clone()],
                    Some((middle.clone(), vec![second.clone()])),
                ),
            );
            assert!(
                matches!(
                    result,
                    MatchResult::Failed(FailReason::DifferentContents(_))
                ),
                "{mode:?}: {middle:?}: {result:?}"
            );

            let result = match_terms(
                mode,
                &sort_graph(),
                &list(vec![first.clone()], None),
                &list(vec![first.clone()], Some((middle.clone(), Vec::new()))),
            );
            assert!(
                matches!(result, MatchResult::Indeterminate { .. }),
                "{mode:?}: {middle:?}: {result:?}"
            );
        }
    }
}

#[test]
fn matches_map_values_at_concrete_keys() {
    let definition = map_definition();
    let key = domain_value(Sort::simple("MapKey"), "key");
    let value = domain_value(Sort::simple("MapValue"), "value");
    let value_variable = variable("VALUE", Sort::simple("MapValue"));
    let pattern = Term::map(
        definition.clone(),
        vec![(key.clone(), Term::variable(value_variable.clone()))],
        None,
    );
    let subject = Term::map(definition, vec![(key, value.clone())], None);

    assert_eq!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Success(Substitution::from([(value_variable, value)]))
    );
}

/// A closed map pattern whose keys the subject binds, against a subject with a frame: the frame
/// may be the empty map, so the match is open in every mode. A subject entry beside the frame
/// that the exhausted pattern does not bind refutes it in every mode.
#[test]
fn defers_a_closed_map_pattern_against_a_variable_frame_in_every_mode() {
    let definition = map_definition();
    let key = domain_value(Sort::simple("MapKey"), "key");
    let other = domain_value(Sort::simple("MapKey"), "other");
    let value = domain_value(Sort::simple("MapValue"), "value");
    let frame = variable("FRAME", Sort::simple("MapSort"));
    let pattern = Term::map(definition.clone(), vec![(key.clone(), value.clone())], None);
    let subject = Term::map(
        definition.clone(),
        vec![(key.clone(), value.clone())],
        Some(Term::variable(frame.clone())),
    );

    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        let result = match_terms(mode, &sort_graph(), &pattern, &subject);
        assert!(
            matches!(
                &result,
                MatchResult::Indeterminate { substitution, remainder }
                    if substitution.is_empty()
                        && *remainder == vec![(
                            Term::map(definition.clone(), Vec::new(), None),
                            Term::map(
                                definition.clone(),
                                Vec::new(),
                                Some(Term::variable(frame.clone())),
                            ),
                        )]
            ),
            "{mode:?}: {result:?}"
        );
    }

    let wider_subject = Term::map(
        definition,
        vec![(key, value.clone()), (other, value)],
        Some(Term::variable(frame)),
    );
    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        let result = match_terms(mode, &sort_graph(), &pattern, &wider_subject);
        assert!(
            matches!(
                result,
                MatchResult::Failed(FailReason::DifferentContents(_))
            ),
            "{mode:?}: {result:?}"
        );
    }
}

/// `key |-> V  K |-> W` against `key |-> value FRAME`: after the found key, `K |-> W` is left
/// against the frame alone, and `FRAME = other |-> w` makes the two equal. The match is open in
/// every mode, whether the frame is a variable or a function application; it is refuted only
/// against a subject without anything left for the symbolic entry.
#[test]
fn a_symbolic_map_entry_left_against_a_subject_frame_is_open_in_every_mode() {
    let definition = map_definition();
    let key = domain_value(Sort::simple("MapKey"), "key");
    let value = domain_value(Sort::simple("MapValue"), "value");
    let mut symbol = (*function()).clone();
    symbol.name = "mapFunction".into();
    symbol.result_sort = Sort::simple("MapSort");
    let applied = application(Arc::new(symbol), var("X", sort()));
    let pattern = Term::map(
        definition.clone(),
        vec![
            (key.clone(), var("V", Sort::simple("MapValue"))),
            (
                var("K", Sort::simple("MapKey")),
                var("W", Sort::simple("MapValue")),
            ),
        ],
        None,
    );
    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        for rest in [var("FRAME", Sort::simple("MapSort")), applied.clone()] {
            let subject = Term::map(
                definition.clone(),
                vec![(key.clone(), value.clone())],
                Some(rest.clone()),
            );
            let result = match_terms(mode, &sort_graph(), &pattern, &subject);
            assert!(
                matches!(result, MatchResult::Indeterminate { .. }),
                "{mode:?}: {rest:?}: {result:?}"
            );
        }
        let closed = Term::map(definition.clone(), vec![(key.clone(), value.clone())], None);
        let result = match_terms(mode, &sort_graph(), &pattern, &closed);
        assert!(
            matches!(
                result,
                MatchResult::Failed(FailReason::DifferentContents(_))
            ),
            "{mode:?}: {result:?}"
        );
    }
}

#[test]
fn matches_the_only_symbolic_map_entry() {
    let definition = map_definition();
    let key_variable = variable("KEY", Sort::simple("MapKey"));
    let value_variable = variable("VALUE", Sort::simple("MapValue"));
    let key = domain_value(Sort::simple("MapKey"), "key");
    let value = domain_value(Sort::simple("MapValue"), "value");
    let pattern = Term::map(
        definition.clone(),
        vec![(
            Term::variable(key_variable.clone()),
            Term::variable(value_variable.clone()),
        )],
        None,
    );
    let subject = Term::map(definition, vec![(key.clone(), value.clone())], None);

    assert_eq!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Success(Substitution::from([
            (key_variable, key),
            (value_variable, value),
        ]))
    );
}

#[test]
fn empties_a_map_frame_after_an_unambiguous_selection() {
    let definition = map_definition();
    let key_variable = variable("KEY", Sort::simple("MapKey"));
    let value_variable = variable("VALUE", Sort::simple("MapValue"));
    let rest_variable = variable("REST", Sort::simple("MapSort"));
    let key = domain_value(Sort::simple("MapKey"), "key");
    let value = domain_value(Sort::simple("MapValue"), "value");
    let empty = Term::map(definition.clone(), Vec::new(), None);
    let pattern = Term::map(
        definition.clone(),
        vec![(
            Term::variable(key_variable.clone()),
            Term::variable(value_variable.clone()),
        )],
        Some(Term::variable(rest_variable.clone())),
    );
    let subject = Term::map(definition, vec![(key.clone(), value.clone())], None);

    assert_eq!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Success(Substitution::from([
            (key_variable, key),
            (rest_variable, empty),
            (value_variable, value),
        ]))
    );
}

/// A pattern reading bindings of a 40-entry map at ground keys, some by a key variable that an
/// earlier argument binds, with the rest as a frame: every bound key yields its value, the frame
/// is the map without them, and a key the closed map does not bind refutes the match, in every
/// mode. The keys' text order (`"10"` before `"2"`) is not their numeric order.
#[test]
fn reads_ground_keys_of_a_large_map_and_leaves_the_rest_as_the_frame() {
    let definition = map_definition();
    let key_sort = Sort::simple("MapKey");
    let value_sort = Sort::simple("MapValue");
    let map_sort = Sort::simple("MapSort");
    let key = |index: u32| domain_value(key_sort, &index.to_string());
    let value = |index: u32| domain_value(value_sort, &index.to_string());
    let subject_map = Term::map(
        definition.clone(),
        (0..40)
            .map(|index| (key(2 * index), value(index)))
            .collect(),
        None,
    );
    let pair = injective_constructor("pair", vec![key_sort, map_sort], sort());
    let read = |first: Term, read_keys: &[Term]| {
        let mut entries = vec![(var("K", key_sort), var("BY_VARIABLE", value_sort))];
        entries.extend(
            read_keys
                .iter()
                .enumerate()
                .map(|(index, read)| (read.clone(), var(&format!("V{index}"), value_sort))),
        );
        let pattern = Term::application(
            pair.clone(),
            Vec::new(),
            vec![
                var("K", key_sort),
                Term::map(definition.clone(), entries, Some(var("REST", map_sort))),
            ],
        );
        let subject = Term::application(pair.clone(), Vec::new(), vec![first, subject_map.clone()]);
        (pattern, subject)
    };
    let (pattern, subject) = read(key(46), &[key(0), key(18), key(78)]);
    let frame = Term::map(
        definition.clone(),
        (0..40)
            .filter(|index| ![0, 9, 23, 39].contains(index))
            .map(|index| (key(2 * index), value(index)))
            .collect(),
        None,
    );
    let expected = Substitution::from([
        (variable("K", key_sort), key(46)),
        (variable("BY_VARIABLE", value_sort), value(23)),
        (variable("V0", value_sort), value(0)),
        (variable("V1", value_sort), value(9)),
        (variable("V2", value_sort), value(39)),
        (variable("REST", map_sort), frame),
    ]);
    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        assert_eq!(
            match_terms(mode, &sort_graph(), &pattern, &subject),
            MatchResult::Success(expected.clone()),
            "{mode:?}"
        );
    }
    // The failure names the pattern key the subject lacks, after `K` is bound.
    for (first, read_keys, missing) in [
        (key(46), vec![key(19)], key(19)),
        (key(47), vec![key(18)], key(47)),
    ] {
        let (pattern, subject) = read(first, &read_keys);
        for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
            assert_eq!(
                match_terms(mode, &sort_graph(), &pattern, &subject),
                MatchResult::Failed(FailReason::KeyNotFound(missing.clone())),
                "{mode:?}"
            );
        }
    }
}

/// A ground set that lacks a ground element of the pattern, and a ground map with an entry that a
/// closed pattern does not name, are refuted in every mode. Callers read only which refutation
/// it is; a missing element is named, the collections' contents are not checked.
#[test]
fn refutes_ground_collections_that_lack_or_add_an_entry() {
    let set_definition = set_definition();
    let element = |name| domain_value(Sort::simple("SetElement"), name);
    let set_pattern = Term::set(
        set_definition.clone(),
        vec![element("b")],
        Some(var("REST", Sort::simple("SetSort"))),
    );
    let set_subject = Term::set(set_definition, vec![element("a"), element("c")], None);

    let map_definition = map_definition();
    let key = |name| domain_value(Sort::simple("MapKey"), name);
    let map_pattern = Term::map(
        map_definition.clone(),
        vec![(key("a"), var("VALUE", Sort::simple("MapValue")))],
        None,
    );
    let map_subject = Term::map(
        map_definition,
        vec![
            (key("a"), domain_value(Sort::simple("MapValue"), "1")),
            (key("c"), domain_value(Sort::simple("MapValue"), "3")),
        ],
        None,
    );

    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        let result = match_terms(mode, &sort_graph(), &set_pattern, &set_subject);
        assert!(
            result == MatchResult::Failed(FailReason::KeyNotFound(element("b"))),
            "{mode:?}: {result:?}"
        );
        let result = match_terms(mode, &sort_graph(), &map_pattern, &map_subject);
        assert!(
            matches!(
                result,
                MatchResult::Failed(FailReason::DifferentContents(_))
            ),
            "{mode:?}: {result:?}"
        );
    }
}

#[test]
fn defers_a_symbolic_map_entry_against_a_subject_frame() {
    let definition = map_definition();
    let key_variable = variable("KEY", Sort::simple("MapKey"));
    let value_variable = variable("VALUE", Sort::simple("MapValue"));
    let rest_variable = variable("REST", Sort::simple("MapSort"));
    let subject_key = variable("SUBJECT_KEY", Sort::simple("MapKey"));
    let subject_value = variable("SUBJECT_VALUE", Sort::simple("MapValue"));
    let subject_rest = variable("SUBJECT_REST", Sort::simple("MapSort"));
    let pattern = Term::map(
        definition.clone(),
        vec![(
            Term::variable(key_variable.clone()),
            Term::variable(value_variable.clone()),
        )],
        Some(Term::variable(rest_variable.clone())),
    );
    let subject = Term::map(
        definition.clone(),
        vec![(
            Term::variable(subject_key.clone()),
            Term::variable(subject_value.clone()),
        )],
        Some(Term::variable(subject_rest.clone())),
    );

    assert!(matches!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Indeterminate { substitution, remainder }
            if substitution.is_empty()
                && remainder == vec![(pattern.clone(), subject.clone())]
    ));
    let closed_subject = Term::map(
        definition,
        vec![(Term::variable(subject_key), Term::variable(subject_value))],
        None,
    );
    assert!(matches!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &closed_subject,),
        MatchResult::Success(_)
    ));
}

/// A pattern with more entries than a rest-free subject that binds each key once has no instance
/// equal to it: a defined instance has a key per pattern entry, the subject has fewer keys. That
/// holds for symbolic pattern keys, with or without a pattern rest, and is refuted in every mode.
/// Against a subject whose keys may denote one value (variable keys) or that has a rest, the
/// count proves nothing and the rewrite match stays undecided.
#[test]
fn refutes_more_pattern_entries_than_a_closed_subject_has() {
    let definition = map_definition();
    let key_sort = Sort::simple("MapKey");
    let value_sort = Sort::simple("MapValue");
    let key = |name| domain_value(key_sort, name);
    let value = |name| domain_value(value_sort, name);
    let symbolic_entries = |count: usize, rest: Option<Term>| {
        Term::map(
            definition.clone(),
            (1..=count)
                .map(|index| {
                    (
                        var(&format!("K{index}"), key_sort),
                        var(&format!("V{index}"), value_sort),
                    )
                })
                .collect(),
            rest,
        )
    };
    let ground_subject = Term::map(definition.clone(), vec![(key("a"), value("1"))], None);
    for pattern in [
        symbolic_entries(2, None),
        symbolic_entries(2, Some(var("REST", Sort::simple("MapSort")))),
        Term::map(
            definition.clone(),
            vec![
                (key("a"), var("V1", value_sort)),
                (var("K2", key_sort), var("V2", value_sort)),
            ],
            None,
        ),
    ] {
        for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
            let result = match_terms(mode, &sort_graph(), &pattern, &ground_subject);
            assert!(
                matches!(
                    result,
                    MatchResult::Failed(FailReason::DifferentContents(_))
                ),
                "{mode:?}: {pattern:?}: {result:?}"
            );
        }
    }

    let variable_keys = Term::map(
        definition.clone(),
        vec![
            (var("S1", key_sort), value("1")),
            (var("S2", key_sort), value("2")),
        ],
        None,
    );
    let with_rest = Term::map(
        definition.clone(),
        vec![(key("a"), value("1"))],
        Some(var("SUBJECT_REST", Sort::simple("MapSort"))),
    );
    for subject in [variable_keys, with_rest] {
        let pattern = symbolic_entries(3, None);
        let result = match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject);
        assert!(
            matches!(result, MatchResult::Indeterminate { .. }),
            "{subject:?}: {result:?}"
        );
    }
}

#[test]
fn extracts_a_map_remainder_after_common_keys() {
    let definition = map_definition();
    let common_key = domain_value(Sort::simple("MapKey"), "common");
    let extra_key = domain_value(Sort::simple("MapKey"), "extra");
    let common_value = domain_value(Sort::simple("MapValue"), "common-value");
    let extra_value = domain_value(Sort::simple("MapValue"), "extra-value");
    let remainder = variable("REST", Sort::simple("MapSort"));
    let pattern = Term::map(
        definition.clone(),
        vec![(common_key.clone(), common_value.clone())],
        Some(Term::variable(remainder.clone())),
    );
    let expected = Term::map(
        definition.clone(),
        vec![(extra_key.clone(), extra_value.clone())],
        None,
    );
    let subject = Term::map(
        definition,
        vec![(common_key, common_value), (extra_key, extra_value)],
        None,
    );

    assert_eq!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Success(Substitution::from([(remainder, expected)]))
    );
}

#[test]
fn matches_identical_concrete_sets_independent_of_input_order() {
    let definition = set_definition();
    let first = domain_value(Sort::simple("SetElement"), "first");
    let second = domain_value(Sort::simple("SetElement"), "second");
    let pattern = Term::set(
        definition.clone(),
        vec![first.clone(), second.clone()],
        None,
    );
    let subject = Term::set(definition, vec![second, first], None);

    assert_eq!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Success(Substitution::new())
    );
}

#[test]
fn extracts_a_set_remainder_after_common_elements() {
    let definition = set_definition();
    let common = domain_value(Sort::simple("SetElement"), "common");
    let extra = domain_value(Sort::simple("SetElement"), "extra");
    let remainder = variable("REST", Sort::simple("SetSort"));
    let pattern = Term::set(
        definition.clone(),
        vec![common.clone()],
        Some(Term::variable(remainder.clone())),
    );
    let expected = Term::set(definition.clone(), vec![extra.clone()], None);
    let subject = Term::set(definition, vec![common, extra], None);

    assert_eq!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Success(Substitution::from([(remainder, expected)]))
    );
}

#[test]
fn matches_an_unambiguous_symbolic_set_element() {
    let definition = set_definition();
    let element_variable = variable("ELEMENT", Sort::simple("SetElement"));
    let element = domain_value(Sort::simple("SetElement"), "element");
    let pattern = Term::set(
        definition.clone(),
        vec![Term::variable(element_variable.clone())],
        None,
    );
    let subject = Term::set(definition, vec![element.clone()], None);

    assert_eq!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Success(Substitution::from([(element_variable, element)]))
    );
}

#[test]
fn empties_a_set_frame_after_an_unambiguous_selection() {
    let definition = set_definition();
    let element_variable = variable("ELEMENT", Sort::simple("SetElement"));
    let rest_variable = variable("REST", Sort::simple("SetSort"));
    let element = domain_value(Sort::simple("SetElement"), "element");
    let empty = Term::set(definition.clone(), Vec::new(), None);
    let pattern = Term::set(
        definition.clone(),
        vec![Term::variable(element_variable.clone())],
        Some(Term::variable(rest_variable.clone())),
    );
    let subject = Term::set(definition, vec![element.clone()], None);

    assert_eq!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Success(Substitution::from([
            (element_variable, element),
            (rest_variable, empty),
        ]))
    );
}

#[test]
fn defers_a_symbolic_set_element_against_a_subject_frame() {
    let definition = set_definition();
    let element_variable = variable("ELEMENT", Sort::simple("SetElement"));
    let rest_variable = variable("REST", Sort::simple("SetSort"));
    let subject_element = variable("SUBJECT_ELEMENT", Sort::simple("SetElement"));
    let subject_rest = variable("SUBJECT_REST", Sort::simple("SetSort"));
    let pattern = Term::set(
        definition.clone(),
        vec![Term::variable(element_variable.clone())],
        Some(Term::variable(rest_variable.clone())),
    );
    let subject = Term::set(
        definition.clone(),
        vec![Term::variable(subject_element.clone())],
        Some(Term::variable(subject_rest.clone())),
    );

    assert!(matches!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Indeterminate { substitution, remainder }
            if substitution.is_empty()
                && remainder == vec![(pattern.clone(), subject.clone())]
    ));
    let closed_subject = Term::set(definition, vec![Term::variable(subject_element)], None);
    assert!(matches!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &closed_subject,),
        MatchResult::Success(_)
    ));
}

/// A closed set pattern whose elements the subject holds, against a subject with a frame or a
/// function application beside them: the rest may be the empty set, so the match is open in
/// every mode. A subject element beside the rest that the exhausted pattern does not hold
/// refutes it in every mode.
#[test]
fn defers_a_closed_set_pattern_against_a_variable_frame_in_every_mode() {
    let definition = set_definition();
    let first = domain_value(Sort::simple("SetElement"), "first");
    let second = domain_value(Sort::simple("SetElement"), "second");
    let mut symbol = (*function()).clone();
    symbol.name = "setFunction".into();
    symbol.result_sort = Sort::simple("SetSort");
    let applied = application(Arc::new(symbol), var("X", sort()));
    let pattern = Term::set(definition.clone(), vec![first.clone()], None);

    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        for rest in [var("FRAME", Sort::simple("SetSort")), applied.clone()] {
            let subject = Term::set(definition.clone(), vec![first.clone()], Some(rest.clone()));
            let result = match_terms(mode, &sort_graph(), &pattern, &subject);
            assert!(
                matches!(
                    &result,
                    MatchResult::Indeterminate { substitution, remainder }
                        if substitution.is_empty() && remainder.len() == 1
                ),
                "{mode:?}: {rest:?}: {result:?}"
            );

            let wider_subject = Term::set(
                definition.clone(),
                vec![first.clone(), second.clone()],
                Some(rest.clone()),
            );
            let result = match_terms(mode, &sort_graph(), &pattern, &wider_subject);
            assert!(
                matches!(
                    result,
                    MatchResult::Failed(FailReason::DifferentContents(_))
                ),
                "{mode:?}: {rest:?}: {result:?}"
            );
        }
    }
}

#[test]
fn defers_ambiguous_symbolic_set_selection() {
    let definition = set_definition();
    let pattern = Term::set(
        definition.clone(),
        vec![var("ELEMENT", Sort::simple("SetElement"))],
        Some(var("REST", Sort::simple("SetSort"))),
    );
    let subject = Term::set(
        definition,
        vec![
            domain_value(Sort::simple("SetElement"), "first"),
            domain_value(Sort::simple("SetElement"), "second"),
        ],
        None,
    );

    assert!(matches!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Indeterminate { remainder, .. } if remainder == vec![(pattern, subject)]
    ));
}

#[test]
fn rejects_a_nonempty_pattern_against_the_empty_set() {
    let definition = set_definition();
    let pattern = Term::set(
        definition.clone(),
        vec![var("ELEMENT", Sort::simple("SetElement"))],
        Some(var("REST", Sort::simple("SetSort"))),
    );
    let subject = Term::set(definition, Vec::new(), None);

    assert!(matches!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Failed(FailReason::DifferentContents(_))
    ));
}

/// Set concatenation is nilpotent: a set that holds an element twice is `\bottom`, so it matches
/// nothing, and a pattern whose elements the substitution makes equal matches nothing either.
#[test]
fn a_set_holding_an_element_twice_matches_nothing() {
    let definition = set_definition();
    let element = domain_value(Sort::simple("SetElement"), "a");
    let repeated = Term::set(
        definition.clone(),
        vec![element.clone(), element.clone()],
        None,
    );
    let rest = var("REST", Sort::simple("SetSort"));
    let pattern = Term::set(
        definition.clone(),
        vec![var("X", Sort::simple("SetElement"))],
        Some(rest),
    );
    assert!(matches!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &repeated),
        MatchResult::Failed(FailReason::DuplicateKeys(found, _)) if found == element
    ));

    let pair = Arc::new(Symbol::constructor(
        "pair",
        vec![Sort::simple("SetElement"), Sort::simple("SetSort")],
        sort(),
    ));
    let x = var("X", Sort::simple("SetElement"));
    let pattern = Term::application(
        pair.clone(),
        Vec::new(),
        vec![
            x.clone(),
            Term::set(definition.clone(), vec![x, element.clone()], None),
        ],
    );
    let subject = Term::application(
        pair,
        Vec::new(),
        vec![
            element.clone(),
            Term::set(
                definition,
                vec![element, domain_value(Sort::simple("SetElement"), "b")],
                None,
            ),
        ],
    );
    // `pair` is a hand-built constructor with no written injectivity: `X` is bound to `element`
    // by decomposing it (without it `X = b` gives an equal set). No sentence equates `pair`, so
    // its injectivity holds in every reading of kk:t396-ctor-attribute-alone (t396 (4)), and a
    // strict scope refutes the match reading nothing. Where a constructor's injectivity rests
    // on a reading, the matcher asks it (`src/tests/matching.rs`,
    // `a_declared_injective_function_is_not_matched_by_its_arguments`, at `u` carrying
    // `unit{}()`).
    let scope = k_rust_backend::open_point::ReadingScope::enter(
        k_rust_backend::open_point::ReadingMode::Strict,
    );
    assert!(matches!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Failed(FailReason::DuplicateKeys(..))
    ));
    assert!(scope.readings().is_empty());
    assert_eq!(scope.opened(), None);
}

/// At a `SET.Set` sort that is not the library's (`SetSortKind::Other`), a set holding an
/// element twice matches nothing only under the reading `hook-carries` of hook-at-declared-sort;
/// under `dedup` it is the set holding the element once. So the pattern `{X, a}` whose `X` the
/// substitution makes `a` refutes the match where a default-mode scope takes that reading,
/// recording it, and work that takes no reading leaves the match undecided. The library's Set
/// ([`a_set_holding_an_element_twice_matches_nothing`]) refutes it in every mode, with no reading.
#[test]
fn a_repeated_element_at_another_set_sort_refutes_only_under_hook_carries() {
    use k_rust_backend::open_point::{ReadingMode, ReadingScope};
    let other = Arc::new(k_rust_backend::term::SetDefinition {
        set_kind: k_rust_backend::term::SetSortKind::Other {
            element_value_written: true,
        },
        ..(*set_definition()).clone()
    });
    let element = domain_value(Sort::simple("SetElement"), "a");
    let pair = injective_constructor(
        "pair",
        vec![Sort::simple("SetElement"), Sort::simple("SetSort")],
        sort(),
    );
    let x = var("X", Sort::simple("SetElement"));
    let pair_of = |definition: &Arc<k_rust_backend::term::SetDefinition>, first, elements| {
        Term::application(
            pair.clone(),
            Vec::new(),
            vec![first, Term::set(definition.clone(), elements, None)],
        )
    };
    let pattern = |definition| pair_of(definition, x.clone(), vec![x.clone(), element.clone()]);
    let subject = |definition| pair_of(definition, element.clone(), vec![element.clone()]);
    let matched = |definition| {
        match_terms(
            MatchMode::Rewrite,
            &sort_graph(),
            &pattern(definition),
            &subject(definition),
        )
    };

    // Undecided: the pattern's set under the substitution, holding `a` twice, is left against
    // the subject's set, which the collection solver claims no solution for.
    let repeated = Term::set(other.clone(), vec![element.clone(), element.clone()], None);
    let once = Term::set(other.clone(), vec![element.clone()], None);
    assert!(matches!(
        matched(&other),
        MatchResult::Indeterminate { remainder, .. } if remainder == vec![(repeated, once)]
    ));
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(matches!(
        matched(&other),
        MatchResult::Failed(FailReason::DuplicateKeys(found, _)) if found == element
    ));
    assert_eq!(scope.readings(), [carries()]);
    drop(scope);

    // The contrast: at the library's Set the repeat refutes the match in strict mode too, and no
    // reading is taken.
    let scope = ReadingScope::enter(ReadingMode::Strict);
    assert!(matches!(
        matched(&set_definition()),
        MatchResult::Failed(FailReason::DuplicateKeys(found, _)) if found == element
    ));
    assert_eq!(scope.readings(), []);
    assert_eq!(scope.opened(), None);
}

/// A Set sort that is not the library's (`SetSortKind::Other`), with the library's symbols and
/// an F1 sentence written for its element symbol.
fn other_set_definition() -> Arc<k_rust_backend::term::SetDefinition> {
    Arc::new(k_rust_backend::term::SetDefinition {
        set_kind: k_rust_backend::term::SetSortKind::Other {
            element_value_written: true,
        },
        ..(*set_definition()).clone()
    })
}

/// The reading `hook-carries` of hook-at-declared-sort, as a scope records it; a named constant,
/// so `cargo check --tests` checks the reading against the registry row.
fn carries() -> k_rust_backend::open_point::ParameterReading {
    use k_rust_backend::open_point::{OpenPoint, ParameterReading};
    const CARRIES: ParameterReading =
        ParameterReading::at(OpenPoint::HOOK_AT_DECLARED_SORT, "hook-carries");
    CARRIES
}

/// `{a}` against `{a, B}`: once the common `a` cancels, the closed pattern has no element left
/// for the subject's `B`, a clash of item counts. That reads the subject's two elements as
/// distinct, the reading `hook-carries` of hook-at-declared-sort at a Set sort that is not the
/// library's; under `dedup` the subject is `{a}` where `B = a`, which the pattern matches. So a
/// default-mode scope refutes the match by the clash, recording the reading; a strict scope
/// stops at the point, and work that takes no reading leaves the pair to the collection solver,
/// undecided. The contrast: at the library's Set the clash is K's text, in strict mode too.
#[test]
fn a_count_clash_at_another_set_sort_refutes_only_under_hook_carries() {
    use k_rust_backend::open_point::{OpenPoint, ReadingMode, ReadingScope};
    let element = || domain_value(Sort::simple("SetElement"), "a");
    let b = var("B", Sort::simple("SetElement"));
    let matched = |definition: &Arc<k_rust_backend::term::SetDefinition>| {
        let pattern = Term::set(definition.clone(), vec![element()], None);
        let subject = Term::set(definition.clone(), vec![element(), b.clone()], None);
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject)
    };
    let clash = |result: &MatchResult, definition: &Arc<k_rust_backend::term::SetDefinition>| {
        matches!(
            result,
            MatchResult::Failed(FailReason::DifferentContents(clash))
                if *clash.pattern() == Term::set(definition.clone(), Vec::new(), None)
                    && *clash.subject() == Term::set(definition.clone(), vec![b.clone()], None)
        )
    };
    let other = other_set_definition();

    let undecided = matched(&other);
    assert!(
        matches!(&undecided, MatchResult::Indeterminate { remainder, .. }
            if remainder.len() == 1 && remainder[0].1 == Term::set(other.clone(), vec![element(), b.clone()], None)),
        "{undecided:?}"
    );

    let scope = ReadingScope::enter(ReadingMode::Default);
    assert!(clash(&matched(&other), &other));
    assert_eq!(scope.readings(), [carries()]);
    drop(scope);

    let scope = ReadingScope::enter(ReadingMode::Strict);
    assert!(matches!(matched(&other), MatchResult::Indeterminate { .. }));
    assert_eq!(scope.readings(), []);
    assert_eq!(
        scope.opened(),
        Some(OpenPoint::HOOK_AT_DECLARED_SORT.into())
    );
    drop(scope);

    let library = set_definition();
    let scope = ReadingScope::enter(ReadingMode::Strict);
    assert!(clash(&matched(&library), &library));
    assert_eq!(scope.readings(), []);
    assert_eq!(scope.opened(), None);
}

/// `{X} REST` against `{a}`: `X` takes `a` and `REST` the subject's other elements, none. Under
/// `dedup` at a Set sort that is not the library's, `REST` may also be `{a}`, the element `X`
/// matched held again, so that solution is all of them only under `hook-carries`, which a
/// default-mode scope takes and records; a strict scope stops at the point. The contrast: `{X}`
/// alone against `{a}` has the one solution in every reading, and takes none; at the library's
/// Set the frame binding is K's text, in strict mode too.
#[test]
fn a_frame_beside_an_element_at_another_set_sort_is_bound_only_under_hook_carries() {
    use k_rust_backend::open_point::{OpenPoint, ReadingMode, ReadingScope};
    let element = || domain_value(Sort::simple("SetElement"), "a");
    let x = variable("X", Sort::simple("SetElement"));
    let rest = variable("REST", Sort::simple("SetSort"));
    let matched = |definition: &Arc<k_rust_backend::term::SetDefinition>, frame: bool| {
        let pattern = Term::set(
            definition.clone(),
            vec![Term::variable(x.clone())],
            frame.then(|| Term::variable(rest.clone())),
        );
        let subject = Term::set(definition.clone(), vec![element()], None);
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject)
    };
    let bound = |definition: &Arc<k_rust_backend::term::SetDefinition>| {
        MatchResult::Success(Substitution::from([
            (x.clone(), element()),
            (
                rest.clone(),
                Term::set(definition.clone(), Vec::new(), None),
            ),
        ]))
    };
    let other = other_set_definition();

    assert!(matches!(
        matched(&other, true),
        MatchResult::Indeterminate { .. }
    ));

    let scope = ReadingScope::enter(ReadingMode::Default);
    assert_eq!(matched(&other, true), bound(&other));
    assert_eq!(scope.readings(), [carries()]);
    drop(scope);

    let scope = ReadingScope::enter(ReadingMode::Strict);
    assert!(matches!(
        matched(&other, true),
        MatchResult::Indeterminate { .. }
    ));
    assert_eq!(
        scope.opened(),
        Some(OpenPoint::HOOK_AT_DECLARED_SORT.into())
    );
    drop(scope);

    let scope = ReadingScope::enter(ReadingMode::Strict);
    assert_eq!(
        matched(&other, false),
        MatchResult::Success(Substitution::from([(x.clone(), element())]))
    );
    let library = set_definition();
    assert_eq!(matched(&library, true), bound(&library));
    assert_eq!(scope.readings(), []);
    assert_eq!(scope.opened(), None);
}

/// `{c}` against `{a, b}`, all three distinct domain values, at a Set sort that is not the
/// library's: neither side has a rest and each fixes constructor-like elements, so no instance
/// of either concatenates two sets with an element in common, and every reading of
/// hook-at-declared-sort gives each the set of its elements' values. The match is refuted on `c`
/// without reading the point: in no scope, and in a default and a strict scope, neither of which
/// records a reading or stops. The contrast:
/// `{c, X}`, whose `X` may be `c`, has an instance that concatenates `{c}` with `{c}`, whose
/// value the reading `rest` leaves to the interpretation, so the match reads the point: a
/// strict scope stops at it, and a default one refutes on `c`, recording `hook-carries`.
#[test]
fn a_closed_pattern_element_no_subject_element_holds_refutes_in_every_reading() {
    use k_rust_backend::open_point::{OpenPoint, ReadingMode, ReadingScope};
    let element = |value: &str| domain_value(Sort::simple("SetElement"), value);
    let other = other_set_definition();
    let matched = |symbolic: bool| {
        let mut elements = vec![element("c")];
        if symbolic {
            elements.push(var("X", Sort::simple("SetElement")));
        }
        let pattern = Term::set(other.clone(), elements, None);
        let subject = Term::set(other.clone(), vec![element("a"), element("b")], None);
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject)
    };
    let refuted = |result: &MatchResult| matches!(result, MatchResult::Failed(FailReason::KeyNotFound(key)) if *key == element("c"));

    let result = matched(false);
    assert!(refuted(&result), "{result:?}");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let scope = ReadingScope::enter(mode);
        let result = matched(false);
        assert!(refuted(&result), "{mode:?}: {result:?}");
        assert_eq!(scope.readings(), [], "{mode:?}");
        assert_eq!(scope.opened(), None, "{mode:?}");
    }

    let scope = ReadingScope::enter(ReadingMode::Strict);
    assert!(matches!(matched(true), MatchResult::Indeterminate { .. }));
    assert_eq!(
        scope.opened(),
        Some(OpenPoint::HOOK_AT_DECLARED_SORT.into())
    );
    drop(scope);
    let scope = ReadingScope::enter(ReadingMode::Default);
    let result = matched(true);
    assert!(refuted(&result), "{result:?}");
    assert_eq!(scope.readings(), [carries()]);
}

/// `{c} REST` against `{a, b}`, all three distinct domain values, at a Set sort that is not the
/// library's: `c` is no subject element, but an instance of the pattern whose `REST` holds `c`
/// concatenates two sets with an element in common, whose value the reading `rest` of
/// hook-at-declared-sort leaves to the interpretation, possibly `{a, b}`. So the refutation
/// reads the point: a default scope refutes on `c`, recording `hook-carries`; a strict scope
/// stops at it; work that takes no reading leaves the match undecided. The contrast: `{c}`,
/// with no rest, is refuted in every reading
/// (`a_closed_pattern_element_no_subject_element_holds_refutes_in_every_reading`); `{a} REST`
/// binds `REST` to `{b}` only under `hook-carries` (under `dedup` it may be `{a, b}`), so a
/// strict scope stops at the point and a default one records the reading.
#[test]
fn a_pattern_element_beside_a_frame_no_subject_element_holds_reads_the_point() {
    use k_rust_backend::open_point::{OpenPoint, ReadingMode, ReadingScope};
    let element = |value: &str| domain_value(Sort::simple("SetElement"), value);
    let rest = variable("REST", Sort::simple("SetSort"));
    let other = other_set_definition();
    let matched = |fixed: &str| {
        let pattern = Term::set(
            other.clone(),
            vec![element(fixed)],
            Some(Term::variable(rest.clone())),
        );
        let subject = Term::set(other.clone(), vec![element("a"), element("b")], None);
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject)
    };
    let refuted = |result: &MatchResult| matches!(result, MatchResult::Failed(FailReason::KeyNotFound(key)) if *key == element("c"));
    let undecided = |result: &MatchResult| matches!(result, MatchResult::Indeterminate { .. });
    const POINT: OpenPoint = OpenPoint::HOOK_AT_DECLARED_SORT;

    let result = matched("c");
    assert!(undecided(&result), "{result:?}");

    let scope = ReadingScope::enter(ReadingMode::Default);
    let result = matched("c");
    assert!(refuted(&result), "{result:?}");
    assert_eq!(scope.readings(), [carries()]);
    drop(scope);

    let scope = ReadingScope::enter(ReadingMode::Strict);
    let result = matched("c");
    assert!(undecided(&result), "{result:?}");
    assert_eq!(scope.readings(), []);
    assert_eq!(scope.opened(), Some(POINT.into()));
    drop(scope);

    let scope = ReadingScope::enter(ReadingMode::Strict);
    assert!(undecided(&matched("a")));
    assert_eq!(scope.opened(), Some(POINT.into()));
    drop(scope);
    let scope = ReadingScope::enter(ReadingMode::Default);
    assert_eq!(
        matched("a"),
        MatchResult::Success(Substitution::from([(
            rest.clone(),
            Term::set(other.clone(), vec![element("b")], None)
        )]))
    );
    assert_eq!(scope.readings(), [carries()]);
}

#[test]
fn reports_duplicate_map_keys() {
    let definition = map_definition();
    let key = domain_value(Sort::simple("MapKey"), "duplicate");
    let pattern = Term::map(
        definition.clone(),
        vec![
            (key.clone(), domain_value(Sort::simple("MapValue"), "one")),
            (key.clone(), domain_value(Sort::simple("MapValue"), "two")),
        ],
        None,
    );
    let subject = Term::map(definition, Vec::new(), None);

    assert!(matches!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Failed(FailReason::DuplicateKeys(found, _)) if found == key
    ));
}

#[test]
fn reports_the_least_duplicate_map_key() {
    let definition = map_definition();
    let key = |name| domain_value(Sort::simple("MapKey"), name);
    let value = |name| domain_value(Sort::simple("MapValue"), name);
    let subject = Term::map(
        definition.clone(),
        vec![
            (key("b"), value("one")),
            (key("b"), value("two")),
            (key("a"), value("one")),
            (key("a"), value("two")),
        ],
        None,
    );
    let pattern = Term::map(definition, Vec::new(), None);

    assert!(matches!(
        match_terms(MatchMode::Rewrite, &sort_graph(), &pattern, &subject),
        MatchResult::Failed(FailReason::DuplicateKeys(found, _)) if found == key("a")
    ));
}

/// A pattern variable bound to a subject variable reaches a map key, so that matching binds the
/// subject variable `X` to the subject key: `pair(K, {K |-> V})` against `pair(X, {key(X) |->
/// 1})` asks `X = key(X)`. Through the free constructor `succ` the equation has no finite
/// solution, and the refutation carries the cycle where a run takes kk:t710-ctor-terms-finite's
/// `generated` (outside a run's scope the pair is left); through the function `g` it holds when
/// `g(X)` evaluates to `X`, so the pair is left to the caller in every mode, as it is through an
/// injection.
#[test]
fn a_variable_cycle_refutes_a_match_only_through_free_constructors() {
    let key_sort = Sort::simple("MapKey");
    let pair = Arc::new(Symbol::constructor(
        "pair",
        vec![key_sort, Sort::simple("MapSort")],
        sort(),
    ));
    let successor = Arc::new(Symbol::constructor("succ", vec![key_sort], key_sort));
    let mut g = Symbol::constructor("g", vec![key_sort], key_sort);
    g.attributes
        .set_symbol_type(SymbolType::Function(FunctionType::Total));
    let g = Arc::new(g);
    let x = variable("X", key_sort);
    let one = domain_value(Sort::simple("MapValue"), "1");
    let pattern = Term::application(
        pair.clone(),
        Vec::new(),
        vec![
            var("K", key_sort),
            Term::map(
                map_definition(),
                vec![(var("K", key_sort), var("V", Sort::simple("MapValue")))],
                None,
            ),
        ],
    );
    let subject = |key: Term| {
        Term::application(
            pair.clone(),
            Vec::new(),
            vec![
                Term::variable(x.clone()),
                Term::map(map_definition(), vec![(key, one.clone())], None),
            ],
        )
    };
    let through_constructor =
        Term::application(successor, Vec::new(), vec![Term::variable(x.clone())]);
    let through_function = Term::application(g, Vec::new(), vec![Term::variable(x.clone())]);
    // `X = wrap(inj(X))`: a cycle through an injection is withheld pending KRS's entry on it.
    let wrap = Arc::new(Symbol::constructor("wrap", vec![sort()], key_sort));
    let through_injection = Term::application(
        wrap,
        Vec::new(),
        vec![Term::injection(key_sort, sort(), Term::variable(x.clone()))],
    );
    for mode in [MatchMode::Rewrite, MatchMode::Evaluate] {
        let result = match_terms(
            mode,
            &sort_graph(),
            &pattern,
            &subject(through_injection.clone()),
        );
        assert!(
            matches!(
                &result,
                MatchResult::Indeterminate { remainder, .. }
                    if remainder.contains(&(Term::variable(x.clone()), through_injection.clone()))
            ),
            "{mode:?}: {result:?}"
        );
        // Outside every run's scope the refutation, which rests on kk:t710-ctor-terms-finite's
        // `generated`, is not drawn: the pair is left to the caller.
        let result = match_terms(
            mode,
            &sort_graph(),
            &pattern,
            &subject(through_constructor.clone()),
        );
        assert!(
            matches!(
                &result,
                MatchResult::Indeterminate { remainder, .. }
                    if remainder.contains(&(Term::variable(x.clone()), through_constructor.clone()))
            ),
            "{mode:?}: {result:?}"
        );
        // A default-mode run takes `generated` there and records it.
        let scope = ReadingScope::enter(ReadingMode::Default);
        let result = match_terms(
            mode,
            &sort_graph(),
            &pattern,
            &subject(through_constructor.clone()),
        );
        assert!(
            matches!(
                &result,
                MatchResult::Failed(FailReason::VariableRecursion(cycle))
                    if cycle.variable() == &x && cycle.term() == &through_constructor
            ),
            "{mode:?}: {result:?}"
        );
        assert!(
            scope
                .readings()
                .iter()
                .any(|reading| reading.parameter == "constructor-terms-finite"
                    && reading.reading == "generated"),
            "{mode:?}"
        );
        drop(scope);
        let result = match_terms(
            mode,
            &sort_graph(),
            &pattern,
            &subject(through_function.clone()),
        );
        assert!(
            matches!(
                &result,
                MatchResult::Indeterminate { remainder, .. }
                    if remainder.contains(&(Term::variable(x.clone()), through_function.clone()))
            ),
            "{mode:?}: {result:?}"
        );
    }
}

/// In `Implies` mode the two sides share variables: `q(X, Y)` against `q(Y, X)` binds `X` to
/// `Y` and then asks `Y = Y`, which holds. A variable is no cycle of itself, so the match is not
/// refuted.
#[test]
fn a_variable_is_no_cycle_of_itself() {
    let q = Arc::new(Symbol::constructor("q", vec![sort(), sort()], sort()));
    let pattern = Term::application(
        q.clone(),
        Vec::new(),
        vec![var("X", sort()), var("Y", sort())],
    );
    let subject = Term::application(q, Vec::new(), vec![var("Y", sort()), var("X", sort())]);
    let result = match_terms(MatchMode::Implies, &sort_graph(), &pattern, &subject);
    assert!(
        matches!(result, MatchResult::Indeterminate { .. }),
        "{result:?}"
    );
}

/// A refutation by the roots holds the pattern and the subject the matcher compared. The two
/// hand-built constructors have no written no-confusion sentence, so the clash rests on
/// `constructor{}()` alone and is taken in a default scope, which records the reading.
#[test]
fn a_head_clash_holds_the_compared_pattern_and_subject() {
    let other = Arc::new(Symbol::constructor("con2", vec![sort()], sort()));
    let value = domain_value(sort(), "value");
    let pattern = application(constructor(), value.clone());
    let subject = application(other, value);
    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        let _scope = k_rust_backend::open_point::ReadingScope::enter(
            k_rust_backend::open_point::ReadingMode::Default,
        );
        let MatchResult::Failed(FailReason::DifferentSymbols(clash)) =
            match_terms(mode, &sort_graph(), &pattern, &subject)
        else {
            panic!("two free constructors with different names clash in {mode:?}");
        };
        assert_eq!(clash.into_terms(), (pattern.clone(), subject.clone()));
    }
}

/// Commutativity identifies the two argument orders, so failure to match as written cannot
/// justify the owise equation. Syntactically identical arguments still select the first equation.
#[test]
fn an_uninterpreted_commutative_argument_blocks_owise() {
    let definition = algebraic_argument_definition("functional{}()", COMMUTATIVITY);
    let input = internal_term(&definition, "f{}(g{}(b{}(), a{}()))");
    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("unknown matching leaves the function unevaluated");
    assert_eq!(result.term, input);
    assert!(result.applied_rules.is_empty());

    let input = internal_term(&definition, "f{}(g{}(a{}(), b{}()))");
    let result = simplify(&definition, &input, SimplificationOptions::default())
        .expect("syntactic identity selects the first equation");
    assert_eq!(
        result.term,
        internal_term(&definition, r#"\dv{SortResult{}}("1")"#)
    );
}

const COMMUTATIVITY: &str = r"axiom{R} \equals{SortE{}, R}(
                g{}(X:SortE{}, Y:SortE{}),
                g{}(Y:SortE{}, X:SortE{})
            ) [comm{}()]";

/// `SortResult` carries a hook the backend does not know: the equations write its literals as
/// values.
fn algebraic_argument_definition(attributes: &str, axiom: &str) -> BackendDefinition {
    let source = r#"[]
        module MAIN
            sort SortE{} []
            hooked-sort SortResult{} [hook{}("BOX.Box"), hasDomainValues{}()]
            symbol a{}() : SortE{} [constructor{}(), functional{}()]
            symbol b{}() : SortE{} [constructor{}(), functional{}()]
            axiom{R} \exists{R}(Val:SortE{}, \equals{SortE{}, R}(Val:SortE{}, a{}())) []
            axiom{R} \exists{R}(Val:SortE{}, \equals{SortE{}, R}(Val:SortE{}, b{}())) []
            symbol g{}(SortE{}, SortE{}) : SortE{} [functional{}()]
            symbol f{}(SortE{}) : SortResult{} [function{}()]
            axiom{R} \equals{SortE{}, R}(
                g{}(X:SortE{}, Y:SortE{}),
                g{}(Y:SortE{}, X:SortE{})
            ) [comm{}()]
            axiom{R} \implies{R}(
                \and{R}(
                    \top{R}(),
                    \and{R}(\in{SortE{}, R}(X0:SortE{}, g{}(a{}(), b{}())), \top{R}())
                ),
                \equals{SortResult{}, R}(
                    f{}(X0:SortE{}),
                    \and{SortResult{}}(\dv{SortResult{}}("1"), \top{SortResult{}}())
                )
            ) [label{}("hit")]
            axiom{R} \implies{R}(
                \and{R}(
                    \top{R}(),
                    \and{R}(\in{SortE{}, R}(X0:SortE{}, X:SortE{}), \top{R}())
                ),
                \equals{SortResult{}, R}(
                    f{}(X0:SortE{}),
                    \and{SortResult{}}(\dv{SortResult{}}("0"), \top{SortResult{}}())
                )
            ) [label{}("fallback"), owise{}()]
        endmodule []"#;
    let source = source
        .replace("[functional{}()]", &format!("[{attributes}]"))
        .replace(
            r"axiom{R} \equals{SortE{}, R}(
                g{}(X:SortE{}, Y:SortE{}),
                g{}(Y:SortE{}, X:SortE{})
            ) [comm{}()]",
            axiom,
        );
    let syntax = parse_definition(&source).expect("algebraic definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("algebraic definition should internalize")
}

/// Decomposition of a declared algebraic function can find an equation instance, but a
/// mismatching argument must not justify owise. Cover declaration facts and axiom-only facts.
#[test]
fn declared_algebraic_function_arguments_never_refute_owise() {
    for (attributes, axiom) in [
        ("function{}(), total{}(), assoc{}()", ""),
        ("function{}(), total{}(), idem{}()", ""),
        ("function{}(), total{}()", COMMUTATIVITY),
        (
            "function{}(), total{}()",
            r"axiom{R} \equals{SortE{}, R}(
            g{}(X:SortE{}, a{}()), X:SortE{}
        ) [unit{}()]",
        ),
    ] {
        let definition = algebraic_argument_definition(attributes, axiom);
        let pattern = internal_term(&definition, "g{}(a{}(), b{}())");
        let subject = internal_term(&definition, "g{}(b{}(), a{}())");
        let matched =
            match_terms_in_definition(MatchMode::Evaluate, &definition, &pattern, &subject);
        assert!(matched.refutation().is_none(), "{attributes}: {matched:?}");
        assert!(matches!(matched, MatchResult::Indeterminate { .. }));
        let input = internal_term(&definition, "f{}(g{}(b{}(), a{}()))");
        let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();
        assert_eq!(result.term, input, "{attributes}");
        assert!(result.applied_rules.is_empty());

        let input = internal_term(&definition, "f{}(g{}(a{}(), b{}()))");
        let result = simplify(&definition, &input, SimplificationOptions::default()).unwrap();
        assert_eq!(
            result.term,
            internal_term(&definition, r#"\dv{SortResult{}}("1")"#)
        );
    }
}

/// Bindings from one algebraic argument order are only a candidate. A later conflict must
/// discard those bindings and defer the original problem; a complete candidate still succeeds.
#[test]
fn algebraic_function_candidate_bindings_cannot_feed_a_later_refutation() {
    // The complete candidate binds `X` to `a()`, a constructor written with its F1 sentence,
    // whose one value is kk:t400's `one-value` (ruling a8 (1)) and is withheld outside every
    // run. The candidate bindings, not that count, are this test's subject, so it runs in a
    // default-mode scope.
    let _run = crate::support::default_run();
    let definition = algebraic_argument_definition("function{}(), total{}()", COMMUTATIVITY);
    let pair = Arc::new(Symbol::constructor(
        "pair",
        vec![Sort::simple("SortE"); 2],
        Sort::simple("SortE"),
    ));
    let pattern = Term::application(
        pair.clone(),
        Vec::new(),
        vec![
            internal_term(&definition, "g{}(X:SortE{}, Y:SortE{})"),
            var("X", Sort::simple("SortE")),
        ],
    );
    for (last, succeeds) in [("b{}()", false), ("a{}()", true), ("Z:SortE{}", false)] {
        let subject = Term::application(
            pair.clone(),
            Vec::new(),
            vec![
                internal_term(&definition, "g{}(a{}(), b{}())"),
                internal_term(&definition, last),
            ],
        );
        let matched =
            match_terms_in_definition(MatchMode::Evaluate, &definition, &pattern, &subject);
        if succeeds {
            assert!(matches!(matched, MatchResult::Success(_)), "{matched:?}");
        } else {
            assert_eq!(
                matched,
                MatchResult::Indeterminate {
                    substitution: Substitution::new(),
                    remainder: vec![(pattern.clone(), subject)],
                }
            );
        }
    }
}

/// A sort-parametric pattern stands for each of its closed instances, as the left-hand side of an
/// axiom `axiom{S} φ(S)` does. The matcher binds no sort variable, so where a question about the
/// pattern's sorts depends on one, some instance may match and the match is undecided, in every
/// mode: never a refutation, which would let a lower-priority equation apply, certify a normal
/// form or drop a rewrite step that an instance of the pattern justifies.
#[test]
fn sort_variable_questions_leave_the_match_undecided() {
    let item = Sort::simple("SortKItem");
    let int = Sort::simple("SortInt");
    let boolean = Sort::simple("SortBool");
    let open = Sort::variable("S");
    let mut graph = SortGraph::default();
    graph.insert("SortKItem", [Name::from("SortInt"), Name::from("SortBool")]);
    graph.insert("SortInt", []);
    graph.insert("SortBool", []);
    graph.insert("SortWrap", []);
    let five = domain_value(int, "5");
    let mut wrap = Symbol::constructor("wrap", vec![open], Sort::simple("SortWrap"));
    wrap.sort_variables = vec!["S".into()];
    let wrap = Arc::new(wrap);
    let pair = injective_constructor("pair", vec![item, int], Sort::simple("SortWrap"));
    let subsorting = MatchResult::Undecided(UndecidedReason::Subsorting(
        SortError::FoundSortVariable("S".into()),
    ));

    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        // `inj{S, KItem}(X:S)` matches `inj{Int, KItem}(5)` at `S = Int`.
        let injected = Term::injection(open, item, var("X", open));
        let subject = Term::injection(int, item, five.clone());
        let matched = match_terms(mode, &graph, &injected, &subject);
        assert_eq!(matched, subsorting, "{mode:?}");
        assert!(matched.refutation().is_none(), "{mode:?}");

        // `X:S` matches `5` at `S = Int`.
        assert_eq!(
            match_terms(mode, &graph, &var("X", open), &five),
            subsorting,
            "{mode:?}",
        );

        // `wrap{S}(X:S)` matches `wrap{Int}(5)` at `S = Int`: one symbol on that instance.
        let pattern = Term::application(wrap.clone(), vec![open], vec![var("X", open)]);
        let subject = Term::application(wrap.clone(), vec![int], vec![five.clone()]);
        assert_eq!(
            match_terms(mode, &graph, &pattern, &subject),
            MatchResult::Undecided(UndecidedReason::OpenSorts(pattern.clone(), subject)),
            "{mode:?}",
        );

        // Two closed sort arguments that differ are still refuted.
        let closed = Term::application(wrap.clone(), vec![int], vec![var("Y", int)]);
        let other = Term::application(
            wrap.clone(),
            vec![boolean],
            vec![domain_value(boolean, "true")],
        );
        assert!(
            matches!(
                match_terms(mode, &graph, &closed, &other),
                MatchResult::Failed(FailReason::DifferentSorts(..))
            ),
            "{mode:?}",
        );

        // A refuted pair refutes the problem although another pair is undecided: `1` is not
        // `2` on any instance of `S`.
        let pattern = Term::application(
            pair.clone(),
            Vec::new(),
            vec![
                Term::injection(open, item, var("X", open)),
                domain_value(int, "1"),
            ],
        );
        let subject = Term::application(
            pair.clone(),
            Vec::new(),
            vec![
                Term::injection(int, item, five.clone()),
                domain_value(int, "2"),
            ],
        );
        assert!(
            matches!(
                match_terms(mode, &graph, &pattern, &subject),
                MatchResult::Failed(FailReason::DifferentValues(..))
            ),
            "{mode:?}",
        );
    }
}

/// Two injections from sorts neither of which is below the other, on any instance of the sort
/// variable (the order relates neither head to the other): a constructor-like operand is no
/// injection from a common subsort, so the pair is refuted; otherwise whether the sources have a
/// common subsort depends on the variable, and the match is undecided.
#[test]
fn injections_from_open_incomparable_sources_are_refuted_only_by_a_constructor() {
    let item = Sort::simple("SortKItem");
    let foo = Sort::simple("SortFoo");
    let open_list = Sort::application(Name::from("SortList"), vec![Sort::variable("S")]);
    let mut graph = SortGraph::default();
    graph.insert("SortKItem", [Name::from("SortFoo"), Name::from("SortList")]);
    graph.insert("SortFoo", []);
    graph.insert("SortList", []);
    let pattern = Term::injection(open_list, item, var("L", open_list));
    let symbolic = Term::injection(foo, item, var("F", foo));
    let concrete = Term::injection(foo, item, domain_value(foo, "foo"));
    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        assert_eq!(
            outcome(match_terms(mode, &graph, &pattern, &symbolic)),
            Outcome::Undecided,
            "{mode:?}",
        );
        assert_eq!(
            outcome(match_terms(mode, &graph, &pattern, &concrete)),
            Outcome::Failed,
            "{mode:?}",
        );
    }
}

/// One-way matching binds the pattern's variables only, so a variable on both sides of an
/// `Evaluate` problem leaves it undecided: the pattern renamed apart has the same instances, and
/// here matches (`X' = con1(X)`). It is never a refutation, whose answer would then depend on
/// the names the two sides happen to share.
#[test]
fn shared_variables_leave_an_evaluate_match_undecided() {
    let pattern = var("X", sort());
    let subject = application(constructor(), var("X", sort()));
    let matched = match_terms(
        MatchMode::Evaluate,
        &SortGraph::default(),
        &pattern,
        &subject,
    );
    assert_eq!(
        matched,
        MatchResult::Undecided(UndecidedReason::SharedVariables(
            [variable("X", sort())].into_iter().collect()
        ))
    );
    assert!(matched.refutation().is_none());
    assert_eq!(
        outcome(match_terms(
            MatchMode::Rewrite,
            &SortGraph::default(),
            &pattern,
            &subject
        )),
        Outcome::Indeterminate,
    );
}
