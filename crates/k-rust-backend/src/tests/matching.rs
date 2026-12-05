//! Crate-internal contracts of `crate::matching` (`pub(crate)` entry points).

use std::{collections::BTreeSet, sync::Arc};

use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

use super::matching_oracle::{match_map_terms_all, match_set_terms_all};
use crate::{
    condition::MatchSolution,
    definition::BackendDefinition,
    matching::*,
    substitution::Substitution,
    term::{CollectionSymbols, MapDefinition, Name, Sort, Term, TermKind, Variable},
};

fn variable(name: &str, sort: Sort) -> Variable {
    Variable::new(name, sort)
}

fn var(name: &str, sort: Sort) -> Term {
    Term::variable(variable(name, sort))
}

fn domain_value(sort: Sort, value: &str) -> Term {
    Term::raw_domain_value(sort, value)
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
        map_kind: crate::term::CollectionSortKind::Library,
    })
}

/// Collections over elements, keys and values hooked `STRING.String`: the tests read literals of
/// different texts as different values, which a hookless sort's literals are only under a
/// reading of kk:t440-hookless-token-dv.
fn collection_definition() -> BackendDefinition {
    let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortElement{} [hook{}("STRING.String"), hasDomainValues{}()]
                hooked-sort SortKey{} [hook{}("STRING.String"), hasDomainValues{}()]
                hooked-sort SortValue{} [hook{}("STRING.String"), hasDomainValues{}()]
                hooked-sort SortList{}
                    [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
                hooked-sort SortSet{}
                    [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                hooked-sort SortSetMap{}
                    [hook{}("MAP.Map"), unit{}(setMapUnit{}()), element{}(setMapItem{}()), concat{}(setMapConcat{}())]
                hooked-symbol listUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
                hooked-symbol listItem{}(SortElement{}) : SortList{} [function{}(), total{}(), hook{}("LIST.element")]
                hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{} [function{}(), hook{}("LIST.concat"), assoc{}()]
                symbol opaqueList{}(SortElement{}) : SortList{} [function{}(), total{}()]
                hooked-symbol setUnit{}() : SortSet{} [function{}(), total{}(), hook{}("SET.unit")]
                hooked-symbol setItem{}(SortElement{}) : SortSet{} [function{}(), total{}(), hook{}("SET.element")]
                hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{} [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
                hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKey{}, SortValue{}) : SortMap{} [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{} [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                hooked-symbol setMapUnit{}() : SortSetMap{} [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol setMapItem{}(SortKey{}, SortSet{}) : SortSetMap{} [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol setMapConcat{}(SortSetMap{}, SortSetMap{}) : SortSetMap{} [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                symbol nested{}(SortSet{}) : SortValue{}
                    [function{}(), total{}(), injective{}(), no-evaluators{}()]
                symbol opaqueMap{}(SortElement{}) : SortMap{} [function{}(), total{}()]
                symbol opaqueSet{}(SortElement{}) : SortSet{} [function{}(), total{}()]
            endmodule []"#,
        )
        .expect("collection definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("collection definition should internalize")
}

fn internal_term(definition: &BackendDefinition, source: &str) -> Term {
    definition
        .internalize_term(&parse_pattern(source).expect("term should parse"), &[])
        .expect("term should internalize")
}

fn solve_with_test_frames(
    definition: &BackendDefinition,
    pairs: &[(Term, Term)],
) -> Option<Vec<CollectionSolution>> {
    let mut counter = 0;
    let mut fresh_frame = |sort: &Sort| {
        let variable = Variable::new(format!("Ex#Frame!{counter}"), *sort);
        counter += 1;
        variable
    };
    let mut narrowing = Narrowing {
        fresh_frame: &mut fresh_frame,
    };
    solve_collection_pairs_in_definition(
        MatchMode::Rewrite,
        definition,
        Substitution::new(),
        pairs,
        Some(&mut narrowing),
    )
}

/// [`solve_with_test_frames`] in a default-mode scope, which takes the reading `hook-carries` of
/// hook-at-declared-sort, asserting that it took that reading and no other. `collection_definition`'s
/// Set sort declares its element at `SortElement`, not `KItem`, so it is no library Set: a
/// solution that pairs set elements with a frame, cancels common parts, or claims to be every
/// solution reads each side's elements as distinct, none of them in its rest, which is that
/// reading (`matching::elements_read_distinct`); under `dedup` a frame may hold an element again.
/// The contrast is asserted too: taking no reading, the solver claims no solution set.
fn solve_taking_hook_carries(
    definition: &BackendDefinition,
    pairs: &[(Term, Term)],
) -> Option<Vec<CollectionSolution>> {
    assert_eq!(solve_with_test_frames(definition, pairs), None);
    taking_hook_carries(|| solve_with_test_frames(definition, pairs))
}

/// `work` in a default-mode scope, asserting that it took the reading `hook-carries` of
/// hook-at-declared-sort and no other ([`solve_taking_hook_carries`] says why).
fn taking_hook_carries<T>(work: impl FnOnce() -> T) -> T {
    let scope = crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
    let result = work();
    assert_eq!(
        scope.readings(),
        [crate::open_point::ParameterReading::of(
            crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT,
            crate::open_point::HOOK_CARRIES,
        )]
    );
    result
}

/// `p` and `q` carry kompile's written no-confusion sentences (F2 apart, F3 each injective), so
/// pairing their elements reads no `constructor{}()` meaning (kk:t396), only `hook-carries`.
#[test]
fn a_collection_solution_states_an_element_equation_under_a_later_element_binding() {
    let syntax = parse_definition(
        r#"[]
        module MAIN
            sort SortElement{} [hasDomainValues{}()]
            sort SortWrapped{} []
            hooked-sort SortSet{}
                [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
            hooked-symbol setUnit{}() : SortSet{} [function{}(), total{}(), hook{}("SET.unit")]
            hooked-symbol setItem{}(SortWrapped{}) : SortSet{} [function{}(), total{}(), hook{}("SET.element")]
            hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{} [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
            symbol p{}(SortElement{}) : SortWrapped{} [constructor{}(), injective{}()]
            symbol q{}(SortElement{}) : SortWrapped{} [constructor{}(), injective{}()]
            symbol g{}(SortElement{}) : SortElement{} [function{}()]
            axiom{R} \not{SortWrapped{}}(\and{SortWrapped{}}(p{}(X0:SortElement{}), q{}(Y0:SortElement{}))) [constructor{}()]
            axiom{R} \implies{SortWrapped{}}(\and{SortWrapped{}}(p{}(X0:SortElement{}), p{}(Y0:SortElement{})), p{}(\and{SortElement{}}(X0:SortElement{}, Y0:SortElement{}))) [constructor{}()]
            axiom{R} \implies{SortWrapped{}}(\and{SortWrapped{}}(q{}(X0:SortElement{}), q{}(Y0:SortElement{})), q{}(\and{SortElement{}}(X0:SortElement{}, Y0:SortElement{}))) [constructor{}()]
        endmodule []"#,
    )
    .expect("collection definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN")
        .expect("collection definition should internalize");
    let pattern = internal_term(
        &definition,
        "setConcat{}(setItem{}(p{}(g{}(X:SortElement{}))), setItem{}(q{}(X:SortElement{})))",
    );
    let subject = internal_term(
        &definition,
        r#"setConcat{}(setItem{}(p{}(\dv{SortElement{}}("e1"))), setItem{}(q{}(\dv{SortElement{}}("e2"))))"#,
    );
    let TermKind::Set { elements, .. } = pattern.kind() else {
        panic!("the pattern should internalize as a set");
    };
    assert_eq!(
        elements.first().expect("one element"),
        &internal_term(&definition, "p{}(g{}(X:SortElement{}))"),
        "the kept element equation must precede the binding of X",
    );

    let solutions = solve_taking_hook_carries(&definition, &[(pattern, subject)])
        .expect("both constructor elements should solve with narrowing");
    let [solution] = solutions.as_slice() else {
        panic!("distinct constructor heads should give exactly one solution");
    };
    assert_eq!(
        solution.matched.conditions(),
        vec![crate::rule::Predicate::Equals(
            internal_term(&definition, r#"g{}(\dv{SortElement{}}("e2"))"#),
            internal_term(&definition, r#"\dv{SortElement{}}("e1")"#),
        )],
    );
}

#[test]
fn symmetrically_unifies_a_closed_list_with_an_open_list() {
    let definition = collection_definition();
    let first = r#"\dv{SortElement{}}("first")"#;
    let second = r#"\dv{SortElement{}}("second")"#;
    let closed = internal_term(
        &definition,
        &format!("listConcat{{}}(listItem{{}}({first}), listItem{{}}({second}))"),
    );
    let open = internal_term(
        &definition,
        "listConcat{}(listItem{}(ELEMENT:SortElement{}), REST:SortList{})",
    );
    let expected_rest = internal_term(&definition, &format!("listItem{{}}({second})"));

    assert_eq!(
        solve_with_test_frames(&definition, &[(closed, open)]),
        Some(vec![CollectionSolution {
            matched: MatchSolution::new(Substitution::from([
                (
                    Variable::new("ELEMENT", Sort::simple("SortElement")),
                    internal_term(&definition, first),
                ),
                (
                    Variable::new("REST", Sort::simple("SortList")),
                    expected_rest,
                ),
            ])),
            fresh: BTreeSet::new(),
            bindings: Bindings::Forced,
            instance: None,
            overloaded: None,
        }])
    );
}

#[test]
fn symmetrically_enumerates_set_selections_from_a_closed_set() {
    let definition = collection_definition();
    let first = r#"\dv{SortElement{}}("first")"#;
    let second = r#"\dv{SortElement{}}("second")"#;
    let closed = internal_term(
        &definition,
        &format!("setConcat{{}}(setItem{{}}({first}), setItem{{}}({second}))"),
    );
    let open = internal_term(
        &definition,
        "setConcat{}(setItem{}(ELEMENT:SortElement{}), REST:SortSet{})",
    );
    let element = Variable::new("ELEMENT", Sort::simple("SortElement"));
    let rest = Variable::new("REST", Sort::simple("SortSet"));
    let mut expected = vec![
        CollectionSolution {
            matched: MatchSolution::new(Substitution::from([
                (element.clone(), internal_term(&definition, first)),
                (
                    rest.clone(),
                    internal_term(&definition, &format!("setItem{{}}({second})")),
                ),
            ])),
            fresh: BTreeSet::new(),
            bindings: Bindings::Forced,
            instance: None,
            overloaded: None,
        },
        CollectionSolution {
            matched: MatchSolution::new(Substitution::from([
                (element, internal_term(&definition, second)),
                (
                    rest,
                    internal_term(&definition, &format!("setItem{{}}({first})")),
                ),
            ])),
            fresh: BTreeSet::new(),
            bindings: Bindings::Forced,
            instance: None,
            overloaded: None,
        },
    ];
    expected.sort();

    assert_eq!(
        solve_taking_hook_carries(&definition, &[(closed, open)]),
        Some(expected)
    );
}

#[test]
fn symmetrically_enumerates_map_selections_from_a_closed_map() {
    let definition = collection_definition();
    let first_key = r#"\dv{SortKey{}}("first")"#;
    let first_value = r#"\dv{SortValue{}}("first-value")"#;
    let second_key = r#"\dv{SortKey{}}("second")"#;
    let second_value = r#"\dv{SortValue{}}("second-value")"#;
    let closed = internal_term(
        &definition,
        &format!(
            "mapConcat{{}}(mapItem{{}}({first_key}, {first_value}), mapItem{{}}({second_key}, {second_value}))"
        ),
    );
    let open = internal_term(
        &definition,
        "mapConcat{}(mapItem{}(KEY:SortKey{}, VALUE:SortValue{}), REST:SortMap{})",
    );
    let key = Variable::new("KEY", Sort::simple("SortKey"));
    let value = Variable::new("VALUE", Sort::simple("SortValue"));
    let rest = Variable::new("REST", Sort::simple("SortMap"));
    let mut expected = vec![
        CollectionSolution {
            matched: MatchSolution::new(Substitution::from([
                (key.clone(), internal_term(&definition, first_key)),
                (value.clone(), internal_term(&definition, first_value)),
                (
                    rest.clone(),
                    internal_term(
                        &definition,
                        &format!("mapItem{{}}({second_key}, {second_value})"),
                    ),
                ),
            ])),
            fresh: BTreeSet::new(),
            bindings: Bindings::Forced,
            instance: None,
            overloaded: None,
        },
        CollectionSolution {
            matched: MatchSolution::new(Substitution::from([
                (key, internal_term(&definition, second_key)),
                (value, internal_term(&definition, second_value)),
                (
                    rest,
                    internal_term(
                        &definition,
                        &format!("mapItem{{}}({first_key}, {first_value})"),
                    ),
                ),
            ])),
            fresh: BTreeSet::new(),
            bindings: Bindings::Forced,
            instance: None,
            overloaded: None,
        },
    ];
    expected.sort();

    assert_eq!(
        solve_with_test_frames(&definition, &[(closed, open)]),
        Some(expected)
    );
}

/// `nested` is declared `function`, `total` and `injective`. The map entry's key is bound, and
/// the value pair `nested(ELEMENT REST) = nested(...)` is kept as the one condition of the one
/// solution, not descended into: krust reads nothing from `injective` at a function without
/// `anywhere`, which kk:t493 does not reach, so never that equal applications have equal
/// arguments. Before that ruling the
/// pair was decomposed and the two-element subject gave two solutions.
#[test]
fn a_nested_collection_under_a_declared_injective_function_is_kept_as_a_condition() {
    let definition = collection_definition();
    let first = r#"\dv{SortElement{}}("first")"#;
    let second = r#"\dv{SortElement{}}("second")"#;
    let key = r#"\dv{SortKey{}}("key")"#;
    let pattern = internal_term(
        &definition,
        "mapItem{}(KEY:SortKey{}, nested{}(setConcat{}(setItem{}(ELEMENT:SortElement{}), REST:SortSet{})))",
    );
    let two = internal_term(
        &definition,
        &format!(
            "mapItem{{}}({key}, nested{{}}(setConcat{{}}(setItem{{}}({first}), setItem{{}}({second}))))"
        ),
    );
    let one = internal_term(
        &definition,
        &format!("mapItem{{}}({key}, nested{{}}(setItem{{}}({first})))"),
    );

    // The nested Set pair is kept as a condition and not solved, so no reading of
    // hook-at-declared-sort is taken: the solution holds with no scope.
    for subject in [two, one] {
        let solutions = solve_with_test_frames(&definition, &[(pattern.clone(), subject)])
            .expect("the map pair should be handled by the collection solver");
        assert_eq!(solutions.len(), 1, "{solutions:#?}");
        let matched = &solutions[0].matched;
        assert_eq!(
            matched.substitution().keys().cloned().collect::<Vec<_>>(),
            vec![variable("KEY", Sort::simple("SortKey"))],
            "{solutions:#?}"
        );
        assert_eq!(matched.conditions().len(), 1, "{solutions:#?}");
    }
}

/// A pattern binding with a variable key, `KEY |-> VALUE REST`, against a closed `n`-entry map
/// has one candidate per subject entry, and each candidate's frame, the binding of `REST`, is the
/// subject's tree without that entry: a removal, which summarizes only the entries of the nodes
/// it rebuilds on one path (at most `2B` of them, in a leaf and the sibling it may be merged
/// with), not the `n - 1` entries of a frame built anew.
#[test]
fn each_candidate_frame_of_a_symbolic_key_is_one_removal_from_the_subject() {
    const ENTRIES: usize = 1024;
    let definition = collection_definition();
    let one = internal_term(
        &definition,
        r#"mapItem{}(\dv{SortKey{}}("0"), \dv{SortValue{}}("0"))"#,
    );
    let TermKind::Map {
        definition: map, ..
    } = one.kind()
    else {
        panic!("a map item should internalize as a map");
    };
    let key =
        |index: usize| internal_term(&definition, &format!(r#"\dv{{SortKey{{}}}}("{index:05}")"#));
    let value =
        |index: usize| internal_term(&definition, &format!(r#"\dv{{SortValue{{}}}}("{index}")"#));
    let subject = Term::map(
        map.clone(),
        (0..ENTRIES)
            .map(|index| (key(index), value(index)))
            .collect(),
        None,
    );
    let pattern = internal_term(
        &definition,
        "mapConcat{}(mapItem{}(KEY:SortKey{}, VALUE:SortValue{}), REST:SortMap{})",
    );
    let mut solutions = None;
    let summarized = crate::term::items::entry_summaries_during(|| {
        solutions = solve_with_test_frames(&definition, &[(pattern, subject.clone())]);
    });
    let solutions = solutions.expect("a closed subject map is decided");
    assert_eq!(solutions.len(), ENTRIES);
    let bound = ENTRIES * 2 * crate::term::chunked::DEFAULT_BRANCHING;
    assert!(
        summarized <= bound,
        "{summarized} entry summaries for {ENTRIES} candidates, bound {bound}"
    );
    let TermKind::Map {
        entries: subject_entries,
        ..
    } = subject.kind()
    else {
        unreachable!()
    };
    let rest = Variable::new("REST", Sort::simple("SortMap"));
    let key_variable = Variable::new("KEY", Sort::simple("SortKey"));
    for solution in &solutions {
        let substitution = solution.matched.substitution();
        let bound_key = substitution.get(&key_variable).expect("KEY is bound");
        let index = subject_entries
            .search(bound_key)
            .expect("KEY is bound to a subject key");
        let expected = Term::map_of_items(map.clone(), subject_entries.remove_at(index).0, None);
        assert_eq!(
            substitution.get(&rest),
            Some(&expected),
            "KEY = {bound_key:?}"
        );
    }
}

#[test]
fn deferred_collection_pairs_are_solved_to_a_fixed_point() {
    let definition = collection_definition();
    let first = r#"\dv{SortElement{}}("first")"#;
    let second = r#"\dv{SortElement{}}("second")"#;
    let key = r#"\dv{SortKey{}}("key")"#;
    let concrete = internal_term(
        &definition,
        &format!("setConcat{{}}(setItem{{}}({first}), setItem{{}}({second}))"),
    );
    let rest = internal_term(&definition, "REST:SortSet{}");
    let binder_pattern = internal_term(
        &definition,
        &format!("setMapItem{{}}({key}, REST:SortSet{{}})"),
    );
    let binder_subject = internal_term(
        &definition,
        &format!(
            "setMapItem{{}}({key}, setConcat{{}}(setItem{{}}({first}), setItem{{}}({second})))"
        ),
    );
    let deferred = (rest, concrete);
    let binder = (binder_pattern, binder_subject);

    let forward = solve_with_test_frames(&definition, &[deferred.clone(), binder.clone()])
        .expect("the later Map pair should bind the earlier collection variable");
    let reverse = solve_with_test_frames(&definition, &[binder, deferred])
        .expect("mirroring the deferred pair order should stay decidable");
    assert_eq!(forward, reverse);
    assert_eq!(forward.len(), 1, "{forward:#?}");
}

#[test]
fn cancels_common_opaque_set_chunks_before_solving_the_residual_frame() {
    let definition = collection_definition();
    let left = internal_term(
        &definition,
        "setConcat{}(setItem{}(X:SortElement{}), setConcat{}(U:SortSet{}, setConcat{}(V:SortSet{}, V:SortSet{})))",
    );
    let right = internal_term(
        &definition,
        "setConcat{}(setItem{}(Y:SortElement{}), setConcat{}(U:SortSet{}, setConcat{}(V:SortSet{}, setConcat{}(T:SortSet{}, U:SortSet{}))))",
    );

    assert_eq!(
        solve_taking_hook_carries(&definition, &[(left, right)]),
        Some(vec![CollectionSolution {
            matched: MatchSolution::new(Substitution::from([
                (
                    Variable::new("T", Sort::simple("SortSet")),
                    internal_term(&definition, "setUnit{}()"),
                ),
                (
                    Variable::new("X", Sort::simple("SortElement")),
                    internal_term(&definition, "Y:SortElement{}"),
                ),
            ])),
            fresh: BTreeSet::new(),
            bindings: Bindings::Forced,
            instance: None,
            overloaded: None,
        }])
    );
}

#[test]
fn cancels_common_opaque_map_chunks_before_solving_the_residual_frame() {
    let definition = collection_definition();
    let left = internal_term(
        &definition,
        "mapConcat{}(mapItem{}(K1:SortKey{}, V1:SortValue{}), mapConcat{}(U:SortMap{}, mapConcat{}(V:SortMap{}, V:SortMap{})))",
    );
    let right = internal_term(
        &definition,
        "mapConcat{}(mapItem{}(K2:SortKey{}, V2:SortValue{}), mapConcat{}(U:SortMap{}, mapConcat{}(V:SortMap{}, mapConcat{}(T:SortMap{}, U:SortMap{}))))",
    );

    assert_eq!(
        solve_with_test_frames(&definition, &[(left, right)]),
        Some(vec![CollectionSolution {
            matched: MatchSolution::new(Substitution::from([
                (
                    Variable::new("K1", Sort::simple("SortKey")),
                    internal_term(&definition, "K2:SortKey{}"),
                ),
                (
                    Variable::new("T", Sort::simple("SortMap")),
                    internal_term(&definition, "mapUnit{}()"),
                ),
                (
                    Variable::new("V1", Sort::simple("SortValue")),
                    internal_term(&definition, "V2:SortValue{}"),
                ),
            ])),
            fresh: BTreeSet::new(),
            bindings: Bindings::Forced,
            instance: None,
            overloaded: None,
        }])
    );
}

#[test]
fn carries_an_open_map_subject_frame_through_every_selection() {
    let definition = collection_definition();
    let first_key = r#"\dv{SortKey{}}("first")"#;
    let first_value = r#"\dv{SortValue{}}("first-value")"#;
    let second_key = r#"\dv{SortKey{}}("second")"#;
    let second_value = r#"\dv{SortValue{}}("second-value")"#;
    let pattern = internal_term(
        &definition,
        "mapConcat{}(mapItem{}(KEY:SortKey{}, VALUE:SortValue{}), REST:SortMap{})",
    );
    let subject = internal_term(
        &definition,
        &format!(
            "mapConcat{{}}(mapConcat{{}}(mapItem{{}}({first_key}, {first_value}), mapItem{{}}({second_key}, {second_value})), SUBJECTREST:SortMap{{}})"
        ),
    );

    let solutions = solve_with_test_frames(&definition, &[(pattern, subject)])
        .expect("the open Map selection should be decidable");
    assert_eq!(solutions.len(), 3);
    let subject_rest = Variable::new("SUBJECTREST", Sort::simple("SortMap"));
    let key = Variable::new("KEY", Sort::simple("SortKey"));
    let rest = Variable::new("REST", Sort::simple("SortMap"));
    let explicit = solutions
        .iter()
        .filter(|solution| solution.fresh.is_empty())
        .collect::<Vec<_>>();
    assert_eq!(explicit.len(), 2);
    assert_eq!(
        explicit
            .iter()
            .map(|solution| solution.matched.substitution()[&key].clone())
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([
            internal_term(&definition, first_key),
            internal_term(&definition, second_key),
        ])
    );
    assert!(explicit.iter().all(|solution| {
        solution.matched.substitution()[&rest]
            .attributes()
            .variables
            .contains(&subject_rest)
    }));
    assert!(solutions.iter().any(|solution| !solution.fresh.is_empty()));
}

#[test]
fn solves_the_frame_branch_for_a_symbolic_map_key() {
    let definition = collection_definition();
    let pattern = internal_term(
        &definition,
        "mapConcat{}(mapItem{}(KEY:SortKey{}, VALUE:SortValue{}), REST:SortMap{})",
    );
    let TermKind::Map {
        definition: map_definition,
        ..
    } = pattern.kind()
    else {
        unreachable!()
    };
    let map_definition = map_definition.clone();
    let subject = internal_term(
        &definition,
        r#"mapConcat{}(mapItem{}(\dv{SortKey{}}("first"), \dv{SortValue{}}("first-value")), mapConcat{}(mapItem{}(\dv{SortKey{}}("second"), \dv{SortValue{}}("second-value")), SUBJECTREST:SortMap{}))"#,
    );
    let fresh = Variable::new("Ex#Frame!0", Sort::simple("SortMap"));

    let solutions = solve_with_test_frames(&definition, &[(pattern, subject)])
        .expect("the supported map shape should be decidable");

    assert_eq!(solutions.len(), 3);
    let frame_solution = solutions
        .iter()
        .find(|solution| !solution.fresh.is_empty())
        .expect("one solution should assign the symbolic entry to the subject frame");
    assert_eq!(frame_solution.fresh, BTreeSet::from([fresh.clone()]));
    assert!(frame_solution.matched.conditions().is_empty());
    assert_eq!(
        frame_solution.matched.substitution().clone(),
        Substitution::from([
            (
                Variable::new("REST", Sort::simple("SortMap")),
                Term::map(
                    map_definition.clone(),
                    vec![
                        (
                            internal_term(&definition, r#"\dv{SortKey{}}("first")"#,),
                            internal_term(&definition, r#"\dv{SortValue{}}("first-value")"#,),
                        ),
                        (
                            internal_term(&definition, r#"\dv{SortKey{}}("second")"#,),
                            internal_term(&definition, r#"\dv{SortValue{}}("second-value")"#,),
                        ),
                    ],
                    Some(Term::variable(fresh.clone())),
                ),
            ),
            (
                Variable::new("SUBJECTREST", Sort::simple("SortMap")),
                Term::map(
                    map_definition,
                    vec![(
                        internal_term(&definition, "KEY:SortKey{}"),
                        internal_term(&definition, "VALUE:SortValue{}"),
                    )],
                    Some(Term::variable(fresh)),
                ),
            ),
        ])
    );
}

#[test]
fn solves_the_frame_branch_for_a_symbolic_set_element() {
    let definition = collection_definition();
    let pattern = internal_term(
        &definition,
        "setConcat{}(setItem{}(ELEMENT:SortElement{}), REST:SortSet{})",
    );
    let TermKind::Set {
        definition: set_definition,
        ..
    } = pattern.kind()
    else {
        unreachable!()
    };
    let set_definition = set_definition.clone();
    let subject = internal_term(
        &definition,
        r#"setConcat{}(setItem{}(\dv{SortElement{}}("first")), setConcat{}(setItem{}(\dv{SortElement{}}("second")), SUBJECTREST:SortSet{}))"#,
    );
    let fresh = Variable::new("Ex#Frame!0", Sort::simple("SortSet"));

    let solutions = solve_taking_hook_carries(&definition, &[(pattern, subject)])
        .expect("the supported set shape should be decidable");

    assert_eq!(solutions.len(), 3);
    let frame_solution = solutions
        .iter()
        .find(|solution| !solution.fresh.is_empty())
        .expect("one solution should assign the symbolic element to the subject frame");
    assert_eq!(frame_solution.fresh, BTreeSet::from([fresh.clone()]));
    assert!(frame_solution.matched.conditions().is_empty());
    assert_eq!(
        frame_solution.matched.substitution().clone(),
        Substitution::from([
            (
                Variable::new("REST", Sort::simple("SortSet")),
                Term::set(
                    set_definition.clone(),
                    vec![
                        internal_term(&definition, r#"\dv{SortElement{}}("first")"#,),
                        internal_term(&definition, r#"\dv{SortElement{}}("second")"#,),
                    ],
                    Some(Term::variable(fresh.clone())),
                ),
            ),
            (
                Variable::new("SUBJECTREST", Sort::simple("SortSet")),
                Term::set(
                    set_definition,
                    vec![internal_term(&definition, "ELEMENT:SortElement{}")],
                    Some(Term::variable(fresh)),
                ),
            ),
        ])
    );
}

#[test]
fn reports_indeterminate_for_an_opaque_function_frame() {
    let definition = collection_definition();
    let pattern = internal_term(
        &definition,
        "mapConcat{}(mapItem{}(KEY:SortKey{}, VALUE:SortValue{}), REST:SortMap{})",
    );
    let subject = internal_term(
        &definition,
        r#"mapConcat{}(mapItem{}(\dv{SortKey{}}("first"), \dv{SortValue{}}("first-value")), opaqueMap{}(Y:SortElement{}))"#,
    );

    assert!(
        solve_collection_pairs_in_definition(
            MatchMode::Rewrite,
            &definition,
            Substitution::new(),
            &[(pattern.clone(), subject.clone())],
            None,
        )
        .is_none()
    );
    assert!(solve_with_test_frames(&definition, &[(pattern, subject)]).is_none());
}

#[test]
fn narrows_a_symbolic_subject_key_against_a_concrete_pattern_key_with_a_frame() {
    let definition = collection_definition();
    let pattern = internal_term(
        &definition,
        r#"mapConcat{}(mapItem{}(\dv{SortKey{}}("wanted"), VALUE:SortValue{}), REST:SortMap{})"#,
    );
    let subject = internal_term(
        &definition,
        r#"mapConcat{}(mapItem{}(SUBJECTKEY:SortKey{}, \dv{SortValue{}}("selected")), SUBJECTREST:SortMap{})"#,
    );

    assert!(
        solve_collection_pairs_in_definition(
            MatchMode::Rewrite,
            &definition,
            Substitution::new(),
            &[(pattern.clone(), subject.clone())],
            None,
        )
        .is_none()
    );
    let solutions = solve_with_test_frames(&definition, &[(pattern, subject)])
        .expect("a variable subject key and frame are both narrowable");
    assert_eq!(solutions.len(), 2);
    let explicit_solution = solutions
        .iter()
        .find(|solution| {
            solution
                .matched
                .substitution()
                .contains_key(&Variable::new("SUBJECTKEY", Sort::simple("SortKey")))
        })
        .expect("one branch should select the explicit symbolic subject key");
    assert_eq!(
        explicit_solution
            .matched
            .substitution()
            .get(&Variable::new("SUBJECTKEY", Sort::simple("SortKey"))),
        Some(&internal_term(&definition, r#"\dv{SortKey{}}("wanted")"#,))
    );
    assert!(solutions.iter().any(|solution| !solution.fresh.is_empty()));
}

#[test]
fn keeps_evaluate_mode_one_directional() {
    let definition = collection_definition();
    let pattern = internal_term(
        &definition,
        "mapConcat{}(mapItem{}(KEY:SortKey{}, VALUE:SortValue{}), REST:SortMap{})",
    );
    let subject = internal_term(
        &definition,
        r#"mapConcat{}(mapItem{}(\dv{SortKey{}}("first"), \dv{SortValue{}}("first-value")), SUBJECTREST:SortMap{})"#,
    );

    // The pattern entry may lie in the subject's frame, which evaluation does not narrow: the
    // match stays undecided, and the one decided solution takes the explicit entry and leaves
    // the frame unbound.
    let CollectionMatches::Undecided(solutions) = match_collection_remainders_all_in_definition(
        MatchMode::Evaluate,
        &definition,
        Substitution::new(),
        &[(pattern, subject)],
        DecidedSolutions::Keep,
    ) else {
        panic!("a pattern entry may lie in the subject frame");
    };
    let [(substitution, _)] = solutions.as_slice() else {
        panic!("one decided solution: {solutions:?}");
    };
    assert_eq!(
        substitution.get(&Variable::new("KEY", Sort::simple("SortKey"))),
        Some(&internal_term(&definition, r#"\dv{SortKey{}}("first")"#))
    );
    assert_eq!(
        substitution.get(&Variable::new("REST", Sort::simple("SortMap"))),
        Some(&internal_term(&definition, "SUBJECTREST:SortMap{}"))
    );
    assert!(!substitution.contains_key(&Variable::new("SUBJECTREST", Sort::simple("SortMap"))));
}

#[test]
fn solves_a_closed_map_pattern_into_a_variable_frame() {
    let definition = collection_definition();
    let first_key = r#"\dv{SortKey{}}("first")"#;
    let first_value = r#"\dv{SortValue{}}("first-value")"#;
    let second_key = r#"\dv{SortKey{}}("second")"#;
    let second_value = r#"\dv{SortValue{}}("second-value")"#;
    let closed_entry = internal_term(
        &definition,
        &format!("mapItem{{}}({first_key}, {first_value})"),
    );
    let matching_open = internal_term(
        &definition,
        &format!("mapConcat{{}}(mapItem{{}}({first_key}, {first_value}), FRAME:SortMap{{}})"),
    );
    assert_eq!(
        solve_with_test_frames(&definition, &[(closed_entry.clone(), matching_open)]),
        Some(vec![CollectionSolution {
            matched: MatchSolution::new(Substitution::from([(
                Variable::new("FRAME", Sort::simple("SortMap")),
                internal_term(&definition, "mapUnit{}()"),
            )])),
            fresh: BTreeSet::new(),
            bindings: Bindings::Forced,
            instance: None,
            overloaded: None,
        }])
    );

    let symbolic_entry = internal_term(&definition, "mapItem{}(KEY:SortKey{}, VALUE:SortValue{})");
    let bare_frame = internal_term(&definition, "FRAME:SortMap{}");
    assert_eq!(
        solve_with_test_frames(&definition, &[(symbolic_entry.clone(), bare_frame)]),
        Some(vec![CollectionSolution {
            matched: MatchSolution::new(Substitution::from([(
                Variable::new("FRAME", Sort::simple("SortMap")),
                symbolic_entry,
            )])),
            fresh: BTreeSet::new(),
            bindings: Bindings::Forced,
            instance: None,
            overloaded: None,
        }])
    );

    let extra_open = internal_term(
        &definition,
        &format!(
            "mapConcat{{}}(mapConcat{{}}(mapItem{{}}({first_key}, {first_value}), mapItem{{}}({second_key}, {second_value})), FRAME:SortMap{{}})"
        ),
    );
    assert_eq!(
        solve_with_test_frames(&definition, &[(closed_entry, extra_open)]),
        Some(Vec::new())
    );
}

#[test]
fn solves_a_closed_list_pattern_into_a_variable_frame() {
    let definition = collection_definition();
    let first = r#"\dv{SortElement{}}("first")"#;
    let second = r#"\dv{SortElement{}}("second")"#;
    let third = r#"\dv{SortElement{}}("third")"#;
    let closed_one = internal_term(&definition, &format!("listItem{{}}({first})"));
    let open_one = internal_term(
        &definition,
        &format!("listConcat{{}}(listItem{{}}({first}), FRAME:SortList{{}})"),
    );
    assert_eq!(
        solve_with_test_frames(&definition, &[(closed_one.clone(), open_one)]),
        Some(vec![CollectionSolution {
            matched: MatchSolution::new(Substitution::from([(
                Variable::new("FRAME", Sort::simple("SortList")),
                internal_term(&definition, "listUnit{}()"),
            )])),
            fresh: BTreeSet::new(),
            bindings: Bindings::Forced,
            instance: None,
            overloaded: None,
        }])
    );

    let closed_three = internal_term(
        &definition,
        &format!(
            "listConcat{{}}(listItem{{}}({first}), listConcat{{}}(listItem{{}}({second}), listItem{{}}({third})))"
        ),
    );
    let open_ends = internal_term(
        &definition,
        &format!(
            "listConcat{{}}(listItem{{}}({first}), listConcat{{}}(FRAME:SortList{{}}, listItem{{}}({third})))"
        ),
    );
    assert_eq!(
        solve_with_test_frames(&definition, &[(closed_three, open_ends)]),
        Some(vec![CollectionSolution {
            matched: MatchSolution::new(Substitution::from([(
                Variable::new("FRAME", Sort::simple("SortList")),
                internal_term(&definition, &format!("listItem{{}}({second})")),
            )])),
            fresh: BTreeSet::new(),
            bindings: Bindings::Forced,
            instance: None,
            overloaded: None,
        }])
    );

    let longer_open = internal_term(
        &definition,
        &format!(
            "listConcat{{}}(listItem{{}}({first}), listConcat{{}}(listItem{{}}({second}), FRAME:SortList{{}}))"
        ),
    );
    assert_eq!(
        solve_with_test_frames(&definition, &[(closed_one.clone(), longer_open)]),
        Some(Vec::new())
    );

    let opaque = internal_term(
        &definition,
        &format!("listConcat{{}}(listItem{{}}({first}), opaqueList{{}}(Y:SortElement{{}}))"),
    );
    assert!(solve_with_test_frames(&definition, &[(closed_one, opaque)]).is_none());
}

#[test]
fn solves_one_sided_residuals_between_variable_list_frames() {
    let definition = collection_definition();
    let first = r#"\dv{SortElement{}}("first")"#;
    let second = r#"\dv{SortElement{}}("second")"#;
    let third = r#"\dv{SortElement{}}("third")"#;
    let fourth = r#"\dv{SortElement{}}("fourth")"#;
    let longer_pattern = internal_term(
        &definition,
        &format!(
            "listConcat{{}}(listItem{{}}({first}), listConcat{{}}(listItem{{}}({second}), PATTERN:SortList{{}}))"
        ),
    );
    let shorter_subject = internal_term(
        &definition,
        &format!("listConcat{{}}(listItem{{}}({first}), SUBJECT:SortList{{}})"),
    );

    assert_eq!(
        solve_with_test_frames(&definition, &[(longer_pattern, shorter_subject)]),
        Some(vec![CollectionSolution {
            matched: MatchSolution::new(Substitution::from([(
                Variable::new("SUBJECT", Sort::simple("SortList")),
                internal_term(
                    &definition,
                    &format!("listConcat{{}}(listItem{{}}({second}), PATTERN:SortList{{}})"),
                ),
            )])),
            fresh: BTreeSet::new(),
            bindings: Bindings::Forced,
            instance: None,
            overloaded: None,
        }])
    );

    let opposing_pattern = internal_term(
        &definition,
        &format!(
            "listConcat{{}}(listItem{{}}({first}), listConcat{{}}(listItem{{}}({second}), listConcat{{}}(PATTERN:SortList{{}}, listItem{{}}({fourth}))))"
        ),
    );
    let opposing_subject = internal_term(
        &definition,
        &format!(
            "listConcat{{}}(listItem{{}}({first}), listConcat{{}}(SUBJECT:SortList{{}}, listConcat{{}}(listItem{{}}({third}), listItem{{}}({fourth}))))"
        ),
    );
    assert!(solve_with_test_frames(&definition, &[(opposing_pattern, opposing_subject)]).is_none());
}

#[test]
fn expands_closed_destination_maps_against_open_current_maps() {
    let definition = map_definition();
    let key = var("KEY", Sort::simple("MapKey"));
    let value = var("VALUE", Sort::simple("MapValue"));
    let rest = var("REST", Sort::simple("MapSort"));
    let first_key = domain_value(Sort::simple("MapKey"), "first");
    let first_value = domain_value(Sort::simple("MapValue"), "first-value");
    let second_key = domain_value(Sort::simple("MapKey"), "second");
    let second_value = domain_value(Sort::simple("MapValue"), "second-value");
    let destination = Term::map(
        definition.clone(),
        vec![
            (first_key.clone(), first_value.clone()),
            (second_key.clone(), second_value.clone()),
        ],
        None,
    );
    let current = Term::map(
        definition.clone(),
        vec![(key.clone(), value.clone())],
        Some(rest.clone()),
    );
    let first_remainder = Term::map(
        definition.clone(),
        vec![(second_key.clone(), second_value.clone())],
        None,
    );
    let second_remainder = Term::map(
        definition,
        vec![(first_key.clone(), first_value.clone())],
        None,
    );
    let mut expected = vec![
        vec![
            (key.clone(), first_key),
            (value.clone(), first_value),
            (rest.clone(), first_remainder),
        ],
        vec![
            (key, second_key),
            (value, second_value),
            (rest, second_remainder),
        ],
    ];
    expected.sort();

    assert_eq!(
        expand_implication_remainders(
            &collection_definition(),
            &Substitution::new(),
            &[(destination, current)],
        ),
        Some(expected),
    );
}

/// The list of `collection_definition` concatenating `parts` in order (each a KORE list term, a
/// `listItem` or a list variable), `.List` for none.
fn concat_list(definition: &BackendDefinition, parts: &[&str]) -> Term {
    let source = parts
        .iter()
        .rev()
        .fold(None, |right: Option<String>, part| {
            Some(match right {
                None => (*part).to_owned(),
                Some(right) => format!("listConcat{{}}({part}, {right})"),
            })
        })
        .unwrap_or_else(|| "listUnit{}()".to_owned());
    internal_term(definition, &source)
}

fn list_element(name: &str) -> String {
    format!(r#"listItem{{}}(\dv{{SortElement{{}}}}("{name}"))"#)
}

fn element_value(name: &str) -> Term {
    domain_value(Sort::simple("SortElement"), name)
}

/// The expansion of the one remainder pair `(pattern, subject)`.
fn expand_list_pair(
    definition: &BackendDefinition,
    pattern: &Term,
    subject: &Term,
) -> Option<Vec<Vec<(Term, Term)>>> {
    expand_implication_remainders(
        definition,
        &Substitution::new(),
        &[(pattern.clone(), subject.clone())],
    )
}

#[test]
fn an_item_between_two_list_parts_has_a_branch_for_each_position_of_a_closed_list() {
    let definition = collection_definition();
    let (a, b, c) = (list_element("a"), list_element("b"), list_element("c"));
    let pattern = concat_list(
        &definition,
        &[
            "A:SortList{}",
            "listItem{}(X:SortElement{})",
            "C:SortList{}",
        ],
    );
    let subject = concat_list(&definition, &[&a, &b, &c]);
    let list = |parts: &[&str]| concat_list(&definition, parts);
    let (first, x, last) = (
        var("A", Sort::simple("SortList")),
        var("X", Sort::simple("SortElement")),
        var("C", Sort::simple("SortList")),
    );
    let mut expected = vec![
        vec![
            (first.clone(), list(&[])),
            (x.clone(), element_value("a")),
            (last.clone(), list(&[&b, &c])),
        ],
        vec![
            (first.clone(), list(&[&a])),
            (x.clone(), element_value("b")),
            (last.clone(), list(&[&c])),
        ],
        vec![
            (first, list(&[&a, &b])),
            (x, element_value("c")),
            (last, list(&[])),
        ],
    ];
    expected.sort();
    assert_eq!(
        expand_list_pair(&definition, &pattern, &subject),
        Some(expected)
    );
}

#[test]
fn an_item_between_two_list_parts_keeps_only_the_positions_it_can_match() {
    let definition = collection_definition();
    let (a, b, c) = (list_element("a"), list_element("b"), list_element("c"));
    let pattern = concat_list(&definition, &["A:SortList{}", &b, "C:SortList{}"]);
    let subject = concat_list(&definition, &[&a, &b, &c]);
    assert_eq!(
        expand_list_pair(&definition, &pattern, &subject),
        Some(vec![vec![
            (
                var("A", Sort::simple("SortList")),
                concat_list(&definition, &[&a])
            ),
            (element_value("b"), element_value("b")),
            (
                var("C", Sort::simple("SortList")),
                concat_list(&definition, &[&c])
            ),
        ]])
    );
}

#[test]
fn an_item_between_two_list_parts_of_an_empty_list_has_no_branch() {
    let definition = collection_definition();
    let (a, b) = (list_element("a"), list_element("b"));
    let pattern = concat_list(&definition, &["A:SortList{}", &b, "C:SortList{}"]);
    assert_eq!(
        expand_list_pair(&definition, &pattern, &concat_list(&definition, &[])),
        Some(Vec::new())
    );
    let found = expand_list_pair(&definition, &pattern, &concat_list(&definition, &[&b]));
    assert_eq!(found.map(|branches| branches.len()), Some(1));
    assert_eq!(
        expand_list_pair(&definition, &pattern, &concat_list(&definition, &[&a])),
        Some(Vec::new())
    );
}

/// The lists of [`collection_definition`] over an unhooked `SortElement`, whose literals are
/// hookless: what they denote is open (`crate::hookless`).
fn hookless_list_definition() -> BackendDefinition {
    let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortElement{} [hasDomainValues{}()]
                hooked-sort SortList{}
                    [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
                hooked-symbol listUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
                hooked-symbol listItem{}(SortElement{}) : SortList{} [function{}(), total{}(), hook{}("LIST.element")]
                hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{} [function{}(), hook{}("LIST.concat"), assoc{}()]
            endmodule []"#,
        )
        .expect("hookless list definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("hookless list definition should internalize")
}

/// An empty list has no position for the item `b`, whatever the literal denotes: the expansion
/// has no branch and asks nothing of the literal, with no reading scope, in a strict one, and in a
/// default one, which records no reading. The
/// contrast is the one-item list `a`, where the item has a position and only the reading that
/// literals of different texts share no element rules it out: with no scope that position stays
/// a branch, a strict scope stops there, and a default one records that reading.
#[test]
fn an_item_between_two_list_parts_of_an_empty_hookless_list_has_no_branch_and_reads_nothing() {
    use crate::open_point::{DISTINCT_ELEMENTS, OpenPoint, ReadingMode, ReadingScope};

    let definition = hookless_list_definition();
    let (a, b) = (list_element("a"), list_element("b"));
    let pattern = concat_list(&definition, &["A:SortList{}", &b, "C:SortList{}"]);
    let empty = concat_list(&definition, &[]);

    assert_eq!(crate::open_point::current(), None);
    let mark = crate::hookless::unread_mark();
    assert_eq!(
        expand_list_pair(&definition, &pattern, &empty),
        Some(Vec::new())
    );
    assert!(!crate::hookless::unread_since(mark));

    {
        let scope = ReadingScope::enter(ReadingMode::Strict);
        let mark = crate::hookless::unread_mark();
        assert_eq!(
            expand_list_pair(&definition, &pattern, &empty),
            Some(Vec::new())
        );
        assert!(!crate::hookless::unread_since(mark));
        assert_eq!(scope.opened(), None);
        assert_eq!(scope.readings(), Vec::new());
    }
    {
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(
            expand_list_pair(&definition, &pattern, &empty),
            Some(Vec::new())
        );
        assert_eq!(scope.opened(), None);
        assert_eq!(scope.readings(), Vec::new());
    }

    let one_item = concat_list(&definition, &[&a]);
    let mark = crate::hookless::unread_mark();
    let withheld = expand_list_pair(&definition, &pattern, &one_item);
    assert!(crate::hookless::unread_since(mark));
    assert_eq!(
        withheld.map(|branches| branches.len()),
        Some(1),
        "with no scope the position of `b` at `a` stays a branch"
    );
    {
        let scope = ReadingScope::enter(ReadingMode::Strict);
        let mark = crate::hookless::unread_mark();
        let expanded = expand_list_pair(&definition, &pattern, &one_item);
        assert!(crate::hookless::unread_since(mark), "{expanded:?}");
        assert_eq!(
            scope.opened(),
            Some(OpenPoint::HOOKLESS_TOKEN_LITERAL.into())
        );
        assert_eq!(scope.readings(), Vec::new());
    }
    {
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(
            expand_list_pair(&definition, &pattern, &one_item),
            Some(Vec::new())
        );
        assert_eq!(scope.opened(), None);
        assert_eq!(
            scope.readings(),
            vec![crate::open_point::parameter_reading!(
                OpenPoint::HOOKLESS_TOKEN_LITERAL,
                DISTINCT_ELEMENTS
            )]
        );
    }
}

#[test]
fn two_items_between_list_parts_keep_their_order() {
    let definition = collection_definition();
    let (a, b, c) = (list_element("a"), list_element("b"), list_element("c"));
    let subject = concat_list(&definition, &[&a, &b, &c]);
    let pattern = concat_list(
        &definition,
        &["A:SortList{}", &a, "B:SortList{}", &c, "C:SortList{}"],
    );
    assert_eq!(
        expand_list_pair(&definition, &pattern, &subject),
        Some(vec![vec![
            (
                var("A", Sort::simple("SortList")),
                concat_list(&definition, &[])
            ),
            (element_value("a"), element_value("a")),
            (
                var("B", Sort::simple("SortList")),
                concat_list(&definition, &[&b])
            ),
            (element_value("c"), element_value("c")),
            (
                var("C", Sort::simple("SortList")),
                concat_list(&definition, &[])
            ),
        ]])
    );
    let swapped = concat_list(
        &definition,
        &["A:SortList{}", &c, "B:SortList{}", &a, "C:SortList{}"],
    );
    assert_eq!(
        expand_list_pair(&definition, &swapped, &subject),
        Some(Vec::new())
    );
}

#[test]
fn neighbouring_items_take_neighbouring_positions() {
    let definition = collection_definition();
    let (a, b, c) = (list_element("a"), list_element("b"), list_element("c"));
    let closed = concat_list(&definition, &[&a, &b, &c]);
    let neighbours = |first: &str, second: &str| {
        concat_list(
            &definition,
            &["A:SortList{}", first, second, "C:SortList{}"],
        )
    };
    let found = expand_list_pair(&definition, &neighbours(&b, &c), &closed);
    assert_eq!(found.map(|branches| branches.len()), Some(1));
    assert_eq!(
        expand_list_pair(&definition, &neighbours(&a, &c), &closed),
        Some(Vec::new())
    );
    // `a` and `b` are neighbours of the subject only when `L` is empty, which no position
    // states: the equation itself is the one branch.
    let open = concat_list(&definition, &[&a, "L:SortList{}", &b]);
    let pattern = neighbours(&a, &b);
    assert_eq!(
        expand_list_pair(&definition, &pattern, &open),
        Some(vec![vec![(pattern, open)]])
    );
}

#[test]
fn an_open_subject_keeps_the_whole_equation_as_a_branch() {
    let definition = collection_definition();
    let (a, b, c) = (list_element("a"), list_element("b"), list_element("c"));
    let rest = "L:SortList{}";
    let pattern = concat_list(
        &definition,
        &[
            "A:SortList{}",
            "listItem{}(X:SortElement{})",
            "C:SortList{}",
        ],
    );
    let subject = concat_list(&definition, &[&a, &b, rest, &c]);
    let list = |parts: &[&str]| concat_list(&definition, parts);
    let (first, x, last) = (
        var("A", Sort::simple("SortList")),
        var("X", Sort::simple("SortElement")),
        var("C", Sort::simple("SortList")),
    );
    let mut expected = vec![
        vec![
            (first.clone(), list(&[])),
            (x.clone(), element_value("a")),
            (last.clone(), list(&[&b, rest, &c])),
        ],
        vec![
            (first.clone(), list(&[&a])),
            (x.clone(), element_value("b")),
            (last.clone(), list(&[rest, &c])),
        ],
        vec![
            (first, list(&[&a, &b, rest])),
            (x, element_value("c")),
            (last, list(&[])),
        ],
        vec![(pattern.clone(), subject.clone())],
    ];
    expected.sort();
    assert_eq!(
        expand_list_pair(&definition, &pattern, &subject),
        Some(expected)
    );
}

#[test]
fn an_item_whose_match_is_left_open_keeps_its_position() {
    let definition = collection_definition();
    let (a, b) = (list_element("a"), list_element("b"));
    let pattern = concat_list(&definition, &["A:SortList{}", &a, "C:SortList{}"]);
    // `I` may be `a`, so its position is a branch whose item equation the implication decides;
    // `b` is not `a`, so its position is none.
    let subject = concat_list(&definition, &["listItem{}(I:SortElement{})", &b]);
    assert_eq!(
        expand_list_pair(&definition, &pattern, &subject),
        Some(vec![vec![
            (
                var("A", Sort::simple("SortList")),
                concat_list(&definition, &[])
            ),
            (element_value("a"), var("I", Sort::simple("SortElement"))),
            (
                var("C", Sort::simple("SortList")),
                concat_list(&definition, &[&b])
            ),
        ]])
    );
}

#[test]
fn a_list_pattern_without_an_item_or_with_one_part_is_not_expanded() {
    let definition = collection_definition();
    let (a, b) = (list_element("a"), list_element("b"));
    let subject = concat_list(&definition, &[&a, &b]);
    let parts_only = concat_list(&definition, &["A:SortList{}", "C:SortList{}"]);
    assert_eq!(expand_list_pair(&definition, &parts_only, &subject), None);
    let one_part = concat_list(&definition, &["A:SortList{}", &b]);
    assert_eq!(expand_list_pair(&definition, &one_part, &subject), None);
}

#[test]
fn list_positions_multiply_with_closed_map_selections() {
    let definition = collection_definition();
    let map = map_definition();
    let destination = Term::map(
        map.clone(),
        vec![
            (
                domain_value(Sort::simple("MapKey"), "first"),
                domain_value(Sort::simple("MapValue"), "first-value"),
            ),
            (
                domain_value(Sort::simple("MapKey"), "second"),
                domain_value(Sort::simple("MapValue"), "second-value"),
            ),
        ],
        None,
    );
    let current = Term::map(
        map,
        vec![(
            var("KEY", Sort::simple("MapKey")),
            var("VALUE", Sort::simple("MapValue")),
        )],
        Some(var("REST", Sort::simple("MapSort"))),
    );
    let pattern = concat_list(
        &definition,
        &[
            "A:SortList{}",
            "listItem{}(X:SortElement{})",
            "C:SortList{}",
        ],
    );
    let subject = concat_list(&definition, &[&list_element("a"), &list_element("b")]);
    let branches = expand_implication_remainders(
        &definition,
        &Substitution::new(),
        &[(destination, current), (pattern, subject)],
    )
    .expect("both pairs expand");
    assert_eq!(branches.len(), 4, "{branches:?}");
    let map_key = var("KEY", Sort::simple("MapKey"));
    let item = var("X", Sort::simple("SortElement"));
    for branch in &branches {
        assert!(
            branch.iter().any(|(left, _)| left == &map_key)
                && branch.iter().any(|(left, _)| left == &item),
            "{branch:?}"
        );
    }
}

/// A branch's runs are cuts of the subject's tree: the seek reads the items without summarizing
/// any, and a cut inside the tree summarizes only the items of the leaves it rebuilds (the two
/// halves of the leaf it divides and a neighbour one half may be merged with: at most `3B`),
/// whatever the list's length.
#[test]
fn the_parts_of_a_list_branch_are_cuts_of_the_subject_tree() {
    const ITEMS: usize = 4096;
    const FOUND: usize = 1234;
    let definition = collection_definition();
    let small = concat_list(&definition, &[&list_element("0")]);
    let TermKind::List {
        definition: list, ..
    } = small.kind()
    else {
        panic!("a list: {small:?}");
    };
    let item = |index: usize| element_value(&index.to_string());
    let subject = Term::list(list.clone(), (0..ITEMS).map(item).collect(), None);
    let pattern = concat_list(
        &definition,
        &[
            "A:SortList{}",
            &list_element(&FOUND.to_string()),
            "C:SortList{}",
        ],
    );
    let (heads, _) = list_parts(&subject);
    let mut branches = None;
    let summarized = crate::term::items::element_summaries_during(|| {
        branches = Some(expand_list_pair(&definition, &pattern, &subject));
    });
    let leaf = crate::term::chunked::DEFAULT_BRANCHING;
    assert!(
        summarized <= 2 * 3 * leaf,
        "{summarized} item summaries for two cuts"
    );
    assert_eq!(
        branches.flatten(),
        Some(vec![vec![
            (
                var("A", Sort::simple("SortList")),
                Term::list_of_items(list.clone(), heads.split_at(FOUND).0, None),
            ),
            (item(FOUND), item(FOUND)),
            (
                var("C", Sort::simple("SortList")),
                Term::list_of_items(list.clone(), heads.split_at(FOUND + 1).1, None),
            ),
        ]])
    );
}

#[test]
fn carries_an_open_set_subject_frame_through_every_selection() {
    let definition = collection_definition();
    let first = r#"\dv{SortElement{}}("first")"#;
    let second = r#"\dv{SortElement{}}("second")"#;
    let pattern = internal_term(
        &definition,
        "setConcat{}(setItem{}(ELEMENT:SortElement{}), REST:SortSet{})",
    );
    let subject = internal_term(
        &definition,
        &format!(
            "setConcat{{}}(setConcat{{}}(setItem{{}}({first}), setItem{{}}({second})), SUBJECTREST:SortSet{{}})"
        ),
    );

    let solutions = solve_taking_hook_carries(&definition, &[(pattern, subject)])
        .expect("the open Set selection should be decidable");
    assert_eq!(solutions.len(), 3);
    let subject_rest = Variable::new("SUBJECTREST", Sort::simple("SortSet"));
    let element = Variable::new("ELEMENT", Sort::simple("SortElement"));
    let rest = Variable::new("REST", Sort::simple("SortSet"));
    let explicit = solutions
        .iter()
        .filter(|solution| solution.fresh.is_empty())
        .collect::<Vec<_>>();
    assert_eq!(explicit.len(), 2);
    assert_eq!(
        explicit
            .iter()
            .map(|solution| solution.matched.substitution()[&element].clone())
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([
            internal_term(&definition, first),
            internal_term(&definition, second),
        ])
    );
    assert!(explicit.iter().all(|solution| {
        solution.matched.substitution()[&rest]
            .attributes()
            .variables
            .contains(&subject_rest)
    }));
    assert!(solutions.iter().any(|solution| !solution.fresh.is_empty()));
}

fn set_definition() -> Arc<crate::term::SetDefinition> {
    Arc::new(crate::term::SetDefinition {
        symbols: collection_symbols("set"),
        element_sort: Sort::simple("SetElement"),
        list_sort: "SetSort".into(),
        set_kind: crate::term::SetSortKind::Library,
    })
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

/// A pattern element absent from a subject set only by the two zeros below a free
/// constructor's decomposition, `{c(0.0)}` against `{c(-0.0)}`: its absence, which refutes the
/// match, rests on `written-sign` and on `c`'s injectivity, so the decomposition's ground is
/// asked as well as the reading. A `c` no sentence equates is injective in every reading of
/// kk:t396-ctor-attribute-alone (t396 (4)): the match fails reading `written-sign` alone. One a
/// written equation equates with a variable is injective only under the default
/// `constructors-unless-equated` (t396 (4)), which a default run also records, failing the
/// match; one carrying `unit{}()` is injective under no reading the default takes (t396 (11)),
/// so the match is undecided after the default records that reading.
#[test]
fn an_element_absent_only_by_a_reading_below_a_decomposition_rests_on_its_ground() {
    use crate::open_point::{
        CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ParameterReading, ReadingMode, ReadingScope,
        WRITTEN_SIGN,
    };
    use crate::term::{DomainKind, Symbol};
    use k_rust_kore::names::BuiltinSort;
    let sign = ParameterReading::of(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, WRITTEN_SIGN);
    let float_sort = Sort::builtin(BuiltinSort::Float);
    let float = |text: &str| Term::domain_value_of(DomainKind::Float, float_sort, text);
    let free = Symbol::constructor("c", vec![float_sort], Sort::simple("SetElement"));
    let mut equated = free.clone();
    equated.attributes.equated_with_variable = true;
    let mut unit = free.clone();
    unit.attributes.unit_law = true;
    let definition = set_definition();
    for (symbol, refuted, readings) in [
        (free, true, vec![sign]),
        (equated, true, vec![sign, CONSTRUCTORS_UNLESS_EQUATED]),
        (unit, false, vec![sign, CONSTRUCTORS_UNLESS_EQUATED]),
    ] {
        let symbol = Arc::new(symbol);
        let set_of = |text: &str| {
            let element = Term::application(Arc::clone(&symbol), Vec::new(), vec![float(text)]);
            Term::set(definition.clone(), vec![element], None)
        };
        let scope = ReadingScope::enter(ReadingMode::Default);
        let result = match_terms(
            MatchMode::Rewrite,
            &sort_graph(),
            &set_of("0.0"),
            &set_of("-0.0"),
        );
        if refuted {
            assert!(matches!(result, MatchResult::Failed(_)), "{result:?}");
        } else {
            assert!(
                matches!(
                    result,
                    MatchResult::Undecided(UndecidedReason::ConstructorAttribute)
                ),
                "{result:?}"
            );
        }
        let mut recorded = scope.readings().to_vec();
        recorded.sort_by_key(|reading| (reading.parameter, reading.reading));
        let mut expected = readings;
        expected.sort_by_key(|reading| (reading.parameter, reading.reading));
        assert_eq!(recorded, expected, "{symbol:?}");
    }
}

/// The constructors `p`, a variant of it, and `q`, constants of `sort`, for the contrasts of
/// a refutation resting on `p` against `q`: `p` no sentence equates (their distinctness holds
/// in every reading of kk:t396-ctor-attribute-alone, t396 (4)); `p` a written equation
/// equates with a variable (distinct only under `constructors-unless-equated`, t396 (4)); `p`
/// carrying `unit{}()` (distinct under no reading the default takes, t396 (11)); and a domain
/// value of `sort` in `p`'s place, which no reading of kk:t396 puts apart from `q` (t396 (13)).
fn constructor_contrasts(sort: Sort) -> (Term, [(Term, &'static str); 4]) {
    use crate::term::Symbol;
    let constant = |symbol: Symbol| Term::application(Arc::new(symbol), Vec::new(), Vec::new());
    let free = Symbol::constructor("p", Vec::new(), sort);
    let mut equated = free.clone();
    equated.attributes.equated_with_variable = true;
    let mut unit = free.clone();
    unit.attributes.unit_law = true;
    (
        constant(Symbol::constructor("q", Vec::new(), sort)),
        [
            (constant(free), "free"),
            (constant(equated), "equated"),
            (constant(unit), "unit"),
            (domain_value(sort, "p"), "value"),
        ],
    )
}

/// What a match of `pattern` against `subject` gives in a default and in a strict run, with
/// the readings each recorded and the point the strict run stopped at.
fn match_in_each_mode(
    pattern: &Term,
    subject: &Term,
) -> [(
    MatchResult,
    Vec<crate::open_point::ParameterReading>,
    Option<crate::open_point::OpenPoints>,
); 2] {
    use crate::open_point::{ReadingMode, ReadingScope};
    [ReadingMode::Default, ReadingMode::Strict].map(|mode| {
        let scope = ReadingScope::enter(mode);
        let result = match_terms(MatchMode::Rewrite, &sort_graph(), pattern, subject);
        (result, scope.readings().to_vec(), scope.opened())
    })
}

/// A refutation by a key or element held by no subject member, or by a variable bound to two
/// constructor-like terms that differ, rests on the separation of the two terms (ruling a8):
/// `p` against `q` where no sentence equates `p` refutes reading nothing (t396 (4)); where a
/// written equation equates `p` with a variable it refutes only under
/// `constructors-unless-equated`, which a default run records and at which a strict run stops,
/// the match undecided; where `p` carries `unit{}()` the default states no no confusion of it
/// (t396 (11)), so the match is undecided after the default records that reading, and a
/// strict run stops there; and a domain value against `q` is apart under no reading of
/// kk:t396 (t396 (13)), so the match is undecided with nothing asked. Each is checked for an
/// absent set element, an absent map key, and `pair(X, X)` against `pair(p, q)`.
#[test]
fn an_absent_member_or_a_conflicting_binding_rests_on_the_ground_of_its_two_terms() {
    use crate::open_point::{CONSTRUCTORS_UNLESS_EQUATED, OpenPoint};
    use crate::term::Symbol;
    let unread = Vec::new;
    let asked = || vec![CONSTRUCTORS_UNLESS_EQUATED];
    let undecided = |reason: UndecidedReason| MatchResult::Undecided(reason);
    let set = set_definition();
    let (set_q, set_members) = constructor_contrasts(Sort::simple("SetElement"));
    let map = map_definition();
    let (map_q, map_members) = constructor_contrasts(Sort::simple("MapKey"));
    let value = domain_value(Sort::simple("MapValue"), "v");
    let sort = Sort::simple("SomeSort");
    let (pair_q, pair_members) = constructor_contrasts(sort);
    let pair = Arc::new(Symbol::constructor("pair", vec![sort, sort], sort));
    let pair_of = |left: Term, right: Term| {
        Term::application(Arc::clone(&pair), Vec::new(), vec![left, right])
    };
    let mut shapes = Vec::new();
    for (member, name) in set_members {
        shapes.push((
            format!("set {name}"),
            Term::set(set.clone(), vec![member], None),
            Term::set(set.clone(), vec![set_q.clone()], None),
            name,
        ));
    }
    for (member, name) in map_members {
        shapes.push((
            format!("map {name}"),
            Term::map(map.clone(), vec![(member, value.clone())], None),
            Term::map(map.clone(), vec![(map_q.clone(), value.clone())], None),
            name,
        ));
    }
    for (member, name) in pair_members {
        let x = var("X", sort);
        shapes.push((
            format!("binding {name}"),
            pair_of(x.clone(), x),
            pair_of(member, pair_q.clone()),
            name,
        ));
    }
    for (shape, pattern, subject, name) in shapes {
        let [
            (default, default_read, default_open),
            (strict, strict_read, strict_open),
        ] = match_in_each_mode(&pattern, &subject);
        match name {
            "free" => {
                assert!(
                    matches!(default, MatchResult::Failed(_)),
                    "{shape}: {default:?}"
                );
                assert!(
                    matches!(strict, MatchResult::Failed(_)),
                    "{shape}: {strict:?}"
                );
                assert_eq!((default_read, strict_open), (unread(), None), "{shape}");
            }
            "equated" => {
                assert!(
                    matches!(default, MatchResult::Failed(_)),
                    "{shape}: {default:?}"
                );
                assert_eq!(default_read, asked(), "{shape}");
                assert_eq!(
                    strict,
                    undecided(UndecidedReason::ConstructorAttribute),
                    "{shape}"
                );
                assert_eq!(
                    strict_open,
                    Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
                    "{shape}"
                );
            }
            "unit" => {
                assert_eq!(
                    default,
                    undecided(UndecidedReason::ConstructorAttribute),
                    "{shape}"
                );
                assert_eq!(default_read, asked(), "{shape}");
                assert_eq!(
                    strict_open,
                    Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
                    "{shape}"
                );
            }
            _ => {
                for result in [&default, &strict] {
                    assert_eq!(
                        *result,
                        undecided(UndecidedReason::UnstatedApartness),
                        "{shape}"
                    );
                }
                assert_eq!((default_read, strict_open), (unread(), None), "{shape}");
            }
        }
        assert!(strict_read.is_empty(), "{shape}: {strict_read:?}");
        assert_eq!(default_open, None, "{shape}");
    }
}

/// A success, or a remainder, past a decomposition of a free constructor `c` rests on `c`'s
/// injectivity: without it `c(X)` may meet `c(q)` at another `X`, and `c(q)` may meet `c(Y)`
/// where `Y` is not `q`. Where no sentence equates two `c`-terms every reading of
/// kk:t396-ctor-attribute-alone gives it (t396 (4)), and where a written sentence states it
/// one way (form F3) no reading is needed: either is decided asking nothing. Where a written
/// equation equates `c` with a variable only the default `constructors-unless-equated` gives
/// it (t396 (4)): a default run records that reading and the result stands, a strict run stops
/// there and leaves the match undecided. Where `c` carries `unit{}()` the default states no
/// injectivity of it (t396 (11)): the match is undecided after the default records that reading.
/// The written and the equated constructor differ only in the written sentence.
#[test]
fn a_success_past_a_decomposition_rests_on_the_constructors_injectivity() {
    use crate::open_point::{CONSTRUCTORS_UNLESS_EQUATED, OpenPoint};
    use crate::term::{StatedSymbolFacts, Symbol};
    let sort = Sort::simple("SomeSort");
    let free = Symbol::constructor("c", vec![sort], sort);
    let mut equated = free.clone();
    equated.attributes.equated_with_variable = true;
    let mut written = equated.clone();
    written.attributes = written.attributes.with_stated_facts(StatedSymbolFacts::new(
        false,
        true,
        Default::default(),
    ));
    let mut unit = free.clone();
    unit.attributes.unit_law = true;
    let q = Term::application(
        Arc::new(Symbol::constructor("q", Vec::new(), sort)),
        Vec::new(),
        Vec::new(),
    );
    let undecided = MatchResult::Undecided(UndecidedReason::ConstructorAttribute);
    let asked = vec![CONSTRUCTORS_UNLESS_EQUATED];
    for (symbol, name) in [
        (free, "free"),
        (written, "written"),
        (equated, "equated"),
        (unit, "unit"),
    ] {
        let symbol = Arc::new(symbol);
        let c = |argument: Term| Term::application(Arc::clone(&symbol), Vec::new(), vec![argument]);
        for (shape, pattern, subject) in [
            ("success", c(var("X", sort)), c(q.clone())),
            ("remainder", c(q.clone()), c(var("Y", sort))),
        ] {
            let decided = |result: &MatchResult| match shape {
                "success" => matches!(result, MatchResult::Success(_)),
                _ => matches!(result, MatchResult::Indeterminate { .. }),
            };
            let [
                (default, default_read, default_open),
                (strict, strict_read, strict_open),
            ] = match_in_each_mode(&pattern, &subject);
            let case = format!("{name} {shape}");
            assert_eq!(default_open, None, "{case}");
            assert!(strict_read.is_empty(), "{case}: {strict_read:?}");
            match name {
                "free" | "written" => {
                    assert!(decided(&default), "{case}: {default:?}");
                    assert!(decided(&strict), "{case}: {strict:?}");
                    assert!(default_read.is_empty(), "{case}: {default_read:?}");
                    assert_eq!(strict_open, None, "{case}");
                }
                "equated" => {
                    assert!(decided(&default), "{case}: {default:?}");
                    assert_eq!(default_read, asked, "{case}");
                    assert_eq!(strict, undecided, "{case}");
                    assert_eq!(
                        strict_open,
                        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
                        "{case}"
                    );
                }
                _ => {
                    assert_eq!(default, undecided, "{case}");
                    assert_eq!(default_read, asked, "{case}");
                    assert_eq!(strict, undecided, "{case}");
                    assert_eq!(
                        strict_open,
                        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
                        "{case}"
                    );
                }
            }
        }
    }
}

/// A success past both a decomposition of a ruled overload family's production and one of a
/// constructor outside every family rests on both injectivities: the family's row's, which goes
/// with the sufficient bindings to the caller that reads them as the only ones
/// (`OverloadedDecomposition`), and the other constructor's, which the match asks itself, as a
/// forced success does: a caller that reads none of the decomposition's open variables takes the
/// bindings as forced, and `k(p(X, a), a)` against `k(p(one, a), a)` binds `X` to `one` only by
/// `k`'s injectivity as well as `p`'s. Over `tests/fixtures/overload-members-no-one-way.kore`,
/// where `p` is a member of a ruled family no sentence states one way, and `k` is a constructor
/// outside every family: marked as one a written sentence equates with a variable of its sort
/// (`SymbolAttributes::equated_with_variable`, t396 (4)), its injectivity is
/// `constructors-unless-equated`'s, which a default run records and a strict run stops at, the
/// match undecided. Unmarked, every reading of t396 gives it, and the match succeeds asking
/// nothing; both carry the overloaded decomposition, which the mark does not change, and the
/// member's own ground (`ConstructorGround::Unstated`) asks nothing here.
#[test]
fn a_success_past_an_overloaded_decomposition_asks_the_other_constructors_injectivity() {
    use crate::open_point::{CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ReadingMode, ReadingScope};
    let syntax = parse_definition(include_str!(
        "../../tests/fixtures/overload-members-no-one-way.kore"
    ))
    .expect("the definition parses");
    let free = BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let equated = free.with_constructors_equated_with_variable(&["k"]);
    let pattern = "k{}(p{}(X:SortInt{}, a{}()), a{}())";
    let subject = "k{}(p{}(one{}(), a{}()), a{}())";
    let mut mismatches = Vec::new();
    for (definition, marked) in [(&free, false), (&equated, true)] {
        let pattern = internal_term(definition, pattern);
        let subject = internal_term(definition, subject);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            let (result, overloaded) = match_rule_noting_overloads(definition, &pattern, &subject);
            let recorded = (scope.readings().to_vec(), scope.opened());
            drop(scope);
            let expected = match (marked, mode) {
                (false, _) => (true, true, (Vec::new(), None)),
                (true, ReadingMode::Default) => {
                    (true, true, (vec![CONSTRUCTORS_UNLESS_EQUATED], None))
                }
                (true, _) => (
                    false,
                    false,
                    (
                        Vec::new(),
                        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
                    ),
                ),
            };
            let got = (
                matches!(result, MatchResult::Success(_)),
                overloaded.is_some(),
                recorded,
            );
            let undecided = matches!(
                result,
                MatchResult::Undecided(UndecidedReason::ConstructorAttribute)
            );
            if got != expected || (!expected.0 && !undecided) {
                mismatches.push(format!("marked {marked} {mode:?}: {result:?} {got:?}"));
            }
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

/// A rule's match by one instance at a declared function `f` (`Matcher::instance_application`)
/// gives bindings that suffice; a rule that reads none of the instance's open variables reads
/// them as forced (`TakenInstance::read_head` is `None`). Those bindings rest also on the
/// injectivity of every free constructor decomposed at a variable the instance leaves forced:
/// `k(f(X), Y)` against `k(f(a), c)` binds `Y` to `c` only by `k`'s injectivity, since without it
/// `k(f(a), c)` may equal `k(f(a), Y)` at another `Y`. The match asks it before the instance is
/// taken: the run that withholds instances decomposes exactly the constructors outside every
/// instance pair, leaves the pair `f(X)`, `f(a)` as its remainder, and a remainder past those
/// decompositions asks their ground (`Matcher::conclude_past_overloads`); the instance run then
/// succeeds only where that run left such a remainder. With `k` marked as one a written sentence
/// equates with a variable of its sort (t396 (4)), that injectivity is
/// `constructors-unless-equated`'s: a default run records it and the match succeeds, a strict
/// scope stops there. Unmarked, every reading gives it and nothing is asked. The ask is made
/// whether or not the rule reads the instance's open variables, which the matcher does not see:
/// where it reads them (`f` named) the bindings are not read as forced and the ask is more than
/// the answer needs. The contrast `f(k(X, Y))` against `f(k(a, c))` decomposes `k` only below
/// the instance pair, at its open variables, which another instance may bind otherwise anyway:
/// nothing is asked whether or not `k` is marked.
#[test]
fn a_success_by_an_instance_rests_on_the_injectivity_of_a_constructor_outside_it() {
    use crate::open_point::{CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ReadingMode, ReadingScope};
    let syntax = parse_definition(
        r#"[]
        module MAIN
            sort SortS{} []
            symbol a{}() : SortS{} [constructor{}(), functional{}()]
            symbol c{}() : SortS{} [constructor{}(), functional{}()]
            symbol k{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}()]
            symbol f{}(SortS{}) : SortS{} [function{}(), functional{}(), no-evaluators{}()]
        endmodule []"#,
    )
    .expect("the definition parses");
    let free = BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let equated = free.with_constructors_equated_with_variable(&["k"]);
    let sort = Sort::simple("SortS");
    let (x, y) = (variable("X", sort), variable("Y", sort));
    let mut mismatches = Vec::new();
    for (shape, pattern, subject) in [
        (
            "outside",
            "k{}(f{}(X:SortS{}), Y:SortS{})",
            "k{}(f{}(a{}()), c{}())",
        ),
        (
            "below",
            "f{}(k{}(X:SortS{}, Y:SortS{}))",
            "f{}(k{}(a{}(), c{}()))",
        ),
    ] {
        for (unread, reads_open) in [
            (BTreeSet::from([x.clone()]), false),
            (BTreeSet::new(), true),
        ] {
            let unread = if shape == "below" && !reads_open {
                BTreeSet::from([x.clone(), y.clone()])
            } else {
                unread
            };
            for (definition, marked) in [(&free, false), (&equated, true)] {
                let pattern = internal_term(definition, pattern);
                let subject = internal_term(definition, subject);
                for mode in [ReadingMode::Default, ReadingMode::Strict] {
                    let scope = ReadingScope::enter(mode);
                    let (result, head, _, _) =
                        match_rule_reporting_instance(definition, &pattern, &subject, &unread);
                    let recorded = (scope.readings().to_vec(), scope.opened());
                    drop(scope);
                    let asks = marked && shape == "outside";
                    let expected = match (asks, mode) {
                        (false, _) => (true, reads_open, (Vec::new(), None)),
                        (true, ReadingMode::Default) => {
                            (true, reads_open, (vec![CONSTRUCTORS_UNLESS_EQUATED], None))
                        }
                        (true, _) => (
                            true,
                            reads_open,
                            (
                                Vec::new(),
                                Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
                            ),
                        ),
                    };
                    let got = (
                        matches!(result, MatchResult::Success(_)),
                        head.as_ref().is_some_and(|head| head.to_string() == "f"),
                        recorded,
                    );
                    if got != expected {
                        mismatches.push(format!(
                            "{shape} reads open {reads_open} marked {marked} {mode:?}: \
                             {result:?} {head:?} {got:?}"
                        ));
                    }
                }
            }
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

/// A match that binds a variable twice to one hookless literal, `pair(X, X)` against
/// `pair("a", "a")`, succeeds only where the literal denotes at most one element
/// (kk:t440-hookless-token-dv): the full match asks it, a default scope recording a reading and a
/// strict one stopping there. A probe that reads only whether the match is refuted
/// (`refuted_in_every_instance`) gets the same answer, not refuted, from the success and from the
/// undecided match, and no refutation follows the ask, so it asks nothing: no reading recorded
/// and no stop in either scope. The contrast `pair("a", "b")` is refuted only where literals of
/// different texts share no element, which the probe's refutation rests on and still asks.
#[test]
fn a_refutation_probe_asks_no_shared_binding_reading_its_answer_does_not_rest_on() {
    use crate::open_point::{OpenPoint, ReadingMode, ReadingScope};
    let syntax = parse_definition(
        r#"[]
        module MAIN
            sort SortElement{} [hasDomainValues{}()]
            sort SortPair{} []
            symbol pair{}(SortElement{}, SortElement{}) : SortPair{} [constructor{}(), functional{}()]
        endmodule []"#,
    )
    .expect("the definition parses");
    let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads");
    let pattern = internal_term(&definition, "pair{}(X:SortElement{}, X:SortElement{})");
    let hookless: crate::open_point::OpenPoints = OpenPoint::HOOKLESS_TOKEN_LITERAL.into();
    let mut mismatches = Vec::new();
    for (second, refuted) in [("a", false), ("b", true)] {
        let subject = internal_term(
            &definition,
            &format!(
                r#"pair{{}}(\dv{{SortElement{{}}}}("a"), \dv{{SortElement{{}}}}("{second}"))"#
            ),
        );
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            let probed = refuted_in_every_instance(&definition, &pattern, &subject);
            let probe = (probed, !scope.readings().is_empty(), scope.opened());
            drop(scope);
            let scope = ReadingScope::enter(mode);
            let full =
                match_terms_in_definition(MatchMode::Implies, &definition, &pattern, &subject);
            let matched = (!scope.readings().is_empty(), scope.opened());
            drop(scope);
            let asked = match mode {
                ReadingMode::Default => (true, None),
                _ => (false, Some(hookless)),
            };
            let expected_probe = match (refuted, mode) {
                (false, _) => (false, false, None),
                (true, ReadingMode::Default) => (true, true, None),
                (true, _) => (false, false, Some(hookless)),
            };
            if probe != expected_probe || matched != asked {
                mismatches.push(format!(
                    "second {second} {mode:?}: probe {probe:?}, full match {full:?} {matched:?}"
                ));
            }
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

/// A probe that reads only whether a pattern item may be a subject item (a placement of a set
/// expansion, `matching::collections`) asks nothing that parts a success or a remainder from an
/// undecided match: its answer is the same under each. `{c(b), A}` against `{c(Y)}`, where `c` is
/// a constructor a written sentence equates with a variable of its sort (t396 (4)), has one
/// placement in both modes with nothing recorded and no stop, though the item's match leaves a
/// remainder past `c`'s decomposition. The contrast differs only in the subject's argument,
/// `c(d)`: the refutation of the placement rests on `c`'s injectivity, which is still asked, so a
/// default run records `constructors-unless-equated` and drops the placement, and a strict run
/// stops there and keeps it. With `c` unmarked, every reading gives the injectivity and nothing
/// is asked either way.
#[test]
fn a_placement_probe_asks_only_what_its_refutation_rests_on() {
    use crate::open_point::{CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ReadingMode, ReadingScope};
    use crate::term::Symbol;
    let definition = collection_definition();
    let element = Sort::simple("SortElement");
    let free = Symbol::constructor("c", vec![element], element);
    let mut equated = free.clone();
    equated.attributes.equated_with_variable = true;
    let pattern = concat_set(&definition, &["setItem{}(P:SortElement{})", "A:SortSet{}"]);
    let subject = concat_set(&definition, &["setItem{}(Q:SortElement{})"]);
    let mut mismatches = Vec::new();
    for (symbol, marked) in [(free, false), (equated, true)] {
        let symbol = Arc::new(symbol);
        let c = |argument: Term| Term::application(Arc::clone(&symbol), Vec::new(), vec![argument]);
        for (argument, refuted) in [(var("Y", element), false), (element_value("d"), true)] {
            let substitution = Substitution::from([
                (variable("P", element), c(element_value("b"))),
                (variable("Q", element), c(argument)),
            ]);
            let pair = (
                crate::substitution::substitute(&pattern, &substitution),
                crate::substitution::substitute(&subject, &substitution),
            );
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let scope = ReadingScope::enter(mode);
                let branches = expand_implication_remainders(
                    &definition,
                    &Substitution::new(),
                    std::slice::from_ref(&pair),
                )
                .map(|branches| branches.len());
                let got = (branches, scope.readings().to_vec(), scope.opened());
                drop(scope);
                let expected = match (marked, refuted, mode) {
                    (false, true, _) => (Some(0), Vec::new(), None),
                    (true, true, ReadingMode::Default) => {
                        (Some(0), vec![CONSTRUCTORS_UNLESS_EQUATED], None)
                    }
                    (true, true, _) => (
                        Some(1),
                        Vec::new(),
                        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
                    ),
                    (_, false, _) => (Some(1), Vec::new(), None),
                };
                if got != expected {
                    mismatches.push(format!(
                        "marked {marked} refuted {refuted} {mode:?}: {got:?}"
                    ));
                }
            }
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

/// A list scan's way that binds one variable to two constructor-like terms that differ is
/// refuted on the ground of their difference (ruling a8): `A X B X C` against `p q` has no way
/// reading nothing where no sentence equates `p`; one equated with a variable is apart from
/// `q` only under `constructors-unless-equated`, which a default run records, refuting the
/// way, while a strict run stops there and leaves it open; one carrying `unit{}()` is apart
/// under no reading the default takes (t396 (11)), so the way stays open after the default
/// records that reading; and a domain value is apart from `q` under no reading of kk:t396
/// (t396 (13)), the way open with nothing asked.
#[test]
fn a_list_scan_refutes_a_way_binding_one_variable_twice_on_the_ground_of_the_two_terms() {
    use crate::open_point::{CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ReadingMode, ReadingScope};
    let definition = collection_definition();
    let element = Sort::simple("SortElement");
    let (q, members) = constructor_contrasts(element);
    let pattern = concat_list(
        &definition,
        &[
            "A:SortList{}",
            "listItem{}(X:SortElement{})",
            "B:SortList{}",
            "listItem{}(X:SortElement{})",
            "C:SortList{}",
        ],
    );
    let written = concat_list(
        &definition,
        &["listItem{}(P:SortElement{})", "listItem{}(Q:SortElement{})"],
    );
    for (member, name) in members {
        let subject = crate::substitution::substitute(
            &written,
            &Substitution::from([
                (variable("P", element), member),
                (variable("Q", element), q.clone()),
            ]),
        );
        let ways = |mode| {
            let scope = ReadingScope::enter(mode);
            let ways = list_ways(&definition, &pattern, &subject);
            (
                ways.complete && ways.solutions.is_empty(),
                scope.readings().to_vec(),
                scope.opened(),
            )
        };
        let (refuted, open) = match name {
            "free" => ((true, Vec::new(), None), (true, Vec::new(), None)),
            "equated" => (
                (true, vec![CONSTRUCTORS_UNLESS_EQUATED], None),
                (
                    false,
                    Vec::new(),
                    Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
                ),
            ),
            // Undecided on a no confusion the default states nothing of: nothing recorded and
            // no stop (`Term::constructor_like_terms_separate`, k-rust-a8's ruling Q-O4).
            _ => ((false, Vec::new(), None), (false, Vec::new(), None)),
        };
        assert_eq!(ways(ReadingMode::Default), refuted, "{name}");
        assert_eq!(ways(ReadingMode::Strict), open, "{name}");
    }
}

/// An element absent from a subject set, `two(p, 0.0)` against `{two(p, -0.0), two(q, 0.0)}`
/// (the pattern's rest takes what is left): from the first member it is apart only by
/// `written-sign`, from the second by `p` against `q`. Where a written equation equates `p`
/// with a variable, the second rests on `constructors-unless-equated` (t396 (4)), short of
/// every reading, and the absence on both rows' readings, which one held-back refutation
/// cannot ask: the match is undecided in either mode with nothing asked. The contrast is the
/// cause: where no sentence equates `p`, the second holds in every reading, and the absence
/// rests on `written-sign` alone, which a default run records, refuting the match, and at
/// which a strict run stops.
#[test]
fn an_element_apart_by_a_reading_from_one_member_and_by_the_attribute_from_another_is_undecided() {
    use crate::open_point::{OpenPoint, ParameterReading, WRITTEN_SIGN};
    use crate::term::{DomainKind, Symbol};
    use k_rust_kore::names::BuiltinSort;
    let float_sort = Sort::builtin(BuiltinSort::Float);
    let float = |text: &str| Term::domain_value_of(DomainKind::Float, float_sort, text);
    let set = set_definition();
    let sort = Sort::simple("SetElement");
    let two = Arc::new(Symbol::constructor("two", vec![sort, float_sort], sort));
    let two_of = |left: &Term, zero: &str| {
        Term::application(
            Arc::clone(&two),
            Vec::new(),
            vec![left.clone(), float(zero)],
        )
    };
    let (q, [(free, _), (equated, _), ..]) = constructor_contrasts(sort);
    let rest = Term::variable(variable("REST", Sort::simple("SetSort")));
    for (p, name) in [(free, "free"), (equated, "equated")] {
        let pattern = Term::set(set.clone(), vec![two_of(&p, "0.0")], Some(rest.clone()));
        let subject = Term::set(
            set.clone(),
            vec![two_of(&p, "-0.0"), two_of(&q, "0.0")],
            None,
        );
        let [
            (default, default_read, default_open),
            (strict, strict_read, strict_open),
        ] = match_in_each_mode(&pattern, &subject);
        assert!(strict_read.is_empty(), "{name}: {strict_read:?}");
        assert_eq!(default_open, None, "{name}");
        if name == "free" {
            let sign = ParameterReading::of(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, WRITTEN_SIGN);
            assert!(
                matches!(default, MatchResult::Failed(_)),
                "{name}: {default:?}"
            );
            assert_eq!(default_read, vec![sign], "{name}");
            assert!(
                !matches!(strict, MatchResult::Failed(_)),
                "{name}: {strict:?}"
            );
            assert_eq!(
                strict_open,
                Some(OpenPoint::FLOAT_ZERO_LITERAL_SIGN.into()),
                "{name}"
            );
        } else {
            for result in [&default, &strict] {
                assert_eq!(
                    *result,
                    MatchResult::Undecided(UndecidedReason::UnstatedApartness),
                    "{name}"
                );
            }
            assert_eq!((default_read, strict_open), (Vec::new(), None), "{name}");
        }
    }
}

/// Two constructor-like terms that differ at `p` against `q` and at `0.0` against `-0.0`,
/// `two(p, 0.0)` and `two(q, -0.0)`, are apart on the strongest ground a position gives
/// reading nothing, `p` against `q`'s: the two zeros are apart only under `written-sign`, not
/// in every reading, so they mask nothing. Where no sentence equates `p` the refutation reads
/// nothing in either mode; where a written equation equates `p` with a variable it rests on
/// `constructors-unless-equated` (t396 (4)), which a default run records, while a strict run
/// stops there and leaves the match undecided (the list scan's way open); where `p` carries
/// `unit{}()` the default states no no confusion of it (t396 (11)), so the match is undecided
/// after the default records that reading, and a strict run stops there; and where `p` is a
/// domain value, apart from `q` under no reading of kk:t396 (t396 (13)), no position separates
/// the two reading nothing and they are apart only by the zeros: a default run records
/// `written-sign`, refuting the match, and a strict run stops at float-zero-literal-sign.
///
/// The contrast is the second zero: against `two(q, 1.0)`, `0.0` and `1.0` are apart in every
/// reading, so whatever `p` is the refutation reads nothing in either mode: no `p` position
/// masks that one either. Checked for `X` bound to both (`pair(X, X)`), for the first as an
/// element absent from a set holding the second, and for a list scan binding `X` to both.
#[test]
fn a_reading_pair_value_masks_no_route_resting_on_the_attribute() {
    use crate::open_point::{
        CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, OpenPoints, ParameterReading, ReadingMode,
        ReadingScope, WRITTEN_SIGN,
    };
    use crate::term::{DomainKind, Symbol};
    use k_rust_kore::names::BuiltinSort;
    let sign = ParameterReading::of(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, WRITTEN_SIGN);
    let float_sort = Sort::builtin(BuiltinSort::Float);
    let float = |text: &str| Term::domain_value_of(DomainKind::Float, float_sort, text);
    let two_of = |sort: Sort, left: Term, zero: &str| {
        let two = Symbol::constructor("two", vec![sort, float_sort], sort);
        Term::application(Arc::new(two), Vec::new(), vec![left, float(zero)])
    };
    let expected =
        |name: &str, second: &str| -> [(bool, Vec<ParameterReading>, Option<OpenPoints>); 2] {
            let stop = Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into());
            match (name, second) {
                ("free", _) | (_, "1.0") => [(true, Vec::new(), None), (true, Vec::new(), None)],
                ("equated", _) => [
                    (true, vec![CONSTRUCTORS_UNLESS_EQUATED], None),
                    (false, Vec::new(), stop),
                ],
                ("unit", _) => [
                    (false, vec![CONSTRUCTORS_UNLESS_EQUATED], None),
                    (false, Vec::new(), stop),
                ],
                _ => [
                    (true, vec![sign], None),
                    (
                        false,
                        Vec::new(),
                        Some(OpenPoint::FLOAT_ZERO_LITERAL_SIGN.into()),
                    ),
                ],
            }
        };
    // Refuted, or undecided on the cause its readings and stop name.
    let refuted = |result: &MatchResult, name: &str| match (result, name) {
        (MatchResult::Failed(_), _) => true,
        (MatchResult::Undecided(UndecidedReason::ConstructorAttribute), "equated" | "unit")
        | (MatchResult::Undecided(UndecidedReason::ReadingPair(_)), "value") => false,
        (other, _) => panic!("{name}: {other:?}"),
    };
    let set = set_definition();
    let set_sort = Sort::simple("SetElement");
    let (set_q, set_members) = constructor_contrasts(set_sort);
    let sort = Sort::simple("SomeSort");
    let (pair_q, pair_members) = constructor_contrasts(sort);
    let pair = Arc::new(Symbol::constructor("pair", vec![sort, sort], sort));
    for second in ["-0.0", "1.0"] {
        for (p, name) in set_members.clone() {
            let pattern = Term::set(set.clone(), vec![two_of(set_sort, p, "0.0")], None);
            let subject = Term::set(
                set.clone(),
                vec![two_of(set_sort, set_q.clone(), second)],
                None,
            );
            let found = match_in_each_mode(&pattern, &subject)
                .map(|(result, read, open)| (refuted(&result, name), read, open));
            assert_eq!(found, expected(name, second), "set {name} {second}");
        }
        for (p, name) in pair_members.clone() {
            let x = var("X", sort);
            let pattern = Term::application(Arc::clone(&pair), Vec::new(), vec![x.clone(), x]);
            let subject = Term::application(
                Arc::clone(&pair),
                Vec::new(),
                vec![two_of(sort, p, "0.0"), two_of(sort, pair_q.clone(), second)],
            );
            if (name, second) == ("value", "-0.0") {
                // Two bindings apart only at the zeros are left to the predicate layer, which
                // decides their equation through the pair's route: nothing is read here.
                for (result, read, open) in match_in_each_mode(&pattern, &subject) {
                    assert!(
                        matches!(result, MatchResult::Indeterminate { .. }),
                        "binding {name} {second}: {result:?}"
                    );
                    assert_eq!((read, open), (Vec::new(), None), "binding {name} {second}");
                }
                continue;
            }
            let found = match_in_each_mode(&pattern, &subject)
                .map(|(result, read, open)| (refuted(&result, name), read, open));
            assert_eq!(found, expected(name, second), "binding {name} {second}");
        }
    }
    let definition = collection_definition();
    let element = Sort::simple("SortElement");
    let (list_q, list_members) = constructor_contrasts(element);
    let pattern = concat_list(
        &definition,
        &[
            "A:SortList{}",
            "listItem{}(X:SortElement{})",
            "B:SortList{}",
            "listItem{}(X:SortElement{})",
            "C:SortList{}",
        ],
    );
    let written = concat_list(
        &definition,
        &["listItem{}(P:SortElement{})", "listItem{}(Q:SortElement{})"],
    );
    for second in ["-0.0", "1.0"] {
        for (p, name) in list_members.clone() {
            let subject = crate::substitution::substitute(
                &written,
                &Substitution::from([
                    (variable("P", element), two_of(element, p, "0.0")),
                    (
                        variable("Q", element),
                        two_of(element, list_q.clone(), second),
                    ),
                ]),
            );
            let found = [ReadingMode::Default, ReadingMode::Strict].map(|mode| {
                let scope = ReadingScope::enter(mode);
                let ways = list_ways(&definition, &pattern, &subject);
                (
                    ways.complete && ways.solutions.is_empty(),
                    scope.readings().to_vec(),
                    scope.opened(),
                )
            });
            // The list scan's undecided answer that rests on the default records nothing and
            // stops nowhere (`Term::constructor_like_terms_separate`, k-rust-a8's ruling Q-O4);
            // the set and binding routes above still ask it (left open, see the hand-back).
            let expected = match name {
                "unit" if second == "-0.0" => {
                    [(false, Vec::new(), None), (false, Vec::new(), None)]
                }
                _ => expected(name, second),
            };
            assert_eq!(found, expected, "list {name} {second}");
        }
    }
}

/// A collection position holding a value whose separation rests on a reading masks no route
/// beside it either: `X` bound to `wrap(p, {0.0})` and `wrap(q, {-0.0})`. The two sets are one
/// set under the `rest` reading of float-zero-literal-sign, so they are apart only under
/// `written-sign`, and the ground is `p` against `q`'s: nothing read where no sentence equates
/// `p`; `constructors-unless-equated` recorded in a default run, a stop in a strict one, where
/// a written equation equates `p` with a variable (t396 (4)). The contrast is the second set:
/// `{0.0}` against `{1.0}` are sets of members apart in every reading, so the binding is
/// refuted reading nothing whatever `p` is.
#[test]
fn a_collection_apart_only_by_a_reading_masks_no_route_beside_it() {
    use crate::open_point::{CONSTRUCTORS_UNLESS_EQUATED, OpenPoint};
    use crate::term::{DomainKind, SetDefinition, SetSortKind, Symbol};
    use k_rust_kore::names::BuiltinSort;
    let float_sort = Sort::builtin(BuiltinSort::Float);
    let floats = Arc::new(SetDefinition {
        symbols: collection_symbols("floatSet"),
        element_sort: float_sort,
        list_sort: "FloatSet".into(),
        set_kind: SetSortKind::Library,
    });
    let set_of = |text: &str| {
        let float = Term::domain_value_of(DomainKind::Float, float_sort, text);
        Term::set(floats.clone(), vec![float], None)
    };
    let sort = Sort::simple("SomeSort");
    let wrap = Arc::new(Symbol::constructor(
        "wrap",
        vec![sort, Sort::simple("FloatSet")],
        sort,
    ));
    let pair = Arc::new(Symbol::constructor("pair", vec![sort, sort], sort));
    let (q, [(free, _), (equated, _), ..]) = constructor_contrasts(sort);
    let x = var("X", sort);
    let pattern = Term::application(Arc::clone(&pair), Vec::new(), vec![x.clone(), x]);
    for second in ["-0.0", "1.0"] {
        for (p, name) in [(free.clone(), "free"), (equated.clone(), "equated")] {
            let subject = Term::application(
                Arc::clone(&pair),
                Vec::new(),
                vec![
                    Term::application(Arc::clone(&wrap), Vec::new(), vec![p, set_of("0.0")]),
                    Term::application(
                        Arc::clone(&wrap),
                        Vec::new(),
                        vec![q.clone(), set_of(second)],
                    ),
                ],
            );
            let found = match_in_each_mode(&pattern, &subject).map(|(result, read, open)| {
                let refuted = match result {
                    MatchResult::Failed(_) => true,
                    MatchResult::Undecided(UndecidedReason::ConstructorAttribute) => false,
                    other => panic!("{name} {second}: {other:?}"),
                };
                (refuted, read, open)
            });
            let expected = if name == "equated" && second == "-0.0" {
                [
                    (true, vec![CONSTRUCTORS_UNLESS_EQUATED], None),
                    (
                        false,
                        Vec::new(),
                        Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into()),
                    ),
                ]
            } else {
                [(true, Vec::new(), None), (true, Vec::new(), None)]
            };
            assert_eq!(found, expected, "{name} {second}");
        }
    }
}

#[test]
fn enumerates_every_symbolic_map_key_selection() {
    let definition = map_definition();
    let key_variable = variable("KEY", Sort::simple("MapKey"));
    let value_variable = variable("VALUE", Sort::simple("MapValue"));
    let rest_variable = variable("REST", Sort::simple("MapSort"));
    let first_key = domain_value(Sort::simple("MapKey"), "first");
    let first_value = domain_value(Sort::simple("MapValue"), "first-value");
    let second_key = domain_value(Sort::simple("MapKey"), "second");
    let second_value = domain_value(Sort::simple("MapValue"), "second-value");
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
        vec![
            (first_key.clone(), first_value.clone()),
            (second_key.clone(), second_value.clone()),
        ],
        None,
    );

    assert_eq!(
        match_map_terms_all(
            MatchMode::Rewrite,
            &sort_graph(),
            &pattern,
            &subject,
            &Substitution::new(),
        ),
        Some(vec![
            Substitution::from([
                (key_variable.clone(), first_key.clone()),
                (
                    rest_variable.clone(),
                    Term::map(
                        definition.clone(),
                        vec![(second_key.clone(), second_value.clone())],
                        None,
                    ),
                ),
                (value_variable.clone(), first_value.clone()),
            ]),
            Substitution::from([
                (key_variable, second_key),
                (
                    rest_variable,
                    Term::map(definition, vec![(first_key, first_value)], None),
                ),
                (value_variable, second_value),
            ]),
        ])
    );
}

#[test]
fn enumerates_map_entry_permutations_without_splitting_values_from_keys() {
    let definition = map_definition();
    let first_key_variable = variable("KEY1", Sort::simple("MapKey"));
    let first_value_variable = variable("VALUE1", Sort::simple("MapValue"));
    let second_key_variable = variable("KEY2", Sort::simple("MapKey"));
    let second_value_variable = variable("VALUE2", Sort::simple("MapValue"));
    let first_key = domain_value(Sort::simple("MapKey"), "first");
    let first_value = domain_value(Sort::simple("MapValue"), "first-value");
    let second_key = domain_value(Sort::simple("MapKey"), "second");
    let second_value = domain_value(Sort::simple("MapValue"), "second-value");
    let pattern = Term::map(
        definition.clone(),
        vec![
            (
                Term::variable(first_key_variable.clone()),
                Term::variable(first_value_variable.clone()),
            ),
            (
                Term::variable(second_key_variable.clone()),
                Term::variable(second_value_variable.clone()),
            ),
        ],
        None,
    );
    let subject = Term::map(
        definition,
        vec![
            (first_key.clone(), first_value.clone()),
            (second_key.clone(), second_value.clone()),
        ],
        None,
    );

    assert_eq!(
        match_map_terms_all(
            MatchMode::Rewrite,
            &sort_graph(),
            &pattern,
            &subject,
            &Substitution::new(),
        ),
        Some(vec![
            Substitution::from([
                (first_key_variable.clone(), first_key.clone()),
                (first_value_variable.clone(), first_value.clone()),
                (second_key_variable.clone(), second_key.clone()),
                (second_value_variable.clone(), second_value.clone()),
            ]),
            Substitution::from([
                (first_key_variable, second_key),
                (first_value_variable, second_value),
                (second_key_variable, first_key),
                (second_value_variable, first_value),
            ]),
        ])
    );
}

#[test]
fn enumerates_every_symbolic_set_selection() {
    let definition = set_definition();
    let element_variable = variable("ELEMENT", Sort::simple("SetElement"));
    let rest_variable = variable("REST", Sort::simple("SetSort"));
    let first = domain_value(Sort::simple("SetElement"), "first");
    let second = domain_value(Sort::simple("SetElement"), "second");
    let pattern = Term::set(
        definition.clone(),
        vec![Term::variable(element_variable.clone())],
        Some(Term::variable(rest_variable.clone())),
    );
    let subject = Term::set(
        definition.clone(),
        vec![first.clone(), second.clone()],
        None,
    );

    assert_eq!(
        match_set_terms_all(
            MatchMode::Rewrite,
            &sort_graph(),
            &pattern,
            &subject,
            &Substitution::new(),
        ),
        Some(vec![
            Substitution::from([
                (element_variable.clone(), first.clone()),
                (
                    rest_variable.clone(),
                    Term::set(definition.clone(), vec![second.clone()], None),
                ),
            ]),
            Substitution::from([
                (element_variable, second),
                (rest_variable, Term::set(definition, vec![first], None)),
            ]),
        ])
    );
}

#[test]
fn enumerates_set_element_permutations_without_reuse() {
    let definition = set_definition();
    let first_variable = variable("FIRST", Sort::simple("SetElement"));
    let second_variable = variable("SECOND", Sort::simple("SetElement"));
    let first = domain_value(Sort::simple("SetElement"), "first");
    let second = domain_value(Sort::simple("SetElement"), "second");
    let pattern = Term::set(
        definition.clone(),
        vec![
            Term::variable(first_variable.clone()),
            Term::variable(second_variable.clone()),
        ],
        None,
    );
    let subject = Term::set(definition, vec![first.clone(), second.clone()], None);

    assert_eq!(
        match_set_terms_all(
            MatchMode::Rewrite,
            &sort_graph(),
            &pattern,
            &subject,
            &Substitution::new(),
        ),
        Some(vec![
            Substitution::from([
                (first_variable.clone(), first.clone()),
                (second_variable.clone(), second.clone()),
            ]),
            Substitution::from([(first_variable, second), (second_variable, first),]),
        ])
    );
}

/// An `as` pattern `P #as A` is the conjunction `\and(P, A)`. Under an injection `inj{Exp,KItem}`
/// it matches a value `inj{Int,KItem}(v)` of a subsort, which equals `inj{Exp,KItem}(inj{Int,Exp}
/// (v))` by injection composition, so each conjunct matches `inj{Int,Exp}(v)`; it matches exactly
/// when the bare variable `inj{Exp,KItem}(X)` does.
#[test]
fn a_conjunction_under_an_injection_matches_a_value_of_a_subsort() {
    let definition = BackendDefinition::internalize(
        &parse_definition(
            r#"[]
            module MAIN
                sort SortKItem{} []
                sort SortExp{} []
                sort SortInt{} [hasDomainValues{}()]
                symbol inj{From, To}(From) : To [sortInjection{}()]
                axiom{R} \exists{R}(Value:SortExp{},
                    \equals{SortExp{}, R}(Value:SortExp{}, inj{SortInt{}, SortExp{}}(From:SortInt{})))
                    [subsort{SortInt{}, SortExp{}}()]
                axiom{R} \exists{R}(Value:SortKItem{},
                    \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{})))
                    [subsort{SortInt{}, SortKItem{}}()]
                axiom{R} \exists{R}(Value:SortKItem{},
                    \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortExp{}, SortKItem{}}(From:SortExp{})))
                    [subsort{SortExp{}, SortKItem{}}()]
            endmodule []"#,
        )
        .unwrap(),
        "MAIN",
    )
    .unwrap();
    let subject = internal_term(
        &definition,
        r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("3"))"#,
    );
    let value = internal_term(
        &definition,
        r#"inj{SortInt{}, SortExp{}}(\dv{SortInt{}}("3"))"#,
    );
    let exp = Sort::simple("SortExp");
    for mode in [MatchMode::Rewrite, MatchMode::Evaluate] {
        let pattern = internal_term(
            &definition,
            r#"inj{SortExp{}, SortKItem{}}(\and{SortExp{}}(X:SortExp{}, Y:SortExp{}))"#,
        );
        let result = match_terms_in_definition(mode, &definition, &pattern, &subject);
        let MatchResult::Success(substitution) = result else {
            panic!("{mode:?}: {result:?}");
        };
        assert_eq!(
            substitution,
            Substitution::from([
                (variable("X", exp), value.clone()),
                (variable("Y", exp), value.clone()),
            ]),
            "{mode:?}"
        );
    }
}

/// A constructor-like pattern key that a map with constructor-like keys does not bind refutes the
/// match from the keys alone: no map of the subject's other entries, which the refutation does
/// not name, is built (no entry summarized), so the failure costs the search and not the size of
/// the subject.
#[test]
fn a_ground_key_missing_from_a_ground_map_fails_without_copying_its_other_entries() {
    const ENTRIES: u32 = 4096;
    let definition = map_definition();
    let key = |index: u32| domain_value(Sort::simple("MapKey"), &format!("{index:05}"));
    let subject = Term::map(
        definition.clone(),
        (1..=ENTRIES)
            .map(|index| (key(2 * index), domain_value(Sort::simple("MapValue"), "v")))
            .collect(),
        None,
    );
    for rest in [None, Some(var("REST", Sort::simple("MapSort")))] {
        let pattern = Term::map(
            definition.clone(),
            vec![(key(ENTRIES + 1), var("VALUE", Sort::simple("MapValue")))],
            rest,
        );
        for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
            let summarized = crate::term::items::entry_summaries_during(|| {
                assert_eq!(
                    match_terms(mode, &sort_graph(), &pattern, &subject),
                    MatchResult::Failed(FailReason::KeyNotFound(key(ENTRIES + 1))),
                    "{mode:?}"
                );
            });
            assert_eq!(
                summarized, 0,
                "{mode:?}: a map of the subject's other entries was built"
            );
        }
    }
}

/// A constructor-like pattern key that the subject does not bind syntactically is refuted only
/// when every subject key is constructor-like: a symbolic subject key may denote it, so the match
/// is not refuted, whatever the number of other ground keys beside it.
#[test]
fn a_ground_key_missing_beside_a_symbolic_subject_key_is_not_refuted() {
    let definition = map_definition();
    let key = |name: &str| domain_value(Sort::simple("MapKey"), name);
    let value = |name: &str| domain_value(Sort::simple("MapValue"), name);
    let subject = Term::map(
        definition.clone(),
        vec![
            (key("a"), value("1")),
            (var("K", Sort::simple("MapKey")), value("2")),
            (key("c"), value("3")),
        ],
        None,
    );
    for rest in [None, Some(var("REST", Sort::simple("MapSort")))] {
        let pattern = Term::map(
            definition.clone(),
            vec![(key("b"), var("VALUE", Sort::simple("MapValue")))],
            rest,
        );
        for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
            let result = match_terms(mode, &sort_graph(), &pattern, &subject);
            assert!(
                !matches!(result, MatchResult::Failed(_)),
                "{mode:?}: {result:?}"
            );
        }
    }
}

/// A ground pattern key that a subject with a map frame does not bind syntactically may be bound
/// in the frame (`FRAME := b |-> x` makes the subject an instance of the pattern), so the match is
/// not refuted.
#[test]
fn a_ground_key_missing_beside_a_subject_frame_is_not_refuted() {
    let definition = map_definition();
    let key = |name: &str| domain_value(Sort::simple("MapKey"), name);
    let subject = Term::map(
        definition.clone(),
        vec![(key("a"), domain_value(Sort::simple("MapValue"), "1"))],
        Some(var("FRAME", Sort::simple("MapSort"))),
    );
    for rest in [None, Some(var("REST", Sort::simple("MapSort")))] {
        let pattern = Term::map(
            definition.clone(),
            vec![(key("b"), var("VALUE", Sort::simple("MapValue")))],
            rest,
        );
        for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
            let result = match_terms(mode, &sort_graph(), &pattern, &subject);
            assert!(
                !matches!(result, MatchResult::Failed(_)),
                "{mode:?}: {result:?}"
            );
        }
    }
}

/// `n` ground elements of `set_definition`, `0 .. n` padded so that their order is the numbers'.
fn ground_set(n: usize) -> (Term, impl Fn(usize) -> Term) {
    let element = |index: usize| domain_value(Sort::simple("SetElement"), &format!("{index:05}"));
    let subject = Term::set(set_definition(), (0..n).map(element).collect(), None);
    (subject, element)
}

/// A pattern that names one element of an `n`-element subject set beside a rest variable binds
/// the rest to the subject's tree without that element: a removal, which summarizes only the
/// elements of the nodes it rebuilds on one path (at most `2B`, in a leaf and the sibling it may
/// be merged with), not the `n - 1` elements of a set built anew from a copy.
#[test]
fn matching_one_element_of_a_set_binds_the_rest_to_one_removal_from_the_subject() {
    const ELEMENTS: usize = 4096;
    let (subject, element) = ground_set(ELEMENTS);
    let TermKind::Set {
        elements: subject_elements,
        ..
    } = subject.kind()
    else {
        unreachable!()
    };
    let rest = variable("REST", Sort::simple("SetSort"));
    let bound = 2 * crate::term::chunked::DEFAULT_BRANCHING;
    for index in [0, ELEMENTS / 2, ELEMENTS - 1] {
        let pattern = Term::set(
            set_definition(),
            vec![element(index)],
            Some(Term::variable(rest.clone())),
        );
        let mut result = None;
        let summarized = crate::term::items::element_summaries_during(|| {
            result = Some(match_terms(
                MatchMode::Rewrite,
                &sort_graph(),
                &pattern,
                &subject,
            ));
        });
        assert!(
            summarized <= bound,
            "element {index}: {summarized} element summaries, bound {bound}"
        );
        let expected =
            Term::set_of_items(set_definition(), subject_elements.remove_at(index).0, None);
        assert_eq!(
            result,
            Some(MatchResult::Success(Substitution::from([(
                rest.clone(),
                expected
            )]))),
            "element {index}"
        );
    }
}

fn list_definition() -> Arc<crate::term::ListDefinition> {
    Arc::new(crate::term::ListDefinition {
        symbols: collection_symbols("list"),
        element_sort: Sort::simple("ListElement"),
        list_sort: "ListSort".into(),
        set_kind: crate::term::SetSortKind::Library,
    })
}

/// The heads (or tails) tree of a list term.
fn list_parts(
    list: &Term,
) -> (
    crate::term::Items<Term>,
    Option<(Term, crate::term::Items<Term>)>,
) {
    let TermKind::List { heads, rest, .. } = list.kind() else {
        panic!("a list: {list:?}");
    };
    (heads.clone(), rest.clone())
}

/// Patterns that name items at the ends of a long subject list beside a rest variable bind the
/// rest to the subject's trees cut where those items end: a cut summarizes only the items of the
/// leaves it rebuilds (a leaf and the neighbour it may be merged with, at most `2B`, per cut),
/// not the items of a list built anew from a copy. The subject may itself be open: the rest then
/// holds the subject's opaque middle between the cut heads and its tails.
#[test]
fn matching_items_at_the_ends_of_a_list_binds_the_rest_to_a_cut_of_the_subject() {
    const ITEMS: usize = 4096;
    let item = |index: usize| domain_value(Sort::simple("ListElement"), &index.to_string());
    let items = |range: std::ops::Range<usize>| range.map(item).collect::<Vec<_>>();
    let rest = variable("REST", Sort::simple("ListSort"));
    let first = variable("FIRST", Sort::simple("ListElement"));
    let last = variable("LAST", Sort::simple("ListElement"));
    let middle = var("MIDDLE", Sort::simple("ListSort"));
    let closed = Term::list(list_definition(), items(0..ITEMS), None);
    let open = Term::list(
        list_definition(),
        items(0..ITEMS),
        Some((middle.clone(), items(ITEMS..2 * ITEMS))),
    );
    let (heads, _) = list_parts(&closed);
    let pattern = |heads: Vec<Term>, tails: Vec<Term>| {
        Term::list(
            list_definition(),
            heads,
            Some((Term::variable(rest.clone()), tails)),
        )
    };
    let first_item = || vec![Term::variable(first.clone())];
    let last_item = || vec![Term::variable(last.clone())];
    let from_list = |heads, rest| Term::list_of_items(list_definition(), heads, rest);
    let (open_heads, open_rest) = list_parts(&open);
    let (_, open_tails) = open_rest.expect("an open list");
    let cases = [
        (
            "ListItem(FIRST) REST",
            pattern(first_item(), vec![]),
            &closed,
            1,
            vec![
                (first.clone(), item(0)),
                (rest.clone(), from_list(heads.split_at(1).1, None)),
            ],
        ),
        (
            "REST ListItem(LAST)",
            pattern(vec![], last_item()),
            &closed,
            1,
            vec![
                (last.clone(), item(ITEMS - 1)),
                (rest.clone(), from_list(heads.split_at(ITEMS - 1).0, None)),
            ],
        ),
        (
            "ListItem(FIRST) REST ListItem(LAST)",
            pattern(first_item(), last_item()),
            &closed,
            2,
            vec![
                (first.clone(), item(0)),
                (last.clone(), item(ITEMS - 1)),
                (
                    rest.clone(),
                    from_list(heads.split_at(1).1.split_at(ITEMS - 2).0, None),
                ),
            ],
        ),
        (
            "ListItem(FIRST) REST on an open subject",
            pattern(first_item(), vec![]),
            &open,
            1,
            vec![
                (first.clone(), item(0)),
                (
                    rest.clone(),
                    from_list(
                        open_heads.split_at(1).1,
                        Some((middle.clone(), open_tails.clone())),
                    ),
                ),
            ],
        ),
        (
            "REST ListItem(LAST) on an open subject",
            pattern(vec![], last_item()),
            &open,
            1,
            vec![
                (last.clone(), item(2 * ITEMS - 1)),
                (
                    rest.clone(),
                    from_list(
                        open_heads.clone(),
                        Some((middle.clone(), open_tails.split_at(ITEMS - 1).0)),
                    ),
                ),
            ],
        ),
    ];
    let leaf = crate::term::chunked::DEFAULT_BRANCHING;
    for (shape, pattern, subject, cuts, expected) in cases {
        let mut result = None;
        let summarized = crate::term::items::element_summaries_during(|| {
            result = Some(match_terms(
                MatchMode::Rewrite,
                &sort_graph(),
                &pattern,
                subject,
            ));
        });
        assert!(
            summarized <= cuts * 2 * leaf,
            "{shape}: {summarized} item summaries for {cuts} cuts"
        );
        assert_eq!(
            result,
            Some(MatchResult::Success(Substitution::from_iter(expected))),
            "{shape}"
        );
    }
}

/// The collection solver narrows a subject frame against a long closed pattern list to the
/// pattern's items between the subject's heads and tails, cut from the pattern's tree: at most
/// `2B` item summaries per cut, whatever the list's length.
#[test]
fn narrowing_a_list_frame_against_a_long_list_cuts_the_closed_side() {
    const ITEMS: usize = 4096;
    let definition = collection_definition();
    let small = internal_term(
        &definition,
        r#"listConcat{}(listItem{}(\dv{SortElement{}}("0")), listItem{}(\dv{SortElement{}}("1")))"#,
    );
    let TermKind::List {
        definition: list, ..
    } = small.kind()
    else {
        panic!("a list: {small:?}");
    };
    let item = |index: usize| domain_value(Sort::simple("SortElement"), &index.to_string());
    let pattern = Term::list(list.clone(), (0..ITEMS).map(item).collect(), None);
    let frame = variable("FRAME", Sort::simple("SortList"));
    let subject = Term::list(
        list.clone(),
        vec![item(0)],
        Some((Term::variable(frame.clone()), vec![item(ITEMS - 1)])),
    );
    let (heads, _) = list_parts(&pattern);
    let expected = Term::list_of_items(
        list.clone(),
        heads.split_at(1).1.split_at(ITEMS - 2).0,
        None,
    );
    let mut solutions = None;
    let summarized = crate::term::items::element_summaries_during(|| {
        solutions = Some(solve_with_test_frames(
            &definition,
            &[(pattern.clone(), subject.clone())],
        ));
    });
    let leaf = crate::term::chunked::DEFAULT_BRANCHING;
    assert!(
        summarized <= 2 * 2 * leaf,
        "{summarized} item summaries for two cuts"
    );
    let solutions = solutions
        .flatten()
        .expect("a subject frame against a closed list is narrowable");
    assert_eq!(solutions.len(), 1, "{solutions:?}");
    assert_eq!(
        solutions[0].matched.substitution().get(&frame),
        Some(&expected),
        "{solutions:?}"
    );
}

/// A constructor-like pattern element that a set of constructor-like elements does not hold
/// refutes the match from the elements' summary alone: no set of the subject's other elements is
/// built (no element summarized), so the failure costs the search and not the size of the
/// subject.
#[test]
fn a_ground_element_missing_from_a_ground_set_fails_without_copying_its_other_elements() {
    const ELEMENTS: usize = 4096;
    let (subject, element) = ground_set(ELEMENTS);
    for rest in [None, Some(var("REST", Sort::simple("SetSort")))] {
        let pattern = Term::set(set_definition(), vec![element(ELEMENTS + 1)], rest);
        for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
            let summarized = crate::term::items::element_summaries_during(|| {
                assert_eq!(
                    match_terms(mode, &sort_graph(), &pattern, &subject),
                    MatchResult::Failed(FailReason::KeyNotFound(element(ELEMENTS + 1))),
                    "{mode:?}"
                );
            });
            assert_eq!(
                summarized, 0,
                "{mode:?}: a set of the subject's other elements was built"
            );
        }
    }
}

/// A constructor-like pattern element that the subject does not hold syntactically is refuted
/// only when every subject element is constructor-like and the subject has no rest: a symbolic
/// subject element may denote it, and so may a subject rest.
#[test]
fn a_ground_element_missing_beside_a_symbolic_element_or_a_subject_rest_is_not_refuted() {
    let element = |name: &str| domain_value(Sort::simple("SetElement"), name);
    for (subject_elements, subject_rest) in [
        (
            vec![
                element("a"),
                var("E", Sort::simple("SetElement")),
                element("c"),
            ],
            None,
        ),
        (
            vec![element("a"), element("c")],
            Some(var("FRAME", Sort::simple("SetSort"))),
        ),
    ] {
        let subject = Term::set(set_definition(), subject_elements, subject_rest);
        for rest in [None, Some(var("REST", Sort::simple("SetSort")))] {
            let pattern = Term::set(set_definition(), vec![element("b")], rest);
            for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
                let result = match_terms(mode, &sort_graph(), &pattern, &subject);
                assert!(
                    !matches!(result, MatchResult::Failed(_)),
                    "{mode:?} on {subject:?}: {result:?}"
                );
            }
        }
    }
}

/// Each candidate the collection solver tries for a symbolic pattern element against an
/// `n`-element closed subject binds the pattern's rest to the subject's tree without that
/// element: one removal per candidate, which summarizes at most `2B` elements, not a copy of
/// the other `n - 1`.
#[test]
fn each_candidate_frame_of_a_symbolic_element_is_one_removal_from_the_subject() {
    const ELEMENTS: usize = 1024;
    let definition = collection_definition();
    let one = internal_term(&definition, r#"setItem{}(\dv{SortElement{}}("0"))"#);
    let TermKind::Set {
        definition: set, ..
    } = one.kind()
    else {
        panic!("a set item should internalize as a set");
    };
    let element = |index: usize| {
        internal_term(
            &definition,
            &format!(r#"\dv{{SortElement{{}}}}("{index:05}")"#),
        )
    };
    let subject = Term::set(set.clone(), (0..ELEMENTS).map(element).collect(), None);
    let pattern = internal_term(
        &definition,
        "setConcat{}(setItem{}(ELEMENT:SortElement{}), REST:SortSet{})",
    );
    let mut solutions = None;
    // At `collection_definition`'s Set sort the candidates are all the solutions only under
    // `hook-carries` ([`solve_taking_hook_carries`]).
    let summarized = crate::term::items::element_summaries_during(|| {
        solutions = taking_hook_carries(|| {
            solve_with_test_frames(&definition, &[(pattern, subject.clone())])
        });
    });
    let solutions = solutions.expect("a closed subject set is decided");
    assert_eq!(solutions.len(), ELEMENTS);
    let bound = ELEMENTS * 2 * crate::term::chunked::DEFAULT_BRANCHING;
    assert!(
        summarized <= bound,
        "{summarized} element summaries for {ELEMENTS} candidates, bound {bound}"
    );
    let TermKind::Set {
        elements: subject_elements,
        ..
    } = subject.kind()
    else {
        unreachable!()
    };
    let rest = Variable::new("REST", Sort::simple("SortSet"));
    let element_variable = Variable::new("ELEMENT", Sort::simple("SortElement"));
    for solution in &solutions {
        let substitution = solution.matched.substitution();
        let bound_element = substitution
            .get(&element_variable)
            .expect("ELEMENT is bound");
        let index = subject_elements
            .search(bound_element)
            .expect("ELEMENT is bound to a subject element");
        let expected = Term::set_of_items(set.clone(), subject_elements.remove_at(index).0, None);
        assert_eq!(
            substitution.get(&rest),
            Some(&expected),
            "ELEMENT = {bound_element:?}"
        );
    }
}

/// A set of the constructor terms `wrap(K)`, whose elements a pattern can alias, a constructor
/// pairing one with such a set, and a map between such terms, keyed like a `multiplicity="*"`
/// cell's instances by a part of their values, with a constructor pairing a key with such a map.
/// Keys hooked `STRING.String`, as in [`collection_definition`]. Its constructors carry
/// kompile's written no-confusion sentences (F2 pairwise apart, F3 each injective), so telling
/// `wrap(2)` from `wrap(4)` reads no `constructor{}()` meaning (kk:t396).
fn wrapped_collections_definition() -> BackendDefinition {
    let syntax = parse_definition(
        r#"[]
        module MAIN
            hooked-sort SortKey{} [hook{}("STRING.String"), hasDomainValues{}()]
            sort SortWrapped{} []
            hooked-sort SortWrappedSet{}
                [hook{}("SET.Set"), unit{}(wrappedSetUnit{}()), element{}(wrappedSetItem{}()), concat{}(wrappedSetConcat{}())]
            hooked-symbol wrappedSetUnit{}() : SortWrappedSet{} [function{}(), total{}(), hook{}("SET.unit")]
            hooked-symbol wrappedSetItem{}(SortWrapped{}) : SortWrappedSet{} [function{}(), total{}(), hook{}("SET.element")]
            hooked-symbol wrappedSetConcat{}(SortWrappedSet{}, SortWrappedSet{}) : SortWrappedSet{} [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
            symbol wrap{}(SortKey{}) : SortWrapped{} [constructor{}(), functional{}()]
            symbol pairOf{}(SortWrapped{}, SortWrappedSet{}) : SortWrapped{} [constructor{}(), functional{}()]
            hooked-sort SortWrappedMap{}
                [hook{}("MAP.Map"), unit{}(wrappedMapUnit{}()), element{}(wrappedMapItem{}()), concat{}(wrappedMapConcat{}())]
            hooked-symbol wrappedMapUnit{}() : SortWrappedMap{} [function{}(), total{}(), hook{}("MAP.unit")]
            hooked-symbol wrappedMapItem{}(SortWrapped{}, SortWrapped{}) : SortWrappedMap{} [function{}(), total{}(), hook{}("MAP.element")]
            hooked-symbol wrappedMapConcat{}(SortWrappedMap{}, SortWrappedMap{}) : SortWrappedMap{} [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
            symbol keyedMap{}(SortKey{}, SortWrappedMap{}) : SortWrapped{} [constructor{}(), functional{}()]
            axiom{R} \not{SortWrapped{}}(\and{SortWrapped{}}(wrap{}(X0:SortKey{}), pairOf{}(Y0:SortWrapped{}, Y1:SortWrappedSet{}))) [constructor{}()]
            axiom{R} \not{SortWrapped{}}(\and{SortWrapped{}}(wrap{}(X0:SortKey{}), keyedMap{}(Y0:SortKey{}, Y1:SortWrappedMap{}))) [constructor{}()]
            axiom{R} \not{SortWrapped{}}(\and{SortWrapped{}}(pairOf{}(X0:SortWrapped{}, X1:SortWrappedSet{}), keyedMap{}(Y0:SortKey{}, Y1:SortWrappedMap{}))) [constructor{}()]
            axiom{R} \implies{SortWrapped{}}(\and{SortWrapped{}}(wrap{}(X0:SortKey{}), wrap{}(Y0:SortKey{})), wrap{}(\and{SortKey{}}(X0:SortKey{}, Y0:SortKey{}))) [constructor{}()]
            axiom{R} \implies{SortWrapped{}}(\and{SortWrapped{}}(pairOf{}(X0:SortWrapped{}, X1:SortWrappedSet{}), pairOf{}(Y0:SortWrapped{}, Y1:SortWrappedSet{})), pairOf{}(\and{SortWrapped{}}(X0:SortWrapped{}, Y0:SortWrapped{}), \and{SortWrappedSet{}}(X1:SortWrappedSet{}, Y1:SortWrappedSet{}))) [constructor{}()]
            axiom{R} \implies{SortWrapped{}}(\and{SortWrapped{}}(keyedMap{}(X0:SortKey{}, X1:SortWrappedMap{}), keyedMap{}(Y0:SortKey{}, Y1:SortWrappedMap{})), keyedMap{}(\and{SortKey{}}(X0:SortKey{}, Y0:SortKey{}), \and{SortWrappedMap{}}(X1:SortWrappedMap{}, Y1:SortWrappedMap{}))) [constructor{}()]
        endmodule []"#,
    )
    .expect("wrapped collections definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
        .expect("wrapped collections definition should internalize")
}

/// Whether `term` holds a conjunction of two terms anywhere.
fn holds_a_conjunction(term: &Term) -> bool {
    match term.kind() {
        TermKind::And(..) => true,
        TermKind::Application { arguments, .. } => arguments.iter().any(holds_a_conjunction),
        TermKind::Injection { term, .. } => holds_a_conjunction(term),
        TermKind::Set { elements, rest, .. } => {
            elements.iter().any(holds_a_conjunction)
                || rest.as_ref().is_some_and(holds_a_conjunction)
        }
        TermKind::Map { entries, rest, .. } => {
            entries
                .iter()
                .any(|(key, value)| holds_a_conjunction(key) || holds_a_conjunction(value))
                || rest.as_ref().is_some_and(holds_a_conjunction)
        }
        _ => false,
    }
}

/// An alias `P #as A` of a set element, `\and(P, A)`, is the element `P` matches with `A`
/// bound to it. Against several subject elements the set goes to the collection solver as the
/// set holding `P`, with `A` bound to `P`, so each solution binds `A` to the element `P` takes
/// there and no conjunction is left in the deferred pair for a condition to carry.
#[test]
fn an_aliased_set_element_among_several_binds_its_alias_to_each_element_its_pattern_takes() {
    let definition = wrapped_collections_definition();
    let pattern = internal_term(
        &definition,
        r#"wrappedSetConcat{}(wrappedSetItem{}(\and{SortWrapped{}}(wrap{}(K:SortKey{}), A:SortWrapped{})), REST:SortWrappedSet{})"#,
    );
    let subject = internal_term(
        &definition,
        r#"wrappedSetConcat{}(wrappedSetItem{}(wrap{}(\dv{SortKey{}}("1"))), wrappedSetConcat{}(wrappedSetItem{}(wrap{}(\dv{SortKey{}}("2"))), wrappedSetItem{}(wrap{}(\dv{SortKey{}}("3")))))"#,
    );
    let MatchResult::Indeterminate {
        substitution,
        remainder,
    } = match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject)
    else {
        panic!("a symbolic element among three is left to the collection solver");
    };
    assert!(
        remainder
            .iter()
            .all(|(pattern, _)| !holds_a_conjunction(pattern)),
        "{remainder:?}"
    );
    // `SortWrappedSet` declares its element at `SortWrapped`: no library Set, so the solutions
    // are all of them only under `hook-carries` ([`solve_taking_hook_carries`]).
    let solve = || {
        solve_collection_pairs_in_definition(
            MatchMode::Rewrite,
            &definition,
            substitution.clone(),
            &remainder,
            None,
        )
    };
    assert_eq!(solve(), None);
    let solutions = taking_hook_carries(solve).expect("a closed subject set is decidable");
    let alias = variable("A", Sort::simple("SortWrapped"));
    let key = variable("K", Sort::simple("SortKey"));
    let aliased = internal_term(&definition, "wrap{}(K:SortKey{})");
    let mut taken = solutions
        .iter()
        .map(|solution| {
            let substitution = solution.matched.substitution();
            assert_eq!(
                substitution.get(&alias),
                Some(&crate::substitution::substitute(&aliased, substitution)),
                "{substitution:?}"
            );
            substitution[&key].clone()
        })
        .collect::<Vec<_>>();
    taken.sort();
    let keys = ["1", "2", "3"]
        .map(|key| internal_term(&definition, &format!(r#"\dv{{SortKey{{}}}}("{key}")"#)));
    assert_eq!(taken, keys);
}

/// When the alias's variable is bound before its set is matched, the element is that value,
/// which the aliased pattern must match: the set holding it is matched as one holding the
/// value, without a deferred conjunction. Binding the frame to the subject's other elements
/// reads them as distinct, none in the frame: at `SortWrappedSet`, no library Set, the reading
/// `hook-carries` ([`solve_taking_hook_carries`]). A bound value no subject element is refutes
/// the match only under that reading too, since the frame beside it may hold it again, an
/// overlap whose value the reading `rest` leaves to the interpretation: a strict scope stops at
/// the point (`matching::collections::element_held_by_no_subject_element`).
#[test]
fn an_aliased_set_element_whose_alias_is_bound_is_the_bound_value() {
    let definition = wrapped_collections_definition();
    let pattern = internal_term(
        &definition,
        r#"pairOf{}(A:SortWrapped{}, wrappedSetConcat{}(wrappedSetItem{}(\and{SortWrapped{}}(wrap{}(K:SortKey{}), A:SortWrapped{})), REST:SortWrappedSet{}))"#,
    );
    let subject = |given: &str| {
        internal_term(
            &definition,
            &format!(
                r#"pairOf{{}}(wrap{{}}(\dv{{SortKey{{}}}}("{given}")), wrappedSetConcat{{}}(wrappedSetItem{{}}(wrap{{}}(\dv{{SortKey{{}}}}("1"))), wrappedSetConcat{{}}(wrappedSetItem{{}}(wrap{{}}(\dv{{SortKey{{}}}}("2"))), wrappedSetItem{{}}(wrap{{}}(\dv{{SortKey{{}}}}("3"))))))"#
            ),
        )
    };
    let MatchResult::Success(substitution) = taking_hook_carries(|| {
        match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject("2"))
    }) else {
        panic!("the bound value is found among the subject's elements");
    };
    assert_eq!(
        substitution.get(&variable("K", Sort::simple("SortKey"))),
        Some(&internal_term(&definition, r#"\dv{SortKey{}}("2")"#))
    );
    assert_eq!(
        substitution.get(&variable("REST", Sort::simple("SortWrappedSet"))),
        Some(&internal_term(
            &definition,
            r#"wrappedSetConcat{}(wrappedSetItem{}(wrap{}(\dv{SortKey{}}("1"))), wrappedSetItem{}(wrap{}(\dv{SortKey{}}("3"))))"#
        ))
    );
    let missing = internal_term(&definition, r#"wrap{}(\dv{SortKey{}}("4"))"#);
    let refuted = taking_hook_carries(|| {
        match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject("4"))
    });
    assert!(
        matches!(&refuted, MatchResult::Failed(FailReason::KeyNotFound(key)) if *key == missing),
        "{refuted:?}"
    );
    let scope = crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Strict);
    let withheld =
        match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject("4"));
    assert!(
        matches!(&withheld, MatchResult::Indeterminate { .. }),
        "{withheld:?}"
    );
    assert_eq!(scope.readings(), []);
    assert_eq!(
        scope.opened(),
        Some(crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT.into())
    );
}

/// The wrapped map `{wrap(1) |-> wrap-value(1), wrap(2) |-> ..., wrap(3) |-> ...}`, each value
/// built by `value` from its key's number, as a KORE pattern.
fn three_wrapped_entries(value: impl Fn(&str) -> String) -> String {
    let entry = |key: &str| {
        format!(
            r#"wrappedMapItem{{}}(wrap{{}}(\dv{{SortKey{{}}}}("{key}")), {})"#,
            value(key)
        )
    };
    format!(
        "wrappedMapConcat{{}}({}, wrappedMapConcat{{}}({}, {}))",
        entry("1"),
        entry("2"),
        entry("3")
    )
}

/// An aliased map key `\and(P, K)`, as a `multiplicity="*"` cell's key cell aliased in its
/// instance's pattern, is the key `P` matches with `K` bound to it: with `P` ground under the
/// substitution it is sought as `P` among the subject's keys, so the match succeeds with `K`
/// the key found, or fails when no key is `P`, with no pair left to the collection solver.
#[test]
fn an_aliased_map_key_is_sought_as_the_pattern_it_aliases() {
    let definition = wrapped_collections_definition();
    let pattern = internal_term(
        &definition,
        r#"keyedMap{}(I:SortKey{}, wrappedMapConcat{}(wrappedMapItem{}(\and{SortWrapped{}}(wrap{}(I:SortKey{}), K:SortWrapped{}), V:SortWrapped{}), REST:SortWrappedMap{}))"#,
    );
    let entries = three_wrapped_entries(|key| format!(r#"wrap{{}}(\dv{{SortKey{{}}}}("{key}0"))"#));
    let subject = |given: &str| {
        internal_term(
            &definition,
            &format!(r#"keyedMap{{}}(\dv{{SortKey{{}}}}("{given}"), {entries})"#),
        )
    };
    let MatchResult::Success(substitution) =
        match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject("2"))
    else {
        panic!("the aliased key is found among the subject's keys");
    };
    let wrapped = |key: &str| {
        internal_term(
            &definition,
            &format!(r#"wrap{{}}(\dv{{SortKey{{}}}}("{key}"))"#),
        )
    };
    let wrapped_sort = Sort::simple("SortWrapped");
    assert_eq!(
        substitution.get(&variable("K", wrapped_sort)),
        Some(&wrapped("2"))
    );
    assert_eq!(
        substitution.get(&variable("V", wrapped_sort)),
        Some(&wrapped("20"))
    );
    assert_eq!(
        substitution.get(&variable("REST", Sort::simple("SortWrappedMap"))),
        Some(&internal_term(
            &definition,
            r#"wrappedMapConcat{}(wrappedMapItem{}(wrap{}(\dv{SortKey{}}("1")), wrap{}(\dv{SortKey{}}("10"))), wrappedMapItem{}(wrap{}(\dv{SortKey{}}("3")), wrap{}(\dv{SortKey{}}("30"))))"#
        ))
    );
    assert!(matches!(
        match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject("4")),
        MatchResult::Failed(_)
    ));
}

/// An aliased map key whose pattern is symbolic, `\and(wrap(I), K)`, with the same alias inside
/// the entry's aliased value, `\and(pairOf(\and(wrap(I), K), S), A)` (a `multiplicity="*"` cell
/// instance read through an alias, its key cell aliased inside it): against several entries the
/// map goes to the collection solver with each alias read as its pattern, its variable bound to
/// that pattern, so no conjunction is left for a condition to carry and each solution binds `K`
/// and `A` to the key and the value of the entry it takes.
#[test]
fn an_aliased_map_key_among_several_binds_its_aliases_to_each_entry_its_pattern_takes() {
    let definition = wrapped_collections_definition();
    let pattern = internal_term(
        &definition,
        r#"wrappedMapConcat{}(wrappedMapItem{}(\and{SortWrapped{}}(wrap{}(I:SortKey{}), K:SortWrapped{}), \and{SortWrapped{}}(pairOf{}(\and{SortWrapped{}}(wrap{}(I:SortKey{}), K:SortWrapped{}), S:SortWrappedSet{}), A:SortWrapped{})), REST:SortWrappedMap{})"#,
    );
    let subject = internal_term(
        &definition,
        &three_wrapped_entries(|key| {
            format!(r#"pairOf{{}}(wrap{{}}(\dv{{SortKey{{}}}}("{key}")), wrappedSetUnit{{}}())"#)
        }),
    );
    let MatchResult::Indeterminate {
        substitution,
        remainder,
    } = match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject)
    else {
        panic!("a symbolic key among three is left to the collection solver");
    };
    assert!(
        remainder
            .iter()
            .all(|(pattern, _)| !holds_a_conjunction(pattern)),
        "{remainder:?}"
    );
    let solutions = solve_collection_pairs_in_definition(
        MatchMode::Rewrite,
        &definition,
        substitution,
        &remainder,
        None,
    )
    .expect("a closed subject map is decidable");
    let wrapped_sort = Sort::simple("SortWrapped");
    let key_pattern = internal_term(&definition, "wrap{}(I:SortKey{})");
    let value_pattern = internal_term(
        &definition,
        "pairOf{}(wrap{}(I:SortKey{}), S:SortWrappedSet{})",
    );
    let mut taken = solutions
        .iter()
        .map(|solution| {
            let substitution = solution.matched.substitution();
            let instance = |term: &Term| crate::substitution::substitute(term, substitution);
            assert_eq!(
                substitution.get(&variable("K", wrapped_sort)),
                Some(&instance(&key_pattern)),
                "{substitution:?}"
            );
            assert_eq!(
                substitution.get(&variable("A", wrapped_sort)),
                Some(&instance(&value_pattern)),
                "{substitution:?}"
            );
            substitution[&variable("I", Sort::simple("SortKey"))].clone()
        })
        .collect::<Vec<_>>();
    taken.sort();
    let keys = ["1", "2", "3"]
        .map(|key| internal_term(&definition, &format!(r#"\dv{{SortKey{{}}}}("{key}")"#)));
    assert_eq!(taken, keys);
}

/// An alias inside an aliased set element, `\and(pairOf(\and(wrap(I), K), S), A)` (a
/// `multiplicity="*"` cell instance read through an alias, its key cell aliased inside it): against
/// several elements the set goes to the collection solver with each alias read as its pattern,
/// so neither the deferred set nor the value of `A` holds a conjunction, and each solution binds
/// `K` and `A` to the parts of the element it takes.
#[test]
fn an_alias_inside_an_aliased_set_element_is_read_as_its_pattern() {
    let definition = wrapped_collections_definition();
    let pattern = internal_term(
        &definition,
        r#"wrappedSetConcat{}(wrappedSetItem{}(\and{SortWrapped{}}(pairOf{}(\and{SortWrapped{}}(wrap{}(I:SortKey{}), K:SortWrapped{}), S:SortWrappedSet{}), A:SortWrapped{})), REST:SortWrappedSet{})"#,
    );
    let element = |key: &str| {
        format!(
            r#"wrappedSetItem{{}}(pairOf{{}}(wrap{{}}(\dv{{SortKey{{}}}}("{key}")), wrappedSetUnit{{}}()))"#
        )
    };
    let subject = internal_term(
        &definition,
        &format!(
            "wrappedSetConcat{{}}({}, wrappedSetConcat{{}}({}, {}))",
            element("1"),
            element("2"),
            element("3")
        ),
    );
    let MatchResult::Indeterminate {
        substitution,
        remainder,
    } = match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject)
    else {
        panic!("a symbolic element among three is left to the collection solver");
    };
    assert!(
        remainder
            .iter()
            .all(|(pattern, _)| !holds_a_conjunction(pattern)),
        "{remainder:?}"
    );
    // `SortWrappedSet` declares its element at `SortWrapped`: no library Set, so the solutions
    // are all of them only under `hook-carries` ([`solve_taking_hook_carries`]).
    let solve = || {
        solve_collection_pairs_in_definition(
            MatchMode::Rewrite,
            &definition,
            substitution.clone(),
            &remainder,
            None,
        )
    };
    assert_eq!(solve(), None);
    let solutions = taking_hook_carries(solve).expect("a closed subject set is decidable");
    let wrapped_sort = Sort::simple("SortWrapped");
    let key_pattern = internal_term(&definition, "wrap{}(I:SortKey{})");
    let element_pattern = internal_term(
        &definition,
        "pairOf{}(wrap{}(I:SortKey{}), S:SortWrappedSet{})",
    );
    let mut taken = solutions
        .iter()
        .map(|solution| {
            let substitution = solution.matched.substitution();
            let instance = |term: &Term| crate::substitution::substitute(term, substitution);
            assert_eq!(
                substitution.get(&variable("K", wrapped_sort)),
                Some(&instance(&key_pattern)),
                "{substitution:?}"
            );
            assert_eq!(
                substitution.get(&variable("A", wrapped_sort)),
                Some(&instance(&element_pattern)),
                "{substitution:?}"
            );
            substitution[&variable("I", Sort::simple("SortKey"))].clone()
        })
        .collect::<Vec<_>>();
    taken.sort();
    let keys = ["1", "2", "3"]
        .map(|key| internal_term(&definition, &format!(r#"\dv{{SortKey{{}}}}("{key}")"#)));
    assert_eq!(taken, keys);
}

/// The set of `collection_definition` concatenating `parts` (each a KORE set term).
fn concat_set(definition: &BackendDefinition, parts: &[&str]) -> Term {
    let source = parts
        .iter()
        .rev()
        .fold(None, |right: Option<String>, part| {
            Some(match right {
                None => (*part).to_owned(),
                Some(right) => format!("setConcat{{}}({part}, {right})"),
            })
        })
        .unwrap_or_else(|| "setUnit{}()".to_owned());
    internal_term(definition, &source)
}

/// Set concatenation is associative and commutative with unit `.Set`, so free parts beside an
/// item are one part: the first keeps the place of all of them and the others are empty, in a
/// set and in a map alike.
#[test]
fn free_set_and_map_parts_merge_into_the_first() {
    let definition = collection_definition();
    let set = Sort::simple("SortSet");
    let b = r#"setItem{}(\dv{SortElement{}}("b"))"#;
    let pattern = concat_set(
        &definition,
        &["A:SortSet{}", b, "B:SortSet{}", "C:SortSet{}"],
    );
    let empty = concat_set(&definition, &[]);
    assert_eq!(
        merge_free_parts(&pattern, |_| true),
        Some((
            concat_set(&definition, &[b, "A:SortSet{}"]),
            vec![
                (variable("B", set), empty.clone()),
                (variable("C", set), empty.clone()),
            ],
        )),
    );
    // With no item, the merged parts leave the first part alone.
    let parts = concat_set(&definition, &["A:SortSet{}", "B:SortSet{}"]);
    assert_eq!(
        merge_free_parts(&parts, |_| true),
        Some((var("A", set), vec![(variable("B", set), empty)],)),
    );

    let map = Sort::simple("SortMap");
    let entry = r#"mapItem{}(\dv{SortKey{}}("k"), \dv{SortValue{}}("v"))"#;
    let pattern = internal_term(
        &definition,
        &format!("mapConcat{{}}(M:SortMap{{}}, mapConcat{{}}({entry}, N:SortMap{{}}))"),
    );
    assert_eq!(
        merge_free_parts(&pattern, |_| true),
        Some((
            internal_term(
                &definition,
                &format!("mapConcat{{}}({entry}, M:SortMap{{}})")
            ),
            vec![(
                variable("N", map),
                internal_term(&definition, "mapUnit{}()")
            )],
        )),
    );
}

/// A current set or map of items alone is defined on each instance, so its items are pairwise
/// distinct: a destination item is one of them, each placement is one branch of term equations,
/// and the destination's part holds the items no destination item took. A placement whose match
/// fails (`b` on `c`) has no branch; with two undecided current items there are two.
#[test]
fn a_destination_item_against_current_items_alone_has_a_branch_per_placement() {
    let definition = collection_definition();
    let set = Sort::simple("SortSet");
    let element = Sort::simple("SortElement");
    let b = r#"setItem{}(\dv{SortElement{}}("b"))"#;
    let c = r#"setItem{}(\dv{SortElement{}}("c"))"#;
    let pattern = concat_set(&definition, &[b, "A:SortSet{}"]);
    let a = var("A", set);
    let x = var("X", element);
    let y = var("Y", element);

    // One undecided current item: the destination item is `X`.
    let subject = concat_set(&definition, &["setItem{}(X:SortElement{})", c]);
    assert_eq!(
        expand_implication_remainders(
            &definition,
            &Substitution::new(),
            &[(pattern.clone(), subject)],
        ),
        Some(vec![vec![
            (element_value("b"), x.clone()),
            (a.clone(), concat_set(&definition, &[c])),
        ]]),
    );

    // Two: `X` or `Y`, the other one left for the part.
    let subject = concat_set(
        &definition,
        &["setItem{}(X:SortElement{})", "setItem{}(Y:SortElement{})"],
    );
    let mut expected = vec![
        vec![
            (element_value("b"), x.clone()),
            (
                a.clone(),
                concat_set(&definition, &["setItem{}(Y:SortElement{})"]),
            ),
        ],
        vec![
            (element_value("b"), y.clone()),
            (
                a.clone(),
                concat_set(&definition, &["setItem{}(X:SortElement{})"]),
            ),
        ],
    ];
    expected.sort();
    assert_eq!(
        expand_implication_remainders(&definition, &Substitution::new(), &[(pattern, subject)]),
        Some(expected),
    );

    // A destination item identical to a current one is that one; without a part, no current
    // item may be left, so a closed destination with fewer items has no branch.
    let pattern = concat_set(&definition, &[b, "setItem{}(Z:SortElement{})"]);
    let subject = concat_set(&definition, &[b, "setItem{}(X:SortElement{})"]);
    assert_eq!(
        expand_implication_remainders(&definition, &Substitution::new(), &[(pattern, subject)]),
        Some(vec![vec![(var("Z", element), x.clone())]]),
    );
    let subject = concat_set(&definition, &["setItem{}(X:SortElement{})", c]);
    assert_eq!(
        expand_implication_remainders(
            &definition,
            &Substitution::new(),
            &[(concat_set(&definition, &[b]), subject)],
        ),
        Some(Vec::new()),
    );

    // A map entry: its key and its value.
    let pattern = internal_term(
        &definition,
        r#"mapConcat{}(mapItem{}(\dv{SortKey{}}("k"), \dv{SortValue{}}("v")), M:SortMap{})"#,
    );
    let subject = internal_term(&definition, "mapItem{}(K:SortKey{}, V:SortValue{})");
    assert_eq!(
        expand_implication_remainders(&definition, &Substitution::new(), &[(pattern, subject)]),
        Some(vec![vec![
            (
                domain_value(Sort::simple("SortKey"), "k"),
                var("K", Sort::simple("SortKey")),
            ),
            (
                domain_value(Sort::simple("SortValue"), "v"),
                var("V", Sort::simple("SortValue")),
            ),
            (
                var("M", Sort::simple("SortMap")),
                internal_term(&definition, "mapUnit{}()"),
            ),
        ]]),
    );
}

/// A part that the caller does not accept, that occurs twice, or that is no variable keeps its
/// place, and fewer than two free parts merge nothing.
#[test]
fn only_free_variable_parts_that_occur_once_merge() {
    let definition = collection_definition();
    let set = Sort::simple("SortSet");
    let b = r#"setItem{}(\dv{SortElement{}}("b"))"#;
    let empty = concat_set(&definition, &[]);
    let pattern = concat_set(
        &definition,
        &["A:SortSet{}", b, "B:SortSet{}", "C:SortSet{}"],
    );
    let c = variable("C", set);
    assert_eq!(
        merge_free_parts(&pattern, |variable| variable != &c),
        Some((
            concat_set(&definition, &[b, "A:SortSet{}", "C:SortSet{}"]),
            vec![(variable("B", set), empty)],
        )),
    );
    let a = variable("A", set);
    let only_a = |variable: &Variable| variable == &a;
    assert_eq!(merge_free_parts(&pattern, only_a), None);

    let repeated = concat_set(&definition, &["A:SortSet{}", "A:SortSet{}", b]);
    assert_eq!(merge_free_parts(&repeated, |_| true), None);
    let opaque = concat_set(
        &definition,
        &["A:SortSet{}", r#"opaqueSet{}(\dv{SortElement{}}("e"))"#, b],
    );
    assert_eq!(merge_free_parts(&opaque, |_| true), None);
    // A closed set has no part.
    assert_eq!(
        merge_free_parts(&concat_set(&definition, &[b]), |_| true),
        None
    );
}

/// A list pair matched by decomposing an application of a commutative function binds its
/// arguments as written, which only suffices: `[cat(K, J)]` against `[cat(1, 2)]` binds `J` to 2,
/// but `cat(1, 2)` is `cat(2, 1)` as well. A later pair `[J]` against `[1]` fails only under the
/// written order, so the problem is undecided, not without solutions.
#[test]
fn a_pair_failing_under_a_list_binding_that_only_suffices_is_undecided() {
    let syntax = parse_definition(
        r#"[]
        module MAIN
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-sort SortList{}
                [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
            hooked-symbol listUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
            hooked-symbol listItem{}(SortInt{}) : SortList{} [function{}(), total{}(), hook{}("LIST.element")]
            hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{} [function{}(), total{}(), hook{}("LIST.concat"), assoc{}()]
            symbol cat{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), comm{}()]
        endmodule []"#,
    )
    .expect("list definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN")
        .expect("list definition should internalize");
    let pair = |pattern: &str, subject: &str| {
        (
            internal_term(&definition, pattern),
            internal_term(&definition, subject),
        )
    };
    let pairs = [
        pair(
            "listItem{}(cat{}(K:SortInt{}, J:SortInt{}))",
            r#"listItem{}(cat{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2")))"#,
        ),
        pair(
            "listItem{}(J:SortInt{})",
            r#"listItem{}(\dv{SortInt{}}("1"))"#,
        ),
    ];
    assert_eq!(
        solve_collection_pairs_in_definition(
            MatchMode::Evaluate,
            &definition,
            Substitution::new(),
            &pairs,
            None,
        ),
        None
    );
}

/// The ways of the one deferred pair `(pattern, subject)` as pattern matching reads them
/// (`match_collection_ways_in_definition`).
fn list_ways(definition: &BackendDefinition, pattern: &Term, subject: &Term) -> CollectionWays {
    match_collection_ways_in_definition(
        definition,
        Substitution::new(),
        &[(pattern.clone(), subject.clone())],
    )
}

/// FB55-LIST-SCAN: `A ListItem(X) C` against the closed list `a b c` has exactly three ways, one
/// per position of `X`, each binding the parts to the slices around it; an item fixed to `b`
/// has one, and an item no element matches none, a decided refutation (the scan is complete on
/// a closed list).
#[test]
fn an_item_between_two_list_parts_is_scanned_on_a_closed_list() {
    let definition = collection_definition();
    let (a, b, c, d) = (
        list_element("a"),
        list_element("b"),
        list_element("c"),
        list_element("d"),
    );
    let subject = concat_list(&definition, &[&a, &b, &c]);
    let list = |parts: &[&str]| concat_list(&definition, parts);
    let sorted = |ways: CollectionWays| {
        assert!(ways.complete && !ways.bounded);
        let mut solutions = ways.solutions;
        solutions.sort();
        solutions
    };
    let (first, x, last) = (
        variable("A", Sort::simple("SortList")),
        variable("X", Sort::simple("SortElement")),
        variable("C", Sort::simple("SortList")),
    );
    let pattern = list(&[
        "A:SortList{}",
        "listItem{}(X:SortElement{})",
        "C:SortList{}",
    ]);
    let mut expected = vec![
        Substitution::from([
            (first.clone(), list(&[])),
            (x.clone(), element_value("a")),
            (last.clone(), list(&[&b, &c])),
        ]),
        Substitution::from([
            (first.clone(), list(&[&a])),
            (x.clone(), element_value("b")),
            (last.clone(), list(&[&c])),
        ]),
        Substitution::from([
            (first.clone(), list(&[&a, &b])),
            (x, element_value("c")),
            (last.clone(), list(&[])),
        ]),
    ];
    expected.sort();
    assert_eq!(sorted(list_ways(&definition, &pattern, &subject)), expected);

    let fixed = list(&["A:SortList{}", &b, "C:SortList{}"]);
    assert_eq!(
        sorted(list_ways(&definition, &fixed, &subject)),
        vec![Substitution::from([
            (first, list(&[&a])),
            (last, list(&[&c]))
        ])]
    );
    let absent = list(&["A:SortList{}", &d, "C:SortList{}"]);
    assert_eq!(
        sorted(list_ways(&definition, &absent, &subject)),
        Vec::<Substitution>::new()
    );
    assert_eq!(
        sorted(list_ways(&definition, &absent, &list(&[]))),
        Vec::<Substitution>::new()
    );
}

/// Two items between list parts keep their order and do not overlap; a variable shared by both
/// items binds one element value, and two differing values refute that placement.
#[test]
fn two_ordered_list_items_are_scanned_in_order() {
    let definition = collection_definition();
    let (a, b, c) = (list_element("a"), list_element("b"), list_element("c"));
    let subject = concat_list(&definition, &[&a, &b, &c]);
    let pattern = concat_list(
        &definition,
        &[
            "A:SortList{}",
            "listItem{}(X:SortElement{})",
            "B:SortList{}",
            "listItem{}(Y:SortElement{})",
            "C:SortList{}",
        ],
    );
    let ways = list_ways(&definition, &pattern, &subject);
    assert!(ways.complete && !ways.bounded);
    let mut pairs = ways
        .solutions
        .iter()
        .map(|solution| {
            (
                solution[&variable("X", Sort::simple("SortElement"))].clone(),
                solution[&variable("Y", Sort::simple("SortElement"))].clone(),
            )
        })
        .collect::<Vec<_>>();
    pairs.sort();
    let mut expected = [("a", "b"), ("a", "c"), ("b", "c")]
        .map(|(x, y)| (element_value(x), element_value(y)))
        .to_vec();
    expected.sort();
    assert_eq!(pairs, expected);

    // One variable in both items: only equal elements, and the list has none.
    let shared = concat_list(
        &definition,
        &[
            "A:SortList{}",
            "listItem{}(X:SortElement{})",
            "B:SortList{}",
            "listItem{}(X:SortElement{})",
            "C:SortList{}",
        ],
    );
    let ways = list_ways(&definition, &shared, &subject);
    assert!(
        ways.complete && ways.solutions.is_empty(),
        "{:?}",
        ways.solutions
    );
    let twice = concat_list(&definition, &[&a, &b, &a]);
    let ways = list_ways(&definition, &shared, &twice);
    assert!(ways.complete);
    assert_eq!(ways.solutions.len(), 1, "{:?}", ways.solutions);
}

/// One variable in two list items over hookless literals: binding it to `"a"` twice names one
/// element only where a literal denotes at most one, and to `"a"` and `"b"` refutes the placement
/// only where literals of different texts share no element (kk:t440-hookless-token-dv). A
/// default-mode scope reads the point, so the scan is complete with the one placement `a .. a`,
/// and records the reading. Contrast: with no scope nothing reads it, and the placements are left
/// open, so the scan is not complete.
#[test]
fn a_variable_shared_by_list_items_over_hookless_literals_is_decided_by_a_default_reading() {
    let syntax = parse_definition(
        r#"[]
        module MAIN
            sort SortElement{} [hasDomainValues{}()]
            hooked-sort SortList{}
                [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
            hooked-symbol listUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
            hooked-symbol listItem{}(SortElement{}) : SortList{} [function{}(), total{}(), hook{}("LIST.element")]
            hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{} [function{}(), hook{}("LIST.concat"), assoc{}()]
        endmodule []"#,
    )
    .expect("hookless list definition should parse");
    let definition = BackendDefinition::internalize(&syntax, "MAIN")
        .expect("hookless list definition should internalize");
    let (a, b) = (list_element("a"), list_element("b"));
    let subject = concat_list(&definition, &[&a, &b, &a]);
    let shared = concat_list(
        &definition,
        &[
            "A:SortList{}",
            "listItem{}(X:SortElement{})",
            "B:SortList{}",
            "listItem{}(X:SortElement{})",
            "C:SortList{}",
        ],
    );
    let unscoped = list_ways(&definition, &shared, &subject);
    assert!(!unscoped.complete && !unscoped.bounded);

    let scope = crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
    let ways = list_ways(&definition, &shared, &subject);
    assert!(ways.complete && !ways.bounded);
    assert_eq!(ways.solutions.len(), 1, "{:?}", ways.solutions);
    assert!(
        scope
            .readings()
            .contains(&crate::open_point::ParameterReading::of(
                crate::open_point::OpenPoint::HOOKLESS_TOKEN_LITERAL,
                crate::open_point::DISTINCT_ELEMENTS,
            ))
    );
}

/// A subject list with an opaque part: a placement on its known items is a way of its own, but a
/// pattern item may lie in the part, so the ways are incomplete; an end block that fails at the
/// subject's known first item refutes the pair whatever the part holds.
#[test]
fn a_list_scan_on_a_subject_with_a_part_keeps_its_known_ways() {
    let definition = collection_definition();
    let (a, b, c) = (list_element("a"), list_element("b"), list_element("c"));
    let subject = concat_list(&definition, &[&a, "S:SortList{}", &b]);
    let pattern = concat_list(&definition, &["A:SortList{}", &b, "C:SortList{}"]);
    let ways = list_ways(&definition, &pattern, &subject);
    assert!(!ways.complete && !ways.bounded);
    assert_eq!(
        ways.solutions,
        vec![Substitution::from([
            (
                variable("A", Sort::simple("SortList")),
                concat_list(&definition, &[&a, "S:SortList{}"])
            ),
            (
                variable("C", Sort::simple("SortList")),
                concat_list(&definition, &[])
            ),
        ])]
    );
    let anchored = concat_list(&definition, &[&c, "A:SortList{}", &b, "C:SortList{}"]);
    let ways = list_ways(&definition, &anchored, &subject);
    assert!(ways.complete && ways.solutions.is_empty());
}

/// A scan that would try more than `MAX_LIST_PLACEMENTS` block starts stops there: the ways it
/// found are kept, and the problem is incomplete for the counted bound.
#[test]
fn a_list_scan_stops_at_its_placement_bound() {
    let definition = collection_definition();
    let elements = (0..400)
        .map(|index| list_element(&index.to_string()))
        .collect::<Vec<_>>();
    let subject = concat_list(
        &definition,
        &elements.iter().map(String::as_str).collect::<Vec<_>>(),
    );
    let pattern = concat_list(
        &definition,
        &[
            "A:SortList{}",
            "listItem{}(X:SortElement{})",
            "B:SortList{}",
            "listItem{}(Y:SortElement{})",
            "C:SortList{}",
        ],
    );
    let ways = list_ways(&definition, &pattern, &subject);
    assert!(!ways.complete && ways.bounded);
    assert!(!ways.solutions.is_empty() && ways.solutions.len() < MAX_LIST_PLACEMENTS);
}

/// Rule application keeps the frame split: the collection solver it uses
/// (`solve_collection_pairs_in_definition`, `ListPlacements::Framed`) leaves a list pattern with
/// an item between two parts undecided on a closed list, as before, in every mode, while
/// pattern matching decides it.
#[test]
fn rule_application_does_not_scan_lists() {
    let definition = collection_definition();
    let (a, b, c) = (list_element("a"), list_element("b"), list_element("c"));
    let subject = concat_list(&definition, &[&a, &b, &c]);
    let pattern = concat_list(&definition, &["A:SortList{}", &b, "C:SortList{}"]);
    let pairs = [(pattern.clone(), subject.clone())];
    for mode in [MatchMode::Rewrite, MatchMode::Evaluate, MatchMode::Implies] {
        assert_eq!(
            solve_collection_pairs_in_definition(
                mode,
                &definition,
                Substitution::new(),
                &pairs,
                None
            ),
            None,
            "{mode:?}"
        );
        assert!(matches!(
            match_collection_remainders_all_in_definition(
                mode,
                &definition,
                Substitution::new(),
                &pairs,
                DecidedSolutions::Discard,
            ),
            CollectionMatches::Undecided(_)
        ));
    }
    assert!(solve_with_test_frames(&definition, &pairs).is_none());
    assert!(list_ways(&definition, &pattern, &subject).complete);
}

/// `injective{}()` on a declared function licenses no decomposition and no clash in matching:
/// `injective-attribute-meaning` (kk:t493) does not reach the attribute at a function without
/// `anywhere{}()`, krust reads nothing from it there, and comparing `f(a)` with `f(b)` by their
/// arguments would read it as injectivity. Cause: in `Rewrite` and `Implies`, `f` (`function`,
/// `total`, `injective`) answers exactly as `g`, the same declaration without the attribute:
/// `f(X)` against `f(b)` binds nothing, and `f(a)` against `f(b)` is not refuted. Contrast: a
/// free constructor (kk:t396 constructors-unless-equated, kk:t400 one-value) and a sort injection
/// (injection injectivity) are still compared by their arguments. No sentence of this text
/// equates `c`, `a` or `b`, so `c`'s injectivity and `a` apart from `b` hold in every reading of
/// kk:t396-ctor-attribute-alone (t396 (4)): `c(a)` against `c(b)` is refuted reading nothing.
/// Where the decomposition is of `u`, a constructor carrying `unit{}()`, the default
/// `constructors-unless-equated` states no injectivity (t396 (11), ruling a8), so the same
/// clash below it refutes nothing after a default scope records that reading.
#[test]
fn a_declared_injective_function_is_not_matched_by_its_arguments() {
    let syntax = parse_definition(
        r#"[]
        module MAIN
            sort SortS{} []
            sort SortSub{} []
            symbol inj{From, To}(From) : To [sortInjection{}(), injective{}()]
            symbol a{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
            symbol b{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
            symbol sa{}() : SortSub{} [constructor{}(), functional{}(), injective{}()]
            symbol c{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
            symbol f{}(SortS{}) : SortS{} [function{}(), total{}(), injective{}()]
            symbol g{}(SortS{}) : SortS{} [function{}(), total{}()]
            symbol u{}(SortS{}, SortS{}) : SortS{}
                [constructor{}(), functional{}(), unit{}(a{}())]
            axiom{R} \exists{R}(Value:SortS{},
                \equals{SortS{}, R}(Value:SortS{}, inj{SortSub{}, SortS{}}(From:SortSub{})))
                [subsort{SortSub{}, SortS{}}()]
        endmodule []"#,
    )
    .expect("the definition parses");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes");
    let run = |mode: MatchMode, pattern: &str, subject: &str| {
        match_terms_in_definition(
            mode,
            &definition,
            &internal_term(&definition, pattern),
            &internal_term(&definition, subject),
        )
    };
    let x = variable("X", Sort::simple("SortS"));
    for mode in [MatchMode::Rewrite, MatchMode::Implies] {
        // Cause: the attribute changes no answer.
        for ((pattern, subject), (plain_pattern, plain_subject)) in [
            (
                ("f{}(X:SortS{})", "f{}(b{}())"),
                ("g{}(X:SortS{})", "g{}(b{}())"),
            ),
            (("f{}(a{}())", "f{}(b{}())"), ("g{}(a{}())", "g{}(b{}())")),
        ] {
            let with = run(mode, pattern, subject);
            let without = run(mode, plain_pattern, plain_subject);
            assert!(with.refutation().is_none(), "{mode:?} {pattern}: {with:?}");
            assert!(
                !matches!(&with, MatchResult::Success(substitution) if substitution.get(&x).is_some()),
                "{mode:?} {pattern}: {with:?}"
            );
            assert_eq!(
                std::mem::discriminant(&with),
                std::mem::discriminant(&without),
                "{mode:?} {pattern}: {with:?} against {without:?}"
            );
        }
        // Contrast: a free constructor and a sort injection are compared by their arguments.
        assert_eq!(
            run(mode, "c{}(X:SortS{})", "c{}(b{}())"),
            MatchResult::Success(Substitution::from([(
                x.clone(),
                internal_term(&definition, "b{}()")
            )]))
        );
        let scope = crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        assert!(run(mode, "c{}(a{}())", "c{}(b{}())").refutation().is_some());
        assert!(
            scope.readings().is_empty(),
            "{mode:?}: {:?}",
            scope.readings()
        );
        let under_unit = run(mode, "u{}(b{}(), b{}())", "u{}(c{}(b{}()), b{}())");
        assert!(
            under_unit.refutation().is_none(),
            "{mode:?}: {under_unit:?}"
        );
        assert_eq!(
            scope.readings(),
            [crate::open_point::CONSTRUCTORS_UNLESS_EQUATED],
            "{mode:?}"
        );
        drop(scope);
        let y = variable("Y", Sort::simple("SortSub"));
        assert_eq!(
            run(
                mode,
                "inj{SortSub{}, SortS{}}(Y:SortSub{})",
                "inj{SortSub{}, SortS{}}(sa{}())"
            ),
            MatchResult::Success(Substitution::from([(
                y,
                internal_term(&definition, "sa{}()")
            )]))
        );
    }
}

/// A `Rewrite`-mode collection pair whose values are applications of a declared function `f`,
/// `K |-> f(X) REST` against `k1 |-> f(a) k2 |-> f(c)`, solved without narrowing (as a claim's
/// match solves it, `proof::apply_claim`), where the open pair `f(X) = f(a)` has no exact
/// answer: it is solved by one instance at each entry, the solutions `X = a` and `X = c`, each
/// with bindings that only suffice and naming `f` as the head whose injectivity would make them
/// the only ones. With narrowing (rule application's), the exact answer comes first: each entry's
/// pair is kept as the solution's one condition, `X` unbound, its bindings forced and no head
/// named. Contrast: through the constructor `g` the solutions `X = a` and `X = c` are forced and
/// name no head either way.
#[test]
fn a_rewrite_collection_solution_by_one_instance_names_its_head() {
    let syntax = parse_definition(
        r#"[]
        module MAIN
            sort SortKey{} [hasDomainValues{}()]
            sort SortS{} []
            hooked-sort SortMap{}
                [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
            hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
            hooked-symbol mapItem{}(SortKey{}, SortS{}) : SortMap{} [function{}(), total{}(), hook{}("MAP.element")]
            hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{} [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
            symbol a{}() : SortS{} [constructor{}(), functional{}()]
            symbol c{}() : SortS{} [constructor{}(), functional{}()]
            symbol g{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
            symbol f{}(SortS{}) : SortS{} [function{}(), functional{}(), no-evaluators{}()]
        endmodule []"#,
    )
    .expect("definition should parse");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
    let bound = vec![
        Some(internal_term(&definition, "a{}()")),
        Some(internal_term(&definition, "c{}()")),
    ];
    for (head, narrowed, values, conditions, bindings, instance_head) in [
        (
            "f",
            false,
            bound.clone(),
            0,
            Bindings::Sufficient,
            Some("f"),
        ),
        ("f", true, vec![None, None], 1, Bindings::Forced, None),
        ("g", false, bound.clone(), 0, Bindings::Forced, None),
        ("g", true, bound.clone(), 0, Bindings::Forced, None),
    ] {
        let pattern = internal_term(
            &definition,
            &format!(
                "mapConcat{{}}(mapItem{{}}(K:SortKey{{}}, {head}{{}}(X:SortS{{}})), REST:SortMap{{}})"
            ),
        );
        let subject = internal_term(
            &definition,
            &format!(
                r#"mapConcat{{}}(mapItem{{}}(\dv{{SortKey{{}}}}("k1"), {head}{{}}(a{{}}())), mapItem{{}}(\dv{{SortKey{{}}}}("k2"), {head}{{}}(c{{}}())))"#
            ),
        );
        let pairs = [(pattern, subject)];
        let solutions = if narrowed {
            solve_with_test_frames(&definition, &pairs)
        } else {
            solve_collection_pairs_in_definition(
                MatchMode::Rewrite,
                &definition,
                Substitution::new(),
                &pairs,
                None,
            )
        }
        .unwrap_or_else(|| panic!("{head}, narrowed {narrowed}: the pair is decided"));
        let x = variable("X", Sort::simple("SortS"));
        let mut found = solutions
            .iter()
            .map(|solution| solution.matched.substitution().get(&x).cloned())
            .collect::<Vec<_>>();
        found.sort();
        let mut values = values;
        values.sort();
        assert_eq!(found, values, "{head}, narrowed {narrowed}: {solutions:#?}");
        for solution in &solutions {
            assert_eq!(
                solution.matched.conditions().len(),
                conditions,
                "{head}, narrowed {narrowed}: {solution:#?}"
            );
            assert_eq!(
                solution.bindings, bindings,
                "{head}, narrowed {narrowed}: {solution:#?}"
            );
            assert_eq!(
                solution
                    .instance
                    .as_ref()
                    .map(|instance| instance.head.to_string())
                    .as_deref(),
                instance_head,
                "{head}, narrowed {narrowed}: {solution:#?}"
            );
            // Another instance may bind `X` otherwise, and nothing else: `K` and `REST` are
            // bound by the entry the solution places, not by the instance.
            if let Some(instance) = &solution.instance {
                assert_eq!(
                    instance.open,
                    BTreeSet::from([x.clone()]),
                    "{head}, narrowed {narrowed}: {solution:#?}"
                );
            }
        }
    }
}

/// Diagnosis of a kompiled text's anywhere pair (lane MATRIXHALT): loads the definition at
/// `DIAG_DEFINITION` (main module `DIAG_MODULE`), reports the anywhere attributes of the symbols
/// named in `DIAG_SYMBOLS` (comma-separated) and the definition's anywhere steps, and, given
/// `DIAG_PATTERN` and `DIAG_SUBJECT` (KORE patterns), the root forms and the match.
#[test]
#[ignore = "diagnosis over a kompiled text named by DIAG_DEFINITION"]
fn diagnose_anywhere_pair_of_a_kompiled_text() {
    let Ok(path) = std::env::var("DIAG_DEFINITION") else {
        return;
    };
    let module = std::env::var("DIAG_MODULE").expect("DIAG_MODULE");
    let text = std::fs::read_to_string(path).expect("the definition reads");
    let syntax = parse_definition(&text).expect("the definition parses");
    let definition = BackendDefinition::internalize(&syntax, &module).expect("it loads");
    for name in std::env::var("DIAG_SYMBOLS").unwrap_or_default().split(',') {
        let Some(symbol) = definition.symbols().get(name) else {
            eprintln!("no symbol {name}");
            continue;
        };
        let attributes = &symbol.attributes;
        eprintln!(
            "{name}: roots {:?}, production {}, role {:?}, overload {:?}, apart {:?}",
            attributes.anywhere_roots,
            attributes.anywhere_production(),
            attributes.head_role(),
            attributes.overload_family,
            attributes.class_apart_from_injections,
        );
    }
    eprintln!("steps: {:#?}", definition.anywhere_steps());
    if let (Ok(rule_id), Ok(state)) = (std::env::var("DIAG_RULE"), std::env::var("DIAG_STATE_FILE"))
    {
        let state = std::fs::read_to_string(state).expect("the state reads");
        let state = definition
            .admit_unverified(&parse_pattern(&state).expect("it parses"), &[])
            .internalize_term()
            .expect("it internalizes");
        let rule = definition
            .rewrite_theory()
            .values()
            .flat_map(|groups| groups.values().flatten())
            .find(|rule| rule.rule.attributes.unique_id == rule_id)
            .expect("the rule is in the theory");
        let _scope =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        let (result, head, overloaded, related) = match_rule_reporting_instance(
            &definition,
            &rule.rule.lhs,
            &state,
            &rule.rule.computed_attributes.unread_variables,
        );
        eprintln!("rule match: {result:?}\nhead {head:?} overloaded {overloaded:?}");
        eprintln!("related: {related:#?}");
    }
    let (Ok(pattern), Ok(subject)) = (std::env::var("DIAG_PATTERN"), std::env::var("DIAG_SUBJECT"))
    else {
        return;
    };
    let term = |source: &str| {
        definition
            .admit_unverified(&parse_pattern(source).expect("it parses"), &[])
            .internalize_term()
            .expect("it internalizes")
    };
    let (pattern, subject) = (term(&pattern), term(&subject));
    if let TermKind::Application { arguments, .. } = subject.kind() {
        for argument in arguments.iter() {
            eprintln!(
                "argument roots: {:?}",
                crate::term::head::ArgumentRoots::of_term(argument)
            );
        }
    }
    eprintln!(
        "forms apart: {:?}",
        crate::term::head::anywhere_forms_apart(
            &pattern,
            &subject,
            definition.anywhere_steps(),
            definition.sort_graph(),
        )
    );
    eprintln!(
        "related forms: {:?}",
        crate::term::head::anywhere_related_forms(
            &pattern,
            &subject,
            definition.anywhere_steps(),
            definition.sort_graph(),
            None,
        )
    );
    let _scope = crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
    eprintln!(
        "match: {:?}",
        match_terms_in_definition(MatchMode::Rewrite, &definition, &pattern, &subject)
    );
}

/// The written route through two overload lifts at an argument pair that only kk:t396's
/// `constructors-unless-equated` holds apart (k-rust-a8's ruling Q-O3 of 2026-12-04). The text
/// is `tests/fixtures/overload-lift-arguments.kore`, whose integration pin
/// (`tests/backend/blocked_rows.rs`,
/// `the_written_lift_route_decides_by_its_most_apart_argument_pair`) has the cases the loaded
/// text reaches. There `a` and `b` are free constructors no sentence equates, so every reading
/// of t396 holds them apart (`ConstructorGround::ReadingFree`), and `p(X, c(), a())` against
/// `s(key(), c(), b())` is refuted with nothing recorded.
///
/// Here `a` and `b` are marked as constructors a written sentence equates with a variable of
/// their sort (`SymbolAttributes::equated_with_variable`, t396 (4): "a variable side speaks of c
/// against every constructor of the sort"). No text the backend loads writes `X = b()` (ruling
/// a8 2026-12-02), so the mark is set on the loaded symbol table. That mark is the only
/// difference from the integration pin, and it makes the pair's ground
/// `ConstructorGround::AttributeOnly`.
///
/// - Not closed under meets (`Low` below `Int` and `Key`): the first argument pair can meet, so
///   the `a()`/`b()` pair decides. A default scope refutes and records
///   `constructors-unless-equated` alone. A strict scope stops once, at
///   constructor-attribute-meaning. kk:t407-overload-uncovered is undecided in this family, so it
///   offers no alternative route.
/// - Closed under meets (no `Low`): `inj{Int, Exp}(X)` and `inj{Key, Exp}(key())` are apart by
///   the settled kk:t401-inj-ctor-distinct (2), so the route is refuted with nothing recorded,
///   whatever the `a()`/`b()` pair rests on.
#[test]
fn the_written_lift_route_holds_a_constructor_reading_pair_back() {
    use crate::open_point::{
        CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, OpenPoints, ReadingMode, ReadingScope,
    };
    let load = |text: &str| {
        let syntax = parse_definition(text).expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN")
            .expect("the definition loads")
            .with_constructors_equated_with_variable(&["a", "b"])
    };
    let not_closed = load(include_str!(
        "../../tests/fixtures/overload-lift-arguments.kore"
    ));
    let closed = load(include_str!(
        "../../tests/fixtures/overload-lift-arguments-meet-closed.kore"
    ));
    // The grounds behind the integration pin's cases over the text as loaded: the causes of its
    // refutations and of the pairs the route leaves undecided.
    {
        use crate::term::head::ConstructorGround;
        let unmarked = {
            let syntax = parse_definition(include_str!(
                "../../tests/fixtures/overload-lift-arguments.kore"
            ))
            .expect("the definition parses");
            BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
        };
        let ground = |left: &str, right: &str| {
            ConstructorGround::of_differing_roots(
                &internal_term(&unmarked, left),
                &internal_term(&unmarked, right),
            )
        };
        for (left, right, expected) in [
            ("e{}()", "c{}()", Some(ConstructorGround::ReadingFree)),
            ("a{}()", "b{}()", Some(ConstructorGround::ReadingFree)),
            (
                "c{}()",
                "cat{}(c{}(), c{}())",
                Some(ConstructorGround::DefaultStatesNothing),
            ),
            (
                "c{}()",
                "bag{}(c{}(), c{}())",
                Some(ConstructorGround::Unstated),
            ),
        ] {
            assert_eq!(ground(left, right), expected, "{left} {right}");
        }
    }
    let pattern = "p{}(X:SortInt{}, c{}(), a{}())";
    let subject = "s{}(key{}(), c{}(), b{}())";
    let constructor_point: OpenPoints = OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into();
    let mut mismatches = Vec::new();
    for (definition, by_reading) in [(&not_closed, true), (&closed, false)] {
        let (a, b) = (
            internal_term(definition, "a{}()"),
            internal_term(definition, "b{}()"),
        );
        assert_eq!(
            crate::term::head::ConstructorGround::of_differing_roots(&a, &b),
            Some(crate::term::head::ConstructorGround::AttributeOnly)
        );
        let pattern_term = internal_term(definition, pattern);
        let subject_term = internal_term(definition, subject);
        for match_mode in [MatchMode::Evaluate, MatchMode::Rewrite] {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let scope = ReadingScope::enter(mode);
                let result =
                    match_terms_in_definition(match_mode, definition, &pattern_term, &subject_term);
                let recorded = (scope.readings(), scope.opened());
                drop(scope);
                let failed = matches!(result, MatchResult::Failed(_));
                let open = matches!(
                    result,
                    MatchResult::Indeterminate { .. } | MatchResult::Undecided(_)
                );
                let holds = match (by_reading, mode) {
                    (false, _) => failed && recorded == (Vec::new(), None),
                    (true, ReadingMode::Default) => {
                        failed && recorded == (vec![CONSTRUCTORS_UNLESS_EQUATED], None)
                    }
                    (true, _) => open && recorded == (Vec::new(), Some(constructor_point)),
                };
                if !holds {
                    mismatches.push(format!(
                        "{match_mode:?} {mode:?} by_reading={by_reading}: got {result:?} \
                         {recorded:?}"
                    ));
                }
            }
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

/// A clash where a root is a member of an overload family rests on kk:t407-overload-uncovered,
/// never on kk:t396-ctor-attribute-alone, which states no member's no confusion
/// (`ConstructorGround::OverloadMember`; k-rust-a8's ruling Q-O5 (a) of 2026-12-04). Over
/// `tests/fixtures/overload-lift-arguments.kore`, where `Low` lies below `Int` and `Key` with no
/// production at the meet, the overload axioms and injection composition make
/// `p(inj{Low, Int}(l), y, z)` and `s(inj{Low, Key}(l), y, z)` one term of `g`: claiming `p` and
/// `s` apart in every reading was false there.
///
/// - The ground: `p` against `s` (two members), against `e` (a constructor outside every
///   family), and `g` against `e` are each the member ground, closed under meets only in the
///   twin. Contrasts that differ only in the roots: `e` against `c` stays reading-free, and `p`
///   against `bag(..)`, which carries no `constructor{}()`, stays unstated.
/// - The unifier, which asks kk:t407's row before it grounds a member clash: not closed under
///   meets, the pair is kept as an equation in both modes and the point is named, nothing
///   recorded; closed, a default scope refutes recording `overload-equal`, and a strict scope
///   keeps the equation and stops at the point.
#[test]
fn an_overload_member_clash_rests_on_the_overload_row() {
    use crate::open_point::{
        OVERLOAD_EQUAL, OpenPoint, ParameterReading, ReadingMode, ReadingScope,
    };
    use crate::substitution::Substitution;
    use crate::term::head::ConstructorGround;
    use crate::unification::{UnificationResult, unify_term_pairs};
    let load = |text: &str| {
        let syntax = parse_definition(text).expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
    };
    let not_closed = load(include_str!(
        "../../tests/fixtures/overload-lift-arguments.kore"
    ));
    let closed = load(include_str!(
        "../../tests/fixtures/overload-lift-arguments-meet-closed.kore"
    ));
    let point = OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS;
    let overload_equal = ParameterReading::of(point, OVERLOAD_EQUAL);
    let mut mismatches = Vec::new();
    for (definition, not_meet_closed) in [(&not_closed, true), (&closed, false)] {
        let ground = |left: &str, right: &str| {
            ConstructorGround::of_differing_roots(
                &internal_term(definition, left),
                &internal_term(definition, right),
            )
        };
        let member = Some(ConstructorGround::OverloadMember {
            not_meet_closed,
            unclean: false,
            clean_rests: crate::term::WrittenSelectedCount::default(),
        });
        for (left, right, expected) in [
            (
                "p{}(X:SortInt{}, c{}(), a{}())",
                "s{}(Y:SortKey{}, c{}(), a{}())",
                member,
            ),
            ("p{}(one{}(), c{}(), a{}())", "e{}()", member),
            ("g{}(c{}(), c{}(), a{}())", "e{}()", member),
            ("e{}()", "c{}()", Some(ConstructorGround::ReadingFree)),
        ] {
            let got = ground(left, right);
            if got != expected {
                mismatches.push(format!(
                    "ground {left} {right} not_meet_closed={not_meet_closed}: {got:?}"
                ));
            }
        }
        for (left, right) in [
            (
                "p{}(X:SortInt{}, c{}(), a{}())",
                "s{}(Y:SortKey{}, c{}(), a{}())",
            ),
            ("p{}(one{}(), c{}(), a{}())", "e{}()"),
        ] {
            let pair = (
                internal_term(definition, left),
                internal_term(definition, right),
            );
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let scope = ReadingScope::enter(mode);
                let result = unify_term_pairs(definition, Substitution::default(), [pair.clone()]);
                let recorded = (scope.readings(), scope.opened());
                drop(scope);
                let refuted = matches!(result, UnificationResult::Bottom(_));
                let kept = matches!(
                    &result,
                    UnificationResult::Unified(unification) if !unification.constraints.is_empty()
                );
                let holds = if !not_meet_closed && mode == ReadingMode::Default {
                    refuted && recorded == (vec![overload_equal], None)
                } else {
                    kept && recorded == (Vec::new(), Some(point.into()))
                };
                if !holds {
                    mismatches.push(format!(
                        "unify {left} {right} {mode:?} not_meet_closed={not_meet_closed}: \
                         {result:?} {recorded:?}"
                    ));
                }
            }
        }
    }
    // A member against a symbol that carries no `constructor{}()`: no reading of either row
    // speaks of the pair.
    assert_eq!(
        ConstructorGround::of_differing_roots(
            &internal_term(&not_closed, "p{}(one{}(), c{}(), a{}())"),
            &internal_term(&not_closed, "bag{}(c{}(), c{}())"),
        ),
        Some(ConstructorGround::Unstated)
    );
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

/// A member of an overload family is injective only where a sentence states it, never by
/// kk:t396-ctor-attribute-alone, which states no member's no confusion, with itself included
/// (its reason "No reading states the no confusion of a member of an overload family",
/// k-rust-a8 2026-12-04); kk:t407-overload-uncovered states nothing of one production against
/// itself. Over `tests/fixtures/overload-members-no-one-way.kore`, where no sentence states the
/// injectivity of `g`, `p` or `s`, the decomposition of a member is
/// `ConstructorGround::Unstated`: a refutation below it refutes nothing and asks nothing, and a
/// problem solved past it is withheld, in both modes. Measured before the change: `p` and `s`
/// were `ReadingFree` and `g` `DefaultStatesNothing`, and the unifier and the matcher refuted
/// `p(X, a)` against `p(one, b)` in both modes with nothing recorded, a wrong value (nothing
/// keeps `p(one, a)` and `p(one, b)` apart).
///
/// `s` carries `injective{}()` and heads no equation, where kk:t493-injective-attribute-alone's
/// default `injectivity-unless-equated` states its injectivity; that route is not named yet, so
/// `s` is withheld too, which holds in every reading. The contrast is `k`, a constructor outside
/// every family no sentence equates (`ReadingFree`), refuted and solved asking nothing; and `p`
/// over `tests/fixtures/overload-lift-arguments.kore`, whose written form F3 makes it
/// `WrittenAxiom`.
#[test]
fn an_overload_member_decomposes_only_by_a_written_sentence() {
    use crate::open_point::{ReadingMode, ReadingScope};
    use crate::substitution::Substitution;
    use crate::term::head::ConstructorGround;
    use crate::unification::{UnificationResult, unify_term_pairs};
    let load = |text: &str| {
        let syntax = parse_definition(text).expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
    };
    let definition = load(include_str!(
        "../../tests/fixtures/overload-members-no-one-way.kore"
    ));
    let written = load(include_str!(
        "../../tests/fixtures/overload-lift-arguments.kore"
    ));
    let mut mismatches = Vec::new();
    for (definition, source, expected) in [
        (
            &definition,
            "g{}(c{}(), a{}())",
            ConstructorGround::Unstated,
        ),
        (
            &definition,
            "p{}(one{}(), a{}())",
            ConstructorGround::Unstated,
        ),
        (
            &definition,
            "s{}(key{}(), a{}())",
            ConstructorGround::Unstated,
        ),
        (
            &definition,
            "k{}(c{}(), a{}())",
            ConstructorGround::ReadingFree,
        ),
        (
            &written,
            "p{}(one{}(), c{}(), a{}())",
            ConstructorGround::WrittenAxiom,
        ),
    ] {
        let term = internal_term(definition, source);
        let TermKind::Application { symbol, .. } = term.kind() else {
            panic!("{source} is an application");
        };
        let got = ConstructorGround::of_decomposition(symbol);
        if got != expected {
            mismatches.push(format!("ground {source}: {got:?}"));
        }
    }
    // The matcher's refutations below a member's decomposition are indeterminate (re-recorded
    // on OVLCLEAN-3 from undecided UnstatedApartness): the decomposition now asks kk:t407, which
    // this family's policy does not answer, so the problem is left open, recording nothing.
    for (left, right, unified, matched) in [
        (
            "p{}(X:SortInt{}, a{}())",
            "p{}(one{}(), b{}())",
            "withheld",
            Some("indeterminate"),
        ),
        (
            "p{}(X:SortInt{}, a{}())",
            "p{}(one{}(), a{}())",
            "withheld",
            None,
        ),
        (
            "s{}(X:SortKey{}, a{}())",
            "s{}(key{}(), b{}())",
            "withheld",
            Some("indeterminate"),
        ),
        // `g`, the greater production, whose overload steps are all written, against itself:
        // the unifier keeps the equation with no binding and the match is open, nothing asked
        // (written overload steps are equations and state no injectivity).
        (
            "g{}(X:SortExp{}, a{}())",
            "g{}(c{}(), b{}())",
            "kept",
            Some("indeterminate"),
        ),
        (
            "g{}(X:SortExp{}, a{}())",
            "g{}(c{}(), a{}())",
            "kept",
            Some("indeterminate"),
        ),
        (
            "k{}(X:SortExp{}, a{}())",
            "k{}(c{}(), b{}())",
            "bottom",
            Some("failed"),
        ),
        (
            "k{}(X:SortExp{}, a{}())",
            "k{}(c{}(), a{}())",
            "solved",
            None,
        ),
    ] {
        let pair = (
            internal_term(&definition, left),
            internal_term(&definition, right),
        );
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            let result = unify_term_pairs(&definition, Substitution::default(), [pair.clone()]);
            let recorded = (scope.readings(), scope.opened());
            drop(scope);
            let got = match &result {
                UnificationResult::Bottom(_) => "bottom",
                UnificationResult::Unsupported { substitution, .. } if substitution.is_empty() => {
                    "withheld"
                }
                UnificationResult::Unified(unification)
                    if !unification.substitution.is_empty()
                        && unification.constraints.is_empty() =>
                {
                    "solved"
                }
                UnificationResult::Unified(unification) if unification.substitution.is_empty() => {
                    "kept"
                }
                _ => "other",
            };
            // Re-recorded on OVLCLEAN-3 (k-rust-a8's ruling of 2026-12-04: no overload step
            // states a member's injectivity, so its decomposition asks kk:t407): the unifier's
            // decomposition of a member with no form F3 now asks the row before the `Unstated`
            // ground withholds. Default withholds as before but records overload-equal, an
            // over-record (TODO(OVLCLEAN-3): the unifier's member decomposition should withhold
            // without asking, or take the decomposition the recorded reading gives); Strict
            // stops at the point instead of withholding. Both stay undecided.
            let member = !left.starts_with("k{}");
            let asked =
                member
                    && unified == "withheld"
                    && match mode {
                        ReadingMode::Default => {
                            got == "withheld"
                                && recorded
                                    == (
                                        vec![crate::open_point::ParameterReading::at(
                                        crate::open_point::OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS,
                                        "overload-equal",
                                    )],
                                        None,
                                    )
                        }
                        // A member's strict stop keeps the equation ("kept").
                        ReadingMode::Strict => (got == "other" || got == "kept")
                            && recorded
                                == (
                                    Vec::new(),
                                    Some(
                                        crate::open_point::OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS
                                            .into(),
                                    ),
                                ),
                    };
            if !asked && (got != unified || recorded != (Vec::new(), None)) {
                mismatches.push(format!("unify {left} {right} {mode:?}: {got} {recorded:?}"));
            }
            let Some(matched) = matched else {
                continue;
            };
            let scope = ReadingScope::enter(mode);
            let result =
                match_terms_in_definition(MatchMode::Rewrite, &definition, &pair.0, &pair.1);
            let recorded = (scope.readings(), scope.opened());
            drop(scope);
            let got = match &result {
                MatchResult::Failed(_) => "failed".to_owned(),
                MatchResult::Undecided(reason) => format!("undecided {reason:?}"),
                MatchResult::Success(_) => "success".to_owned(),
                MatchResult::Indeterminate { .. } => "indeterminate".to_owned(),
            };
            if got != matched || recorded != (Vec::new(), None) {
                mismatches.push(format!("match {left} {right} {mode:?}: {got} {recorded:?}"));
            }
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}
