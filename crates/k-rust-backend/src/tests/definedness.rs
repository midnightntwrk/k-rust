//! Compare the `ceil_free` shortcut of the definedness walk (`definedness::ceil_term`) against the
//! walk that never reads the attribute (`ceil_term_without_attribute`), over terms of every `TermKind`
//! built by the public constructors (`generators::term_with_ground_keys`).
//!
//! The property is the meaning of the attribute (term.rs `ceil_free`): a term whose stored
//! attribute is true has no definedness obligation under any definition, so `ceil_term` with the
//! shortcut returns the same list as the full walk for every term, not only for `ceil_free`
//! ones. The definition declares the generator's sorts with `Int` a subsort of `KItem`, so that
//! the matcher the full walk falls back on for keys with different headers has a subsort
//! relation to consult.
//!
//! Separately, an all-pair structural-equality oracle checks that syntactic collection
//! collisions at any depth exclude both positive shape flags before simplification.

use std::{collections::BTreeMap, sync::Arc};

use k_rust_kore::kore::parser::parse_definition;
use proptest::{
    strategy::{Strategy, ValueTree},
    test_runner::{Config, RngAlgorithm, TestRng, TestRunner},
};

use super::generators::term_with_ground_keys;
use crate::{
    definedness::{ceil_term, ceil_term_without_attribute},
    definition::BackendDefinition,
    rule::Predicate,
    term::{
        CollectionSymbols, HeadRole, ListDefinition, MapDefinition, Sort, Symbol, Term, TermKind,
        Variable,
    },
};

const CASES: usize = 4096;

fn definition() -> BackendDefinition {
    let source = r#"[]
        module MAIN
            sort SortKItem{} []
            sort SortInt{} [hasDomainValues{}()]
            sort SortS{} []
            symbol inj{From, To}(From) : To [sortInjection{}()]
            axiom{R} \exists{R}(Val:SortKItem{}, \equals{SortKItem{}, R}(Val:SortKItem{},
                inj{SortInt{}, SortKItem{}}(From:SortInt{}))) [subsort{SortInt{}, SortKItem{}}()]
        endmodule []"#;
    let syntax = parse_definition(source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

fn kind_name(term: &Term) -> &'static str {
    match term.kind() {
        TermKind::And(..) => "and",
        TermKind::Application { .. } => "application",
        TermKind::DomainValue { .. } => "domain value",
        TermKind::Variable(_) => "variable",
        TermKind::Injection { .. } => "injection",
        TermKind::Map { .. } => "map",
        TermKind::List { .. } => "list",
        TermKind::Set { .. } => "set",
    }
}

/// Keys or elements of a map or set without a rest, when there are at least two.
fn closed_keys(term: &Term) -> Option<usize> {
    match term.kind() {
        TermKind::Map {
            entries,
            rest: None,
            ..
        } if entries.len() > 1 => Some(entries.len()),
        TermKind::Set {
            elements,
            rest: None,
            ..
        } if elements.len() > 1 => Some(elements.len()),
        _ => None,
    }
}

/// `⌈l /\ r⌉` is `⌈l⌉ /\ ⌈r⌉ /\ l = r` for sides without a set variable, each of which denotes
/// at most one element (`definedness::and_side`): `\and{SortInt{}}(1, 2)` owes `1 = 2`, which is
/// false, and `t /\ t` is `t`. A side that holds a set variable owes the conjunction's own ceil.
#[test]
fn a_term_conjunction_owes_the_equality_of_its_sides() {
    let definition = definition();
    let int = |value: &str| Term::raw_domain_value(Sort::simple("SortInt"), value);
    let walks = |term: &Term| {
        let walk = ceil_term(&definition, term).unwrap();
        assert_eq!(
            walk,
            ceil_term_without_attribute(&definition, term).unwrap()
        );
        walk
    };
    let different = Term::and(int("1"), int("2"));
    assert!(!different.attributes().ceil_free());
    assert_eq!(walks(&different), [Predicate::Equals(int("1"), int("2"))]);
    // Nested under a constructor, the conjunction's obligation is the term's.
    let inside = Term::injection(
        Sort::simple("SortInt"),
        Sort::simple("SortKItem"),
        different,
    );
    assert!(!inside.attributes().ceil_free());
    assert_eq!(walks(&inside), [Predicate::Equals(int("1"), int("2"))]);

    let x = Term::variable(Variable::new("X", Sort::simple("SortInt")));
    let y = Term::variable(Variable::new("Y", Sort::simple("SortInt")));
    assert_eq!(
        walks(&Term::and(x.clone(), y.clone())),
        [Predicate::Equals(x.clone(), y)]
    );

    for equal in [Term::and(int("1"), int("1")), Term::and(x.clone(), x)] {
        assert!(equal.attributes().ceil_free(), "{equal:?}");
        assert!(walks(&equal).is_empty(), "{equal:?}");
    }

    let set = Term::variable(Variable::set("S", Sort::simple("SortInt")));
    let with_set = Term::and(set.clone(), int("1"));
    assert_eq!(
        walks(&with_set),
        [Predicate::Ceil(set), Predicate::Ceil(with_set.clone())]
    );
}

/// Under its sides' obligations each side of `l /\ r` denotes the element its first conjunct
/// denotes, so a conjunction owes only the equality of its sides' first conjuncts
/// (`definedness::and_side`, `Term::first_conjunct`): `1 /\ (1 /\ 1)` owes nothing, and
/// `1 /\ (1 /\ 2)` owes only its inner `1 = 2`. A set variable is not read through the first
/// conjuncts: `(@S /\ 1) /\ (@S /\ 2)` is empty where `S` holds `1` and `2`, though both
/// sides' first conjunct is `@S`, so it owes its own ceil.
#[test]
fn a_term_conjunction_owes_the_equality_of_its_sides_first_conjuncts() {
    let definition = definition();
    let int = |value: &str| Term::raw_domain_value(Sort::simple("SortInt"), value);
    let walks = |term: &Term| {
        let walk = ceil_term(&definition, term).unwrap();
        assert_eq!(
            walk,
            ceil_term_without_attribute(&definition, term).unwrap()
        );
        walk
    };
    for one in [
        Term::and(int("1"), Term::and(int("1"), int("1"))),
        Term::and(Term::and(int("1"), int("1")), int("1")),
        Term::and(Term::and(int("1"), int("1")), Term::and(int("1"), int("1"))),
    ] {
        assert!(one.attributes().ceil_free(), "{one:?}");
        assert!(walks(&one).is_empty(), "{one:?}");
    }
    let equals = |left: &str, right: &str| Predicate::Equals(int(left), int(right));
    let inner = Term::and(int("1"), Term::and(int("1"), int("2")));
    assert!(!inner.attributes().ceil_free());
    assert_eq!(walks(&inner), [equals("1", "2")]);
    let four = Term::and(Term::and(int("1"), int("2")), Term::and(int("3"), int("4")));
    assert_eq!(
        walks(&four),
        [equals("1", "2"), equals("3", "4"), equals("1", "3")]
    );

    let x = Term::variable(Variable::new("X", Sort::simple("SortInt")));
    let y = Term::variable(Variable::new("Y", Sort::simple("SortInt")));
    assert_eq!(
        walks(&Term::and(x.clone(), Term::and(y.clone(), x.clone()))),
        [
            Predicate::Equals(y.clone(), x.clone()),
            Predicate::Equals(x, y)
        ]
    );

    let set = Term::variable(Variable::set("S", Sort::simple("SortInt")));
    let with_one = Term::and(set.clone(), int("1"));
    let with_two = Term::and(set.clone(), int("2"));
    let both = Term::and(with_one.clone(), with_two.clone());
    assert!(!both.attributes().ceil_free());
    assert_eq!(
        walks(&both),
        [
            Predicate::Ceil(set),
            Predicate::Ceil(with_one),
            Predicate::Ceil(with_two),
            Predicate::Ceil(both.clone()),
        ]
    );
}

/// A wide n-ary `\and` is a chain of binary conjunctions, nested to the right or to the left.
/// Over one conjunct the chain is `ceil_free` with no obligation, and with one other conjunct at
/// either end it owes that conjunct's equality with the first one once, in either nesting:
/// building the chain and walking it take O(1) per conjunction. With an equality owed per level
/// over the rest of the chain, as when only equal sides were read as one element, this took
/// minutes.
#[test]
fn wide_conjunction_chains_owe_their_conjuncts_equality_once_in_either_nesting() {
    const CONJUNCTS: usize = 50_000;
    let definition = definition();
    let int = |value: &str| Term::raw_domain_value(Sort::simple("SortInt"), value);
    let walks = |term: &Term| {
        let walk = ceil_term(&definition, term).unwrap();
        assert_eq!(
            walk,
            ceil_term_without_attribute(&definition, term).unwrap()
        );
        walk
    };
    // `first` then `CONJUNCTS - 2` copies of `1` then `last`, as a chain nested to the right
    // (`first /\ (1 /\ (... /\ last))`) or to the left (`((first /\ 1) /\ ...) /\ last`).
    let chain = |right: bool, first: &str, last: &str| {
        let middle = (0..CONJUNCTS - 2).map(|_| int("1"));
        if right {
            let conjuncts: Vec<Term> = std::iter::once(int(first)).chain(middle).collect();
            conjuncts
                .into_iter()
                .rev()
                .fold(int(last), |rest, conjunct| Term::and(conjunct, rest))
        } else {
            middle
                .chain(std::iter::once(int(last)))
                .fold(int(first), Term::and)
        }
    };
    for right in [true, false] {
        let one = chain(right, "1", "1");
        assert!(one.attributes().ceil_free(), "right: {right}");
        assert!(walks(&one).is_empty(), "right: {right}");
        let first = chain(right, "2", "1");
        assert!(!first.attributes().ceil_free(), "right: {right}");
        assert_eq!(
            walks(&first),
            [Predicate::Equals(int("2"), int("1"))],
            "right: {right}"
        );
        let last = chain(right, "1", "2");
        assert!(!last.attributes().ceil_free(), "right: {right}");
        assert_eq!(
            walks(&last),
            [Predicate::Equals(int("1"), int("2"))],
            "right: {right}"
        );
    }
}

#[test]
fn ceil_free_shortcut_returns_the_full_walk() {
    let definition = definition();
    let strategy = term_with_ground_keys();
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    // (kind, ceil_free) -> cases, and closed collections of several keys by ceil_free.
    let mut kinds = BTreeMap::<(&str, bool), usize>::new();
    let mut closed = [0usize; 2];
    for case in 0..CASES {
        let term = strategy.new_tree(&mut runner).expect("a case").current();
        let full = ceil_term_without_attribute(&definition, &term).unwrap();
        let free = term.attributes().ceil_free();
        if free {
            assert!(
                full.is_empty(),
                "case {case}: a ceil_free term has definedness obligations {full:?}: {term:?}"
            );
        }
        assert_eq!(
            ceil_term(&definition, &term).unwrap(),
            full,
            "case {case}: the shortcut changed the obligations of {term:?}"
        );
        // The existence predicate is the walk on a ground term, so it accepts every ground term
        // the stored attribute accepts (the definition declares no value production).
        let ground = term.attributes().variables.is_empty();
        assert_eq!(
            definition.ground_defined(&term),
            ground && full.iter().all(|obligation| *obligation == Predicate::True),
            "case {case}: ground_defined is not the walk on {term:?}"
        );
        assert!(
            !(free && ground) || definition.ground_defined(&term),
            "case {case}: a ground ceil_free term is not ground_defined: {term:?}"
        );
        *kinds.entry((kind_name(&term), free)).or_default() += 1;
        if closed_keys(&term).is_some() {
            closed[usize::from(free)] += 1;
        }
    }
    eprintln!(
        "ceil_free by root kind: {kinds:?}; closed collections of several keys [not free, free]: {closed:?}"
    );
    for kind in [
        "and",
        "application",
        "domain value",
        "variable",
        "injection",
        "map",
        "list",
        "set",
    ] {
        assert!(
            kinds.contains_key(&(kind, true)),
            "no ceil_free root of kind {kind}"
        );
        if kind != "domain value" {
            assert!(
                kinds.contains_key(&(kind, false)),
                "no root of kind {kind} without ceil_free"
            );
        }
    }
    assert!(
        closed.iter().all(|&count| count > 0),
        "the generator should reach closed maps and sets of several keys with and without ceil_free"
    );
}

#[derive(Debug, Default)]
struct CollisionCoverage {
    root_sets: usize,
    root_maps: usize,
    inherited: usize,
    concrete_controls: usize,
}

impl CollisionCoverage {
    fn assert_covered(&self) {
        eprintln!("hereditary collection collision coverage: {self:?}");
        assert!(self.root_sets > 0, "no repeated-element set root");
        assert!(self.root_maps > 0, "no repeated-key map root");
        assert!(self.inherited > 0, "no inherited collection collision");
        assert!(
            self.concrete_controls > 0,
            "no collision-free concrete control"
        );
    }
}

struct CollisionShape {
    collision: bool,
    ground_constructor_tree: bool,
}

/// An independent all-pair oracle: structural equality detects collisions regardless of order,
/// and every child is visited even when the root or an earlier child already has a collision.
/// Ground constructor trees are recognized from kinds and free heads, without reading shape
/// flags, so clearing either positive flag on a collision-free collection also fails this check.
fn check_hereditary_collisions(
    term: &Term,
    case: &str,
    coverage: &mut CollisionCoverage,
) -> CollisionShape {
    let mut root_collision = false;
    let mut child_collision = false;
    let mut ground_constructor_tree = true;
    let mut visit = |child: &Term| {
        let shape = check_hereditary_collisions(child, case, coverage);
        child_collision |= shape.collision;
        ground_constructor_tree &= shape.ground_constructor_tree;
    };
    match term.kind() {
        TermKind::And(left, right) => {
            visit(left);
            visit(right);
            ground_constructor_tree = false;
        }
        TermKind::Application {
            symbol, arguments, ..
        } => {
            for child in arguments {
                visit(child);
            }
            ground_constructor_tree &= symbol.attributes.head_role() == HeadRole::FreeConstructor;
        }
        TermKind::DomainValue { .. } => {}
        TermKind::Variable(_) => ground_constructor_tree = false,
        TermKind::Injection { term, .. } => visit(term),
        TermKind::Map { entries, rest, .. } => {
            for (index, (key, value)) in entries.iter().enumerate() {
                for (other_key, _) in entries.range(index + 1..) {
                    root_collision |= key == other_key;
                }
                visit(key);
                visit(value);
            }
            if let Some(rest) = rest {
                visit(rest);
            }
            coverage.root_maps += usize::from(root_collision);
        }
        TermKind::List { heads, rest, .. } => {
            for head in heads {
                visit(head);
            }
            if let Some((middle, tails)) = rest {
                visit(middle);
                for tail in tails {
                    visit(tail);
                }
            }
        }
        TermKind::Set { elements, rest, .. } => {
            for (index, element) in elements.iter().enumerate() {
                for other in elements.range(index + 1..) {
                    root_collision |= element == other;
                }
                visit(element);
            }
            if let Some(rest) = rest {
                visit(rest);
            }
            coverage.root_sets += usize::from(root_collision);
        }
    }
    let collision = root_collision || child_collision;
    ground_constructor_tree &= !collision;
    if collision {
        coverage.inherited += usize::from(!root_collision);
        assert!(
            !term.attributes().constructor_like,
            "{case}: a syntactic collection collision must exclude constructor likeness: {term:?}"
        );
        assert!(
            !term.concrete_after_normalization(),
            "{case}: a syntactic collection collision must exclude concrete shape: {term:?}"
        );
    } else if ground_constructor_tree
        && matches!(term.kind(), TermKind::Map { .. } | TermKind::Set { .. })
    {
        assert!(
            term.concrete_after_normalization(),
            "{case}: a collision-free ground constructor collection must retain concrete shape: {term:?}"
        );
        assert!(
            term.attributes().constructor_like,
            "{case}: a collision-free ground constructor collection must retain constructor likeness: {term:?}"
        );
        coverage.concrete_controls += 1;
    }
    CollisionShape {
        collision,
        ground_constructor_tree,
    }
}

#[test]
fn forced_collection_collisions_have_negative_shape_flags() {
    let symbols = |prefix: &str| CollectionSymbols {
        unit: format!("{prefix}unit").into(),
        element: format!("{prefix}element").into(),
        concat: format!("{prefix}concat").into(),
    };
    let map_definition = Arc::new(MapDefinition {
        symbols: symbols("Map"),
        key_sort: Sort::simple("SortInt"),
        value_sort: Sort::simple("SortInt"),
        map_sort: "SortMap".into(),
        map_kind: crate::term::CollectionSortKind::Library,
    });
    let set_definition = Arc::new(ListDefinition {
        symbols: symbols("Set"),
        element_sort: Sort::simple("SortInt"),
        list_sort: "SortSet".into(),
        set_kind: crate::term::SetSortKind::Library,
    });
    let int = |value: &str| Term::raw_domain_value(Sort::simple("SortInt"), value);
    let set = |elements| Term::set(set_definition.clone(), elements, None);
    let map = |entries| Term::map(map_definition.clone(), entries, None);
    let wrap = |term: Term| {
        Term::application(
            Arc::new(Symbol::constructor(
                "wrap",
                vec![term.sort()],
                Sort::simple("SortS"),
            )),
            vec![],
            vec![term],
        )
    };
    let repeated_set = set(vec![int("0"), int("0")]);
    let repeated_map = map(vec![(int("0"), int("0")), (int("0"), int("0"))]);
    let different_values = map(vec![(int("0"), int("0")), (int("0"), int("1"))]);
    let mut coverage = CollisionCoverage::default();
    for (case, term) in [
        ("repeated set element", repeated_set.clone()),
        ("repeated map key and value", repeated_map.clone()),
        ("repeated map key with different values", different_values),
        ("inherited repeated set element", wrap(repeated_set)),
        ("inherited repeated map key", wrap(repeated_map)),
    ] {
        assert!(check_hereditary_collisions(&term, case, &mut coverage).collision);
    }
    for (case, term) in [
        ("empty set", set(vec![])),
        ("singleton set", set(vec![int("0")])),
        ("distinct set elements", set(vec![int("0"), int("1")])),
        ("empty map", map(vec![])),
        ("singleton map", map(vec![(int("0"), int("0"))])),
        (
            "distinct map keys",
            map(vec![(int("0"), int("0")), (int("1"), int("0"))]),
        ),
    ] {
        assert!(!check_hereditary_collisions(&term, case, &mut coverage).collision);
        assert!(term.concrete_after_normalization(), "{case}: {term:?}");
    }
    assert_eq!(coverage.root_sets, 2);
    assert_eq!(coverage.root_maps, 3);
    assert_eq!(coverage.inherited, 2);
    assert_eq!(coverage.concrete_controls, 6);
    coverage.assert_covered();
}

#[test]
fn generated_collection_collisions_have_negative_shape_flags() {
    let strategy = term_with_ground_keys();
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let mut coverage = CollisionCoverage::default();
    for case in 0..CASES {
        let term = strategy.new_tree(&mut runner).expect("a case").current();
        check_hereditary_collisions(&term, &format!("generated case {case}"), &mut coverage);
    }
    coverage.assert_covered();
    assert_eq!(coverage.root_sets, 25);
    assert_eq!(coverage.root_maps, 19);
    assert_eq!(coverage.inherited, 38);
    assert_eq!(coverage.concrete_controls, 800);
}

/// Keys for the grouping of `collection_disequalities`: rigid keys of a few skeletons over a
/// small alphabet (domain values of two sorts, injections with two sources and two targets,
/// free constructors of one and two arguments, an `anywhere` symbol with and without the
/// evaluated mark), so that keys of one skeleton, equal keys and keys of different skeletons
/// are all frequent, and keys that are not rigid (variables, function applications, and maps,
/// sets and lists, bare or below a constructor). [`KeyCoverage`] counts these classes. Every
/// injection injects from its operand's sort ([`injections_are_well_sorted`]).
fn grouping_key() -> impl Strategy<Value = Term> {
    use proptest::prelude::*;
    let sorts = || {
        prop_oneof![
            Just(Sort::simple("SortInt")),
            Just(Sort::simple("SortKItem")),
            Just(Sort::simple("SortS")),
        ]
    };
    let leaf = prop_oneof![
        4 => (sorts(), prop_oneof![Just("0"), Just("1"), Just("2")])
            .prop_map(|(sort, value)| Term::raw_domain_value(sort, value)),
        1 => (prop_oneof![Just("X"), Just("Y")], sorts())
            .prop_map(|(name, sort)| Term::variable(crate::term::Variable::new(name, sort))),
    ];
    let symbol = |name: &str, arity: usize, anywhere: bool, function: bool| {
        let mut symbol = Symbol::constructor(
            name,
            vec![Sort::simple("SortS"); arity],
            Sort::simple("SortS"),
        );
        symbol.attributes = crate::term::SymbolAttributes::constructor().with_anywhere(anywhere);
        if function {
            symbol
                .attributes
                .set_symbol_type(crate::term::SymbolType::Function(
                    crate::term::FunctionType::Total,
                ));
        }
        Arc::new(symbol)
    };
    let loc = symbol("loc", 1, false, false);
    let pair = symbol("pair", 2, false, false);
    let norm = symbol("norm", 1, true, false);
    let function = symbol("f", 1, false, true);
    let (int, kitem, s) = (
        Sort::simple("SortInt"),
        Sort::simple("SortKItem"),
        Sort::simple("SortS"),
    );
    let value = || prop_oneof![Just("0"), Just("1"), Just("2")];
    // Keys of six skeletons, their domain values drawn from three texts.
    let templates = {
        let (loc, pair, norm) = (loc.clone(), pair.clone(), norm.clone());
        (0..6usize, value(), value(), any::<bool>()).prop_map(
            move |(template, first, second, marked)| {
                let dv = |sort: &Sort, value: &str| Term::raw_domain_value(*sort, value);
                match template {
                    0 => dv(&int, first),
                    1 => Term::injection(int, kitem, dv(&int, first)),
                    2 => Term::application(
                        loc.clone(),
                        vec![],
                        vec![Term::injection(int, s, dv(&int, first))],
                    ),
                    3 => Term::application(
                        pair.clone(),
                        vec![],
                        vec![
                            dv(&s, first),
                            Term::application(loc.clone(), vec![], vec![dv(&s, second)]),
                        ],
                    ),
                    4 => {
                        let term = Term::application(norm.clone(), vec![], vec![dv(&s, first)]);
                        // An equation head is rigid only with the evaluated mark.
                        if marked {
                            term.with_evaluated_mark_for_test()
                        } else {
                            term
                        }
                    }
                    _ => Term::injection(s, kitem, dv(&s, first)),
                }
            },
        )
    };
    let collections = collection_definitions();
    let random = leaf.prop_recursive(3, 24, 2, move |inner| {
        let (loc, pair, norm, function) =
            (loc.clone(), pair.clone(), norm.clone(), function.clone());
        let (maps, sets, lists) = collections.clone();
        prop_oneof![
            1 => prop::collection::vec((inner.clone(), inner.clone()), 0..3)
                .prop_map(move |entries| Term::map(maps.clone(), entries, None)),
            1 => prop::collection::vec(inner.clone(), 0..3)
                .prop_map(move |elements| Term::set(sets.clone(), elements, None)),
            1 => prop::collection::vec(inner.clone(), 0..3)
                .prop_map(move |items| Term::list(lists.clone(), items, None)),
            // An injection's source is its operand's sort, as `inj{From, To}(From)` declares.
            3 => (sorts(), inner.clone())
                .prop_map(|(target, term)| Term::injection(term.sort(), target, term)),
            3 => inner.clone().prop_map(move |term| Term::application(loc.clone(), vec![], vec![term])),
            2 => (inner.clone(), inner.clone())
                .prop_map(move |(left, right)| Term::application(pair.clone(), vec![], vec![left, right])),
            2 => (inner.clone(), any::<bool>()).prop_map(move |(term, marked)| {
                let term = Term::application(norm.clone(), vec![], vec![term]);
                if marked && term.attributes().variables.is_empty() {
                    term.with_evaluated_mark_for_test()
                } else {
                    term
                }
            }),
            1 => inner.clone().prop_map(move |term| Term::application(function.clone(), vec![], vec![term])),
        ]
    });
    prop_oneof![3 => templates, 1 => random]
}

/// Whether every injection in `term` injects from its operand's sort, as a text's
/// `inj{From, To}(From)` declares: an injection whose source is another sort than its operand's
/// is no term of any text, and the matcher, which lifts a pattern through a subject's injection
/// by its source, assumes it never meets one.
fn injections_are_well_sorted(term: &Term) -> bool {
    match term.kind() {
        TermKind::Injection { source, term, .. } => {
            *source == term.sort() && injections_are_well_sorted(term)
        }
        TermKind::And(left, right) => {
            injections_are_well_sorted(left) && injections_are_well_sorted(right)
        }
        TermKind::Application { arguments, .. } => arguments.iter().all(injections_are_well_sorted),
        TermKind::Map { entries, rest, .. } => {
            entries.iter().all(|(key, value)| {
                injections_are_well_sorted(key) && injections_are_well_sorted(value)
            }) && rest.iter().all(injections_are_well_sorted)
        }
        TermKind::Set { elements, rest, .. } => {
            elements.iter().all(injections_are_well_sorted)
                && rest.iter().all(injections_are_well_sorted)
        }
        TermKind::List { heads, rest, .. } => {
            heads.iter().all(injections_are_well_sorted)
                && rest.iter().all(|(middle, tail)| {
                    injections_are_well_sorted(middle)
                        && tail.iter().all(injections_are_well_sorted)
                })
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => true,
    }
}

/// A map, a set and a list definition over the sort `SortKItem`, for keys that hold a
/// collection.
fn collection_definitions() -> (Arc<MapDefinition>, Arc<ListDefinition>, Arc<ListDefinition>) {
    let symbols = |prefix: &str| CollectionSymbols {
        unit: format!("{prefix}unit").into(),
        element: format!("{prefix}element").into(),
        concat: format!("{prefix}concat").into(),
    };
    (
        Arc::new(MapDefinition {
            symbols: symbols("Map"),
            key_sort: Sort::simple("SortKItem"),
            value_sort: Sort::simple("SortKItem"),
            map_sort: "SortMap".into(),
            map_kind: crate::term::CollectionSortKind::Library,
        }),
        Arc::new(ListDefinition {
            symbols: symbols("Set"),
            element_sort: Sort::simple("SortKItem"),
            list_sort: "SortSet".into(),
            set_kind: crate::term::SetSortKind::Library,
        }),
        Arc::new(ListDefinition {
            symbols: symbols("List"),
            element_sort: Sort::simple("SortKItem"),
            list_sort: "SortList".into(),
            set_kind: crate::term::SetSortKind::Library,
        }),
    )
}

/// The classes of keys [`grouping_key`]'s documentation names that a property's keys held.
#[derive(Debug, Default)]
struct KeyCoverage {
    variables: usize,
    function_applications: usize,
    collections: usize,
    collections_below_a_constructor: usize,
}

impl KeyCoverage {
    fn count(&mut self, key: &Term) {
        fn holds(term: &Term, found: &mut dyn FnMut(&Term, bool) -> bool, below: bool) -> bool {
            if found(term, below) {
                return true;
            }
            match term.kind() {
                TermKind::Application { arguments, .. } => arguments
                    .iter()
                    .any(|argument| holds(argument, found, true)),
                TermKind::Injection { term, .. } => holds(term, found, below),
                TermKind::Map { entries, .. } => entries
                    .iter()
                    .any(|(key, value)| holds(key, found, below) || holds(value, found, below)),
                TermKind::Set { elements, .. } => {
                    elements.iter().any(|element| holds(element, found, below))
                }
                TermKind::List { heads, .. } => heads.iter().any(|item| holds(item, found, below)),
                _ => false,
            }
        }
        let collection = |term: &Term| {
            matches!(
                term.kind(),
                TermKind::Map { .. } | TermKind::Set { .. } | TermKind::List { .. }
            )
        };
        self.variables += usize::from(!key.attributes().variables.is_empty());
        self.function_applications += usize::from(holds(
            key,
            &mut |term, _| {
                matches!(term.kind(), TermKind::Application { symbol, .. }
                    if symbol.attributes.is_computed())
            },
            false,
        ));
        self.collections += usize::from(holds(key, &mut |term, _| collection(term), false));
        self.collections_below_a_constructor += usize::from(holds(
            key,
            &mut |term, below| below && collection(term),
            false,
        ));
    }

    fn assert_covered(&self) {
        eprintln!("grouping key coverage: {self:?}");
        assert!(self.variables > 0, "no key holds a variable");
        assert!(
            self.function_applications > 0,
            "no key holds a function application"
        );
        assert!(self.collections > 0, "no key holds a collection");
        assert!(
            self.collections_below_a_constructor > 0,
            "no key holds a collection below a constructor"
        );
    }
}

/// The grouping by apartness skeleton states the disequalities that `elements_are_apart` states
/// pair by pair, in the same order, for the sorted keys of a map and the sorted elements of a set
/// (`term::rigid_apart_skeleton_hash`): a pair it skips is a pair of
/// distinct rigid keys with one skeleton, which `elements_are_apart` separates.
#[test]
fn grouped_disequalities_are_the_pairwise_ones() {
    use proptest::prelude::*;
    let definition = definition();
    let strategy = prop::collection::vec(grouping_key(), 0..12);
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let set_definition = Arc::new(ListDefinition {
        symbols: CollectionSymbols {
            unit: "Setunit".into(),
            element: "Setelement".into(),
            concat: "Setconcat".into(),
        },
        element_sort: Sort::simple("SortKItem"),
        list_sort: "SortSet".into(),
        set_kind: crate::term::SetSortKind::Library,
    });
    // Pairs skipped by the grouping, pairs with a disequality, and collections with a repeat.
    let (mut skipped, mut stated, mut repeats) = (0, 0, 0);
    let mut coverage = KeyCoverage::default();
    for case in 0..CASES {
        let keys = strategy.new_tree(&mut runner).expect("a case").current();
        for key in &keys {
            assert!(injections_are_well_sorted(key), "{key:?}");
            coverage.count(key);
        }
        let set = Term::set(set_definition.clone(), keys, None);
        let TermKind::Set { elements, .. } = set.kind() else {
            unreachable!("a set without a rest is a set");
        };
        let keys = elements.iter().collect::<Vec<_>>();
        let checks = |grouped| {
            crate::definedness::APARTNESS_CHECKS.set(0);
            let disequalities =
                crate::definedness::collection_disequalities(&definition, &keys, grouped);
            (disequalities, crate::definedness::APARTNESS_CHECKS.get())
        };
        let (pairwise, all) = checks(false);
        let (grouped, made) = checks(true);
        assert_eq!(
            grouped, pairwise,
            "case {case}: the grouping changed the disequalities of {keys:?}"
        );
        assert_eq!(all, keys.len() * keys.len().saturating_sub(1) / 2);
        skipped += all - made;
        stated += pairwise
            .as_ref()
            .expect("no generated key applies an algebraic symbol")
            .len();
        repeats += usize::from(keys.windows(2).any(|pair| pair[0] == pair[1]));
    }
    eprintln!("pairs skipped {skipped}, disequalities stated {stated}, repeats {repeats}");
    assert!(skipped > 0 && stated > 0 && repeats > 0);
    coverage.assert_covered();
}

/// Keys holding hookless literals (a reading group) state the pairwise disequalities, record
/// the pairwise readings, stop where the pairwise checks stop and leave unread what they leave
/// unread, in every mode and with no scope: the grouping asks `distinct-elements` at the first
/// pair whose own search asks it and at no pair after it. Keys separated by an Int at every pair
/// ask nothing in either route; in default mode the other key lists make fewer checks grouped.
#[test]
fn reading_groups_state_and_record_what_the_pairwise_checks_do() {
    use crate::open_point::{ReadingMode, ReadingScope};
    let definition = definition();
    let (id, int, kitem) = (
        Sort::simple("SortId"),
        Sort::simple("SortInt"),
        Sort::simple("SortKItem"),
    );
    let literal = |text: &str| Term::domain_value_of(crate::term::DomainKind::Token, id, text);
    assert!(literal("a").holds_hookless_literal());
    // `pair`'s injectivity is written (form F3, as kompile writes it): keys separated by an Int
    // argument are apart without reading `constructor{}()`'s meaning (kk:t396).
    let pair = {
        let mut symbol = Symbol::constructor("pair", vec![int, id], kitem);
        symbol.attributes = crate::term::SymbolAttributes::constructor().with_stated_facts(
            crate::term::StatedSymbolFacts::new(false, true, std::collections::BTreeSet::new()),
        );
        Arc::new(symbol)
    };
    let paired = |number: usize, text: &str| {
        Term::application(
            pair.clone(),
            vec![],
            vec![
                Term::raw_domain_value(int, number.to_string()),
                literal(text),
            ],
        )
    };
    let bare = ["a", "b", "c", "d", "e", "b", "f"]
        .map(|text| Term::injection(id, kitem, literal(text)))
        .to_vec();
    let by_int = (0..6).map(|number| paired(number, "k")).collect::<Vec<_>>();
    let mixed = vec![
        paired(0, "k"),
        paired(1, "k"),
        paired(1, "j"),
        paired(0, "j"),
        paired(2, "k"),
        paired(1, "k"),
        paired(3, "j"),
    ];
    for (name, keys) in [("bare", bare), ("by_int", by_int), ("mixed", mixed)] {
        let keys = keys.iter().collect::<Vec<_>>();
        let run = |mode: Option<ReadingMode>, grouped: bool| {
            let scope = mode.map(ReadingScope::enter);
            let mark = crate::hookless::unread_mark();
            let pair_mark = crate::term::head::unread_pair_mark();
            crate::definedness::APARTNESS_CHECKS.set(0);
            let disequalities =
                crate::definedness::collection_disequalities(&definition, &keys, grouped);
            let checks = crate::definedness::APARTNESS_CHECKS.get();
            let unread = (
                crate::hookless::unread_since(mark),
                crate::term::head::unread_pair_since(pair_mark),
            );
            let record = scope.map(|scope| (scope.readings(), scope.opened()));
            (disequalities, unread, record, checks)
        };
        for mode in [None, Some(ReadingMode::Default), Some(ReadingMode::Strict)] {
            let (pairwise, pairwise_unread, pairwise_record, all) = run(mode, false);
            let (grouped, grouped_unread, grouped_record, made) = run(mode, true);
            assert_eq!(grouped, pairwise, "{name} {mode:?}: disequalities");
            assert_eq!(grouped_unread, pairwise_unread, "{name} {mode:?}: unread");
            assert_eq!(grouped_record, pairwise_record, "{name} {mode:?}: record");
            if mode == Some(ReadingMode::Default) {
                let read = pairwise_record.is_some_and(|(readings, _)| !readings.is_empty());
                assert_eq!(read, name != "by_int", "{name}: readings");
                assert_eq!(made < all, read, "{name}: {made} of {all} checks");
            }
        }
    }
}

/// The grouping states the pairwise disequalities on each generated key beside its one-edit
/// neighbours (`generators::one_edit_neighbours`: a collection's rest or definition, one sort, a
/// variable's name, one symbol or one domain value changed at any depth), keys that agree on
/// every field but one and so share a skeleton or differ in it by that field alone. The
/// neighbours kept are well-sorted ones ([`injections_are_well_sorted`]).
#[test]
fn grouped_disequalities_are_the_pairwise_ones_on_one_edit_neighbours() {
    use proptest::prelude::*;

    use super::generators::one_edit_neighbours;
    let definition = definition();
    let (_, set_definition, _) = collection_definitions();
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let mut neighbours = 0usize;
    for case in 0..CASES {
        let key = grouping_key()
            .new_tree(&mut runner)
            .expect("a case")
            .current();
        let mut keys = vec![key.clone()];
        // An edit of an injection's source, or of the sort of the term it injects, leaves the
        // injection ill-sorted: no text holds that neighbour, so it is dropped.
        keys.extend(
            one_edit_neighbours(&key)
                .into_iter()
                .map(|(_, neighbour)| neighbour)
                .filter(injections_are_well_sorted),
        );
        neighbours += keys.len() - 1;
        let set = Term::set(set_definition.clone(), keys, None);
        let TermKind::Set { elements, .. } = set.kind() else {
            unreachable!("a set without a rest is a set");
        };
        let keys = elements.iter().collect::<Vec<_>>();
        let pairwise = crate::definedness::collection_disequalities(&definition, &keys, false);
        let grouped = crate::definedness::collection_disequalities(&definition, &keys, true);
        assert_eq!(
            grouped, pairwise,
            "case {case}: the grouping changed the disequalities of {keys:?}"
        );
    }
    assert!(neighbours > 0, "no key has a neighbour");
}

/// A definition for the text-separated keys (`definedness::text_separated_keys`): `Int` and
/// `Nat` hold domain values, `Nat` is below `Num`, and `Int`, `Nat` and `Num` are below `KItem`;
/// `S` and `Id` are below no sort.
fn text_separation_definition() -> BackendDefinition {
    let source = r#"[]
        module MAIN
            sort SortKItem{} []
            sort SortInt{} [hasDomainValues{}()]
            sort SortNat{} [hasDomainValues{}()]
            sort SortNum{} []
            sort SortS{} []
            sort SortId{} []
            symbol inj{From, To}(From) : To [sortInjection{}()]
            axiom{R} \exists{R}(Val:SortKItem{}, \equals{SortKItem{}, R}(Val:SortKItem{},
                inj{SortInt{}, SortKItem{}}(From:SortInt{}))) [subsort{SortInt{}, SortKItem{}}()]
            axiom{R} \exists{R}(Val:SortKItem{}, \equals{SortKItem{}, R}(Val:SortKItem{},
                inj{SortNat{}, SortKItem{}}(From:SortNat{}))) [subsort{SortNat{}, SortKItem{}}()]
            axiom{R} \exists{R}(Val:SortKItem{}, \equals{SortKItem{}, R}(Val:SortKItem{},
                inj{SortNum{}, SortKItem{}}(From:SortNum{}))) [subsort{SortNum{}, SortKItem{}}()]
            axiom{R} \exists{R}(Val:SortNum{}, \equals{SortNum{}, R}(Val:SortNum{},
                inj{SortNat{}, SortNum{}}(From:SortNat{}))) [subsort{SortNat{}, SortNum{}}()]
        endmodule []"#;
    let syntax = parse_definition(source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

/// Ground, well-sorted `KItem` keys, most of them text-separated (domain values of `Int`, of
/// `Nat` through `Num`, and trees of free constructors of `S` over `Int` values, injected into
/// `KItem`), and some that are not, each in a way the class must leave to the pairwise checks:
/// an injection from `Nat`, below `Num`; and, at `S` below an injection, a constructor a written
/// sentence equates with a variable (whose decomposition and clash rest on kk:t396's
/// `constructors-unless-equated`), one carrying `unit{}()` (of which the default states
/// nothing), an unhooked `comm` constructor, a production of an overload family (kk:t407), a
/// hookless literal (kk:t440) below a free constructor, and a domain value of `S`, a sort that
/// also holds built nodes.
fn text_separation_key() -> impl Strategy<Value = Term> {
    use proptest::prelude::*;
    let (int, nat, num, kitem, s, id) = (
        Sort::simple("SortInt"),
        Sort::simple("SortNat"),
        Sort::simple("SortNum"),
        Sort::simple("SortKItem"),
        Sort::simple("SortS"),
        Sort::simple("SortId"),
    );
    let symbol = |name: &str, arguments: Vec<Sort>| {
        let mut symbol = Symbol::constructor(name, arguments, s);
        symbol.attributes = crate::term::SymbolAttributes::constructor();
        symbol
    };
    let shared = |symbol: Symbol| Arc::new(symbol);
    let nil = shared(symbol("nil", vec![]));
    let loc = shared(symbol("loc", vec![int]));
    let pair = shared(symbol("pair", vec![s, s]));
    let equated = shared({
        let mut symbol = symbol("equated", vec![s]);
        symbol.attributes.equated_with_variable = true;
        symbol
    });
    let unit = shared({
        let mut symbol = symbol("unit", vec![s]);
        symbol.attributes.unit_law = true;
        symbol
    });
    let comm = shared({
        let mut symbol = symbol("comm", vec![s, s]);
        symbol.attributes = symbol
            .attributes
            .with_algebraic_axioms(crate::term::AlgebraicAxioms::comm());
        symbol
    });
    let member = shared({
        let mut symbol = symbol("member", vec![s]);
        symbol.attributes.overload_family = Some(crate::definition::FamilyClosure::MeetClosed);
        symbol
    });
    let has_id = shared(symbol("named", vec![id]));
    let value = || prop_oneof![Just("0"), Just("1"), Just("2")];
    let leaf = {
        let (nil, loc) = (nil.clone(), loc.clone());
        prop_oneof![
            1 => Just(Term::application(nil, vec![], vec![])),
            3 => value().prop_map(move |text| Term::application(
                loc.clone(),
                vec![],
                vec![Term::raw_domain_value(int, text)],
            )),
        ]
    };
    let tree = leaf.prop_recursive(3, 12, 2, move |inner| {
        let pair = pair.clone();
        (inner.clone(), inner).prop_map(move |(left, right)| {
            Term::application(pair.clone(), vec![], vec![left, right])
        })
    });
    let unary =
        |symbol: &Arc<Symbol>, tree: Term| Term::application(symbol.clone(), vec![], vec![tree]);
    let separated = prop_oneof![
        2 => value().prop_map(move |text| Term::injection(int, kitem, Term::raw_domain_value(int, text))),
        1 => value().prop_map(move |text| Term::injection(
            num,
            kitem,
            Term::injection(nat, num, Term::raw_domain_value(nat, text)),
        )),
        5 => tree.clone().prop_map(move |tree| Term::injection(s, kitem, tree)),
    ];
    let other = (0..7usize, tree, value()).prop_map(move |(kind, tree, text)| {
        let inner = match kind {
            0 => return Term::injection(nat, kitem, Term::raw_domain_value(nat, text)),
            1 => unary(&equated, tree),
            2 => unary(&unit, tree),
            3 => Term::application(comm.clone(), vec![], vec![tree.clone(), tree]),
            4 => unary(&member, tree),
            5 => unary(
                &has_id,
                Term::domain_value_of(crate::term::DomainKind::Token, id, text),
            ),
            _ => Term::raw_domain_value(s, text),
        };
        Term::injection(s, kitem, inner)
    });
    prop_oneof![12 => separated, 1 => other]
}

/// The text-separated keys (`definedness::text_separated_keys`) state the pairwise
/// disequalities, record the pairwise readings and open the pairwise points, and leave unread
/// what the pairwise checks leave unread, with no scope, in default mode and in strict mode, on
/// collections that mix them with keys whose pairs ask kk:t396, kk:t407 or kk:t440, or that a
/// subsort or a domain value beside a built node keeps from being apart. Collections whose keys
/// are all text-separated, of many skeletons, are decided with fewer checks.
#[test]
fn text_separated_keys_state_and_record_what_the_pairwise_checks_do() {
    use proptest::prelude::*;

    use crate::open_point::{ReadingMode, ReadingScope};
    let definition = text_separation_definition();
    let (_, set_definition, _) = collection_definitions();
    let strategy = prop::collection::vec(text_separation_key(), 0..14);
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let (mut fewer, mut read, mut opened, mut stated, mut algebraic) = (0, 0, 0, 0, 0);
    for case in 0..CASES / 4 {
        let keys = strategy.new_tree(&mut runner).expect("a case").current();
        let set = Term::set(set_definition.clone(), keys, None);
        let TermKind::Set { elements, .. } = set.kind() else {
            unreachable!("a set without a rest is a set");
        };
        let keys = elements.iter().collect::<Vec<_>>();
        let run = |mode: Option<ReadingMode>, grouped: bool| {
            let scope = mode.map(ReadingScope::enter);
            let mark = crate::hookless::unread_mark();
            let pair_mark = crate::term::head::unread_pair_mark();
            crate::definedness::APARTNESS_CHECKS.set(0);
            let disequalities =
                crate::definedness::collection_disequalities(&definition, &keys, grouped);
            let checks = crate::definedness::APARTNESS_CHECKS.get();
            let unread = (
                crate::hookless::unread_since(mark),
                crate::term::head::unread_pair_since(pair_mark),
            );
            let record = scope.map(|scope| (scope.readings().to_vec(), scope.opened()));
            (disequalities, unread, record, checks)
        };
        for mode in [None, Some(ReadingMode::Default), Some(ReadingMode::Strict)] {
            let (pairwise, pairwise_unread, pairwise_record, all) = run(mode, false);
            let (grouped, grouped_unread, grouped_record, made) = run(mode, true);
            assert_eq!(
                grouped, pairwise,
                "case {case} {mode:?}: disequalities of {keys:?}"
            );
            assert_eq!(
                grouped_unread, pairwise_unread,
                "case {case} {mode:?}: unread"
            );
            assert_eq!(
                grouped_record, pairwise_record,
                "case {case} {mode:?}: record"
            );
            fewer += usize::from(made < all);
            if let Some((readings, points)) = &pairwise_record {
                read += usize::from(!readings.is_empty());
                opened += usize::from(points.is_some());
            }
            match &pairwise {
                Ok(disequalities) => stated += usize::from(!disequalities.is_empty()),
                Err(_) => algebraic += 1,
            }
        }
    }
    eprintln!(
        "fewer checks {fewer}, readings recorded {read}, points opened {opened}, \
         disequalities stated {stated}, algebraic pairs {algebraic}"
    );
    assert!(fewer > 0 && read > 0 && opened > 0 && stated > 0 && algebraic > 0);
}

/// Text-separated keys of seven skeletons, two of them repeated, are decided by one check per
/// repeated key, and state exactly the repeats' disequalities, as the pairwise checks do; with an
/// injection from `Nat` beside one from `Num`, above it, they keep the pair the subsort leaves
/// open.
#[test]
fn text_separated_keys_of_many_skeletons_skip_their_pairs() {
    let definition = text_separation_definition();
    let (int, nat, num, kitem, s) = (
        Sort::simple("SortInt"),
        Sort::simple("SortNat"),
        Sort::simple("SortNum"),
        Sort::simple("SortKItem"),
        Sort::simple("SortS"),
    );
    let symbol = |name: &str, arguments: Vec<Sort>| {
        let mut symbol = Symbol::constructor(name, arguments, s);
        symbol.attributes = crate::term::SymbolAttributes::constructor();
        Arc::new(symbol)
    };
    let (nil, loc, pair) = (
        symbol("nil", vec![]),
        symbol("loc", vec![int]),
        symbol("pair", vec![s, s]),
    );
    let number = |text: &str| Term::raw_domain_value(int, text);
    let located = |text: &str| Term::application(loc.clone(), vec![], vec![number(text)]);
    let nil = Term::application(nil, vec![], vec![]);
    let paired =
        |left: Term, right: Term| Term::application(pair.clone(), vec![], vec![left, right]);
    let in_kitem = |tree: Term| Term::injection(s, kitem, tree);
    let keys = vec![
        Term::injection(int, kitem, number("1")),
        Term::injection(int, kitem, number("2")),
        in_kitem(nil.clone()),
        in_kitem(located("1")),
        in_kitem(paired(nil.clone(), located("1"))),
        in_kitem(paired(located("1"), nil.clone())),
        in_kitem(paired(paired(nil.clone(), nil.clone()), located("2"))),
        in_kitem(paired(nil.clone(), located("1"))),
        Term::injection(int, kitem, number("2")),
        Term::injection(
            num,
            kitem,
            Term::injection(nat, num, Term::raw_domain_value(nat, "1")),
        ),
    ];
    let checks = |keys: &[Term], grouped: bool| {
        let keys = keys.iter().collect::<Vec<_>>();
        crate::definedness::APARTNESS_CHECKS.set(0);
        let disequalities =
            crate::definedness::collection_disequalities(&definition, &keys, grouped)
                .expect("no key applies an algebraic symbol");
        (disequalities, crate::definedness::APARTNESS_CHECKS.get())
    };
    let (pairwise, all) = checks(&keys, false);
    let (grouped, made) = checks(&keys, true);
    assert_eq!(grouped, pairwise);
    assert_eq!(pairwise.len(), 2, "the two repeats: {pairwise:?}");
    assert_eq!(all, keys.len() * (keys.len() - 1) / 2);
    assert_eq!(made, 2, "one check per repeated key");
    // `inj{Nat, KItem}(1)` and `inj{Num, KItem}(inj{Nat, Num}(1))` are one element: the class
    // keeps the later on the pairwise checks, which state their disequality.
    let mut with_nat = keys;
    with_nat.push(Term::injection(
        nat,
        kitem,
        Term::raw_domain_value(nat, "1"),
    ));
    let (pairwise, all) = checks(&with_nat, false);
    let (grouped, made) = checks(&with_nat, true);
    assert_eq!(grouped, pairwise);
    assert!(
        pairwise.len() > 2,
        "the subsort leaves a pair open: {pairwise:?}"
    );
    assert!(made < all);
}

/// `holds_ruled_overload`, which answers `None` at once where the stored
/// `may_hold_ruled_overload` is false, returns what its walk over every node returns: on the
/// text-separation keys (some of which apply a production of an overload family below an
/// injection), on sets of them, on the grouping keys and on the bridge's terms, which hold every
/// kind of node at every depth.
#[test]
fn holds_ruled_overload_shortcut_returns_the_walk() {
    use proptest::prelude::*;

    use crate::term::{holds_ruled_overload, holds_ruled_overload_walk};
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let (_, set_definition, _) = collection_definitions();
    let separation = text_separation_key();
    let sets = prop::collection::vec(text_separation_key(), 0..4)
        .prop_map(move |keys| Term::set(set_definition.clone(), keys, None));
    let (keys, terms) = (grouping_key(), term_with_ground_keys());
    let mut held = 0;
    for case in 0..CASES {
        let term = match case % 4 {
            0 => separation.new_tree(&mut runner).expect("a case").current(),
            1 => sets.new_tree(&mut runner).expect("a case").current(),
            2 => keys.new_tree(&mut runner).expect("a case").current(),
            _ => terms.new_tree(&mut runner).expect("a case").current(),
        };
        let walked = holds_ruled_overload_walk(&term);
        assert_eq!(holds_ruled_overload(&term), walked, "case {case}: {term:?}");
        held += usize::from(walked.is_some());
    }
    assert!(held > 0, "no term holds an overload production");
}

/// R-def: the ceil of a map whose keys are rigid with one skeleton makes no apartness check
/// beyond its repeated keys, however many keys it has: two distinct keys of one skeleton are
/// apart. A value that is not `ceil_free` keeps the walk from skipping the map, as the store of
/// an interpreter's configuration does when it holds a closure. Keys of a second skeleton that
/// are not text-separated are checked against the first ones, and among themselves only when
/// they are not rigid.
#[test]
fn keys_of_one_skeleton_need_no_apartness_check() {
    let definition = definition();
    let map_definition = Arc::new(MapDefinition {
        symbols: CollectionSymbols {
            unit: "Mapunit".into(),
            element: "Mapelement".into(),
            concat: "Mapconcat".into(),
        },
        key_sort: Sort::simple("SortKItem"),
        value_sort: Sort::simple("SortKItem"),
        map_sort: "SortMap".into(),
        map_kind: crate::term::CollectionSortKind::Library,
    });
    let (int, kitem, s) = (
        Sort::simple("SortInt"),
        Sort::simple("SortKItem"),
        Sort::simple("SortS"),
    );
    let key =
        |value: usize| Term::injection(int, kitem, Term::raw_domain_value(int, value.to_string()));
    let mut partial = Symbol::constructor("partial", vec![s], kitem);
    partial
        .attributes
        .set_symbol_type(crate::term::SymbolType::Function(
            crate::term::FunctionType::Partial,
        ));
    let undefined = Term::application(
        Arc::new(partial),
        vec![],
        vec![Term::raw_domain_value(s, "a")],
    );
    let value = Term::raw_domain_value(int, "0");
    let checks = |entries: Vec<(Term, Term)>| {
        let map = Term::map(map_definition.clone(), entries, None);
        crate::definedness::APARTNESS_CHECKS.set(0);
        let obligations = ceil_term(&definition, &map).unwrap();
        (crate::definedness::APARTNESS_CHECKS.get(), obligations)
    };
    let mut entries = (0..200)
        .map(|index| (key(index), value.clone()))
        .collect::<Vec<_>>();
    entries.push((key(200), undefined.clone()));
    let (made, obligations) = checks(entries.clone());
    assert_eq!(made, 0);
    assert_eq!(
        obligations,
        vec![crate::rule::Predicate::Ceil(undefined.clone())]
    );
    // A repeated key: one check, and its disequality, which makes the map `\bottom`.
    entries.push((key(7), value.clone()));
    let (made, obligations) = checks(entries.clone());
    assert_eq!(made, 1);
    assert!(obligations.contains(&crate::rule::Predicate::Not(Arc::new(
        crate::rule::Predicate::Equals(key(7), key(7))
    ))));
    entries.pop();
    // Keys of a second skeleton (`inj{S, KItem}(\dv{S}(…))`), from a source that shares no value
    // with `Int`: every key is text-separated (`definedness::text_separated_keys`), so no pair
    // is checked.
    let mut separated = entries.clone();
    separated.extend((0..3).map(|index| {
        (
            Term::injection(s, kitem, Term::raw_domain_value(s, index.to_string())),
            value.clone(),
        )
    }));
    let (made, _) = checks(separated);
    assert_eq!(made, 0);
    // Keys of a second skeleton that are not text-separated (`\dv{KItem}(…)`, a domain value of
    // the sort the first keys' injections build): each is checked against the 201 keys of the
    // first, not against its own group.
    entries.extend((0..3).map(|index| {
        (
            Term::raw_domain_value(kitem, index.to_string()),
            value.clone(),
        )
    }));
    let (made, _) = checks(entries);
    assert_eq!(made, 3 * 201);
}

/// ACNOMODEL-2: a set or map of `1 & 2` and `2 & 1`, with `&` an unhooked constructor carrying a
/// `comm` law. The backend reads `&` by syntactic identity alone, so the pair is not shown apart;
/// under the law the two are one element, and the concatenation of overlapping sets (of maps
/// sharing a key) has no value (kk:t35-set-concat-overlap, kk:t36-map-concat). The walk states
/// no `\not(1 & 2 = 2 & 1)`, which holds in no model of the law, and gives the step's deferred
/// outcome naming the application `1 & 2`, at the grouped walk (eight keys) as at the loose one
/// (two). Contrasts, with `&` carrying no law: a plain symbol (a relation, which no step shows
/// apart) keeps the pair's disequality, and a free constructor keeps today's walk, its
/// definedness never withheld.
#[test]
fn keys_equal_by_an_unhooked_algebraic_law_withhold_their_disequality() {
    let definition = definition();
    let (map_definition, _, _) = collection_definitions();
    let set_definition = Arc::new(ListDefinition {
        symbols: CollectionSymbols {
            unit: "Setunit".into(),
            element: "Setelement".into(),
            concat: "Setconcat".into(),
        },
        element_sort: Sort::simple("SortKItem"),
        list_sort: "SortSet".into(),
        set_kind: crate::term::SetSortKind::Library,
    });
    let (int, kitem) = (Sort::simple("SortInt"), Sort::simple("SortKItem"));
    let number = |value: &str| Term::injection(int, kitem, Term::raw_domain_value(int, value));
    #[derive(Clone, Copy, PartialEq)]
    enum Expected {
        Withheld,
        Disequality,
        Free,
    }
    let bag = |expected: Expected| {
        let mut symbol = Symbol::constructor("bagCat", vec![kitem, kitem], kitem);
        match expected {
            Expected::Withheld => {
                symbol.attributes = symbol
                    .attributes
                    .with_algebraic_axioms(crate::term::AlgebraicAxioms::comm());
            }
            Expected::Disequality => symbol
                .attributes
                .set_symbol_type(crate::term::SymbolType::Plain),
            Expected::Free => {}
        }
        Arc::new(symbol)
    };
    for expected in [Expected::Withheld, Expected::Disequality, Expected::Free] {
        let bag = bag(expected);
        let item = |left: &str, right: &str| {
            Term::application(bag.clone(), vec![], vec![number(left), number(right)])
        };
        let (one, other) = (item("1", "2"), item("2", "1"));
        let disequality = Predicate::Not(Arc::new(Predicate::Equals(one.clone(), other.clone())));
        let set = Term::set(
            set_definition.clone(),
            vec![one.clone(), other.clone()],
            None,
        );
        let map = Term::map(
            map_definition.clone(),
            vec![(one.clone(), number("7")), (other.clone(), number("8"))],
            None,
        );
        for collection in [set, map] {
            let walk = ceil_term(&definition, &collection);
            match expected {
                Expected::Withheld => {
                    let outcome = walk.expect_err("the collection's definedness is not decided");
                    assert_eq!(outcome.hook(), "bagCat");
                }
                Expected::Disequality => {
                    let obligations = walk.unwrap();
                    assert!(obligations.contains(&disequality), "{obligations:?}");
                }
                Expected::Free => assert!(walk.is_ok()),
            }
        }
        // The loose walk (two keys) and the grouped one (eight, with six Int keys of one
        // skeleton), each against the pairwise reference.
        let ints = ["3", "4", "5", "6", "7", "8"].map(number);
        let many = ints.iter().chain([&one, &other]).collect::<Vec<_>>();
        for keys in [vec![&one, &other], many] {
            let pairwise = crate::definedness::collection_disequalities(&definition, &keys, false);
            let grouped = crate::definedness::collection_disequalities(&definition, &keys, true);
            match expected {
                Expected::Withheld => {
                    for stated in [&pairwise, &grouped] {
                        let Err(crate::definedness::AlgebraicPair(application)) = stated else {
                            panic!("{stated:?}");
                        };
                        assert!(application == &one || application == &other);
                    }
                }
                Expected::Disequality => {
                    assert_eq!(grouped, pairwise);
                    assert!(grouped.unwrap().contains(&disequality));
                }
                Expected::Free => assert!(grouped.is_ok() && pairwise.is_ok()),
            }
        }
    }
}

/// A map without a rest whose keys share one header and repeat none, holding one undefined value
/// among 4,096 entries: the walk reaches that entry through the entries' summaries and states no
/// key disequality (two distinct keys of one header are apart), so it takes from its work list
/// the map, that entry's key and value and the value's argument, not the other 8,190 children;
/// the obligations are the full walk's. The same holds of a list of 4,096 items one of which is
/// undefined. (A set's undefined element is one of its keys, which has no header, so the walk
/// states its disequality from each other element.)
#[test]
fn one_undefined_item_of_a_large_collection_is_reached_without_the_others() {
    let definition = definition();
    let (map_definition, _, list_definition) = collection_definitions();
    let (int, kitem, s) = (
        Sort::simple("SortInt"),
        Sort::simple("SortKItem"),
        Sort::simple("SortS"),
    );
    let key =
        |value: usize| Term::injection(int, kitem, Term::raw_domain_value(int, value.to_string()));
    let mut partial = Symbol::constructor("partial", vec![s], kitem);
    partial
        .attributes
        .set_symbol_type(crate::term::SymbolType::Function(
            crate::term::FunctionType::Partial,
        ));
    let undefined = Term::application(
        Arc::new(partial),
        vec![],
        vec![Term::raw_domain_value(s, "a")],
    );
    let map = Term::map(
        map_definition,
        (0..4096)
            .map(|index| {
                let value = if index == 1234 {
                    undefined.clone()
                } else {
                    key(index)
                };
                (key(index), value)
            })
            .collect(),
        None,
    );
    let mut elements = (0..4095).map(key).collect::<Vec<_>>();
    elements.push(undefined.clone());
    let list = Term::list(list_definition, elements, None);
    for (term, walked) in [(map, 4), (list, 3)] {
        crate::definedness::WALKED_TERMS.set(0);
        let obligations = ceil_term(&definition, &term).unwrap();
        assert_eq!(
            crate::definedness::WALKED_TERMS.get(),
            walked,
            "{}",
            kind_name(&term)
        );
        assert_eq!(
            obligations,
            vec![crate::rule::Predicate::Ceil(undefined.clone())]
        );
        assert_eq!(
            obligations,
            ceil_term_without_attribute(&definition, &term).unwrap()
        );
    }
}

/// A collection of 4,096 items with one undefined item, built over `item` at each position:
/// the map binds `key(index)` to it, the set and the list hold it.
#[cfg(debug_assertions)]
fn collections_of(item: impl Fn(usize) -> Term) -> [Term; 3] {
    let (map_definition, set_definition, list_definition) = collection_definitions();
    [
        Term::map(
            map_definition,
            (0..4096)
                .map(|index| (collection_key(index), item(index)))
                .collect(),
            None,
        ),
        Term::set(set_definition, (0..4096).map(&item).collect(), None),
        Term::list(list_definition, (0..4096).map(&item).collect(), None),
    ]
}

/// `inj{Int, KItem}(\dv{Int}(index))`.
#[cfg(debug_assertions)]
fn collection_key(index: usize) -> Term {
    let (int, kitem) = (Sort::simple("SortInt"), Sort::simple("SortKItem"));
    Term::injection(int, kitem, Term::raw_domain_value(int, index.to_string()))
}

/// `partial(\dv{S}(name))`, an application of a partial function: its ceil is an obligation.
#[cfg(debug_assertions)]
fn undefined_item(name: &str) -> Term {
    let (kitem, s) = (Sort::simple("SortKItem"), Sort::simple("SortS"));
    let mut partial = Symbol::constructor("partial", vec![s], kitem);
    partial
        .attributes
        .set_symbol_type(crate::term::SymbolType::Function(
            crate::term::FunctionType::Partial,
        ));
    Term::application(
        Arc::new(partial),
        vec![],
        vec![Term::raw_domain_value(s, name)],
    )
}

/// Debug builds: a collection that is not `ceil_free`, since it holds an undefined item the walk
/// takes, and that also holds an item whose stored `ceil_free` attribute is wrong (an
/// application of a partial function, forged `ceil_free`). The walk passes over the forged item
/// through the collection's summaries, as over every other `ceil_free` item, and the debug check
/// of the items it passes over finds the forged item's obligation. The forged item is a map
/// value, a set element and a list item, among 4,096 items, so that it lies in a subtree the walk
/// skips whole.
#[cfg(debug_assertions)]
#[test]
fn the_debug_check_finds_a_wrong_ceil_free_item_the_walk_passes_over() {
    let definition = definition();
    let forged = undefined_item("forged").with_ceil_free_for_test();
    let taken = undefined_item("taken");
    for term in collections_of(|index| match index {
        100 => forged.clone(),
        3000 => taken.clone(),
        _ => collection_key(index),
    }) {
        assert!(!term.attributes().ceil_free(), "{}", kind_name(&term));
        let walked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            ceil_term(&definition, &term).unwrap()
        }));
        let failure = walked.expect_err(kind_name(&term));
        let message = failure
            .downcast_ref::<String>()
            .map(String::as_str)
            .unwrap_or_default();
        assert!(
            message.starts_with("a ceil_free term has definedness obligations")
                && message.contains("forged"),
            "{}: {message}",
            kind_name(&term)
        );
    }
}

/// Debug builds: the check of the items the walk passes over reads each tree node once. Of a map,
/// a set and a list of 4,096 items one of which is undefined, a first walk hands over every
/// other item; a second walk hands over only the items of the leaf it enters to reach the
/// undefined one, the checked subtrees beside that leaf being marked; and a walk of the
/// collection with one item added hands over, beyond those, the items of the leaves the addition
/// built, at most two leaves' worth (`Chunked::check_passed_over`). Neither grows with the items.
#[cfg(debug_assertions)]
#[test]
fn the_debug_check_of_passed_over_items_reads_what_an_edit_built() {
    use crate::{definedness::PASSED_OVER_ITEMS, term::chunked::DEFAULT_BRANCHING};
    let definition = definition();
    let (map_definition, set_definition, list_definition) = collection_definitions();
    let taken = undefined_item("taken");
    let handed_over = |term: &Term| {
        PASSED_OVER_ITEMS.set(0);
        ceil_term(&definition, term).unwrap();
        PASSED_OVER_ITEMS.get()
    };
    for term in collections_of(|index| {
        if index == 3000 {
            taken.clone()
        } else {
            collection_key(index)
        }
    }) {
        let added = collection_key(5000);
        let edited = match term.kind() {
            TermKind::Map { .. } => Term::map(
                map_definition.clone(),
                vec![(added.clone(), added)],
                Some(term.clone()),
            ),
            TermKind::Set { .. } => {
                Term::set(set_definition.clone(), vec![added], Some(term.clone()))
            }
            _ => Term::list(
                list_definition.clone(),
                vec![added],
                Some((term.clone(), Vec::new())),
            ),
        };
        let name = kind_name(&term);
        assert_eq!(handed_over(&term), 4095, "{name}");
        let again = handed_over(&term);
        assert!(
            again < DEFAULT_BRANCHING,
            "{name}: {again} items handed over again"
        );
        let after_edit = handed_over(&edited);
        assert!(
            after_edit <= again + 2 * DEFAULT_BRANCHING,
            "{name}: {after_edit} items handed over after one addition"
        );
    }
}

/// The stored `may_be_rigid` attribute is false exactly when some node of the term is a variable,
/// a conjunction, a collection, or an application of a symbol whose role is neither
/// `FreeConstructor` nor `EquationHead` (checked against a walk over every node), and the
/// shortcuts it gives `rigid_apart_skeleton_hash` and `has_key_header` return what their walks
/// return, on the grouping keys and on the bridge's terms, which hold every kind of node at
/// every depth.
#[test]
fn may_be_rigid_shortcuts_return_the_walks() {
    use proptest::prelude::*;

    use crate::term::{
        has_key_header, key_header_walk, rigid_apart_skeleton_hash, rigid_apart_skeleton_walk,
    };
    fn every_node_may_be_rigid(term: &Term) -> bool {
        let mut pending = vec![term];
        while let Some(term) = pending.pop() {
            match term.kind() {
                TermKind::DomainValue { .. } => {}
                TermKind::Injection { term, .. } => pending.push(term),
                TermKind::Application {
                    symbol, arguments, ..
                } if matches!(
                    symbol.attributes.head_role(),
                    HeadRole::FreeConstructor | HeadRole::EquationHead
                ) =>
                {
                    pending.extend(arguments);
                }
                _ => return false,
            }
        }
        true
    }
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let keys = grouping_key();
    let terms = term_with_ground_keys();
    // Cases by (stored attribute, skeleton walk answers `Some`).
    let mut classes = BTreeMap::<(bool, bool), usize>::new();
    for case in 0..CASES {
        let term = if case % 2 == 0 {
            keys.new_tree(&mut runner).expect("a case").current()
        } else {
            terms.new_tree(&mut runner).expect("a case").current()
        };
        let stored = term.attributes().may_be_rigid();
        assert_eq!(
            stored,
            every_node_may_be_rigid(&term),
            "case {case}: {term:?}"
        );
        let mut pending = Vec::new();
        let walked = rigid_apart_skeleton_walk(&term, &mut pending);
        assert_eq!(
            rigid_apart_skeleton_hash(&term, &mut pending),
            walked,
            "case {case}: {term:?}"
        );
        assert!(pending.is_empty());
        assert_eq!(
            has_key_header(&term),
            key_header_walk(&term),
            "case {case}: {term:?}"
        );
        *classes.entry((stored, walked.is_some())).or_default() += 1;
    }
    // Every term the walk finds rigid has the attribute; both answers occur among the terms that
    // have it (an equation head without the certificate is not rigid), and many terms lack it.
    assert_eq!(classes.get(&(false, true)), None);
    for class in [(true, true), (true, false), (false, false)] {
        assert!(
            classes.get(&class).is_some_and(|&cases| cases >= 32),
            "class {class:?} has too few cases: {classes:?}"
        );
    }
}

/// `grouping_key`'s keys that are not rigid include collections, as its doc states: a key holding
/// a collection is not rigid (`rigid_apart_skeleton_hash` gives `None` at a
/// `FixedRoot::Collection`), so the grouping must check it pairwise, and a grouping that read a
/// collection as rigid would skip a pair `elements_are_apart` does not separate, which
/// `grouped_disequalities_are_the_pairwise_ones` sees only on keys that hold one.
#[test]
fn grouping_keys_include_keys_that_hold_a_collection() {
    use proptest::prelude::*;
    fn holds_a_collection(term: &Term) -> bool {
        let mut pending = vec![term];
        // Invariant: `pending` holds the unvisited subterms of the visited ones.
        while let Some(term) = pending.pop() {
            match term.kind() {
                TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. } => {
                    return true;
                }
                TermKind::Application { arguments, .. } => pending.extend(arguments),
                TermKind::Injection { term, .. } => pending.push(term),
                _ => {}
            }
        }
        false
    }
    let strategy = prop::collection::vec(grouping_key(), 0..12);
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let mut with_collection = 0usize;
    for _ in 0..CASES {
        let keys = strategy.new_tree(&mut runner).expect("a case").current();
        with_collection += keys.iter().filter(|key| holds_a_collection(key)).count();
    }
    assert!(with_collection > 0, "no generated key holds a collection");
}

/// `X ^Int -1` is at the point int-pow-negative only where `SortInt` is the integers, by its hook
/// `INT.Int` (kk:t405-hook-attribute D): there the exponent `-1` is a negative integer, and the
/// point and the policy's readings at a symbolic base are found. Without the hook the same text
/// is a value of a sort with no hook, no negative integer, which `INT.pow` does not reach: the
/// application is at no point, so `definedness::power_region`, which starts from this point,
/// builds no region over integers at a sort that holds none. The definitions differ only in the
/// hook.
#[test]
fn a_power_over_an_unhooked_sort_int_is_at_no_open_point() {
    for hooked in [true, false] {
        let int = if hooked {
            r#"hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]"#
        } else {
            "sort SortInt{} [hasDomainValues{}()]"
        };
        let source = format!(
            r#"[]
            module MAIN
                {int}
                hooked-symbol powInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                    [function{{}}(), hook{{}}("INT.pow")]
            endmodule []"#
        );
        let definition = BackendDefinition::internalize(
            &parse_definition(&source).expect("the definition parses"),
            "MAIN",
        )
        .expect("the definition loads");
        let pattern = k_rust_kore::kore::parser::parse_pattern(
            r#"powInt{}(X:SortInt{}, \dv{SortInt{}}("-1"))"#,
        )
        .expect("the pattern parses");
        let power = definition
            .admit_unverified(&pattern, &[])
            .internalize_term()
            .expect("the term internalizes");
        let point = crate::builtin::power_point(&definition, &power).map(|(point, _)| point);
        assert_eq!(
            point,
            hooked.then_some(crate::open_point::OpenPoint::INT_POW_NEGATIVE),
            "hooked: {hooked}"
        );
    }
}

/// `definedness::element_value_implied` walks from a carried `\ceil` to the set along
/// symbol-application arguments only, never through a term `\and` (a8 Q69, 2026-12-04). At
/// `SortISet`, whose element symbol `isetItem` has no written one-value sentence (F1), the value
/// of `isetConcat(isetItem(1), isetItem(2))` rests on `hook-carries`. A carried
/// `\ceil(builtI(S))` implies `S`'s: `builtI` is an application, defined only where its argument
/// is. The same `builtI(S)` as a side of a term `\and` beside a variable inside the carried
/// `\ceil` does not imply it here (contrast: it differs from the first only in the `\and`), nor
/// does nothing carried. A run given that `\ceil` as a constraint normalized it to `Z = t` before
/// the step (hook_open_points `a_withheld_set_ceil_is_implied_only_by_a_carried_conjunct`), so the
/// guard is pinned here, on the shape itself.
#[test]
fn a_set_ceil_is_implied_along_application_arguments_and_not_through_a_term_and() {
    let source = r#"[]
        module MAIN
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-sort SortISet{}
              [hook{}("SET.Set"), unit{}(isetUnit{}()), element{}(isetItem{}()),
               concat{}(isetConcat{}())]
            hooked-symbol isetUnit{}() : SortISet{} [function{}(), total{}(), hook{}("SET.unit")]
            hooked-symbol isetItem{}(SortInt{}) : SortISet{}
              [function{}(), total{}(), hook{}("SET.element")]
            hooked-symbol isetConcat{}(SortISet{}, SortISet{}) : SortISet{}
              [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
            sort SortC{} []
            symbol builtI{}(SortISet{}) : SortC{} [constructor{}()]
            symbol mkI{}(SortInt{}, SortInt{}) : SortC{} [constructor{}()]
        endmodule []"#;
    let definition = BackendDefinition::internalize(&parse_definition(source).unwrap(), "MAIN")
        .expect("the definition loads");
    let term = |source: &str| {
        definition
            .admit_unverified(
                &k_rust_kore::kore::parser::parse_pattern(source).expect("the term parses"),
                &[],
            )
            .internalize_term()
            .expect("the term internalizes")
    };
    let set =
        term(r#"isetConcat{}(isetItem{}(\dv{SortInt{}}("1")), isetItem{}(\dv{SortInt{}}("2")))"#);
    assert!(set.attributes().rests_on_element_value_reading());
    let built = term(
        r#"builtI{}(isetConcat{}(isetItem{}(\dv{SortInt{}}("1")), isetItem{}(\dv{SortInt{}}("2"))))"#,
    );
    let subject = term(r#"mkI{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2"))"#);
    let implied =
        |carried: &[Predicate]| crate::definedness::element_value_implied(&set, &subject, carried);
    assert!(!implied(&[]));
    assert!(implied(&[Predicate::Ceil(built.clone())]));
    let variable = term("Z:SortC{}");
    assert!(matches!(variable.kind(), TermKind::Variable(..)));
    let conjoined = Term::and(built, variable);
    assert!(matches!(conjoined.kind(), TermKind::And(..)));
    assert!(conjoined.attributes().rests_on_element_value_reading());
    assert!(!implied(&[Predicate::Ceil(conjoined)]));
}

/// A reader of a term's constructor-like mark whose answer is the same whether or not the
/// term's element applications are defined reads its shape and asks no reading: two injections
/// into `SortKItem` from the incomparable sources `SortISet` and `SortInt` share no value where
/// one operand is written at its own sort's constructor (`matching`'s `has_constructor_like_top`),
/// whether or not the set `{1}` of `isetItem`, whose element symbol has no written one-value
/// sentence (F1), has a value. So the pair is apart in every mode, recording nothing and
/// stopping nowhere. The contrast is the cause: the same set's value claim
/// (`TermAttributes::constructor_claimed`) rests on `hook-carries` of hook-at-declared-sort, so
/// a default-mode reader records it and strict work withholds it (a8 Q50, Q54).
#[test]
fn a_shape_reader_of_a_cell_set_asks_no_reading_where_its_claim_does() {
    use crate::matching::{InjectionEquality, match_injection_equality};
    use crate::open_point::{ReadingMode, ReadingScope};
    let source = r#"[]
        module MAIN
            sort SortKItem{} []
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-sort SortISet{}
              [hook{}("SET.Set"), unit{}(isetUnit{}()), element{}(isetItem{}()),
               concat{}(isetConcat{}())]
            hooked-symbol isetUnit{}() : SortISet{} [function{}(), total{}(), hook{}("SET.unit")]
            hooked-symbol isetItem{}(SortInt{}) : SortISet{}
              [function{}(), total{}(), hook{}("SET.element")]
            hooked-symbol isetConcat{}(SortISet{}, SortISet{}) : SortISet{}
              [function{}(), hook{}("SET.concat"), assoc{}(), comm{}(), idem{}()]
            symbol inj{From, To}(From) : To [sortInjection{}()]
            axiom{R} \exists{R}(Value:SortKItem{},
              \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{})))
              [subsort{SortInt{}, SortKItem{}}()]
            axiom{R} \exists{R}(Value:SortKItem{},
              \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortISet{}, SortKItem{}}(From:SortISet{})))
              [subsort{SortISet{}, SortKItem{}}()]
        endmodule []"#;
    let definition = BackendDefinition::internalize(&parse_definition(source).unwrap(), "MAIN")
        .expect("the definition loads");
    let term = |source: &str| {
        definition
            .admit_unverified(
                &k_rust_kore::kore::parser::parse_pattern(source).expect("the term parses"),
                &[],
            )
            .internalize_term()
            .expect("the term internalizes")
    };
    let set = term(r#"isetItem{}(\dv{SortInt{}}("1"))"#);
    assert!(set.attributes().rests_on_element_value_reading());
    let left = term(r#"inj{SortISet{}, SortKItem{}}(isetItem{}(\dv{SortInt{}}("1")))"#);
    let right = term("inj{SortInt{}, SortKItem{}}(X:SortInt{})");
    let carries = ("hook-at-declared-sort", "hook-carries");
    let readings = |scope: &ReadingScope| {
        scope
            .readings()
            .iter()
            .map(|reading| (reading.parameter, reading.reading))
            .collect::<Vec<_>>()
    };
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let scope = ReadingScope::enter(mode);
        assert!(
            matches!(
                match_injection_equality(Some(definition.sort_graph()), &left, &right),
                Some(InjectionEquality::Distinct)
            ),
            "{mode:?}"
        );
        assert_eq!(readings(&scope), [], "{mode:?}");
        assert_eq!(scope.opened(), None, "{mode:?}");
    }
    {
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert!(set.attributes().constructor_claimed());
        assert_eq!(readings(&scope), [carries]);
    }
    let scope = ReadingScope::enter(ReadingMode::Strict);
    assert!(set.attributes().constructor_shape());
    assert!(!set.attributes().constructor_claimed());
    assert_eq!(scope.opened(), None);
}

/// `definedness::ceil_implied` holds of every undecided `\ceil`, not only of a set resting on
/// `hook-carries` (a8 Q69, 2026-12-04, part 2): `pf` is a partial function with no equation, so
/// `\ceil(pf(X))` is opaque. A subject `wrap(pf(X))` carries it (a symbol applied to `\bottom` is
/// `\bottom`), and so does a carried `\ceil(wrap(pf(X)))`, through a conjunct `\and` too. Contrasts,
/// each differing from an implying case only in the cause: the same `\ceil` under a predicate
/// `\or` beside another (it holds where the other branch does), and under an `\exists` binding the
/// `X` it holds (it is about some `X`, not the free one); nothing carried and an unrelated subject
/// imply nothing.
#[test]
fn every_undecided_ceil_is_implied_only_along_application_arguments() {
    let source = r#"[]
        module MAIN
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            sort SortC{} []
            symbol pf{}(SortInt{}) : SortInt{} [function{}()]
            symbol wrap{}(SortInt{}) : SortC{} [constructor{}()]
            symbol other{}(SortInt{}) : SortC{} [constructor{}()]
        endmodule []"#;
    let definition = BackendDefinition::internalize(&parse_definition(source).unwrap(), "MAIN")
        .expect("the definition loads");
    let term = |source: &str| {
        definition
            .admit_unverified(
                &k_rust_kore::kore::parser::parse_pattern(source).expect("the term parses"),
                &[],
            )
            .internalize_term()
            .expect("the term internalizes")
    };
    let partial = term("pf{}(X:SortInt{})");
    assert!(!partial.attributes().ceil_free());
    let wrapped = term("wrap{}(pf{}(X:SortInt{}))");
    let unrelated = term("other{}(Y:SortInt{})");
    let implied = |subject: &Term, carried: &[Predicate]| {
        crate::definedness::ceil_implied(&partial, subject, carried)
    };
    assert!(implied(&wrapped, &[]));
    assert!(!implied(&unrelated, &[]));
    assert!(implied(&unrelated, &[Predicate::Ceil(wrapped.clone())]));
    assert!(implied(
        &unrelated,
        &[Predicate::And(
            vec![Predicate::True, Predicate::Ceil(wrapped.clone())].into()
        )]
    ));
    let elsewhere = term("pf{}(\\dv{SortInt{}}(\"7\"))");
    assert!(!implied(
        &unrelated,
        &[Predicate::Or(
            vec![
                Predicate::Ceil(wrapped.clone()),
                Predicate::Ceil(elsewhere.clone())
            ]
            .into()
        )]
    ));
    let TermKind::Variable(bound) = term("X:SortInt{}").kind().clone() else {
        panic!("a variable")
    };
    assert!(!implied(
        &unrelated,
        &[Predicate::Exists(
            bound,
            std::sync::Arc::new(Predicate::Ceil(wrapped.clone()))
        )]
    ));
    // A step drops the atom a carried `\ceil` implies and keeps the unrelated one. The subject
    // alone does not drop it: a step with nothing decided of its subject carries no open `\ceil`
    // of it but a withheld set's (a8 Q62), so `wrap(pf(X))` as subject keeps `\ceil(pf(X))`.
    let kept = |subjects: &[&Term], carried: &[Predicate]| {
        crate::definedness::without_implied_ceils(
            vec![
                Predicate::Ceil(partial.clone()),
                Predicate::Ceil(elsewhere.clone()),
            ],
            subjects,
            carried,
        )
    };
    assert_eq!(
        kept(&[&unrelated], &[Predicate::Ceil(wrapped.clone())]),
        vec![Predicate::Ceil(elsewhere.clone())]
    );
    assert_eq!(kept(&[&wrapped], &[]).len(), 2);
}

#[test]
fn ceil_term_shared_dag_stays_linear_instead_of_exponential() {
    let sort = Sort::simple("SortS");
    let pair = Arc::new(Symbol::constructor("pair", vec![sort, sort], sort));
    let mut partial_sym = Symbol::constructor("pf", vec![sort], sort);
    partial_sym
        .attributes
        .set_symbol_type(crate::term::SymbolType::Function(
            crate::term::FunctionType::Partial,
        ));
    let partial = Term::application(
        Arc::new(partial_sym),
        Vec::new(),
        vec![Term::raw_domain_value(sort, "1")],
    );
    let mut dag = partial.clone();
    // 40-level binary DAG: 41 unique nodes, 2^40 tree paths, none `ceil_free`.
    for _ in 0..40 {
        dag = Term::application(Arc::clone(&pair), Vec::new(), vec![dag.clone(), dag]);
    }
    let def = definition();
    let started = std::time::Instant::now();
    let obligations = ceil_term(&def, &dag).unwrap();
    assert!(
        started.elapsed() < std::time::Duration::from_secs(1),
        "DAG ceil_term took {:?}",
        started.elapsed()
    );
    assert_eq!(obligations, vec![Predicate::Ceil(partial)]);
}
