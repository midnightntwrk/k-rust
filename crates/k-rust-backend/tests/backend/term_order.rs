//! Property tests of the term representation that the `ceil_free` attribute and the collection
//! constructors rest on (term.rs `ceil_free`):
//! - `Ord for Term` is transitive, and `a.cmp(b) == Equal` exactly when `a == b`, which is
//!   structural equality of the kinds;
//! - map entries are sorted by `(key, value)` and set elements are sorted, at every depth of
//!   a term built by the public constructors. A set may hold an element twice (concatenation is
//!   nilpotent, so such a set is `\bottom`); `ceil_free` checks adjacent elements itself.
//!
//! Terms are built directly through the public constructors of `k_rust_backend::term`, over small
//! alphabets so that equal and nearly equal terms are frequent: symbols that share a name but
//! differ in one attribute, sorts that differ in one argument, variables that differ only in
//! kind or sort, collections that differ only in their definition, integer values with two
//! spellings. Every `build` allocates fresh `Arc`s, so equal terms are compared through their
//! hash and kind, never through pointer identity alone.

use std::{cmp::Ordering, sync::Arc};

use k_rust_backend::term::{
    CollectionSymbols, FunctionType, ListDefinition, MapDefinition, Sort, Symbol, SymbolType, Term,
    TermKind, Variable, VariableKind,
};
use k_rust_kore::names::BuiltinSort;
use proptest::prelude::*;

/// A term to build: every index selects from a small pool, so that collisions are frequent.
#[derive(Clone, Debug)]
enum Spec {
    Dv {
        sort: u8,
        value: u8,
    },
    Var {
        set: bool,
        sort: u8,
        name: u8,
    },
    App {
        symbol: u8,
        sorts: Vec<u8>,
        args: Vec<Spec>,
    },
    Inj {
        source: u8,
        target: u8,
        term: Box<Spec>,
    },
    And(Box<Spec>, Box<Spec>),
    Map {
        definition: u8,
        entries: Vec<(Spec, Spec)>,
        rest: Option<Box<Spec>>,
    },
    List {
        definition: u8,
        heads: Vec<Spec>,
        rest: Option<(Box<Spec>, Vec<Spec>)>,
    },
    Set {
        definition: u8,
        elements: Vec<Spec>,
        rest: Option<Box<Spec>>,
    },
}

const SORTS: u8 = 5;
const VALUES: u8 = 4;
const SYMBOLS: u8 = 5;
const DEFINITIONS: u8 = 2;

fn sort(index: u8) -> Sort {
    match index % SORTS {
        0 => Sort::simple("SortA"),
        1 => Sort::simple("SortB"),
        2 => Sort::application("SortList", vec![Sort::simple("SortA")]),
        3 => Sort::variable(Arc::from("S")),
        _ => Sort::builtin(BuiltinSort::Int),
    }
}

/// `"01"` is canonicalized to `"1"` in the `Int` sort and kept verbatim elsewhere.
fn value(index: u8) -> &'static str {
    ["0", "1", "2", "01"][usize::from(index % VALUES)]
}

/// Symbols named `c` differ from each other in exactly one attribute.
fn symbol(index: u8) -> Arc<Symbol> {
    let mut symbol = Symbol::constructor(
        if index % SYMBOLS == 1 { "d" } else { "c" },
        Vec::new(),
        Sort::simple("SortA"),
    );
    match index % SYMBOLS {
        2 => symbol.attributes.macro_or_alias = true,
        3 => symbol
            .attributes
            .set_symbol_type(SymbolType::Function(FunctionType::Partial)),
        4 => symbol.attributes = symbol.attributes.clone().with_injective(true),
        _ => {}
    }
    Arc::new(symbol)
}

fn collection_symbols(prefix: &str) -> CollectionSymbols {
    CollectionSymbols {
        unit: Arc::from(format!("{prefix}unit")),
        element: Arc::from(format!("{prefix}element")),
        concat: Arc::from(format!("{prefix}concat")),
    }
}

/// Two map definitions that differ only in the key sort.
fn map_definition(index: u8) -> Arc<MapDefinition> {
    Arc::new(MapDefinition {
        symbols: collection_symbols("Map"),
        key_sort: Sort::simple(if index.is_multiple_of(DEFINITIONS) {
            "SortA"
        } else {
            "SortB"
        }),
        value_sort: Sort::simple("SortA"),
        map_sort: Arc::from("SortMap"),
        map_kind: k_rust_backend::term::CollectionSortKind::Library,
    })
}

/// Two list (and set) definitions that differ only in the element sort.
fn list_definition(prefix: &str, index: u8) -> Arc<ListDefinition> {
    Arc::new(ListDefinition {
        symbols: collection_symbols(prefix),
        element_sort: Sort::simple(if index.is_multiple_of(DEFINITIONS) {
            "SortA"
        } else {
            "SortB"
        }),
        list_sort: Arc::from(format!("Sort{prefix}")),
        set_kind: k_rust_backend::term::SetSortKind::Library,
    })
}

impl Spec {
    /// Build the term through the public constructors, with fresh allocations.
    fn build(&self) -> Term {
        match self {
            Self::Dv { sort: s, value: v } => Term::raw_domain_value(sort(*s), value(*v)),
            Self::Var { set, sort: s, name } => {
                let name = format!("X{name}");
                Term::variable(if *set {
                    Variable::set(name, sort(*s))
                } else {
                    Variable::new(name, sort(*s))
                })
            }
            Self::App {
                symbol: f,
                sorts,
                args,
            } => Term::application(
                symbol(*f),
                sorts.iter().map(|s| sort(*s)).collect::<Vec<_>>(),
                args.iter().map(Self::build).collect(),
            ),
            Self::Inj {
                source,
                target,
                term,
            } => Term::injection(sort(*source), sort(*target), term.build()),
            Self::And(left, right) => Term::and(left.build(), right.build()),
            Self::Map {
                definition,
                entries,
                rest,
            } => Term::map(
                map_definition(*definition),
                entries
                    .iter()
                    .map(|(key, value)| (key.build(), value.build()))
                    .collect(),
                rest.as_ref().map(|rest| rest.build()),
            ),
            Self::List {
                definition,
                heads,
                rest,
            } => Term::list(
                list_definition("List", *definition),
                heads.iter().map(Self::build).collect(),
                rest.as_ref().map(|(middle, tails)| {
                    (middle.build(), tails.iter().map(Self::build).collect())
                }),
            ),
            Self::Set {
                definition,
                elements,
                rest,
            } => Term::set(
                list_definition("Set", *definition),
                elements.iter().map(Self::build).collect(),
                rest.as_ref().map(|rest| rest.build()),
            ),
        }
    }

    /// The number of nodes, the range of `mutate`'s position.
    fn size(&self) -> usize {
        let sum = |specs: &[Self]| specs.iter().map(Self::size).sum::<usize>();
        1 + match self {
            Self::Dv { .. } | Self::Var { .. } => 0,
            Self::App { args, .. } => sum(args),
            Self::Inj { term, .. } => term.size(),
            Self::And(left, right) => left.size() + right.size(),
            Self::Map { entries, rest, .. } => {
                entries
                    .iter()
                    .map(|(key, value)| key.size() + value.size())
                    .sum::<usize>()
                    + rest.as_ref().map_or(0, |rest| rest.size())
            }
            Self::List { heads, rest, .. } => {
                sum(heads)
                    + rest
                        .as_ref()
                        .map_or(0, |(middle, tails)| middle.size() + sum(tails))
            }
            Self::Set { elements, rest, .. } => {
                sum(elements) + rest.as_ref().map_or(0, |rest| rest.size())
            }
        }
    }

    /// Change one local choice of the `*position`-th node in preorder (counting down), and
    /// leave the rest of the term as it is: a near miss of the original term.
    fn mutate(&self, position: &mut usize) -> Self {
        let here = *position == 0;
        *position = position.wrapping_sub(1);
        let children = |specs: &[Self], position: &mut usize| -> Vec<Self> {
            specs.iter().map(|spec| spec.mutate(position)).collect()
        };
        match self {
            Self::Dv { sort, value } if here => Self::Dv {
                sort: *sort,
                value: value.wrapping_add(1),
            },
            Self::Var { set, sort, name } if here => Self::Var {
                set: !set,
                sort: *sort,
                name: *name,
            },
            Self::Dv { .. } | Self::Var { .. } => self.clone(),
            Self::App {
                symbol,
                sorts,
                args,
            } => Self::App {
                symbol: if here {
                    symbol.wrapping_add(1)
                } else {
                    *symbol
                },
                sorts: sorts.clone(),
                args: children(args, position),
            },
            Self::Inj {
                source,
                target,
                term,
            } => Self::Inj {
                source: if here {
                    source.wrapping_add(1)
                } else {
                    *source
                },
                target: *target,
                term: Box::new(term.mutate(position)),
            },
            Self::And(left, right) if here => Self::And(right.clone(), left.clone()),
            Self::And(left, right) => Self::And(
                Box::new(left.mutate(position)),
                Box::new(right.mutate(position)),
            ),
            Self::Map {
                definition,
                entries,
                rest,
            } => Self::Map {
                definition: if here {
                    definition.wrapping_add(1)
                } else {
                    *definition
                },
                entries: entries
                    .iter()
                    .map(|(key, value)| (key.mutate(position), value.mutate(position)))
                    .collect(),
                rest: rest.as_ref().map(|rest| Box::new(rest.mutate(position))),
            },
            Self::List {
                definition,
                heads,
                rest,
            } => Self::List {
                definition: if here {
                    definition.wrapping_add(1)
                } else {
                    *definition
                },
                heads: children(heads, position),
                rest: rest.as_ref().map(|(middle, tails)| {
                    (Box::new(middle.mutate(position)), children(tails, position))
                }),
            },
            Self::Set {
                definition,
                elements,
                rest,
            } => Self::Set {
                definition: if here {
                    definition.wrapping_add(1)
                } else {
                    *definition
                },
                elements: children(elements, position),
                rest: rest.as_ref().map(|rest| Box::new(rest.mutate(position))),
            },
        }
    }
}

fn spec() -> impl Strategy<Value = Spec> {
    let leaf = prop_oneof![
        (0..SORTS, 0..VALUES).prop_map(|(sort, value)| Spec::Dv { sort, value }),
        (any::<bool>(), 0..SORTS, 0u8..2).prop_map(|(set, sort, name)| Spec::Var {
            set,
            sort,
            name
        }),
    ];
    leaf.prop_recursive(3, 24, 3, |inner| {
        let items = prop::collection::vec(inner.clone(), 0..3);
        prop_oneof![
            (
                0..SYMBOLS,
                prop::collection::vec(0..SORTS, 0..2),
                items.clone()
            )
                .prop_map(|(symbol, sorts, args)| Spec::App {
                    symbol,
                    sorts,
                    args
                }),
            (0..SORTS, 0..SORTS, inner.clone()).prop_map(|(source, target, term)| Spec::Inj {
                source,
                target,
                term: Box::new(term),
            }),
            (inner.clone(), inner.clone())
                .prop_map(|(left, right)| Spec::And(Box::new(left), Box::new(right))),
            (
                0..DEFINITIONS,
                prop::collection::vec((inner.clone(), inner.clone()), 0..4),
                prop::option::of(inner.clone())
            )
                .prop_map(|(definition, entries, rest)| Spec::Map {
                    definition,
                    entries,
                    rest: rest.map(Box::new),
                }),
            (
                0..DEFINITIONS,
                items.clone(),
                prop::option::of((inner.clone(), items.clone()))
            )
                .prop_map(|(definition, heads, rest)| Spec::List {
                    definition,
                    heads,
                    rest: rest.map(|(middle, tails)| (Box::new(middle), tails)),
                }),
            (
                0..DEFINITIONS,
                prop::collection::vec(inner.clone(), 0..4),
                prop::option::of(inner)
            )
                .prop_map(|(definition, elements, rest)| Spec::Set {
                    definition,
                    elements,
                    rest: rest.map(Box::new),
                }),
        ]
    })
}

/// A term and a relative of it: the same term built again, a near miss, the same node changed
/// twice (so that `base`, one change and two changes at one position form a chain of three
/// neighbours), or an independent term.
fn related(base: &Spec, choice: u8, position: usize, other: &Spec) -> Spec {
    let position = position % base.size();
    match choice % 4 {
        0 => base.clone(),
        1 => base.mutate(&mut position.clone()),
        2 => base
            .mutate(&mut position.clone())
            .mutate(&mut position.clone()),
        _ => other.clone(),
    }
}

/// `a <= b` under `Ord for Term`.
fn le(a: &Term, b: &Term) -> bool {
    a.cmp(b) != Ordering::Greater
}

/// Well-formedness, checked at every depth: map entries sorted by `(key, value)`, set elements
/// sorted.
fn check_wf(term: &Term) -> Result<(), String> {
    match term.kind() {
        TermKind::And(left, right) => {
            check_wf(left)?;
            check_wf(right)
        }
        TermKind::Application { arguments, .. } => arguments.iter().try_for_each(check_wf),
        TermKind::DomainValue { .. } | TermKind::Variable(_) => Ok(()),
        TermKind::Injection { term, .. } => check_wf(term),
        TermKind::Map { entries, rest, .. } => {
            if let Some(pair) = entries
                .iter()
                .zip(entries.iter().skip(1))
                .find(|(left, right)| left > right)
            {
                return Err(format!("map entries out of order: {:?}", [pair.0, pair.1]));
            }
            for (key, value) in entries {
                check_wf(key)?;
                check_wf(value)?;
            }
            rest.iter().try_for_each(check_wf)
        }
        TermKind::List { heads, rest, .. } => {
            heads.iter().try_for_each(check_wf)?;
            if let Some((middle, tails)) = rest {
                check_wf(middle)?;
                tails.iter().try_for_each(check_wf)?;
            }
            Ok(())
        }
        TermKind::Set { elements, rest, .. } => {
            if let Some(pair) = elements
                .iter()
                .zip(elements.iter().skip(1))
                .find(|(left, right)| !le(left, right))
            {
                return Err(format!("set elements out of order: {:?}", [pair.0, pair.1]));
            }
            elements.iter().try_for_each(check_wf)?;
            rest.iter().try_for_each(check_wf)
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    /// Antisymmetry (and its converse): `a.cmp(b) == Equal` exactly when `a == b`, and `a == b`
    /// exactly when the kinds are equal, which is structural equality.
    #[test]
    fn ord_for_term_equal_is_eq(
        base in spec(),
        other in spec(),
        choice in any::<u8>(),
        position in 0usize..32,
    ) {
        let a = base.build();
        let b = related(&base, choice, position, &other).build();
        prop_assert_eq!(a.cmp(&b) == Ordering::Equal, a == b, "{:?} vs {:?}", a, b);
        prop_assert_eq!(a == b, a.kind() == b.kind(), "{:?} vs {:?}", a, b);
        prop_assert_eq!(b.cmp(&a), a.cmp(&b).reverse());
    }

    /// Transitivity: `a <= b` and `b <= c` give `a <= c`, for every order of a triple of
    /// related terms.
    #[test]
    fn ord_for_term_is_transitive(
        base in spec(),
        other in spec(),
        choices in any::<(u8, u8)>(),
        positions in (0usize..32, 0usize..32),
        same_position in any::<bool>(),
    ) {
        let second = if same_position { positions.0 } else { positions.1 };
        let terms = [
            base.build(),
            related(&base, choices.0, positions.0, &other).build(),
            related(&base, choices.1, second, &other).build(),
        ];
        for (i, j, k) in [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)] {
            let (a, b, c) = (&terms[i], &terms[j], &terms[k]);
            if le(a, b) && le(b, c) {
                prop_assert!(le(a, c), "{:?} <= {:?} <= {:?} but not {:?} <= {:?}", a, b, c, a, c);
            }
        }
    }

    /// Well-formedness: every term the public constructors build has sorted map entries and sorted set
    /// elements at every depth. `Term::new` is private and `Term::map` and `Term::set` are the
    /// only constructors of a map or set kind (`with_evaluated_cache` copies an existing kind), so
    /// generating over those constructors with arbitrary children covers every built term.
    #[test]
    fn constructed_collections_are_sorted(base in spec()) {
        let term = base.build();
        prop_assert!(check_wf(&term).is_ok(), "{}", check_wf(&term).unwrap_err());
    }

    #[test]
    fn map_order_fast_path_agrees_with_sort(
        entries in prop::collection::vec((spec(), spec()), 0..16),
        nested in prop::collection::vec((spec(), spec()), 0..8),
    ) {
        let definition = map_definition(0);
        let entries: Vec<_> = entries.into_iter().map(|(key, value)| (key.build(), value.build())).collect();
        let nested: Vec<_> = nested.into_iter().map(|(key, value)| (key.build(), value.build())).collect();
        let general = Term::map(definition.clone(), entries.clone(), None);
        let mut sorted = entries.clone();
        sorted.sort();
        let fast = Term::map(definition.clone(), sorted, None);
        prop_assert_eq!(fast, general);
        let rest = Term::map(definition.clone(), nested, None);
        let actual = Term::map(definition.clone(), entries.clone(), Some(rest.clone()));
        let mut expected_entries = entries;
        let TermKind::Map { entries: rest_entries, .. } = rest.kind() else {
            unreachable!()
        };
        expected_entries.extend(rest_entries.iter().cloned());
        expected_entries.sort();
        let expected = Term::map(definition, expected_entries, None);
        prop_assert_eq!(actual, expected);
    }
}

/// Fixed near misses the generator reaches only by chance: collection definitions that differ in
/// one field, sets that receive duplicates, and the integer spellings `1` and `01`.
#[test]
fn fixed_near_misses_agree_with_equality() {
    // The definition reads both spellings by the kind of `SortInt`, so they are one term.
    let syntax = k_rust_kore::kore::parser::parse_definition(
        r#"[]
        module MAIN
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
        endmodule []"#,
    )
    .unwrap();
    let integers =
        k_rust_backend::definition::BackendDefinition::internalize(&syntax, "MAIN").unwrap();
    let one = integers
        .domain_value(Sort::builtin(BuiltinSort::Int), "1")
        .unwrap();
    let one_again = integers
        .domain_value(Sort::builtin(BuiltinSort::Int), "01")
        .unwrap();
    assert_eq!(one, one_again);
    assert_eq!(one.cmp(&one_again), Ordering::Equal);

    let set = |definition| {
        Term::set(
            list_definition("Set", definition),
            vec![one.clone(), one_again.clone(), one.clone()],
            None,
        )
    };
    let TermKind::Set { elements, .. } = set(0).kind().clone() else {
        panic!("a set with elements is a set");
    };
    // Nilpotent concatenation: the repeats are kept, adjacent, for definedness to see.
    assert_eq!(elements.len(), 3);
    assert!(
        elements
            .iter()
            .zip(elements.iter().skip(1))
            .all(|(left, right)| left == right)
    );
    assert_ne!(set(0), set(1));
    assert_ne!(set(0).cmp(&set(1)), Ordering::Equal);
    assert_eq!(set(0), set(0));
    assert_eq!(set(0).cmp(&set(0)), Ordering::Equal);

    let x = |kind| {
        Term::variable(Variable {
            kind,
            sort: sort(0),
            name: Arc::from("X"),
        })
    };
    assert_ne!(x(VariableKind::Element), x(VariableKind::Set));
    assert_ne!(
        x(VariableKind::Element).cmp(&x(VariableKind::Set)),
        Ordering::Equal
    );
}

/// The derived enum `Sort` was before it became an interned handle: its derived `Eq`, `Ord`,
/// `Hash` and `Debug` are the reference the handle must agree with.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum ReferenceSort {
    Application {
        name: Arc<str>,
        arguments: Vec<ReferenceSort>,
    },
    Variable(Arc<str>),
}

impl ReferenceSort {
    fn build(&self) -> Sort {
        match self {
            Self::Application { name, arguments } => {
                Sort::application(name.clone(), arguments.iter().map(Self::build).collect())
            }
            Self::Variable(name) => Sort::variable(name.clone()),
        }
    }
}

/// A hasher that records the bytes written to it, so that two values hash alike under every
/// hasher exactly when they record the same bytes.
#[derive(Default)]
struct Recorder(Vec<u8>);

impl std::hash::Hasher for Recorder {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }
}

fn recorded(value: &impl std::hash::Hash) -> Vec<u8> {
    let mut recorder = Recorder::default();
    value.hash(&mut recorder);
    recorder.0
}

/// Sort names that share long prefixes, end at and around the 16-byte order key, hold NUL
/// bytes (which the key's zero padding must not confuse with an ended name) and non-ASCII text.
fn sort_name() -> impl Strategy<Value = Arc<str>> {
    let fixed = prop::sample::select(vec![
        "",
        "\0",
        "S",
        "Sort",
        "SortA",
        "SortA\0",
        "SortA\0\0",
        "SortB",
        "SortInt",
        "SortVeryLongName",
        "SortVeryLongNam\0",
        "SortVeryLongName\0",
        "SortVeryLongNameA",
        "SortVeryLongNameB",
        "SortVeryLongNameAB",
        "SortVeryLongNameA\0",
        "Sort\0\0\0\0\0\0\0\0\0\0\0\0",
        "Sort\0\0\0\0\0\0\0\0\0\0\0\0\0",
        "Sort\u{e9}",
        "Sort\u{ff}",
    ]);
    let grown = (
        prop::sample::select(vec![
            "",
            "Sort",
            "SortVeryLong",
            "SortVeryLongName",
            "SortVeryLongNameAB",
        ]),
        "[\0Aa\u{e9}]{0,6}",
    )
        .prop_map(|(prefix, suffix)| format!("{prefix}{suffix}"));
    prop_oneof![fixed.prop_map(String::from), grown].prop_map(Arc::from)
}

fn reference_sort() -> impl Strategy<Value = ReferenceSort> {
    let leaf = prop_oneof![
        3 => sort_name().prop_map(|name| ReferenceSort::Application { name, arguments: Vec::new() }),
        1 => sort_name().prop_map(ReferenceSort::Variable),
    ];
    leaf.prop_recursive(3, 12, 3, |inner| {
        (sort_name(), prop::collection::vec(inner, 0..4))
            .prop_map(|(name, arguments)| ReferenceSort::Application { name, arguments })
    })
}

/// Two sorts that are often equal or nearly equal: the second is the first, one of its
/// arguments, the first with one argument replaced, or an independent sort.
fn reference_sort_pair() -> impl Strategy<Value = (ReferenceSort, ReferenceSort)> {
    (reference_sort(), reference_sort(), any::<u8>()).prop_map(|(first, other, choice)| {
        let second = match (choice % 4, &first) {
            (0, _) => first.clone(),
            (1, ReferenceSort::Application { arguments, .. }) if !arguments.is_empty() => {
                arguments[usize::from(choice) % arguments.len()].clone()
            }
            (2, ReferenceSort::Application { name, arguments }) if !arguments.is_empty() => {
                let mut arguments = arguments.clone();
                let position = usize::from(choice) % arguments.len();
                arguments[position] = other;
                ReferenceSort::Application {
                    name: name.clone(),
                    arguments,
                }
            }
            _ => other,
        };
        (first, second)
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(2048))]

    /// The interned sort handle orders, compares and hashes as the derived enum it replaced:
    /// `cmp` is the order on (variant, name bytes, arguments), `==` is structural equality,
    /// the hash writes the same bytes and `Debug` prints the same text, so every stored term
    /// hash, hash-table iteration order and collection order is unchanged.
    #[test]
    fn interned_sort_agrees_with_the_derived_enum((first, second) in reference_sort_pair()) {
        let (left, right) = (first.build(), second.build());
        prop_assert_eq!(left.cmp(&right), first.cmp(&second), "{:?} vs {:?}", first, second);
        prop_assert_eq!(right.cmp(&left), second.cmp(&first));
        prop_assert_eq!(left == right, first == second, "{:?} vs {:?}", first, second);
        prop_assert_eq!(recorded(&left), recorded(&first));
        prop_assert_eq!(recorded(&right), recorded(&second));
        prop_assert_eq!(format!("{left:?}"), format!("{first:?}"));
        prop_assert_eq!(format!("{left:#?}"), format!("{first:#?}"));
        prop_assert_eq!(left, first.build(), "building a sort twice gives one handle");
        let (left_arguments, first_arguments) = match (&first, left.node()) {
            (ReferenceSort::Application { arguments, .. }, _) => (left.arguments(), arguments.clone()),
            (ReferenceSort::Variable(_), _) => (left.arguments(), Vec::new()),
        };
        prop_assert_eq!(recorded(&left_arguments), recorded(&first_arguments));
        prop_assert_eq!(format!("{left_arguments:?}"), format!("{first_arguments:?}"));
    }
}

/// A builtin sort is the sort of its KORE name however it is built, and its order key does not
/// confuse a NUL byte with the end of a name.
#[test]
fn interned_sort_fixed_cases() {
    for builtin in BuiltinSort::ALL {
        assert_eq!(Sort::builtin(builtin), Sort::simple(builtin.kore_name()));
        assert!(Sort::simple(builtin.kore_name()).is_builtin(builtin));
    }
    let short = Sort::simple("SortA");
    let padded = Sort::simple("SortA\0");
    assert!(short < padded);
    assert_ne!(short, padded);
    let long = Sort::simple("SortVeryLongNameA");
    let longer = Sort::simple("SortVeryLongNameA\0");
    assert!(long < longer);
    assert!(Sort::simple("SortVeryLongNameB") > longer);
    assert!(Sort::simple("Sort") < Sort::variable("Sort"));
    assert!(
        Sort::application("SortList", vec![Sort::simple("SortA")])
            < Sort::application("SortList", vec![Sort::simple("SortB")])
    );
}
