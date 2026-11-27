//! `kore::canonical::order_collections`: the unit, associativity and (SET, MAP) commutativity
//! laws of kk:t34-collection-values [ruling.kore] (2)(b), keyed on the hook attributes of the
//! written declarations (kk:t405-hook-attribute [ruling.kore] (2), (3) and (5)); and
//! `CollectionLaws::overlap`, the SET and MAP concatenations whose operands certainly share an
//! element or a key, which have no value (kk:t35-set-concat-overlap).
//!
//! The definition is `fixtures/canonical-collections.kore`; every pattern is KORE text written
//! here or in a fixture and read with the crate's own parser.

use k_rust_kore::kore::ast::{Attributes, Definition, Pattern, Sentence};
use k_rust_kore::kore::canonical::{
    CollectionLaws, Overlap, order_collections, order_sentence_collections,
};
use k_rust_kore::kore::parser::{parse_definition, parse_pattern};
use k_rust_kore::kore::validity::violations;

const SET: &str = "Lbl'Unds'Set'Unds'";
const SET_UNIT: &str = "Lbl'Stop'Set{}()";
const MAP: &str = "Lbl'Unds'Map'Unds'";
const MAP_UNIT: &str = "Lbl'Stop'Map{}()";
const LIST: &str = "Lbl'Unds'List'Unds'";
const LIST_UNIT: &str = "Lbl'Stop'List{}()";
const RANGE_MAP: &str = "Lbl'Unds'RangeMap'Unds'";
const RANGE_MAP_UNIT: &str = "Lbl'Stop'RangeMap{}()";
const UNION: &str = "Lbl'Unds'Union'Unds'";
const INT_SET: &str = "Lbl'Unds'IntSet'Unds'";
const INT_SET_UNIT: &str = "Lbl'Stop'IntSet{}()";
const ACCOUNTS: &str = "Lbl'Unds'AcctCellMap'Unds'";
const ACCOUNTS_UNIT: &str = "Lbl'Stop'AcctCellMap{}()";

fn definition() -> Definition {
    let definition = parse_definition(include_str!("fixtures/canonical-collections.kore")).unwrap();
    assert_eq!(violations(&definition), []);
    definition
}

fn int(n: u32) -> String {
    format!("\\dv{{SortInt{{}}}}(\"{n}\")")
}

fn k_item(n: u32) -> String {
    format!("inj{{SortInt{{}}, SortKItem{{}}}}({})", int(n))
}

fn set_item(n: u32) -> String {
    format!("LblSetItem{{}}({})", k_item(n))
}

fn list_item(n: u32) -> String {
    format!("LblListItem{{}}({})", k_item(n))
}

fn binding(key: u32, value: u32) -> String {
    format!(
        "Lbl'UndsPipe'-'-GT-Unds'{{}}({}, {})",
        k_item(key),
        k_item(value)
    )
}

fn range_binding(key: u32, value: u32) -> String {
    format!(
        "Lbl'Unds'r'PipeSlsh'-'-GT-Unds'{{}}({}, {})",
        k_item(key),
        k_item(value)
    )
}

fn int_set_item(n: u32) -> String {
    format!("LblIntSetItem{{}}({})", int(n))
}

fn account(id: u32, balance: u32) -> String {
    let key = format!("Lbl'-LT-'id'-GT-'{{}}({})", int(id));
    format!(
        "LblAcctCellMapItem{{}}({key}, Lbl'-LT-'acct'-GT-'{{}}({key}, Lbl'-LT-'bal'-GT-'{{}}({})))",
        int(balance)
    )
}

fn concat(symbol: &str, left: &str, right: &str) -> String {
    format!("{symbol}{{}}({left}, {right})")
}

/// The right-nested chain of `operands` under `symbol`, the form the law writes.
fn chain(symbol: &str, operands: &[String]) -> String {
    let (last, rest) = operands.split_last().expect("one operand at least");
    rest.iter().rev().fold(last.clone(), |chain, operand| {
        concat(symbol, operand, &chain)
    })
}

fn parsed(text: &str) -> Pattern {
    parse_pattern(text).unwrap()
}

fn ordered_with(laws: &CollectionLaws, text: &str) -> Pattern {
    let mut pattern = parsed(text);
    order_collections(&mut pattern, laws);
    pattern
}

fn ordered(text: &str) -> Pattern {
    ordered_with(&CollectionLaws::of(&definition()), text)
}

/// One SET end as two executors print it, in different element orders and nestings and with a
/// unit at different places, is one form: the right-nested chain of its elements in order.
#[test]
fn two_prints_of_one_set_end_are_one_form() {
    let first = include_str!("fixtures/canonical-collections-set-end-a.kore");
    let second = include_str!("fixtures/canonical-collections-set-end-b.kore");
    assert_ne!(parsed(first), parsed(second));
    let expected = parsed(&chain(SET, &[set_item(1), set_item(2), set_item(3)]));
    assert_eq!(ordered(first), expected);
    assert_eq!(ordered(second), expected);
    // `\right-assoc` and `\left-assoc` are notation for a nest, and are read as one.
    let associated = format!(
        "\\right-assoc{{}}({SET}{{}}({}, {}, {SET_UNIT}, {}))",
        set_item(3),
        set_item(1),
        set_item(2)
    );
    assert_eq!(ordered(&associated), expected);
    let left = format!(
        "\\left-assoc{{}}({SET}{{}}({}, {}, {}))",
        set_item(2),
        set_item(3),
        set_item(1)
    );
    assert_eq!(ordered(&left), expected);
}

/// Two prints of one library MAP end, and of one cell collection's MAP end inside its cell, are
/// one form each.
#[test]
fn two_prints_of_one_map_end_are_one_form() {
    let first = concat(
        MAP,
        &concat(MAP, &binding(2, 20), MAP_UNIT),
        &concat(MAP, &binding(1, 10), &binding(3, 30)),
    );
    let second = chain(MAP, &[binding(3, 30), binding(1, 10), binding(2, 20)]);
    assert_ne!(parsed(&first), parsed(&second));
    let expected = parsed(&chain(
        MAP,
        &[binding(1, 10), binding(2, 20), binding(3, 30)],
    ));
    assert_eq!(ordered(&first), expected);
    assert_eq!(ordered(&second), expected);

    let cell = |collection: String| format!("Lbl'-LT-'accts'-GT-'{{}}({collection})");
    let first = cell(concat(
        ACCOUNTS,
        &concat(ACCOUNTS, ACCOUNTS_UNIT, &account(7, 1)),
        &account(5, 2),
    ));
    let second = cell(chain(ACCOUNTS, &[account(5, 2), account(7, 1)]));
    assert_ne!(parsed(&first), parsed(&second));
    assert_eq!(ordered(&first), ordered(&second));
    assert_eq!(ordered(&second), parsed(&second));
}

/// A LIST keeps its order: its nest is flattened and its units dropped, and nothing else. Its two
/// orders stay two forms, which a step that sorted a LIST would make one.
#[test]
fn a_list_end_keeps_its_element_order() {
    let written = concat(
        LIST,
        &concat(LIST, &list_item(3), LIST_UNIT),
        &concat(LIST, &list_item(1), &list_item(2)),
    );
    let expected = chain(LIST, &[list_item(3), list_item(1), list_item(2)]);
    assert_eq!(ordered(&written), parsed(&expected));
    let other = chain(LIST, &[list_item(1), list_item(2), list_item(3)]);
    assert_ne!(ordered(&written), ordered(&other));
    // One element left is that element; none left is a unit.
    assert_eq!(
        ordered(&concat(LIST, LIST_UNIT, &list_item(1))),
        parsed(&list_item(1))
    );
    assert_eq!(
        ordered(&concat(SET, SET_UNIT, &concat(SET, SET_UNIT, SET_UNIT))),
        parsed(SET_UNIT)
    );
}

/// No idempotence: a SET written with one element twice keeps both copies, and a MAP with one key
/// bound twice keeps both bindings. Such a term has no value (kk:t35-set-concat-overlap), which
/// is evaluation's to say, not this form's.
#[test]
fn a_repeated_element_is_kept() {
    let written = chain(
        SET,
        &[set_item(2), set_item(1), SET_UNIT.to_owned(), set_item(2)],
    );
    let expected = chain(SET, &[set_item(1), set_item(2), set_item(2)]);
    assert_eq!(ordered(&written), parsed(&expected));
    let written = chain(MAP, &[binding(1, 2), binding(1, 1)]);
    assert_eq!(
        ordered(&written),
        parsed(&chain(MAP, &[binding(1, 1), binding(1, 2)]))
    );
}

/// An opaque rest, a variable operand, comes after every element, though `Pattern`'s own order
/// puts a variable before an application. Two opaque rests keep their written order: no order
/// that does not depend on their names separates them.
#[test]
fn an_opaque_rest_comes_after_the_elements() {
    let written = chain(
        SET,
        &["Rest:SortSet{}".to_owned(), set_item(2), set_item(1)],
    );
    let expected = chain(
        SET,
        &[set_item(1), set_item(2), "Rest:SortSet{}".to_owned()],
    );
    assert_eq!(ordered(&written), parsed(&expected));
    let two =
        |first: &str, second: &str| chain(SET, &[first.to_owned(), set_item(1), second.to_owned()]);
    let ab = two("A:SortSet{}", "B:SortSet{}");
    let ba = two("B:SortSet{}", "A:SortSet{}");
    assert_eq!(
        ordered(&ab),
        parsed(&chain(
            SET,
            &[
                set_item(1),
                "A:SortSet{}".to_owned(),
                "B:SortSet{}".to_owned()
            ]
        ))
    );
    assert_ne!(ordered(&ab), ordered(&ba));
}

/// The law is keyed on the hooks: a symbol shaped like the library's set concatenation, at its
/// very sort, with `assoc`, `comm`, `idem` and `unit` written on it but no `SET.concat` hook,
/// keeps the order and nesting it is written with, its unit-like operand included; so does a
/// hooked concatenation at a sort hooked `SET.Set` that fails kk:t405-hook-attribute
/// [ruling.kore] (2)'s test, its element taking an Int and it being no cell collection's, and
/// one at a sort whose element takes a KItem but carries no `SET.element` hook.
#[test]
fn only_a_hooked_concatenation_at_a_sort_that_passes_the_test_is_ordered() {
    let bare_item = |n: u32| format!("LblBareSetItem{{}}({})", k_item(n));
    for written in [
        concat(
            UNION,
            &concat(UNION, &set_item(3), SET_UNIT),
            &concat(UNION, &set_item(1), &set_item(2)),
        ),
        concat(
            INT_SET,
            &concat(INT_SET, &int_set_item(3), INT_SET_UNIT),
            &concat(INT_SET, &int_set_item(1), &int_set_item(2)),
        ),
        concat(
            "Lbl'Unds'BareSet'Unds'",
            &concat(
                "Lbl'Unds'BareSet'Unds'",
                &bare_item(3),
                "Lbl'Stop'BareSet{}()",
            ),
            &concat("Lbl'Unds'BareSet'Unds'", &bare_item(1), &bare_item(2)),
        ),
    ] {
        assert_eq!(ordered(&written), parsed(&written), "{written}");
    }
    // The library concatenation in the same place is ordered, so the pins above are not vacuous.
    let library = concat(
        SET,
        &concat(SET, &set_item(3), SET_UNIT),
        &concat(SET, &set_item(1), &set_item(2)),
    );
    assert_ne!(ordered(&library), parsed(&library));
    // A definition that declares no collection gives no law.
    let empty = parse_definition("[]\nmodule M\nendmodule []\n").unwrap();
    assert_eq!(
        ordered_with(&CollectionLaws::of(&empty), &library),
        parsed(&library)
    );
}

/// A RangeMap gets no step: kk:t34-collection-values rules LIST, SET and MAP only.
#[test]
fn a_range_map_is_left_as_written() {
    let written = concat(
        RANGE_MAP,
        &concat(RANGE_MAP, &range_binding(3, 30), RANGE_MAP_UNIT),
        &range_binding(1, 10),
    );
    assert_eq!(ordered(&written), parsed(&written));
}

/// The step applies everywhere in a pattern, from the leaves up: a set inside an element of a
/// set, and a collection under a connective.
#[test]
fn collections_are_ordered_inside_other_patterns() {
    let inner = |first: u32, second: u32| {
        format!(
            "LblSetItem{{}}(inj{{SortSet{{}}, SortKItem{{}}}}({}))",
            concat(SET, &set_item(first), &set_item(second))
        )
    };
    let written = format!(
        "\\and{{SortSet{{}}}}({}, Rest:SortSet{{}})",
        concat(SET, &inner(2, 1), &set_item(9))
    );
    let expected = format!(
        "\\and{{SortSet{{}}}}({}, Rest:SortSet{{}})",
        concat(SET, &set_item(9), &inner(1, 2))
    );
    assert_eq!(ordered(&written), parsed(&expected));
}

/// The laws read from the cell collection fixtures the query tests use, written apart from this
/// law: a SET and a MAP cell collection's sort each pass kk:t405-hook-attribute [ruling.kore]
/// (5)'s test, so a nest of its concatenation is flattened, its unit dropped and its element put
/// before the opaque rest.
#[test]
fn a_cell_collection_of_another_fixture_is_ordered() {
    for (fixture, written, expected) in [
        (
            include_str!("fixtures/cell-collection-set.kore"),
            "Lbl'Unds'XCellSet'Unds'{}(Rest:SortXCellSet{}, Lbl'Unds'XCellSet'Unds'{}(Lbl'Stop'XCellSet{}(), LblXCellSetItem{}(X:SortXCell{})))",
            "Lbl'Unds'XCellSet'Unds'{}(LblXCellSetItem{}(X:SortXCell{}), Rest:SortXCellSet{})",
        ),
        (
            include_str!("fixtures/cell-collection-map.kore"),
            "Lbl'Unds'AcctCellMap'Unds'{}(Rest:SortAcctCellMap{}, Lbl'Unds'AcctCellMap'Unds'{}(Lbl'Stop'AcctCellMap{}(), LblAcctCellMapItem{}(K:SortIdCell{}, A:SortAcctCell{})))",
            "Lbl'Unds'AcctCellMap'Unds'{}(LblAcctCellMapItem{}(K:SortIdCell{}, A:SortAcctCell{}), Rest:SortAcctCellMap{})",
        ),
    ] {
        let laws = CollectionLaws::of(&parse_definition(fixture).unwrap());
        assert_eq!(ordered_with(&laws, written), parsed(expected), "{written}");
    }
}

/// At a sentence the step orders the patterns that state its theory and leaves its attributes as
/// written.
#[test]
fn a_sentence_has_its_pattern_ordered_and_its_attributes_kept() {
    let written = concat(SET, &set_item(2), &set_item(1));
    let mut sentence = Sentence::Axiom {
        parameters: Vec::new(),
        pattern: Box::new(parsed(&written)),
        attributes: Attributes(vec![parsed(&written)]),
    };
    order_sentence_collections(&mut sentence, &CollectionLaws::of(&definition()));
    let Sentence::Axiom {
        pattern,
        attributes,
        ..
    } = sentence
    else {
        unreachable!("an axiom stays an axiom")
    };
    assert_eq!(*pattern, parsed(&concat(SET, &set_item(1), &set_item(2))));
    assert_eq!(attributes.0, [parsed(&written)]);
}

/// `CollectionLaws::constructs` names the element, concatenation and unit symbols of the sorts
/// the laws hold at, each told from its hook, never from its name: a symbol named `SetItem` that
/// is declared without a hook is no collection symbol, nor is one of a sort that fails the test.
#[test]
fn the_collection_symbols_are_told_from_their_hooks() {
    let laws = CollectionLaws::of(&definition());
    for name in [
        "LblSetItem",
        SET,
        "Lbl'Stop'Set",
        "LblListItem",
        LIST,
        "Lbl'Stop'List",
        "Lbl'UndsPipe'-'-GT-Unds'",
        MAP,
        "Lbl'Stop'Map",
    ] {
        assert!(laws.constructs(name), "{name}");
    }
    for name in [
        "Lbl'Unds'BareSet'Unds'",
        "Lbl'Unds'RangeMap'Unds'",
        "LblBareSetItem",
    ] {
        assert!(!laws.constructs(name), "{name}");
    }
    let unhooked = parse_definition(
        "[]\nmodule M\n  sort SortKItem{} []\n  sort SortSet{} []\n  \
         symbol LblSetItem{}(SortKItem{}) : SortSet{} [function{}()]\n  \
         symbol Lbl'Unds'Set'Unds'{}(SortSet{}, SortSet{}) : SortSet{} [function{}()]\n\
         endmodule []\n",
    )
    .unwrap();
    let laws = CollectionLaws::of(&unhooked);
    assert!(!laws.constructs("LblSetItem"));
    assert!(!laws.constructs(SET));
}

/// The one sort of a definition whose element symbol `element` is declared with `arguments`.
fn one_collection(sort: &str, hook: &str, element: &str, arguments: &str) -> Definition {
    let definition = parse_definition(&format!(
        "[]\nmodule M\n  sort SortKItem{{}} []\n  \
         hooked-sort Sort{sort}{{}} [element{{}}({element}{{}}()), hook{{}}(\"{hook}.{sort}\"), \
         unit{{}}(Lbl'Stop'{sort}{{}}())]\n  \
         hooked-symbol Lbl'Stop'{sort}{{}}() : Sort{sort}{{}} [function{{}}(), \
         hook{{}}(\"{hook}.unit\"), total{{}}()]\n  \
         hooked-symbol {element}{{}}({arguments}) : Sort{sort}{{}} [function{{}}(), \
         hook{{}}(\"{hook}.element\"), total{{}}()]\nendmodule []\n"
    ))
    .unwrap();
    assert_eq!(violations(&definition), []);
    definition
}

#[test]
fn an_element_is_named_only_at_the_arity_its_hook_gives() {
    const BINDING: &str = "Lbl'UndsPipe'-'-GT-Unds'";
    // A map element is a key and a value.
    let two = CollectionLaws::of(&one_collection(
        "Map",
        "MAP",
        BINDING,
        "SortKItem{}, SortKItem{}",
    ));
    assert!(two.constructs(BINDING));
    // Contrast: one argument, or a set element of two, is given no meaning by the hook.
    let one = CollectionLaws::of(&one_collection("Map", "MAP", BINDING, "SortKItem{}"));
    assert!(!one.constructs(BINDING));
    let set_two = CollectionLaws::of(&one_collection(
        "Set",
        "SET",
        "LblSetItem",
        "SortKItem{}, SortKItem{}",
    ));
    assert!(!set_two.constructs("LblSetItem"));
    let set_one = CollectionLaws::of(&one_collection("Set", "SET", "LblSetItem", "SortKItem{}"));
    assert!(set_one.constructs("LblSetItem"));
    // These sorts have no concatenation, and the unit is named on the element's condition.
    assert!(two.constructs("Lbl'Stop'Map"));
    assert!(set_one.constructs("Lbl'Stop'Set"));
}

fn overlap(text: &str) -> Option<Overlap> {
    CollectionLaws::of(&definition()).overlap(&parsed(text))
}

fn found(concatenation: &str, shared: &str) -> Option<Overlap> {
    Some(Overlap {
        concatenation: concatenation.to_owned(),
        shared: parsed(shared),
    })
}

/// A SET concatenation whose operands share an element has no value: the overlap is found, at
/// the concatenation, naming the element, whatever the nesting and order it is written in.
#[test]
fn a_set_with_an_element_written_twice_overlaps() {
    let written = concat(
        SET,
        &concat(SET, &set_item(1), SET_UNIT),
        &concat(SET, &set_item(2), &set_item(1)),
    );
    assert_eq!(overlap(&written), found(SET, &set_item(1)));
    // Contrast: distinct elements give none.
    let distinct = chain(SET, &[set_item(1), set_item(2), set_item(3)]);
    assert_eq!(overlap(&distinct), None);
}

/// A MAP concatenation whose operands bind one key has no value, whatever the values: the
/// overlap names the key.
#[test]
fn a_map_binding_one_key_twice_overlaps() {
    let written = chain(MAP, &[binding(1, 10), binding(2, 20), binding(1, 11)]);
    assert_eq!(overlap(&written), found(MAP, &k_item(1)));
    // Contrast: one value under two keys gives none, so the key, not the value, is compared.
    let apart = chain(MAP, &[binding(1, 10), binding(2, 10)]);
    assert_eq!(overlap(&apart), None);
}

/// An overlap is found at any depth: here inside an element of a set whose own elements are
/// apart.
#[test]
fn an_overlap_inside_an_element_is_found() {
    let inner = format!(
        "LblSetItem{{}}(inj{{SortSet{{}}, SortKItem{{}}}}({}))",
        concat(SET, &set_item(1), &set_item(1))
    );
    let written = format!(
        "\\and{{SortSet{{}}}}({}, Rest:SortSet{{}})",
        concat(SET, &inner, &set_item(2))
    );
    assert_eq!(overlap(&written), found(SET, &set_item(1)));
}

/// Elements are compared in the collection form: two elements that are sets written in
/// different orders are one element, and the overlap names it in that form.
#[test]
fn elements_equal_after_ordering_overlap() {
    let inner = |first: u32, second: u32| {
        format!(
            "LblSetItem{{}}(inj{{SortSet{{}}, SortKItem{{}}}}({}))",
            concat(SET, &set_item(first), &set_item(second))
        )
    };
    assert_ne!(parsed(&inner(1, 2)), parsed(&inner(2, 1)));
    let written = concat(SET, &inner(2, 1), &inner(1, 2));
    assert_eq!(overlap(&written), found(SET, &inner(1, 2)));
}

/// A LIST with an item written twice is a value: LIST.concat is defined on every pair of lists.
#[test]
fn a_list_with_a_repeated_item_does_not_overlap() {
    let written = chain(LIST, &[list_item(1), list_item(2), list_item(1)]);
    assert_eq!(overlap(&written), None);
}

/// The check is keyed on the hooks, as the laws are: a symbol shaped and named like a set
/// concatenation without the `SET.concat` hook gives none, nor does one named exactly as the
/// library's in a definition where it carries no hook.
#[test]
fn an_unhooked_concatenation_does_not_overlap() {
    assert_eq!(overlap(&concat(UNION, &set_item(1), &set_item(1))), None);
    // The hooked concatenation in the same place overlaps, so the pin above is not vacuous.
    let hooked = concat(SET, &set_item(1), &set_item(1));
    assert_eq!(overlap(&hooked), found(SET, &set_item(1)));
    let unhooked = parse_definition(
        "[]\nmodule M\n  sort SortKItem{} []\n  sort SortSet{} []\n  \
         symbol LblSetItem{}(SortKItem{}) : SortSet{} [function{}()]\n  \
         symbol Lbl'Unds'Set'Unds'{}(SortSet{}, SortSet{}) : SortSet{} [function{}()]\n\
         endmodule []\n",
    )
    .unwrap();
    assert_eq!(
        CollectionLaws::of(&unhooked).overlap(&parsed(&hooked)),
        None
    );
}

/// Variables need no case of their own: one variable element written twice overlaps; two
/// different variables, or an opaque rest written twice, may be apart, and give none.
#[test]
fn variables_overlap_only_when_written_alike() {
    let item = |name: &str| format!("LblSetItem{{}}({name}:SortKItem{{}})");
    assert_eq!(
        overlap(&concat(SET, &item("X"), &item("X"))),
        found(SET, &item("X"))
    );
    assert_eq!(overlap(&concat(SET, &item("X"), &item("Y"))), None);
    assert_eq!(
        overlap(&chain(
            SET,
            &[
                "Rest:SortSet{}".to_owned(),
                set_item(1),
                "Rest:SortSet{}".to_owned()
            ]
        )),
        None
    );
}

/// A key that is no term may denote several values, of which only some coincide, and is never
/// compared: an `\or` of two keys bound twice gives none.
#[test]
fn a_key_that_is_no_term_is_not_compared() {
    let key = format!("\\or{{SortKItem{{}}}}({}, {})", k_item(1), k_item(2));
    let bind = |value: u32| format!("Lbl'UndsPipe'-'-GT-Unds'{{}}({key}, {})", k_item(value));
    assert_eq!(overlap(&concat(MAP, &bind(10), &bind(11))), None);
}
