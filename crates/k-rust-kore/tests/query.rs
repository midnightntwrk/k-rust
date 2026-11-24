//! One-call questions about a definition, answered from its written text alone.

use k_rust_kore::kore::ast::Definition;
use k_rust_kore::kore::parser::parse_definition;
use k_rust_kore::kore::query::{Filter, SentenceKind, cells, collections, sentences};

/// A configuration as krust writes it (`cell` alone) beside one as another frontend may write it
/// (`cellName` and `topcell` as well), with a collection of cells.
const DEFINITION: &str = include_str!("fixtures/query-cells.kore");

fn definition() -> Definition {
    parse_definition(DEFINITION).unwrap()
}

fn names(answer: &[k_rust_kore::kore::query::Located<'_>]) -> Vec<String> {
    answer
        .iter()
        .map(|located| format!("{}#{}", located.module, located.index))
        .collect()
}

#[test]
fn sentences_are_selected_by_kind_module_attribute_hook_and_label() {
    let definition = definition();
    let select = |filter| names(&sentences(&definition, filter));
    assert_eq!(
        select(Filter {
            kind: Some(SentenceKind::Symbol),
            attribute: Some("cell"),
            ..Filter::default()
        }),
        ["CELLS#5", "CELLS#6", "CELLS#7"]
    );
    assert_eq!(
        select(Filter {
            hook: Some("INT.add"),
            ..Filter::default()
        }),
        ["CELLS#8"]
    );
    assert_eq!(
        select(Filter {
            kind: Some(SentenceKind::Axiom),
            label: Some("plus-zero"),
            ..Filter::default()
        }),
        ["CELLS#9"]
    );
    assert_eq!(
        select(Filter {
            kind: Some(SentenceKind::Claim),
            ..Filter::default()
        }),
        ["SPEC#1"]
    );
    assert_eq!(
        select(Filter {
            module: Some("SPEC"),
            ..Filter::default()
        }),
        ["SPEC#0", "SPEC#1"]
    );
    assert_eq!(
        select(Filter {
            kind: Some(SentenceKind::Sort),
            hook: Some("MAP.Map"),
            ..Filter::default()
        }),
        ["CELLS#3", "CELLS#14"]
    );
}

#[test]
fn cells_report_only_what_their_declarations_write() {
    let definition = definition();
    let answer = cells(&definition)
        .iter()
        .map(|cell| (cell.located.index, cell.cell_name, cell.topcell))
        .collect::<Vec<_>>();
    assert_eq!(
        answer,
        [(5, None, false), (6, Some("top"), true), (7, Some("account"), false)]
    );
    let none = parse_definition("[]\nmodule M\n  sort SortK{} []\nendmodule []\n").unwrap();
    assert!(cells(&none).is_empty());
}

/// A collection's roles are read from the sort's attributes and from its symbols' hooks, and its
/// cell symbols are the cells its element symbols hold; a sort hooked to no collection
/// (`BYTES.Bytes`) is none.
#[test]
fn collections_list_each_roles_symbols_and_the_cells_they_hold() {
    let definition = definition();
    let answer = collections(&definition);
    let indices = |list: &[k_rust_kore::kore::query::Located<'_>]| {
        list.iter().map(|located| located.index).collect::<Vec<_>>()
    };
    let summary = answer
        .iter()
        .map(|collection| {
            (
                collection.located.index,
                collection.hook,
                indices(&collection.concat),
                indices(&collection.unit),
                indices(&collection.element),
                collection
                    .cells
                    .iter()
                    .map(|cell| cell.located.index)
                    .collect::<Vec<_>>(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        summary,
        [
            (3, "MAP.Map", vec![13], vec![12], vec![11], vec![7]),
            (14, "MAP.Map", vec![], vec![], vec![15], vec![]),
        ]
    );
}
