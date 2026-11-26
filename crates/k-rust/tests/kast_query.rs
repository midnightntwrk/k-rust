//! One-call questions about a K term, asked of terms read from KAST text.

use std::sync::Arc;

use k_rust::definition::{Attributes, Definition, FlatModule, ProductionItem, Sentence};
use k_rust::kast::parser::{parse_sort, parse_term};
use k_rust::kast::query::{CellCatalog, cells, first_difference, sequence_items, tokens};
use k_rust::kast::{Label, Sort, Term};

fn term(text: &str) -> Term {
    parse_term(text).unwrap()
}

fn paths(found: impl IntoIterator<Item = Vec<u32>>) -> Vec<Vec<u32>> {
    found.into_iter().collect()
}

#[test]
fn the_first_difference_is_the_first_differing_node_in_pre_order() {
    let left = term(r#"`f`(`g`(X), #token("1", "Int"), `h`(.KList))"#);
    assert_eq!(first_difference(&left, &left.clone()), None);
    let cases = [
        (
            r#"`f`(`g`(Y), #token("1", "Int"), `h`(.KList))"#,
            vec![0, 0],
        ),
        (r#"`f`(`g`(X), #token("2", "Int"), `k`(.KList))"#, vec![1]),
        (r#"`f`(`g`(X), #token("1", "Int"))"#, vec![]),
        (r#"`e`(`g`(X), #token("1", "Int"), `h`(.KList))"#, vec![]),
    ];
    for (right, expected) in cases {
        let right = term(right);
        let path = first_difference(&left, &right).expect("the terms differ");
        assert_eq!(path, expected, "{right}");
        assert!(left.at_path(&path).is_some() && right.at_path(&path).is_some());
    }
}

/// `~>` is associative with unit `.K`: a nested sequence's items are the outer sequence's, `.K`
/// has none, and a term that is not a sequence is its own one item.
#[test]
fn sequence_items_flatten_nested_computations() {
    let nested = Term::Sequence(vec![
        term("`a`(.KList)"),
        Term::Sequence(vec![term("`b`(.KList)"), Term::Sequence(vec![])]),
        term("`c`(.KList)"),
    ]);
    let items = sequence_items(&nested);
    assert_eq!(
        items
            .iter()
            .map(|item| item.term.to_string())
            .collect::<Vec<_>>(),
        ["a(.KList)", "b(.KList)", "c(.KList)"]
    );
    assert_eq!(
        paths(items.into_iter().map(|item| item.path)),
        [vec![0], vec![1, 0], vec![2]]
    );
    assert!(sequence_items(&term(".K")).is_empty());
    let single = term("`a`(.KList)");
    assert_eq!(sequence_items(&single).len(), 1);
    assert_eq!(sequence_items(&single)[0].path, Vec::<u32>::new());
}

#[test]
fn tokens_are_listed_in_pre_order_and_filtered_by_sort() {
    let program = term(r#"`f`(#token("1", "Int"), `g`(#token("x", "Id"), #token("2", "Int")))"#);
    let all = tokens(&program, None);
    assert_eq!(
        paths(all.into_iter().map(|token| token.path)),
        [vec![0], vec![1, 0], vec![1, 1]]
    );
    let int = parse_sort("Int").unwrap();
    assert_eq!(
        paths(
            tokens(&program, Some(&int))
                .into_iter()
                .map(|token| token.path)
        ),
        [vec![0], vec![1, 1]]
    );
}

/// A cell is an application of a label the definition declares with the `cell` attribute; its
/// name is the one its syntax gives it, whatever the label's spelling.
#[test]
fn cells_are_the_applications_of_the_definitions_cell_labels() {
    let cell = |label: &str, name: &str, sort: &str| {
        let mut attributes = Attributes::default();
        attributes.insert("cell", serde_json::json!(""));
        Arc::new(Sentence::Production {
            label: Some(Label::new(label)),
            parameters: vec![],
            sort: Sort::new(sort),
            items: vec![
                ProductionItem::Terminal(format!("<{name}>")),
                ProductionItem::NonTerminal {
                    sort: Sort::new("K"),
                    name: None,
                },
                ProductionItem::Terminal(format!("</{name}>")),
            ],
            attributes,
        })
    };
    let definition = Definition {
        main_module: "MAIN".into(),
        modules: vec![FlatModule {
            name: "MAIN".into(),
            imports: vec![],
            local_sentences: vec![
                cell("<T>", "T", "TCell"),
                cell("KCellLabel", "k", "KCell"),
                Arc::new(Sentence::Production {
                    label: Some(Label::new("<notACell>")),
                    parameters: vec![],
                    sort: Sort::new("Exp"),
                    items: vec![ProductionItem::Terminal("x".into())],
                    attributes: Attributes::default(),
                }),
            ],
            attributes: Attributes::default(),
        }],
        attributes: Attributes::default(),
    };
    let catalog = CellCatalog::of(&definition);
    let configuration = term("`<T>`(`KCellLabel`(`<notACell>`(.KList)), `KCellLabel`(.K))");
    let found = cells(&configuration, &catalog, None);
    assert_eq!(
        found
            .iter()
            .map(|cell| (cell.name, cell.located.path.clone()))
            .collect::<Vec<_>>(),
        [("T", vec![]), ("k", vec![0]), ("k", vec![1])]
    );
    assert_eq!(cells(&configuration, &catalog, Some("k")).len(), 2);
    assert!(cells(&configuration, &CellCatalog::default(), None).is_empty());
}
