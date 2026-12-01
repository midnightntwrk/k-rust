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
        [
            (5, None, false),
            (6, Some("top"), true),
            (7, Some("account"), false)
        ]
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

mod cell_collection {
    //! kk:t405-hook-attribute [ruling.kore] (5)'s reader test, on the shapes it cites:
    //! t39-cell-collection-map/kore.txt:12, 24, 26, 30, 44, 48 (a Map collection of `<acct>`
    //! keyed by `<id>`) and t261-cell-nojunk-finite/kore.txt:4, 20, 30, 32, 36, 38 (a Set
    //! collection of `<x>`), each copied whole with the declarations of the sorts they name.

    use k_rust_kore::kore::ast::{Definition, Pattern, Sentence, Sort};
    use k_rust_kore::kore::parser::parse_definition;
    use k_rust_kore::kore::query::{
        CellCollectionHook, cell_collection_key_equations, cell_collection_parts,
        cell_collection_sort, collection_hooks_node, collections,
    };

    /// The map fixture with the sentences of the module text `sentences` added to its module.
    fn map_with(sentences: &str) -> Definition {
        let mut definition = map();
        let added = parse_definition(&format!("[]\nmodule ADDED\n{sentences}\nendmodule []\n"))
            .unwrap();
        definition.modules[0]
            .sentences
            .extend(added.modules.into_iter().flat_map(|module| module.sentences));
        definition
    }

    /// The key function of t39 kore.txt:325-341, `AcctCellMapKey(<acct>(Key, _)) = Key`, in the
    /// compiled form (the instance bound by a requirement `\in`), declared under `name`.
    fn key_function(name: &str) -> String {
        format!(
            r#"
  symbol {name}{{}}(SortAcctCell{{}}) : SortIdCell{{}} [function{{}}(), total{{}}()]
  axiom{{R}} \implies{{R}} (
    \and{{R}}(\top{{R}}(), \and{{R}} (
        \in{{SortAcctCell{{}}, R}} (X0:SortAcctCell{{}},
          Lbl'-LT-'acct'-GT-'{{}}(VarKey:SortIdCell{{}},Var'Unds'DotVar0:SortBalCell{{}})),
        \top{{R}} ())),
    \equals{{SortIdCell{{}},R}} ({name}{{}}(X0:SortAcctCell{{}}),
     \and{{SortIdCell{{}}}} (VarKey:SortIdCell{{}}, \top{{SortIdCell{{}}}}())))
  [UNIQUE'Unds'ID{{}}("{name}")]
"#
        )
    }

    /// The key of a Map cell collection's instance is read from the one function whose one
    /// equation projects an argument out of an instance cell's application, found by that shape:
    /// here a function of another name than the compiler's, whose equation's right side is the
    /// instance's first argument, at position 0. The cause is the shape: the same function whose
    /// equation's right side is a constant is no key equation, and a second equation of the
    /// function makes it none either.
    #[test]
    fn the_key_equation_of_a_map_cell_collection_is_found_by_its_shape() {
        let definition = map_with(&key_function("projectId"));
        let parts = cell_collection_parts(&definition, "SortAcctCellMap").unwrap();
        let found = cell_collection_key_equations(&definition, &parts);
        assert_eq!(
            found
                .iter()
                .map(|equation| (equation.function, equation.cell, equation.position))
                .collect::<Vec<_>>(),
            [("projectId", "Lbl'-LT-'acct'-GT-'", 0)]
        );
        let two = map_with(&format!(
            "{}{}",
            key_function("projectId"),
            key_function("otherId")
        ));
        let parts = cell_collection_parts(&two, "SortAcctCellMap").unwrap();
        assert_eq!(cell_collection_key_equations(&two, &parts).len(), 2);
        // Contrast: no equation, a right side that projects nothing, a second equation.
        let none = map();
        let parts = cell_collection_parts(&none, "SortAcctCellMap").unwrap();
        assert!(cell_collection_key_equations(&none, &parts).is_empty());
        let constant = map_with(
            r#"
  symbol constId{}(SortAcctCell{}) : SortIdCell{} [function{}(), total{}()]
  symbol someId{}() : SortIdCell{} [constructor{}(), functional{}()]
  axiom{R} \equals{SortIdCell{},R} (
      constId{}(Lbl'-LT-'acct'-GT-'{}(VarKey:SortIdCell{},VarB:SortBalCell{})),
      \and{SortIdCell{}} (someId{}(), \top{SortIdCell{}}()))
  [UNIQUE'Unds'ID{}("constId")]
"#,
        );
        let parts = cell_collection_parts(&constant, "SortAcctCellMap").unwrap();
        assert!(cell_collection_key_equations(&constant, &parts).is_empty());
        let twice = map_with(&format!(
            "{}{}",
            key_function("projectId"),
            r#"
  axiom{R} \equals{SortIdCell{},R} (
      projectId{}(Lbl'-LT-'acct'-GT-'{}(VarKey:SortIdCell{},VarB:SortBalCell{})),
      \and{SortIdCell{}} (VarKey:SortIdCell{}, \top{SortIdCell{}}()))
  [UNIQUE'Unds'ID{}("projectId-again")]
"#
        ));
        let parts = cell_collection_parts(&twice, "SortAcctCellMap").unwrap();
        assert!(cell_collection_key_equations(&twice, &parts).is_empty());
    }

    fn map() -> Definition {
        parse_definition(include_str!("fixtures/cell-collection-map.kore")).unwrap()
    }

    fn set() -> Definition {
        parse_definition(include_str!("fixtures/cell-collection-set.kore")).unwrap()
    }

    fn symbol<'a>(definition: &'a mut Definition, name: &str) -> &'a mut Sentence {
        definition.modules[0]
            .sentences
            .iter_mut()
            .find(|sentence| {
                matches!(sentence, Sentence::SymbolDeclaration { symbol, .. } if symbol.name == name)
            })
            .unwrap()
    }

    fn without(mut definition: Definition, name: &str) -> Definition {
        definition.modules[0].sentences.retain(|sentence| {
            !matches!(sentence, Sentence::SymbolDeclaration { symbol, .. } if symbol.name == name)
        });
        definition
    }

    fn sort(name: &str) -> Sort {
        Sort::Application {
            name: name.into(),
            arguments: vec![],
        }
    }

    fn names(cells: impl IntoIterator<Item = Sentence>) -> Vec<String> {
        cells
            .into_iter()
            .map(|sentence| match sentence {
                Sentence::SymbolDeclaration { symbol, .. } => symbol.name.clone(),
                _ => String::new(),
            })
            .collect()
    }

    #[test]
    fn the_t39_map_collection_passes_with_its_collection_instance_and_key_cells() {
        let definition = map();
        let parts = cell_collection_parts(&definition, "SortAcctCellMap").unwrap();
        assert!(parts.hook == CellCollectionHook::Map && parts.passes());
        assert_eq!(
            names(
                parts
                    .collection_cells
                    .iter()
                    .map(|cell| cell.located.sentence.clone())
            ),
            ["Lbl'-LT-'accts'-GT-'"]
        );
        assert_eq!(
            names(parts.element.map(|element| element.sentence.clone())),
            ["LblAcctCellMapItem"]
        );
        let instances = parts
            .instances
            .iter()
            .map(|instance| {
                (
                    names([instance.cell.located.sentence.clone()]),
                    instance.key_cell,
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(
            instances,
            [(vec!["Lbl'-LT-'acct'-GT-'".to_owned()], Some(true))]
        );
        assert!(cell_collection_sort(&definition, "SortAcctCellMap"));
    }

    #[test]
    fn the_t261_set_collection_passes_with_its_collection_and_instance_cells() {
        let definition = set();
        let parts = cell_collection_parts(&definition, "SortXCellSet").unwrap();
        assert!(parts.hook == CellCollectionHook::Set && parts.passes());
        assert_eq!(
            names(
                parts
                    .collection_cells
                    .iter()
                    .map(|cell| cell.located.sentence.clone())
            ),
            ["Lbl'-LT-'xs'-GT-'"]
        );
        assert_eq!(parts.instances.len(), 1);
        assert_eq!(parts.instances[0].key_cell, None);
        assert!(cell_collection_sort(&definition, "SortXCellSet"));
    }

    /// Without (a), the collection cell, the sort is not a cell collection's.
    #[test]
    fn a_sort_no_cell_takes_is_not_a_cell_collections() {
        let definition = without(set(), "Lbl'-LT-'xs'-GT-'");
        assert!(!cell_collection_sort(&definition, "SortXCellSet"));
        let definition = without(map(), "Lbl'-LT-'accts'-GT-'");
        assert!(!cell_collection_sort(&definition, "SortAcctCellMap"));
    }

    /// (a) asks for the collection to be the cell's one argument: a cell symbol that takes the
    /// sort among several arguments is no collection cell.
    #[test]
    fn a_cell_taking_the_sort_among_several_arguments_is_no_collection_cell() {
        let mut definition = set();
        if let Sentence::SymbolDeclaration { argument_sorts, .. } =
            symbol(&mut definition, "Lbl'-LT-'xs'-GT-'")
        {
            argument_sorts.push(sort("SortCmd"));
        }
        let parts = cell_collection_parts(&definition, "SortXCellSet").unwrap();
        assert!(parts.collection_cells.is_empty() && !parts.passes());
        assert!(!cell_collection_sort(&definition, "SortXCellSet"));
    }

    /// (b) fails where the element is not declared at an instance cell's sort, and for a Map
    /// where its key sort is not the instance cell's first argument sort.
    #[test]
    fn an_element_not_at_an_instance_cell_fails_the_test() {
        let mut definition = set();
        if let Sentence::SymbolDeclaration { argument_sorts, .. } =
            symbol(&mut definition, "LblXCellSetItem")
        {
            *argument_sorts = vec![sort("SortKItem")];
        }
        assert!(!cell_collection_sort(&definition, "SortXCellSet"));

        let mut definition = map();
        if let Sentence::SymbolDeclaration { argument_sorts, .. } =
            symbol(&mut definition, "LblAcctCellMapItem")
        {
            argument_sorts[0] = sort("SortBalCell");
        }
        let parts = cell_collection_parts(&definition, "SortAcctCellMap").unwrap();
        assert_eq!(parts.instances.len(), 1);
        assert_eq!(parts.instances[0].key_cell, Some(false));
        assert!(!parts.passes());
    }

    /// The test is stated at `SET.Set` and `MAP.Map` only: another sort, or one not declared,
    /// has no parts.
    #[test]
    fn the_test_has_no_parts_at_other_sorts() {
        assert!(cell_collection_parts(&set(), "SortXCell").is_none());
        assert!(cell_collection_parts(&set(), "SortUndeclared").is_none());
    }

    /// A sort declared twice makes the text invalid (`kore-syntax.md`, "Validity", 3): it has no
    /// parts, and is not counted a cell collection's.
    #[test]
    fn a_sort_declared_twice_has_no_parts() {
        let mut definition = set();
        let declaration = definition.modules[0]
            .sentences
            .iter()
            .find(|sentence| {
                matches!(sentence, Sentence::SortDeclaration { name, .. } if name == "SortXCellSet")
            })
            .unwrap()
            .clone();
        definition.modules[0].sentences.push(declaration);
        assert!(cell_collection_parts(&definition, "SortXCellSet").is_none());
        assert!(!cell_collection_sort(&definition, "SortXCellSet"));
    }

    #[test]
    fn collections_report_the_tests_parts_and_the_hook_table_is_exported() {
        let definition = map();
        let answer = collections(&definition);
        assert_eq!(answer.len(), 1);
        assert!(answer[0].cell_collection.as_ref().unwrap().passes());
        let hooks = k_rust_kore::json_tree::to_string(&collection_hooks_node(), false);
        let hooks: serde_json::Value = serde_json::from_str(&hooks).unwrap();
        assert_eq!(hooks.as_array().unwrap().len(), 4);
        assert_eq!(hooks[1]["sort"], "MAP.Map");
        assert_eq!(hooks[2]["element"], "RANGEMAP.elementRng");
    }

    /// kk:t794-collection-sort-keys: the `element{}()` key states no sentence of its own, so the
    /// collection's element is a symbol hooked with the element's hook. With the hook taken off
    /// the symbol the key names, no symbol is the element and the sort is no cell collection's;
    /// with a copy of the hooked symbol under another name beside it, that copy is the element
    /// and the test passes again.
    #[test]
    fn the_element_is_the_symbol_hooked_with_the_elements_hook() {
        let element = names(
            cell_collection_parts(&set(), "SortXCellSet")
                .unwrap()
                .element
                .map(|element| element.sentence.clone()),
        )
        .remove(0);
        let hooked = symbol(&mut set(), &element).clone();
        let mut unhooked = set();
        if let Sentence::SymbolDeclaration {
            hooked, attributes, ..
        } = symbol(&mut unhooked, &element)
        {
            *hooked = false;
            attributes.0.retain(|attribute| {
                !matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == "hook")
            });
        }
        let parts = cell_collection_parts(&unhooked, "SortXCellSet").unwrap();
        assert!(parts.element.is_none() && parts.instances.is_empty());
        assert!(!cell_collection_sort(&unhooked, "SortXCellSet"));

        let mut renamed = hooked;
        if let Sentence::SymbolDeclaration { symbol, .. } = &mut renamed {
            symbol.name = "LblPlayedElement".to_owned();
        }
        unhooked.modules[0].sentences.push(renamed);
        let parts = cell_collection_parts(&unhooked, "SortXCellSet").unwrap();
        assert_eq!(
            names(parts.element.map(|element| element.sentence.clone())),
            ["LblPlayedElement"]
        );
        assert!(cell_collection_sort(&unhooked, "SortXCellSet"));
    }
}

/// Every head a pattern applies, once and sorted: under `\exists` and `\forall`, in an operand of
/// `\equals`, and as an associative application (`kseq`); the text of a domain value, though it
/// spells a symbol (`Lblghost`), applies nothing.
#[test]
fn applied_symbols_are_every_head_once_sorted() {
    let pattern = k_rust_kore::kore::parser::parse_pattern(include_str!(
        "fixtures/search-solutions/applied-symbols.kore"
    ))
    .unwrap();
    let names = k_rust_kore::kore::query::applied_symbols(&pattern)
        .into_iter()
        .collect::<Vec<_>>();
    assert_eq!(
        names,
        [
            "Lbl'-LT-'generatedTop'-GT-'",
            "Lbl'-LT-'k'-GT-'",
            "Lbl'UndsPlus'Int'Unds'",
            "dotk",
            "inj",
            "kseq",
        ]
    );
    let variable = k_rust_kore::kore::parser::parse_pattern("VarX:SortInt{}").unwrap();
    assert!(k_rust_kore::kore::query::applied_symbols(&variable).is_empty());
}
