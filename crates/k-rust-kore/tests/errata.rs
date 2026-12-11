//! The compiler errata's forms ([`matching`]).
//!
//! kk:t35's erratum form, [ruling.kore] (4): the unconditional idempotence axiom
//! `axiom{R} \equals{S, R}(f(K:S, K:S), K:S)` of a symbol `f` declared once, without sort
//! parameters, with `hook{}("SET.concat")`, at the library's Set sort (t405 (2): hooked `SET.Set`,
//! its element declared at `SortKItem{}`) that is not a cell collection's. Each axiom
//! of the fixture is labelled with the case it is; the label is an attribute, which the match
//! ignores.

use k_rust_kore::kore::ast::{Definition, Pattern, Sentence, Sort, Symbol, Variable};
use k_rust_kore::kore::errata::{Erratum, matching};
use k_rust_kore::kore::parser::parse_definition;
use k_rust_kore::kore::query::{
    CellCollectionHook, attribute_string, cell_collection_instance_sort, cell_collection_parts, cell_collection_sort,
    collections, library_set_sort, sentence_attributes,
};

fn definition() -> Definition {
    parse_definition(include_str!("fixtures/errata.kore")).unwrap()
}

/// Each axiom's label, with the erratum it matches.
fn verdicts(definition: &Definition) -> Vec<(String, Option<Erratum>)> {
    definition.modules[0]
        .sentences
        .iter()
        .filter(|sentence| matches!(sentence, Sentence::Axiom { .. }))
        .map(|sentence| {
            let label = attribute_string(sentence_attributes(sentence), "label").unwrap();
            (label.to_owned(), matching(definition, sentence))
        })
        .collect()
}

#[test]
fn only_the_t35_form_matches() {
    let definition = definition();
    let verdicts = verdicts(&definition);
    let matched = verdicts
        .iter()
        .filter(|(_, erratum)| erratum.is_some())
        .map(|(label, _)| label.as_str())
        .collect::<Vec<_>>();
    assert_eq!(matched, ["t35", "renamed-with-attributes"]);
    assert!(
        verdicts
            .iter()
            .all(|(_, erratum)| erratum.is_none_or(|e| e == Erratum::T35))
    );
    assert_eq!(Erratum::T35.id(), "kk:t35-set-concat-overlap");
    assert_eq!(verdicts.len(), 13, "every case of the fixture is read");
}

/// A cell Set collection's idempotence axiom is not the erratum: whether its concatenation is
/// nilpotent or de-duplicates is open (kk:t207 (5)), and under de-duplication the axiom holds.
#[test]
fn a_cell_collections_idem_axiom_is_not_the_erratum() {
    let definition = definition();
    let verdict = verdicts(&definition)
        .into_iter()
        .find(|(label, _)| label == "cell-collection")
        .unwrap();
    assert_eq!(verdict.1, None);
}

/// The same sentence at a cell Set collection's sort is kk:t207-hook-result-sort [ruling.kore]
/// (3)'s held-open sentence, its first form, held out of the theory under t207's id. The library
/// Set sort's is t35's erratum. (3)'s second form, the same sentence at a `SET.concat` signature
/// passing neither t405 (2)'s test nor the first form's (`sort-not-hooked-set`,
/// `element-not-at-kitem` here), is held open by t207 too, under every reading out of the theory
/// (DEEPREVIEW K184; before LATENTERR `held_open` read the first form only).
#[test]
fn a_cell_set_collections_idem_axiom_is_held_open() {
    use k_rust_kore::kore::errata::{Declarations, HeldOpen, held_open};
    let definition = definition();
    let declarations = Declarations::indexed(&definition);
    let held = definition.modules[0]
        .sentences
        .iter()
        .filter_map(|sentence| {
            let held = held_open(&declarations, sentence)?;
            Some((
                attribute_string(sentence_attributes(sentence), "label").unwrap(),
                held,
            ))
        })
        .collect::<Vec<_>>();
    assert_eq!(
        held,
        [
            ("cell-collection", HeldOpen::T207CellSetIdempotence),
            (
                "sort-not-hooked-set",
                HeldOpen::T207OtherSignatureIdempotence
            ),
            (
                "element-not-at-kitem",
                HeldOpen::T207OtherSignatureIdempotence
            ),
        ]
    );
    for held in [
        HeldOpen::T207CellSetIdempotence,
        HeldOpen::T207OtherSignatureIdempotence,
    ] {
        assert_eq!(held.id(), "kk:t207-hook-result-sort");
    }
}

/// At a sort K's text does not state the nilpotence at, the axiom is not the erratum: `f` hooked
/// `SET.concat` at a sort without the `SET.Set` hook (kk:t207 (7)'s open point), and a `SET.Set`
/// sort whose element is declared at a sort other than `SortKItem{}` (outside t405 (2)).
#[test]
fn only_the_library_set_sort_states_the_nilpotence() {
    let definition = definition();
    for case in ["sort-not-hooked-set", "element-not-at-kitem"] {
        let verdict = verdicts(&definition)
            .into_iter()
            .find(|(label, _)| label == case)
            .unwrap();
        assert_eq!(verdict.1, None, "{case}");
    }
}

/// The match reads `f`'s one declaration; a text that declares it twice is not valid KORE
/// (kore-syntax.md, "Validity", 3), and no declaration is read from it.
#[test]
fn a_concatenation_declared_twice_matches_nothing() {
    let mut definition = definition();
    let module = &mut definition.modules[0];
    let declaration = module
        .sentences
        .iter()
        .find(|sentence| {
            matches!(sentence, Sentence::SymbolDeclaration { symbol, .. }
                if symbol.name == "Lbl'Unds'Set'Unds'")
        })
        .unwrap()
        .clone();
    module.sentences.push(declaration);
    assert!(
        verdicts(&definition)
            .iter()
            .all(|(_, erratum)| erratum.is_none())
    );
}

/// kk:t100-ctor-unit's erratum form, [ruling.kore] (4): the written no-confusion axioms at a
/// symbol whose declaration carries `unit{}(e())`. Each axiom of the fixture is labelled with the
/// case it is.
fn unit_definition() -> Definition {
    parse_definition(include_str!("fixtures/errata-unit.kore")).unwrap()
}

#[test]
fn only_the_t100_form_matches_at_a_unit_symbol() {
    let definition = unit_definition();
    let verdicts = verdicts(&definition);
    assert_eq!(verdicts.len(), 21, "every case of the fixture is read");
    let matched = verdicts
        .iter()
        .filter(|(_, erratum)| erratum.is_some())
        .map(|(label, _)| label.as_str())
        .collect::<Vec<_>>();
    assert_eq!(
        matched,
        ["a", "a-exchanged", "b", "b-renamed", "a-c-with-itself"]
    );
    assert!(
        verdicts
            .iter()
            .all(|(_, erratum)| erratum.is_none_or(|e| e == Erratum::T100))
    );
    assert_eq!(Erratum::T100.id(), "kk:t100-ctor-unit");
}

/// The same sentences at symbols that carry no `unit{}(e())` are no erratum: the cause of the
/// match is the unit attribute of the declaration, not the shape alone. `Lblx` and `Lbl'Stop'E`
/// carry none (t100's kore.txt:20), `Lblpair` none, and `LblstringUnit`'s unit is a string, not
/// an application of a symbol to no argument. A sort declaration's `unit{}()` is not the symbol's.
#[test]
fn the_same_sentences_at_symbols_without_a_unit_are_not_the_erratum() {
    let definition = unit_definition();
    for case in [
        "a-no-unit",
        "b-no-unit",
        "a-no-unit-binary",
        "a-unit-not-an-application",
    ] {
        let verdict = verdicts(&definition)
            .into_iter()
            .find(|(label, _)| label == case)
            .unwrap();
        assert_eq!(verdict.1, None, "{case}");
    }
}

/// One-place mutations of the form are not the erratum: a shared or repeated variable, an
/// argument that is no variable, a set variable, a sort parameter on the axiom, a condition
/// around the sentence, a conjunction of three, a disjunction, an inner pair exchanged alone, a
/// result headed by another symbol, an inner pair naming the wrong variable.
#[test]
fn one_place_mutations_of_the_t100_form_are_not_the_erratum() {
    let definition = unit_definition();
    let verdicts = verdicts(&definition);
    for case in [
        "a-shared-variable",
        "a-repeated-variable",
        "a-argument-not-a-variable",
        "a-set-variable",
        "a-sort-parameter",
        "a-conditional",
        "a-three-conjuncts",
        "a-or",
        "b-one-inner-pair-exchanged",
        "b-other-result-symbol",
        "b-inner-pair-wrong-variable",
        "b-shared-variable",
    ] {
        let (_, erratum) = verdicts
            .iter()
            .find(|(label, _)| label == case)
            .unwrap_or_else(|| panic!("{case} is a case of the fixture"));
        assert_eq!(*erratum, None, "{case}");
    }
}

/// t100 (4)'s "pairwise different element variables, matched up to their renaming" tells a
/// variable by its name and its sort: `X0:SortExp{}` and `X0:SortU{}` are two variables
/// (kk:t750-element-variable [ruling] (1); kk:t418-variable-binding (3)), so a sentence that writes
/// one name at two sorts is the form under the renaming that gives them two names (DEEPREVIEW
/// K183; before LATENTERR the test was by name alone, and such a sentence was no erratum). One name
/// at one sort twice is one variable, and not the form.
#[test]
fn a_name_at_two_sorts_is_two_variables_of_the_t100_form() {
    let text = "[]
module M
  sort SortExp{} []
  sort SortU{} []
  symbol plus{}(SortExp{}, SortExp{}) : SortExp{} [unit{}(e{}())]
  symbol e{}() : SortExp{} []
  symbol d{}(SortU{}) : SortExp{} []
  symbol c{}(SortExp{}, SortU{}) : SortExp{} [unit{}(u{}())]
  symbol u{}() : SortU{} []
  axiom{} \\not{SortExp{}}(\\and{SortExp{}}(plus{}(X0:SortExp{}, X1:SortExp{}), d{}(X0:SortU{}))) [label{}(\"a-name-at-two-sorts\")]
  axiom{} \\not{SortExp{}}(\\and{SortExp{}}(d{}(X1:SortU{}), plus{}(X0:SortExp{}, X1:SortExp{}))) [label{}(\"a-exchanged-name-at-two-sorts\")]
  axiom{} \\not{SortExp{}}(\\and{SortExp{}}(plus{}(X0:SortExp{}, X1:SortExp{}), d{}(Y0:SortU{}))) [label{}(\"a-names-apart\")]
  axiom{} \\not{SortExp{}}(\\and{SortExp{}}(plus{}(X0:SortExp{}, X1:SortExp{}), plus{}(X0:SortExp{}, Y1:SortExp{}))) [label{}(\"a-one-variable-twice\")]
  axiom{} \\implies{SortExp{}}(\\and{SortExp{}}(c{}(X:SortExp{}, X:SortU{}), c{}(Y:SortExp{}, Y:SortU{})), c{}(\\and{SortExp{}}(X:SortExp{}, Y:SortExp{}), \\and{SortU{}}(X:SortU{}, Y:SortU{}))) [label{}(\"b-name-at-two-sorts\")]
endmodule []
";
    let definition = parse_definition(text).unwrap();
    assert_eq!(
        verdicts(&definition),
        [
            ("a-name-at-two-sorts".to_owned(), Some(Erratum::T100)),
            (
                "a-exchanged-name-at-two-sorts".to_owned(),
                Some(Erratum::T100)
            ),
            ("a-names-apart".to_owned(), Some(Erratum::T100)),
            ("a-one-variable-twice".to_owned(), None),
            ("b-name-at-two-sorts".to_owned(), Some(Erratum::T100)),
        ]
    );
}

/// The same declaration declared twice makes no declaration readable, and nothing matches.
#[test]
fn a_unit_symbol_declared_twice_matches_nothing() {
    let mut definition = unit_definition();
    let module = &mut definition.modules[0];
    let declaration = module
        .sentences
        .iter()
        .find(|sentence| {
            matches!(sentence, Sentence::SymbolDeclaration { symbol, .. } if symbol.name == "Lblplus")
        })
        .unwrap()
        .clone();
    module.sentences.push(declaration);
    assert!(
        verdicts(&definition)
            .iter()
            .all(|(_, erratum)| erratum.is_none())
    );
}

/// t100's own kompiled text (texts/t100-ctor-unit/kore.txt, its declarations of `Exp` and its
/// sentences at `Exp`, each labelled with its line `//@` in the kompiled definition): the form
/// matches exactly the three sentences its [ruling.kore] (4) names, kore.txt:18 (here 116, the
/// conjuncts exchanged), :26 (175) and :28 (176), and not :20 (117), the no-confusion of `.E` and
/// `x`, neither of which carries `unit{}()`; nor the functional or no-junk axioms.
#[test]
fn the_t100_form_matches_the_three_errata_of_t100s_kompiled_text() {
    let definition = parse_definition(include_str!("fixtures/errata-t100-kompiled.kore")).unwrap();
    let declarations = k_rust_kore::kore::errata::Declarations::indexed(&definition);
    let matched = definition.modules[0]
        .sentences
        .iter()
        .filter(|sentence| {
            k_rust_kore::kore::errata::matching_in(&declarations, sentence).is_some()
        })
        .map(|sentence| attribute_string(sentence_attributes(sentence), "label").unwrap())
        .collect::<Vec<_>>();
    assert_eq!(matched, ["116", "175", "176"]);
    assert_eq!(verdicts(&definition).len(), 8);
    assert!(
        verdicts(&definition)
            .iter()
            .all(|(_, e)| e.is_none_or(|e| e == Erratum::T100))
    );
    let scanned = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| matching(&definition, sentence))
        .collect::<Vec<_>>();
    assert_eq!(
        scanned,
        [Erratum::T100; 3],
        "the indexed and the scanning reads agree"
    );
}

// kk:t446-cell-collection-nojunk-erratum's form, [ruling.kore] (1): the axiom
// `axiom{} \or{Y}(\exists{Y}(V:C, inj{C, Y}(V:C)), \bottom{Y}())`, `inj` the symbol declared with
// `sortInjection{}()`, `Y` a `SET.Set` or `MAP.Map` sort that passes kk:t405-hook-attribute
// [ruling.kore] (5)'s test of a cell collection's sort, and `C` that test's instance sort. Each
// negative below differs from a matching sentence in its cause alone: a form negative is the
// matching Set sentence with one change, and a scope negative is the form at a sort whose
// answer to the t405 (5) test is asserted beside it.

fn cell_collection_definition() -> Definition {
    parse_definition(include_str!("fixtures/errata-cell-collection-nojunk.kore")).unwrap()
}

/// The axiom labelled `label` in the fixture's module.
fn labelled(definition: &Definition, label: &str) -> Sentence {
    definition.modules[0]
        .sentences
        .iter()
        .find(|sentence| {
            matches!(sentence, Sentence::Axiom { .. })
                && attribute_string(sentence_attributes(sentence), "label") == Some(label)
        })
        .unwrap()
        .clone()
}

fn sort(name: &str) -> Sort {
    Sort::Application {
        name: name.to_owned(),
        arguments: Vec::new(),
    }
}

/// `sentence`'s `\or` operands, to change.
fn disjuncts(sentence: &mut Sentence) -> &mut Vec<Pattern> {
    let Sentence::Axiom { pattern, .. } = sentence else {
        panic!("an axiom");
    };
    let Pattern::Or { arguments, .. } = pattern.as_mut() else {
        panic!("an \\or");
    };
    arguments
}

/// The `\exists` operand's bound variable and body, to change.
fn binder_and_body(sentence: &mut Sentence) -> (&mut Variable, &mut Pattern) {
    let Pattern::Exists { variable, body, .. } = &mut disjuncts(sentence)[0] else {
        panic!("an \\exists first");
    };
    (variable.as_mut(), body.as_mut())
}

#[test]
fn the_set_map_and_list_cell_collection_forms_match_and_nothing_else_in_the_fixture() {
    let definition = cell_collection_definition();
    let verdicts = verdicts(&definition);
    let matched = verdicts
        .iter()
        .filter(|(_, erratum)| erratum.is_some())
        .map(|(label, erratum)| (label.as_str(), *erratum))
        .collect::<Vec<_>>();
    assert_eq!(
        matched,
        [
            ("set-collection", Some(Erratum::T446)),
            ("map-collection", Some(Erratum::T446)),
            ("list-collection", Some(Erratum::T446)),
        ]
    );
    assert_eq!(Erratum::T446.id(), "kk:t446-cell-collection-nojunk-erratum");
    assert_eq!(verdicts.len(), 6, "every case of the fixture is read");
}

/// The form is matched up to renaming `V`, and the axiom's own attributes, `constructor{}()`
/// among them, are not part of it.
#[test]
fn the_form_matches_with_v_renamed_and_without_its_attributes() {
    let definition = cell_collection_definition();
    let mut renamed = labelled(&definition, "set-collection");
    {
        let (variable, body) = binder_and_body(&mut renamed);
        variable.name = "Instance".to_owned();
        let Pattern::Application { arguments, .. } = body else {
            panic!("an application");
        };
        let [Pattern::Variable(argument)] = arguments.as_mut_slice() else {
            panic!("one variable");
        };
        argument.name = "Instance".to_owned();
    }
    assert_eq!(matching(&definition, &renamed), Some(Erratum::T446));
    let Sentence::Axiom { attributes, .. } = &mut renamed else {
        unreachable!()
    };
    attributes.0.clear();
    assert_eq!(matching(&definition, &renamed), Some(Erratum::T446));
}

/// A sentence at `Y` with a further disjunct, the unit, is not of the form (t446 (4)).
#[test]
fn a_further_disjunct_is_not_the_form() {
    let definition = cell_collection_definition();
    let mut sentence = labelled(&definition, "set-collection");
    assert_eq!(matching(&definition, &sentence), Some(Erratum::T446));
    disjuncts(&mut sentence).push(Pattern::Application {
        symbol: Symbol {
            name: "Lbl'Stop'XCellSet".to_owned(),
            sort_parameters: Vec::new(),
        },
        arguments: Vec::new(),
    });
    assert_eq!(matching(&definition, &sentence), None);
}

/// A sentence of the same meaning in another form is not the erratum (t446 (4)): the operands
/// in the other order, or the body `\and{Y}(inj{C, Y}(V:C), \top{Y}())`.
#[test]
fn the_same_meaning_in_another_form_is_not_the_form() {
    let definition = cell_collection_definition();
    let mut swapped = labelled(&definition, "set-collection");
    disjuncts(&mut swapped).swap(0, 1);
    assert_eq!(matching(&definition, &swapped), None);

    let mut conjoined = labelled(&definition, "set-collection");
    let (_, body) = binder_and_body(&mut conjoined);
    let injection = body.clone();
    *body = Pattern::And {
        sort: sort("SortXCellSet"),
        arguments: vec![
            injection,
            Pattern::Top {
                sort: sort("SortXCellSet"),
            },
        ],
    };
    assert_eq!(matching(&definition, &conjoined), None);
}

/// The axiom has no sort parameter (t446 (1)); the same pattern under `axiom{R}` is not the form.
#[test]
fn an_axiom_with_a_sort_parameter_is_not_the_form() {
    let definition = cell_collection_definition();
    let mut sentence = labelled(&definition, "set-collection");
    let Sentence::Axiom { parameters, .. } = &mut sentence else {
        unreachable!()
    };
    parameters.push("R".to_owned());
    assert_eq!(matching(&definition, &sentence), None);
}

/// `C` is the test's instance sort: the injection of another sort into the collection's sort is
/// not the form, though `Y` passes the test.
#[test]
fn an_injection_of_another_sort_than_the_instance_is_not_the_form() {
    let definition = cell_collection_definition();
    assert_eq!(
        cell_collection_instance_sort(&definition, "SortXCellSet"),
        Some(&sort("SortXCell"))
    );
    let mut sentence = labelled(&definition, "set-collection");
    let (variable, body) = binder_and_body(&mut sentence);
    variable.sort = sort("SortInt");
    let Pattern::Application { symbol, arguments } = body else {
        panic!("an application");
    };
    symbol.sort_parameters[0] = sort("SortInt");
    let [Pattern::Variable(argument)] = arguments.as_mut_slice() else {
        panic!("one variable");
    };
    argument.sort = sort("SortInt");
    assert_eq!(matching(&definition, &sentence), None);
}

/// `inj` is the symbol declared with `sortInjection{}()`: the same body applying `notInj`,
/// declared at the same signature without it, is not the form.
#[test]
fn a_symbol_not_declared_as_the_sort_injection_is_not_the_form() {
    let definition = cell_collection_definition();
    let mut sentence = labelled(&definition, "set-collection");
    let (_, body) = binder_and_body(&mut sentence);
    let Pattern::Application { symbol, .. } = body else {
        panic!("an application");
    };
    symbol.name = "notInj".to_owned();
    assert_eq!(matching(&definition, &sentence), None);
}

/// The form at the library's `SortSet` and `SortMap` is not the erratum: they carry the hooks,
/// but no cell holds them, so they fail t405 (5)'s test (a), and their element is declared at
/// `SortKItem{}`, not at a cell's sort.
#[test]
fn the_form_at_the_library_set_and_map_sorts_is_not_the_erratum() {
    let definition = cell_collection_definition();
    for (label, name) in [("library-set", "SortSet"), ("library-map", "SortMap")] {
        assert_eq!(
            matching(&definition, &labelled(&definition, label)),
            None,
            "{label}"
        );
        let parts = cell_collection_parts(&definition, name).unwrap();
        assert!(parts.collection_cells.is_empty(), "{label}");
        assert!(!cell_collection_sort(&definition, name), "{label}");
        assert_eq!(parts.instance_sort(), None, "{label}");
    }
    assert!(library_set_sort(&definition, "SortSet"));
    assert!(cell_collection_sort(&definition, "SortXCellSet"));
    assert!(cell_collection_sort(&definition, "SortAcctCellMap"));
    assert_eq!(
        cell_collection_instance_sort(&definition, "SortAcctCellMap"),
        Some(&sort("SortAcctCell"))
    );
}

/// An optional cell's no-junk is not the erratum (t446 (4)): its sort carries no collection hook,
/// so it has no parts of the t405 (5) test. That is the cause, not only its further disjunct
/// `noTCell`: without that disjunct the sentence is still not the form.
#[test]
fn an_optional_cells_no_junk_is_not_the_erratum() {
    let definition = cell_collection_definition();
    let mut sentence = labelled(&definition, "optional-cell");
    assert_eq!(matching(&definition, &sentence), None);
    assert!(cell_collection_parts(&definition, "SortTCellOpt").is_none());
    disjuncts(&mut sentence).remove(0);
    assert_eq!(matching(&definition, &sentence), None);
}

/// A `List` cell collection's no-junk is the erratum (t446 [ruling.kore] (1), since f6a79f93bb):
/// t405 (5)'s reader's test tells a `List` collection's sort (t813), with the instance sort
/// `ItemCell`, though (5)'s convention, which [`cell_collection_sort`] asks after, is stated at
/// `SET.Set` and `MAP.Map` only.
#[test]
fn a_list_cell_collections_no_junk_is_the_erratum() {
    let definition = cell_collection_definition();
    assert_eq!(
        matching(&definition, &labelled(&definition, "list-collection")),
        Some(Erratum::T446)
    );
    let parts = cell_collection_parts(&definition, "SortItemCellList").unwrap();
    assert_eq!(parts.hook, CellCollectionHook::List);
    assert!(parts.passes());
    assert_eq!(parts.instance_sort(), Some(&sort("SortItemCell")));
    assert!(!cell_collection_sort(&definition, "SortItemCellList"));
    assert_eq!(
        cell_collection_instance_sort(&definition, "SortItemCellList"),
        Some(&sort("SortItemCell"))
    );
    let list = collections(&definition)
        .into_iter()
        .find(|collection| collection.hook == "LIST.List")
        .unwrap();
    let cells = list
        .cells
        .iter()
        .map(|cell| match cell.located.sentence {
            Sentence::SymbolDeclaration { symbol, .. } => symbol.name.as_str(),
            _ => unreachable!(),
        })
        .collect::<Vec<_>>();
    assert_eq!(cells, ["Lbl'-LT-'item'-GT-'"]);
}

/// A text kompile 7.1.337 wrote, the catalogue's c131 (a library `Set` beside a cell `Set`
/// collection `XCellSet`): exactly two of its sentences are errata, the library `_Set_`'s idem
/// axiom (t35) and the no-junk sentence of `XCellSet` (t446 [ruling.kore] (2) lists it). The
/// no-junk sentences of its other sorts, `XCell`'s among them, are none.
#[test]
fn a_kompiled_text_with_a_cell_set_collection_has_one_erratum_of_each_form() {
    let definition = parse_definition(include_str!(
        "../../../krs/semantics/kore/cases/c131-set-overlap-library-and-cell/definition.kompile-7.1.337-haskell.kore"
    ))
    .unwrap();
    let errata = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| matching(&definition, sentence).map(|erratum| (erratum, sentence)))
        .collect::<Vec<_>>();
    assert_eq!(
        errata
            .iter()
            .map(|(erratum, _)| *erratum)
            .collect::<Vec<_>>(),
        [Erratum::T35, Erratum::T446]
    );
    let Sentence::Axiom { pattern, .. } = errata[1].1 else {
        panic!("an axiom");
    };
    assert!(
        matches!(pattern.as_ref(), Pattern::Or { sort: written, .. } if *written == sort("SortXCellSet"))
    );
}

/// The forms are matched on the sentence as its aliases expand it (kk:t100-ctor-unit (4) as the
/// owner's ruling of 2026-12-01 states it), by `matching` itself, so every reader of the errata
/// reads them so.
#[test]
fn the_forms_are_matched_through_aliases() {
    let text = "[]
module M
  sort SortS{} []
  symbol e{}() : SortS{} []
  symbol x{}() : SortS{} []
  symbol c{}(SortS{}, SortS{}) : SortS{} [unit{}(e{}())]
  alias ax{}(SortS{}) : SortS{} where ax{}(Y:SortS{}) := x{}() []
  alias cee{}(SortS{}) : SortS{} where cee{}(Y:SortS{}) := c{}(e{}(), e{}()) []
  alias rec{}(SortS{}) : SortS{} where rec{}(Y:SortS{}) := rec{}(Y:SortS{}) []
  axiom{} \\not{SortS{}}(\\and{SortS{}}(c{}(X1:SortS{}, X2:SortS{}), ax{}(x{}()))) [label{}(\"spelled\")]
  axiom{} \\not{SortS{}}(\\and{SortS{}}(c{}(X1:SortS{}, X2:SortS{}), cee{}(Z:SortS{}))) [label{}(\"expands-off-form\")]
  axiom{} \\not{SortS{}}(\\and{SortS{}}(c{}(X1:SortS{}, X2:SortS{}), rec{}(Z:SortS{}))) [label{}(\"recursive-as-written\")]
endmodule []
";
    let definition = parse_definition(text).unwrap();
    assert_eq!(
        verdicts(&definition),
        vec![
            ("spelled".to_owned(), Some(Erratum::T100)),
            ("expands-off-form".to_owned(), None),
            ("recursive-as-written".to_owned(), Some(Erratum::T100)),
        ]
    );
}

/// kk:t100-ctor-unit (4)'s errata apply at (2)'s form and at (2) (ii) shapes, not at a (2) (i)
/// shape, where no form of the unit law is a well-sorted sentence and the attribute states
/// nothing (k-rust-a8's ruling of 2026-12-11). `c`'s declaration is `declaration`, `e` is
/// `unit`, beside sorts `SortS`, `SortT`, `SortU` and `extra`; the two sentences are (4)(a) at
/// `c` and `d`, and (4)(b) at `c`.
fn unit_shape_text(declaration: &str, unit: &str, extra: &str) -> Definition {
    let text = format!(
        "[]
module M
  sort SortS{{}} []
  sort SortT{{}} []
  sort SortU{{}} []
  {declaration}
  {unit}
  symbol d{{}}() : SortT{{}} []
  {extra}
  axiom{{}} \\not{{SortT{{}}}}(\\and{{SortT{{}}}}(c{{}}(X0:SortU{{}}, X1:SortU{{}}), d{{}}())) [label{{}}(\"a\")]
  axiom{{}} \\implies{{SortT{{}}}}(\\and{{SortT{{}}}}(c{{}}(X0:SortU{{}}, X1:SortU{{}}), c{{}}(Y0:SortU{{}}, Y1:SortU{{}})), c{{}}(\\and{{SortU{{}}}}(X0:SortU{{}}, Y0:SortU{{}}), \\and{{SortU{{}}}}(X1:SortU{{}}, Y1:SortU{{}}))) [label{{}}(\"b\")]
endmodule []
"
    );
    parse_definition(&text).unwrap_or_else(|error| panic!("{error}\n{text}"))
}

fn unit_shape_errata(definition: &Definition) -> Vec<String> {
    verdicts(definition)
        .into_iter()
        .filter(|(_, erratum)| *erratum == Some(Erratum::T100))
        .map(|(label, _)| label)
        .collect()
}

#[test]
fn t100_errata_are_not_read_at_a_unit_shape_of_2_i() {
    use k_rust_kore::kore::errata::Declarations;
    use k_rust_kore::kore::unit_law::{UnitShape, unit_shape};
    let declaration = "symbol c{}(SortU{}, SortU{}) : SortT{} [constructor{}(), unit{}(e{}())]";
    let unit = "symbol e{}() : SortT{} []";
    // c : U, U -> T with e : T, no subsort between U and T (c5152's shape): no argument takes
    // the operand, so no form of the law is well sorted. The axioms stand.
    let void = unit_shape_text(declaration, unit, "");
    assert_eq!(
        unit_shape(&Declarations::indexed(&void), "c"),
        Some(UnitShape::Void)
    );
    assert!(unit_shape_errata(&void).is_empty());
    // With T < U, c(inj{T, U}(K:T), inj{T, U}(e())) = K:T is well sorted: (2) (ii), the law open,
    // and the errata apply.
    let below = unit_shape_text(
        declaration,
        unit,
        "axiom{R} \\top{R}() [subsort{SortT{}, SortU{}}(), label{}(\"s\")]",
    );
    assert_eq!(
        unit_shape(&Declarations::indexed(&below), "c"),
        Some(UnitShape::Other)
    );
    assert_eq!(unit_shape_errata(&below), ["a", "b"]);
    // Through a chain of the closed relation, T < S < U.
    let chain = unit_shape_text(
        declaration,
        unit,
        "axiom{R} \\top{R}() [subsort{SortT{}, SortS{}}(), label{}(\"s1\")]
  axiom{R} \\top{R}() [subsort{SortS{}, SortU{}}(), label{}(\"s2\")]",
    );
    assert_eq!(
        unit_shape(&Declarations::indexed(&chain), "c"),
        Some(UnitShape::Other)
    );
    // c : U, U -> U with e : T, T not below U (c5153's shape): the unit fits no argument.
    let unit_off = unit_shape_text(
        "symbol c{}(SortU{}, SortU{}) : SortU{} [constructor{}(), unit{}(e{}())]",
        unit,
        "",
    );
    assert_eq!(
        unit_shape(&Declarations::indexed(&unit_off), "c"),
        Some(UnitShape::Void)
    );
    assert!(unit_shape_errata(&unit_off).is_empty());
    // c : T, U -> T with e : U (c1343's shape, (ii)): the errata apply.
    let one_law = unit_shape_text(
        "symbol c{}(SortT{}, SortU{}) : SortT{} [constructor{}(), unit{}(e{}())]",
        "symbol e{}() : SortU{} []",
        "",
    );
    assert_eq!(
        unit_shape(&Declarations::indexed(&one_law), "c"),
        Some(UnitShape::Other)
    );
    assert_eq!(unit_shape_errata(&one_law), ["a", "b"]);
    // An e declared with an argument: its sort is not read, so it decides nothing, and the
    // operand alone fits no argument: (i).
    let unread_unit = unit_shape_text(declaration, "symbol e{}(SortT{}) : SortT{} []", "");
    assert_eq!(
        unit_shape(&Declarations::indexed(&unread_unit), "c"),
        Some(UnitShape::Void)
    );
    // Two unit attributes at c5152's shape: no argument takes the operand, so neither has a
    // well-sorted form, (i), and the axioms stand (DEEPREVIEW K182; before LATENTERR the test
    // read one attribute only, and the errata applied).
    let two = unit_shape_text(
        "symbol c{}(SortU{}, SortU{}) : SortT{} [constructor{}(), unit{}(e{}()), unit{}(d{}())]",
        unit,
        "",
    );
    assert_eq!(
        unit_shape(&Declarations::indexed(&two), "c"),
        Some(UnitShape::Void)
    );
    assert!(unit_shape_errata(&two).is_empty());
    // Two unit attributes at c : T, T -> T, one of them e : T, whose form is well sorted there:
    // not (i), and with two attributes not (2)'s form either, so (ii), the errata apply.
    let two_one_sorted = unit_shape_text(
        "symbol c{}(SortT{}, SortT{}) : SortT{} [constructor{}(), unit{}(e{}()), unit{}(f{}())]",
        unit,
        "symbol f{}() : SortU{} []",
    );
    assert_eq!(
        unit_shape(&Declarations::indexed(&two_one_sorted), "c"),
        Some(UnitShape::Other)
    );
    assert_eq!(unit_shape_errata(&two_one_sorted), ["a", "b"]);
    // c : T, U -> T with e : T, U unrelated to T: operand and unit each fit the first argument
    // only, and no two places take them, so (i) (DEEPREVIEW K182: c(K:T, e()) puts e at U and
    // c(e(), K:T) puts K at U). The axioms stand.
    let one_place = unit_shape_text(
        "symbol c{}(SortT{}, SortU{}) : SortT{} [constructor{}(), unit{}(e{}())]",
        unit,
        "",
    );
    assert_eq!(
        unit_shape(&Declarations::indexed(&one_place), "c"),
        Some(UnitShape::Void)
    );
    assert!(unit_shape_errata(&one_place).is_empty());
    // The same with U < T: U is still neither T nor above it, so the second argument takes
    // neither, (i).
    let one_place_sub = unit_shape_text(
        "symbol c{}(SortT{}, SortU{}) : SortT{} [constructor{}(), unit{}(e{}())]",
        unit,
        "axiom{R} \\top{R}() [subsort{SortU{}, SortT{}}(), label{}(\"s\")]",
    );
    assert_eq!(
        unit_shape(&Declarations::indexed(&one_place_sub), "c"),
        Some(UnitShape::Void)
    );
    // With T < U the second argument takes both through inj: c(K:T, inj{T, U}(e())) = K:T is
    // well sorted, (ii), the errata apply.
    let one_place_super = unit_shape_text(
        "symbol c{}(SortT{}, SortU{}) : SortT{} [constructor{}(), unit{}(e{}())]",
        unit,
        "axiom{R} \\top{R}() [subsort{SortT{}, SortU{}}(), label{}(\"s\")]",
    );
    assert_eq!(
        unit_shape(&Declarations::indexed(&one_place_super), "c"),
        Some(UnitShape::Other)
    );
    assert_eq!(unit_shape_errata(&one_place_super), ["a", "b"]);
    // An e declared nowhere: no sentence applies it, so no form of the law can be written, a
    // (2) (i) shape (k-rust-a8's ruling of 2026-12-11 on BOUNDALIAS2, narrowing K005). The
    // axioms stand.
    let undeclared = unit_shape_text(declaration, "", "");
    assert_eq!(
        unit_shape(&Declarations::indexed(&undeclared), "c"),
        Some(UnitShape::Void)
    );
    assert!(unit_shape_errata(&undeclared).is_empty());
    // The subsort relation is read over the scope a reader names: T < U is written in M, so read
    // over M's scope the shape is (ii)'s, and over a scope without M it is (i)'s.
    assert_eq!(
        unit_shape(&Declarations::indexed(&below).with_subsort_scope(["M"]), "c"),
        Some(UnitShape::Other)
    );
    assert_eq!(
        unit_shape(&Declarations::indexed(&below).with_subsort_scope(["N"]), "c"),
        Some(UnitShape::Void)
    );
    // (2)'s own form.
    let law = unit_shape_text(
        "symbol c{}(SortT{}, SortT{}) : SortT{} [constructor{}(), unit{}(e{}())]",
        unit,
        "",
    );
    assert!(matches!(
        unit_shape(&Declarations::indexed(&law), "c"),
        Some(UnitShape::Law { unit: "e", .. })
    ));
}
