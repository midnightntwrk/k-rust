//! kk:t35's erratum form, [ruling.kore] (4): the unconditional idempotence axiom
//! `axiom{R} \equals{S, R}(f(K:S, K:S), K:S)` of a symbol `f` declared once, without sort
//! parameters, with `hook{}("SET.concat")`, at the library's Set sort (t405 (2): hooked `SET.Set`,
//! its element declared at `SortKItem{}`) that is not a cell collection's. Each axiom
//! of the fixture is labelled with the case it is; the label is an attribute, which the match
//! ignores.

use k_rust_kore::kore::ast::{Definition, Sentence};
use k_rust_kore::kore::errata::{Erratum, matching};
use k_rust_kore::kore::parser::parse_definition;
use k_rust_kore::kore::query::{attribute_string, sentence_attributes};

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
