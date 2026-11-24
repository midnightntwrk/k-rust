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
