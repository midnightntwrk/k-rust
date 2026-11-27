//! The reader behind `erratumSentences` (`src/erratum_sentences.rs`), compiled here on its own:
//! the crate's library links against Node's symbols and has no test harness.

#[path = "../src/erratum_sentences.rs"]
mod erratum_sentences;

use erratum_sentences::{Found, erratum_sentences};
use k_rust::kore::{
    ast::{Definition, Sentence},
    parser::{parse_definition, parse_sentences_with_spans},
    printer::Printer,
    query::{attribute_string, sentence_attributes},
};

const SET_CONCAT_OVERLAP: &str = "kk:t35-set-concat-overlap";
const CELL_COLLECTION_NO_JUNK: &str = "kk:t446-cell-collection-nojunk-erratum";

const ERRATA: &str = include_str!("../../k-rust-kore/tests/fixtures/errata.kore");
const CELL_COLLECTION: &str =
    include_str!("../../k-rust-kore/tests/fixtures/errata-cell-collection-nojunk.kore");
const CELLS: &str = include_str!("../../k-rust-kore/tests/fixtures/query-cells.kore");
const KOMPILED: &str = include_str!(
    "../../../krs/semantics/kore/cases/c131-set-overlap-library-and-cell/definition.kompile-7.1.337-haskell.kore"
);
const KRUST: &str = include_str!(
    "../../../krs/semantics/kore/cases/c131-set-overlap-library-and-cell/definition.krust.kore"
);

fn found(text: &str, module: &str) -> Vec<Found> {
    erratum_sentences(text, module, Printer::pretty(100)).unwrap_or_else(|error| panic!("{error}"))
}

fn refusal(text: &str, module: &str) -> String {
    match erratum_sentences(text, module, Printer::pretty(100)) {
        Ok(found) => panic!("expected a refusal, got {found:?}"),
        Err(error) => error,
    }
}

fn places(found: &[Found]) -> Vec<(&'static str, &str, usize)> {
    found
        .iter()
        .map(|found| (found.entry, found.module.as_str(), found.sentence_index))
        .collect()
}

/// Each reported sentence: the one its module writes at its index, which its text reads back as.
fn checked<'a>(definition: &'a Definition, found: &[Found]) -> Vec<&'a Sentence> {
    found
        .iter()
        .map(|found| {
            let module = definition
                .modules
                .iter()
                .find(|module| module.name == found.module)
                .unwrap();
            let sentence = &module.sentences[found.sentence_index];
            let read = parse_sentences_with_spans(&found.text).unwrap().sentences;
            assert_eq!(read.as_slice(), std::slice::from_ref(sentence), "{found:?}");
            sentence
        })
        .collect()
}

/// The labels of the reported sentences, in order, each checked as [`checked`] checks it.
fn checked_labels<'a>(definition: &'a Definition, found: &[Found]) -> Vec<&'a str> {
    checked(definition, found)
        .into_iter()
        .map(|sentence| attribute_string(sentence_attributes(sentence), "label").unwrap())
        .collect()
}

#[test]
fn the_idempotent_set_concatenation_cases_are_reported_at_their_indexes() {
    let found = found(ERRATA, "ERRATA");
    assert!(found.iter().all(|found| found.entry == SET_CONCAT_OVERLAP));
    let definition = parse_definition(ERRATA).unwrap();
    assert_eq!(
        checked_labels(&definition, &found),
        ["t35", "renamed-with-attributes"]
    );
}

#[test]
fn the_set_and_map_cell_collection_no_junk_sentences_are_reported_at_their_indexes() {
    let found = found(CELL_COLLECTION, "CELL-COLLECTION-NOJUNK");
    assert!(
        found
            .iter()
            .all(|found| found.entry == CELL_COLLECTION_NO_JUNK)
    );
    let definition = parse_definition(CELL_COLLECTION).unwrap();
    assert_eq!(
        checked_labels(&definition, &found),
        ["set-collection", "map-collection"]
    );
}

/// The kompiled text of a definition with a cell Set collection has one sentence of each form,
/// both in the main module: the modules it imports hold neither. The places are not pinned by
/// number, since the recorded text's sentence order is the catalogue's to change; [`checked`]
/// checks that each reported index holds the sentence its text reads back as.
#[test]
fn a_kompiled_text_reports_both_forms_in_its_main_module_and_none_in_its_imports() {
    let found = found(KOMPILED, "CASE");
    assert_eq!(
        found
            .iter()
            .map(|found| (found.entry, found.module.as_str()))
            .collect::<Vec<_>>(),
        [
            (SET_CONCAT_OVERLAP, "CASE"),
            (CELL_COLLECTION_NO_JUNK, "CASE")
        ]
    );
    checked(&parse_definition(KOMPILED).unwrap(), &found);
    assert_eq!(self::found(KOMPILED, "K"), []);
}

/// krust's recorded text of the same definition holds no idempotent set concatenation axiom. It
/// was recorded before krust's emission left the cell collection's no-junk sentence out, so it
/// may still hold that one, and only it; a recut at the current krust holds neither.
#[test]
fn krusts_recorded_text_of_the_same_definition_holds_at_most_the_no_junk_sentence() {
    let found = found(KRUST, "CASE");
    assert!(
        found
            .iter()
            .all(|found| found.entry == CELL_COLLECTION_NO_JUNK),
        "{found:?}"
    );
    assert!(found.len() <= 1, "{found:?}");
    checked(&parse_definition(KRUST).unwrap(), &found);
}

#[test]
fn a_text_without_an_erratum_sentence_reports_nothing() {
    assert_eq!(found(CELLS, "SPEC"), []);
    assert_eq!(found(CELLS, "CELLS"), []);
}

/// A module's imports are walked transitively: a module importing the fixture's module, and one
/// importing that one, report what the fixture's module writes, at its name and indexes.
#[test]
fn an_importing_module_reports_its_imports_sentences() {
    let text = format!(
        "{CELL_COLLECTION}\nmodule IMPORTER\n  import CELL-COLLECTION-NOJUNK []\nendmodule []\nmodule OUTER\n  import IMPORTER []\nendmodule []\n"
    );
    let direct = found(CELL_COLLECTION, "CELL-COLLECTION-NOJUNK");
    assert_eq!(direct.len(), 2);
    assert_eq!(places(&found(&text, "IMPORTER")), places(&direct));
    assert_eq!(places(&found(&text, "OUTER")), places(&direct));
    assert_eq!(
        places(&found(&text, "CELL-COLLECTION-NOJUNK")),
        places(&direct)
    );
}

#[test]
fn a_module_name_the_text_does_not_declare_is_refused() {
    assert_eq!(
        refusal(CELLS, "NOWHERE"),
        r#"no module "NOWHERE" in the KORE definition"#
    );
}

#[test]
fn a_text_that_does_not_parse_is_refused() {
    let error = refusal("module", "CELLS");
    assert!(error.starts_with("not a KORE definition: "), "{error}");
}

#[test]
fn an_import_of_an_undeclared_module_is_refused() {
    assert_eq!(
        refusal("[]\nmodule A\n  import B []\nendmodule []\n", "A"),
        r#"module "A" imports "B", which is not in the KORE definition"#
    );
}
