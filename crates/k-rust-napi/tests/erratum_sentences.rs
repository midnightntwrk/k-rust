//! The reader behind `erratumSentences` (`src/erratum_sentences.rs`), compiled here on its own:
//! the crate's library links against Node's symbols and has no test harness.

#[path = "../src/erratum_sentences.rs"]
mod erratum_sentences;

use erratum_sentences::{Found, erratum_sentences};
use k_rust::k_rust_backend::definition::BackendDefinition;
use k_rust::kompile::{leave_out_errata, standard_kore_prelude};
use k_rust::kore::{
    ast::{Definition, Module, Sentence},
    parser::{parse_definition, parse_sentences_with_spans},
    printer::Printer,
    query::{attribute_string, sentence_attributes},
    validity::first_violation,
};

const SET_CONCAT_OVERLAP: &str = "kk:t35-set-concat-overlap";
const CTOR_UNIT: &str = "kk:t100-ctor-unit";
const CELL_COLLECTION_NO_JUNK: &str = "kk:t446-cell-collection-nojunk-erratum";
/// The held-open sentence of kk:t207-hook-result-sort [ruling.kore] (3) (`errata::held_open`).
const HELD_OPEN: &str = "kk:t207-hook-result-sort";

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
    let definition = parse_definition(ERRATA).unwrap();
    assert_eq!(
        checked_labels(&definition, &found),
        [
            "t35",
            "renamed-with-attributes",
            "cell-collection",
            "sort-not-hooked-set",
            "element-not-at-kitem"
        ]
    );
    // The cell Set collection's is t207 (3)'s held-open sentence in its first form, the two at a sort
    // that passes neither t35's test nor the first form's are its second form (LATENTERR, DEEPREVIEW
    // K184), and the other two are t35's erratum.
    assert_eq!(
        found.iter().map(|found| found.entry).collect::<Vec<_>>(),
        [
            SET_CONCAT_OVERLAP,
            SET_CONCAT_OVERLAP,
            HELD_OPEN,
            HELD_OPEN,
            HELD_OPEN
        ]
    );
}

#[test]
fn the_set_map_and_list_cell_collection_no_junk_sentences_are_reported_at_their_indexes() {
    let found = found(CELL_COLLECTION, "CELL-COLLECTION-NOJUNK");
    assert!(
        found
            .iter()
            .all(|found| found.entry == CELL_COLLECTION_NO_JUNK)
    );
    let definition = parse_definition(CELL_COLLECTION).unwrap();
    assert_eq!(
        checked_labels(&definition, &found),
        ["set-collection", "map-collection", "list-collection"]
    );
}

/// The kompiled text of a definition with a cell Set collection has one sentence of each erratum
/// form, and the held-open idempotency sentence at the cell Set collection, all in the main module:
/// the modules it imports hold none. The places are not pinned by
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
            (HELD_OPEN, "CASE"),
            (CELL_COLLECTION_NO_JUNK, "CASE")
        ]
    );
    checked(&parse_definition(KOMPILED).unwrap(), &found);
    assert_eq!(self::found(KOMPILED, "K"), []);
}

/// krust's recorded text of the same definition holds no idempotent set concatenation axiom that
/// is an erratum. It was recorded before krust's emission left the cell collection's no-junk
/// sentence out, so it may still hold that one, and only it; a recut at the current krust holds
/// neither. The held-open sentence at the cell Set collection is no erratum, and krust's emission
/// writes it.
#[test]
fn krusts_recorded_text_of_the_same_definition_holds_at_most_the_no_junk_sentence() {
    let found: Vec<Found> = found(KRUST, "CASE")
        .into_iter()
        .filter(|found| found.entry != HELD_OPEN)
        .collect();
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
    assert_eq!(direct.len(), 3);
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

/// A module beside the KORE prelude (which declares `KItem` and `inj`) that writes one sentence
/// of each erratum form: t35's idempotency of the library Set's concatenation, t100's apartness
/// of the unit symbol `plus` from `x`, and t446's one-step no-junk at a `Map` cell collection's
/// sort; and beside them the parametric variant of t100's form, a named silence and no erratum.
const ALL_FORMS: &str = r#"[]
module MAIN
  import K []
  hooked-sort SortSet{} [concat{}(Lbl'Unds'Set'Unds'{}()), element{}(LblSetItem{}()), hook{}("SET.Set"), unit{}(Lbl'Stop'Set{}())]
  hooked-symbol Lbl'Stop'Set{}() : SortSet{} [function{}(), hook{}("SET.unit")]
  hooked-symbol LblSetItem{}(SortKItem{}) : SortSet{} [function{}(), hook{}("SET.element")]
  hooked-symbol Lbl'Unds'Set'Unds'{}(SortSet{}, SortSet{}) : SortSet{} [element{}(LblSetItem{}()), function{}(), hook{}("SET.concat"), idem{}(), unit{}(Lbl'Stop'Set{}())]
  sort SortS{} []
  symbol plus{}(SortS{}, SortS{}) : SortS{} [unit{}(e{}())]
  symbol e{}() : SortS{} []
  symbol x{}() : SortS{} []
  sort SortIdCell{} []
  sort SortBalCell{} []
  sort SortAcctCell{} []
  sort SortAcctsCell{} []
  hooked-sort SortAcctCellMap{} [concat{}(Lbl'Unds'AcctCellMap'Unds'{}()), element{}(LblAcctCellMapItem{}()), hook{}("MAP.Map"), unit{}(Lbl'Stop'AcctCellMap{}())]
  hooked-symbol Lbl'Stop'AcctCellMap{}() : SortAcctCellMap{} [function{}(), hook{}("MAP.unit")]
  hooked-symbol LblAcctCellMapItem{}(SortIdCell{}, SortAcctCell{}) : SortAcctCellMap{} [function{}(), hook{}("MAP.element")]
  hooked-symbol Lbl'Unds'AcctCellMap'Unds'{}(SortAcctCellMap{}, SortAcctCellMap{}) : SortAcctCellMap{} [function{}(), hook{}("MAP.concat")]
  symbol Lbl'-LT-'id'-GT-'{}() : SortIdCell{} [cell{}(), constructor{}(), functional{}(), injective{}()]
  symbol Lbl'-LT-'bal'-GT-'{}() : SortBalCell{} [cell{}(), constructor{}(), functional{}(), injective{}()]
  symbol Lbl'-LT-'acct'-GT-'{}(SortIdCell{}, SortBalCell{}) : SortAcctCell{} [cell{}(), constructor{}(), functional{}(), injective{}()]
  symbol Lbl'-LT-'accts'-GT-'{}(SortAcctCellMap{}) : SortAcctsCell{} [cell{}(), constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R}(Val:SortAcctCellMap{}, \equals{SortAcctCellMap{}, R}(Val:SortAcctCellMap{}, inj{SortAcctCell{}, SortAcctCellMap{}}(From:SortAcctCell{}))) [subsort{SortAcctCell{}, SortAcctCellMap{}}()]
  axiom{R} \equals{SortSet{}, R}(Lbl'Unds'Set'Unds'{}(K:SortSet{}, K:SortSet{}), K:SortSet{}) [idem{}()]
  axiom{} \not{SortS{}}(\and{SortS{}}(plus{}(X:SortS{}, Y:SortS{}), x{}())) [constructor{}()]
  axiom{R} \not{SortS{}}(\and{SortS{}}(plus{}(X:SortS{}, Y:SortS{}), x{}())) []
  axiom{} \or{SortAcctCellMap{}}(\exists{SortAcctCellMap{}}(Val:SortAcctCell{}, inj{SortAcctCell{}, SortAcctCellMap{}}(Val:SortAcctCell{})), \bottom{SortAcctCellMap{}}()) [constructor{}()]
endmodule []"#;

/// The three legs that leave a compiler erratum out decide by one list: over a text with all
/// three forms, the frontend's emission (`leave_out_errata`, given the module's declarations and
/// its axioms), the backend's load (`BackendDefinition::left_out_errata`) and `erratumSentences`
/// leave out the same sentences, each with the same entry: one of each form, and not the
/// parametric variant of t100's form beside them, which none of them leaves out.
#[test]
fn the_frontend_the_backend_and_erratum_sentences_leave_out_the_same_sentences() {
    let main = parse_definition(ALL_FORMS).unwrap().modules.pop().unwrap();
    let mut definition = standard_kore_prelude();
    definition.modules.push(main.clone());
    assert_eq!(first_violation(&definition), None);
    let written = |index: usize| main.sentences[index].clone();
    let axioms = (0..main.sentences.len())
        .filter(|&index| matches!(main.sentences[index], Sentence::Axiom { .. }))
        .collect::<Vec<_>>();
    let [_, t35, t100, parametric, t446] = axioms.as_slice() else {
        panic!("five axioms: {axioms:?}");
    };
    let expected = vec![
        (SET_CONCAT_OVERLAP, written(*t35)),
        (CTOR_UNIT, written(*t100)),
        (CELL_COLLECTION_NO_JUNK, written(*t446)),
    ];

    let text = Printer::pretty(100).print_definition(&definition);
    let reported = found(&text, "MAIN");
    let read = parse_definition(&text).unwrap();
    let napi = reported
        .iter()
        .zip(checked(&read, &reported))
        .map(|(found, sentence)| (found.entry, sentence.clone()))
        .collect::<Vec<_>>();
    assert!(reported.iter().all(|found| found.module == "MAIN"));

    let loaded = BackendDefinition::internalize(&definition, "MAIN")
        .unwrap_or_else(|error| panic!("the text loads: {error}"));
    let backend = loaded
        .left_out_errata()
        .iter()
        .map(|left_out| {
            assert_eq!(&*left_out.module, "MAIN");
            (left_out.erratum.id(), written(left_out.index))
        })
        .collect::<Vec<_>>();

    let (mut module_axioms, declarations): (Vec<_>, Vec<_>) = main
        .sentences
        .iter()
        .cloned()
        .partition(|sentence| matches!(sentence, Sentence::Axiom { .. }));
    let mut module = Module {
        name: main.name.clone(),
        sentences: declarations,
        attributes: main.attributes.clone(),
    };
    let frontend = leave_out_errata(&mut module, &mut module_axioms)
        .into_iter()
        .map(|(erratum, sentence)| (erratum.id(), sentence))
        .collect::<Vec<_>>();
    assert!(module_axioms.contains(&written(*parametric)));

    assert_eq!(frontend, expected);
    assert_eq!(backend, expected);
    assert_eq!(napi, expected);
}
