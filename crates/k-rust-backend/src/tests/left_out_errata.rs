//! A loaded KORE text that writes the exact form of the compiler erratum kk:t35-set-concat-overlap
//! or kk:t100-ctor-unit: the ruling says the sentence is not in the theory of the K text, so the
//! load leaves it out of every theory it builds, by its form, and names it
//! ([`BackendDefinition::left_out_errata`]), as it does kk:t446-cell-collection-nojunk-erratum's
//! (`cell_collection_no_junk`).

use k_rust_kore::kore::ast as kore;
use k_rust_kore::kore::errata::Erratum;
use k_rust_kore::kore::parser::parse_definition;
use k_rust_kore::kore::silence::Silence;
use k_rust_kore::kore::validity::first_violation;

use crate::definition::{BackendDefinition, LeftOutErratum};

/// The sentence index the first of the extra sentences has in module `MAIN`, in both texts.
const FIRST_EXTRA: usize = 10;

/// A library `Set` sort (`SET.Set`, its element at `KItem`), its concatenation hooked to the
/// nilpotent `SET.concat` and declared `idem` as K's `domains.md` declares `_Set_`, a second
/// `SET.Set` sort `IntSet` whose element is at `Int`, and then `sentences`.
fn set_text(sentences: &[&str]) -> String {
    format!(
        r#"[]
    module MAIN
        sort SortKItem{{}} []
        sort SortInt{{}} []
        hooked-sort SortSet{{}} [concat{{}}(Lbl'Unds'Set'Unds'{{}}()), element{{}}(LblSetItem{{}}()), hook{{}}("SET.Set"), unit{{}}(Lbl'Stop'Set{{}}())]
        hooked-symbol Lbl'Stop'Set{{}}() : SortSet{{}} [function{{}}(), hook{{}}("SET.unit")]
        hooked-symbol LblSetItem{{}}(SortKItem{{}}) : SortSet{{}} [function{{}}(), hook{{}}("SET.element")]
        hooked-symbol Lbl'Unds'Set'Unds'{{}}(SortSet{{}}, SortSet{{}}) : SortSet{{}} [element{{}}(LblSetItem{{}}()), function{{}}(), hook{{}}("SET.concat"), idem{{}}(), unit{{}}(Lbl'Stop'Set{{}}())]
        hooked-sort SortIntSet{{}} [concat{{}}(Lbl'Unds'IntSet'Unds'{{}}()), element{{}}(LblIntSetItem{{}}()), hook{{}}("SET.Set"), unit{{}}(Lbl'Stop'IntSet{{}}())]
        hooked-symbol Lbl'Stop'IntSet{{}}() : SortIntSet{{}} [function{{}}(), hook{{}}("SET.unit")]
        hooked-symbol LblIntSetItem{{}}(SortInt{{}}) : SortIntSet{{}} [function{{}}(), hook{{}}("SET.element")]
        hooked-symbol Lbl'Unds'IntSet'Unds'{{}}(SortIntSet{{}}, SortIntSet{{}}) : SortIntSet{{}} [function{{}}(), hook{{}}("SET.concat"), idem{{}}()]
        {}
    endmodule []"#,
        sentences.join("\n        ")
    )
}

/// A binary `plus` that carries `unit{}(e())`, the constants `e` and `x`, and then
/// `sentences`; the fillers keep the first extra sentence at [`FIRST_EXTRA`].
fn unit_text(sentences: &[&str]) -> String {
    format!(
        r#"[]
    module MAIN
        sort SortS{{}} []
        symbol plus{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [unit{{}}(e{{}}())]
        symbol e{{}}() : SortS{{}} []
        symbol x{{}}() : SortS{{}} []
        symbol filler1{{}}() : SortS{{}} []
        symbol filler2{{}}() : SortS{{}} []
        symbol filler3{{}}() : SortS{{}} []
        symbol filler4{{}}() : SortS{{}} []
        symbol filler5{{}}() : SortS{{}} []
        symbol filler6{{}}() : SortS{{}} []
        {}
    endmodule []"#,
        sentences.join("\n        ")
    )
}

/// The valid text `text`, loaded, with the sentences of its module `MAIN`.
fn load(text: &str) -> (BackendDefinition, Vec<kore::Sentence>) {
    let parsed = parse_definition(text).unwrap();
    assert_eq!(first_violation(&parsed), None, "{text}");
    let definition = BackendDefinition::internalize(&parsed, "MAIN")
        .unwrap_or_else(|error| panic!("{error}\n{text}"));
    let main = parsed
        .modules
        .into_iter()
        .find(|module| module.name == "MAIN");
    (definition, main.unwrap().sentences)
}

/// Whether the axiom `sentence` is among the loaded axioms.
fn is_loaded(definition: &BackendDefinition, sentence: &kore::Sentence) -> bool {
    let kore::Sentence::Axiom { pattern, .. } = sentence else {
        panic!("not an axiom: {sentence:?}");
    };
    definition
        .axioms()
        .iter()
        .any(|axiom| axiom.pattern == **pattern)
}

fn left_out(index: usize, erratum: Erratum) -> LeftOutErratum {
    LeftOutErratum {
        module: "MAIN".into(),
        index,
        erratum,
    }
}

const T35_FORM: &str = r"axiom{R} \equals{SortSet{}, R}(Lbl'Unds'Set'Unds'{}(K:SortSet{}, K:SortSet{}), K:SortSet{}) []";

/// T35's exact form, the unconditional `K K = K` at the library Set sort, is left out as
/// [`Erratum::T35`], written with or without the `idem{}()` its compiler tags it with (the
/// axiom's attributes are no part of the form): it is not among the loaded axioms, and the load
/// names it. The contrast is the same equation at `IntSet`, whose element is at `Int`, where t35
/// states no erratum: it is no erratum, so it is loaded, and nothing is left out.
#[test]
fn the_idempotent_set_concatenation_is_left_out_as_its_erratum() {
    let tagged = r"axiom{Q} \equals{SortSet{}, Q}(Lbl'Unds'Set'Unds'{}(X:SortSet{}, X:SortSet{}), X:SortSet{}) [idem{}()]";
    let (definition, sentences) = load(&set_text(&[T35_FORM, tagged]));
    assert_eq!(
        definition.left_out_errata(),
        [
            left_out(FIRST_EXTRA, Erratum::T35),
            left_out(FIRST_EXTRA + 1, Erratum::T35)
        ]
    );
    assert_eq!(
        definition.left_out_errata()[0].erratum.id(),
        "kk:t35-set-concat-overlap"
    );
    assert!(!is_loaded(&definition, &sentences[FIRST_EXTRA]));
    assert!(!is_loaded(&definition, &sentences[FIRST_EXTRA + 1]));

    let element_at_int = r"axiom{R} \equals{SortIntSet{}, R}(Lbl'Unds'IntSet'Unds'{}(K:SortIntSet{}, K:SortIntSet{}), K:SortIntSet{}) [idem{}()]";
    let (definition, sentences) = load(&set_text(&[element_at_int]));
    assert!(definition.left_out_errata().is_empty());
    assert!(is_loaded(&definition, &sentences[FIRST_EXTRA]));
}

/// T100's exact forms at the unit symbol `plus`, (a) its apartness from `x` and (b) its one-way
/// law, written as axioms without sort parameters and without `constructor{}()` (the axiom's
/// attributes are no part of the form), are left out as [`Erratum::T100`]: neither is among the
/// loaded axioms, the load names both, and neither is read as a fact. The contrast is (a) under
/// an axiom sort parameter, outside the exact form: the named silence
/// `unit-no-confusion-under-sort-parameters`, which is passed, not left out. It stays among the
/// loaded axioms, read as no fact.
#[test]
fn a_unit_symbols_no_confusion_is_left_out_as_its_erratum() {
    let apart = r"axiom{} \not{SortS{}}(\and{SortS{}}(plus{}(X:SortS{}, Y:SortS{}), x{}())) []";
    let one_way = r"axiom{} \implies{SortS{}}(\and{SortS{}}(plus{}(X0:SortS{}, X1:SortS{}), plus{}(Y0:SortS{}, Y1:SortS{})), plus{}(\and{SortS{}}(X0:SortS{}, Y0:SortS{}), \and{SortS{}}(X1:SortS{}, Y1:SortS{}))) []";
    let (definition, sentences) = load(&unit_text(&[apart, one_way]));
    assert_eq!(
        definition.left_out_errata(),
        [
            left_out(FIRST_EXTRA, Erratum::T100),
            left_out(FIRST_EXTRA + 1, Erratum::T100)
        ]
    );
    assert_eq!(
        definition.left_out_errata()[0].erratum.id(),
        "kk:t100-ctor-unit"
    );
    assert!(!is_loaded(&definition, &sentences[FIRST_EXTRA]));
    assert!(!is_loaded(&definition, &sentences[FIRST_EXTRA + 1]));
    let stated = definition.symbols()["plus"].attributes.stated_facts();
    assert!(!stated.apart_from("x") && !stated.one_way());
    assert!(definition.passed_silences().is_empty());

    let parametric =
        r"axiom{R} \not{SortS{}}(\and{SortS{}}(plus{}(X:SortS{}, Y:SortS{}), x{}())) []";
    let (definition, sentences) = load(&unit_text(&[parametric]));
    assert!(definition.left_out_errata().is_empty());
    assert_eq!(
        definition.passed_silences(),
        [(
            ("MAIN".into(), FIRST_EXTRA),
            Silence::UNIT_NO_CONFUSION_UNDER_SORT_PARAMETERS
        )]
    );
    assert!(is_loaded(&definition, &sentences[FIRST_EXTRA]));
    assert!(
        !definition.symbols()["plus"]
            .attributes
            .stated_facts()
            .apart_from("x")
    );
}
