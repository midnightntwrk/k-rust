//! A loaded KORE text that writes the one-step no-junk sentence of a `Map` cell collection's sort,
//! `\or{Y}(\exists{Y}(V:C, inj{C, Y}(V:C)), \bottom{Y}())` with `C` its instance sort: the
//! compiler erratum kk:t446-cell-collection-nojunk-erratum [ruling.kore] (1) rules by that form,
//! scoped by kk:t405-hook-attribute [ruling.kore] (5). The load leaves it out by its form, before
//! any theory reads it, and names it by that entry ([`BackendDefinition::left_out_errata`]).

use k_rust_kore::kore::ast as kore;
use k_rust_kore::kore::errata::Erratum;
use k_rust_kore::kore::parser::parse_definition;

use crate::definition::{BackendDefinition, DefinitionError, LeftOutErratum};
use crate::rule::AxiomError;
use crate::term::Sort;

/// The no-junk sentence of the collection's sort, with `attributes` written after it.
fn collection_no_junk(attributes: &str) -> String {
    format!(
        r"axiom{{}} \or{{SortAcctCellMap{{}}}}(\exists{{SortAcctCellMap{{}}}}(Val:SortAcctCell{{}}, inj{{SortAcctCell{{}}, SortAcctCellMap{{}}}}(Val:SortAcctCell{{}})), \bottom{{SortAcctCellMap{{}}}}()) [{attributes}]"
    )
}

/// An optional cell's no-junk sentence, with `attributes` written after it: the absent cell is a
/// further disjunct, and its sort carries no collection hook (t446 [ruling.kore] (4)).
fn optional_no_junk(attributes: &str) -> String {
    format!(
        r"axiom{{}} \or{{SortAcctCellOpt{{}}}}(LblnoAcctCell{{}}(), \exists{{SortAcctCellOpt{{}}}}(Val:SortAcctCell{{}}, inj{{SortAcctCell{{}}, SortAcctCellOpt{{}}}}(Val:SortAcctCell{{}})), \bottom{{SortAcctCellOpt{{}}}}()) [{attributes}]"
    )
}

/// A `Map` cell collection `<accts>` of `<acct>` instances keyed by their `<id>` cell, the
/// subsort sentences `AcctCell < AcctCellMap` and `AcctCell < AcctCellOpt`, the instance cell's
/// own no-junk, and then `sentences`.
fn source(sentences: &[String]) -> String {
    format!(
        r#"[]
        module MAIN
          symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
          sort SortIdCell{{}} []
          sort SortBalCell{{}} []
          sort SortAcctCell{{}} []
          sort SortAcctsCell{{}} []
          sort SortAcctCellOpt{{}} []
          hooked-sort SortAcctCellMap{{}} [concat{{}}(Lbl'Unds'AcctCellMap'Unds'{{}}()), element{{}}(LblAcctCellMapItem{{}}()), hook{{}}("MAP.Map"), unit{{}}(Lbl'Stop'AcctCellMap{{}}())]
          hooked-symbol Lbl'Stop'AcctCellMap{{}}() : SortAcctCellMap{{}} [function{{}}(), hook{{}}("MAP.unit")]
          hooked-symbol LblAcctCellMapItem{{}}(SortIdCell{{}}, SortAcctCell{{}}) : SortAcctCellMap{{}} [function{{}}(), hook{{}}("MAP.element")]
          hooked-symbol Lbl'Unds'AcctCellMap'Unds'{{}}(SortAcctCellMap{{}}, SortAcctCellMap{{}}) : SortAcctCellMap{{}} [function{{}}(), hook{{}}("MAP.concat")]
          symbol Lbl'-LT-'id'-GT-'{{}}() : SortIdCell{{}} [cell{{}}(), constructor{{}}(), functional{{}}(), injective{{}}()]
          symbol Lbl'-LT-'bal'-GT-'{{}}() : SortBalCell{{}} [cell{{}}(), constructor{{}}(), functional{{}}(), injective{{}}()]
          symbol Lbl'-LT-'acct'-GT-'{{}}(SortIdCell{{}}, SortBalCell{{}}) : SortAcctCell{{}} [cell{{}}(), constructor{{}}(), functional{{}}(), injective{{}}()]
          symbol Lbl'-LT-'accts'-GT-'{{}}(SortAcctCellMap{{}}) : SortAcctsCell{{}} [cell{{}}(), constructor{{}}(), functional{{}}(), injective{{}}()]
          symbol LblnoAcctCell{{}}() : SortAcctCellOpt{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
          axiom{{R}} \exists{{R}}(Val:SortAcctCellMap{{}}, \equals{{SortAcctCellMap{{}}, R}}(Val:SortAcctCellMap{{}}, inj{{SortAcctCell{{}}, SortAcctCellMap{{}}}}(From:SortAcctCell{{}}))) [subsort{{SortAcctCell{{}}, SortAcctCellMap{{}}}}()]
          axiom{{R}} \exists{{R}}(Val:SortAcctCellOpt{{}}, \equals{{SortAcctCellOpt{{}}, R}}(Val:SortAcctCellOpt{{}}, inj{{SortAcctCell{{}}, SortAcctCellOpt{{}}}}(From:SortAcctCell{{}}))) [subsort{{SortAcctCell{{}}, SortAcctCellOpt{{}}}}()]
          axiom{{}} \or{{SortAcctCell{{}}}}(\exists{{SortAcctCell{{}}}}(I:SortIdCell{{}}, \exists{{SortAcctCell{{}}}}(B:SortBalCell{{}}, Lbl'-LT-'acct'-GT-'{{}}(I:SortIdCell{{}}, B:SortBalCell{{}}))), \bottom{{SortAcctCell{{}}}}()) [constructor{{}}()]
          {}
        endmodule []"#,
        sentences.join("\n          ")
    )
}

fn load(sentences: &[String]) -> Result<BackendDefinition, DefinitionError> {
    BackendDefinition::internalize(&parse_definition(&source(sentences)).unwrap(), "MAIN")
}

/// The sorts of the loaded axioms whose pattern is an `\or`: the no-junk sentences read.
fn read_no_junk_sorts(definition: &BackendDefinition) -> Vec<String> {
    definition
        .axioms()
        .iter()
        .filter_map(|axiom| match &axiom.pattern {
            kore::Pattern::Or {
                sort: kore::Sort::Application { name, .. },
                ..
            } => Some(name.clone()),
            _ => None,
        })
        .collect()
}

/// The sentence index the first of `source`'s extra sentences has in module `MAIN`.
const FIRST_EXTRA: usize = 18;

/// The sentence is left out as the t446 erratum, at its own position, and it is in no theory:
/// no loaded axiom is an `\or` at the collection's sort, and the sort has no finite constructor
/// domain. Beside it, the instance cell's no-junk and the optional cell's are read, and
/// `AcctCell` gets its finite domain from its own.
///
/// The text declares no unhooked function of the collection's sort (no `init` or `project`
/// symbol), so nothing but the exclusion keeps the sentence from giving the sort the finite
/// domain `{inj{AcctCell, AcctCellMap}}`: the hooked role symbols are no fixed-root symbols that
/// would make that domain incomplete. Reading the sentence would state that every collection,
/// the empty one too, is one instance's injection (t446 reason (1), (4)). The contrast is
/// `Wrap`, an unhooked sort with the one subsort `AcctCell` and the same one-step no-junk
/// sentence: it is no erratum there, and the load reads it as `Wrap`'s finite domain.
#[test]
fn the_collection_injection_no_junk_is_left_out_as_its_erratum() {
    let definition = load(&[
        collection_no_junk("constructor{}()"),
        optional_no_junk("constructor{}()"),
        "sort SortWrap{} []".to_owned(),
        r"axiom{R} \exists{R}(Val:SortWrap{}, \equals{SortWrap{}, R}(Val:SortWrap{}, inj{SortAcctCell{}, SortWrap{}}(From:SortAcctCell{}))) [subsort{SortAcctCell{}, SortWrap{}}()]".to_owned(),
        r"axiom{} \or{SortWrap{}}(\exists{SortWrap{}}(Val:SortAcctCell{}, inj{SortAcctCell{}, SortWrap{}}(Val:SortAcctCell{})), \bottom{SortWrap{}}()) [constructor{}()]".to_owned(),
    ])
    .unwrap();
    assert_eq!(
        definition.left_out_errata(),
        [LeftOutErratum {
            module: "MAIN".into(),
            index: FIRST_EXTRA,
            erratum: Erratum::T446,
        }]
    );
    assert_eq!(
        definition.left_out_errata()[0].erratum.id(),
        "kk:t446-cell-collection-nojunk-erratum"
    );
    assert_eq!(
        read_no_junk_sorts(&definition),
        ["SortAcctCell", "SortAcctCellOpt", "SortWrap"]
    );
    assert!(
        definition
            .finite_constructor_heads(&Sort::simple("SortAcctCellMap"))
            .is_none()
    );
    assert!(
        definition
            .finite_constructor_heads(&Sort::simple("SortWrap"))
            .is_some()
    );
    assert!(
        definition
            .finite_constructor_heads(&Sort::simple("SortAcctCell"))
            .is_some()
    );
}

/// The sentence is left out by its form, which leaves its attributes out of the match: written
/// without `constructor{}()` it is left out all the same, and the load succeeds. The optional
/// cell's sentence written without the attribute is not the erratum, and is read as any `\or`
/// axiom without it is: the load refuses it.
#[test]
fn the_form_without_its_constructor_attribute_is_left_out_the_same() {
    let definition = load(&[collection_no_junk("")]).unwrap();
    assert_eq!(
        definition.left_out_errata(),
        [LeftOutErratum {
            module: "MAIN".into(),
            index: FIRST_EXTRA,
            erratum: Erratum::T446,
        }]
    );
    assert_eq!(read_no_junk_sorts(&definition), ["SortAcctCell"]);
    assert!(matches!(
        load(&[optional_no_junk("")]),
        Err(DefinitionError::Axiom(AxiomError::Unexpected))
    ));
}

/// A text without the sentence leaves nothing out.
#[test]
fn a_text_without_the_sentence_leaves_nothing_out() {
    let definition = load(&[optional_no_junk("constructor{}()")]).unwrap();
    assert!(definition.left_out_errata().is_empty());
}
