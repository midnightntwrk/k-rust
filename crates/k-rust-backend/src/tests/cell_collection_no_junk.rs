//! A loaded KORE text that writes the one-step no-junk sentence of a `Map` cell collection's sort,
//! `\or{Y}(\exists{Y}(V:C, inj{C, Y}(V:C)), \bottom{Y}())` with `C` its instance sort: the
//! compiler erratum kk:t446-cell-collection-nojunk-erratum [ruling.kore] (1) rules by that form,
//! scoped by kk:t405-hook-attribute [ruling.kore] (5). The load leaves it out by its form, before
//! any theory reads it, and names it by that entry ([`BackendDefinition::left_out_errata`]).

use k_rust_kore::kore::ast as kore;
use k_rust_kore::kore::errata::Erratum;
use k_rust_kore::kore::parser::parse_definition;
use k_rust_kore::kore::validity::{Condition, first_violation};

use crate::definition::{BackendDefinition, DefinitionError, LeftOutErratum};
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
    source_in("", "", sentences)
}

/// [`source`], with the modules `before` written ahead of `MAIN` and `imports` as `MAIN`'s first
/// sentences.
fn source_in(before: &str, imports: &str, sentences: &[String]) -> String {
    format!(
        r#"[]
        {before}
        module MAIN
          {imports}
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
/// cell's sentence written without the attribute is not the erratum, and is read as the same
/// no-junk sentence it is with the attribute, which does not change what it states
/// (kk:t396-ctor-attribute-alone (3); k-rust-a8's ruling of 2026-12-05, NOJUNKFORM): the same
/// sorts read and the same finite domain of `AcctCellOpt`. (Before NOJUNKFORM the load refused it
/// as a sentence of the theory it does not read.)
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
    let bare = load(&[optional_no_junk("")]).unwrap();
    let attributed = load(&[optional_no_junk("constructor{}()")]).unwrap();
    assert!(bare.left_out_errata().is_empty());
    assert_eq!(read_no_junk_sorts(&bare), read_no_junk_sorts(&attributed));
    let optional = Sort::simple("SortAcctCellOpt");
    assert!(attributed.finite_constructor_heads(&optional).is_some());
    assert_eq!(
        bare.finite_constructor_heads(&optional),
        attributed.finite_constructor_heads(&optional)
    );
    // Nor does a `\bottom` operand, `\or`'s unit: without it, and without the attribute, the
    // sentence gives the same finite domain.
    let bottomless = load(&[r"axiom{} \or{SortAcctCellOpt{}}(LblnoAcctCell{}(), \exists{SortAcctCellOpt{}}(Val:SortAcctCell{}, inj{SortAcctCell{}, SortAcctCellOpt{}}(Val:SortAcctCell{}))) []".to_owned()]).unwrap();
    assert_eq!(
        bottomless.finite_constructor_heads(&optional),
        attributed.finite_constructor_heads(&optional)
    );
}

/// NOJUNKFORM-2 (k-rust-a8's ruling (a) of 2026-12-05): the finite constructor domains select a
/// no-junk sentence by the one predicate every confinement reader shares
/// ([`crate::rule::no_junk_listing`]). The optional cell's sentence with `inj` applied at a fixed
/// `<bal>` argument carries `constructor{}()`, so the load sets it aside, yet it lists no
/// generator's whole image, so no reader counts it and it gives no domain; without the attribute
/// the load refuses it, no listing. The listing carrying `simplification{}()` is a claim
/// (kk:t217), not a sentence: it gives no domain either.
#[test]
fn only_a_no_junk_listing_gives_a_finite_domain() {
    let optional = Sort::simple("SortAcctCellOpt");
    let fixed = |attributes: &str| {
        load(&[format!(
            r"axiom{{}} \or{{SortAcctCellOpt{{}}}}(LblnoAcctCell{{}}(), \exists{{SortAcctCellOpt{{}}}}(I:SortIdCell{{}}, inj{{SortAcctCell{{}}, SortAcctCellOpt{{}}}}(Lbl'-LT-'acct'-GT-'{{}}(I:SortIdCell{{}}, Lbl'-LT-'bal'-GT-'{{}}()))), \bottom{{SortAcctCellOpt{{}}}}()) [{attributes}]"
        )])
    };
    let attributed = fixed("constructor{}()").unwrap();
    assert!(attributed.finite_constructor_heads(&optional).is_none());
    assert!(fixed("").is_err());
    let claim = load(&[optional_no_junk("constructor{}(), simplification{}()")]);
    assert!(
        !claim
            .as_ref()
            .is_ok_and(|claim| claim.finite_constructor_heads(&optional).is_some())
    );
}

/// A text without the sentence leaves nothing out.
#[test]
fn a_text_without_the_sentence_leaves_nothing_out() {
    let definition = load(&[optional_no_junk("constructor{}()")]).unwrap();
    assert!(definition.left_out_errata().is_empty());
}

/// A text that declares the sort injection `inj` twice is no valid KORE definition
/// (kk:t414-duplicate-declaration: the second, identical declaration is an `IdenticalDuplicate`),
/// wherever the second declaration is: in `MAIN`, in a module `MAIN` imports, or in a module it
/// does not reach. The load refuses it in every case as invalid, naming that violation, so no
/// definition comes back to record the t446 erratum from. The contrast is the same text with
/// `inj` declared once, which loads and records the sentence as `T446`.
#[test]
fn a_doubly_declared_sort_injection_is_refused_and_no_erratum_survives() {
    let second = "symbol inj{From, To}(From) : To [sortInjection{}()]";
    let other = format!("module OTHER\n          {second}\n        endmodule []");
    let erratum = collection_no_junk("constructor{}()");
    let parsed = |text: &str| parse_definition(text).unwrap();

    // Contrast: one declaration. The text is valid, and the sentence is recorded as T446.
    let once = parsed(&source(std::slice::from_ref(&erratum)));
    assert_eq!(first_violation(&once), None);
    let loaded = BackendDefinition::internalize(&once, "MAIN").unwrap();
    assert_eq!(
        loaded
            .left_out_errata()
            .iter()
            .map(|left_out| left_out.erratum)
            .collect::<Vec<_>>(),
        [Erratum::T446]
    );

    // The same text with a second, identical declaration of `inj`. Each case is
    // (module of the later declaration, its sentence index, the text). In `MAIN`, `inj` is
    // sentence 0 and the erratum is sentence `FIRST_EXTRA`, so the second `inj` follows it.
    let cases = [
        // the second declaration in MAIN, after the sentence
        (
            "MAIN",
            FIRST_EXTRA + 1,
            source(&[erratum.clone(), second.to_owned()]),
        ),
        // in OTHER, which MAIN imports; OTHER comes first, so MAIN's (after its import) is the later one
        (
            "MAIN",
            1,
            source_in(&other, "import OTHER []", std::slice::from_ref(&erratum)),
        ),
        // in OTHER, which MAIN does not reach
        (
            "OTHER",
            0,
            source(std::slice::from_ref(&erratum)) + "\n" + &other,
        ),
    ];
    for (module, sentence, text) in &cases {
        let definition = parsed(text);
        let violation = first_violation(&definition).expect("a doubled declaration is invalid");
        assert_eq!(
            violation.condition,
            Condition::IdenticalDuplicate,
            "{module}"
        );
        assert_eq!(violation.condition.entry(), "kk:t414-duplicate-declaration");
        assert_eq!(
            (violation.module.as_str(), violation.sentence),
            (*module, Some(*sentence)),
            "{text}"
        );
    }
    // The load consults validity first on any error, so each refusal is that violation, whichever
    // of the load's own checks (a symbol declared twice, a name two modules declare) met it first.
    for (module, _, text) in &cases {
        let definition = parsed(text);
        match BackendDefinition::internalize(&definition, "MAIN") {
            Err(DefinitionError::Invalid(violation)) => {
                assert_eq!(Some(*violation), first_violation(&definition), "{module}");
            }
            other => panic!("{module}: refused as invalid: {:?}", other.err()),
        }
    }
}
