//! The plain-symbol withhold (kink-native `plain`): a specification that declares a plain symbol
//! no written sentence states to have one value is refused at stage `inputs`, reason
//! `plain-one-value`, naming the symbol; and a mutant that declares one is `not-admitted`, outside
//! the score.
//!
//! kompile declares every equation head it emits `function{}()` and refuses `total` without
//! `function`, so no K specification is known to declare a plain symbol: in practice the class
//! comes from hand-written KORE, which kink-flow's own front end does not read.
//! The refusal is checked on the input backend of a KORE text through kink-corpus's
//! `plain_one_value_refusal`, the function kink-flow's admission calls at stage `inputs`, and a
//! K specification with an `anywhere` head is shown not to be refused for it.

use k_rust::backend::Backend;
use kink_corpus::admission::plain_one_value_refusal;
use kink_flow::FlowManifest;
use std::{fs, path::Path};

/// A definition whose `Lblf` declares `total{}()` without `function{}()`, with `axioms` added.
fn kore(axioms: &str) -> String {
    format!(
        "[]\nmodule MAIN\n  sort SortNat{{}} []\n  \
         symbol Lblz{{}}() : SortNat{{}} [constructor{{}}()]\n  \
         symbol Lblf{{}}(SortNat{{}}) : SortNat{{}} [total{{}}()]\n  \
         symbol Lblg{{}}(SortNat{{}}) : SortNat{{}} [function{{}}(), total{{}}()]\n  \
         {axioms}\nendmodule []\n"
    )
}

/// The input backend of a definition with a plain symbol and no one-value sentence is refused at
/// `inputs`, reason `plain-one-value`, its detail naming that symbol alone, the k-rust ticket and
/// the expiry; with a written one-value sentence (form F1) of it, nothing is refused.
#[test]
fn a_plain_symbol_without_a_one_value_sentence_refuses_the_specification() {
    let text = kore("");
    let mut backend = Backend::new(&text, "MAIN", kink_native::BACKEND_OPTIONS).unwrap();
    let refusal = plain_one_value_refusal(&mut backend).unwrap_err();
    assert_eq!(
        (refusal.stage.as_str(), refusal.reason.as_str()),
        ("inputs", "plain-one-value"),
        "{}",
        refusal.detail
    );
    assert!(refusal.detail.contains("Lblf "), "{}", refusal.detail);
    for absent in ["Lblz", "Lblg"] {
        assert!(!refusal.detail.contains(absent), "{}", refusal.detail);
    }
    for named in [
        "krust-plain-one-value-assumptions",
        "closed-world audit",
        "kk:t464",
        "kk:t493",
    ] {
        assert!(refusal.detail.contains(named), "{}", refusal.detail);
    }

    let text = kore(
        r"axiom{R} \exists{R}(V:SortNat{}, \equals{SortNat{}, R}(V:SortNat{},
            Lblf{}(X:SortNat{}))) []",
    );
    let mut backend = Backend::new(&text, "MAIN", kink_native::BACKEND_OPTIONS).unwrap();
    assert_eq!(plain_one_value_refusal(&mut backend), Ok(()));
}

/// A K specification whose `wrap` heads a partial `anywhere` rule is not refused for the
/// withhold: kompile declares the head `function{}()`, so it is a partial function, not plain.
#[test]
fn a_k_anywhere_head_is_not_refused_for_the_withhold() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-plain-one-value-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("plain.k"),
        "module PLAIN\n  imports INT\n  \
         syntax S ::= mk(Int) [symbol(mk)] | wrap(Int) [symbol(wrap)]\n  \
         rule wrap(X) => mk(X /Int 0) [anywhere]\nendmodule\n",
    )
    .unwrap();
    fs::write(
        dir.join("FLOW.toml"),
        "[spec]\nentry = \"plain.k\"\nmain_module = \"PLAIN\"\n\n\
         [[program]]\nid = \"p\"\ntext = \"mk(1)\"\n",
    )
    .unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let (record, _) = kink_flow::admit_spec(&manifest);
    assert_ne!(
        record
            .refusal
            .as_ref()
            .map(|refusal| refusal.reason.as_str()),
        Some("plain-one-value"),
        "{:?}",
        record.refusal
    );
}

/// A mutant refused by the withhold is `not-admitted` (outside the score, never killed or
/// survived), and its reason, the kebab case of the failure's name, has an action to take.
#[test]
fn a_plain_one_value_mutant_is_not_admitted() {
    let failure = kink_campaign::MutantScopeFailure::PlainOneValue;
    assert_eq!(failure.status(), kink_campaign::MutantStatus::NotAdmitted);
    assert_eq!(format!("{failure:?}"), "PlainOneValue");
    let action = kink_flow::report::action(
        "not-admitted",
        Some(kink_native::plain::PLAIN_ONE_VALUE_REASON),
    )
    .unwrap();
    assert!(
        action.contains("krust-plain-one-value-assumptions"),
        "{action}"
    );
}
