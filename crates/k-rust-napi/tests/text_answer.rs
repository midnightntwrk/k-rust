//! The document behind `textAnswer` (`src/text_answer.rs`), compiled here on its own: the crate's
//! library links against Node's symbols and has no test harness. Each text goes to k-rust's
//! backend as written, and every check reads the document's fields.

#[path = "../src/text_answer.rs"]
mod text_answer;

use k_rust::backend::{Backend, BackendOptions};
use k_rust::k_rust_backend::open_point::ReadingMode;
use serde_json::Value;

/// A class of `function{}()`, `functional{}()` constants written equal and, with `apart`,
/// written apart: no model by kk:t397-functional-attribute-alone's `functional-axiom`, the
/// default reading of functional-attribute-meaning (`k_rust::direct_answer::theory_no_model`),
/// the text the CLI and the RPC server pin their routes on. Without the apart sentence it has a
/// model.
fn apart_class(apart: bool) -> String {
    format!(
        "[]\nmodule APART-CLASS\n  sort SortS{{}} []\n  sort SortP{{}} []\n  \
         symbol Lbla{{}}() : SortS{{}} [function{{}}(), functional{{}}()]\n  \
         symbol Lblb{{}}() : SortS{{}} [function{{}}(), functional{{}}()]\n  \
         symbol Lblgo{{}}() : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]\n  \
         axiom{{R}} \\implies{{R}}(\\and{{R}}(\\top{{R}}(), \\top{{R}}()), \
         \\equals{{SortS{{}}, R}}(Lbla{{}}(), \\and{{SortS{{}}}}(Lblb{{}}(), \\top{{SortS{{}}}}()))) []\n\
         {}endmodule []\n",
        if apart {
            "  axiom{} \\not{SortS{}} (\\and{SortS{}} (Lbla{}(), Lblb{}())) []\n"
        } else {
            ""
        }
    )
}

fn document(text: &str, module: &str, mode: ReadingMode) -> Value {
    let backend = Backend::new(text, module, BackendOptions::DEFAULT).expect("the text loads");
    text_answer::of_backend(&backend, None, mode).expect("the text's answer")
}

/// k-rust-a8's THEORYROUTES ruling (2026-12-05): `textAnswer` answers through the theory's no
/// model that rests on a reading, as every route whose answer presumes a model does. In default
/// mode the document is `noModel` naming kk:t836 and recording the reading it rests on in
/// `readings`, with no sentence of the text's own; in strict mode it is `stopped` at
/// functional-attribute-meaning with the strict stop's ticket and `krun`'s status 1, not no
/// model, taking no reading. The control without the apart sentence answers `none` in both
/// modes, taking no reading.
#[test]
fn text_answer_reads_the_theory_s_no_model_resting_on_a_reading() {
    let apart = apart_class(true);
    let answer = document(&apart, "APART-CLASS", ReadingMode::Default);
    assert_eq!(answer["kind"], "noModel", "{answer:#}");
    assert_eq!(answer["ticket"], "KK-KRUST-L3-NO-MODEL", "{answer:#}");
    assert_eq!(answer["exit"], 3, "{answer:#}");
    assert_eq!(answer["sentences"], serde_json::json!([]), "{answer:#}");
    assert_eq!(
        answer["entries"],
        serde_json::json!(["kk:t836-written-facts-no-denotation"]),
        "{answer:#}"
    );
    assert_eq!(
        answer["readings"],
        serde_json::json!(["kk:t397-functional-attribute-alone#functional-axiom"]),
        "{answer:#}"
    );
    let message = answer["message"].as_str().unwrap();
    assert!(
        message.starts_with("no model: ")
            && message.contains("kk:t836-written-facts-no-denotation")
            && message.contains("kk:t397-functional-attribute-alone#functional-axiom"),
        "{message}"
    );

    let strict = document(&apart, "APART-CLASS", ReadingMode::Strict);
    assert_eq!(strict["kind"], "stopped", "{strict:#}");
    assert_eq!(strict["exit"], 1, "{strict:#}");
    assert_eq!(
        strict["ticket"],
        k_rust::direct_answer::tickets::STRICT_STOP,
        "{strict:#}"
    );
    assert_eq!(strict["readings"], serde_json::json!([]), "{strict:#}");
    let message = strict["message"].as_str().unwrap();
    assert!(
        message.contains("a strict run stops at the open point functional-attribute-meaning")
            && !message.starts_with("no model"),
        "{message}"
    );

    let control = apart_class(false);
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        assert_eq!(
            document(&control, "APART-CLASS", mode),
            serde_json::json!({ "kind": "none", "readings": [] }),
            "{mode:?}"
        );
    }
}

/// A sentence of the text's own decided false of every model (c1840's hook sentence,
/// kk:t340-hook-eq-values) answers `noModel` in both modes, naming its sentence and entry and
/// recording no reading: it rests on none.
#[test]
fn text_answer_s_decided_no_model_records_no_reading() {
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../krs/semantics/kore/native/controls/c1840-hookeqb-t340-bool-eq-false");
    let text = std::fs::read_to_string(directory.join("c1840-hookeqb-t340-bool-eq-false.kore"))
        .expect("c1840's text");
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let answer = document(&text, "C1840-HOOKEQB-T340-BOOL-EQ-FALSE", mode);
        assert_eq!(answer["kind"], "noModel", "{mode:?}: {answer:#}");
        assert_eq!(answer["exit"], 3, "{mode:?}: {answer:#}");
        assert_eq!(
            answer["entries"],
            serde_json::json!(["kk:t340-hook-eq-values"]),
            "{mode:?}: {answer:#}"
        );
        assert_eq!(
            answer["readings"],
            serde_json::json!([]),
            "{mode:?}: {answer:#}"
        );
        let sentences = answer["sentences"].as_array().unwrap();
        assert!(
            !sentences.is_empty()
                && sentences
                    .iter()
                    .all(|sentence| sentence["entry"] == "kk:t340-hook-eq-values"),
            "{mode:?}: {answer:#}"
        );
    }
}

/// whole_text's NJONE-SEVEN-UNFREE text (NJONE-7, KCore's t396 bullet), as the RPC server's pin
/// holds it, its rewrite go => r(`right`): D = z | s(D) | e, e a function generator tied to
/// s(z), so D's generators are not all free, and h, where the rewrite applies it, is not
/// determined.
fn unfree_text(right: &str) -> String {
    format!(
        r#"[]
module NJONE-SEVEN-UNFREE
  sort SortD{{}} []
  sort SortP{{}} []
  symbol Lblz{{}}() : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lbls{{}}(SortD{{}}) : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblh{{}}() : SortD{{}} [function{{}}(), functional{{}}()]
  symbol Lble{{}}() : SortD{{}} [function{{}}(), functional{{}}()]
  symbol Lblgo{{}}() : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblr{{}}(SortD{{}}) : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblh{{}}())) [functional{{}}()]
  axiom{{}} \or{{SortD{{}}}} (Lblz{{}}(), \exists{{SortD{{}}}} (X:SortD{{}}, Lbls{{}}(X:SortD{{}})), Lble{{}}(), \bottom{{SortD{{}}}}()) [constructor{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \top{{R}} ()), \equals{{SortD{{}}, R}} (Lble{{}}(), \and{{SortD{{}}}} (Lbls{{}}(Lblz{{}}()), \top{{SortD{{}}}} ()))) []
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), {right}) []
endmodule []
"#
    )
}

/// a8 RPCSTART ruling 3: `textAnswer`'s document lists, beside its kind, the readings its default
/// answer took as full reading ids: where go => r(h()) applies h, `none`, resting on t396's
/// constructors-unless-equated; where go => r(z()) applies no h, `none`, taking none. A strict
/// request takes no reading: from go => r(h()) it stops open at constructor-attribute-meaning
/// (NJONE-7), listing none.
#[test]
fn the_text_answer_lists_the_readings_its_default_answer_took() {
    let answer_of =
        |right: &str, mode: ReadingMode| document(&unfree_text(right), "NJONE-SEVEN-UNFREE", mode);
    let t396 = k_rust::direct_answer::reading_id(
        "constructor-attribute-meaning",
        "constructors-unless-equated",
    )
    .expect("a registry reading");
    assert_eq!(
        answer_of("Lblr{}(Lblh{}())", ReadingMode::Default),
        serde_json::json!({ "kind": "none", "readings": [t396] })
    );
    assert_eq!(
        answer_of("Lblr{}(Lblz{}())", ReadingMode::Default),
        serde_json::json!({ "kind": "none", "readings": [] })
    );
    let strict = answer_of("Lblr{}(Lblh{}())", ReadingMode::Strict);
    assert_eq!(strict["kind"], "refused", "{strict:#}");
    assert_eq!(strict["readings"], serde_json::json!([]), "{strict:#}");
    let message = strict["message"].as_str().unwrap();
    assert!(
        message.contains("constructor-attribute-meaning"),
        "{message}"
    );
}
