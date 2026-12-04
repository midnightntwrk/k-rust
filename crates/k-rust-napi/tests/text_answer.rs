//! The answer behind `textAnswer` (`src/text_answer.rs`), compiled here on its own: the crate's
//! library links against Node's symbols and has no test harness.

#[path = "../src/text_answer.rs"]
mod text_answer;

use k_rust::backend::{Backend, BackendOptions};
use text_answer::{default_answer, document};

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
/// constructors-unless-equated; where go => r(z()) applies no h, `none`, taking none.
#[test]
fn the_text_answer_lists_the_readings_its_default_answer_took() {
    let answer_of = |right: &str| {
        let backend = Backend::new(
            &unfree_text(right),
            "NJONE-SEVEN-UNFREE".to_owned(),
            BackendOptions::DEFAULT,
        )
        .expect("the text loads");
        document(&default_answer(
            backend.text_sentences(None).expect("the text is held"),
        ))
    };
    let t396 = k_rust::direct_answer::reading_id(
        "constructor-attribute-meaning",
        "constructors-unless-equated",
    )
    .expect("a registry reading");
    assert_eq!(
        answer_of("Lblr{}(Lblh{}())"),
        serde_json::json!({ "kind": "none", "readings": [t396] })
    );
    assert_eq!(
        answer_of("Lblr{}(Lblz{}())"),
        serde_json::json!({ "kind": "none", "readings": [] })
    );
}
