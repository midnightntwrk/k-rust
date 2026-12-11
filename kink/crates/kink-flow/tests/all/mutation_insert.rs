//! Mutations with declared sentence insertions (`[[mutation.insert]]`): the generalised structure
//! check (every baseline sentence untouched, replaced one-for-one or deleted, plus exactly the
//! declared insertions, each new, the program parser unchanged). The identity of mutations without
//! insertions is pinned by `tests/all/mutation_identity.rs`.

use crate::flow_support::{copy_dir, corpus_run, flow};
use kink_corpus::load_source;
use kink_flow::{
    FlowManifest,
    admit::corpus_source,
    memo::mutation_entry,
    mutation::{InvalidReason, MutationList, resolve},
};
use kink_patch::canonical_json;
use std::{fs, path::Path};

/// A scratch copy of the calc fixture with `list` as its mutation list.
fn calc_with(
    name: &str,
    list: &str,
) -> (
    FlowManifest,
    kink_corpus::LoadedSource,
    MutationList,
    std::path::PathBuf,
) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-mutation-insert-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    copy_dir(&flow("calc"), &dir);
    fs::write(dir.join("MUTATIONS.toml"), list).unwrap();
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let loaded = load_source(&corpus_source(&manifest)).unwrap();
    let list = MutationList::read(&dir.join("MUTATIONS.toml")).unwrap();
    (manifest, loaded, list, dir)
}

const ADD_TWICE: &str = r#"
[[mutation]]
id = "add-doubles-left"
misunderstanding = "addition doubles its left operand, through a helper function the specification does not have"

  [[mutation.insert]]
  module = "CALC"
  text = """
  syntax Int ::= twice(Int) [function, symbol(twice)]
  rule twice(I:Int) => I *Int 2
  rule I1:Int + I2:Int => twice(I1) +Int I2 [priority(10)]
"""
"#;

/// A declared insertion resolves to a patch of `InsertSentence`s at the module's end, which
/// leaves every baseline sentence as it is, and its mutant is killed by a program that adds.
#[test]
fn a_declared_insertion_is_accepted_and_killed() {
    let (manifest, loaded, list, dir) = calc_with("accepted", ADD_TWICE);
    let resolved = resolve(&manifest, &loaded, &list.mutations[0]).unwrap();
    let inserts = resolved
        .patch
        .edits()
        .iter()
        .filter(|e| matches!(e, kink_patch::Edit::InsertSentence { .. }))
        .count();
    assert_eq!(inserts, resolved.patch.edits().len(), "{:?}", resolved.patch.edits());
    assert_eq!(inserts, 3, "{:?}", resolved.patch.edits());
    assert!(resolved.rules.is_empty());
    // The memo entry and the list identity name the insertion.
    let entry = canonical_json(&mutation_entry(&list.mutations[0]));
    assert!(entry.contains("twice(I1)"), "{entry}");

    // Under the first-kill search with agreement pruning on, a program that adds kills it.
    let (document, _) = corpus_run(&dir.join("FLOW.toml"), &dir.join("MUTATIONS.toml"));
    let row = &document["mutations"][0];
    assert_eq!(row["id"], "add-doubles-left", "{row:#}");
    assert_eq!(row["status"], "killed", "{row:#}");
}

/// An insertion's digest differs from the same mutation's without it, and from another text.
#[test]
fn an_insertion_enters_the_mutation_identity() {
    let (manifest, loaded, list, _) = calc_with("identity", ADD_TWICE);
    let one = resolve(&manifest, &loaded, &list.mutations[0]).unwrap().digest;
    let other = ADD_TWICE.replace("I *Int 2", "I *Int 3");
    let (manifest, loaded, list2, _) = calc_with("identity-other", &other);
    let two = resolve(&manifest, &loaded, &list2.mutations[0]).unwrap().digest;
    assert_ne!(one, two);
    assert_ne!(list.identity_sha256(), list2.identity_sha256());
}

/// An extra sentence no insertion declares (here an edit that appends a rule after the last
/// rule of the module) is `structure-changed`, even beside a declared insertion.
#[test]
fn an_undeclared_sentence_is_refused() {
    let list = format!(
        "{ADD_TWICE}
  [[mutation.edit]]
  find = \"rule I1:Int - I2:Int => I1 -Int I2\"
  replace = \"rule I1:Int - I2:Int => I1 -Int I2\\n  rule I1:Int - I2:Int => 0 [priority(10)]\"
"
    );
    let (manifest, loaded, list, _) = calc_with("undeclared", &list);
    let error = resolve(&manifest, &loaded, &list.mutations[0]).unwrap_err();
    assert_eq!(error.reason, InvalidReason::StructureChanged, "{error}");
}

/// An insertion that writes a sentence the baseline already has is refused: it adds nothing.
#[test]
fn an_insertion_duplicating_a_sentence_is_refused() {
    let list = r#"
[[mutation]]
id = "dup"
misunderstanding = "a second copy of the unlabelled subtraction rule"

  [[mutation.insert]]
  module = "CALC"
  text = "  rule I1:Int - I2:Int => I1 -Int I2\n"
"#;
    let (manifest, loaded, list, _) = calc_with("duplicate", list);
    let error = resolve(&manifest, &loaded, &list.mutations[0]).unwrap_err();
    assert_eq!(error.reason, InvalidReason::InsertionNotNew, "{error}");
}

/// An insertion in the syntax module (or a module it imports) could change the program parser,
/// and a labelled inserted rule would carry an identity kink-patch protects: both are refused.
#[test]
fn insertions_in_the_syntax_module_and_labelled_insertions_are_refused() {
    let syntax = r#"
[[mutation]]
id = "syn"
misunderstanding = "a new expression form"

  [[mutation.insert]]
  module = "CALC-SYNTAX"
  text = "  syntax Exp ::= \"neg\" Exp [symbol(neg)]\n"
"#;
    let (manifest, loaded, list, _) = calc_with("syntax", syntax);
    let error = resolve(&manifest, &loaded, &list.mutations[0]).unwrap_err();
    assert_eq!(error.reason, InvalidReason::InsertionRefused, "{error}");

    let labelled = ADD_TWICE.replace("rule I1:Int + I2:Int", "rule [twice-add]: I1:Int + I2:Int");
    let (manifest, loaded, list, _) = calc_with("labelled", &labelled);
    let error = resolve(&manifest, &loaded, &list.mutations[0]).unwrap_err();
    assert_eq!(error.reason, InvalidReason::InsertionRefused, "{error}");
}
