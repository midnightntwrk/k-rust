#[path = "../../../testdata/k/support.rs"]
mod support;

use k_rust::definition::{AttributeKey, Attributes, Sentence};
use k_rust::kast::Term;
use kink_patch::{
    Edit, Patch, PatchFailureKind, SemanticInput, SemanticInputError, sha256, structure_sha256,
};
use std::collections::BTreeMap;
use std::sync::Arc;

/// Re-pin R0a (finding E-07; k-rust 67b9f5c54 "write KRUST-PROVENANCE version 8"): the semantic
/// input is KRUST-PROVENANCE version 8 at k-rust 501f18b9 (version 7 at 927b9ce6: an `anchors`
/// table and interned origin-set sources), so its digests moved: counter.k from f997509e...,
/// symmem.k from a554dced.... The structure digests (the KAST definition JSON) moved too, from
/// 4af7e670... and 87957ecd...: measured against 927b9ce6, the two JSON documents are equal except
/// for source positions of the builtin Markdown sentences (locations, sentence offsets, content
/// starts and origin ranges: the extraction's offset map is the identity, k-rust 50c5812cb,
/// bdad0af15, 760930379, finding E-09) and the two default-layout regexes of builtin kast.md
/// (k-rust df11bc569, 4df229f70); the user modules are equal. The compiled KORE is unchanged
/// (`compiled_kore_is_unchanged_by_the_provenance_move`).
///
/// Re-pin R1-PINS (kink27): both digests moved again with k-rust 0da031036, which added two
/// definedness rules to the prelude's domains.md: the semantic input and the KAST definition
/// carry the prelude's sentences and their positions. With domains.md as before 0da031036 (and
/// nothing else reverted) every old digest here comes back, so no other change reaches them; the
/// compiler change 68e362935 cannot, since both are read before compilation.
///
/// Re-pin GAP A0 (k-rust docs/amendments.md): both digests moved again. In the prelude, the two
/// rules of domains.md's `INT-SYMBOLIC-KORE` and the two regex lines of kast.md's
/// `DEFAULT-LAYOUT` end with a `// k-rust: AM-<n>` comment, and kast.md's paragraph before
/// that module moved into amendment AM-9, so the prelude sentences after them start at other
/// offsets and the kast.md ones after the paragraph five lines earlier; no sentence changed. With
/// the two builtin files as before every old digest here comes back, and the compiled KORE below
/// is unchanged.
///
/// Re-pin GAP AM-12 (k-rust docs/amendments.md): both digests moved again. Three definedness
/// rules (of `^Int`, `^%Int` and `log2Int`, marked `// k-rust: AM-12`) follow AM-10's in the
/// prelude's `INT-SYMBOLIC-KORE`: the semantic input and the KAST definition carry the three
/// sentences, and every prelude sentence after them is three lines and their bytes later. No
/// other sentence changed, and the user modules are equal.
///
/// Re-pin GAP W8a (k-rust docs/amendments.md): both digests moved again. The five definedness
/// rules of AM-10 and AM-12 moved, unchanged, out of the prelude's `INT-SYMBOLIC-KORE` into a
/// module `INT-SYMBOLIC-KORE-AMENDMENTS` after domains.md's last line, which `INT-SYMBOLIC-KORE`
/// imports: the KAST definition carries the new module and the import, the five sentences are at
/// their new lines, and every prelude sentence after line 1394 is five lines, and their bytes,
/// earlier. No sentence changed, and the user modules are equal.
///
/// Re-pin LAYOUT-SYMBOL (k-rust 49b42e2ee, "give a #Layout or #LineMarker production no generated
/// symbol"): both digests moved again. The prelude's `DEFAULT-LAYOUT` declares its layout as three
/// productions, which each had the generated label `_DEFAULT-LAYOUT_#Layout` and now have none, and
/// the semantic input and the KAST definition carry the prelude's productions. With
/// `outer/lower.rs` as before 49b42e2ee every old digest here comes back, so no other change
/// reaches them; the compiled KORE below does not move with it.
#[test]
fn literal_digests() {
    for (name, artifact, structure) in [
        (
            "counter.k",
            "8cbc192559f49784ccfad42bbb2cebc731d4dc01c5a9a224a97143781746ebb2",
            "97d95281792b755107209b2308fe7f50a5350a7f9dc5619be10baacf85bd798c",
        ),
        (
            "symmem.k",
            "e5ce535428ccf02bd3c19acb6d9f2f3695b063f31d8ac1921bac276db4619064",
            "71ad24c98cc28e41ab0a6885d00bec053600e4375907aac3c8bbed15052543db",
        ),
    ] {
        let baseline = support::load(name);
        assert_eq!(
            SemanticInput::of(&baseline).unwrap().digest().to_string(),
            artifact,
            "{name}"
        );
        assert_eq!(
            structure_sha256(baseline.definition()).unwrap().to_string(),
            structure,
            "{name}"
        );
    }
}

/// Re-pin R0a (finding E-07): the semantic-input digests moved with the provenance format, but
/// what compilation emits did not. These are the SHA-256 digests of `definition_kore` measured at
/// k-rust 927b9ce6 (stage-1 trial, scratch-E/dump-old); 501f18b9 compiles the same bytes. The
/// definition read back from its semantic input compiles to artifacts equal to the original's
/// (formerly `read_back_compilation_is_equal`, which compiled the same three definitions).
///
/// Re-pin R1-PINS (kink27): the compiled KORE moved with k-rust 0da031036 (two `#Ceil` rules
/// of domains.md's `INT-SYMBOLIC-KORE`) and 68e362935 (each generated sort projection's
/// equation now comes with its exact domain and its conditional inverse, `<id>.selector-domain`
/// and `<id>.selector-inverse`). With domains.md as before 0da031036 and the selector contracts
/// not emitted, every old digest here comes back, so no other change reaches them.
///
/// Re-pin GAP AM-12: the compiled KORE moved with the three `#Ceil` rules AM-12 adds to
/// `INT-SYMBOLIC-KORE` (three more axioms) and the source locations of the prelude sentences after
/// them; the read-back still compiles to equal artifacts.
///
/// Re-pin GAP W8a: the compiled KORE moved with the five `#Ceil` rules of AM-10 and AM-12 moving
/// to a module after domains.md's last line: the same axioms, the five at their new locations and
/// ahead of `INT-SYMBOLIC-KORE`'s own (the imported module's sentences come first), and every
/// prelude sentence after line 1394 at a location five lines earlier; no axiom and no KORE module
/// was added or changed otherwise, and the read-back still compiles to equal artifacts.
///
/// Re-pin T35 (k-rust 3f3f2ac9f, in its form since cb43c1412): the compiled KORE moved because
/// kcompile leaves out the library Set's unconditional idempotency axiom,
/// `\equals(_Set_(K, K), K)`, the erratum kk:t35-set-concat-overlap, through
/// `k_rust_kore::kore::errata::matching`, and each fixture imports the library `SET`. With that
/// filter off (`module_to_kore.rs` `leave_out_errata` keeping every axiom) every old digest here
/// comes back, so no other change reaches them. A cell Set collection keeps its axiom (open,
/// kk:t207-hook-result-sort (5)); no fixture here declares one.
#[test]
fn compiled_kore_is_unchanged_by_the_provenance_move_and_by_a_read_back() {
    for (name, kore) in [
        (
            "counter.k",
            "b3db70210875d38c611299bf39bac7b0baa8b27bd2b682707bfe0573d06ac8b2",
        ),
        (
            "symmem.k",
            "55adbc1d88dea37d6cab578edaec9fef35d083cf9deccebefad86be8e289e9a6",
        ),
        (
            "guardedmem.k",
            "efaeb47edba4692d497a7f549b88d6cff9c034976f418c46976c191240ee8caf",
        ),
    ] {
        let baseline = support::load(name);
        let artifacts = support::compile(baseline.loaded()).expect("compiles");
        assert_eq!(
            kink_patch::sha256(artifacts.definition_kore.as_bytes()).to_string(),
            kore,
            "{name}"
        );
        let (_, read) = SemanticInput::read(SemanticInput::of(&baseline).unwrap().text()).unwrap();
        assert_eq!(
            artifacts,
            support::compile(read.loaded()).unwrap(),
            "{name}"
        );
    }
}

#[test]
fn checks_canonical_form_and_changed_token_identity() {
    let baseline = support::load("counter.k");
    let pretty = k_rust::definition::json::to_provenance_string_pretty(
        baseline.definition(),
        baseline.loaded().source_table(),
    )
    .unwrap();
    assert_eq!(
        SemanticInput::read(&pretty).unwrap_err(),
        SemanticInputError::NonCanonical
    );
    let input = SemanticInput::of(&baseline).unwrap();
    let unknown_node = input
        .text()
        .replacen(r#""node":"KToken""#, r#""node":"KTokn""#, 1);
    assert_ne!(unknown_node, input.text());
    assert!(matches!(
        SemanticInput::read(&unknown_node),
        Err(SemanticInputError::Decode(_) | SemanticInputError::NonCanonical)
    ));
    let changed = input
        .text()
        .replacen(r#""token":"true""#, r#""token":"false""#, 1);
    assert_ne!(changed, input.text());
    let (changed_input, _) = SemanticInput::read(&changed).unwrap();
    assert_ne!(changed_input.digest(), input.digest());
}

#[test]
fn canonical_json_keys_are_sorted() {
    assert_eq!(
        serde_json::to_string(&serde_json::json!({"b":1,"a":2})).unwrap(),
        r#"{"a":2,"b":1}"#
    );
}

/// The main module of fixture `name` of `testdata/k`: its last `module` line's name, as the
/// catalogue sweep reads it.
fn fixture_module(text: &str) -> String {
    text.lines()
        .filter_map(|line| line.trim().strip_prefix("module "))
        .next_back()
        .and_then(|rest| rest.split_whitespace().next())
        .expect("a module")
        .to_owned()
}

/// KAST v4 writes a context alias as `badsentence`, so definitions that differ only in an
/// alias's body, requires or attributes have equal definition JSON; their structure digests
/// differ, and differ from that of the definition without the alias. An alias's attributes
/// count as every other sentence's do, its location included.
#[test]
fn structure_digest_tells_apart_definitions_that_differ_in_a_context_alias() {
    let baseline = support::load("strictness.k");
    let original = baseline.definition();
    let (module, index) = original
        .modules
        .iter()
        .enumerate()
        .find_map(|(m, module)| {
            module
                .local_sentences
                .iter()
                .position(|s| matches!(**s, Sentence::ContextAlias { .. }))
                .map(|i| (m, i))
        })
        .expect("strictness.k has a context alias");
    let Sentence::ContextAlias {
        body,
        requires,
        attributes,
    } = &*original.modules[module].local_sentences[index]
    else {
        unreachable!()
    };
    assert_ne!(body, requires);
    assert!(attributes.location().is_some());
    let with_alias = |edit: &dyn Fn(&mut Term, &mut Term, &mut Attributes)| {
        let mut definition = original.clone();
        let (mut body, mut requires, mut attributes) =
            (body.clone(), requires.clone(), attributes.clone());
        edit(&mut body, &mut requires, &mut attributes);
        definition.modules[module].local_sentences[index] = Arc::new(Sentence::ContextAlias {
            body,
            requires,
            attributes,
        });
        definition
    };
    let variants = [
        ("as written", original.clone()),
        (
            "body",
            with_alias(&|body, requires, _| *body = requires.clone()),
        ),
        (
            "requires",
            with_alias(&|body, requires, _| *requires = body.clone()),
        ),
        (
            "attribute",
            with_alias(&|_, _, attributes| {
                attributes.insert("kink-test", serde_json::Value::String("x".into()));
            }),
        ),
        (
            "location",
            with_alias(&|_, _, attributes| {
                attributes.remove(AttributeKey::Location.as_str());
            }),
        ),
    ];
    let text = k_rust::definition::json::to_string(original).unwrap();
    assert!(
        text.contains(&format!("\"{}\"", AttributeKey::Location.as_str())),
        "the definition JSON holds the other sentences' locations"
    );
    let mut digests = BTreeMap::new();
    for (what, definition) in &variants {
        assert_eq!(
            k_rust::definition::json::to_string(definition).unwrap(),
            text,
            "{what}: KAST v4 does not write the alias"
        );
        let digest = structure_sha256(definition).unwrap();
        if let Some(other) = digests.insert(digest, *what) {
            panic!("{what} and {other} share a structure digest");
        }
    }
    let mut removed = original.clone();
    removed.modules[module].local_sentences.remove(index);
    assert!(!digests.contains_key(&structure_sha256(&removed).unwrap()));
    assert_eq!(
        structure_sha256(support::load("strictness.k").definition()).unwrap(),
        structure_sha256(original).unwrap(),
        "the digest is a function of the definition"
    );
}

/// A patch that addresses a context alias is refused when it is pinned, as that one candidate's
/// failure (the alias has no fingerprint), so it never reaches the patch codec, which has no
/// encoding of an alias sentence.
#[test]
fn a_patch_addressing_a_context_alias_is_refused_at_pinning() {
    let baseline = support::load("strictness.k");
    let (at, _) = baseline
        .authored_sentences()
        .find(|(_, sentence)| matches!(sentence, Sentence::ContextAlias { .. }))
        .expect("strictness.k has a context alias");
    let failure = Patch::new(vec![Edit::DeleteSentence { at }])
        .unwrap()
        .pinned(&baseline)
        .unwrap_err();
    assert_eq!(failure.kind(), PatchFailureKind::LocallyIllFormed);
    assert!(
        failure.to_string().contains("no v1 fingerprint"),
        "{failure}"
    );
}

mod kink_tier {
    use super::*;

    /// The structure digest of a definition without a context alias is the SHA-256 of its KAST v4
    /// definition JSON, as it was before aliases were digested: over every fixture of `testdata/k`
    /// but strictness.k, the one with an alias, so no recorded digest of an alias-free definition
    /// moves (`literal_digests` pins two of them).
    #[test]
    #[ignore = "kink"]
    fn structure_digest_of_an_alias_free_definition_is_the_sha256_of_its_kast_json() {
        let mut names: Vec<_> = std::fs::read_dir(support::DIR)
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .filter(|name| name.ends_with(".k"))
            .collect();
        names.sort();
        let mut with_alias = Vec::new();
        for name in &names {
            let path = std::path::Path::new(support::DIR).join(name);
            let module = fixture_module(&std::fs::read_to_string(&path).unwrap());
            let baseline = support::load_path(&path, &module);
            let definition = baseline.definition();
            let text = k_rust::definition::json::to_string(definition).unwrap();
            let digest = structure_sha256(definition).unwrap();
            if definition
                .modules
                .iter()
                .flat_map(|module| &module.local_sentences)
                .any(|sentence| matches!(**sentence, Sentence::ContextAlias { .. }))
            {
                with_alias.push(name.as_str());
                assert_ne!(digest, sha256(text.as_bytes()), "{name}");
            } else {
                assert_eq!(digest, sha256(text.as_bytes()), "{name}");
            }
        }
        assert!(names.len() > 1);
        assert_eq!(with_alias, ["strictness.k"]);
    }
}
