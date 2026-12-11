//! The mutation list and its resolution into one pinned patch (flow F-04 deliverables 1-4).

use k_rust::definition::{AttributeKey, Sentence};
use kink_corpus::{LoadedSource, load_source, resolver::load_source_with_overlay};
use kink_flow::{
    FlowManifest,
    admit::corpus_source,
    mutation::{
        EditAction, EditSpec, EditedKind, Expect, Expected, InvalidMutation, InvalidReason,
        LabelMatch, MUTATION_OPERATOR, Mutation, MutationList, ResolvedMutation, label_match,
        location_span, resolve, sentence_span,
    },
};
use kink_native::{NativeValidator, ValidatedDefinition};
use kink_patch::{
    COMPILED_KORE_DOMAIN, Edit, POSITION_KEYS, SentenceFingerprint, SentenceOrigin, SentenceRef,
    apply, canonical_json, payload_digest,
};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

fn flow(name: &str) -> PathBuf {
    kink_patch::repo::kink_root()
        .join("testdata/flow")
        .join(name)
}

/// A fresh directory for one test, under the target's temporary directory.
fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-mutation-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

/// A specification loaded as kink-flow loads it (no compile).
struct Spec {
    manifest: FlowManifest,
    loaded: LoadedSource,
}

impl Spec {
    fn at(manifest: &Path) -> Self {
        let manifest = FlowManifest::read(manifest).unwrap();
        let loaded = load_source(&corpus_source(&manifest)).unwrap();
        Self { manifest, loaded }
    }

    fn fixture(name: &str) -> Self {
        Self::at(&flow(name).join("FLOW.toml"))
    }

    fn resolve(&self, mutation: &Mutation) -> Result<ResolvedMutation, InvalidMutation> {
        resolve(&self.manifest, &self.loaded, mutation)
    }

    /// Resolve the one mutation of `edits` (the `[[mutation.edit]]` tables of a mutation
    /// with id `m`).
    fn resolve_edits(&self, edits: &str) -> Result<ResolvedMutation, InvalidMutation> {
        let list = MutationList::decode(&format!(
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n{edits}"
        ))
        .unwrap();
        self.resolve(&list.mutations[0])
    }

    fn sentence(&self, at: &SentenceRef) -> &Sentence {
        self.loaded.baseline.sentence(at).unwrap()
    }
}

fn fixture_list(name: &str) -> MutationList {
    MutationList::read(&flow(name).join("MUTATIONS.toml")).unwrap()
}

fn at(module: &str, index: u32) -> SentenceRef {
    SentenceRef::new(module, index)
}

/// The kind and address of every edit of a patch.
fn shape(resolved: &ResolvedMutation) -> Vec<(&'static str, SentenceRef)> {
    resolved
        .patch
        .edits()
        .iter()
        .map(|edit| match edit {
            Edit::ReplaceSentence { at, .. } => ("replace", at.clone()),
            Edit::DeleteSentence { at } => ("delete", at.clone()),
            other => panic!("unexpected edit {other:?}"),
        })
        .collect()
}

#[track_caller]
fn expect_invalid(
    result: Result<ResolvedMutation, InvalidMutation>,
    edit: Option<usize>,
    reason: InvalidReason,
) -> InvalidMutation {
    match result {
        Ok(resolved) => panic!("expected {reason:?}, got a patch {:?}", shape(&resolved)),
        Err(invalid) => {
            assert_eq!((invalid.edit, invalid.reason), (edit, reason), "{invalid}");
            invalid
        }
    }
}

// ---------------------------------------------------------------------------------------
// Deliverable 1: decoding.

#[test]
fn decoding_rejects_unknown_keys_and_malformed_edits() {
    let edit = "[[mutation.edit]]\nrule = \"add\"\nfind = \"a\"\nreplace = \"b\"\n";
    let cases: Vec<(String, &str, &str)> = vec![
        ("colour = 1\n".into(), "colour", "unknown key"),
        (
            format!("[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\nwhy = \"x\"\n{edit}"),
            "mutation \"m\".why",
            "unknown key",
        ),
        (
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n[[mutation.edit]]\nrule = \"add\"\nfind = \"a\"\nreplace = \"b\"\nlabel = \"x\"\n"
                .into(),
            "mutation \"m\".edit[0].label",
            "unknown key",
        ),
        (
            format!("[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n{edit}[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n{edit}"),
            "mutation \"m\"",
            "duplicate mutation id",
        ),
        (
            format!("[[mutation]]\nid = \"\"\nmisunderstanding = \"a test mutation\"\n{edit}"),
            "mutation[0].id",
            "must not be empty",
        ),
        (
            format!("[[mutation]]\nnote = \"x\"\n{edit}"),
            "mutation[0].id",
            "missing required key",
        ),
        (
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n".into(),
            "mutation \"m\"",
            "needs at least one [[mutation.edit]]",
        ),
        (
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\nedit = []\n".into(),
            "mutation \"m\"",
            "needs at least one [[mutation.edit]]",
        ),
        (
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n[[mutation.edit]]\nrule = \"add\"\nfind = \"\"\nreplace = \"b\"\n"
                .into(),
            "mutation \"m\".edit[0].find",
            "must not be empty",
        ),
        (
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n[[mutation.edit]]\nrule = \"add\"\nfind = \"a\"\n".into(),
            "mutation \"m\".edit[0].replace",
            "find needs replace",
        ),
        (
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n[[mutation.edit]]\nrule = \"add\"\nreplace = \"a\"\n"
                .into(),
            "mutation \"m\".edit[0].find",
            "replace needs find",
        ),
        (
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n[[mutation.edit]]\nrule = \"add\"\n".into(),
            "mutation \"m\".edit[0]",
            "give find and replace, or delete = true",
        ),
        (
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n[[mutation.edit]]\nrule = \"add\"\ndelete = false\n".into(),
            "mutation \"m\".edit[0].delete",
            "must be true",
        ),
        (
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n[[mutation.edit]]\nrule = \"add\"\ndelete = true\nfind = \"a\"\nreplace = \"b\"\n"
                .into(),
            "mutation \"m\".edit[0]",
            "not both",
        ),
        (
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n[[mutation.edit]]\nfile = \"calc.k\"\ndelete = true\n"
                .into(),
            "mutation \"m\".edit[0]",
            "needs rule, production or line",
        ),
        (
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n[[mutation.edit]]\nline = 0\nfind = \"a\"\nreplace = \"b\"\n"
                .into(),
            "mutation \"m\".edit[0].line",
            "must be positive",
        ),
        (
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n[[mutation.edit]]\nline = \"3\"\nfind = \"a\"\nreplace = \"b\"\n"
                .into(),
            "mutation \"m\".edit[0].line",
            "expected an integer",
        ),
        (
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n[[mutation.edit]]\nrule = \"\"\nfind = \"a\"\nreplace = \"b\"\n"
                .into(),
            "mutation \"m\".edit[0].rule",
            "must not be empty",
        ),
        (
            format!("[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\nexpect = \"maybe\"\n{edit}"),
            "mutation \"m\".expect",
            "expected \"survive\" or \"kill\"",
        ),
        (
            format!("[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\nexpect = 1\n{edit}"),
            "mutation \"m\".expect",
            "expected \"survive\" or \"kill\"",
        ),
        (
            format!("[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\nexpect = {{}}\n{edit}"),
            "mutation \"m\".expect",
            "names no projection",
        ),
        (
            format!("[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\nexpect = {{ p = \"maybe\" }}\n{edit}"),
            "mutation \"m\".expect.p",
            "expected \"survive\" or \"kill\"",
        ),
        (
            format!("expect = \"survive\"\n[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n{edit}"),
            "expect",
            "unknown key",
        ),
        ("mutation = 3\n".into(), "mutation", "expected [[mutation]] tables"),
        ("[[mutation]\n".into(), "", "invalid TOML"),
    ];
    for (text, key, message) in cases {
        let error = MutationList::decode(&text).expect_err(&text);
        assert_eq!(error.key, key, "{text}");
        assert!(
            error.message.contains(message),
            "{text}: {} does not say {message:?}",
            error.message
        );
    }
}

#[test]
fn decoding_reads_every_field() {
    let list = fixture_list("calc");
    assert_eq!(
        list.mutations
            .iter()
            .map(|m| m.id.as_str())
            .collect::<Vec<_>>(),
        [
            "add-becomes-sub",
            "sub-off-by-one",
            "mul-becomes-add",
            "no-mul",
            "add-swaps-operands"
        ]
    );
    let swaps = &list.mutations[4];
    assert_eq!(
        swaps.misunderstanding,
        "two edits in one rule: I1 +Int I2 becomes I2 +Int I1"
    );
    assert_eq!(
        swaps.edits,
        [
            EditSpec {
                file: None,
                rule: Some("add".into()),
                production: None,
                line: None,
                action: EditAction::Replace {
                    find: "=> I1".into(),
                    replace: "=> I2".into()
                },
            },
            EditSpec {
                file: Some("calc.k".into()),
                rule: None,
                production: None,
                line: Some(21),
                action: EditAction::Replace {
                    find: "+Int I2".into(),
                    replace: "+Int I1".into()
                },
            },
        ]
    );
    assert_eq!(list.mutations[3].edits[0].action, EditAction::Delete);
    assert_eq!(MutationList::decode("").unwrap(), MutationList::default());
    // An empty replacement is a valid edit (it removes the found text).
    let list = MutationList::decode(
        "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\n[[mutation.edit]]\nline = 3\nfind = \"a\"\nreplace = \"\"\n",
    )
    .unwrap();
    assert_eq!(
        list.mutations[0].edits[0].action,
        EditAction::Replace {
            find: "a".into(),
            replace: String::new()
        }
    );
}

// ---------------------------------------------------------------------------------------
// Deliverable 2: resolution of valid mutations.

fn fixture_mutation(spec: &Spec, list: &MutationList, id: &str) -> ResolvedMutation {
    let mutation = list.mutations.iter().find(|m| m.id == id).unwrap();
    spec.resolve(mutation)
        .unwrap_or_else(|e| panic!("{id}: {e}"))
}

#[test]
fn a_labelled_rule_edit_replaces_exactly_that_rule() {
    let spec = Spec::fixture("calc");
    let resolved = fixture_mutation(&spec, &fixture_list("calc"), "add-becomes-sub");
    assert_eq!(resolved.id, "add-becomes-sub");
    assert_eq!(shape(&resolved), [("replace", at("CALC", 1))]);
    let rule = &resolved.rules[0];
    assert_eq!(
        (
            rule.at.clone(),
            rule.edits.clone(),
            rule.file.as_str(),
            rule.label.as_deref(),
            rule.start_line,
            rule.end_line
        ),
        (at("CALC", 1), vec![0], "calc.k", Some("CALC.add"), 21, 21)
    );
    assert_eq!(rule.before, "rule [add]: I1:Int + I2:Int => I1 +Int I2");
    assert_eq!(
        rule.after.as_deref(),
        Some("rule [add]: I1:Int + I2:Int => I1 -Int I2")
    );
    assert_eq!(resolved.digest, resolved.patch.digest().unwrap());
    assert!(resolved.patch.is_pinned());
    assert_eq!(
        resolved.patch.pins().keys().cloned().collect::<Vec<_>>(),
        [at("CALC", 1)]
    );
    assert_eq!(
        resolved.patch.pins()[&at("CALC", 1)],
        SentenceFingerprint::of(spec.sentence(&at("CALC", 1))).unwrap()
    );
    assert_eq!(
        resolved.edited_sources.keys().collect::<Vec<_>>(),
        ["calc.k"]
    );
}

#[test]
fn an_unlabelled_rule_is_addressed_by_line() {
    let spec = Spec::fixture("calc");
    let resolved = fixture_mutation(&spec, &fixture_list("calc"), "sub-off-by-one");
    assert_eq!(shape(&resolved), [("replace", at("CALC", 3))]);
    let rule = &resolved.rules[0];
    assert_eq!(rule.label, None);
    assert_eq!(rule.before, "rule I1:Int - I2:Int => I1 -Int I2");
    assert_eq!(
        rule.after.as_deref(),
        Some("rule I1:Int - I2:Int => I1 -Int I2 -Int 1")
    );
}

#[test]
fn a_unique_find_addresses_its_rule_without_rule_or_line() {
    let spec = Spec::fixture("calc");
    let resolved = fixture_mutation(&spec, &fixture_list("calc"), "mul-becomes-add");
    assert_eq!(shape(&resolved), [("replace", at("CALC", 2))]);
    assert_eq!(resolved.rules[0].label.as_deref(), Some("CALC.mul"));
}

#[test]
fn a_delete_removes_the_rule() {
    let spec = Spec::fixture("calc");
    let resolved = fixture_mutation(&spec, &fixture_list("calc"), "no-mul");
    assert_eq!(shape(&resolved), [("delete", at("CALC", 2))]);
    assert_eq!(resolved.rules[0].after, None);
    assert_eq!(
        resolved.rules[0].before,
        "rule [mul]: I1:Int * I2:Int => I1 *Int I2"
    );
    // The rule's text is removed and its line stays, so no other sentence moves.
    let text = fs::read_to_string(flow("calc").join("calc.k")).unwrap();
    assert_eq!(
        resolved.edited_sources["calc.k"],
        text.replace("rule [mul]: I1:Int * I2:Int => I1 *Int I2", "")
    );
    let register = Spec::fixture("register");
    let resolved = fixture_mutation(&register, &fixture_list("register"), "no-seq");
    assert_eq!(shape(&resolved), [("delete", at("REGISTER", 1))]);
}

#[test]
fn two_edits_in_one_rule_are_one_replace_sentence() {
    let spec = Spec::fixture("calc");
    let resolved = fixture_mutation(&spec, &fixture_list("calc"), "add-swaps-operands");
    assert_eq!(shape(&resolved), [("replace", at("CALC", 1))]);
    assert_eq!(resolved.rules[0].edits, [0, 1]);
    assert_eq!(
        resolved.rules[0].after.as_deref(),
        Some("rule [add]: I1:Int + I2:Int => I2 +Int I1")
    );
}

#[test]
fn a_correlated_mutation_is_one_patch_applied_all_or_none() {
    let spec = Spec::fixture("register");
    let list = fixture_list("register");
    let both = fixture_mutation(&spec, &list, "put-and-get-offset");
    assert_eq!(
        shape(&both),
        [
            ("replace", at("REGISTER", 2)),
            ("replace", at("REGISTER", 3))
        ]
    );
    assert_eq!(
        both.rules
            .iter()
            .map(|r| (r.label.as_deref(), r.after.as_deref()))
            .collect::<Vec<_>>(),
        [
            (
                Some("REGISTER.put"),
                Some("rule [put]: <k> put(I:Int) => .K ... </k> <reg> _ => I +Int 1 </reg>")
            ),
            (
                Some("REGISTER.get"),
                Some("rule [get]: <k> get => I -Int 1 ... </k> <reg> I </reg>")
            ),
        ]
    );
    // The two edits are one candidate of one generation: its patch is the whole mutation.
    let generation = both.generation(&spec.loaded.baseline).unwrap();
    assert_eq!(generation.candidates().len(), 1);
    assert_eq!(generation.candidates()[0].operator, MUTATION_OPERATOR);
    assert_eq!(generation.candidates()[0].patch, both.patch);
    assert!(generation.derived_from(&spec.loaded.baseline));
    assert!(!generation.scored());
    // Each single edit is its own, different patch.
    let put = fixture_mutation(&spec, &list, "put-offset");
    let get = fixture_mutation(&spec, &list, "get-offset");
    assert_eq!(shape(&put), [("replace", at("REGISTER", 2))]);
    assert_eq!(shape(&get), [("replace", at("REGISTER", 3))]);
    assert_eq!(
        BTreeSet::from([both.digest, put.digest, get.digest]).len(),
        3
    );

    // A second edit that fails makes the whole mutation invalid: no patch at all.
    let put_edit = "[[mutation.edit]]\nrule = \"put\"\nfind = \"_ => I </reg>\"\nreplace = \"_ => I +Int 1 </reg>\"\n";
    expect_invalid(
        spec.resolve_edits(&format!(
            "{put_edit}[[mutation.edit]]\nrule = \"get\"\nfind = \"get => J\"\nreplace = \"get => J\"\n"
        )),
        Some(1),
        InvalidReason::FindNotFound,
    );
    expect_invalid(
        spec.resolve_edits(&format!(
            "{put_edit}[[mutation.edit]]\nrule = \"get\"\nfind = \"get => I ...\"\nreplace = \"get => I +Int ...\"\n"
        )),
        None,
        InvalidReason::EditedLoadFailed,
    );
    expect_invalid(
        spec.resolve_edits(&format!(
            "{put_edit}[[mutation.edit]]\nrule = \"get\"\nfind = \"get => I ...\"\nreplace = \"get  =>  I ...\"\n"
        )),
        Some(1),
        InvalidReason::NoChange,
    );
    expect_invalid(
        spec.resolve_edits(&format!(
            "{put_edit}[[mutation.edit]]\nrule = \"get\"\nfind = \"[get]\"\nreplace = \"[read]\"\n"
        )),
        Some(1),
        InvalidReason::LabelChanged,
    );
}

/// `expect` is optional, `survive` or `kill`, per mutation, or a table of them per projection
/// name; a list has no file-level default.
#[test]
fn decoding_reads_each_mutations_expectation() {
    let edit = "[[mutation.edit]]\nrule = \"add\"\nfind = \"a\"\nreplace = \"b\"\n";
    let list = MutationList::decode(&format!(
        "[[mutation]]\nid = \"control\"\nmisunderstanding = \"a test mutation\"\nexpect = \"survive\"\n{edit}\
         [[mutation]]\nid = \"caught\"\nmisunderstanding = \"a test mutation\"\nexpect = \"kill\"\n{edit}\
         [[mutation]]\nid = \"open\"\nmisunderstanding = \"a test mutation\"\n{edit}\
         [[mutation]]\nid = \"split\"\nmisunderstanding = \"a test mutation\"\n\
         expect = {{ writes = \"survive\", full = \"kill\" }}\n{edit}"
    ))
    .unwrap();
    assert_eq!(
        list.mutations
            .iter()
            .map(|m| (m.id.as_str(), m.expect.clone()))
            .collect::<Vec<_>>(),
        [
            ("control", Some(Expected::Row(Expect::Survive))),
            ("caught", Some(Expected::Row(Expect::Kill))),
            ("open", None),
            (
                "split",
                Some(Expected::Projections(vec![
                    ("full".to_owned(), Expect::Kill),
                    ("writes".to_owned(), Expect::Survive),
                ]))
            ),
        ]
    );
    assert_eq!(
        list.mutations[3].expect.as_ref().unwrap().value(),
        json!({"full": "kill", "writes": "survive"})
    );
}

/// A mutation's expectation is a claim about its verdict, not an input of its resolution: the
/// same edits with and without `expect` resolve to one patch and one digest.
#[test]
fn an_expectation_moves_no_patch_digest() {
    let spec = Spec::fixture("calc");
    let edits =
        "[[mutation.edit]]\nrule = \"add\"\nfind = \"I1 +Int I2\"\nreplace = \"I1 -Int I2\"\n";
    let plain = spec.resolve_edits(edits).unwrap();
    for expect in ["survive", "kill"] {
        let list = MutationList::decode(&format!(
            "[[mutation]]\nid = \"m\"\nmisunderstanding = \"a test mutation\"\nexpect = \"{expect}\"\n{edits}"
        ))
        .unwrap();
        let resolved = spec.resolve(&list.mutations[0]).unwrap();
        assert_eq!(resolved.patch, plain.patch, "{expect}");
        assert_eq!(resolved.digest, plain.digest, "{expect}");
    }
}

#[test]
fn differently_formatted_finds_of_the_same_rule_give_one_patch_digest() {
    let spec = Spec::fixture("calc");
    let reference = fixture_mutation(&spec, &fixture_list("calc"), "add-becomes-sub");
    for edits in [
        "[[mutation.edit]]\nrule = \"add\"\nfind = \"+Int I2\"\nreplace = \"-Int I2\"\n",
        "[[mutation.edit]]\nline = 21\nfind = \"I1 +Int I2\"\nreplace = \"I1  -Int\\n    I2\"\n",
        "[[mutation.edit]]\nrule = \"CALC.add\"\nfind = \"=> I1 +Int I2\"\nreplace = \"=>   I1 -Int I2   \"\n",
        "[[mutation.edit]]\nfind = \"I1 +Int I2\"\nreplace = \"(I1 -Int I2)\"\n",
    ] {
        let resolved = spec
            .resolve_edits(edits)
            .unwrap_or_else(|e| panic!("{edits}: {e}"));
        assert_eq!(resolved.patch, reference.patch, "{edits}");
        assert_eq!(resolved.digest, reference.digest, "{edits}");
    }
    let other = fixture_mutation(&spec, &fixture_list("calc"), "mul-becomes-add");
    assert_ne!(other.digest, reference.digest);
}

/// Every mutation of the calc and register fixture lists, resolved, with its spec.
fn fixture_mutations() -> Vec<(Spec, Vec<ResolvedMutation>)> {
    ["calc", "register"]
        .into_iter()
        .map(|name| {
            let spec = Spec::fixture(name);
            let resolved = fixture_list(name)
                .mutations
                .iter()
                .map(|m| spec.resolve(m).unwrap_or_else(|e| panic!("{}: {e}", m.id)))
                .collect();
            (spec, resolved)
        })
        .collect()
}

/// Every `"Location(a,b,c,d)"` attribute value of a KORE text, as `"Location()"`.
fn without_locations(text: &str) -> String {
    let mut normalised = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(start) = rest.find("\"Location(") {
        normalised.push_str(&rest[..start]);
        normalised.push_str("\"Location()\"");
        let value = &rest[start + "\"Location(".len()..];
        rest = &value[value.find(")\"").expect("a Location value ends") + 2..];
    }
    normalised.push_str(rest);
    normalised
}

/// The `"Location(...)"` attribute values of a KORE text, in order.
fn locations(text: &str) -> Vec<&str> {
    text.match_indices("\"Location(")
        .map(|(start, _)| {
            let value = &text[start..];
            &value[..value.find(")\"").expect("a Location value ends") + 2]
        })
        .collect()
}

/// The compiled KORE identity of `ValidatedDefinition::kore_sha256`, computed after applying
/// `normalise` to the three KORE texts (the rewrite order is taken as it is).
fn kore_digest(compiled: &ValidatedDefinition, normalise: fn(&str) -> String) -> String {
    let artifacts = compiled.artifacts();
    let value = json!({
        "definition": normalise(&artifacts.definition_kore),
        "macros": normalise(&artifacts.macros_kore),
        "rewrite_order": artifacts.execution_rewrite_order,
        "syntax": normalise(&artifacts.syntax_definition_kore),
    });
    payload_digest(COMPILED_KORE_DOMAIN, canonical_json(&value).as_bytes()).to_string()
}

// ---------------------------------------------------------------------------------------
// Deliverable 2: invalid mutations.

/// Every reason of [`InvalidReason`] a test below produces; `PatchRejected` and
/// `NoUsableSpan` are defensive (the earlier checks and the k-rust loader make them
/// unreachable on authored rules) and are listed separately.
const DEFENSIVE: [InvalidReason; 2] = [InvalidReason::PatchRejected, InvalidReason::NoUsableSpan];

/// Reasons only the host produces (re-pin L1-3-tail): `host-stack-refused`, when the system
/// refuses the stack a deep patch's encoding needs (recorded with the release binary under
/// `ulimit -v` in the L1-3-tail handoff). Their rows have status `error`.
const HOST: [InvalidReason; 1] = [InvalidReason::HostStackRefused];
/// PJ-34: the refusal of a grammar mutation (status `error`) by a command that does not parse the
/// cases again (a `fuzz` kill job), produced by the fuzz tests.
const NOT_RUN: [InvalidReason; 1] = [InvalidReason::GrammarNotRun];

#[test]
fn every_invalid_mutation_reason_on_calc() {
    use InvalidReason::*;
    let spec = Spec::fixture("calc");
    let add = "rule = \"add\"\n";
    let cases: Vec<(String, Option<usize>, InvalidReason)> = vec![
        (
            "[[mutation.edit]]\nrule = \"div\"\nfind = \"a\"\nreplace = \"b\"\n".into(),
            Some(0),
            UnknownLabel,
        ),
        (
            "[[mutation.edit]]\nline = 14\nfind = \"a\"\nreplace = \"b\"\n".into(),
            Some(0),
            LineOutsideRules,
        ),
        (
            "[[mutation.edit]]\nline = 2000\ndelete = true\n".into(),
            Some(0),
            LineOutsideRules,
        ),
        (
            "[[mutation.edit]]\nfind = \"$PGM\"\nreplace = \"$X\"\n".into(),
            Some(0),
            NonRuleSentence,
        ),
        (
            "[[mutation.edit]]\nline = 18\ndelete = true\n".into(),
            Some(0),
            NonRuleSentence,
        ),
        (
            format!("[[mutation.edit]]\n{add}line = 22\nfind = \"I1\"\nreplace = \"I2\"\n"),
            Some(0),
            AddressMismatch,
        ),
        (
            format!("[[mutation.edit]]\n{add}find = \"/Int\"\nreplace = \"*Int\"\n"),
            Some(0),
            FindNotFound,
        ),
        (
            "[[mutation.edit]]\nfind = \"I1 /Int I2\"\nreplace = \"I1\"\n".into(),
            Some(0),
            FindNotFound,
        ),
        (
            format!("[[mutation.edit]]\n{add}find = \"I1\"\nreplace = \"I2\"\n"),
            Some(0),
            FindAmbiguous,
        ),
        (
            "[[mutation.edit]]\nfind = \"Int\"\nreplace = \"Bool\"\n".into(),
            Some(0),
            FindAmbiguous,
        ),
        (
            format!("[[mutation.edit]]\n{add}find = \"I1 *Int I2\"\nreplace = \"I1\"\n"),
            Some(0),
            EditOutsideRule,
        ),
        (
            "[[mutation.edit]]\nfind = \"tiny expression language\"\nreplace = \"x\"\n".into(),
            Some(0),
            EditOutsideRule,
        ),
        (
            format!(
                "[[mutation.edit]]\n{add}find = \"I1 +Int\"\nreplace = \"I2 +Int\"\n\
                 [[mutation.edit]]\n{add}find = \"+Int I2\"\nreplace = \"-Int I2\"\n"
            ),
            Some(1),
            OverlappingEdits,
        ),
        (
            "[[mutation.edit]]\nrule = \"mul\"\nfind = \"*Int\"\nreplace = \"+Int\"\n\
             [[mutation.edit]]\nrule = \"mul\"\ndelete = true\n"
                .into(),
            Some(1),
            OverlappingEdits,
        ),
        (
            format!("[[mutation.edit]]\n{add}find = \"I1 +Int I2\"\nreplace = \"I1 +Int\"\n"),
            Some(0),
            EditedLoadFailed,
        ),
        (
            // Ill-sorted: the edited rule does not parse (k-rust parses rules with sorts).
            format!("[[mutation.edit]]\n{add}find = \"I1 +Int I2\"\nreplace = \"I1 +Int true\"\n"),
            Some(0),
            EditedLoadFailed,
        ),
        (
            // The replacement parses as two sentences.
            format!(
                "[[mutation.edit]]\n{add}find = \"I1 +Int I2\"\n\
                 replace = \"I1 +Int I2\\n  rule [add2]: 0 + 0 => 0\"\n"
            ),
            Some(0),
            StructureChanged,
        ),
        (
            // The replacement removes the rule (a delete must say delete = true).
            format!(
                "[[mutation.edit]]\n{add}find = \"rule [add]: I1:Int + I2:Int => I1 +Int I2\"\n\
                 replace = \"\"\n"
            ),
            Some(0),
            StructureChanged,
        ),
        (
            // The rule becomes a production in its place: same count, another kind.
            format!(
                "[[mutation.edit]]\n{add}find = \"rule [add]: I1:Int + I2:Int => I1 +Int I2\"\n\
                 replace = \"syntax Exp ::= \\\"zz\\\"\"\n"
            ),
            Some(0),
            StructureChanged,
        ),
        (
            format!("[[mutation.edit]]\n{add}find = \"[add]\"\nreplace = \"[plus]\"\n"),
            Some(0),
            LabelChanged,
        ),
        (
            format!("[[mutation.edit]]\n{add}find = \"[add]: \"\nreplace = \"\"\n"),
            Some(0),
            LabelChanged,
        ),
        (
            format!("[[mutation.edit]]\n{add}find = \"I1 +Int I2\"\nreplace = \"I1  +Int  I2\"\n"),
            Some(0),
            NoChange,
        ),
        (
            format!("[[mutation.edit]]\n{add}find = \"I1 +Int I2\"\nreplace = \"I1 +Int I2\"\n"),
            Some(0),
            NoChange,
        ),
        (
            "[[mutation.edit]]\nfile = \"nope.k\"\nline = 21\ndelete = true\n".into(),
            Some(0),
            UnknownFile,
        ),
        (
            "[[mutation.edit]]\nfile = \"../calc/calc.k\"\nline = 21\ndelete = true\n".into(),
            Some(0),
            UnknownFile,
        ),
    ];
    for (edits, edit, reason) in cases {
        let invalid = expect_invalid(spec.resolve_edits(&edits), edit, reason);
        assert!(!invalid.detail.is_empty(), "{edits}");
    }
    // The display names the edit and the reason.
    let invalid = spec
        .resolve_edits("[[mutation.edit]]\nrule = \"div\"\nfind = \"a\"\nreplace = \"b\"\n")
        .unwrap_err();
    assert_eq!(
        invalid.to_string(),
        "edit[0]: unknown-label: no rule is labelled \"div\", and no label ends with it as a \
         whole component; no label is \"div\" up to case and `_`, contains it, shares a word with \
         it or is within 1 edit of it"
    );
    // A near label is one a misspelling or a rename leaves close: `mull` is one edit from `mul`.
    let invalid = spec
        .resolve_edits("[[mutation.edit]]\nrule = \"mull\"\nfind = \"a\"\nreplace = \"b\"\n")
        .unwrap_err();
    assert!(
        invalid.detail.ends_with("; near labels: CALC.mul"),
        "{}",
        invalid.detail
    );
    // A file named another way that normalises to the source is the source.
    let ok = spec
        .resolve_edits(
            "[[mutation.edit]]\nfile = \"./sub/../calc.k\"\nline = 21\nfind = \"+Int\"\nreplace = \"-Int\"\n",
        )
        .unwrap();
    assert_eq!(shape(&ok), [("replace", at("CALC", 1))]);
}

const LIB_K: &str = r#"module LIB-SYNTAX
  imports INT-SYNTAX
  syntax Exp ::= Int | "a" | "b" | "c" | "d"
endmodule

module LIB
  imports LIB-SYNTAX
  rule [r]: a => 1
endmodule
"#;

const MAIN_K: &str = r#"requires "lib.k"

module MAIN
  imports LIB
  imports INT
  configuration <k> $PGM:Exp </k>

  rule [r]: b => 2
  rule [c]: c => 3  rule [d]: d => 4
endmodule
"#;

const MULTI_FLOW: &str = r#"[spec]
entry = "main.k"
main_module = "MAIN"
syntax_module = "LIB-SYNTAX"
"#;

/// A two-file specification: a label used in two modules and two rules on one line.
fn multi(test: &str) -> Spec {
    let dir = scratch(test);
    write(&dir.join("lib.k"), LIB_K);
    write(&dir.join("main.k"), MAIN_K);
    write(&dir.join("FLOW.toml"), MULTI_FLOW);
    Spec::at(&dir.join("FLOW.toml"))
}

#[test]
fn invalid_mutation_reasons_on_a_two_file_spec() {
    use InvalidReason::*;
    let spec = multi("two-files");
    assert_eq!(
        spec.loaded
            .files
            .iter()
            .map(|f| f.name.as_str())
            .collect::<Vec<_>>(),
        ["lib.k", "main.k"]
    );
    let cases: Vec<(&str, Option<usize>, InvalidReason)> = vec![
        (
            "[[mutation.edit]]\nrule = \"r\"\nfind = \"=>\"\nreplace = \"=>\"\n",
            Some(0),
            AmbiguousLabel,
        ),
        (
            "[[mutation.edit]]\nline = 8\nfind = \"2\"\nreplace = \"3\"\n",
            Some(0),
            FileRequired,
        ),
        (
            "[[mutation.edit]]\nfind = \"=> 2\"\nreplace = \"=> 3\"\n",
            Some(0),
            FileRequired,
        ),
        (
            "[[mutation.edit]]\nfile = \"main.k\"\nline = 9\nfind = \"3\"\nreplace = \"5\"\n",
            Some(0),
            LineAmbiguous,
        ),
        (
            "[[mutation.edit]]\nfile = \"lib.k\"\nrule = \"MAIN.r\"\nfind = \"2\"\nreplace = \"3\"\n",
            Some(0),
            AddressMismatch,
        ),
        (
            // A rule on a shared line is addressed by its label; its find stays inside it.
            "[[mutation.edit]]\nrule = \"c\"\nfind = \"=> 4\"\nreplace = \"=> 5\"\n",
            Some(0),
            EditOutsideRule,
        ),
        (
            // The edit text stays inside rule c, but it comments out rule d: one sentence
            // fewer.
            "[[mutation.edit]]\nrule = \"c\"\nfind = \"=> 3\"\nreplace = \"=> 3 //\"\n",
            Some(0),
            StructureChanged,
        ),
        (
            // The same, writing a new rule d in place of the commented one: the sentence
            // count holds, but a sentence no edit addresses changed.
            "[[mutation.edit]]\nrule = \"c\"\nfind = \"=> 3\"\nreplace = \"=> 3 rule [d]: d => 5 //\"\n",
            Some(0),
            StructureChanged,
        ),
        (
            // The same with another label in place of rule d.
            "[[mutation.edit]]\nrule = \"c\"\nfind = \"=> 3\"\nreplace = \"=> 3 rule [e]: d => 4 //\"\n",
            Some(0),
            StructureChanged,
        ),
    ];
    for (edits, edit, reason) in cases {
        expect_invalid(spec.resolve_edits(edits), edit, reason);
    }
    // A correlated mutation across the two files is one patch.
    let resolved = spec
        .resolve_edits(
            "[[mutation.edit]]\nrule = \"LIB.r\"\nfind = \"=> 1\"\nreplace = \"=> 7\"\n\
             [[mutation.edit]]\nfile = \"main.k\"\nfind = \"=> 3\"\nreplace = \"=> 8\"\n\
             [[mutation.edit]]\nrule = \"MAIN.r\"\ndelete = true\n",
        )
        .unwrap();
    assert_eq!(
        shape(&resolved),
        [
            ("replace", at("LIB", 0)),
            ("delete", at("MAIN", 0)),
            ("replace", at("MAIN", 1)),
        ]
    );
    assert_eq!(
        resolved.edited_sources.keys().collect::<Vec<_>>(),
        ["lib.k", "main.k"]
    );
    let index = |label: &str| {
        spec.loaded
            .baseline
            .authored_sentences()
            .find(|(_, s)| s.attributes().string(AttributeKey::Label) == Some(label))
            .unwrap()
            .0
    };
    assert_eq!(
        (
            index("LIB.r"),
            index("MAIN.r"),
            index("MAIN.c"),
            index("MAIN.d")
        ),
        (at("LIB", 0), at("MAIN", 0), at("MAIN", 1), at("MAIN", 2))
    );
    assert_eq!(resolved.rules[2].after.as_deref(), Some("rule [c]: c => 8"));
}

#[test]
fn a_source_changed_since_the_load_is_never_edited() {
    let dir = scratch("source-changed");
    for name in ["calc.k", "FLOW.toml"] {
        fs::copy(flow("calc").join(name), dir.join(name)).unwrap();
    }
    let spec = Spec::at(&dir.join("FLOW.toml"));
    let edits = "[[mutation.edit]]\nrule = \"add\"\nfind = \"+Int\"\nreplace = \"-Int\"\n";
    spec.resolve_edits(edits).unwrap();
    let text = fs::read_to_string(dir.join("calc.k")).unwrap();
    fs::write(dir.join("calc.k"), text.replace("*Int", "+Int")).unwrap();
    expect_invalid(
        spec.resolve_edits(edits),
        Some(0),
        InvalidReason::SourceChanged,
    );
}

/// PJ-34 (U34h): a `[[mutation]]` with `grammar` is a generated set, kept apart from the written
/// mutations: `grammar = "default"` or `grammar = { forms = [...] }` (PJ-35: distinct, not empty,
/// each a kink-patch form), an optional misunderstanding, no edit and no expectation; its id is unique with the written ones and qualified by its file's stem in a
/// mutations directory, and `--only` may name it or an id under it.
#[test]
fn a_generated_grammar_set_decodes_apart_from_the_written_mutations() {
    let written = "[[mutation]]\nid = \"ge\"\nnote = \"n\"\n  [[mutation.edit]]\n  rule = \"add\"\n  \
                   find = \"+Int\"\n  replace = \"-Int\"\n";
    let set = "[[mutation]]\nid = \"grammar\"\ngrammar = \"default\"\n";
    let list = MutationList::decode(&format!("{written}{set}")).unwrap();
    assert_eq!(
        list.mutations
            .iter()
            .map(|m| m.id.as_str())
            .collect::<Vec<_>>(),
        ["ge"]
    );
    assert_eq!(
        list.grammar_sets,
        [kink_flow::GrammarSet {
            id: "grammar".to_owned(),
            set: kink_flow::GrammarSetName::Default,
            misunderstanding: None,
        }]
    );
    for (id, named) in [
        ("ge", true),
        ("grammar", true),
        ("grammar/narrow-regex/M/Num-token-0f0238bc/6.0", true),
        ("grammar-x", false),
        ("gram", false),
    ] {
        assert_eq!(list.names(id), named, "{id}");
    }
    let noted = MutationList::decode(
        "[[mutation]]\nid = \"g\"\ngrammar = \"default\"\nmisunderstanding = \"m\"\n",
    )
    .unwrap();
    assert_eq!(noted.grammar_sets[0].misunderstanding.as_deref(), Some("m"));
    // PJ-35: `forms = [...]` names the forms, any of kink-patch's, kept in `GrammarForm::ALL`
    // order whatever order the list writes; `default` is the default forms.
    let named = MutationList::decode(
        "[[mutation]]\nid = \"g\"\n\
         grammar = { forms = [\"delete-relation\", \"alternative-without-terminal\"] }\n",
    )
    .unwrap();
    let forms = kink_patch::GrammarForm::ALL;
    let (relation, alternative) = (forms[10], forms[2]);
    assert_eq!(
        (relation.name(), alternative.name()),
        ("delete-relation", "alternative-without-terminal")
    );
    assert_eq!(
        named.grammar_sets[0].set,
        kink_flow::GrammarSetName::Forms(vec![alternative, relation])
    );
    assert_eq!(
        named.grammar_sets[0].set.value(),
        serde_json::json!({"forms": ["alternative-without-terminal", "delete-relation"]})
    );
    assert_eq!(
        kink_flow::GrammarSetName::Default.forms(),
        kink_patch::GrammarForm::DEFAULT
    );
    assert_eq!(
        kink_flow::GrammarSetName::Default.value(),
        serde_json::json!("default")
    );
    for (text, key) in [
        (
            "[[mutation]]\nid = \"g\"\ngrammar = \"widening\"\n",
            "mutation \"g\".grammar",
        ),
        (
            "[[mutation]]\nid = \"g\"\ngrammar = { forms = [] }\n",
            "mutation \"g\".grammar",
        ),
        (
            "[[mutation]]\nid = \"g\"\ngrammar = { forms = \"loosen-regex\" }\n",
            "mutation \"g\".grammar",
        ),
        (
            "[[mutation]]\nid = \"g\"\ngrammar = { forms = [\"merge-alternative\"] }\n",
            "mutation \"g\".grammar.forms",
        ),
        (
            "[[mutation]]\nid = \"g\"\n\
             grammar = { forms = [\"loosen-regex\", \"loosen-regex\"] }\n",
            "mutation \"g\".grammar.forms",
        ),
        (
            "[[mutation]]\nid = \"g\"\ngrammar = { forms = [\"loosen-regex\"], sort = \"Exp\" }\n",
            "mutation \"g\".grammar.sort",
        ),
        (
            "[[mutation]]\nid = \"g\"\ngrammar = \"default\"\nexpect = \"kill\"\n",
            "mutation \"g\".expect",
        ),
        (
            "[[mutation]]\nid = \"g\"\ngrammar = \"default\"\n  [[mutation.edit]]\n  rule = \"add\"\n  \
             delete = true\n",
            "mutation \"g\".edit",
        ),
        (
            "[[mutation]]\nid = \"g\"\ngrammar = \"default\"\nform = \"x\"\n",
            "mutation \"g\".form",
        ),
        (
            &format!("{set}{}", written.replace("\"ge\"", "\"grammar\"")),
            "mutation \"grammar\"",
        ),
    ] {
        let error = MutationList::decode(text).unwrap_err();
        assert_eq!(error.key, key, "{error}");
    }
    let dir = scratch("grammar-set-directory");
    fs::create_dir_all(dir.join("mutations")).unwrap();
    fs::write(dir.join("mutations/syntax.toml"), set).unwrap();
    let read = MutationList::read(&dir.join("mutations")).unwrap();
    assert_eq!(read.grammar_sets[0].id, "syntax/grammar");
}

#[test]
fn every_reason_is_produced_or_listed_as_defensive() {
    use InvalidReason::*;
    // Keep this list equal to the reasons the tests above produce.
    let produced = [
        UnknownFile,
        FileRequired,
        UnknownLabel,
        AmbiguousLabel,
        LineOutsideRules,
        LineAmbiguous,
        AddressMismatch,
        NonRuleSentence,
        FindNotFound,
        FindAmbiguous,
        EditOutsideRule,
        OverlappingEdits,
        SourceChanged,
        EditedLoadFailed,
        StructureChanged,
        LabelChanged,
        NoChange,
        // F-10: produced by tests/all/markdown.rs.
        SourceViewMismatch,
        MarkdownEnvelope,
        SpanChanged,
        // Re-pin L1-3-fix-2: produced by tests/all/deep_rules.rs.
        EditedRuleTooDeep,
        // PJ-34: produced by the grammar tests below.
        NoProgramParser,
        UnreadDeclaration,
        // PJ-34 (U34h): produced by tests/all/check.rs
        // (a_generated_grammar_set_is_refused_in_a_krs_flow_and_on_an_id_collision).
        GrammarSetNotJudged,
        GrammarSetIdCollision,
        // MUTADD: produced by tests/all/mutation_insert.rs.
        InsertionRefused,
        InsertionNotNew,
    ];
    let all = produced
        .iter()
        .chain(&DEFENSIVE)
        .chain(&HOST)
        .chain(&NOT_RUN)
        .map(|r| r.as_str())
        .collect::<BTreeSet<_>>();
    assert_eq!(
        all.len(),
        produced.len() + DEFENSIVE.len() + HOST.len() + NOT_RUN.len()
    );
    // Every reason but the host's is an `invalid-mutation` row.
    for reason in produced.iter().chain(&DEFENSIVE) {
        assert_eq!(reason.status(), "invalid-mutation", "{}", reason.as_str());
    }
    assert_eq!(InvalidReason::HostStackRefused.status(), "error");
    assert_eq!(InvalidReason::GrammarNotRun.status(), "error");
    // CF-18: `ALL` lists every reason once, each parses back from its name and has a next step.
    assert_eq!(
        InvalidReason::ALL
            .iter()
            .map(|r| r.as_str())
            .collect::<BTreeSet<_>>(),
        all
    );
    assert_eq!(InvalidReason::ALL.len(), all.len());
    for reason in InvalidReason::ALL {
        assert_eq!(InvalidReason::parse(reason.as_str()), Some(reason));
        assert!(!reason.next_step().is_empty(), "{}", reason.as_str());
    }
    assert_eq!(InvalidReason::parse("no-such-reason"), None);
    // An exhaustive match: a new reason fails to compile here until it is listed.
    for reason in produced
        .iter()
        .chain(&DEFENSIVE)
        .chain(&HOST)
        .chain(&NOT_RUN)
    {
        match reason {
            UnknownFile
            | FileRequired
            | UnknownLabel
            | AmbiguousLabel
            | LineOutsideRules
            | LineAmbiguous
            | AddressMismatch
            | NonRuleSentence
            | NoUsableSpan
            | FindNotFound
            | FindAmbiguous
            | EditOutsideRule
            | OverlappingEdits
            | SourceChanged
            | EditedLoadFailed
            | StructureChanged
            | LabelChanged
            | NoChange
            | PatchRejected
            | SourceViewMismatch
            | MarkdownEnvelope
            | SpanChanged
            | EditedRuleTooDeep
            | HostStackRefused
            | NoProgramParser
            | UnreadDeclaration
            | GrammarNotRun
            | GrammarSetNotJudged
            | GrammarSetIdCollision
            | InsertionRefused
            | InsertionNotNew => {}
            // A front end's reason (CF-40): kink-flow never constructs it, so no test here
            // produces it and `ALL` does not list it.
            External { .. } => {}
        }
    }
}

// ---------------------------------------------------------------------------------------
// Spans.

/// The location fallback (used when a sentence has no offset attributes) names the same
/// bytes as the offsets, for every authored sentence of the fixtures.
#[test]
fn the_location_fallback_gives_the_offset_span() {
    let mut checked = 0;
    for name in ["calc", "register", "loop"] {
        let spec = Spec::fixture(name);
        let text =
            fs::read_to_string(spec.manifest.directory.join(&spec.manifest.spec.entry)).unwrap();
        for (_, sentence) in spec.loaded.baseline.authored_sentences() {
            let attributes = sentence.attributes();
            let start = attributes
                .value(AttributeKey::SentenceStartOffset)
                .and_then(Value::as_u64);
            let end = attributes
                .value(AttributeKey::SentenceEndOffset)
                .and_then(Value::as_u64);
            let (Some(start), Some(end)) = (start, end) else {
                continue;
            };
            let span = start as usize..end as usize;
            assert_eq!(sentence_span(sentence, &text), Some(span.clone()));
            assert_eq!(
                location_span(attributes.location().unwrap(), &text),
                Some(span),
                "{name}: {:?}",
                attributes.location()
            );
            checked += 1;
        }
    }
    assert!(checked > 20, "{checked}");
}

/// The edited sources differ from the originals exactly at the found text.
#[test]
fn edited_sources_are_the_originals_with_the_found_text_replaced() {
    let spec = Spec::fixture("register");
    let resolved = fixture_mutation(&spec, &fixture_list("register"), "put-and-get-offset");
    let text = fs::read_to_string(flow("register").join("register.k")).unwrap();
    let expected = BTreeMap::from([(
        "register.k".to_owned(),
        text.replace("_ => I </reg>", "_ => I +Int 1 </reg>")
            .replace("get => I ...", "get => I -Int 1 ..."),
    )]);
    assert_eq!(resolved.edited_sources, expected);
}

/// The example of the crate README's `MUTATIONS.toml` section resolves on the calc fixture.
#[test]
fn the_readme_example_resolves() {
    let readme = kink_patch::repo::repo_text("kink/crates/kink-flow/README.md");
    let section = &readme[readme.find("## `MUTATIONS.toml`").unwrap()..];
    let block = &section[section.find("```toml\n").unwrap() + 8..];
    let block = &block[..block.find("```").unwrap()];
    let list = MutationList::decode(block).unwrap();
    let spec = Spec::fixture("calc");
    let resolved = spec.resolve(&list.mutations[0]).unwrap();
    assert_eq!(
        shape(&resolved),
        [("replace", at("CALC", 1)), ("delete", at("CALC", 2))]
    );
}

/// kink-corpus's overlay: empty, it is `load_source`; an entry replaces that file's text
/// (and its recorded digest); an entry the load never reads is an error.
#[test]
fn the_resolver_overlay_replaces_only_the_files_it_names() {
    let spec = Spec::fixture("calc");
    let source = corpus_source(&spec.manifest);
    let plain = load_source_with_overlay(&source, &BTreeMap::new()).unwrap();
    assert_eq!(plain.files, spec.loaded.files);
    assert!(plain.baseline.definition() == spec.loaded.baseline.definition());
    let text = fs::read_to_string(flow("calc").join("calc.k")).unwrap();
    let edited_text = text.replace("I1 *Int I2", "I1 +Int I2");
    let edited = load_source_with_overlay(
        &source,
        &BTreeMap::from([("calc.k".to_owned(), edited_text.clone())]),
    )
    .unwrap();
    assert_eq!(edited.files.len(), 1);
    assert_eq!(edited.files[0].name, "calc.k");
    assert_eq!(
        edited.files[0].sha256,
        kink_patch::sha256(edited_text.as_bytes())
    );
    assert_ne!(edited.files[0].sha256, spec.loaded.files[0].sha256);
    let error = load_source_with_overlay(
        &source,
        &BTreeMap::from([("nope.k".to_owned(), String::new())]),
    )
    .err()
    .unwrap();
    assert!(error.to_string().starts_with("nope.k: "), "{error}");
}

mod kink_tier {
    use super::*;

    /// README 5.5 as restated after F-04 review 1 (M2): compiling the patched baseline gives the
    /// compiled KORE of the edited sources after normalising every Location attribute, with an
    /// equal rewrite order. The patch keeps each replaced rule's baseline position attributes
    /// (kink-patch requires it of a ReplaceSentence), so a replacement that changes a rule's
    /// extent changes its Location in the edited sources only, and one that changes the line
    /// count also moves the Location of every later sentence of the file (the review's probe,
    /// pinned below). Location is provenance only in the k-rust backend (RuleOrigin) and enters
    /// no UNIQUE_ID. Checked over the calc and register fixture lists, the probe, and the valid
    /// mutations of the Markdown fixture, whose edited sources are loaded through the Markdown
    /// envelope (`ResolvedMutation::overlay`).
    #[test]
    #[ignore = "kink"]
    fn the_patched_baseline_compiles_to_the_kore_of_the_edited_sources() {
        let mut cases = fixture_mutations();
        let calc = Spec::fixture("calc");
        let line_break = calc
            .resolve_edits(
                "[[mutation.edit]]\nrule = \"add\"\nfind = \"I1 +Int I2\"\nreplace = \"I1 -Int\\n    I2\"\n",
            )
            .unwrap();
        cases.push((calc, vec![line_break]));
        let markdown = Spec::fixture("markdown");
        let valid = fixture_list("markdown")
            .mutations
            .iter()
            .filter_map(|m| markdown.resolve(m).ok())
            .collect::<Vec<_>>();
        assert_eq!(valid.len(), 6);
        cases.push((markdown, valid));
        let identity: fn(&str) -> String = str::to_owned;
        let mut checked = Vec::new();
        for (spec, mutations) in cases {
            let validator = NativeValidator::bind(spec.loaded.baseline.clone(), Default::default());
            for resolved in mutations {
                let id = resolved.id.as_str();
                let patched = validator
                    .validate(&resolved.patch)
                    .unwrap_or_else(|e| panic!("{id}: the patched baseline does not compile: {e}"));
                let edited =
                    load_source_with_overlay(&corpus_source(&spec.manifest), resolved.overlay())
                        .unwrap_or_else(|e| panic!("{id}: the edited sources do not load: {e}"));
                let direct = NativeValidator::bind(edited.baseline.clone(), Default::default())
                    .compile_baseline()
                    .unwrap_or_else(|e| panic!("{id}: the edited sources do not compile: {e}"));
                // The digest formula is kink-patch's compiled KORE identity.
                assert_eq!(
                    kore_digest(&patched, identity),
                    patched.kore_sha256().to_string()
                );
                assert_eq!(
                    patched.artifacts().execution_rewrite_order,
                    direct.artifacts().execution_rewrite_order,
                    "{id}: the rewrite orders differ"
                );
                assert_eq!(
                    kore_digest(&patched, without_locations),
                    kore_digest(&direct, without_locations),
                    "{id}: the compiles differ beyond Location attributes"
                );
                let (from, to) = (
                    locations(&patched.artifacts().definition_kore),
                    locations(&direct.artifacts().definition_kore),
                );
                assert_eq!(from.len(), to.len(), "{id}");
                let moved = from.iter().zip(&to).filter(|(a, b)| a != b).count();
                checked.push((
                    format!("{}/{id}", spec.manifest.spec.entry),
                    patched.kore_sha256() == direct.kore_sha256(),
                    moved,
                ));
            }
        }
        let row = |key: &str| {
            checked
                .iter()
                .find(|(k, _, _)| k == key)
                .unwrap_or_else(|| panic!("{key} not checked: {checked:?}"))
        };
        // The probe: the replaced rule and the two rules below it moved one line down.
        assert!(!row("calc.k/m").1);
        assert!(row("calc.k/m").2 > 1, "{:?}", row("calc.k/m"));
        // A delete keeps the rule's line, and an extent-preserving edit changes no Location.
        assert!(row("calc.k/no-mul").1);
        assert!(row("calc.k/add-becomes-sub").1);
        assert!(row("spec.md/inc-adds-two").1);
        assert_eq!(checked.len(), 9 + 1 + 6);
    }

    #[test]
    #[ignore = "kink"]
    fn every_valid_fixture_mutation_changes_exactly_its_addressed_rules() {
        for (spec, mutations) in fixture_mutations() {
            let baseline = &spec.loaded.baseline;
            for resolved in mutations {
                let id = &resolved.id;
                let edited = load_source_with_overlay(
                    &corpus_source(&spec.manifest),
                    &resolved.edited_sources,
                )
                .unwrap();
                let replaced = shape(&resolved)
                    .into_iter()
                    .filter(|(kind, _)| *kind == "replace")
                    .map(|(_, at)| at)
                    .collect::<BTreeSet<_>>();
                let deleted = shape(&resolved)
                    .into_iter()
                    .filter(|(kind, _)| *kind == "delete")
                    .map(|(_, at)| at)
                    .collect::<BTreeSet<_>>();
                let mutant = apply(baseline, &resolved.patch).unwrap();
                let definition = mutant.definition();
                let mut seen = BTreeSet::new();
                let mut outputs = 0;
                for module in &definition.modules {
                    for (index, sentence) in module.local_sentences.iter().enumerate() {
                        outputs += 1;
                        let output = SentenceRef::new(module.name.clone(), index as u32);
                        let Some(SentenceOrigin::Baseline(origin)) = mutant.origin(&output) else {
                            panic!("{id}: {output:?} has no baseline origin");
                        };
                        seen.insert(origin.clone());
                        let original = baseline.sentence(origin).unwrap();
                        if !replaced.contains(origin) {
                            // Untouched: the very baseline sentence, positions included.
                            assert!(**sentence == *original, "{id}: {origin:?} changed");
                            assert_eq!(
                                SentenceFingerprint::of(sentence).ok(),
                                SentenceFingerprint::of(original).ok(),
                                "{id}: {origin:?}"
                            );
                            continue;
                        }
                        // Replaced: the edited load's rule at that place, with the baseline's
                        // position and provenance attributes and nothing else of the baseline.
                        let edited_index = origin.index
                            - deleted
                                .iter()
                                .filter(|d| d.module == origin.module && d.index < origin.index)
                                .count() as u32;
                        let edited_sentence = edited
                            .baseline
                            .sentence(&SentenceRef::new(origin.module.clone(), edited_index))
                            .unwrap();
                        assert_eq!(
                            SentenceFingerprint::of(sentence).unwrap(),
                            SentenceFingerprint::of(edited_sentence).unwrap(),
                            "{id}: {origin:?} is not the edited rule"
                        );
                        assert_ne!(
                            SentenceFingerprint::of(sentence).unwrap(),
                            SentenceFingerprint::of(original).unwrap(),
                            "{id}: {origin:?} is unchanged"
                        );
                        let entries = sentence.attributes().entries();
                        let original_entries = original.attributes().entries();
                        let edited_entries = edited_sentence.attributes().entries();
                        for (key, value) in entries.iter().chain(&original_entries) {
                            let position = POSITION_KEYS.iter().any(|k| k.as_str() == key);
                            let expected = if position {
                                original_entries.get(key)
                            } else {
                                edited_entries.get(key)
                            };
                            assert_eq!(
                                entries.get(key),
                                expected,
                                "{id}: {origin:?} {key} {value}"
                            );
                        }
                        for key in edited_entries.keys() {
                            let position = POSITION_KEYS.iter().any(|k| k.as_str() == key);
                            assert!(position || entries.contains_key(key), "{id}: {key}");
                        }
                        assert_eq!(
                            sentence.attributes().value(AttributeKey::Label),
                            original.attributes().value(AttributeKey::Label)
                        );
                    }
                }
                let baseline_count = baseline
                    .definition()
                    .modules
                    .iter()
                    .map(|m| m.local_sentences.len())
                    .sum::<usize>();
                assert_eq!(outputs, baseline_count - deleted.len(), "{id}");
                for d in &deleted {
                    assert!(!seen.contains(d), "{id}: {d:?} still present");
                }
                assert_eq!(
                    resolved.patch.written_sentences(),
                    replaced.union(&deleted).cloned().collect::<Vec<_>>(),
                    "{id}"
                );
            }
        }
    }
}

// ---------------------------------------------------------------------------------------
// kink27 R5-WEAKENING: a mutation that only weakens the specification is decided from its edit.

#[test]
fn weakening_is_decided_from_the_edit_alone() {
    use kink_patch::{ClaimSupport, WeakeningKind};
    let spec = Spec::fixture("weakening");
    let list = fixture_list("weakening");
    let baseline = &spec.loaded.baseline;
    let support = ClaimSupport::new(baseline);
    let label = |at: &SentenceRef| {
        spec.sentence(at)
            .attributes()
            .string(AttributeKey::Label)
            .unwrap()
            .to_owned()
    };
    // The frontend gives a rule written without `requires` the condition `true`, which the
    // conjunct test reads as no conjunct.
    let f_zero = fixture_mutation(&spec, &list, "f-zero-del");
    let Sentence::Rule { requires, .. } = spec.sentence(&f_zero.rules[0].at) else {
        panic!("f-zero is a rule");
    };
    assert!(
        matches!(requires.unannotated(), k_rust::kast::Term::Token { token, sort } if token == "true" && sort.name == "Bool"),
        "{requires:?}"
    );
    let deleted = WeakeningKind::Deleted;
    let narrowed = WeakeningKind::Narrowed;
    let weakenings = [
        ("f-zero-del", "f-zero", deleted, Some("f")),
        ("f-pos-narrow", "f-pos", narrowed, Some("f")),
        // A rule written without `requires` is `requires true`: any `requires` narrows it.
        ("f-zero-guarded", "f-zero", narrowed, Some("f")),
        ("f-neg-then", "f-neg", narrowed, Some("f")),
        // The owise equation and the last-ranked one widen no other equation.
        ("g-else-del", "g-else", deleted, Some("g")),
        ("h-low-del", "h-low", deleted, Some("h")),
        ("w-lemma-del", "w-lemma", deleted, None),
    ];
    for (id, rule, kind, head) in weakenings {
        let resolved = fixture_mutation(&spec, &list, id);
        let weakening = support
            .weakening(baseline, &resolved.patch)
            .unwrap_or_else(|| panic!("{id} is a weakening"));
        let found = weakening
            .equations
            .iter()
            .map(|weakened| (label(&weakened.at), weakened.kind, weakened.head.clone()))
            .collect::<Vec<_>>();
        assert_eq!(
            found,
            [(format!("WEAK.{rule}"), kind, head.map(str::to_owned))],
            "{id}"
        );
    }
    // Deleting an equation ranked before a kept one widens it (`g-zero-del` beside an owise
    // equation, `h-one-del` beside a rank-60 one); `s-macro-and` conjoins `true` through `&&&`,
    // hooked `BOOL.and` but a macro whose rule makes `A &&& _` mean `notBool A`, so it is no
    // conjunction and the edit swaps the guards of `s`; every other edit is not a weakening.
    for id in [
        "g-zero-del",
        "h-one-del",
        "f-zero-value",
        "f-pos-shift",
        "f-zero-attr",
        "out-del",
        "mixed",
        "s-macro-and",
    ] {
        let resolved = fixture_mutation(&spec, &list, id);
        assert_eq!(
            support.weakening(baseline, &resolved.patch),
            None,
            "{id} is not a weakening"
        );
    }
}

/// The conjunction test's specification (fix round 2): `&&&` is a `function` hooked `BOOL.and`
/// with no macro-like attribute, and `s` has two guarded equations; `{rules}` adds rules to it.
fn conjunction_spec(test: &str, rules: &str) -> Spec {
    let dir = scratch(test);
    write(
        &dir.join("conj.k"),
        &format!(
            r#"module CONJ-SYNTAX
  imports INT-SYNTAX
  imports BOOL-SYNTAX
  syntax Val ::= v(Int) [symbol(v)]
  syntax Prog ::= runs(Int) [symbol(runs)]
  syntax Val ::= s(Int) [function, total, symbol(s)]
  syntax Bool ::= Bool "&&&" Bool [function, hook(BOOL.and), symbol(andand)]
endmodule

module CONJ
  imports CONJ-SYNTAX
  imports INT
  imports BOOL
  configuration <k> $PGM:Prog </k>
  rule [runs]: <k> runs(I) => s(I) </k>
  rule [s-big]: s(I) => v(I) requires I >Int 10
  rule [s-small]: s(I) => v(I +Int 1) requires I <=Int 10
{rules}endmodule
"#
        ),
    );
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"conj.k\"\nmain_module = \"CONJ\"\nsyntax_module = \"CONJ-SYNTAX\"\n",
    );
    Spec::at(&dir.join("FLOW.toml"))
}

/// KRS's rel64: a signed priority is decided by the registry row priority-not-a-numeral, whose
/// policy reads `"+60"` `as-integer`, and k-rust's load takes and records that pick. kink's claim
/// support still takes no rank from it (kink-patch `rule_rank`): deleting the last-ranked
/// equation of `h` is a weakening at `priority(60)` (the control) and none at `priority(+60)`,
/// the same order written with a sign. A move here is a signal to read, not a pin to hold.
#[test]
fn a_signed_priority_gives_no_weakening() {
    use kink_patch::{ClaimSupport, WeakeningKind};
    let delete_low = "[[mutation.edit]]\nrule = \"h-low\"\ndelete = true\n";
    for (test, priority, weakens) in [("numeral", "60", true), ("signed", "+60", false)] {
        let dir = scratch(&format!("signed-priority-{test}"));
        write(
            &dir.join("rank.k"),
            &format!(
                r#"module RANK-SYNTAX
  imports INT-SYNTAX
  syntax Val ::= v(Int) [symbol(v)]
  syntax Prog ::= runs(Int) [symbol(runs)]
  syntax Val ::= h(Int) [function, total, symbol(h)]
endmodule

module RANK
  imports RANK-SYNTAX
  imports INT
  configuration <k> $PGM:Prog </k>
  rule [runs]: <k> runs(I) => h(I) </k>
  rule [h-one]: h(1) => v(2)
  rule [h-low]: h(_) => v(5) [priority({priority})]
endmodule
"#
            ),
        );
        write(
            &dir.join("FLOW.toml"),
            "[spec]\nentry = \"rank.k\"\nmain_module = \"RANK\"\nsyntax_module = \"RANK-SYNTAX\"\n",
        );
        let spec = Spec::at(&dir.join("FLOW.toml"));
        let baseline = &spec.loaded.baseline;
        let resolved = spec
            .resolve_edits(delete_low)
            .unwrap_or_else(|e| panic!("{test}: {e}"));
        let weakening = ClaimSupport::new(baseline).weakening(baseline, &resolved.patch);
        if weakens {
            let kinds = weakening
                .unwrap_or_else(|| panic!("{test}: deleting the last-ranked equation weakens"))
                .equations
                .iter()
                .map(|weakened| (weakened.kind, weakened.head.clone()))
                .collect::<Vec<_>>();
            assert_eq!(kinds, [(WeakeningKind::Deleted, Some("h".to_owned()))]);
        } else {
            assert_eq!(weakening, None, "{test}: a signed rank gives no support");
        }
    }
}

/// kink27 R5-WEAKENING fix round 2 (re-review nit 1): a label hooked `BOOL.and` is a conjunction
/// only when no rule outside the builtin catalog is headed by it. A user rule headed by the label
/// is an axiom about it that the hook need not satisfy, so conjoining a term through it does not
/// narrow a `requires` in every model. `&&&` here is not macro-like, so only its rule can refuse
/// it; a user lemma headed by `_andBool_` refuses `andBool` the same way. The label without a
/// user rule is a conjunction (the control): appending ` <label> true` conjoins `true` to both
/// guards of `s`, which keeps each guard, so each equation is the specification's own (kind
/// `valid-condition`, weakening v4).
#[test]
fn a_conjunction_label_heading_a_user_rule_is_no_conjunction() {
    use kink_patch::{ClaimSupport, WeakeningKind};
    let conjoin = |label: &str| {
        format!(
            "[[mutation.edit]]\nrule = \"s-big\"\nfind = \"I >Int 10\"\nreplace = \"I >Int 10 {label} true\"\n\
             [[mutation.edit]]\nrule = \"s-small\"\nfind = \"I <=Int 10\"\nreplace = \"I <=Int 10 {label} true\"\n"
        )
    };
    let cases = [
        ("no-user-rule", "", true, true),
        (
            "andand-lemma",
            "  rule [andand-lemma]: A &&& true => A [simplification]\n",
            false,
            true,
        ),
        (
            "andbool-lemma",
            "  rule [andbool-lemma]: B andBool true => B [simplification]\n",
            true,
            false,
        ),
    ];
    for (test, rules, andand, andbool) in cases {
        let spec = conjunction_spec(&format!("conjunction-{test}"), rules);
        let baseline = &spec.loaded.baseline;
        let support = ClaimSupport::new(baseline);
        for (label, conjunction) in [("&&&", andand), ("andBool", andbool)] {
            let resolved = spec
                .resolve_edits(&conjoin(label))
                .unwrap_or_else(|e| panic!("{test} {label}: {e}"));
            let weakening = support.weakening(baseline, &resolved.patch);
            if conjunction {
                let found = weakening
                    .unwrap_or_else(|| panic!("{test}: {label} true narrows both guards"))
                    .equations
                    .iter()
                    .map(|weakened| {
                        (
                            spec.sentence(&weakened.at)
                                .attributes()
                                .string(AttributeKey::Label)
                                .unwrap()
                                .to_owned(),
                            weakened.kind,
                            weakened.head.clone(),
                        )
                    })
                    .collect::<Vec<_>>();
                let kept = |rule: &str| {
                    (
                        format!("CONJ.{rule}"),
                        WeakeningKind::ValidCondition,
                        Some("s".to_owned()),
                    )
                };
                assert_eq!(found, [kept("s-big"), kept("s-small")], "{test} {label}");
            } else {
                assert_eq!(weakening, None, "{test}: {label} is no conjunction");
            }
        }
    }
}

// ---------------------------------------------------------------------------------------
// KINK-narrowing-unkillable: a replacement of an equation or lemma by an instance of itself.

/// The narrowing tests' specification (`tests/narrowing/narrow.k`), loaded from a scratch copy.
fn narrow_spec(test: &str) -> Spec {
    let dir = scratch(test);
    write(
        &dir.join("narrow.k"),
        kink_patch::repo::repo_text("kink/crates/kink-flow/tests/narrowing/narrow.k"),
    );
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"narrow.k\"\nmain_module = \"NARROW\"\nsyntax_module = \"NARROW-SYNTAX\"\n",
    );
    Spec::at(&dir.join("FLOW.toml"))
}

/// A replacement of an equation or lemma by an instance of itself is a narrowing: matching the
/// original against the replacement gives a substitution σ of each variable written with its
/// sort by a constructor term of that sort or a subsort (or by itself), σ of the right-hand side
/// and `ensures` is the replacement's, and σ of each conjunct of the `requires` is one of the
/// replacement's. The instance holds in every model of the original, so the mutant is a
/// weakening, as a deletion is. The rank condition still applies (narrowing an equation widens
/// the owise one after it), and the test fails closed on a function in σ's range, a macro, a
/// `concrete` lemma and a generalization; a rewrite rule is never weakened by narrowing. A
/// wildcard binds nothing, so it meets only itself, its sort included: `_:Nat` widened to
/// `_:KItem` or `_` is no instance, in an equation or a lemma. `_X` is a named variable,
/// instantiated like any other and refused when its sort widens.
///
/// Each variable's sort is the one its loaded rule gives it, written or inferred, so the test
/// reads text written without sorts as it reads the same text with them: `f(I)` instantiated by
/// `5` is a narrowing, `plus_succ` narrowed without sorts is a narrowing with the identity of the
/// sorted narrowing, and an unsorted wildcard is met by an unsorted wildcard of the same inferred
/// sort. A widening stays one when written without sorts: `_X` given the inferred sort `KItem`,
/// a wildcard of sort `Nat` met by a variable of sort `KItem`, or an unsorted wildcard of sort
/// `KItem` met by `_:Nat`, which binds nothing, so it must meet an equal term.
#[test]
fn an_instance_of_an_equation_or_lemma_is_a_narrowing() {
    use kink_patch::{ClaimSupport, WeakeningKind};
    let spec = narrow_spec("narrowing-instances");
    let baseline = &spec.loaded.baseline;
    let support = ClaimSupport::new(baseline);
    let edit = |rule: &str, find: &str, replace: &str| {
        format!(
            "[[mutation.edit]]\nrule = \"{rule}\"\nfind = \"{find}\"\nreplace = \"{replace}\"\n"
        )
    };
    let plus_succ = "plus(s(M:Nat), N:Nat) => s(plus(M:Nat, N:Nat))";
    let q_def = "q(I:Int, J:Int) => v(I:Int +Int J:Int) requires I:Int >Int 0";
    let w_zero = "w(I:Int) +Int 0 => w(I:Int)";
    let weakenings = [
        (
            "plus-succ second argument",
            edit(
                "plus-succ",
                plus_succ,
                "plus(s(M:Nat), s(N:Nat)) => s(plus(M:Nat, s(N:Nat)))",
            ),
            "plus-succ",
            Some("plus"),
        ),
        (
            "q non-injective with a conjunct",
            edit(
                "q-def",
                q_def,
                "q(I:Int, I:Int) => v(I:Int +Int I:Int) requires I:Int >Int 0 andBool I:Int <Int 9",
            ),
            "q-def",
            Some("q"),
        ),
        (
            "q token",
            edit(
                "q-def",
                q_def,
                "q(1, J:Int) => v(1 +Int J:Int) requires 1 >Int 0",
            ),
            "q-def",
            Some("q"),
        ),
        (
            "g owise, the last-ranked equation",
            edit("g-else", "g(N:Nat) => v(0)", "g(s(s(N:Nat))) => v(0)"),
            "g-else",
            Some("g"),
        ),
        (
            "k subsort Nat of KItem",
            edit("k-def", "k(X:KItem)", "k(s(zero))"),
            "k-def",
            Some("k"),
        ),
        (
            "w lemma token",
            edit("w-zero", w_zero, "w(3) +Int 0 => w(3)"),
            "w-zero",
            None,
        ),
        (
            "w lemma requires",
            edit(
                "w-zero",
                w_zero,
                "w(I:Int) +Int 0 => w(I:Int) requires I:Int >Int 0",
            ),
            "w-zero",
            None,
        ),
        (
            "hp beside a wildcard met by itself",
            edit("hp-def", "hp(_:Nat, N:Nat)", "hp(_:Nat, s(N:Nat))"),
            "hp-def",
            Some("hp"),
        ),
        (
            "hn named _X instantiated",
            edit("hn-def", "hn(_X:Nat)", "hn(s(zero))"),
            "hn-def",
            Some("hn"),
        ),
        (
            "f written without sorts",
            edit(
                "f-def",
                "f(I) => v(I) requires I >Int 0",
                "f(5) => v(5) requires 5 >Int 0",
            ),
            "f-def",
            Some("f"),
        ),
        (
            "plus-succ second argument without sorts",
            edit(
                "plus-succ",
                plus_succ,
                "plus(s(M), s(N)) => s(plus(M, s(N)))",
            ),
            "plus-succ",
            Some("plus"),
        ),
        (
            "hu unsorted wildcard met by itself",
            edit("hu-def", "hu(_, N)", "hu(_, s(N))"),
            "hu-def",
            Some("hu"),
        ),
    ];
    for (case, edits, rule, head) in &weakenings {
        let resolved = spec
            .resolve_edits(edits)
            .unwrap_or_else(|e| panic!("{case}: {e}"));
        let found = support
            .weakening(baseline, &resolved.patch)
            .unwrap_or_else(|| panic!("{case} is a weakening"))
            .equations
            .iter()
            .map(|weakened| {
                (
                    spec.sentence(&weakened.at)
                        .attributes()
                        .string(AttributeKey::Label)
                        .unwrap()
                        .to_owned(),
                    weakened.kind,
                    weakened.head.clone(),
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(
            found,
            [(
                format!("NARROW.{rule}"),
                WeakeningKind::Narrowed,
                head.map(str::to_owned)
            )],
            "{case}"
        );
    }
    let not_weakenings = [
        (
            "g-succ narrowed widens the owise equation",
            edit("g-succ", "g(s(N:Nat))", "g(s(s(N:Nat)))"),
        ),
        (
            "plus-succ right-hand side is not σ of it",
            edit(
                "plus-succ",
                "plus(s(M:Nat), N:Nat)",
                "plus(s(M:Nat), s(N:Nat))",
            ),
        ),
        (
            "plus-succ generalized",
            edit("plus-succ", plus_succ, "plus(M:Nat, N:Nat) => N:Nat"),
        ),
        (
            "q with a function in σ's range",
            edit(
                "q-def",
                q_def,
                "q(w(I:Int), J:Int) => v(w(I:Int) +Int J:Int) requires w(I:Int) >Int 0",
            ),
        ),
        (
            "t through a macro",
            edit(
                "t-def",
                "t(I:Int) => v(twice(I:Int))",
                "t(2) => v(twice(2))",
            ),
        ),
        (
            "w concrete lemma",
            edit(
                "w-one",
                "w(I:Int) *Int 1 => w(I:Int)",
                "w(3) *Int 1 => w(3)",
            ),
        ),
        (
            "run, a rewrite rule",
            edit(
                "run",
                "run(N:Nat) => plus(N:Nat, zero)",
                "run(s(N:Nat)) => plus(s(N:Nat), zero)",
            ),
        ),
        (
            "h wildcard sort widened",
            edit("h-nat", "h(_:Nat)", "h(_:KItem)"),
        ),
        ("h wildcard sort dropped", edit("h-nat", "h(_:Nat)", "h(_)")),
        (
            "hp wildcard sort widened beside an instantiation",
            edit("hp-def", "hp(_:Nat, N:Nat)", "hp(_:KItem, s(N:Nat))"),
        ),
        (
            "hn named _X sort widened",
            edit("hn-def", "hn(_X:Nat)", "hn(_X:KItem)"),
        ),
        (
            "hz lemma wildcard sort widened",
            edit("hz-nat", "hz(_:Nat)", "hz(_:KItem)"),
        ),
        (
            "hn named _X sort widened without sorts",
            edit("hn-def", "hn(_X:Nat)", "hn(_X)"),
        ),
        (
            "h wildcard met by an unsorted variable",
            edit("h-nat", "h(_:Nat)", "h(X)"),
        ),
        (
            "hu unsorted wildcard met by a sorted one",
            edit("hu-def", "hu(_, N)", "hu(_:Nat, N)"),
        ),
    ];
    for (case, edits) in &not_weakenings {
        let resolved = spec
            .resolve_edits(edits)
            .unwrap_or_else(|e| panic!("{case}: {e}"));
        assert_eq!(
            support.weakening(baseline, &resolved.patch),
            None,
            "{case} is not a weakening"
        );
    }
    // One loaded sentence, one verdict: the narrowing written with and without sorts loads to
    // one mutant (one identity), and both are weakenings.
    let [sorted, unsorted] = [
        "plus(s(M:Nat), s(N:Nat)) => s(plus(M:Nat, s(N:Nat)))",
        "plus(s(M), s(N)) => s(plus(M, s(N)))",
    ]
    .map(|replace| {
        let resolved = spec
            .resolve_edits(&edit("plus-succ", plus_succ, replace))
            .unwrap_or_else(|e| panic!("{replace}: {e}"));
        (
            kink_flow::digest::mutation_identity(baseline, &resolved.patch),
            support.weakening(baseline, &resolved.patch),
        )
    });
    assert!(sorted.0.is_some(), "a pinned patch has an identity");
    assert_eq!(sorted, unsorted);
}

// ---------------------------------------------------------------------------------------
// CF-13: the misunderstanding, the mutations directory, anchors by a suffix of a label's
// components, and an edit that changes nothing.

#[test]
fn a_mutation_states_its_misunderstanding() {
    let edit = "[[mutation.edit]]\nrule = \"add\"\nfind = \"a\"\nreplace = \"b\"\n";
    let decode =
        |head: &str| MutationList::decode(&format!("[[mutation]]\nid = \"m\"\n{head}{edit}"));
    for head in [
        "misunderstanding = \"addition subtracts\"\n",
        "note = \"addition subtracts\"\n",
    ] {
        assert_eq!(
            decode(head).unwrap().mutations[0].misunderstanding,
            "addition subtracts",
            "{head:?}"
        );
    }
    for (head, key, message) in [
        (
            "",
            "mutation \"m\".misunderstanding",
            "missing required key",
        ),
        (
            "misunderstanding = \"\"\n",
            "mutation \"m\".misunderstanding",
            "must not be empty",
        ),
        ("note = 3\n", "mutation \"m\".note", "expected a string"),
        (
            "misunderstanding = \"a\"\nnote = \"b\"\n",
            "mutation \"m\".note",
            "alias",
        ),
    ] {
        let error = decode(head).unwrap_err();
        assert_eq!(error.key, key, "{head:?}");
        assert!(error.message.contains(message), "{head:?}: {error}");
    }
}

fn add_mutation(id: &str, replace: &str) -> String {
    format!(
        "[[mutation]]\nid = \"{id}\"\nmisunderstanding = \"addition is {replace}\"\n\
         [[mutation.edit]]\nrule = \"add\"\nfind = \"I1 +Int I2\"\nreplace = \"{replace}\"\n"
    )
}

#[test]
fn a_mutations_directory_qualifies_each_id_by_its_file() {
    let dir = scratch("mutations-directory");
    write(&dir.join("add.toml"), &add_mutation("sub", "I1 -Int I2"));
    write(
        &dir.join("add-carry.toml"),
        &format!(
            "{}{}",
            add_mutation("sub", "I1 -Int I2"),
            add_mutation("ge", "I1 *Int I2")
        ),
    );
    // Not lists: other files, hidden files and subdirectories are not read.
    write(&dir.join("README.md"), "notes [");
    write(&dir.join(".draft.toml"), "not TOML [");
    write(&dir.join("old/inner.toml"), "not TOML [");
    let list = MutationList::read(&dir).unwrap();
    assert_eq!(
        list.mutations
            .iter()
            .map(|m| m.id.as_str())
            .collect::<Vec<_>>(),
        ["add-carry/sub", "add-carry/ge", "add/sub"]
    );
    // A qualified mutation is the mutation as written: the id names the row only.
    let spec = Spec::fixture("calc");
    let single = MutationList::read(&dir.join("add.toml")).unwrap();
    assert_eq!(single.mutations[0].id, "sub");
    assert_eq!(
        spec.resolve(&list.mutations[2]).unwrap().digest,
        spec.resolve(&single.mutations[0]).unwrap().digest
    );
    // An error names the file.
    write(&dir.join("broken.toml"), "[[mutation]]\nid = \"m\"\n");
    let error = MutationList::read(&dir).unwrap_err();
    assert_eq!(error.key, "broken.toml: mutation \"m\"", "{error}");
    write(&dir.join("broken.toml"), "[[mutation]\n");
    let error = MutationList::read(&dir).unwrap_err();
    assert_eq!(error.key, "broken.toml", "{error}");
    // An empty directory is an empty list.
    let empty = scratch("mutations-directory-empty");
    assert_eq!(MutationList::read(&empty).unwrap(), MutationList::default());
}

#[test]
fn a_label_matches_exactly_or_by_a_suffix_of_whole_components() {
    use LabelMatch::{Exact, Suffix};
    for (stored, anchor, expected) in [
        ("NAT.x", "x", Some(Exact)),
        ("NAT.x", "NAT.x", Some(Exact)),
        ("x", "NAT.x", Some(Exact)),
        ("x", "x", Some(Exact)),
        ("NAT.x", "NAT.NAT.x", None),
        ("nat--plus_zero", "plus_zero", Some(Suffix)),
        ("nat--mul--plus_zero", "mul--plus_zero", Some(Suffix)),
        ("NAT.nat--plus_zero", "plus_zero", Some(Suffix)),
        ("A.B.x", "B.x", Some(Suffix)),
        ("nat--plus_zero", "zero", None),
        ("nat--plus_zero", "us_zero", None),
        ("nat--plus_zero", "", None),
        ("call-taken", "taken", None),
    ] {
        assert_eq!(
            label_match(stored, "NAT", anchor),
            expected,
            "{stored} {anchor}"
        );
    }
}

/// A specification labelled as KRS labels its sentences (`<namespace>--<module>--<item>`), beside
/// K's own label forms.
fn suffix_spec(test: &str) -> Spec {
    let dir = scratch(test);
    write(
        &dir.join("nat.k"),
        r#"module NAT-SYNTAX
  syntax Nat ::= "z" [symbol(z)]
               | s(Nat) [symbol(s)]
  syntax Nat ::= plus(Nat, Nat) [function, symbol(plus)]
               | mul(Nat, Nat) [function, symbol(mul)]
               | ident(Nat) [function, symbol(ident)]
endmodule

module NAT
  imports NAT-SYNTAX
  configuration <k> $PGM:Nat </k>
  rule plus(z, N) => N [label(nat--plus_zero)]
  rule plus(s(M), N) => s(plus(M, N)) [label(nat--plus_succ)]
  rule mul(z, _) => z [label(nat--mul--plus_zero)]
  rule mul(s(M), N) => plus(N, mul(M, N)) [label(plus_succ)]
  rule [ident]: ident(N) => N
endmodule
"#,
    );
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"nat.k\"\nmain_module = \"NAT\"\nsyntax_module = \"NAT-SYNTAX\"\n",
    );
    Spec::at(&dir.join("FLOW.toml"))
}

#[test]
fn an_anchor_names_a_rule_by_its_label_or_a_unique_suffix_of_its_components() {
    let spec = suffix_spec("suffix-anchors");
    let label_of = |anchor: &str, find: &str, replace: &str| {
        let resolved = spec
            .resolve_edits(&format!(
                "[[mutation.edit]]\nrule = \"{anchor}\"\nfind = \"{find}\"\nreplace = \"{replace}\"\n"
            ))
            .unwrap_or_else(|e| panic!("{anchor}: {e}"));
        resolved.rules[0].label.clone().unwrap()
    };
    // The whole label, and a unique suffix of its components.
    assert_eq!(label_of("nat--plus_zero", "=> N", "=> z"), "nat--plus_zero");
    assert_eq!(
        label_of("mul--plus_zero", "=> z", "=> s(z)"),
        "nat--mul--plus_zero"
    );
    assert_eq!(
        label_of("NAT.nat--plus_zero", "=> N", "=> z"),
        "nat--plus_zero"
    );
    // An exact label does not win over a suffix of another: `plus_succ` is the mul rule's own
    // label and `nat--plus_succ` ends with it, so the anchor is refused, with each rule's
    // module-qualified label, and that label names the rule.
    let shadowed = expect_invalid(
        spec.resolve_edits(
            "[[mutation.edit]]\nrule = \"plus_succ\"\nfind = \"plus(N,\"\nreplace = \"plus(M,\"\n",
        ),
        Some(0),
        InvalidReason::AmbiguousLabel,
    );
    assert!(
        shadowed.detail.contains("\"NAT.plus_succ\"")
            && shadowed.detail.contains("\"NAT.nat--plus_succ\""),
        "{shadowed}"
    );
    assert_eq!(label_of("NAT.plus_succ", "plus(N,", "plus(M,"), "plus_succ");
    assert_eq!(
        label_of("NAT.nat--plus_succ", "s(plus(M, N))", "plus(M, N)"),
        "nat--plus_succ"
    );
    assert_eq!(label_of("ident", "=> N", "=> z"), "NAT.ident");
    // A suffix that two labels end with is ambiguous, naming both.
    let ambiguous = expect_invalid(
        spec.resolve_edits(
            "[[mutation.edit]]\nrule = \"plus_zero\"\nfind = \"z\"\nreplace = \"s(z)\"\n",
        ),
        Some(0),
        InvalidReason::AmbiguousLabel,
    );
    assert!(
        ambiguous.detail.contains("nat--plus_zero")
            && ambiguous.detail.contains("nat--mul--plus_zero"),
        "{ambiguous}"
    );
    // Part of a component is no suffix; the refusal lists the labels that contain it.
    let unknown = expect_invalid(
        spec.resolve_edits(
            "[[mutation.edit]]\nrule = \"succ\"\nfind = \"z\"\nreplace = \"s(z)\"\n",
        ),
        Some(0),
        InvalidReason::UnknownLabel,
    );
    assert!(
        unknown.detail.contains("nat--plus_succ") && unknown.detail.contains("plus_succ"),
        "{unknown}"
    );
}

/// A resolved mutation gives each edit's own range of the K view and its replacement, beside the
/// rule-level before and after that merge the edits of one rule.
#[test]
fn a_resolved_mutation_gives_each_edits_range_and_replacement() {
    let spec = Spec::fixture("calc");
    let view = fs::read_to_string(flow("calc").join("calc.k")).unwrap();
    let resolved = spec
        .resolve_edits(
            "[[mutation.edit]]\nrule = \"add\"\nfind = \"+Int I2\"\nreplace = \"-Int I2\"\n\
             [[mutation.edit]]\nrule = \"add\"\nfind = \"I1:Int +\"\nreplace = \"I1:Int  +\"\n\
             [[mutation.edit]]\nrule = \"mul\"\ndelete = true\n",
        )
        .unwrap();
    // The two edits of `add` are one rule with both applied ...
    assert_eq!(resolved.rules.len(), 2);
    assert_eq!(
        resolved.rules[0].edits.iter().collect::<BTreeSet<_>>(),
        [0, 1].iter().collect()
    );
    // ... and two edits, each with its own range and replacement, in edit order.
    let edits = &resolved.edits;
    assert_eq!(edits.iter().map(|e| e.edit).collect::<Vec<_>>(), [0, 1, 2]);
    let edited = &resolved.edited_views["calc.k"];
    for (edit, find, replacement) in [
        (&edits[0], "+Int I2", Some("-Int I2")),
        (&edits[1], "I1:Int +", Some("I1:Int  +")),
    ] {
        assert_eq!(edit.at, resolved.rules[0].at);
        assert_eq!(edit.file, "calc.k");
        assert_eq!(&view[edit.range.clone()], find);
        assert_eq!(edit.replacement.as_deref(), replacement);
        assert_eq!(Some(&edited[edit.edited_range.clone()]), replacement);
    }
    // Edit 1 precedes edit 0 in the rule and lengthens the text by one byte, so edit 0's
    // replacement lies one byte later in the edited view than its range in the baseline view.
    assert!(edits[1].range.start < edits[0].range.start);
    assert_eq!(edits[0].edited_range.start, edits[0].range.start + 1);
    // A deletion rewrites the rule's whole span and writes nothing.
    let delete = &edits[2];
    assert_eq!(delete.at, resolved.rules[1].at);
    assert_eq!(&view[delete.range.clone()], resolved.rules[1].before);
    assert_eq!(delete.replacement, None);
    assert!(delete.edited_range.is_empty());
}

/// A `find` copied with its line's indentation: the layout before `rule` is no part of the
/// rule, so when `replace` begins with the same layout the edit is the edit without it, by
/// `find` alone, by label or by line, and the mutant differs from the baseline only inside the
/// rule. A `replace` that changes that layout, text other than layout outside the rule, an
/// occurrence over two rules, and layout past the rule's end stay `edit-outside-rule`.
#[test]
fn a_find_with_its_rules_indentation_edits_only_the_rule() {
    use InvalidReason::*;
    let spec = Spec::fixture("calc");
    let view = fs::read_to_string(flow("calc").join("calc.k")).unwrap();
    let rule = "rule [add]: I1:Int + I2:Int => I1 +Int I2";
    let edited_rule = "rule [add]: I1:Int + I2:Int => I1 -Int I2";
    let start = view.find(rule).unwrap();
    let span = start..start + rule.len();
    let plain = spec
        .resolve_edits(&format!(
            "[[mutation.edit]]\nfind = \"{rule}\"\nreplace = \"{edited_rule}\"\n"
        ))
        .unwrap();
    let anchors = ["", "rule = \"add\"\n", "line = 21\n"];
    for anchor in anchors {
        let resolved = spec
            .resolve_edits(&format!(
                "[[mutation.edit]]\n{anchor}find = \"  {rule}\"\nreplace = \"  {edited_rule}\"\n"
            ))
            .unwrap_or_else(|invalid| panic!("{anchor:?}: {invalid}"));
        let [edit] = resolved.edits.as_slice() else {
            panic!("one edit: {:?}", resolved.edits)
        };
        assert_eq!(edit.range, span, "{anchor:?}");
        assert_eq!(edit.replacement.as_deref(), Some(edited_rule), "{anchor:?}");
        let edited = &resolved.edited_views["calc.k"];
        assert_eq!(edited[..span.start], view[..span.start], "{anchor:?}");
        assert_eq!(
            &edited[edit.edited_range.clone()],
            edited_rule,
            "{anchor:?}"
        );
        assert_eq!(
            edited[edit.edited_range.end..],
            view[span.end..],
            "{anchor:?}"
        );
        // The same edit as the one written without the indentation.
        assert_eq!(resolved.edits, plain.edits, "{anchor:?}");
        assert_eq!(resolved.rules, plain.rules, "{anchor:?}");
    }
    // A replace that changes the layout before `rule` edits text outside the rule.
    for anchor in anchors {
        for replace in [
            format!("    {edited_rule}"),
            format!("\\t {edited_rule}"),
            format!(" {edited_rule}"),
            edited_rule.to_owned(),
            format!("  \\n  {edited_rule}"),
        ] {
            let invalid = expect_invalid(
                spec.resolve_edits(&format!(
                    "[[mutation.edit]]\n{anchor}find = \"  {rule}\"\nreplace = \"{replace}\"\n"
                )),
                Some(0),
                EditOutsideRule,
            );
            assert!(invalid.detail.contains("layout"), "{invalid}");
        }
    }
    // Text other than layout before `rule`, an occurrence over two rules, and layout past the
    // rule's end are outside the rule as before.
    for (anchor, find, replace) in [
        ("", "I2\\n  rule [mul]: I1:Int", "I2\\n  rule [mul]: I2:Int"),
        (
            "rule = \"mul\"\n",
            "I2\\n  rule [mul]: I1:Int",
            "I2\\n  rule [mul]: I2:Int",
        ),
        (
            "",
            "+Int I2\\n  rule [mul]: I1:Int",
            "-Int I2\\n  rule [mul]: I1:Int",
        ),
        (
            "rule = \"add\"\n",
            "+Int I2\\n  rule [mul]: I1:Int",
            "-Int I2\\n  rule [mul]: I1:Int",
        ),
        ("", "+Int I2\\n", "-Int I2\\n"),
        ("rule = \"add\"\n", "+Int I2\\n", "-Int I2\\n"),
    ] {
        let invalid = expect_invalid(
            spec.resolve_edits(&format!(
                "[[mutation.edit]]\n{anchor}find = \"{find}\"\nreplace = \"{replace}\"\n"
            )),
            Some(0),
            EditOutsideRule,
        );
        assert!(!invalid.detail.contains("layout"), "{invalid}");
    }
    // The same with a find that begins with layout: layout after the rule, a second rule, and
    // layout before the end of the previous rule are not the layout before `rule`.
    for anchor in ["", "rule = \"add\"\n", "rule = \"mul\"\n"] {
        for (find, replace) in [
            (format!("  {rule}\\n"), format!("  {edited_rule}\\n")),
            (
                format!("  {rule}\\n  rule [mul]: I1:Int"),
                format!("  {edited_rule}\\n  rule [mul]: I1:Int"),
            ),
            (
                " I2\\n  rule [mul]: I1:Int".to_owned(),
                " I2\\n  rule [mul]: I2:Int".to_owned(),
            ),
        ] {
            let invalid = expect_invalid(
                spec.resolve_edits(&format!(
                    "[[mutation.edit]]\n{anchor}find = \"{find}\"\nreplace = \"{replace}\"\n"
                )),
                Some(0),
                EditOutsideRule,
            );
            assert!(!invalid.detail.contains("layout"), "{invalid}");
        }
    }
}

#[test]
fn an_edit_that_writes_the_text_it_finds_changes_nothing() {
    let spec = Spec::fixture("calc");
    let invalid = expect_invalid(
        spec.resolve_edits(
            "[[mutation.edit]]\nrule = \"add\"\nfind = \"I1 +Int I2\"\nreplace = \"I1 +Int I2\"\n",
        ),
        Some(0),
        InvalidReason::NoChange,
    );
    assert!(invalid.detail.contains("changes nothing"), "{invalid}");
    // With another edit that does change the rule, the no-op edit is still refused by index.
    expect_invalid(
        spec.resolve_edits(
            "[[mutation.edit]]\nrule = \"add\"\nfind = \"=> I1\"\nreplace = \"=> I2\"\n\
             [[mutation.edit]]\nrule = \"add\"\nfind = \"+Int\"\nreplace = \"+Int\"\n",
        ),
        Some(1),
        InvalidReason::NoChange,
    );
}

/// The introduction's story as `krs emit-k` writes it, less its header: `plus`, declared
/// `total`, defined by `plus_zero` and `plus_succ` over the constructors of `Nat`.
const STORY_K: &str = r#"
module KRS-FRAMEWORK
  syntax KItem
  syntax KResult
  syntax KItem ::= KResult
endmodule
module NAT-SYNTAX
  imports KRS-FRAMEWORK
  syntax Nat
  syntax Nat ::= "s" "(" Nat ")" [symbol(natSyntaxSucc), format(%1%2%3%4)]
  syntax Nat ::= "zero" [symbol(natSyntaxZero), format(%1)]
  syntax Nat ::= "plus" "(" Nat "," Nat ")" [symbol(plus), function, total]
endmodule
module NAT
  imports KRS-FRAMEWORK
  imports NAT-SYNTAX
  syntax KItem ::= Nat
  configuration
    <k> $PGM:Nat </k>
  rule plus ( s ( M:Nat ) , N:Nat ) => s ( plus ( M:Nat , N:Nat ) ) [label(nat--plus_succ)]
  rule plus ( zero , N:Nat ) => N:Nat [label(nat--plus_zero)]
endmodule
"#;

/// A `requires` that holds under every valuation of its variables keeps the equation's axiom:
/// `isNat ( N:Nat )` is the membership test of `Nat` applied to a variable that ranges over
/// `Nat`, so the conjunction is the original's (`true`) and the replacement is `plus_succ`
/// itself (kind `valid-condition`, every axiom kept). The sort predicate of a variable written
/// with its sort elsewhere in the rule is valid too, since one variable has one sort, and so is
/// that of a variable the rule writes without any sort, whose loaded sort sort inference gives
/// (`N` in `plus ( s ( M ) , N )` is a `Nat`). Mixed with a deletion the mutant only weakens
/// the specification; `requires false` narrows it; and a predicate of another sort than the
/// variable's is not read as valid (fail closed), so it narrows.
#[test]
fn a_requires_that_holds_everywhere_keeps_the_axiom() {
    use kink_patch::{ClaimSupport, WeakeningKind};
    let dir = scratch("valid-condition");
    write(&dir.join("story.k"), STORY_K);
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"story.k\"\nmain_module = \"NAT\"\nsyntax_module = \"NAT-SYNTAX\"\n",
    );
    let spec = Spec::at(&dir.join("FLOW.toml"));
    let baseline = &spec.loaded.baseline;
    let support = ClaimSupport::new(baseline);
    let requiring = |condition: &str| {
        format!(
            "[[mutation.edit]]\nrule = \"plus_succ\"\nfind = \"s ( plus ( M:Nat , N:Nat ) )\"\n\
             replace = \"s ( plus ( M:Nat , N:Nat ) ) requires {condition}\"\n"
        )
    };
    let delete_zero = "[[mutation.edit]]\nrule = \"plus_zero\"\ndelete = true\n";
    let cases = [
        (
            requiring("isNat ( N:Nat )"),
            vec![WeakeningKind::ValidCondition],
        ),
        (
            requiring("isNat ( N )"),
            vec![WeakeningKind::ValidCondition],
        ),
        (
            requiring("isNat ( M:Nat )"),
            vec![WeakeningKind::ValidCondition],
        ),
        (
            "[[mutation.edit]]\nrule = \"plus_succ\"\n\
             find = \"plus ( s ( M:Nat ) , N:Nat ) => s ( plus ( M:Nat , N:Nat ) )\"\n\
             replace = \"plus ( s ( M ) , N ) => s ( plus ( M , N ) ) requires isNat ( N )\"\n"
                .to_owned(),
            vec![WeakeningKind::ValidCondition],
        ),
        (
            format!("{}{delete_zero}", requiring("isNat ( N:Nat )")),
            vec![WeakeningKind::ValidCondition, WeakeningKind::Deleted],
        ),
        (requiring("false"), vec![WeakeningKind::Narrowed]),
        (
            requiring("isKResult ( N:Nat )"),
            vec![WeakeningKind::Narrowed],
        ),
    ];
    for (edits, kinds) in cases {
        let resolved = spec
            .resolve_edits(&edits)
            .unwrap_or_else(|e| panic!("{edits}: {e}"));
        let weakening = support
            .weakening(baseline, &resolved.patch)
            .unwrap_or_else(|| panic!("{edits} weakens nothing it keeps"));
        let found = weakening
            .equations
            .iter()
            .map(|weakened| weakened.kind)
            .collect::<Vec<_>>();
        assert_eq!(found, kinds, "{edits}");
        assert_eq!(
            weakening.keeps_every_axiom(),
            kinds
                .iter()
                .all(|kind| *kind == WeakeningKind::ValidCondition),
            "{edits}"
        );
    }
}

// ---------------------------------------------------------------------------------------
// Grammar edits (PJ-34): a production, a token, a lexical, priority or associativity
// declaration, addressed by `production`, `line` or `find` and read without parsing a rule.

fn grammar_k() -> &'static str {
    kink_patch::repo::repo_text("kink/testdata/k/grammar.k")
}

/// A specification of one file `name` with `text`, main module `main` and syntax module
/// `<main>-SYNTAX`.
fn grammar_spec(test: &str, name: &str, text: &str, main: &str) -> Spec {
    let dir = scratch(test);
    write(&dir.join(name), text);
    write(
        &dir.join("FLOW.toml"),
        &format!(
            "[spec]\nentry = \"{name}\"\nmain_module = \"{main}\"\nsyntax_module = \"{main}-SYNTAX\"\n"
        ),
    );
    Spec::at(&dir.join("FLOW.toml"))
}

/// Productions whose labels K derives from their literals, with rules that use the literals.
const DERIVED_K: &str = r#"module D-SYNTAX
  imports INT-SYNTAX
  syntax Num = Int
  syntax Exp ::= Int
               | Exp "*" Exp [left]
               > Exp "+" Exp [left]
  syntax Exp ::= "num" Num [symbol(num)]
endmodule

module D
  imports D-SYNTAX
  imports INT
  configuration <k> $PGM:Exp </k>
  rule I1:Int + I2:Int => I1 +Int I2
  rule I1:Int * I2:Int => I1 *Int I2
endmodule
"#;

/// The kind and baseline address of every edit of a patch, an insertion by its module.
fn grammar_shape(resolved: &ResolvedMutation) -> Vec<(&'static str, String)> {
    resolved
        .patch
        .edits()
        .iter()
        .map(|edit| match edit {
            Edit::ReplaceSentence { at, replacement } => (
                kind_name(replacement),
                format!("replace {}#{}", at.module, at.index),
            ),
            Edit::DeleteSentence { at } => ("-", format!("delete {}#{}", at.module, at.index)),
            Edit::InsertSentence {
                position: kink_patch::InsertPosition::ModuleEnd(module),
                sentence,
                ..
            } => (kind_name(sentence), format!("insert {module}")),
            other => panic!("unexpected edit {other:?}"),
        })
        .collect()
}

fn kind_name(sentence: &Sentence) -> &'static str {
    match sentence {
        Sentence::Production { .. } => "production",
        Sentence::SyntaxLexical { .. } => "lexical",
        Sentence::SyntaxPriority { .. } => "priority",
        Sentence::SyntaxAssociativity { .. } => "associativity",
        _ => "other",
    }
}

fn edit_of(anchor: &str, find: &str, replace: &str) -> String {
    format!(
        "[[mutation.edit]]\n{anchor}\nfind = {}\nreplace = {}\n",
        serde_json::to_string(find).unwrap(),
        serde_json::to_string(replace).unwrap()
    )
}

/// The baseline sentence `at` of `spec` with the label of the production it is.
fn production_label(spec: &Spec, at: &SentenceRef) -> Option<String> {
    match spec.sentence(at) {
        Sentence::Production { label, .. } => label.as_ref().map(|l| l.name.clone()),
        _ => None,
    }
}

/// Each kind of grammar sentence is editable by its anchor: a production's literal by its name, a
/// token's regex and a lexical declaration by their text or line, a `>` between groups, a
/// standalone priority declaration, a `[left]` attribute (whose associativity sentence goes, or
/// comes), and the row shows the declaration before and after.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "One table of edits, one per kind of grammar sentence."
)]
fn every_kind_of_grammar_sentence_is_editable() {
    let spec = grammar_spec("grammar-kinds", "grammar.k", grammar_k(), "GRAMMAR");
    let line = |text: &str| {
        1 + grammar_k()[..grammar_k().find(text).unwrap()]
            .matches('\n')
            .count()
    };
    let lexical = line("syntax lexical");
    let neg = line("| \"neg\"");
    let cases: Vec<(String, Vec<(&str, &str)>)> = vec![
        // A production's literal, by its name.
        (
            edit_of("production = \"print\"", "\"print\"", "\"show\""),
            vec![("production", "replace GRAMMAR-SYNTAX#12")],
        ),
        // A token's regex, by its text alone.
        (
            edit_of("", "([.]{Digit}*)?", "([,]{Digit}*)?"),
            vec![("production", "replace GRAMMAR-SYNTAX#1")],
        ),
        // A lexical declaration, by its line.
        (
            edit_of(&format!("line = {lexical}"), "[0-9]", "[0-7]"),
            vec![("lexical", "replace GRAMMAR-SYNTAX#0")],
        ),
        // A `>` between groups becomes `|`: only the declaration's priority sentence changes.
        (
            edit_of("production = \"add\"", "> Exp \"+\"", "| Exp \"+\""),
            vec![("priority", "replace GRAMMAR-SYNTAX#3")],
        ),
        // A standalone priority declaration.
        (
            edit_of("", "syntax priority mul > neg", "syntax priority add > neg"),
            vec![("priority", "replace GRAMMAR-SYNTAX#11")],
        ),
        // `[left]` changed: the production's attribute and its associativity sentence.
        (
            edit_of(
                "production = \"mul\"",
                "[left, symbol(mul)]",
                "[right, symbol(mul)]",
            ),
            vec![
                ("production", "replace GRAMMAR-SYNTAX#6"),
                ("associativity", "replace GRAMMAR-SYNTAX#7"),
            ],
        ),
        // `[left]` removed: its associativity sentence is deleted.
        (
            edit_of("production = \"mul\"", "left, symbol(mul)", "symbol(mul)"),
            vec![
                ("production", "replace GRAMMAR-SYNTAX#6"),
                ("-", "delete GRAMMAR-SYNTAX#7"),
            ],
        ),
        // `[right]` added, by line: an associativity sentence is inserted.
        (
            edit_of(
                &format!("line = {neg}"),
                "[symbol(neg)]",
                "[right, symbol(neg)]",
            ),
            vec![
                ("production", "replace GRAMMAR-SYNTAX#10"),
                ("associativity", "insert GRAMMAR-SYNTAX"),
            ],
        ),
        // A whole declaration deleted.
        (
            format!(
                "[[mutation.edit]]\nline = {}\ndelete = true\n",
                line("syntax priority")
            ),
            vec![("-", "delete GRAMMAR-SYNTAX#11")],
        ),
    ];
    for (edits, expected) in cases {
        let resolved = spec
            .resolve_edits(&edits)
            .unwrap_or_else(|e| panic!("{edits}: {e}"));
        let shape = grammar_shape(&resolved);
        let shape = shape
            .iter()
            .map(|(kind, at)| (*kind, at.as_str()))
            .collect::<Vec<_>>();
        assert_eq!(shape, expected, "{edits}");
        assert!(resolved.is_grammar(), "{edits}");
        assert!(resolved.overlay().is_empty(), "{edits}");
        let [rule] = resolved.rules.as_slice() else {
            panic!("{edits}: one declaration");
        };
        assert_eq!(rule.kind, EditedKind::Grammar);
        // The row shows the declaration as it was and as it is.
        let view = &resolved.edited_views["grammar.k"];
        assert!(grammar_k().contains(&rule.before), "{edits}");
        match &rule.after {
            Some(after) => {
                assert!(view.contains(after.as_str()), "{edits}");
                assert_ne!(after, &rule.before, "{edits}");
            }
            None => assert!(edits.contains("delete = true"), "{edits}"),
        }
        // Run does not judge it yet.
        let refusal = resolved
            .generation(&spec.loaded.baseline)
            .map(|_| ())
            .expect_err("no generation of a grammar mutation");
        assert_eq!(refusal.reason, InvalidReason::GrammarNotRun, "{edits}");
        assert_eq!(refusal.reason.status(), "error");
    }

    // The row of a production names it and shows its whole declaration.
    let resolved = spec
        .resolve_edits(&edit_of("production = \"print\"", "\"print\"", "\"show\""))
        .unwrap();
    let rule = &resolved.rules[0];
    assert_eq!(rule.label.as_deref(), Some("print"));
    assert_eq!(
        (rule.start_line, rule.end_line),
        (
            u32::try_from(line("syntax Stmt")).unwrap(),
            u32::try_from(line("| \"tag\"")).unwrap()
        )
    );
    assert_eq!(
        rule.before,
        "syntax Stmt ::= \"print\" Exp \";\" [symbol(print)]\n                | \"tag\" Tag [symbol(tag)]"
    );
    assert_eq!(
        rule.after.as_deref(),
        Some(
            "syntax Stmt ::= \"show\" Exp \";\" [symbol(print)]\n                | \"tag\" Tag [symbol(tag)]"
        )
    );
    // The edited production keeps its label: the rules' terms name it.
    let Edit::ReplaceSentence { at, replacement } = &resolved.patch.edits()[0] else {
        panic!("a replacement");
    };
    let Sentence::Production { label, items, .. } = replacement else {
        panic!("a production");
    };
    assert_eq!(label.as_ref().map(|l| l.name.as_str()), Some("print"));
    assert_eq!(production_label(&spec, at).as_deref(), Some("print"));
    assert!(format!("{items:?}").contains("show"), "{items:?}");
}

/// A production whose label K derives from its literals keeps the baseline's label (the rules'
/// terms use it), and so do its declaration's priority and associativity tags; the edited load,
/// which would parse the rules under the edited grammar, does not even load.
#[test]
fn a_derived_label_is_kept_and_rules_keep_their_terms() {
    let spec = grammar_spec("grammar-derived", "d.k", DERIVED_K, "D");
    let resolved = spec
        .resolve_edits(&edit_of("", "\"+\"", "\"plus\""))
        .unwrap();
    // Only the production changes: its associativity and the priority name it as before.
    assert_eq!(
        grammar_shape(&resolved),
        [("production", "replace D-SYNTAX#5".to_owned())]
    );
    let Edit::ReplaceSentence { at, replacement } = &resolved.patch.edits()[0] else {
        panic!("a replacement");
    };
    let Sentence::Production { label, .. } = replacement else {
        panic!("a production");
    };
    assert_eq!(
        label.as_ref().map(|l| l.name.clone()),
        production_label(&spec, at)
    );
    assert_eq!(
        label.as_ref().map(|l| l.name.as_str()),
        Some("_+__D-SYNTAX_Exp_Exp_Exp")
    );
    // The text edit as an edited load: the rule `I1:Int + I2:Int` no longer parses.
    let mut overlay = BTreeMap::new();
    overlay.insert("d.k".to_owned(), resolved.edited_views["d.k"].clone());
    assert!(load_source_with_overlay(&corpus_source(&spec.manifest), &overlay).is_err());
    // A derived label another production has is refused.
    expect_invalid(
        spec.resolve_edits(&edit_of("", "\"+\"", "\"*\"")),
        Some(0),
        InvalidReason::StructureChanged,
    );
    // A sort synonym the load resolves after lowering: the outer reading is not the loaded one.
    expect_invalid(
        spec.resolve_edits(&edit_of("production = \"num\"", "\"num\"", "\"n\"")),
        Some(0),
        InvalidReason::UnreadDeclaration,
    );
}

/// Grammar edits that do not resolve: each reason with its producing edit.
#[test]
fn grammar_edits_that_do_not_resolve() {
    use InvalidReason::*;
    let spec = grammar_spec("grammar-refusals", "grammar.k", grammar_k(), "GRAMMAR");
    let line = |text: &str| {
        1 + grammar_k()[..grammar_k().find(text).unwrap()]
            .matches('\n')
            .count()
    };
    let cases: Vec<(String, InvalidReason)> = vec![
        // A priority cycle: mul > neg in the block, neg > mul here.
        (
            edit_of("", "syntax priority mul > neg", "syntax priority neg > mul"),
            NoProgramParser,
        ),
        // An invalid regex.
        (edit_of("", "[0-9]", "[0-9"), NoProgramParser),
        // A declared symbol is the constructor's name.
        (
            edit_of("production = \"print\"", "symbol(print)", "symbol(show)"),
            LabelChanged,
        ),
        // A tag a priority declaration names is no longer declared.
        (
            edit_of("production = \"mul\"", "symbol(mul)", "symbol(times)"),
            EditedLoadFailed,
        ),
        // Layout only.
        (
            edit_of("production = \"print\"", "\"print\" Exp", "\"print\"  Exp"),
            NoChange,
        ),
        // Text that does not parse.
        (
            edit_of("production = \"print\"", "\"print\"", "\"print"),
            EditedLoadFailed,
        ),
        // A text that writes a second declaration.
        (
            edit_of(
                "production = \"tag\"",
                "[symbol(tag)]",
                "[symbol(tag)]\n  syntax Other",
            ),
            StructureChanged,
        ),
        // `delete = true` of a declaration of several productions.
        (
            "[[mutation.edit]]\nproduction = \"neg\"\ndelete = true\n".into(),
            StructureChanged,
        ),
        // A name no production has, and a sort declaration.
        (edit_of("production = \"times\"", "a", "b"), UnknownLabel),
        (
            edit_of(&format!("line = {}", line("syntax Note")), "Note", "Notes"),
            NonRuleSentence,
        ),
        // `find` outside the production's declaration.
        (
            edit_of("production = \"print\"", "syntax priority", "syntax left"),
            EditOutsideRule,
        ),
        // A line in another declaration than the production's.
        (
            edit_of(
                &format!("production = \"mul\"\nline = {}", line("syntax Stmt")),
                "a",
                "b",
            ),
            AddressMismatch,
        ),
        // A rule edited beside a grammar declaration is parsed under the mutant's grammar
        // (PJ-35), where `print` is no longer a literal.
        (
            format!(
                "{}{}",
                edit_of("rule = \"run\"", ".K", "print 1 ;"),
                edit_of("production = \"print\"", "\"print\"", "\"show\"")
            ),
            EditedLoadFailed,
        ),
        // Two edits of one declaration that overlap.
        (
            format!(
                "{}{}",
                edit_of("production = \"print\"", "\"print\" Exp", "\"show\" Exp"),
                edit_of("production = \"tag\"", "Exp \";\"", "Exp \",\"")
            ),
            OverlappingEdits,
        ),
    ];
    for (edits, reason) in cases {
        let result = spec.resolve_edits(&edits);
        match result {
            Ok(resolved) => panic!(
                "{edits}: expected {reason:?}, got {:?}",
                grammar_shape(&resolved)
            ),
            Err(invalid) => {
                assert_eq!(invalid.reason, reason, "{edits}: {invalid}");
                assert!(!invalid.detail.is_empty(), "{edits}");
            }
        }
    }
    // Decoding: `rule` and `production` exclude each other.
    let error = MutationList::decode(
        "[[mutation]]\nid = \"m\"\nmisunderstanding = \"m\"\n[[mutation.edit]]\nrule = \"run\"\nproduction = \"print\"\nfind = \"a\"\nreplace = \"b\"\n",
    )
    .unwrap_err();
    assert!(error.message.contains("not both"), "{}", error.message);
}

/// The KRS emission: a production is named by the symbol KRS derives from its item, and a literal
/// the rules use is editable (an edited load would reparse the rules); a Markdown specification's
/// grammar edit is K text, as a rule edit's is; calc's `left:` group by line, and its bracket.
#[test]
fn a_krs_production_and_a_markdown_production_are_editable() {
    let story = kink_patch::repo::repo_text("docs-site/story/plus/kink/definition.k");
    let spec = grammar_spec("grammar-krs", "definition.k", story, "NAT");
    let resolved = spec
        .resolve_edits(&edit_of("production = \"natSyntaxSucc\"", "\"s\"", "\"t\""))
        .unwrap();
    assert_eq!(
        grammar_shape(&resolved),
        [("production", "replace NAT-SYNTAX#1".to_owned())]
    );
    assert_eq!(resolved.rules[0].label.as_deref(), Some("natSyntaxSucc"));
    let mut overlay = BTreeMap::new();
    overlay.insert(
        "definition.k".to_owned(),
        resolved.edited_views["definition.k"].clone(),
    );
    assert!(load_source_with_overlay(&corpus_source(&spec.manifest), &overlay).is_err());

    let markdown = Spec::fixture("markdown");
    let resolved = markdown
        .resolve_edits(&edit_of("production = \"inc\"", "\"inc\"", "\"incr\""))
        .unwrap();
    let rule = &resolved.rules[0];
    assert_eq!(rule.label.as_deref(), Some("inc"));
    assert!(
        rule.before.starts_with("syntax Exp ::= Int"),
        "{}",
        rule.before
    );
    assert!(
        rule.after.as_deref().unwrap().contains("\"incr\" Exp"),
        "{rule:?}"
    );
    assert!(!resolved.edited_views["spec.md"].contains("```"));

    let calc = Spec::fixture("calc");
    // calc.k line 10: `> left:` before `+`.
    let resolved = calc
        .resolve_edits(&edit_of(
            "line = 10",
            "left:\n                 Exp \"+\"",
            "right:\n                 Exp \"+\"",
        ))
        .unwrap();
    assert_eq!(
        grammar_shape(&resolved),
        [("associativity", "replace CALC-SYNTAX#5".to_owned())]
    );
    // A bracket made a production: its label and the priority tags follow.
    let resolved = calc
        .resolve_edits(&edit_of("", "[bracket]", "[strict]"))
        .unwrap();
    assert!(resolved.is_grammar());
}

/// Tags resolve across files: a priority declaration of one file names a group a production of
/// another file declares; each file's declarations are editable, and an edit of one file that
/// leaves the other's tag undeclared is refused.
#[test]
fn grammar_edits_read_the_tags_of_every_file() {
    let dir = scratch("grammar-two-files");
    write(
        &dir.join("lib.k"),
        "module LIB-SYNTAX\n  imports INT-SYNTAX\n  syntax Exp ::= Int\n               | Exp \"*\" Exp [symbol(mul), group(mulg)]\n               | Exp \"+\" Exp [symbol(add)]\nendmodule\n",
    );
    write(
        &dir.join("main.k"),
        "requires \"lib.k\"\n\nmodule MAIN-SYNTAX\n  imports LIB-SYNTAX\n  syntax priority mulg > add\nendmodule\n\nmodule MAIN\n  imports MAIN-SYNTAX\n  imports INT\n  configuration <k> $PGM:Exp </k>\n  rule [add]: I1:Int + I2:Int => I1 +Int I2\nendmodule\n",
    );
    write(
        &dir.join("FLOW.toml"),
        "[spec]\nentry = \"main.k\"\nmain_module = \"MAIN\"\nsyntax_module = \"MAIN-SYNTAX\"\n",
    );
    let spec = Spec::at(&dir.join("FLOW.toml"));
    // The other file's priority declaration still names `mulg`.
    let resolved = spec
        .resolve_edits(&edit_of(
            "production = \"mul\"\nfile = \"lib.k\"",
            "\"*\"",
            "\"x\"",
        ))
        .unwrap();
    assert_eq!(
        grammar_shape(&resolved),
        [("production", "replace LIB-SYNTAX#1".to_owned())]
    );
    // The priority declaration reads the group of the other file.
    let resolved = spec
        .resolve_edits(&edit_of("file = \"main.k\"", "mulg > add", "add > mulg"))
        .unwrap();
    assert_eq!(
        grammar_shape(&resolved),
        [("priority", "replace MAIN-SYNTAX#0".to_owned())]
    );
    // The group gone, the other file's declaration names no production.
    expect_invalid(
        spec.resolve_edits(&edit_of("production = \"mul\"", ", group(mulg)", "")),
        Some(0),
        InvalidReason::EditedLoadFailed,
    );
    // A configuration's cell production is not a grammar declaration's.
    expect_invalid(
        spec.resolve_edits(&edit_of("production = \"<k>\"", "k", "j")),
        Some(0),
        InvalidReason::NonRuleSentence,
    );
}
