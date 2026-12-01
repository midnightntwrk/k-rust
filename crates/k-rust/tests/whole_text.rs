//! The whole-text refusal (`k_rust::whole_text`, k-rust-a8's rule of 2026-12-02): a sentence of
//! the text's own that could leave it no model and that krust does not decide makes the answer a
//! refusal naming it, in both modes, never the run's finals. Each form is pinned on the native
//! controls whose end is that no model, beside a contrast that differs only in the sentence being
//! one krust decides, whose finals stand.

use std::fs;
use std::path::{Path, PathBuf};

use k_rust::backend::ReadingModeArg;
use k_rust::direct_answer::{
    Budget, DirectAnswer, DirectRecord, direct_record, direct_record_unrefused, tickets,
};
use k_rust::k_rust_backend::definition::BackendDefinition;
use k_rust::kore::parser::parse_definition;
use k_rust::whole_text::{UndecidedForm, UndecidedSentence, undecided_sentences};

const BUDGET: Budget = Budget {
    max_depth: 100_000,
    max_breadth: 1_000,
};

#[path = "support/kore_root.rs"]
mod kore_root;

/// The three inputs of a case document `kore-k.toml`: DEF, PGM and MODULE.
fn case_inputs(document: &Path) -> (String, String, String) {
    let directory = document.parent().unwrap();
    let case: toml::Table = fs::read_to_string(document).unwrap().parse().unwrap();
    let inputs = case["inputs"].as_table().unwrap();
    let text = |name: &str| match &inputs[name] {
        toml::Value::String(text) => text.clone(),
        toml::Value::Table(file) => {
            fs::read_to_string(directory.join(file["$file"].as_str().unwrap())).unwrap()
        }
        other => panic!("{}: input {name} is {other}", document.display()),
    };
    (text("DEF"), text("PGM"), text("MODULE"))
}

fn control(name: &str) -> (String, String, String) {
    case_inputs(
        &kore_root::kore_root()
            .join("native/controls")
            .join(name)
            .join("kore-k.toml"),
    )
}

fn found(definition: &str, module: &str) -> Vec<UndecidedSentence> {
    let parsed = parse_definition(definition).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, module).unwrap();
    undecided_sentences(&parsed, module, &loaded)
}

fn record(inputs: &(String, String, String), mode: ReadingModeArg) -> DirectRecord {
    let (definition, start, module) = inputs;
    direct_record(definition, module, start, BUDGET, mode).unwrap()
}

/// The control refuses with `ticket` in both modes, finding a sentence of `form`; the cause: the
/// same run without the refusal gives its finals in the default mode.
fn refuses(name: &str, form: UndecidedForm, ticket: &str) {
    let inputs = control(name);
    let forms: Vec<UndecidedForm> = found(&inputs.0, &inputs.2)
        .into_iter()
        .map(|found| found.form)
        .collect();
    assert!(forms.contains(&form), "{name}: found {forms:?}");
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(&inputs, mode).answer {
            DirectAnswer::Unsupported { ticket: given, .. } => {
                assert_eq!(given, ticket, "{name} in {mode:?}");
            }
            other => panic!("{name} in {mode:?}: {other:?}"),
        }
    }
    let (definition, start, module) = &inputs;
    let unrefused = direct_record_unrefused(
        definition,
        module,
        start,
        BUDGET,
        ReadingModeArg::Default,
        &[] as &[&str],
    )
    .unwrap();
    assert!(
        matches!(unrefused.answer, DirectAnswer::Finals(_)),
        "{name} without the refusal: {:?}",
        unrefused.answer
    );
}

/// The control's text holds no sentence of a refused form, and its default run gives finals.
fn finals_stand(name: &str) {
    let inputs = control(name);
    let refused: Vec<UndecidedSentence> = found(&inputs.0, &inputs.2)
        .into_iter()
        .filter(|found| found.form.refuses())
        .collect();
    assert!(refused.is_empty(), "{name}: {refused:?}");
    let answer = record(&inputs, ReadingModeArg::Default).answer;
    assert!(
        matches!(answer, DirectAnswer::Finals(_)),
        "{name}: {answer:?}"
    );
}

/// A BOOL hook's own sentence false of the hook (or(b, true) = b), whether the run applies or
/// (c1840, c2205) or not (c4053): the critical-pair check does not join it with BOOL.or's written
/// meaning, so krust does not decide it.
#[test]
fn a_hook_sentence_false_of_the_hook_is_refused_in_both_modes() {
    for name in [
        "c1840-hookeqb-t340-bool-eq-false",
        "c2205-worseev-t340-nomodel-beside-ticket",
        "c4053-audit4-t340-bool-eq-false-unapplied",
    ] {
        refuses(name, UndecidedForm::HookNotJoined, tickets::HOOK_SENTENCE);
    }
}

/// The contrast: the sentence true of the hook (or(b, true) = true) joins with the hook's
/// written meaning, so it is decided and the finals stand.
#[test]
fn a_hook_sentence_true_of_the_hook_leaves_the_finals() {
    finals_stand("c1841-hookeqb-t193-bool-eq-true");
}

/// A hook pair not joined at an equation ranked below another of its symbol (c1994: and(_, _) =
/// false at priority 50 beside and(true, Y) = Y at 40) is measured, not refused: the pair reads
/// the written form, which the priority restricts, so the end's finals c(true) stand. The cause:
/// the form found is the ranked one, not the refused one.
#[test]
fn an_unjoined_hook_equation_ranked_below_another_leaves_the_finals() {
    let name = "c1994-kdrankbool-hook-eq-ranked";
    let inputs = control(name);
    let forms: Vec<UndecidedForm> = found(&inputs.0, &inputs.2)
        .into_iter()
        .map(|found| found.form)
        .collect();
    assert!(
        forms.contains(&UndecidedForm::HookNotJoinedRanked),
        "{forms:?}"
    );
    assert!(!forms.contains(&UndecidedForm::HookNotJoined), "{forms:?}");
    finals_stand(name);
}

/// LIST sentences of the text's own carrying `unit{}()` or `assoc{}()` that are none of the laws
/// the hook gives (right side the unit, or the variables permuted): the load does not read them.
#[test]
fn a_collection_sentence_of_no_laws_form_is_refused_in_both_modes() {
    for name in [
        "c1619-hookeqc-t34-list-unit-false-kept",
        "c1621-hookeqc2-t34-list-unit-left-false-kept",
        "c1622-hookeqc2-t34-list-assoc-permuted-kept",
    ] {
        refuses(
            name,
            UndecidedForm::CollectionLaw,
            tickets::COLLECTION_SENTENCE,
        );
    }
}

/// The contrast: the laws themselves (unit, associativity) written by the text are the hook's,
/// decided by their form, and the finals stand.
#[test]
fn a_collection_law_of_the_hooks_form_leaves_the_finals() {
    finals_stand("c1617-hookeqc-t34-list-order-eqs");
}

/// A no-junk sentence of two generators beside a third constant written apart from both: whether
/// the generators supply the elements is a count krust does not make.
#[test]
fn a_no_junk_sentence_beside_a_symbol_apart_from_its_generators_is_refused() {
    for name in [
        "c3573-condnfnarrow2-nojunk-three-apart-nomodel",
        "c3982-condnfgaps-ng-nojunk-three-apart-nomodel",
    ] {
        refuses(name, UndecidedForm::NoJunkApart, tickets::NOJUNK_COUNT);
    }
}

/// The contrast: c3570, the text c3573 is built from (c3573 drops its two no-junk sentences and
/// adds the sort D), whose no-junk sentences leave no symbol written apart from their generators;
/// its finals stand. It differs from c3573 in more than the cause, so it shows only that the
/// detector is silent on a no-junk text of that family.
#[test]
fn a_no_junk_sentence_listing_every_symbol_leaves_the_finals() {
    finals_stand("c3570-condnfnarrow-cell-nojunk-apart-splits");
}

/// The measurement a8 decides the forms' application from: every case of the catalogue whose text
/// holds a sentence the detector finds, with the forms found, the answers of both modes without
/// the refusal, and the end its `end.toml` states. Written to the file `NMREFUSE_TABLE` names.
#[test]
#[ignore = "a measurement over the whole catalogue, run by hand"]
fn measure_the_undecided_sentences_over_the_catalogue() {
    let root = kore_root::kore_root();
    let mut documents: Vec<PathBuf> = Vec::new();
    for family in ["native/controls", "cases", "texts"] {
        let Ok(entries) = fs::read_dir(root.join(family)) else {
            continue;
        };
        for entry in entries.flatten() {
            let document = entry.path().join("kore-k.toml");
            if document.exists() {
                documents.push(document);
            }
        }
    }
    documents.sort();
    let mut rows = vec![
        "| case | forms found | default (unrefused) | strict (unrefused) | end.toml end |"
            .to_owned(),
        "|---|---|---|---|---|".to_owned(),
    ];
    let mut scanned = 0;
    for document in &documents {
        let (definition, start, module) = case_inputs(document);
        let Ok(parsed) = parse_definition(&definition) else {
            continue;
        };
        let Ok(loaded) = BackendDefinition::internalize(&parsed, &module) else {
            continue;
        };
        scanned += 1;
        let hits = undecided_sentences(&parsed, &module, &loaded);
        if hits.is_empty() {
            continue;
        }
        let mut forms: Vec<&str> = hits.iter().map(|hit| hit.form.name()).collect();
        forms.dedup();
        let answer = |mode| match direct_record_unrefused(
            &definition,
            &module,
            &start,
            BUDGET,
            mode,
            &[] as &[&str],
        ) {
            Ok(record) => summary(&record.answer),
            Err(failure) => format!("failure: {failure:?}"),
        };
        let end = fs::read_to_string(document.parent().unwrap().join("end.toml"))
            .ok()
            .and_then(|text| text.parse::<toml::Table>().ok())
            .and_then(|table| table.get("end").cloned())
            .map(|end| end.to_string().replace('\n', " "))
            .unwrap_or_else(|| "-".to_owned());
        let case = document
            .parent()
            .unwrap()
            .strip_prefix(&root)
            .unwrap()
            .display()
            .to_string();
        rows.push(format!(
            "| {case} | {} | {} | {} | {end} |",
            forms.join(", "),
            answer(ReadingModeArg::Default),
            answer(ReadingModeArg::Strict),
        ));
    }
    rows.push(String::new());
    rows.push(format!(
        "{} case documents, {scanned} loaded, {} with a sentence found.",
        documents.len(),
        rows.len() - 3
    ));
    let path = std::env::var("NMREFUSE_TABLE").expect("NMREFUSE_TABLE names the output file");
    fs::write(path, rows.join("\n") + "\n").unwrap();
}

fn summary(answer: &DirectAnswer) -> String {
    match answer {
        DirectAnswer::Finals(finals) => format!("finals ({})", finals.len()),
        DirectAnswer::Refused { entry, .. } => format!("refused({entry})"),
        DirectAnswer::Unsupported { ticket, .. } => format!("unsupported({ticket})"),
        DirectAnswer::Exhausted { .. } => "exhausted".to_owned(),
        DirectAnswer::NoModel { entries, .. } => format!("nomodel({entries:?})"),
        DirectAnswer::CouldNotApply { parameter, .. } => format!("could-not-apply({parameter})"),
        DirectAnswer::Unwritable { .. } => "unwritable".to_owned(),
        DirectAnswer::Undetermined { entry, .. } => format!("undetermined({entry})"),
    }
}
