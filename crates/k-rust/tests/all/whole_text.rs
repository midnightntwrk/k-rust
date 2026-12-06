//! The whole-text refusal (`k_rust::whole_text`, k-rust-a8's rule of 2026-12-02): a sentence of
//! the text's own that could leave it no model and that krust does not decide makes the answer a
//! refusal naming it, in both modes, never the run's finals. Each form is pinned on the native
//! controls whose end is that no model, beside a contrast that differs only in the sentence being
//! one krust decides, whose finals stand.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use k_rust::backend::ReadingModeArg;
use k_rust::direct_answer::{
    Budget, DirectAnswer, DirectRecord, direct_record, direct_record_under,
    direct_record_unrefused, tickets,
};
use k_rust::k_rust_backend::definedness::{
    CeilEquationUnread, ValueNotShown, ceil_equation_unread,
};
use k_rust::k_rust_backend::definition::BackendDefinition;
use k_rust::k_rust_backend::open_point::{OpenPoint, ReadingMode};
use k_rust::kore::ast::{Attributes, Definition, Pattern, Sentence, Sort, Symbol};
use k_rust::kore::parser::{parse_definition, parse_pattern};
use k_rust::kore::printer::Printer;
use k_rust::kore::query::{attribute_string, cell_collection_sort, library_collection_sort};
use k_rust::kore::unit_law;
use k_rust::whole_text::{
    ConventionLaw, ExistenceDecision, LawSpelling, UndecidedForm, UndecidedSentence,
    ValueCountReadings, existence_census, existence_decision, hook_silence, read_sentences,
    reading_id, undecided_existence_causes, undecided_sentences, unread_ceil_axiom,
};

const BUDGET: Budget = Budget {
    max_depth: 100_000,
    max_breadth: 1_000,
};

#[path = "../support/hook_condition_open.rs"]
mod hook_condition_open;
#[path = "../support/kore_root.rs"]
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

/// `inputs` refuse with `ticket` in both modes, finding a sentence of `form` that is not decided
/// false; the cause: the same run without the refusal gives its finals in the default mode.
fn refuses_inputs(
    name: &str,
    inputs: &(String, String, String),
    form: UndecidedForm,
    ticket: &str,
) {
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(sentences.decided_false.is_empty(), "{name}: {sentences:?}");
    assert!(
        sentences.undecided.iter().any(|found| found.form == form),
        "{name}: {sentences:?}"
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(inputs, mode).answer {
            DirectAnswer::Unsupported { ticket: given, .. } => {
                assert_eq!(given, ticket, "{name} in {mode:?}");
            }
            other => panic!("{name} in {mode:?}: {other:?}"),
        }
    }
    let (definition, start, module) = inputs;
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

/// The entries the control's `end.toml` ends in `nomodel` of.
fn end_no_model(name: &str) -> BTreeSet<String> {
    let end: toml::Table = fs::read_to_string(
        kore_root::kore_root()
            .join("native/controls")
            .join(name)
            .join("end.toml"),
    )
    .unwrap()
    .parse()
    .unwrap();
    let ends = end["end"].as_array().unwrap();
    let [only] = ends.as_slice() else {
        panic!("{name}: {ends:?}");
    };
    only["nomodel"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| entry.as_str().unwrap().to_owned())
        .collect()
}

/// `inputs` answer `nomodel` of `entries` in both modes, a sentence of `form` decided false of
/// every model naming them; the cause: without the whole-text step the default run gives finals.
fn answers_no_model(
    context: &str,
    inputs: &(String, String, String),
    form: UndecidedForm,
    entries: &BTreeSet<String>,
) {
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(
        sentences
            .decided_false
            .iter()
            .any(|found| found.form == form && entries.contains(found.entry)),
        "{context}: {sentences:?}"
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(inputs, mode).answer {
            DirectAnswer::NoModel { entries: given, .. } => {
                let given: BTreeSet<String> =
                    given.iter().map(|entry| (*entry).to_owned()).collect();
                assert_eq!(&given, entries, "{context} in {mode:?}");
            }
            other => panic!("{context} in {mode:?}: {other:?}"),
        }
    }
    let (definition, start, module) = inputs;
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
        "{context} without the whole-text step: {:?}",
        unrefused.answer
    );
}

/// kk:t400-ctor-functional's decided default, as a record's reading id.
const ONE_VALUE_ID: &str = "kk:t400-ctor-functional#one-value";

/// `inputs` answer as a no model resting on an element only kk:t400-ctor-functional's reader's
/// test gives (t836's naming line, 2026-12-05; a8's OVLTOP-4d ruling 2): a sentence of `form` is
/// decided false recording that entry's value count; the default run answers `nomodel` of
/// `entries`, t400 not among them, recording [`ONE_VALUE_ID`]; the strict run, naming no reading
/// of constructor-term-value-count, stops open there (`unsupported`, the strict stop's ticket),
/// recording nothing; a run naming `one-value` answers the default's no model in either mode.
/// The cause, where `cause`: without the whole-text step the default run gives finals.
fn answers_value_count_no_model(
    context: &str,
    inputs: &(String, String, String),
    form: UndecidedForm,
    entries: &BTreeSet<String>,
) {
    answers_value_count_no_model_with(context, inputs, form, entries, true);
}

/// [`answers_value_count_no_model`], checking its cause only where `cause`.
fn answers_value_count_no_model_with(
    context: &str,
    inputs: &(String, String, String),
    form: UndecidedForm,
    entries: &BTreeSet<String>,
    cause: bool,
) {
    assert!(!entries.contains("kk:t400-ctor-functional"), "{context}");
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(
        sentences
            .decided_false
            .iter()
            .any(|found| found.form == form
                && found.value_count_recorded()
                && entries.contains(found.entry)),
        "{context}: {sentences:?}"
    );
    let (definition, start, module) = inputs;
    for (mode, named) in [
        (ReadingModeArg::Default, &[] as &[&str]),
        (ReadingModeArg::Default, &[ONE_VALUE_ID]),
        (ReadingModeArg::Strict, &[ONE_VALUE_ID]),
    ] {
        let record = direct_record_under(definition, module, start, BUDGET, mode, named).unwrap();
        match &record.answer {
            DirectAnswer::NoModel { entries: given, .. } => {
                let given: BTreeSet<String> =
                    given.iter().map(|entry| (*entry).to_owned()).collect();
                assert_eq!(&given, entries, "{context} in {mode:?} naming {named:?}");
            }
            other => panic!("{context} in {mode:?} naming {named:?}: {other:?}"),
        }
        assert_eq!(
            record.readings,
            [ONE_VALUE_ID],
            "{context} in {mode:?} naming {named:?}"
        );
    }
    let strict = record(inputs, ReadingModeArg::Strict);
    assert!(
        matches!(&strict.answer, DirectAnswer::Unsupported { ticket, cause }
            if *ticket == tickets::STRICT_STOP && cause.contains("constructor-term-value-count"))
            && strict.readings.is_empty(),
        "{context} in Strict: {strict:?}"
    );
    if !cause {
        return;
    }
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
        "{context} without the whole-text step: {:?}",
        unrefused.answer
    );
}

/// The ids of a `nomodel` answer, `None` for any other answer.
fn no_model_ids<K>(answer: &DirectAnswer<K>) -> Option<BTreeSet<String>> {
    match answer {
        DirectAnswer::NoModel { entries, .. } => {
            Some(entries.iter().map(|entry| (*entry).to_owned()).collect())
        }
        _ => None,
    }
}

/// The set of `ids`, as [`no_model_ids`] gives them.
fn ids(ids: &[&str]) -> Option<BTreeSet<String>> {
    Some(ids.iter().map(|id| (*id).to_owned()).collect())
}

const T190: &str = "kk:t190-eq-ens-total";
const T465: &str = "kk:t465-total-with-function";
const T836: &str = "kk:t836-written-facts-no-denotation";

/// The control answers its `end.toml`'s `nomodel` ([`answers_no_model`]).
fn control_answers_no_model(name: &str, form: UndecidedForm) {
    answers_no_model(name, &control(name), form, &end_no_model(name));
}

/// The control's inputs with its text changed by `edit` on the parsed text, printed back.
fn edited(name: &str, edit: impl FnOnce(&mut Definition)) -> (String, String, String) {
    let (definition, start, module) = control(name);
    let mut parsed = parse_definition(&definition).unwrap();
    edit(&mut parsed);
    (Printer::compact().print_definition(&parsed), start, module)
}

/// The axioms of `definition` whose pattern `drop` accepts removed; there are `count` of them.
fn remove_axioms(definition: &mut Definition, count: usize, drop: impl Fn(&Pattern) -> bool) {
    let mut removed = 0;
    for module in &mut definition.modules {
        module.sentences.retain(|sentence| match sentence {
            Sentence::Axiom { pattern, .. } if drop(pattern) => {
                removed += 1;
                false
            }
            _ => true,
        });
    }
    assert_eq!(removed, count);
}

/// A BOOL hook's own sentence false of the hook (or(b, true) = b), whether the run applies or
/// (c1840, c2205) or not (c4053): its pair with BOOL.or's written meaning reaches false and true
/// at the ground or(false, true), where both surely apply, so the text has no model
/// (kk:t340-hook-eq-values), in both modes.
#[test]
fn a_hook_sentence_shown_false_of_the_hook_answers_no_model() {
    for name in [
        "c1840-hookeqb-t340-bool-eq-false",
        "c2205-worseev-t340-nomodel-beside-ticket",
        "c4053-audit4-t340-bool-eq-false-unapplied",
    ] {
        control_answers_no_model(name, UndecidedForm::HookNotJoined);
    }
}

/// The contrast: c1840's text with only its sentence's right side changed from `b` to `h(b)`, `h`
/// a function at B the text declares with no sentence: or(b, true) = h(b) is false of the hook
/// only where `h(b)` is not true, which nothing states, so the pair with BOOL.or's meaning reaches
/// no two values shown different. The sentence is found and not decided, and the run refuses
/// with the hook sentence's ticket in both modes.
#[test]
fn a_hook_sentence_not_shown_false_is_refused() {
    let name = "c1840-hookeqb-t340-bool-eq-false";
    let inputs = edited(name, |definition| {
        let module = &mut definition.modules[0];
        let bool_sort = Sort::Application {
            name: "SortB".to_owned(),
            arguments: Vec::new(),
        };
        let mut changed = 0;
        for sentence in &mut module.sentences {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let Pattern::Implies { right, .. } = pattern.as_mut() else {
                continue;
            };
            let Pattern::Equals { right: value, .. } = right.as_mut() else {
                continue;
            };
            let Pattern::And { arguments, .. } = value.as_mut() else {
                continue;
            };
            let variable = arguments[0].clone();
            assert!(matches!(variable, Pattern::Variable(_)), "{variable:?}");
            arguments[0] = Pattern::Application {
                symbol: Symbol {
                    name: "Lblh".to_owned(),
                    sort_parameters: Vec::new(),
                },
                arguments: vec![variable],
            };
            changed += 1;
        }
        assert_eq!(changed, 1);
        module.sentences.insert(
            0,
            Sentence::SymbolDeclaration {
                hooked: false,
                symbol: Symbol {
                    name: "Lblh".to_owned(),
                    sort_parameters: Vec::new(),
                },
                argument_sorts: vec![bool_sort.clone()],
                result_sort: bool_sort,
                attributes: Attributes(vec![Pattern::Application {
                    symbol: Symbol {
                        name: "function".to_owned(),
                        sort_parameters: Vec::new(),
                    },
                    arguments: Vec::new(),
                }]),
            },
        );
    });
    refuses_inputs(
        name,
        &inputs,
        UndecidedForm::HookNotJoined,
        tickets::HOOK_SENTENCE,
    );
}

/// A hook pair the load's check leaves unjoined is its own form by its reason: a join that ran
/// out of its budget shows nothing about the hook's values, so it is `hook-join-budget`, never
/// decided false and no load refusal (k-rust-a8's ruling of 2026-12-03 on load findings), and so
/// is a pair whose sides differ under a condition the check neither refutes nor shows to hold
/// (`hook-condition-open`, a8's ruling of 2026-12-03 on CLIREDS-3's question 1). Each leaves the
/// equation not shown to hold, so each refuses a run with the hook sentence's ticket, as the
/// `DifferentResults` form does, also behind an uninhabited sort (a8's ruling of 2026-12-03, lane
/// HOOKTICKET); a pair with no hook is no hook form. The contrast with the same ticket that does
/// not refuse is the simplification equation at a hook, which a8's ruling of 2026-12-02 (NMREFUSE,
/// its (3)) keeps measured.
#[test]
fn a_hook_pair_not_shown_for_its_budget_keeps_its_form_and_refuses_the_run() {
    use k_rust::k_rust_backend::confluence::UnjoinedReason;
    use k_rust::whole_text::unjoined_hook_form;
    let uninhabited = |reason| UnjoinedReason::UninhabitedSort {
        sort: "SortS".into(),
        reason: Box::new(reason),
    };
    for (reason, form) in [
        (UnjoinedReason::JoinBudget, UndecidedForm::HookJoinBudget),
        (
            uninhabited(UnjoinedReason::JoinBudget),
            UndecidedForm::HookJoinBudget,
        ),
        (
            UnjoinedReason::ConditionOpen,
            UndecidedForm::HookConditionOpen,
        ),
        (
            uninhabited(UnjoinedReason::ConditionOpen),
            UndecidedForm::HookConditionOpen,
        ),
        (
            UnjoinedReason::DifferentResults,
            UndecidedForm::HookNotJoined,
        ),
        (
            uninhabited(UnjoinedReason::DifferentResults),
            UndecidedForm::HookNotJoined,
        ),
    ] {
        let found = unjoined_hook_form(&reason, true, false);
        assert_eq!(found, Some(form), "{reason:?}");
        assert!(form.refuses(), "{reason:?}");
        assert_eq!(form.ticket(), tickets::HOOK_SENTENCE, "{reason:?}");
    }
    assert!(UndecidedForm::HookNotJoinedRanked.refuses());
    assert!(!UndecidedForm::HookNeverPaired.refuses());
    assert_eq!(
        UndecidedForm::HookNeverPaired.ticket(),
        tickets::HOOK_SENTENCE
    );
    assert_eq!(
        unjoined_hook_form(&UnjoinedReason::JoinBudget, true, true),
        Some(UndecidedForm::HookJoinBudget)
    );
    assert_eq!(
        unjoined_hook_form(&UnjoinedReason::ConditionOpen, true, true),
        Some(UndecidedForm::HookConditionOpen)
    );
    assert_eq!(
        unjoined_hook_form(&UnjoinedReason::DifferentResults, true, true),
        Some(UndecidedForm::HookNotJoinedRanked)
    );
    assert_eq!(
        unjoined_hook_form(&UnjoinedReason::JoinBudget, false, false),
        None
    );
}

/// The contrast: the sentence true of the hook (or(b, true) = true) joins with the hook's
/// written meaning, so it is decided and the finals stand.
#[test]
fn a_hook_sentence_true_of_the_hook_leaves_the_finals() {
    finals_stand("c1841-hookeqb-t193-bool-eq-true");
}

/// The inputs of a text of `hook_condition_open`.
fn hook_open_inputs(text: String) -> (String, String, String) {
    (
        text,
        hook_condition_open::START.to_owned(),
        hook_condition_open::MODULE.to_owned(),
    )
}

/// An equation at `INT.min` whose pair with the hook's written meaning stays open under a
/// condition the check neither refutes nor shows to hold (`hook_condition_open`'s text, which
/// explains why from what the joiner reads). The equation is not shown to hold, so it may be false
/// of the hook at some valuation, and the text then has no model: every answer that presumes one
/// refuses with the hook sentence's ticket, naming the form, in both modes, although the run's
/// one step evaluates `lo` by its builtin and never applies the equation (k-rust-a8's ruling of
/// 2026-12-03, lane HOOKTICKET). The cause: without the refusal the same run gives its finals.
#[test]
fn a_hook_pair_left_open_by_its_condition_refuses_every_run() {
    let inputs = hook_open_inputs(hook_condition_open::open_text());
    let forms: Vec<UndecidedForm> = found(&inputs.0, &inputs.2)
        .into_iter()
        .map(|found| found.form)
        .collect();
    assert_eq!(forms, [UndecidedForm::HookConditionOpen]);
    refuses_inputs(
        "hook-condition-open",
        &inputs,
        UndecidedForm::HookConditionOpen,
        tickets::HOOK_SENTENCE,
    );
    match record(&inputs, ReadingModeArg::Default).answer {
        DirectAnswer::Unsupported { cause, .. } => {
            assert!(cause.ends_with(" (hook-condition-open)"), "{cause}");
        }
        other => panic!("{other:?}"),
    }
}

/// The contrast: the same text with the meaning's own condition `X <Int Y` in the equation. Its
/// pairs with the meaning join or are refuted, so the equation is decided true of the hook, no
/// sentence is found, and the finals `c(3)` stand.
#[test]
fn a_hook_equation_whose_pairs_all_join_leaves_the_finals() {
    let inputs = hook_open_inputs(hook_condition_open::joined_text());
    let sentences = found(&inputs.0, &inputs.2);
    assert!(sentences.is_empty(), "{sentences:?}");
    match record(&inputs, ReadingModeArg::Default).answer {
        DirectAnswer::Finals(finals) => assert_eq!(finals.len(), 1, "{finals:?}"),
        other => panic!("{other:?}"),
    }
}

/// The open text with a sentence decided false of `BOOL.or` added: the text has no model under
/// every reading (kk:t340-hook-eq-values), so the answer is `nomodel` of that entry, in both
/// modes, before the refusal the open pair would give (NMREFUSE's precedence).
#[test]
fn a_sentence_decided_false_answers_no_model_beside_an_open_hook_pair() {
    let inputs = hook_open_inputs(hook_condition_open::no_model_text());
    let forms: Vec<UndecidedForm> = found(&inputs.0, &inputs.2)
        .into_iter()
        .map(|found| found.form)
        .collect();
    assert!(
        forms.contains(&UndecidedForm::HookConditionOpen),
        "{forms:?}"
    );
    answers_no_model(
        "hook-condition-open beside or(B, true) = B",
        &inputs,
        UndecidedForm::HookNotJoined,
        &BTreeSet::from(["kk:t340-hook-eq-values".to_owned()]),
    );
}

/// An equation at a hook ranked below another of its symbol (c1994: and(_, _) = false at
/// priority 50 beside and(true, Y) = Y at 40). The hook pair reads its priority-restricted
/// sentence (kk:t12-eq-priority-owise [ruling.kore], the priority restriction of equations): the
/// one overlap the written form does not join, and(true, true) against the meaning's
/// and(true, true) = true, is one where the priority-40 equation applies, so the restricted
/// sentence states nothing there and the overlap is refuted. No hook sentence is found, and the
/// end's finals c(true) stand.
#[test]
fn a_hook_equation_ranked_below_another_is_read_restricted() {
    let name = "c1994-kdrankbool-hook-eq-ranked";
    let inputs = control(name);
    let forms: Vec<UndecidedForm> = found(&inputs.0, &inputs.2)
        .into_iter()
        .map(|found| found.form)
        .collect();
    assert!(
        !forms.iter().any(|form| matches!(
            form,
            UndecidedForm::HookNotJoined | UndecidedForm::HookNotJoinedRanked
        )),
        "{forms:?}"
    );
    finals_stand(name);
}

/// The contrast: c1994's text with only the priority-40 equation left out. The priority-50
/// equation is then the least of its symbol and unrestricted, and its pair with the meaning
/// reaches false and true at and(true, true), where both surely apply: the text has no model
/// (kk:t340-hook-eq-values), in both modes. The restriction alone separates the two answers.
#[test]
fn a_hook_equation_without_its_higher_priority_sibling_answers_no_model() {
    let name = "c1994-kdrankbool-hook-eq-ranked";
    let inputs = edited(name, |definition| {
        let mut removed = 0;
        for module in &mut definition.modules {
            module.sentences.retain(|sentence| match sentence {
                Sentence::Axiom { attributes, .. }
                    if attribute_string(attributes, "priority") == Some("40") =>
                {
                    removed += 1;
                    false
                }
                _ => true,
            });
        }
        assert_eq!(removed, 1);
    });
    answers_no_model(
        name,
        &inputs,
        UndecidedForm::HookNotJoined,
        &BTreeSet::from(["kk:t340-hook-eq-values".to_owned()]),
    );
}

/// LIST sentences of the text's own carrying `unit{}()` or `assoc{}()` that are none of the laws
/// the hook gives: right side the unit (c1619, c1621), two lists of different lengths at the list
/// of one item; or the variables permuted (c1622), two lists of two items in different orders at
/// items valued 0 and 1 of the item sort hooked INT.Int. The text has no model
/// (kk:t340-hook-eq-values), in both modes.
#[test]
fn a_list_sentence_refuted_at_a_valuation_answers_no_model() {
    for name in [
        "c1619-hookeqc-t34-list-unit-false-kept",
        "c1621-hookeqc2-t34-list-unit-left-false-kept",
        "c1622-hookeqc2-t34-list-assoc-permuted-kept",
    ] {
        control_answers_no_model(name, UndecidedForm::CollectionLaw);
    }
}

/// The contrast: c1622's text with only its item sort's hook attribute left out. The permuted
/// sentence's two sides have one length at every valuation, and with no two items shown apart
/// the order is not read (the sentence holds where the item sort has one element): it is found,
/// not decided. The changed text is read beside the load of the unchanged one, whose literals
/// need the hook.
#[test]
fn a_permuted_list_sentence_over_items_none_shown_apart_is_not_decided() {
    let name = "c1622-hookeqc2-t34-list-assoc-permuted-kept";
    let inputs = control(name);
    let original = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&original, &inputs.2).unwrap();
    let decided = read_sentences(&original, &inputs.2, &loaded);
    assert!(!decided.decided_false.is_empty(), "{decided:?}");
    let mut parsed = original.clone();
    let mut unhooked = 0;
    for module in &mut parsed.modules {
        for sentence in &mut module.sentences {
            if let Sentence::SortDeclaration {
                attributes, hooked, ..
            } = sentence
                && attribute_string(attributes, "hook") == Some("INT.Int")
            {
                attributes.0.retain(|attribute| {
                    !matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == "hook")
                });
                *hooked = false;
                unhooked += 1;
            }
        }
    }
    assert_eq!(unhooked, 1);
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(sentences.decided_false.is_empty(), "{sentences:?}");
    assert!(
        sentences
            .undecided
            .iter()
            .any(|found| found.form == UndecidedForm::CollectionLaw),
        "{sentences:?}"
    );
}

/// The contrast: the laws themselves (unit, associativity) written by the text are the hook's,
/// decided by their form, and the finals stand.
#[test]
fn a_collection_law_of_the_hooks_form_leaves_the_finals() {
    finals_stand("c1617-hookeqc-t34-list-order-eqs");
}

/// The collection forms found in `definition`'s theory of `module`, with `loaded` a load of
/// `module`: these forms are read from the written sentences and declarations of `definition`.
fn collection_forms(
    definition: &Definition,
    module: &str,
    loaded: &BackendDefinition,
) -> Vec<UndecidedForm> {
    undecided_sentences(definition, module, loaded)
        .into_iter()
        .map(|found| found.form)
        .filter(|form| {
            matches!(
                form,
                UndecidedForm::CollectionLaw
                    | UndecidedForm::CollectionIdempotence
                    | UndecidedForm::CellSetIdempotence
                    | UndecidedForm::HookAlgebraic
            )
        })
        .collect()
}

/// c131's text: kompile writes the idempotency sentence `K K = K` [idem] at the concatenation of
/// a cell Set collection (`<x multiplicity="*" type="Set">`), hooked `SET.concat`. It is
/// kk:t207-hook-result-sort [ruling.kore] (3)'s held-open sentence, no erratum of
/// kk:t35-set-concat-overlap (whose form leaves a cell collection's sort out): whether K's text
/// states it is t207's open point (5), so it is reading-dependent, neither decided nor refused
/// (k-rust-a8's corrected ruling (2) of 2026-12-02). It is found as the cell Set form, which
/// rests on t207 (5) and does not refuse, and it is the only collection sentence found (the
/// library Set's own idempotency sentence is t35's erratum). The default run takes t207's
/// default reading and gives its two finals; the strict one stops at t207's parameter,
/// not at the sentence: the reading changes the answer.
#[test]
fn a_cell_set_idempotency_sentence_rests_on_the_cell_set_open_point() {
    let inputs = case_inputs(
        &kore_root::kore_root()
            .join("cases/c131-set-overlap-library-and-cell")
            .join("kore-k.toml"),
    );
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let forms = collection_forms(&parsed, &inputs.2, &loaded);
    assert_eq!(forms, vec![UndecidedForm::CellSetIdempotence]);
    assert!(!UndecidedForm::CellSetIdempotence.refuses());
    assert_eq!(
        UndecidedForm::CellSetIdempotence.rests_on(),
        Some("kk:t207-hook-result-sort (5)")
    );
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(sentences.decided_false.is_empty(), "{sentences:?}");
    match record(&inputs, ReadingModeArg::Default).answer {
        DirectAnswer::Finals(finals) => assert_eq!(finals.len(), 2, "{finals:?}"),
        other => panic!("{other:?}"),
    }
    match record(&inputs, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{cause}");
            // t207's parameter (its [default]): the strict run stops at the step reading it.
            assert!(cause.contains("hook-at-declared-sort"), "{cause}");
        }
        other => panic!("{other:?}"),
    }
}

/// The contrast: the same text with only the cell collection's concatenation hooked otherwise
/// (`MAP.concat`): its idempotency sentence is no longer SET's law, and it is found again, at a
/// hooked symbol the collection laws name no concatenation of.
#[test]
fn an_idempotency_sentence_at_a_concatenation_not_hooked_set_is_still_found() {
    let inputs = case_inputs(
        &kore_root::kore_root()
            .join("cases/c131-set-overlap-library-and-cell")
            .join("kore-k.toml"),
    );
    let mut parsed = parse_definition(&inputs.0).unwrap();
    // The load refuses a Set sort's concatenation hooked otherwise (a collection role misfit), so
    // the changed text's forms are read beside the load of the unchanged one.
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let cell_concatenations: Vec<(usize, usize, String)> = parsed
        .modules
        .iter()
        .enumerate()
        .flat_map(|(module_index, module)| {
            module
                .sentences
                .iter()
                .enumerate()
                .filter_map(move |(sentence_index, sentence)| match sentence {
                    Sentence::SymbolDeclaration {
                        symbol,
                        result_sort: Sort::Application { name, .. },
                        attributes,
                        ..
                    } if attribute_string(attributes, "hook") == Some("SET.concat") => {
                        Some((module_index, sentence_index, symbol.name.clone(), name))
                    }
                    _ => None,
                })
        })
        .filter(|(_, _, _, sort)| cell_collection_sort(&parsed, sort))
        .map(|(module_index, sentence_index, symbol, _)| (module_index, sentence_index, symbol))
        .collect();
    let [(module_index, sentence_index, concatenation)] = cell_concatenations.as_slice() else {
        panic!("c131 declares one cell Set concatenation: {cell_concatenations:?}");
    };
    // The algebraic sentences the text writes at that concatenation, by their attribute keys: the
    // idempotency sentence is one of them.
    let algebraic: Vec<Vec<&str>> = parsed
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::Axiom {
                pattern,
                attributes,
                ..
            } => match pattern.as_ref() {
                Pattern::Equals { left, .. } => match left.as_ref() {
                    Pattern::Application { symbol, .. } if symbol.name == *concatenation => {
                        let keys: Vec<&str> = ["assoc", "comm", "idem", "unit"]
                            .into_iter()
                            .filter(|key| {
                                attributes.0.iter().any(|attribute| {
                                    matches!(attribute, Pattern::Application { symbol, .. }
                                        if symbol.name == *key)
                                })
                            })
                            .collect();
                        (!keys.is_empty()).then_some(keys)
                    }
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        })
        .collect();
    assert_eq!(
        algebraic.iter().filter(|keys| keys == &&["idem"]).count(),
        1,
        "{algebraic:?}"
    );
    let algebraic_count = algebraic.len();
    let Sentence::SymbolDeclaration { attributes, .. } =
        &mut parsed.modules[*module_index].sentences[*sentence_index]
    else {
        unreachable!();
    };
    for attribute in &mut attributes.0 {
        if let Pattern::Application { symbol, arguments } = attribute
            && symbol.name == "hook"
        {
            *arguments = vec![Pattern::String("MAP.concat".into())];
        }
    }
    // Hooked otherwise, the symbol is no concatenation the collection laws recognise, so each of
    // its algebraic sentences is found, the idempotency sentence among them.
    let forms = collection_forms(&parsed, &inputs.2, &loaded);
    assert_eq!(
        forms,
        vec![UndecidedForm::HookAlgebraic; algebraic_count],
        "{algebraic:?}"
    );
}

/// c4603's text: the associativity sentence written at hsub, hooked `INT.sub`.
const SUB_ASSOC: &str = "c4603-hookkept-t398-sub-assoc-nomodel";

/// c4603's text with hsub hooked `hook` in place of `INT.sub`, nothing else changed.
fn sub_assoc_hooked(hook: &str) -> (String, String, String) {
    rehooked(SUB_ASSOC, "INT.sub", hook)
}

/// The control's text with its one symbol hooked `from` hooked `hook` instead, nothing else
/// changed.
fn rehooked(name: &str, from: &str, hook: &str) -> (String, String, String) {
    edited(name, |definition| {
        let mut changed = 0;
        for sentence in definition
            .modules
            .iter_mut()
            .flat_map(|module| &mut module.sentences)
        {
            let Sentence::SymbolDeclaration { attributes, .. } = sentence else {
                continue;
            };
            if attribute_string(attributes, "hook") != Some(from) {
                continue;
            }
            for attribute in &mut attributes.0 {
                if let Pattern::Application { symbol, arguments } = attribute
                    && symbol.name == "hook"
                {
                    *arguments = vec![Pattern::String(hook.into())];
                    changed += 1;
                }
            }
        }
        assert_eq!(changed, 1);
    })
}

/// c4603: the associativity sentence at a symbol hooked `INT.sub`, a sentence of the theory
/// (kk:t398-hooked-algebraic-attribute (1)), is false of the difference: at a valuation of its
/// variables at 0 and 1 its two sides have two values every model gives them, so the text has no
/// model (its (3); kk:t340-hook-eq-values), in both modes.
#[test]
fn an_algebraic_sentence_false_of_its_hook_answers_no_model() {
    control_answers_no_model(SUB_ASSOC, UndecidedForm::HookAlgebraic);
}

/// The contrast: the same text with hsub hooked `INT.add`. The sentence is then a law of the sum
/// (kk:t398-hooked-algebraic-attribute (2)), decided true and not found, and the finals stand.
#[test]
fn an_algebraic_sentence_true_of_its_hook_leaves_the_finals() {
    let inputs = sub_assoc_hooked("INT.add");
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    assert_eq!(
        collection_forms(&parsed, &inputs.2, &loaded),
        Vec::<UndecidedForm>::new()
    );
    let answer = record(&inputs, ReadingModeArg::Default).answer;
    assert!(matches!(answer, DirectAnswer::Finals(_)), "{answer:?}");
}

/// The same text with hsub hooked `INT.xor`: a hook whose laws krust does not list, so the
/// sentence is not shown true, and no valuation at 0 and 1 refutes it (the exclusive or is
/// associative). Not decided either way, it bears on every model, and every run refuses with the
/// collection sentence's ticket, in both modes (a8's principle of 2026-12-03); the cause: without
/// the refusal the run gives its finals.
#[test]
fn an_algebraic_sentence_neither_shown_nor_refuted_is_refused() {
    refuses_inputs(
        SUB_ASSOC,
        &sub_assoc_hooked("INT.xor"),
        UndecidedForm::HookAlgebraic,
        tickets::COLLECTION_SENTENCE,
    );
}

/// c21's text with the right unit sentence of the library Map's concatenation, `M .Map = M`,
/// written `M M = M`: K's text gives `_Map_` no `idem`, so it is no erratum
/// (kk:t35-set-concat-overlap [ruling.kore] (4)), and at a map of one binding its left side has
/// no value (the operands share the key) while its right side has one: the text has no model,
/// in both modes; the cause: without the whole-text step the run gives its finals.
#[test]
fn a_map_idempotency_sentence_answers_no_model() {
    let (definition, start, module) = case_inputs(
        &kore_root::kore_root()
            .join("cases/c21-map-concat")
            .join("kore-k.toml"),
    );
    let mut parsed = parse_definition(&definition).unwrap();
    let concatenations: Vec<String> = parsed
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                symbol,
                result_sort: Sort::Application { name, .. },
                attributes,
                ..
            } if attribute_string(attributes, "hook") == Some("MAP.concat") => {
                Some((symbol.name.clone(), name.clone()))
            }
            _ => None,
        })
        .filter(|(_, sort)| {
            library_collection_sort(&parsed, sort).is_some_and(|sort| sort.hook == "MAP.Map")
        })
        .map(|(symbol, _)| symbol)
        .collect();
    let [concatenation] = concatenations.as_slice() else {
        panic!("c21 declares one library Map concatenation: {concatenations:?}");
    };
    let concatenation = concatenation.clone();
    let mut changed = 0;
    for sentence in parsed
        .modules
        .iter_mut()
        .flat_map(|module| &mut module.sentences)
    {
        let Sentence::Axiom { pattern, .. } = sentence else {
            continue;
        };
        let Pattern::Equals { left, right, .. } = pattern.as_mut() else {
            continue;
        };
        let Pattern::Application { symbol, arguments } = left.as_mut() else {
            continue;
        };
        if symbol.name != concatenation || !matches!(right.as_ref(), Pattern::Variable(_)) {
            continue;
        }
        if let [first, second] = arguments.as_mut_slice()
            && first == right.as_ref()
            && matches!(second, Pattern::Application { arguments, .. } if arguments.is_empty())
        {
            *second = first.clone();
            changed += 1;
        }
    }
    assert_eq!(changed, 1);
    let inputs = (Printer::compact().print_definition(&parsed), start, module);
    answers_no_model(
        "c21 with M M = M",
        &inputs,
        UndecidedForm::CollectionIdempotence,
        &BTreeSet::from(["kk:t340-hook-eq-values".to_owned()]),
    );
}

/// The set a no-junk sentence decided false names where the written sentences give the symbol's
/// element: kk:t836-written-facts-no-denotation alone (its (3): the written facts demand, at one
/// application, a subset no subset is; KCore's ruling of 2026-12-04). Pinned here rather than
/// read from the controls' end.toml, which still name kk:t192-sort-no-constructor (an entry that
/// rules one text and states no no model) until KRS moves them.
fn no_junk_no_model() -> BTreeSet<String> {
    BTreeSet::from(["kk:t836-written-facts-no-denotation".to_owned()])
}

/// A no-junk sentence of two generators beside a third constant whose existence sentence is
/// written and which is written apart from both: its element is a generator's and no
/// generator's, so the text has no model (kk:t836-written-facts-no-denotation (3)), in both
/// modes.
#[test]
fn a_no_junk_sentence_beside_a_symbol_apart_from_its_generators_answers_no_model() {
    for name in [
        "c3573-condnfnarrow2-nojunk-three-apart-nomodel",
        "c3982-condnfgaps-ng-nojunk-three-apart-nomodel",
    ] {
        answers_no_model(
            name,
            &control(name),
            UndecidedForm::NoJunkApart,
            &no_junk_no_model(),
        );
    }
}

/// c3573's text with only c's existence sentence left out. c carries no attribute, so
/// kk:t400-ctor-functional's reader's test selects it, and each of that entry's readings states
/// that c has an element (the at-least part both share): that element is a generator's by the
/// no-junk sentence and no generator's by the apart sentences, so the sentence is decided false
/// (KCore's rulings of 2026-12-04; WNM-7, WNM-8). t400 supplies only that value count, so it is
/// recorded and not named (t836 naming line, 2026-12-05): the default end is nomodel{t836}
/// recording t400's one-value, and the strict end is open on t400. Until
/// WNM-7 the sentence was found and not decided and the run refused with the count's ticket, on
/// the premise that nothing states c's element, which t400's shared part does.
///
/// The contrast: the same with c carrying `macro{}()`, which takes it out of t400's test. Nothing
/// then states that c denotes an element, and where it denotes none the no-junk sentence and the
/// apart sentences hold: the sentence is found and not decided, and the run refuses with the
/// count's ticket in both modes.
#[test]
fn a_no_junk_sentence_beside_a_symbol_with_no_existence_sentence_records_t400_or_is_refused() {
    let name = "c3573-condnfnarrow2-nojunk-three-apart-nomodel";
    let without_existence = |definition: &mut Definition| {
        remove_axioms(definition, 1, |pattern| {
            matches!(pattern, Pattern::Exists { body, .. }
                if matches!(body.as_ref(), Pattern::Equals { right, .. }
                    if matches!(right.as_ref(), Pattern::Application { symbol, .. }
                        if symbol.name == "Lblc")))
        });
    };
    answers_value_count_no_model(
        name,
        &edited(name, without_existence),
        UndecidedForm::NoJunkApart,
        &BTreeSet::from(["kk:t836-written-facts-no-denotation".to_owned()]),
    );
    let macro_attributes = match &parse_definition(
        "[]\nmodule Z\n  sort SortD{} []\n  symbol Lblc{}() : SortD{} [macro{}()]\nendmodule []\n",
    )
    .unwrap()
    .modules[0]
        .sentences[1]
    {
        Sentence::SymbolDeclaration { attributes, .. } => attributes.clone(),
        other => panic!("{other:?}"),
    };
    let inputs = edited(name, |definition| {
        without_existence(definition);
        for sentence in definition
            .modules
            .iter_mut()
            .flat_map(|module| &mut module.sentences)
        {
            if let Sentence::SymbolDeclaration {
                symbol, attributes, ..
            } = sentence
                && symbol.name == "Lblc"
            {
                *attributes = macro_attributes.clone();
            }
        }
    });
    refuses_inputs(
        name,
        &inputs,
        UndecidedForm::NoJunkApart,
        tickets::NOJUNK_COUNT,
    );
}

/// c3573's text with c declared `keyword` and carrying `added` beside its own attributes.
fn c3573_with_c(keyword: &str, added: &str) -> (String, String, String) {
    let (hooked, added) = match &parse_definition(&format!(
        "[]\nmodule Z\n  sort SortD{{}} []\n  {keyword} Lblc{{}}() : SortD{{}} [{added}]\nendmodule []\n"
    ))
    .unwrap()
    .modules[0]
        .sentences[1]
    {
        Sentence::SymbolDeclaration {
            hooked, attributes, ..
        } => (*hooked, attributes.0.clone()),
        other => panic!("{other:?}"),
    };
    edited(
        "c3573-condnfnarrow2-nojunk-three-apart-nomodel",
        |definition| {
            for sentence in definition
                .modules
                .iter_mut()
                .flat_map(|module| &mut module.sentences)
            {
                if let Sentence::SymbolDeclaration {
                    hooked: own,
                    symbol,
                    attributes,
                    ..
                } = sentence
                    && symbol.name == "Lblc"
                {
                    *own = hooked;
                    attributes.0.extend(added.iter().cloned());
                }
            }
        },
    )
}

/// The declarations of c, of N, carrying `anywhere{}()`, or hooked (a hooked function).
const ANYWHERE_OR_HOOKED_C: [(&str, &str); 2] = [
    ("c anywhere", r"  symbol Lblc{}() : SortN{} [anywhere{}()]"),
    (
        "c a hooked function",
        r#"  hooked-symbol Lblc{}() : SortN{} [function{}(), hook{}("NJMIXED2.c")]"#,
    ),
];

/// NJMIXED-2: a no-junk sentence beside a hooked or anywhere symbol c, no constructor, written one
/// value and apart from every generator. c's element is a generator's by the no-junk sentence and
/// none's by the apart sentences: the derivation reads only those written sentences, which neither
/// a hook nor `anywhere{}()` weakens, so `nomodel {t836}` in both modes, as for a plain c
/// ([`UndecidedForm::NoJunkApart`]). Measured on main's build (e7a702b720) before the fix: at the
/// naturals (zero, succ: no finite bound), the no-junk reading skipped c and the default run
/// answered its finals `{done}`, unchecked (strict: go's and done's open point); at c3573's sort
/// (two constants), the finite-bound form refused with the count's ticket in both modes, and now
/// the no model is decided as c3573's.
#[test]
fn a_no_junk_sentence_beside_a_hooked_or_anywhere_symbol_apart_from_its_generators_answers_no_model()
 {
    let cases = ANYWHERE_OR_HOOKED_C
        .iter()
        .map(|(context, declared)| {
            (
                format!("naturals, {context}"),
                naturals_beside_c(declared, true),
            )
        })
        .chain([
            (
                "c3573, c anywhere".to_owned(),
                c3573_with_c("symbol", r"anywhere{}()"),
            ),
            (
                "c3573, c a hooked function".to_owned(),
                c3573_with_c("hooked-symbol", r#"function{}(), hook{}("NJMIXED2.c")"#),
            ),
        ]);
    for (context, inputs) in cases {
        answers_no_model(
            &context,
            &inputs,
            UndecidedForm::NoJunkApart,
            &no_junk_no_model(),
        );
    }
}

/// The contrast, differing only in the cause: c not written apart from succ, so its element may be
/// succ's. Nothing is decided false, no refusing sentence is found, and the run's finals stand.
#[test]
fn a_no_junk_sentence_beside_a_hooked_or_anywhere_symbol_not_apart_keeps_the_run() {
    for (context, declared) in ANYWHERE_OR_HOOKED_C {
        let inputs = naturals_beside_c(declared, false);
        let refused: Vec<UndecidedSentence> = found(&inputs.0, &inputs.2)
            .into_iter()
            .filter(|found| found.form.refuses())
            .collect();
        assert!(refused.is_empty(), "{context}: {refused:?}");
        let answer = record(&inputs, ReadingModeArg::Default).answer;
        assert!(
            matches!(answer, DirectAnswer::Finals(_)),
            "{context}: {answer:?}"
        );
    }
}

/// The naturals N, zero and succ, as N's no-junk sentence's generators, and c of N declared
/// `c_declared`, written one value and apart from zero, and from succ at every argument where
/// `apart_from_succ` holds; a run go => done.
fn naturals_beside_c(c_declared: &str, apart_from_succ: bool) -> (String, String, String) {
    let succ_apart = if apart_from_succ {
        r"  axiom{} \not{SortN{}} (\and{SortN{}} (Lblc{}(), Lblsucc{}(Y:SortN{}))) []"
    } else {
        ""
    };
    let definition = format!(
        r"[]
module NJMIXED2-NATURALS
  sort SortS{{}} []
  sort SortN{{}} []
  symbol Lblgo{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbldone{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblzero{{}}() : SortN{{}} [constructor{{}}()]
  symbol Lblsucc{{}}(SortN{{}}) : SortN{{}} [constructor{{}}()]
{c_declared}
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblgo{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lbldone{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortN{{}}, \equals{{SortN{{}}, R}} (Val:SortN{{}}, Lblc{{}}())) []
  axiom{{}} \or{{SortN{{}}}} (Lblzero{{}}(), \exists{{SortN{{}}}} (X:SortN{{}}, Lblsucc{{}}(X:SortN{{}})), \bottom{{SortN{{}}}}()) [constructor{{}}()]
  axiom{{}} \not{{SortN{{}}}} (\and{{SortN{{}}}} (Lblc{{}}(), Lblzero{{}}())) []
{succ_apart}
  axiom{{}} \rewrites{{SortS{{}}}} (Lblgo{{}}(), Lbldone{{}}()) []
endmodule []
"
    );
    (
        definition,
        "Lblgo{}()".to_owned(),
        "NJMIXED2-NATURALS".to_owned(),
    )
}

/// The contrast: c3570, the text c3573 is built from (c3573 drops its two no-junk sentences and
/// adds the sort D), whose no-junk sentences leave no symbol written apart from their generators:
/// the `nojunk-apart` detector is silent on it. It differs from c3573 in more than the cause, so
/// it shows only that the detector is silent on a no-junk text of that family.
///
/// Moved: finals to a `nojunk-bound` refusal (cause: NJONE-3, KCore/a8: a rewrite axiom counts;
/// precision). YCell's no-junk sentence confines YCell (y over Cmd = {go, done}) and so YL, the
/// List over YCell, beside w at YL, which the rewrite ys(w) => q applies. The bound rests on
/// t400's one-value, so the default refuses and the strict run stops open.
#[test]
fn a_no_junk_sentence_listing_every_symbol_is_not_apart_and_its_bound_withholds() {
    let name = "c3570-condnfnarrow-cell-nojunk-apart-splits";
    let inputs = control(name);
    let found = found(&inputs.0, &inputs.2);
    assert!(
        found
            .iter()
            .all(|found| found.form != UndecidedForm::NoJunkApart),
        "{name}: {found:?}"
    );
    let bounds = no_junk_bounds(&inputs);
    assert!(
        !bounds.is_empty()
            && bounds
                .iter()
                .all(|(readings, sentence)| readings.one_value && sentence.contains("beside Lblw ")),
        "{name}: {bounds:?}"
    );
    match record(&inputs, ReadingModeArg::Default).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::NOJUNK_COUNT, "{name}: {cause}");
            assert!(cause.contains("nojunk-bound"), "{name}: {cause}");
        }
        other => panic!("{name} in Default: {other:?}"),
    }
    match record(&inputs, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{name} in Strict: {cause}");
        }
        other => panic!("{name} in Strict: {other:?}"),
    }
}

/// c4883 (NJWRONG): initOne, declared `function{}()` in kompile's initializer shape, is written
/// one value and written apart from T's one generator c at every argument, beside T's no-junk
/// sentence: its element is some c(n)'s and none's, so the text has no model by its written
/// sentences alone (kk:t836-written-facts-no-denotation; KCore's ruling of 2026-12-04: reading-free,
/// t745 a premise not named), `nomodel {t836}` in both modes. Until NJWRONG the no-junk form
/// skipped every function symbol, and the run answered d (default) or stopped open (strict). The
/// standing control: without the whole-text step the default run gives finals.
///
/// The contrast: the same text without the apart sentence. initOne is then a function no
/// written sentence holds apart, which the form does not find (a function's value is commonly a
/// generator's), and the finals stand.
#[test]
fn a_no_junk_sentence_beside_a_function_written_one_value_and_apart_answers_no_model() {
    let name = "c4883-njinit-unknown-value-nomodel";
    answers_no_model(
        name,
        &control(name),
        UndecidedForm::NoJunkApart,
        &no_junk_no_model(),
    );
    let inputs = edited(name, |definition| {
        remove_axioms(definition, 1, |pattern| {
            matches!(pattern, Pattern::Not { argument, .. }
                if matches!(argument.as_ref(), Pattern::And { arguments, .. }
                    if arguments.iter().any(|argument| matches!(argument,
                        Pattern::Application { symbol, .. } if symbol.name == "LblinitOne"))))
        });
    });
    let refused: Vec<UndecidedSentence> = found(&inputs.0, &inputs.2)
        .into_iter()
        .filter(|found| found.form.refuses())
        .collect();
    assert!(refused.is_empty(), "{name} without the apart: {refused:?}");
    let answer = record(&inputs, ReadingModeArg::Default).answer;
    assert!(
        matches!(answer, DirectAnswer::Finals(_)),
        "{name} without the apart: {answer:?}"
    );
}

/// c4883 with initOne's written one-value sentence left out (NJWRONG-2): initOne's element then
/// comes from `function{}()` with `total{}()` alone, whose `total{}()` states that initOne() has
/// at least one element (kk:t465-total-with-function's lower bound). That element is some c(n)'s
/// by the no-junk sentence and none's by the apart sentence, so the text has no model, in both
/// modes, recording nothing (KCore's ruling Q-N1 of 2026-12-04: only the at-least part is read;
/// `functional{}()`'s kk:t397 readings and the initializer equations only add sentences, and none
/// takes it away). The answer names t465 beside t836. Until NJWRONG-2 the run answered d.
///
/// The contrast: the same text also without `total{}()` on initOne. Nothing then states that
/// initOne() has an element (`functional{}()` alone is kk:t397's open point, not read as the
/// source), the form finds nothing, and the finals stand as before.
#[test]
fn a_no_junk_sentence_beside_a_total_function_apart_answers_no_model_by_t465() {
    let name = "c4883-njinit-unknown-value-nomodel";
    let without_existence = |definition: &mut Definition| {
        remove_axioms(definition, 1, |pattern| {
            matches!(pattern, Pattern::Exists { body, .. }
                if matches!(body.as_ref(), Pattern::Equals { right, .. }
                    if matches!(right.as_ref(), Pattern::Application { symbol, .. }
                        if symbol.name == "LblinitOne")))
        });
    };
    let inputs = edited(name, without_existence);
    answers_no_model(
        name,
        &inputs,
        UndecidedForm::NoJunkApart,
        &BTreeSet::from([T465.to_owned(), T836.to_owned()]),
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = record(&inputs, mode);
        assert!(
            record.readings.is_empty() && record.picks.is_empty(),
            "{name} without initOne's sentence in {mode:?}: {record:?}"
        );
    }
    let inputs = edited(name, |definition| {
        without_existence(definition);
        let mut changed = 0;
        for sentence in definition
            .modules
            .iter_mut()
            .flat_map(|module| &mut module.sentences)
        {
            if let Sentence::SymbolDeclaration {
                symbol, attributes, ..
            } = sentence
                && symbol.name == "LblinitOne"
            {
                attributes.0.retain(|attribute| {
                    !matches!(attribute, Pattern::Application { symbol, .. }
                        if symbol.name == "total")
                });
                changed += 1;
            }
        }
        assert_eq!(changed, 1);
    });
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(
        sentences.decided_false.is_empty(),
        "{name} without total: {sentences:?}"
    );
    let refused: Vec<UndecidedSentence> = found(&inputs.0, &inputs.2)
        .into_iter()
        .filter(|found| found.form.refuses())
        .collect();
    assert!(refused.is_empty(), "{name} without total: {refused:?}");
    let answer = record(&inputs, ReadingModeArg::Default).answer;
    assert!(
        matches!(answer, DirectAnswer::Finals(_)),
        "{name} without total: {answer:?}"
    );
}

/// c4500 (NJWRONG): S's no-junk sentence lists a and inj{E, S}, not inj{F, S}, beside the
/// written pair F < S and three elements of F written apart. Whether the text has a model is a
/// count, S's at most two elements against inj{F, S}'s three (kk:t399-inj-coherence-convention's
/// injectivity), whose upper side rests on the at-most parts of a's and e's one-value sentences
/// (KCore's ruling of 2026-12-04: not reading-free, the c4591 situation). krust does not make the
/// count (kk:t842's construct is not wired for it), so it withholds: the default refuses with
/// the no-junk count's ticket, recording the two readings the no model would rest on; the strict
/// run stops open at their two points. Never the final a, which the run alone gives (the standing
/// control).
///
/// The contrast: without the pair F < S the text has a model (S = {a, inj(e)}), nothing is
/// found, and the finals stand.
#[test]
fn a_no_junk_sentence_beside_an_unlisted_injection_withholds_in_both_modes() {
    let name = "c4500-ovlinj-nojunk-unlisted-inj-nomodel";
    let inputs = control(name);
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(sentences.decided_false.is_empty(), "{name}: {sentences:?}");
    assert!(
        sentences
            .undecided
            .iter()
            .any(|found| found.form == UndecidedForm::NoJunkInjectionUnlisted),
        "{name}: {sentences:?}"
    );
    let default = record(&inputs, ReadingModeArg::Default);
    match &default.answer {
        DirectAnswer::Unsupported { ticket, .. } => assert_eq!(*ticket, tickets::NOJUNK_COUNT),
        other => panic!("{name} in Default: {other:?}"),
    }
    let recorded: BTreeSet<String> = [
        ("constructor-term-value-count", "one-value"),
        ("functional-attribute-meaning", "functional-axiom"),
    ]
    .into_iter()
    .map(|(parameter, reading)| k_rust::direct_answer::reading_id(parameter, reading).unwrap())
    .collect();
    assert_eq!(
        default.readings.iter().cloned().collect::<BTreeSet<_>>(),
        recorded,
        "{name} in Default"
    );
    match record(&inputs, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{name} in Strict: {cause}");
            assert!(
                cause.contains("functional-attribute-meaning")
                    && cause.contains("constructor-term-value-count"),
                "{name} in Strict: {cause}"
            );
        }
        other => panic!("{name} in Strict: {other:?}"),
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
        "{name} without the whole-text step: {:?}",
        unrefused.answer
    );
    let without_pair = edited(name, |definition| {
        remove_axioms(definition, 1, |pattern| {
            matches!(pattern, Pattern::Exists { body, .. }
                if matches!(body.as_ref(), Pattern::Equals { right, .. }
                    if matches!(right.as_ref(), Pattern::Application { symbol, .. }
                        if symbol.name == "inj"
                            && matches!(symbol.sort_parameters.first(),
                                Some(Sort::Application { name, .. }) if name == "SortF"))))
        });
    });
    let refused: Vec<UndecidedSentence> = found(&without_pair.0, &without_pair.2)
        .into_iter()
        .filter(|found| found.form.refuses())
        .collect();
    assert!(refused.is_empty(), "{name} without F < S: {refused:?}");
    let answer = record(&without_pair, ReadingModeArg::Default).answer;
    assert!(
        matches!(answer, DirectAnswer::Finals(_)),
        "{name} without F < S: {answer:?}"
    );
}

/// c4503 and c4581 (LISTHOLE, NJCOUNT; lane NJONE): KItem's no-junk sentence lists the one
/// constant a, which kk:t400-ctor-functional's reader selects, and KItem is the element sort of
/// the List hooked LIST.List, beside List values no hook gives (k1 and k2; w(k1) and w(k2) of a
/// world hook) that p's two equations apply. Under t400's one-value KItem is one element, so the
/// concatenations in both orders are one list and p's equations tie apart values there
/// (nomodel {t34, t836}); under at-least-one the text has a model and the end is d (k-rust-a8's
/// ruling with e5 and KCore). krust does not make the count, so it withholds: the default
/// refuses with the no-junk count's ticket, recording the readings the no model rests on, and
/// the strict run stops open at their two points. Never the final d, which the run alone gives
/// (the wrong value lane NJONE fixed).
///
/// The contrasts: without the no-junk sentence the text has a model and d is its end, but p's
/// argument patterns apply the list concatenation, a function named by its assoc law, beside a
/// sibling of their number, so the text refuses there (`equation-argument-equated`, OVLAP-2:
/// function roots and law-named symbols in an argument refuse for now; before it, d stood);
/// c4580's world hook at List is applied by no sentence, so nothing is found and d stands.
///
/// Moved (cause: OVLAP-2 meets NJONE-6: a reading-free refusal outranks the count refusal,
/// NJONE-2's refusing_sentence order; no value moved): with the no-junk sentence the equated
/// argument is found too. Resting on no reading, it is the refusal both modes report; the bound
/// is still found, resting on t400's one-value alone. Before, the default refused with the
/// no-junk count's ticket and the strict run stopped open at t400's point
/// (`a_rewrite_at_a_confined_sort_withholds_by_what_its_bound_rests_on` pins that at a shape
/// with no equated argument).
#[test]
fn a_no_junk_sentence_bounding_a_collection_element_sort_withholds_in_both_modes() {
    // a declares no functional{}(), so t400's one-value alone states its at-most part (KCore
    // Q-N2): t397's functional-axiom is not rested on.
    let one_value = ValueCountReadings {
        one_value: true,
        ..ValueCountReadings::default()
    };
    for name in [
        "c4503-listhole-nojunk-list-commute-nomodel",
        "c4581-njcount-world-list-commute-nomodel",
    ] {
        let inputs = control(name);
        let parsed = parse_definition(&inputs.0).unwrap();
        let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
        let sentences = read_sentences(&parsed, &inputs.2, &loaded);
        assert!(sentences.decided_false.is_empty(), "{name}: {sentences:?}");
        let first = sentences
            .undecided
            .iter()
            .find(|found| found.form.refuses());
        assert!(
            first.is_some_and(|found| matches!(found.form, UndecidedForm::NoJunkBound(_))
                && found.sentence.contains("hooked LIST.List")),
            "{name}: {sentences:?}"
        );
        let bounds = no_junk_bounds(&inputs);
        assert!(
            !bounds.is_empty() && bounds.iter().all(|(readings, _)| *readings == one_value),
            "{name}: {bounds:?}"
        );
        assert!(
            sentences
                .undecided
                .iter()
                .any(|found| found.form == UndecidedForm::EquationArgumentEquated),
            "{name}: {sentences:?}"
        );
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            match record(&inputs, mode).answer {
                DirectAnswer::Unsupported { ticket, cause } => {
                    assert_eq!(
                        ticket,
                        tickets::EQ_ARG_EQUATED,
                        "{name} in {mode:?}: {cause}"
                    );
                    assert!(
                        cause.contains("(equation-argument-equated)"),
                        "{name} in {mode:?}: {cause}"
                    );
                }
                other => panic!("{name} in {mode:?}: {other:?}"),
            }
        }
        let without_no_junk = edited(name, |definition| {
            remove_axioms(definition, 1, |pattern| {
                matches!(pattern, Pattern::Or { .. })
            });
        });
        let refused: Vec<UndecidedSentence> = found(&without_no_junk.0, &without_no_junk.2)
            .into_iter()
            .filter(|found| found.form.refuses())
            .collect();
        assert!(
            !refused.is_empty()
                && refused
                    .iter()
                    .all(|found| found.form == UndecidedForm::EquationArgumentEquated),
            "{name} without no-junk: {refused:?}"
        );
        let answer = record(&without_no_junk, ReadingModeArg::Default).answer;
        assert!(
            matches!(&answer, DirectAnswer::Unsupported { ticket, .. } if *ticket == tickets::EQ_ARG_EQUATED),
            "{name} without no-junk: {answer:?}"
        );
    }
    let name = "c4580-njcount-world-list-unapplied-consistent";
    let inputs = control(name);
    assert!(no_junk_bounds(&inputs).is_empty(), "{name}");
    let answer = record(&inputs, ReadingModeArg::Default).answer;
    assert!(
        matches!(answer, DirectAnswer::Finals(_)),
        "{name}: {answer:?}"
    );
}

/// NJONE-3 (A), (B): a sort whose element count a hook decides (hooked `BOOL.Bool`, two elements
/// by kk:t405-hook-attribute (D)) is never the sort a `nojunk-bound` sentence fires at, even with
/// a no-junk sentence of its own written and a symbol not a generator applied there: nothing about
/// its count rests on a reading. The same text with the sort declared plain is found.
#[test]
fn a_no_junk_sentence_at_a_sort_hooked_bool_is_not_a_bound() {
    let text = |declaration: &str| {
        format!(
            r#"[]
module NJONE-THREE-BOOL
  {declaration}
  sort SortS{{}} []
  symbol Lblgo{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbld{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbltt{{}}() : SortBool{{}} [functional{{}}()]
  symbol Lblff{{}}() : SortBool{{}} [functional{{}}()]
  symbol Lblh{{}}() : SortBool{{}} [function{{}}(), functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortBool{{}}, \equals{{SortBool{{}}, R}} (Val:SortBool{{}}, Lblh{{}}())) []
  axiom{{}} \or{{SortBool{{}}}} (Lbltt{{}}(), Lblff{{}}(), \bottom{{SortBool{{}}}}()) [constructor{{}}()]
  symbol Lblf{{}}() : SortBool{{}} [function{{}}(), functional{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \top{{R}} ()), \equals{{SortBool{{}}, R}} (Lblf{{}}(), \and{{SortBool{{}}}} (Lblh{{}}(), \top{{SortBool{{}}}} ()))) []
  axiom{{}} \rewrites{{SortS{{}}}} (Lblgo{{}}(), Lbld{{}}()) []
endmodule []
"#
        )
    };
    let module = "NJONE-THREE-BOOL";
    let hooked = (
        text(r#"hooked-sort SortBool{} [hook{}("BOOL.Bool")]"#),
        "Lblgo{}()".to_owned(),
        module.to_owned(),
    );
    assert!(
        no_junk_bounds(&hooked).is_empty(),
        "{:?}",
        no_junk_bounds(&hooked)
    );
    let plain = (
        text("sort SortBool{} []"),
        "Lblgo{}()".to_owned(),
        module.to_owned(),
    );
    let bounds = no_junk_bounds(&plain);
    assert!(
        bounds
            .iter()
            .any(|(_, sentence)| sentence.contains("beside Lblh ")),
        "{bounds:?}"
    );
}

/// AUDIT396-2, a8's ruling G2: a written no-junk sentence `\or(a(), \bottom)` at a sort E declared
/// `hasDomainValues{}()` with no sort hook lists no domain value, though E's domain values are its
/// elements and none is stated apart from a constructor's term (kk:t396-ctor-attribute-alone (13),
/// (14)): whether the text has a model is not decided, so every run refuses in both modes, naming
/// the form's own ticket, and none answers `nomodel`. Contrast: the same text without
/// `hasDomainValues{}()` answers its final d as before. a is declared `functional{}()`, not
/// `constructor{}()`: the load refuses a constructor at a sort with domain values (AUDIT396-3), so
/// a written no-junk there lists symbols of no constructor attribute, and nothing states them
/// apart from a domain value either.
#[test]
fn a_no_junk_sentence_at_a_hookless_sort_with_domain_values_refuses() {
    let module = "AUDIT396-TWO-DV";
    let text = |attributes: &str| {
        (
            format!(
                r#"[]
module {module}
  sort SortE{{}} [{attributes}]
  sort SortP{{}} []
  symbol Lbla{{}}() : SortE{{}} [functional{{}}()]
  symbol Lblgo{{}}() : SortP{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbld{{}}() : SortP{{}} [constructor{{}}(), functional{{}}()]
  axiom{{}} \or{{SortE{{}}}} (Lbla{{}}(), \bottom{{SortE{{}}}}()) [constructor{{}}()]
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), Lbld{{}}()) []
endmodule []
"#
            ),
            "Lblgo{}()".to_owned(),
            module.to_owned(),
        )
    };
    let valued = text("hasDomainValues{}()");
    refuses_inputs(
        "hasDomainValues",
        &valued,
        UndecidedForm::NoJunkDomainValues,
        tickets::NOJUNK_DOMAIN_VALUES,
    );
    assert!(tickets::ALL.contains(&tickets::NOJUNK_DOMAIN_VALUES));
    let plain = text("");
    assert!(
        !found_forms(&plain).contains(&UndecidedForm::NoJunkDomainValues),
        "{:?}",
        found(&plain.0, &plain.2)
    );
    match record(&plain, ReadingModeArg::Default).answer {
        DirectAnswer::Finals(finals) => {
            assert!(format!("{finals:?}").contains("Lbld"), "{finals:?}");
        }
        other => panic!("plain: {other:?}"),
    }
}

/// AUDIT396-2, a8's ruling G1, and AUDIT396-4, a8's ruling (B): NJONE reads
/// kk:t396-ctor-attribute-alone's default no junk at each sort with constructors and no written
/// no-junk sentence (t396 bears only where no written sentence decides the fact, t816 (3)). F has the constructors a and b and no written no-junk sentence; E's
/// written one lists g(F); h at E, a function with no equation, is applied by the start r(h()).
/// Under the default F is a or b (t396 (14)), so E is finite and h's value is among g(a), g(b):
/// a count krust does not make, refused in both modes (`nojunk-default-bound`, the no-junk
/// count's ticket). The written sentences alone confine nothing, and the run answers r(h()).
/// - F's own no junk, no sentence written anywhere: k at F, a function with no equation, applied
///   by the start p(k()), refuses alike at F.
/// - F also written as `a | b | kk(F)`, kk a function generator: that written sentence alone is
///   F's confinement (ruling (B)), with kk(F) among its generators, so F is not finite, E is not
///   either, nothing fires and the run answers r(h()). (Under G1's reading, t396's no junk beside
///   it confined F to a or b and the case refused.)
/// - F with a recursive constructor s(F): the seeding confines nothing, and the run answers
///   r(h()) as before. (F declared `hasDomainValues{}()` beside its constructors is no text: the
///   load refuses a constructor at a sort with domain values.)
/// - q : F -> E with the equations q(a) = g(a) and q(b) = g(b), applied by the start r(q(a())):
///   its left sides cover t396's generators of F, so q is determined under that no junk as it
///   would be under a written one (AUDIT396-3, a8's ruling G1: determinedness reads the
///   default's generators too), nothing fires, and the run answers r(g(a)).
#[test]
fn a_no_junk_bound_reads_t396s_default_no_junk_only_where_none_is_written() {
    let module = "AUDIT396-TWO-DEFAULT";
    let text = |f_attributes: &str, f_symbols: &str, e_written: bool, start: &str| {
        let e_no_junk = if e_written {
            r"  axiom{} \or{SortE{}} (\exists{SortE{}} (X0:SortF{}, Lblg{}(X0:SortF{})), \bottom{SortE{}}()) [constructor{}()]"
        } else {
            ""
        };
        (
            format!(
                r#"[]
module {module}
  sort SortF{{}} [{f_attributes}]
  sort SortE{{}} []
  sort SortP{{}} []
  symbol Lbla{{}}() : SortF{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblb{{}}() : SortF{{}} [constructor{{}}(), functional{{}}()]
{f_symbols}
  symbol Lblg{{}}(SortF{{}}) : SortE{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblh{{}}() : SortE{{}} [function{{}}()]
  symbol Lblk{{}}() : SortF{{}} [function{{}}()]
  symbol Lblr{{}}(SortE{{}}) : SortP{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblp{{}}(SortF{{}}) : SortP{{}} [constructor{{}}(), functional{{}}()]
{e_no_junk}
endmodule []
"#
            ),
            start.to_owned(),
            module.to_owned(),
        )
    };
    // The symbol is applied by the start only, so the text's sentences alone keep its firing for
    // where the run meets it (`run_met`); the run with the start finds it.
    let refused = |name: &str, inputs: &(String, String, String), beside: &str| {
        let parsed = parse_definition(&inputs.0).unwrap();
        let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
        let sentences = read_sentences(&parsed, &inputs.2, &loaded);
        assert!(sentences.decided_false.is_empty(), "{name}: {sentences:?}");
        assert!(
            sentences
                .undecided
                .iter()
                .chain(sentences.run_met.iter().map(|met| &met.found))
                .any(|found| found.form == UndecidedForm::NoJunkDefaultBound),
            "{name}: {sentences:?}"
        );
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let answer = record(inputs, mode).answer;
            let DirectAnswer::Unsupported { ticket, cause, .. } = answer else {
                panic!("{name} in {mode:?}: {answer:?}")
            };
            assert_eq!(ticket, tickets::NOJUNK_COUNT, "{name} in {mode:?}");
            assert!(
                cause.contains("(nojunk-default-bound)") && cause.contains(beside),
                "{name} in {mode:?}: {cause}"
            );
        }
        // The cause: without the refusal the run gives its finals.
        let (definition, start, module) = inputs;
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
    };
    let answers = |name: &str, inputs: &(String, String, String), value: &str| {
        assert!(
            !found_forms(inputs).contains(&UndecidedForm::NoJunkDefaultBound),
            "{name}: {:?}",
            found(&inputs.0, &inputs.2)
        );
        match record(inputs, ReadingModeArg::Default).answer {
            DirectAnswer::Finals(finals) => {
                assert!(format!("{finals:?}").contains(value), "{name}: {finals:?}");
            }
            other => panic!("{name}: {other:?}"),
        }
    };
    let example = text("", "", true, "Lblr{}(Lblh{}())");
    refused("F and E", &example, "beside Lblh at SortE{}");
    refused(
        "F alone",
        &text("", "", false, "Lblp{}(Lblk{}())"),
        "beside Lblk at SortF{}",
    );
    let function_generator = r"  symbol Lblkk{}(SortF{}) : SortF{} [function{}()]
  axiom{} \or{SortF{}} (Lbla{}(), Lblb{}(), \exists{SortF{}} (X0:SortF{}, Lblkk{}(X0:SortF{})), \bottom{SortF{}}()) [constructor{}()]";
    answers(
        "F written with a function generator",
        &text("", function_generator, true, "Lblr{}(Lblh{}())"),
        "Lblh",
    );
    answers(
        "F recursive",
        &text(
            "",
            "  symbol Lbls{}(SortF{}) : SortF{} [constructor{}(), functional{}()]",
            true,
            "Lblr{}(Lblh{}())",
        ),
        "Lblh",
    );
    let q_equation = |generator: &str| {
        format!(
            r"  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortF{{}}, R}} (X0:SortF{{}}, {generator}{{}}()), \top{{R}} ())), \equals{{SortE{{}}, R}} (Lblq{{}}(X0:SortF{{}}), \and{{SortE{{}}}} (Lblg{{}}({generator}{{}}()), \top{{SortE{{}}}} ()))) []"
        )
    };
    let q_defined = format!(
        "  symbol Lblq{{}}(SortF{{}}) : SortE{{}} [function{{}}()]\n{}\n{}",
        q_equation("Lbla"),
        q_equation("Lblb")
    );
    // Without k: k at F, which no equation computes, beside q's equations covering F's generators
    // is the no-junk coverage's refusal (`nojunk-coverage`), another form.
    let (definition, start, module) = text("", &q_defined, true, "Lblr{}(Lblq{}(Lbla{}()))");
    let without_k = (
        definition.replace("  symbol Lblk{}() : SortF{} [function{}()]\n", ""),
        start,
        module,
    );
    assert!(!without_k.0.contains("Lblk{}"), "{}", without_k.0);
    answers("q covering F's default generators", &without_k, "Lblg");
}

/// MEMGEN: an overload member is a generator of kk:t396-ctor-attribute-alone's default no junk
/// whether or not it carries `constructor{}()` (t396 [ruling.kore], members bullet: "The no junk,
/// where a reading states it, still counts members among the sort's generators"; the member test
/// is the arguments of a `symbol-overload{}(..)` attribute, `kore::no_base::overload_members`).
/// The text is native/controls/c4992's: c, the one symbol of SortR carrying `constructor{}()`, a
/// constant; g at SortR, functional, no constructor; q at SortT (anywhere) and p at SortV, the
/// members of `q(inj(K0)) = p(K0)` carrying `symbol-overload{}(q, p)`, neither carrying
/// `constructor{}()`. The default no junk's generators are c, q and p; q takes SortT, which
/// nothing confines, so SortR is not confined finitely and nothing fires beside g (before, c alone
/// was read as the generators, SortR confined to c's one element, and g refused
/// `nojunk-default-bound` in both modes, a sort over-confined). The contrast is the same text
/// without the overload axiom (a bare equation without the attribute is a sentence the load does
/// not read): q and p are no members, c alone generates SortR, and the default bound still fires
/// beside g.
///
/// MEMGEN-2 (t396 (14), KCore's narrowing of 2026-12-05): only a member carrying neither
/// `function{}()` nor `hook{}(..)` is a generator (`kore::no_base::generator_member`; kompile's
/// written no junk lists an anywhere member, never a function one). With q carrying
/// `function{}()`, or a hook, beside the same overload axiom, q is no generator: c and p generate
/// SortR, which the default confines finitely (p takes SortV, confined to v and w), and the bound
/// fires beside g as without the axiom. Counting q would weaken the no junk, the risk of a value
/// where the text has no model.
#[test]
fn an_overload_member_without_the_constructor_attribute_is_a_default_generator() {
    let module = "MEMGEN";
    let text_with = |overload: &str, q: &str| {
        (
            format!(
                r#"[]
module {module}
  sort SortR{{}} []
  sort SortT{{}} []
  sort SortV{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  symbol Lblc{{}}() : SortR{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblg{{}}() : SortR{{}} [functional{{}}()]
  symbol Lblv{{}}() : SortV{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblw{{}}() : SortV{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblq{{}}(SortT{{}}) : SortR{{}} [{q}]
  symbol Lblp{{}}(SortV{{}}) : SortR{{}} [functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortT{{}}, \equals{{SortT{{}}, R}} (Val:SortT{{}}, inj{{SortV{{}}, SortT{{}}}} (From:SortV{{}}))) [subsort{{SortV{{}}, SortT{{}}}}()]
  axiom{{R}} \exists{{R}} (Val:SortR{{}}, \equals{{SortR{{}}, R}} (Val:SortR{{}}, Lblc{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortR{{}}, \equals{{SortR{{}}, R}} (Val:SortR{{}}, Lblg{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortV{{}}, \equals{{SortV{{}}, R}} (Val:SortV{{}}, Lblv{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortV{{}}, \equals{{SortV{{}}, R}} (Val:SortV{{}}, Lblw{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortR{{}}, \equals{{SortR{{}}, R}} (Val:SortR{{}}, Lblp{{}}(K0:SortV{{}}))) [functional{{}}()]
  axiom{{}} \not{{SortV{{}}}} (\and{{SortV{{}}}} (Lblv{{}}(), Lblw{{}}())) []
  axiom{{}} \not{{SortR{{}}}} (\and{{SortR{{}}}} (Lblq{{}}(X0:SortT{{}}), Lblg{{}}())) []
{overload}
  axiom{{}} \rewrites{{SortV{{}}}} (Lblv{{}}(), Lblw{{}}()) []
endmodule []
"#
            ),
            "Lblv{}()".to_owned(),
            module.to_owned(),
        )
    };
    let text = |overload: &str| text_with(overload, "anywhere{}()");
    let overload = r"  axiom{R} \equals{SortR{}, R} (Lblq{}(inj{SortV{}, SortT{}} (K0:SortV{})), Lblp{}(K0:SortV{})) [symbol-overload{}(Lblq{}(), Lblp{}())]";
    let members = text(overload);
    assert!(
        !found_forms(&members).contains(&UndecidedForm::NoJunkDefaultBound),
        "members: {:?}",
        found(&members.0, &members.2)
    );
    let fires_beside_g = |context: &str, inputs: &(String, String, String)| {
        let fired = found(&inputs.0, &inputs.2);
        assert!(
            fired
                .iter()
                .any(|found| found.form == UndecidedForm::NoJunkDefaultBound
                    && found.sentence.contains("beside Lblg")),
            "{context}: {fired:?}"
        );
        fired
    };
    let fired = fires_beside_g("no attribute", &text(""));
    assert!(
        fired
            .iter()
            .any(|found| found.sentence.contains("whose generators Lblc confine")),
        "no attribute: {fired:?}"
    );
    // A hooked member is pinned at the reader (`kore::no_base`'s
    // `a_function_or_hooked_member_is_no_generator`): this text's load refuses a hooked q.
    for q in ["function{}()", "anywhere{}(), function{}()"] {
        let fired = fires_beside_g(q, &text_with(overload, q));
        assert!(
            fired
                .iter()
                .any(|found| found.form == UndecidedForm::NoJunkDefaultBound
                    && found.sentence.contains("Lblc, Lblp")
                    && !found.sentence.contains("Lblq")),
            "{q}: {fired:?}"
        );
    }
}

/// MEMGEN-2 (t396 (14): a sort variable in a `symbol-overload{}(..)` argument names the member at
/// every instance): a generator member whose result sort is a sort variable is a generator of the
/// default no junk at every sort, at its instance there, which krust does not count per instance.
/// Rather than read the theory without the defaults (a weaker theory, a value where it may have no
/// model), the text is refused in both modes (`nojunk-default-bound`, naming the member). The
/// contrast: the same member carrying `function{}()` is no generator, and nothing is refused on its
/// account.
#[test]
fn a_member_at_a_sort_variable_result_refuses_the_default_no_junk() {
    let module = "MEMVAR";
    let text = |z: &str| {
        (
            format!(
                r#"[]
module {module}
  sort SortR{{}} []
  symbol Lblc{{}}() : SortR{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbld{{}}() : SortR{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblz{{S}}(S) : S [{z}]
  symbol Lbly{{}}(SortR{{}}) : SortR{{}} [{z}]
  axiom{{R}} \equals{{SortR{{}}, R}} (Lblz{{SortR{{}}}}(K0:SortR{{}}), Lbly{{}}(K0:SortR{{}})) [symbol-overload{{}}(Lblz{{SortR{{}}}}(), Lbly{{}}())]
  axiom{{}} \rewrites{{SortR{{}}}} (Lblc{{}}(), Lbld{{}}()) []
endmodule []
"#
            ),
            "Lblc{}()".to_owned(),
            module.to_owned(),
        )
    };
    let anywhere = text("anywhere{}()");
    let fired = found(&anywhere.0, &anywhere.2);
    assert!(
        fired
            .iter()
            .any(|found| found.form == UndecidedForm::NoJunkDefaultBound
                && found.sentence.contains("Lblz")),
        "anywhere: {fired:?}"
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(&anywhere, mode).answer {
            DirectAnswer::Unsupported { cause, .. } => {
                assert!(cause.contains("Lblz"), "anywhere in {mode:?}: {cause}");
            }
            other => panic!("anywhere in {mode:?}: {other:?}"),
        }
    }
    let function = text("function{}()");
    let fired = found(&function.0, &function.2);
    assert!(
        !fired.iter().any(|found| found.sentence.contains("Lblz")),
        "function: {fired:?}"
    );
}

/// MEMGEN-2 guards against over-counting members (t396 (14), KCore's narrowing of 2026-12-05),
/// on the texts of KRS controls c5480, c5492 and c5510:
/// - c5480: s(S) : S, S's one constructor, beside the ground members g and m carrying
///   `function{}()`: no generators, so S has no finite term under t710's `generated` and the
///   default end is no model. No mode may give a value (a no model or a refusal stands).
/// - c5492: T's members Q, L and R carry `function{}()`, no generators; the ruled ends are a value
///   (default) and an open stop (strict). No mode may answer no model.
/// - c5510: the sort-parametric members h{Q}() : Q and k{Q}(Q) : Q carry `anywhere{}()` alone,
///   generators at each instance, and h{S}() is a base of S, so S has finite terms and the end is
///   {go}. No mode may answer no model (a value or a refusal stands).
#[test]
fn function_members_are_no_generators_and_parametric_members_no_base_loss() {
    let module = "MEMGUARD";
    let text = |body: &str, start: &str| {
        (
            format!("[]\nmodule {module}\n{body}\nendmodule []\n"),
            start.to_owned(),
            module.to_owned(),
        )
    };
    let c5480 = text(
        r"  sort SortS{} []
  sort SortP{} []
  symbol Lbls{}(SortS{}) : SortS{} [constructor{}()]
  symbol Lblg{}() : SortS{} [function{}()]
  symbol Lblm{}() : SortS{} [function{}()]
  symbol Lblgo{}() : SortP{} [constructor{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblg{}())) []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblm{}())) []
  axiom{R} \top{R}() [symbol-overload{}(Lblg{}(), Lblm{}())]",
        "Lblgo{}()",
    );
    let c5492 = text(
        r#"  sort SortT{} []
  sort SortE{} []
  sort SortV{} []
  sort SortP{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol Lblv{}() : SortV{} [constructor{}(), functional{}()]
  symbol Lblw{}() : SortE{} [constructor{}(), functional{}()]
  symbol Lblz{}() : SortT{} [constructor{}(), functional{}()]
  symbol Lblc{}(SortT{}) : SortT{} [constructor{}(), functional{}()]
  symbol LblQ{}(SortE{}, SortE{}) : SortT{} [anywhere{}(), function{}(), functional{}()]
  symbol LblL{}(SortV{}, SortE{}) : SortT{} [anywhere{}(), function{}(), functional{}()]
  symbol LblR{}(SortE{}, SortV{}) : SortT{} [anywhere{}(), function{}(), functional{}()]
  symbol Lblcheck{}(SortT{}, SortT{}) : SortP{} [constructor{}()]
  symbol Lblfound{}() : SortP{} [constructor{}()]
  symbol Lblother{}() : SortP{} [constructor{}()]
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, inj{SortV{}, SortE{}} (From:SortV{}))) [subsort{SortV{}, SortE{}}()]
  axiom{R} \exists{R} (Val:SortV{}, \equals{SortV{}, R} (Val:SortV{}, Lblv{}())) []
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, Lblw{}())) []
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lblz{}())) []
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lblc{}(K0:SortT{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, LblQ{}(K0:SortE{}, K1:SortE{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, LblL{}(K0:SortV{}, K1:SortE{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, LblR{}(K0:SortE{}, K1:SortV{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblcheck{}(K0:SortT{}, K1:SortT{}))) []
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblfound{}())) []
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblother{}())) []
  axiom{R} \top{R}() [symbol-overload{}(LblQ{}(), LblL{}())]
  axiom{R} \top{R}() [symbol-overload{}(LblQ{}(), LblR{}())]
  axiom{} \rewrites{SortP{}} (Lblcheck{}(X:SortT{}, X:SortT{}), Lblfound{}()) [priority{}("40")]
  axiom{} \rewrites{SortP{}} (Lblcheck{}(X:SortT{}, Z:SortT{}), Lblother{}()) []"#,
        "Lblcheck{}(Y:SortT{}, Lblc{}(Y:SortT{}))",
    );
    let c5510 = text(
        r"  sort SortS{} []
  sort SortP{} []
  symbol Lbls{}(SortS{}) : SortS{} [constructor{}()]
  symbol Lblh{Q}() : Q [anywhere{}()]
  symbol Lblk{Q}(Q) : Q [anywhere{}()]
  symbol Lblgo{}() : SortP{} [constructor{}()]
  axiom{R} \top{R}() [symbol-overload{}(Lblh{}(), Lblk{}())]",
        "Lblgo{}()",
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let answer = record(&c5480, mode).answer;
        assert!(
            !matches!(answer, DirectAnswer::Finals(_)),
            "c5480 in {mode:?}: {answer:?}"
        );
        for (name, inputs) in [("c5492", &c5492), ("c5510", &c5510)] {
            let answer = record(inputs, mode).answer;
            assert!(
                !matches!(answer, DirectAnswer::NoModel { .. }),
                "{name} in {mode:?}: {answer:?}"
            );
        }
    }
}

/// NJONE-3 (3): two generators a and b of D's no-junk sentence forced equal by a written
/// equality, beside f(a()) = 1 and f(b()) = 2 and the run go => box(f(a())). f at the one element
/// a() and b() denote is 1 and 2, which the domain tells apart: no model (kk:t836's clause (a), two
/// equations applying at one argument with values the text makes apart). krust decides no model
/// or refuses; a final (box(1) or box(2)) would be a wrong value. Pinned with a and b both
/// constructors and the equality written as a plain axiom or in kompile's equation shape: the
/// load refuses each. (With a declared `function{}()` and the equation `a() = b()` the default
/// answers box(2), a wrong value outside the no-junk bound, reported by NJONE-3, not pinned here.)
#[test]
fn generators_forced_equal_by_a_written_equality_never_answer_a_value() {
    let module = "NJONE-THREE-EQUAL";
    let inputs = |a_attributes: &str, equality: &str| {
        let definition = format!(
            r#"[]
module {module}
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  sort SortD{{}} []
  sort SortP{{}} []
  symbol Lbla{{}}() : SortD{{}} [{a_attributes}]
  symbol Lblb{{}}() : SortD{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblgo{{}}() : SortP{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblbox{{}}(SortInt{{}}) : SortP{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblf{{}}(SortD{{}}) : SortInt{{}} [function{{}}(), functional{{}}()]
  axiom{{}} \or{{SortD{{}}}} (Lbla{{}}(), Lblb{{}}(), \bottom{{SortD{{}}}}()) [constructor{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortD{{}}, R}} (X0:SortD{{}}, Lbla{{}}()), \top{{R}} ())), \equals{{SortInt{{}}, R}} (Lblf{{}}(X0:SortD{{}}), \and{{SortInt{{}}}} (\dv{{SortInt{{}}}}("1"), \top{{SortInt{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortD{{}}, R}} (X0:SortD{{}}, Lblb{{}}()), \top{{R}} ())), \equals{{SortInt{{}}, R}} (Lblf{{}}(X0:SortD{{}}), \and{{SortInt{{}}}} (\dv{{SortInt{{}}}}("2"), \top{{SortInt{{}}}} ()))) []
{equality}
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), Lblbox{{}}(Lblf{{}}(Lbla{{}}()))) []
endmodule []
"#
        );
        (definition, "Lblgo{}()".to_owned(), module.to_owned())
    };
    let constructor = "constructor{}(), functional{}()";
    let equation = r"  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortD{}, R} (Lbla{}(), \and{SortD{}} (Lblb{}(), \top{SortD{}} ()))) []";
    for (name, a_attributes, equality) in [
        (
            "plain",
            constructor,
            r"  axiom{R} \equals{SortD{}, R} (Lbla{}(), Lblb{}()) []",
        ),
        ("equation shape at a constructor", constructor, equation),
    ] {
        let (definition, start, module) = inputs(a_attributes, equality);
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            match direct_record(&definition, &module, &start, BUDGET, mode) {
                Ok(DirectRecord {
                    answer: DirectAnswer::Unsupported { ticket, cause },
                    ..
                }) => assert!(
                    ticket == "KK-KRUST-L3-AXIOM" && cause.starts_with("the load refuses the text"),
                    "{name} in {mode:?}: {ticket} {cause}"
                ),
                Ok(record) => panic!("{name} in {mode:?}: {:?}", record.answer),
                Err(failure) => panic!("{name} in {mode:?}: {failure:?}"),
            }
        }
    }
    // The contrast: without the equality the run answers box(1).
    let (definition, start, module) = inputs(constructor, "");
    let answer = direct_record(
        &definition,
        &module,
        &start,
        BUDGET,
        ReadingModeArg::Default,
    )
    .unwrap()
    .answer;
    assert!(matches!(answer, DirectAnswer::Finals(_)), "{answer:?}");
}

/// NJONE-4 (C), probe P2 of NJONE-3: D's no-junk sentence lists a, b and c, a a function
/// generator (`function{}()`, its equation a() = b()), beside q : D -> D with q(a()) = b() and
/// q(b()) = c(). A function generator is never free, so q's equation at a() applies q: the bound
/// refuses in both modes, wherever the run goes (go => d). q's values at a() and b() are b's and
/// c's elements, which the written no-confusion holds apart, and a() is b()'s element: under the
/// bound the count bears on them.
///
/// Moved (cause: OVLAP-2 meets NJONE-6: a reading-free refusal outranks the count refusal,
/// NJONE-2's refusing_sentence order; no value moved): q's argument pattern at a(), a function,
/// beside q's equation of the same number at b() is an equated argument no check decides. Both
/// sentences are found; the equated argument rests on no reading, so both modes report it.
#[test]
fn a_no_junk_bound_counts_an_equation_at_a_function_generator() {
    let definition = r#"[]
module P2
  sort SortD{} []
  sort SortP{} []
  symbol Lbla{}() : SortD{} [function{}(), functional{}()]
  symbol Lblb{}() : SortD{} [constructor{}(), functional{}()]
  symbol Lblc{}() : SortD{} [constructor{}(), functional{}()]
  symbol Lblgo{}() : SortP{} [constructor{}(), functional{}()]
  symbol Lbld{}() : SortP{} [constructor{}(), functional{}()]
  symbol Lblr{}(SortD{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblq{}(SortD{}) : SortD{} [function{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lbla{}())) []
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblb{}())) []
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblc{}())) []
  axiom{} \not{SortD{}} (\and{SortD{}} (Lblb{}(), Lblc{}())) []
  axiom{} \or{SortD{}} (Lbla{}(), Lblb{}(), Lblc{}(), \bottom{SortD{}}()) [constructor{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortD{}, R} (Lbla{}(), \and{SortD{}} (Lblb{}(), \top{SortD{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lbla{}()), \top{R} ())), \equals{SortD{}, R} (Lblq{}(X0:SortD{}), \and{SortD{}} (Lblb{}(), \top{SortD{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lblb{}()), \top{R} ())), \equals{SortD{}, R} (Lblq{}(X0:SortD{}), \and{SortD{}} (Lblc{}(), \top{SortD{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblgo{}(), Lbld{}()) []
endmodule []
"#;
    let bounds = no_junk_bounds(&(definition.to_owned(), String::new(), "P2".to_owned()));
    assert!(
        bounds
            .iter()
            .any(|(_, sentence)| sentence.contains("beside Lblq ")),
        "{bounds:?}"
    );
    let found = found(definition, "P2");
    assert!(
        found
            .iter()
            .any(|found| found.form == UndecidedForm::EquationArgumentEquated
                && found.sentence.contains("applies Lbla")),
        "{found:?}"
    );
    for start in ["Lblgo{}()", "Lblr{}(Lblq{}(Lbla{}()))"] {
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            match direct_record(definition, "P2", start, BUDGET, mode) {
                Ok(DirectRecord {
                    answer: DirectAnswer::Unsupported { ticket, cause },
                    ..
                }) => assert!(
                    ticket == tickets::EQ_ARG_EQUATED
                        && cause.contains("(equation-argument-equated)"),
                    "{start} in {mode:?}: {ticket} {cause}"
                ),
                Ok(record) => panic!("{start} in {mode:?}: {:?}", record.answer),
                Err(failure) => panic!("{start} in {mode:?}: {failure:?}"),
            }
        }
    }
}

/// NJONE-4 (C), NJONE-6 (B): a text in kompile's shape of an enum sort Color, its no-junk sentence
/// listing the constructors red and green, with a projection-like function get : Box -> Color
/// defined by get(box(C)) = C (box a constructor, Box's no-junk sentence listing it), and
/// f : Color -> Int with f(red()) = 1 and f(green()) = 2. get's one equation is at a free
/// generator's term, covers Box (every element is a box(c)) and gives a bound variable: get's
/// value is determined at every argument, so no application of it counts, the rewrite's
/// included (B), and go => out(f(red())) answers out(1), as does go => out(f(get(box(red())))).
/// A function wrap with wrap(C) = box(C) leaves box free (NJONE-5 (2): a function's term equated
/// with box's gives wrap's value): the same answer.
///
/// Contrast: an argument a requires constrains (pick is not determined), found and refused only
/// where the run meets pick at an argument the requires excludes (NJONE-9's demand route).
///
/// NJCOV meets NJONE-6: wrap declared with no equation is a function whose application no
/// evaluation computes, at Box, whose one generator get's equation covers at get's argument. No
/// sentence applies it, so the bound finds nothing, but a start may apply it beneath get, where
/// the run leaves get's application as written though the no-junk sentence makes it a color: the
/// text refuses at the coverage (`nojunk-coverage`). Moved: wrap's declaration was written in
/// every case here, unequated but in the wrap case; it is now written only beside its equation.
#[test]
fn an_enum_with_a_function_defined_at_free_generators_answers_its_value() {
    let module = "NJONE-FOUR-ENUM";
    let inputs = |extra: &str, rewrite: &str| {
        let definition = format!(
            r#"[]
module {module}
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  sort SortColor{{}} []
  sort SortBox{{}} []
  sort SortP{{}} []
  symbol Lblred{{}}() : SortColor{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblgreen{{}}() : SortColor{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblbox{{}}(SortColor{{}}) : SortBox{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblget{{}}(SortBox{{}}) : SortColor{{}} [function{{}}()]
  symbol Lblf{{}}(SortColor{{}}) : SortInt{{}} [function{{}}()]
  symbol Lblgo{{}}() : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblout{{}}(SortInt{{}}) : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortColor{{}}, \equals{{SortColor{{}}, R}} (Val:SortColor{{}}, Lblred{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortColor{{}}, \equals{{SortColor{{}}, R}} (Val:SortColor{{}}, Lblgreen{{}}())) [functional{{}}()]
  axiom{{}} \or{{SortColor{{}}}} (Lblred{{}}(), Lblgreen{{}}(), \bottom{{SortColor{{}}}}()) [constructor{{}}()]
  axiom{{}} \or{{SortBox{{}}}} (\exists{{SortBox{{}}}} (C:SortColor{{}}, Lblbox{{}}(C:SortColor{{}})), \bottom{{SortBox{{}}}}()) [constructor{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortBox{{}}, R}} (X0:SortBox{{}}, Lblbox{{}}(C:SortColor{{}})), \top{{R}} ())), \equals{{SortColor{{}}, R}} (Lblget{{}}(X0:SortBox{{}}), \and{{SortColor{{}}}} (C:SortColor{{}}, \top{{SortColor{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortColor{{}}, R}} (X0:SortColor{{}}, Lblred{{}}()), \top{{R}} ())), \equals{{SortInt{{}}, R}} (Lblf{{}}(X0:SortColor{{}}), \and{{SortInt{{}}}} (\dv{{SortInt{{}}}}("1"), \top{{SortInt{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortColor{{}}, R}} (X0:SortColor{{}}, Lblgreen{{}}()), \top{{R}} ())), \equals{{SortInt{{}}, R}} (Lblf{{}}(X0:SortColor{{}}), \and{{SortInt{{}}}} (\dv{{SortInt{{}}}}("2"), \top{{SortInt{{}}}} ()))) []
{extra}
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), {rewrite}) []
endmodule []
"#
        );
        (definition, "Lblgo{}()".to_owned(), module.to_owned())
    };
    let plain = "Lblout{}(Lblf{}(Lblred{}()))";
    let wrap_declared = r"  symbol Lblwrap{}(SortColor{}) : SortBox{} [function{}()]";
    let wrap = format!(
        r"{wrap_declared}
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortColor{{}}, R}} (X0:SortColor{{}}, C:SortColor{{}}), \top{{R}} ())), \equals{{SortBox{{}}, R}} (Lblwrap{{}}(X0:SortColor{{}}), \and{{SortBox{{}}}} (Lblbox{{}}(C:SortColor{{}}), \top{{SortBox{{}}}} ()))) []"
    );
    for (name, defined) in [
        ("defined", inputs("", plain)),
        ("box beside wrap", inputs(&wrap, plain)),
        (
            "get applied by the rewrite",
            inputs("", "Lblout{}(Lblf{}(Lblget{}(Lblbox{}(Lblred{}()))))"),
        ),
    ] {
        assert!(
            no_junk_bounds(&defined).is_empty(),
            "{name}: {:?}",
            no_junk_bounds(&defined)
        );
        match record(&defined, ReadingModeArg::Default).answer {
            DirectAnswer::Finals(finals) => {
                let printed = format!("{finals:?}");
                assert!(
                    printed.contains("Lblout") && printed.contains("\"1\""),
                    "{name}: {printed}"
                );
            }
            other => panic!("{name}: {other:?}"),
        }
    }
    // A requires conjunct constraining the argument variable (X0 = box(red())), not a membership:
    // pick is not determined. Moved (NJONE-9, KCore's demand route): its own equation, which
    // gives pick(X0)'s value where the requires holds, demands nothing of it, so nothing is found
    // before the run and the run that never meets pick answers out(1); a run that meets
    // pick(box(green())), where the requires fails, refuses there. Moved (NJCOV-2b, the coverage
    // checked at every state the run visits): the run reaches f(pick(box(green()))) unevaluated,
    // though Color's written no-junk sentence makes pick's application red's or green's element,
    // at each of which f's equations give a value. That refusal rests on no reading and is named
    // ahead of the no-junk count's bound beside pick: the ticket moves to the coverage's.
    let constrained = r"  symbol Lblpick{}(SortBox{}) : SortColor{} [function{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\equals{SortBox{}, R} (X0:SortBox{}, Lblbox{}(Lblred{}())), \top{R} ())), \equals{SortColor{}, R} (Lblpick{}(X0:SortBox{}), \and{SortColor{}} (Lblgreen{}(), \top{SortColor{}} ()))) []";
    let contrast = inputs(constrained, plain);
    assert!(
        no_junk_bounds(&contrast).is_empty(),
        "{:?}",
        no_junk_bounds(&contrast)
    );
    match record(&contrast, ReadingModeArg::Default).answer {
        DirectAnswer::Finals(finals) => {
            let printed = format!("{finals:?}");
            assert!(
                printed.contains("Lblout") && printed.contains("\"1\""),
                "{printed}"
            );
        }
        other => panic!("{other:?}"),
    }
    let met = inputs(
        constrained,
        "Lblout{}(Lblf{}(Lblpick{}(Lblbox{}(Lblgreen{}()))))",
    );
    match record(&met, ReadingModeArg::Default).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::NOJUNK_COVERAGE, "{cause}");
            assert!(
                cause.contains("beside Lblpick, whose application the run reached unevaluated")
                    && cause.contains("(nojunk-coverage)"),
                "{cause}"
            );
        }
        other => panic!("{other:?}"),
    }
    // NJCOV meets NJONE-6: wrap declared, no equation.
    let unequated = inputs(wrap_declared, plain);
    assert!(
        no_junk_bounds(&unequated).is_empty(),
        "{:?}",
        no_junk_bounds(&unequated)
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(&unequated, mode).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::NOJUNK_COVERAGE, "{mode:?}: {cause}");
                assert!(cause.contains("beside Lblwrap,"), "{mode:?}: {cause}");
            }
            other => panic!("{mode:?}: {other:?}"),
        }
    }
}

/// NJONE-6 (B, KCore 2026-12-05): an enum End = le | be in kompile's shape, with kompile's
/// projection project : K -> End (its left inverse project(kseq(inj(V), dotk())) = V and its
/// exact-domain \ceil sentence), a covered function flip (flip(le()) = be(), flip(be()) = le()),
/// and go => out(code(flip(project(kseq(inj(le()), dotk()))))), code : End -> Int. Every
/// application of a symbol that is no generator at End is determined by exempt sentences: nothing
/// is found, and the run answers out(2).
///
/// q with q(le()) = be() only, not covered, applied by the rewrite alone (NJONE-9's demand route):
/// met at le() the run answers out(2); met at be() it refuses where it meets q(be()).
///
/// Contrasts, each found and refused (the no-junk count's ticket):
/// - project given a third sentence, project(dotk()) = le(): no longer the projection's two (its
///   exact-domain sentence demands a value of it);
/// - three constants c1, c2, c3 at End, no generators, pairwise apart by written sentences: the
///   pigeonhole, which no equation determines.
///
/// NJCOV meets NJONE-6 at the pigeonhole: c1 is a function with no equation at End, whose
/// generators code's equations cover at code's argument, so the no-junk coverage is found beside
/// it too. Its refusal rests on no reading (the run leaves code(c1()) as written whatever the
/// generators' count), the bound's on t400's and t397's: the reading-free refusal is named first
/// ([`k_rust::whole_text::refusing_sentence`]), and the bound is still found. Moved: the
/// pigeonhole's ticket from the no-junk count's to the coverage's.
#[test]
fn a_no_junk_bound_sets_apart_the_symbols_exempt_sentences_determine() {
    let module = "NJONE-SIX-DETERMINED";
    let inputs = |extra: &str, rewrite: &str| {
        let definition = format!(
            r#"[]
module {module}
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  sort SortEnd{{}} []
  sort SortK{{}} []
  sort SortKItem{{}} []
  sort SortP{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  symbol kseq{{}}(SortKItem{{}}, SortK{{}}) : SortK{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol dotk{{}}() : SortK{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblle{{}}() : SortEnd{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblbe{{}}() : SortEnd{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblproject{{}}(SortK{{}}) : SortEnd{{}} [function{{}}()]
  symbol Lblflip{{}}(SortEnd{{}}) : SortEnd{{}} [function{{}}(), functional{{}}()]
  symbol Lblcode{{}}(SortEnd{{}}) : SortInt{{}} [function{{}}(), functional{{}}()]
  symbol Lblgo{{}}() : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblout{{}}(SortInt{{}}) : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortKItem{{}}, \equals{{SortKItem{{}}, R}} (Val:SortKItem{{}}, inj{{SortEnd{{}}, SortKItem{{}}}} (From:SortEnd{{}}))) [subsort{{SortEnd{{}}, SortKItem{{}}}}()]
  axiom{{}} \or{{SortEnd{{}}}} (Lblle{{}}(), Lblbe{{}}(), \bottom{{SortEnd{{}}}}()) [constructor{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortK{{}}, R}} (X0:SortK{{}}, kseq{{}}(inj{{SortEnd{{}}, SortKItem{{}}}}(VarK:SortEnd{{}}), dotk{{}}())), \top{{R}} ())), \equals{{SortEnd{{}}, R}} (Lblproject{{}}(X0:SortK{{}}), \and{{SortEnd{{}}}} (VarK:SortEnd{{}}, \top{{SortEnd{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\top{{R}} (), \equals{{R, R}} (\ceil{{SortEnd{{}}, R}} (Lblproject{{}}(SelectorInput:SortK{{}})), \exists{{R}} (VarK:SortEnd{{}}, \equals{{SortK{{}}, R}} (SelectorInput:SortK{{}}, kseq{{}}(inj{{SortEnd{{}}, SortKItem{{}}}}(VarK:SortEnd{{}}), dotk{{}}()))))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortEnd{{}}, R}} (X0:SortEnd{{}}, Lblle{{}}()), \top{{R}} ())), \equals{{SortEnd{{}}, R}} (Lblflip{{}}(X0:SortEnd{{}}), \and{{SortEnd{{}}}} (Lblbe{{}}(), \top{{SortEnd{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortEnd{{}}, R}} (X0:SortEnd{{}}, Lblbe{{}}()), \top{{R}} ())), \equals{{SortEnd{{}}, R}} (Lblflip{{}}(X0:SortEnd{{}}), \and{{SortEnd{{}}}} (Lblle{{}}(), \top{{SortEnd{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortEnd{{}}, R}} (X0:SortEnd{{}}, Lblle{{}}()), \top{{R}} ())), \equals{{SortInt{{}}, R}} (Lblcode{{}}(X0:SortEnd{{}}), \and{{SortInt{{}}}} (\dv{{SortInt{{}}}}("1"), \top{{SortInt{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortEnd{{}}, R}} (X0:SortEnd{{}}, Lblbe{{}}()), \top{{R}} ())), \equals{{SortInt{{}}, R}} (Lblcode{{}}(X0:SortEnd{{}}), \and{{SortInt{{}}}} (\dv{{SortInt{{}}}}("2"), \top{{SortInt{{}}}} ()))) []
{extra}
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), {rewrite}) []
endmodule []
"#
        );
        (definition, "Lblgo{}()".to_owned(), module.to_owned())
    };
    let plain = "Lblout{}(Lblcode{}(Lblflip{}(Lblproject{}(kseq{}(inj{SortEnd{}, SortKItem{}}(Lblle{}()), dotk{}())))))";
    let determined = inputs("", plain);
    assert!(
        no_junk_bounds(&determined).is_empty(),
        "{:?}",
        no_junk_bounds(&determined)
    );
    match record(&determined, ReadingModeArg::Default).answer {
        DirectAnswer::Finals(finals) => {
            let printed = format!("{finals:?}");
            assert!(
                printed.contains("Lblout") && printed.contains("\"2\""),
                "{printed}"
            );
        }
        other => panic!("{other:?}"),
    }
    let uncovered = r"  symbol Lblq{}(SortEnd{}) : SortEnd{} [function{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortEnd{}, R} (X0:SortEnd{}, Lblle{}()), \top{R} ())), \equals{SortEnd{}, R} (Lblq{}(X0:SortEnd{}), \and{SortEnd{}} (Lblbe{}(), \top{SortEnd{}} ()))) []";
    let third = r"  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortK{}, R} (X0:SortK{}, dotk{}()), \top{R} ())), \equals{SortEnd{}, R} (Lblproject{}(X0:SortK{}), \and{SortEnd{}} (Lblle{}(), \top{SortEnd{}} ()))) []";
    let pigeonhole = r"  symbol Lblc1{}() : SortEnd{} [function{}(), functional{}()]
  symbol Lblc2{}() : SortEnd{} [function{}(), functional{}()]
  symbol Lblc3{}() : SortEnd{} [function{}(), functional{}()]
  axiom{} \not{SortEnd{}} (\and{SortEnd{}} (Lblc1{}(), Lblc2{}())) []
  axiom{} \not{SortEnd{}} (\and{SortEnd{}} (Lblc1{}(), Lblc3{}())) []
  axiom{} \not{SortEnd{}} (\and{SortEnd{}} (Lblc2{}(), Lblc3{}())) []";
    // Moved (NJONE-9, KCore's demand route): q is not covered, but only its own equation and the
    // rewrite's right side apply it, so nothing is found before the run. Met at le(), where its
    // equation gives be(), the run answers out(2); met at be(), which no equation covers, q(be())
    // stays unevaluated in the final and the run refuses there. Moved (NJCOV-2b, the coverage
    // checked at every state the run visits): the run reaches code(q(be())) unevaluated, though
    // End's written no-junk sentence makes q(be()) le's or be's element, at each of which code's
    // equations give a value. That refusal rests on no reading and is named ahead of the no-junk
    // count's bound beside q: the ticket moves from the count's to the coverage's.
    let met_covered = inputs(uncovered, "Lblout{}(Lblcode{}(Lblq{}(Lblle{}())))");
    assert!(
        no_junk_bounds(&met_covered).is_empty(),
        "{:?}",
        no_junk_bounds(&met_covered)
    );
    match record(&met_covered, ReadingModeArg::Default).answer {
        DirectAnswer::Finals(finals) => {
            let printed = format!("{finals:?}");
            assert!(
                printed.contains("Lblout") && printed.contains("\"2\""),
                "{printed}"
            );
        }
        other => panic!("q met at le: {other:?}"),
    }
    match record(
        &inputs(uncovered, "Lblout{}(Lblcode{}(Lblq{}(Lblbe{}())))"),
        ReadingModeArg::Default,
    )
    .answer
    {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::NOJUNK_COVERAGE, "q met at be: {cause}");
            assert!(
                cause.contains("beside Lblq, whose application the run reached unevaluated")
                    && cause.contains("(nojunk-coverage)"),
                "q met at be: {cause}"
            );
        }
        other => panic!("q met at be: {other:?}"),
    }
    for (name, symbol, contrast, expected) in [
        (
            "a third sentence of project",
            "Lblproject",
            inputs(third, plain),
            tickets::NOJUNK_COUNT,
        ),
        (
            "the pigeonhole",
            "Lblc1",
            inputs(pigeonhole, plain),
            tickets::NOJUNK_COVERAGE,
        ),
    ] {
        let bounds = no_junk_bounds(&contrast);
        assert!(
            bounds
                .iter()
                .any(|(_, sentence)| sentence.contains(&format!("beside {symbol} "))),
            "{name}: {bounds:?}"
        );
        match record(&contrast, ReadingModeArg::Default).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, expected, "{name}: {cause}");
            }
            other => panic!("{name}: {other:?}"),
        }
    }
}

/// NJONE-7 (1, KCore B "in the start"): the start applies as an axiom does. D = a | b, a 2-element
/// enum, beside a constant h at D, no generator, applied ONLY by the start r(h()) (no sentence of
/// the theory applies it, so the text alone finds nothing). With h undetermined, the run refuses
/// naming h and the start (Default at the no-junk count, Strict at the open points its bound
/// rests on); with h determined by the covered
/// exempt equation h() = a(), the same run answers r(h()).
#[test]
fn a_no_junk_bound_reads_the_symbols_the_start_applies() {
    let module = "NJONE-SEVEN-START";
    let inputs = |extra: &str| {
        let definition = format!(
            r#"[]
module {module}
  sort SortD{{}} []
  sort SortP{{}} []
  symbol Lbla{{}}() : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblb{{}}() : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblh{{}}() : SortD{{}} [function{{}}(), functional{{}}()]
  symbol Lblr{{}}(SortD{{}}) : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblh{{}}())) [functional{{}}()]
  axiom{{}} \or{{SortD{{}}}} (Lbla{{}}(), Lblb{{}}(), \bottom{{SortD{{}}}}()) [constructor{{}}()]
{extra}
endmodule []
"#
        );
        (definition, "Lblr{}(Lblh{}())".to_owned(), module.to_owned())
    };
    let undetermined = inputs("");
    // The theory alone applies h nowhere: the start is what finds it.
    assert!(
        no_junk_bounds(&undetermined).is_empty(),
        "{:?}",
        no_junk_bounds(&undetermined)
    );
    // The bound rests on the generators' value-count readings: Default takes them and refuses at
    // the count, Strict stops open at their points.
    for (mode, expected) in [
        (ReadingModeArg::Default, tickets::NOJUNK_COUNT),
        (ReadingModeArg::Strict, tickets::STRICT_STOP),
    ] {
        match record(&undetermined, mode).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, expected, "{mode:?}: {cause}");
                assert!(
                    cause.contains("beside Lblh ") && cause.contains("which the start applies"),
                    "{mode:?}: {cause}"
                );
            }
            other => panic!("{mode:?}: {other:?}"),
        }
    }
    // Read a different start first and then revisit it after the start that demands h.
    // The session's immutable analysis must leave the request's no-junk findings independent.
    let (definition, _, module) = &undetermined;
    let quiet = parse_pattern(r"Lblr{}(Lbla{}())").unwrap();
    let demanding = parse_pattern(r"Lblr{}(Lblh{}())").unwrap();
    let fresh = |start| {
        k_rust::backend::Backend::new(definition, module, Default::default())
            .unwrap()
            .text_sentences_from(None, Some(start))
            .unwrap()
    };
    let backend = k_rust::backend::Backend::new(definition, module, Default::default()).unwrap();
    let quiet_result = fresh(&quiet);
    let demanding_result = fresh(&demanding);
    assert_ne!(quiet_result, demanding_result);
    for (start, expected) in [
        (&quiet, &quiet_result),
        (&demanding, &demanding_result),
        (&quiet, &quiet_result),
    ] {
        assert_eq!(
            &backend.text_sentences_from(None, Some(start)).unwrap(),
            expected
        );
    }

    let determined = inputs(
        r"  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortD{}, R} (Lblh{}(), \and{SortD{}} (Lbla{}(), \top{SortD{}} ()))) []",
    );
    match record(&determined, ReadingModeArg::Default).answer {
        DirectAnswer::Finals(finals) => {
            let printed = format!("{finals:?}");
            assert!(printed.contains("Lblr"), "{printed}");
        }
        other => panic!("{other:?}"),
    }
}

/// NJONE-9 (KCore's demand route, 2026-12-05): S = a | b | c | d, its no-junk sentence written,
/// f : S -> S a function with equations at a and b only (f(a) = b, f(b) = c), so f is not
/// determined: f(c) has none or one value (kk:t13-fn-no-equation's default), and where one, some
/// generator's. The bound bears on f only where something demands a value of an application of
/// it:
/// - f(c) only in the right side of g(d) = f(c), g a function with no one-value fact, and the run
///   meets f only at a (go => r(f(a()))), where its equation gives b: nothing is found, and the
///   run answers r(b);
/// - the start applies f(c) (r(f(c()))): found before the run, refused (Default at the count,
///   Strict at the points the bound rests on);
/// - a written \not(\and(f(c), a())): a sentence demands it, found before the run; the sentence,
///   carrying constructor{}() at a ground argument, is read by no reader as what it states, so
///   `constructor-axiom-unread` refuses first in both modes (NJUNREAD);
/// - go => r(f(c())): nothing is found before the run; the run reaches r(f(c())), f(c) left
///   unevaluated, and refuses there, naming the same form.
#[test]
fn a_no_junk_bound_counts_an_application_only_where_something_demands_it() {
    let module = "NJONE-NINE-DEMAND";
    let inputs = |extra: &str, target: &str, start: &str| {
        let definition = format!(
            r#"[]
module {module}
  sort SortS{{}} []
  sort SortP{{}} []
  symbol Lbla{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblb{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblc{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lbld{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblf{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
  symbol Lblg{{}}(SortS{{}}) : SortS{{}} [function{{}}()]
  symbol Lblgo{{}}() : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblr{{}}(SortS{{}}) : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  axiom{{}} \or{{SortS{{}}}} (Lbla{{}}(), Lblb{{}}(), Lblc{{}}(), Lbld{{}}(), \bottom{{SortS{{}}}}()) [constructor{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortS{{}}, R}} (X0:SortS{{}}, Lbla{{}}()), \top{{R}} ())), \equals{{SortS{{}}, R}} (Lblf{{}}(X0:SortS{{}}), \and{{SortS{{}}}} (Lblb{{}}(), \top{{SortS{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortS{{}}, R}} (X0:SortS{{}}, Lblb{{}}()), \top{{R}} ())), \equals{{SortS{{}}, R}} (Lblf{{}}(X0:SortS{{}}), \and{{SortS{{}}}} (Lblc{{}}(), \top{{SortS{{}}}} ()))) []
{extra}
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), {target}) []
endmodule []
"#
        );
        (definition, start.to_owned(), module.to_owned())
    };
    let right_side = r"  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, Lbld{}()), \top{R} ())), \equals{SortS{}, R} (Lblg{}(X0:SortS{}), \and{SortS{}} (Lblf{}(Lblc{}()), \top{SortS{}} ()))) []";
    let never_met = inputs(right_side, "Lblr{}(Lblf{}(Lbla{}()))", "Lblgo{}()");
    assert!(
        no_junk_bounds(&never_met).is_empty(),
        "{:?}",
        no_junk_bounds(&never_met)
    );
    match record(&never_met, ReadingModeArg::Default).answer {
        DirectAnswer::Finals(finals) => {
            let printed = format!("{finals:?}");
            assert!(
                printed.contains("Lblr") && printed.contains("Lblb") && !printed.contains("Lblf"),
                "{printed}"
            );
        }
        other => panic!("{other:?}"),
    }
    // A strict run stops at its own open point at f(a) (the step reads the constants' one value),
    // never at the bound.
    match record(&never_met, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "Strict: {cause}");
            assert!(!cause.contains("nojunk-bound"), "Strict: {cause}");
        }
        other => panic!("Strict: {other:?}"),
    }
    // Each refusing case, with what its cause names. A strict run that stops at its own open
    // point before it reaches a state has no state for the bound to meet (`found_before`
    // false): it stops all the same, with no final.
    let refused = |name: &str, inputs: &(String, String, String), by: &str, found_before: bool| {
        for (mode, expected) in [
            (ReadingModeArg::Default, tickets::NOJUNK_COUNT),
            (ReadingModeArg::Strict, tickets::STRICT_STOP),
        ] {
            match record(inputs, mode).answer {
                DirectAnswer::Unsupported { ticket, cause } => {
                    assert_eq!(ticket, expected, "{name} {mode:?}: {cause}");
                    assert!(
                        (mode == ReadingModeArg::Strict && !found_before)
                            || (cause.contains("beside Lblf ") && cause.contains(by)),
                        "{name} {mode:?}: {cause}"
                    );
                }
                other => panic!("{name} {mode:?}: {other:?}"),
            }
        }
    };
    let started = inputs("", "Lblr{}(Lbla{}())", "Lblr{}(Lblf{}(Lblc{}()))");
    assert!(no_junk_bounds(&started).is_empty());
    refused("the start", &started, "which the start applies", true);
    let apart = inputs(
        r"  axiom{} \not{SortS{}} (\and{SortS{}} (Lblf{}(Lblc{}()), Lbla{}())) [constructor{}()]",
        "Lblr{}(Lbla{}())",
        "Lblgo{}()",
    );
    let bounds = no_junk_bounds(&apart);
    assert!(
        bounds
            .iter()
            .any(|(_, sentence)| sentence.contains("beside Lblf ")),
        "{bounds:?}"
    );
    // The apartness is at a ground argument, a shape no reader reads as what it states (NJUNREAD):
    // the reading-free `constructor-axiom-unread` refusal names it first in both modes, over the
    // bound, which still finds the demand (above).
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(&apart, mode).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(
                    ticket,
                    tickets::UNREAD_CONSTRUCTOR_AXIOM,
                    "{mode:?}: {cause}"
                );
                assert!(
                    cause.contains("(constructor-axiom-unread)"),
                    "{mode:?}: {cause}"
                );
            }
            other => panic!("a written apartness {mode:?}: {other:?}"),
        }
    }
    let reached = inputs("", "Lblr{}(Lblf{}(Lblc{}()))", "Lblgo{}()");
    assert!(
        no_junk_bounds(&reached).is_empty(),
        "{:?}",
        no_junk_bounds(&reached)
    );
    let met = run_met_bounds(&reached);
    assert!(
        met.iter()
            .any(|(_, sentence)| sentence.contains("beside Lblf ")),
        "{met:?}"
    );
    refused(
        "the run",
        &reached,
        "which the run meets where nothing determines it",
        false,
    );
}

/// NJONE-7 (2, KCore's ruling A, its t396 bullet): D = z | s(D), recursive, so its generators
/// build infinitely many terms and no finite bound is found; h at D, no generator, applied by
/// go => r(h()).
/// - Not free, B failing: D's no-junk sentence also lists e, a function generator (never free)
///   with e() = s(z()) (which ties s too, a generator's term equated with e's), and h has no
///   equation: the nojunk-unfree sentence is found; Default
///   answers r(h()) recording constructor-attribute-meaning = constructors-unless-equated, Strict
///   stops open at constructor-attribute-meaning alone.
/// - Not free, B holding: the same with h() = z(), a covered exempt equation: nothing is found
///   and nothing of t396 is recorded.
/// - Free, B failing: without e, every generator free: nothing is found.
#[test]
fn a_no_junk_sentence_at_an_infinite_sort_not_free_opens_t396_in_strict() {
    let module = "NJONE-SEVEN-UNFREE";
    let inputs = |listed: &str, extra: &str| {
        let definition = format!(
            r#"[]
module {module}
  sort SortD{{}} []
  sort SortP{{}} []
  symbol Lblz{{}}() : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lbls{{}}(SortD{{}}) : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblh{{}}() : SortD{{}} [function{{}}(), functional{{}}()]
  symbol Lblgo{{}}() : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblr{{}}(SortD{{}}) : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblh{{}}())) [functional{{}}()]
  axiom{{}} \or{{SortD{{}}}} (Lblz{{}}(), \exists{{SortD{{}}}} (X:SortD{{}}, Lbls{{}}(X:SortD{{}})), {listed}\bottom{{SortD{{}}}}()) [constructor{{}}()]
{extra}
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), Lblr{{}}(Lblh{{}}())) []
endmodule []
"#
        );
        (definition, "Lblgo{}()".to_owned(), module.to_owned())
    };
    let listed = "Lble{}(), ";
    let tie = r"  symbol Lble{}() : SortD{} [function{}(), functional{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortD{}, R} (Lble{}(), \and{SortD{}} (Lbls{}(Lblz{}()), \top{SortD{}} ()))) []";
    let determined_h = r"  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortD{}, R} (Lblh{}(), \and{SortD{}} (Lblz{}(), \top{SortD{}} ()))) []";
    let constructor_reading = k_rust::direct_answer::reading_id(
        "constructor-attribute-meaning",
        "constructors-unless-equated",
    )
    .unwrap();
    let unfree_forms = |inputs: &(String, String, String)| {
        found(&inputs.0, &inputs.2)
            .into_iter()
            .filter(|found| found.form == UndecidedForm::NoJunkUnfree)
            .map(|found| found.sentence)
            .collect::<Vec<_>>()
    };
    let open = inputs(listed, tie);
    let opened = unfree_forms(&open);
    assert!(
        opened.len() == 1
            && opened[0].contains(", Lble not free")
            && opened[0].contains("beside Lblh "),
        "{opened:?}"
    );
    let default = record(&open, ReadingModeArg::Default);
    match &default.answer {
        DirectAnswer::Finals(finals) => {
            assert!(format!("{finals:?}").contains("Lblr"), "{finals:?}");
        }
        other => panic!("Default: {other:?}"),
    }
    assert!(
        default.readings.contains(&constructor_reading),
        "{:?}",
        default.readings
    );
    match record(&open, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "Strict: {cause}");
            assert!(
                cause.starts_with(
                    "a strict run stops at the open point(s) constructor-attribute-meaning: "
                ),
                "Strict: {cause}"
            );
        }
        other => panic!("Strict: {other:?}"),
    }
    for (name, contrast) in [
        ("B holds", inputs(listed, &format!("{tie}\n{determined_h}"))),
        ("every generator free", inputs("", "")),
    ] {
        assert!(unfree_forms(&contrast).is_empty(), "{name}");
        let answered = record(&contrast, ReadingModeArg::Default);
        assert!(
            matches!(answered.answer, DirectAnswer::Finals(_)),
            "{name}: {:?}",
            answered.answer
        );
        assert!(
            !answered.readings.contains(&constructor_reading),
            "{name}: {:?}",
            answered.readings
        );
        // Strict stops where the run's own steps rest on readings, never at t396's point.
        let strict = format!("{:?}", record(&contrast, ReadingModeArg::Strict).answer);
        assert!(
            !strict.contains("constructor-attribute-meaning"),
            "{name}: {strict}"
        );
    }
}

/// NJONE-8 (1, k-rust-a8's per-instance ruling): `inj{A, B}` and `inj{C, B}` are two generators,
/// and a tie on one does not tie the other. B's no-junk sentence lists `inj{A, B}` and
/// `inj{C, B}` over the two-element A and C, so B is confined finitely; f : B -> B, no generator,
/// has the covered exempt equations f(inj{A, B}(X)) = inj{C, B}(c1()) and
/// f(inj{C, B}(Y)) = inj{A, B}(a1()), and the start applies it.
/// t399 and t401 hold whatever the text writes (kk:t401-inj-ctor-distinct (4) and [ruling.kore]
/// (7)); only kk:t396-ctor-attribute-alone (4) narrows by an equating sentence, counting sides
/// headed by `constructor{}()` symbols or variables, and `inj` carries `sortInjection{}()`, so no
/// sentence ties an injection instance (k-rust-a8, 2026-12-05). A sentence equating two terms of
/// one instance contradicts those conventions; the load refuses an injection-headed equation of
/// its own, so such a sentence is written below as the asserted ensures of a function's equation.
/// - e() = inj{A, P}(a1()) ensuring inj{A, P}(a1()) = inj{A, P}(a2()), another instance: both of
///   B's injections stay kept (kk:t399-inj-coherence-convention, kk:t401-inj-ctor-distinct (2):
///   A and C have no common lower sort), f is determined, and f is not found. The text has no
///   model: e's value rests on `functional{}()`, so the ensures holds, and t399 makes a1() and
///   a2() one where A's written listing and t396 set them apart. Its precise answer is the
///   guard's below with e for k (INJNOMODEL, not yet given). The run never meets e and answered
///   a final (a wrong value, found 2026-12-05); the ensures, asserted at a head of one value, is
///   part of e's existence and is now refused undecided in both modes
///   (`ensures-at-one-value-head`, INJVAL). The answers are pinned beside k's value
///   (k() = inj{C, B}(c1()), `\top` for its ensures; k with no equation refuses on its own). The
///   control: e's equation with `\top` for its ensures answers as the text without it, a final
///   in the default mode.
/// - k() = inj{A, B}(a1()), k a function generator of a second no-junk sentence of B: a
///   function-value equation, which states k's value only and equates no injection terms
///   (k-rust-a8's ruling 1 on FREEGEN-3a's readings; confirmed for this pin, 2026-12-05). f's
///   two equations stay separated, f is determined, and f is not found (it was found under the
///   free set's reading, which tied inj{A, B}).
/// - k() = inj{C, B}(c1()) ensuring inj{A, B}(a1()) = inj{A, B}(a2()): the equated-instance
///   guard's pin. The ensures holds where k has a value, and k's one value rests on
///   `functional{}()` alone; there t399 makes a1() and a2() one and t396 sets them apart, so the
///   precise answer is no model recording kk:t397-functional-attribute-alone in the default mode
///   and open on t397 in the strict one (INJNOMODEL, not yet given). Until then a no-model guard
///   withholds the instance ([`Separators::injection_kept`]): f's argument pattern at it is no
///   longer built from kept symbols, f is not determined, the bound is found beside f, and the
///   direct answer is that refusal in both modes. The control: k's equation with `\top` for its
///   ensures, nothing found.
#[test]
fn a_tie_on_one_injection_instance_leaves_the_others_free() {
    let module = "NJONE-EIGHT-INSTANCE";
    let inputs = |tie: &str| {
        let definition = format!(
            r#"[]
module {module}
  sort SortA{{}} []
  sort SortC{{}} []
  sort SortB{{}} []
  sort SortP{{}} []
  sort SortQ{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  symbol Lbla1{{}}() : SortA{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lbla2{{}}() : SortA{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblc1{{}}() : SortC{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblc2{{}}() : SortC{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lble{{}}() : SortP{{}} [function{{}}(), functional{{}}()]
  symbol Lblk{{}}() : SortB{{}} [function{{}}(), functional{{}}()]
  symbol Lblf{{}}(SortB{{}}) : SortB{{}} [function{{}}(), functional{{}}()]
  symbol Lblgo{{}}() : SortQ{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblr{{}}(SortB{{}}) : SortQ{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  axiom{{}} \or{{SortA{{}}}} (Lbla1{{}}(), Lbla2{{}}(), \bottom{{SortA{{}}}}()) [constructor{{}}()]
  axiom{{}} \or{{SortC{{}}}} (Lblc1{{}}(), Lblc2{{}}(), \bottom{{SortC{{}}}}()) [constructor{{}}()]
  axiom{{}} \or{{SortB{{}}}} (\exists{{SortB{{}}}} (X:SortA{{}}, inj{{SortA{{}}, SortB{{}}}}(X:SortA{{}})), \exists{{SortB{{}}}} (Y:SortC{{}}, inj{{SortC{{}}, SortB{{}}}}(Y:SortC{{}})), \bottom{{SortB{{}}}}()) [constructor{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortB{{}}, \equals{{SortB{{}}, R}} (Val:SortB{{}}, inj{{SortA{{}}, SortB{{}}}} (From:SortA{{}}))) [subsort{{SortA{{}}, SortB{{}}}}()]
  axiom{{R}} \exists{{R}} (Val:SortB{{}}, \equals{{SortB{{}}, R}} (Val:SortB{{}}, inj{{SortC{{}}, SortB{{}}}} (From:SortC{{}}))) [subsort{{SortC{{}}, SortB{{}}}}()]
  axiom{{R}} \exists{{R}} (Val:SortB{{}}, \equals{{SortB{{}}, R}} (Val:SortB{{}}, Lblf{{}}(K:SortB{{}}))) [functional{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortB{{}}, R}} (X0:SortB{{}}, inj{{SortA{{}}, SortB{{}}}}(X:SortA{{}})), \top{{R}} ())), \equals{{SortB{{}}, R}} (Lblf{{}}(X0:SortB{{}}), \and{{SortB{{}}}} (inj{{SortC{{}}, SortB{{}}}}(Lblc1{{}}()), \top{{SortB{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortB{{}}, R}} (X0:SortB{{}}, inj{{SortC{{}}, SortB{{}}}}(Y:SortC{{}})), \top{{R}} ())), \equals{{SortB{{}}, R}} (Lblf{{}}(X0:SortB{{}}), \and{{SortB{{}}}} (inj{{SortA{{}}, SortB{{}}}}(Lbla1{{}}()), \top{{SortB{{}}}} ()))) []
{tie}
  axiom{{}} \rewrites{{SortQ{{}}}} (Lblgo{{}}(), Lblr{{}}(Lblf{{}}(inj{{SortA{{}}, SortB{{}}}}(Lbla2{{}}())))) []
endmodule []
"#
        );
        (definition, "Lblgo{}()".to_owned(), module.to_owned())
    };
    let beside_f = |inputs: &(String, String, String)| {
        let bounds = no_junk_bounds(inputs);
        let found = bounds
            .iter()
            .any(|(_, sentence)| sentence.contains("beside Lblf "));
        (found, bounds)
    };
    let subsort_a_p = r"  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, inj{SortA{}, SortP{}} (From:SortA{}))) [subsort{SortA{}, SortP{}}()]";
    let e_equation = |ensures: &str| {
        format!(
            r"  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \top{{R}} ()), \equals{{SortP{{}}, R}} (Lble{{}}(), \and{{SortP{{}}}} (inj{{SortA{{}}, SortP{{}}}}(Lbla1{{}}()), {ensures}))) []"
        )
    };
    let e_equated = r"\equals{SortP{}, SortP{}} (inj{SortA{}, SortP{}}(Lbla1{}()), inj{SortA{}, SortP{}}(Lbla2{}()))";
    let other_instance = inputs(&format!("{subsort_a_p}\n{}", e_equation(e_equated)));
    let (found, bounds) = beside_f(&other_instance);
    assert!(!found, "another instance: {bounds:?}");
    // The answers, at texts where k has its value too (k's equation with `\top` for its
    // ensures), so that without e's ensures the default answer is a final.
    let k_value = r"  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortB{}, R} (Lblk{}(), \and{SortB{}} (inj{SortC{}, SortB{}}(Lblc1{}()), \top{SortB{}} ()))) []";
    let e_ensuring = |ensures: &str| {
        inputs(&format!(
            "{subsort_a_p}\n{}\n{k_value}",
            e_equation(ensures)
        ))
    };
    // e's ensures, not decided, is refused in both modes: never a final from a run that never
    // meets e (INJVAL; the precise answer is no model, INJNOMODEL).
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(&e_ensuring(e_equated), mode).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::UNDECIDED, "{mode:?}: {cause}");
                assert!(
                    cause.contains(" at Lble, ") && cause.contains("(ensures-at-one-value-head)"),
                    "{mode:?}: {cause}"
                );
            }
            other => panic!("another instance in {mode:?}: {other:?}"),
        }
    }
    // The control: e's ensures `\top` states e's value only, and the answer is the text's
    // without e's equation, a final in the default mode.
    let e_value_alone = e_ensuring(r"\top{SortP{}} ()");
    let without_e = inputs(&format!("{subsort_a_p}\n{k_value}"));
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let answered = record(&e_value_alone, mode).answer;
        assert_eq!(answered, record(&without_e, mode).answer, "{mode:?}");
        if mode == ReadingModeArg::Default {
            assert!(matches!(answered, DirectAnswer::Finals(_)), "{answered:?}");
        }
    }
    let function_value = inputs(
        r"  axiom{} \or{SortB{}} (\exists{SortB{}} (X:SortA{}, inj{SortA{}, SortB{}}(X:SortA{})), \exists{SortB{}} (Y:SortC{}, inj{SortC{}, SortB{}}(Y:SortC{})), Lblk{}(), \bottom{SortB{}}()) [constructor{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortB{}, R} (Lblk{}(), \and{SortB{}} (inj{SortA{}, SortB{}}(Lbla1{}()), \top{SortB{}} ()))) []",
    );
    let (found, bounds) = beside_f(&function_value);
    assert!(!found, "k's value: {bounds:?}");
    let k_ensuring = |ensures: &str| {
        inputs(&format!(
            r"  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \top{{R}} ()), \equals{{SortB{{}}, R}} (Lblk{{}}(), \and{{SortB{{}}}} (inj{{SortC{{}}, SortB{{}}}}(Lblc1{{}}()), {ensures}))) []"
        ))
    };
    let (found, bounds) = beside_f(&k_ensuring(r"\top{SortB{}} ()"));
    assert!(!found, "k's value alone: {bounds:?}");
    // The guard's pin, not a tie: no sentence ties an injection instance.
    let equated_instance_guard = k_ensuring(
        r"\equals{SortB{}, SortB{}} (inj{SortA{}, SortB{}}(Lbla1{}()), inj{SortA{}, SortB{}}(Lbla2{}()))",
    );
    let (found, bounds) = beside_f(&equated_instance_guard);
    assert!(found, "the equated-instance guard: {bounds:?}");
    // The guard's direct answer, measured 2026-12-05: the refusal at f's equations, in both
    // modes (acceptable beside the precise answer, Default no model recording t397, Strict open
    // on t397; INJNOMODEL).
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(&equated_instance_guard, mode).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::EQ_ARG_EQUATED, "{mode:?}: {cause}");
                assert!(cause.contains(" of Lblf, "), "{mode:?}: {cause}");
            }
            other => panic!("the equated-instance guard in {mode:?}: {other:?}"),
        }
    }
}

/// NJONE-8 (3, KCore: every decision uses the full generator set): D's no-junk sentence lists
/// the constants a and b and the injection inj{Int, D}, Int hooked INT.Int; h at D, no generator,
/// has no equation and a rewrite applies it. The injection embeds every integer, so D is
/// infinite and no finite bound is found; read without the injection, D would look like
/// {a, b} and the count would refuse a text that has models.
#[test]
fn a_no_junk_sentence_listing_an_injection_from_an_infinite_sort_confines_nothing() {
    let module = "NJONE-EIGHT-INFINITE";
    let definition = format!(
        r#"[]
module {module}
  hooked-sort SortInt{{}} [hook{{}}("INT.Int")]
  sort SortD{{}} []
  sort SortP{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  symbol Lbla{{}}() : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblb{{}}() : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblh{{}}() : SortD{{}} [function{{}}(), functional{{}}()]
  symbol Lblgo{{}}() : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblr{{}}(SortD{{}}) : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblh{{}}())) [functional{{}}()]
  axiom{{}} \or{{SortD{{}}}} (Lbla{{}}(), Lblb{{}}(), \exists{{SortD{{}}}} (I:SortInt{{}}, inj{{SortInt{{}}, SortD{{}}}}(I:SortInt{{}})), \bottom{{SortD{{}}}}()) [constructor{{}}()]
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), Lblr{{}}(Lblh{{}}())) []
endmodule []
"#
    );
    let inputs = (definition, "Lblgo{}()".to_owned(), module.to_owned());
    let bounds = no_junk_bounds(&inputs);
    assert!(bounds.is_empty(), "{bounds:?}");
    // Every generator is free: no t396 point either.
    let unfree = found_of_form(&inputs, UndecidedForm::NoJunkUnfree);
    assert!(unfree.is_empty(), "{unfree:?}");
}

/// NJONE-4 (C), narrowed by NJONE-5 (2): a generator is tied only where a sentence equates a term
/// it heads with another generator's term or a variable. D's no-junk sentence lists the
/// constructors a, b and c, beside q : D -> D with q(a()) = V, q(b()) = V and q(c()) = c().
/// - V = c(): every generator is free, q's equations are at free generators' terms, and nothing
///   is found.
/// - V = b(): b heads the right side of q's equations, a term of q, no generator, equated with
///   b's: that gives q's value and makes no two generator terms one, so b stays free (it tied b
///   under NJONE-4) and nothing is found.
/// - V = c() beside a function generator e (a second no-junk sentence of D lists a, b, c, e) with
///   e() = b(): a function-value equation, which states e's value only and equates no
///   constructor terms (k-rust-a8's ruling 1 on FREEGEN-3a's readings; confirmed for this pin,
///   2026-12-05). a, b and c stay apart by Layer 1, q's three equations are separated, q is
///   determined, and nothing is found beside q (it was found under the free set's reading, which
///   tied b). The bound beside e, no generator of the first sentence, is found too, and by
///   meaning it should not be: e() = b() fixes e's value at its only argument, b a generator of
///   the first sentence, so e is determined. A precision gap (NJDETGEN): `determined_symbols`
///   reads only symbols that are no generator, and e is one (of the second sentence). Not pinned.
/// - V = c() beside a function h with h() = a() ensuring b() = c(): the ensures is asserted, two
///   constructor-headed sides, a genuine tie of b and c (the load refuses a constructor-headed
///   equation of its own, so the tie is written as an ensures). Layer 1 keeps neither apart, q's
///   equations at b() and c() are no longer at terms kept apart, q is not determined, and q is
///   found. The control: h's equation with `\top` for its ensures, nothing found beside q.
#[test]
fn a_no_junk_bound_counts_an_equation_at_a_tied_constructor() {
    let module = "NJONE-FOUR-TIED";
    let inputs = |value_at_b: &str, extra: &str| {
        let definition = format!(
            r#"[]
module {module}
  sort SortD{{}} []
  sort SortP{{}} []
  symbol Lbla{{}}() : SortD{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblb{{}}() : SortD{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblc{{}}() : SortD{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblgo{{}}() : SortP{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbld{{}}() : SortP{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblq{{}}(SortD{{}}) : SortD{{}} [function{{}}(), functional{{}}()]
  axiom{{}} \or{{SortD{{}}}} (Lbla{{}}(), Lblb{{}}(), Lblc{{}}(), \bottom{{SortD{{}}}}()) [constructor{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortD{{}}, R}} (X0:SortD{{}}, Lbla{{}}()), \top{{R}} ())), \equals{{SortD{{}}, R}} (Lblq{{}}(X0:SortD{{}}), \and{{SortD{{}}}} ({value_at_b}, \top{{SortD{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortD{{}}, R}} (X0:SortD{{}}, Lblb{{}}()), \top{{R}} ())), \equals{{SortD{{}}, R}} (Lblq{{}}(X0:SortD{{}}), \and{{SortD{{}}}} ({value_at_b}, \top{{SortD{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortD{{}}, R}} (X0:SortD{{}}, Lblc{{}}()), \top{{R}} ())), \equals{{SortD{{}}, R}} (Lblq{{}}(X0:SortD{{}}), \and{{SortD{{}}}} (Lblc{{}}(), \top{{SortD{{}}}} ()))) []
{extra}
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), Lbld{{}}()) []
endmodule []
"#
        );
        (definition, "Lblgo{}()".to_owned(), module.to_owned())
    };
    for (name, untied) in [
        ("free", inputs("Lblc{}()", "")),
        ("a function's value", inputs("Lblb{}()", "")),
    ] {
        assert!(
            no_junk_bounds(&untied).is_empty(),
            "{name}: {:?}",
            no_junk_bounds(&untied)
        );
    }
    let beside_q = |inputs: &(String, String, String)| {
        let bounds = no_junk_bounds(inputs);
        let found = bounds
            .iter()
            .any(|(_, sentence)| sentence.contains("beside Lblq "));
        (found, bounds)
    };
    // The bound beside e is found too, a precision gap (NJDETGEN, see above): this pin is q's.
    let (found, bounds) = beside_q(&inputs(
        "Lblc{}()",
        r"  symbol Lble{}() : SortD{} [function{}(), functional{}()]
  axiom{} \or{SortD{}} (Lbla{}(), Lblb{}(), Lblc{}(), Lble{}(), \bottom{SortD{}}()) [constructor{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortD{}, R} (Lble{}(), \and{SortD{}} (Lblb{}(), \top{SortD{}} ()))) []",
    ));
    assert!(!found, "e's value: {bounds:?}");
    let h = |ensures: &str| {
        inputs(
            "Lblc{}()",
            &format!(
                r"  symbol Lblh{{}}() : SortD{{}} [function{{}}(), functional{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \top{{R}} ()), \equals{{SortD{{}}, R}} (Lblh{{}}(), \and{{SortD{{}}}} (Lbla{{}}(), {ensures}))) []"
            ),
        )
    };
    let (found, bounds) = beside_q(&h(r"\top{SortD{}} ()"));
    assert!(!found, "h's value alone: {bounds:?}");
    let (found, bounds) = beside_q(&h(r"\equals{SortD{}, SortD{}} (Lblb{}(), Lblc{}())"));
    assert!(found, "b() = c(): {bounds:?}");
}

/// NJONE-3, KCore/a8 (soundness): a rewrite's right side applying a symbol not a generator at a
/// confined sort counts. D's no-junk sentence lists the functional constructor a alone, h at D is
/// no generator, f : D -> P is partial with f(a()) = \bottom, and go => f(h()). Under the bound
/// h() is a's element, f(h()) is empty and the step's target is nothing; without it h() may be
/// another element and the run ends at f(h()). The bound rests on t400's one-value (a is selected)
/// and t397's functional-axiom (a declares functional{}()), and it is found under both. Since
/// NJONE-9 (KCore's demand route, 2026-12-05) a rewrite's right side demands nothing before the
/// run: the bound is found where the run meets h() (`run_met`). Without D's no-junk sentence the
/// bound is not found.
///
/// NJCOV meets NJONE-6: f's one equation covers D's one generator at f's argument, and h, no
/// function, is an application no evaluation computes, so the no-junk coverage is found beside
/// h too. f(h()) is empty whatever a's count is (every element of D is among a's, and f is empty
/// at each), so that refusal rests on no reading: it is named first in both modes
/// ([`k_rust::whole_text::refusing_sentence`]) and records nothing. The per-mode refusal of the
/// bound by its readings is pinned at a text with no equation
/// (`a_rewrite_at_a_confined_sort_withholds_by_what_its_bound_rests_on`). Without D's no-junk
/// sentence, kk:t396-ctor-attribute-alone's default reading constructors-unless-equated still
/// states D's no junk from a's `constructor{}()` (a heads no equation; c5222's case), so f(h())
/// is empty there too and the coverage refuses. The coverage, found before the run, outranks
/// both the bound the run meets and the strict run's own stop at f(h()) (its one equation blocks
/// with an undefined result at a()). Moved (merge of NJONE-9 into NJCOV): on main the default
/// refused at the run-met bound recording one-value and functional-axiom, the strict run stopped
/// at rule-blocks-with-undefined-result, and the text without D's no-junk sentence answered the
/// run's final f(h()); every one is now the coverage's reading-free refusal. Moved again
/// (AUDIT396-5): without D's no-junk sentence, t396's default no junk is read by the no-junk
/// count too (a8's ruling G1), and its bound beside h, which rests on no reading either, is
/// named ahead of the coverage in form order where the run meets h (the default run; a strict
/// run stops first and names the coverage as before).
#[test]
fn a_rewrite_applying_a_symbol_at_a_confined_sort_withholds() {
    let module = "NJONE-THREE-REWRITE";
    let definition = |no_junk: &str| {
        format!(
            r#"[]
module {module}
  sort SortD{{}} []
  sort SortP{{}} []
  symbol Lbla{{}}() : SortD{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblh{{}}() : SortD{{}} []
  symbol Lblgo{{}}() : SortP{{}} []
  symbol Lblf{{}}(SortD{{}}) : SortP{{}} [function{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lbla{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblh{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblgo{{}}())) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortD{{}}, R}} (X0:SortD{{}}, Lbla{{}}()), \top{{R}} ())), \equals{{SortP{{}}, R}} (Lblf{{}}(X0:SortD{{}}), \and{{SortP{{}}}} (\bottom{{SortP{{}}}} (), \top{{SortP{{}}}} ()))) []
{no_junk}
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), Lblf{{}}(Lblh{{}}())) []
endmodule []
"#
        )
    };
    let inputs = |no_junk: &str| {
        (
            definition(no_junk),
            "Lblgo{}()".to_owned(),
            module.to_owned(),
        )
    };
    let bounded =
        inputs(r"  axiom{} \or{SortD{}} (Lbla{}(), \bottom{SortD{}}()) [constructor{}()]");
    let both = ValueCountReadings::BOTH;
    assert!(no_junk_bounds(&bounded).is_empty());
    let bounds = run_met_bounds(&bounded);
    assert!(
        bounds
            .iter()
            .any(|(readings, sentence)| *readings == both && sentence.contains("beside Lblh ")),
        "{bounds:?}"
    );
    assert!(
        found_forms(&bounded).contains(&UndecidedForm::NoJunkCoverage),
        "{:?}",
        found_forms(&bounded)
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let refused = record(&bounded, mode);
        match &refused.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, tickets::NOJUNK_COVERAGE, "{mode:?}: {cause}");
                assert!(
                    cause.contains("beside Lblh,") && cause.contains("(nojunk-coverage)"),
                    "{mode:?}: {cause}"
                );
            }
            other => panic!("{mode:?}: {other:?}"),
        }
        assert!(
            refused.readings.is_empty(),
            "{mode:?}: {:?}",
            refused.readings
        );
    }
    let free = inputs("");
    assert!(no_junk_bounds(&free).is_empty());
    assert!(run_met_bounds(&free).is_empty());
    // Re-pinned (NJCOV-2b): with no no-junk sentence written at D, the coverage is found by
    // t396's route alone, the form of a coverage of t396's default confinement
    // (`NoJunkCoverageByConstructors`), not the written sentence's form.
    assert!(
        found_forms(&free).contains(&UndecidedForm::NoJunkCoverageByConstructors),
        "{:?}",
        found_forms(&free)
    );
    // Re-pinned (AUDIT396-5, ticket order): the default no junk that makes the coverage refuse
    // also confines D to a's element beside h, no generator, which the run meets (a8's ruling
    // G1, AUDIT396-2: t396's default no junk confines SortD). Both refusals rest on no reading,
    // and the bound's form is named first in form order in the default run. A strict run stops
    // before it meets h, so there the coverage, found before the run, is named as before. No
    // value moved.
    match record(&free, ReadingModeArg::Default).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::NOJUNK_COUNT, "{cause}");
            assert!(
                cause.contains("kk:t396-ctor-attribute-alone's default no junk at SortD{}")
                    && cause.contains("beside Lblh at SortD{}")
                    && cause.contains("(nojunk-default-bound)"),
                "{cause}"
            );
        }
        other => panic!("{other:?}"),
    }
    // Re-pinned (NJCOV-2b): the coverage found there is t396's route's, which rests on the no
    // junk constructors-unless-equated states; a strict run, which takes no reading of
    // constructor-attribute-meaning, stops open there naming it, as at
    // `a_coverage_of_t396s_confinement_bears_only_where_no_no_junk_is_written`. No value moved.
    match record(&free, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "Strict: {cause}");
            assert!(
                cause.contains("constructor-attribute-meaning")
                    && cause.contains("constructors-unless-equated")
                    && cause.contains("beside Lblh,")
                    && cause.contains("(nojunk-coverage-constructors)"),
                "Strict: {cause}"
            );
        }
        other => panic!("Strict: {other:?}"),
    }
}

/// The per-mode refusal of a no-junk bound by what it rests on, at a text with no equation (so
/// no equated argument outranks it; lane NJONE-6-LAND): D's no-junk sentence lists a, beside h
/// at D, no generator, which the rewrite go => r(h()) applies.
/// - a a constructor declaring no `functional{}()`: its at-most part is t400's `one-value` alone
///   (KCore Q-N2). The default refuses with the no-junk count's ticket recording one-value; the
///   strict run stops open at t400's point alone.
/// - a declared `function{}()` with its one-value sentence written: no reader selects it, the
///   bound holds under every reading, and both modes refuse alike, recording nothing.
///
/// P's constructor s : P -> P, which no sentence applies, keeps P infinite under
/// kk:t396-ctor-attribute-alone's default no junk (P has no written no-junk sentence): without
/// it the default confines P to r(a)'s element, and go, no generator, refuses there first
/// (AUDIT396-5), which is incidental to this pin.
#[test]
fn a_rewrite_at_a_confined_sort_withholds_by_what_its_bound_rests_on() {
    let module = "NJONE-SIX-LAND";
    let inputs = |a_attributes: &str| {
        let definition = format!(
            r#"[]
module {module}
  sort SortD{{}} []
  sort SortP{{}} []
  symbol Lbla{{}}() : SortD{{}} [{a_attributes}]
  symbol Lblh{{}}() : SortD{{}} []
  symbol Lblgo{{}}() : SortP{{}} []
  symbol Lblr{{}}(SortD{{}}) : SortP{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbls{{}}(SortP{{}}) : SortP{{}} [constructor{{}}(), functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lbla{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblh{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblgo{{}}())) []
  axiom{{}} \or{{SortD{{}}}} (Lbla{{}}(), \bottom{{SortD{{}}}}()) [constructor{{}}()]
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), Lblr{{}}(Lblh{{}}())) []
endmodule []
"#
        );
        (definition, "Lblgo{}()".to_owned(), module.to_owned())
    };
    let one_value = ValueCountReadings {
        one_value: true,
        ..ValueCountReadings::default()
    };
    for (a_attributes, readings) in [
        ("constructor{}()", one_value),
        ("function{}()", ValueCountReadings::default()),
    ] {
        let inputs = inputs(a_attributes);
        // NJONE-9: the rewrite's right side demands nothing before the run; the run meets r(h()).
        assert!(no_junk_bounds(&inputs).is_empty(), "{a_attributes}");
        let bounds = run_met_bounds(&inputs);
        assert!(
            !bounds.is_empty()
                && bounds.iter().all(|(found, sentence)| {
                    *found == readings && sentence.contains("beside Lblh ")
                }),
            "{a_attributes}: {bounds:?}"
        );
        assert!(
            found(&inputs.0, &inputs.2)
                .iter()
                .all(|found| !found.form.refuses()
                    || matches!(found.form, UndecidedForm::NoJunkBound(_))),
            "{a_attributes}"
        );
        let default = record(&inputs, ReadingModeArg::Default);
        match &default.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, tickets::NOJUNK_COUNT, "{a_attributes}: {cause}");
                assert!(cause.contains("nojunk-bound"), "{a_attributes}: {cause}");
            }
            other => panic!("{a_attributes} in Default: {other:?}"),
        }
        let recorded: BTreeSet<String> = readings
            .one_value
            .then(|| {
                k_rust::direct_answer::reading_id("constructor-term-value-count", "one-value")
                    .unwrap()
            })
            .into_iter()
            .collect();
        assert_eq!(
            default.readings.iter().cloned().collect::<BTreeSet<_>>(),
            recorded,
            "{a_attributes} in Default"
        );
        let strict = record(&inputs, ReadingModeArg::Strict);
        match &strict.answer {
            // Since NJONE-9 nothing is found before the run. The strict run stops at the open point
            // it meets first, t400's at the attribute-less constant h() of r(h()), whichever
            // reading a's own bound rests on (a moved pin, no value either way).
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, tickets::STRICT_STOP, "{a_attributes}: {cause}");
                assert!(
                    cause.contains("strict stop at the parameter constructor-term-value-count"),
                    "{a_attributes} in Strict: {cause}"
                );
            }
            other => panic!("{a_attributes} in Strict: {other:?}"),
        }
    }
}

/// NJONE-5 probe 7 (KCore, 2026-12-05): an infinite no-junk sort D = z() | s(D), z and s free
/// constructors, beside f : D -> P empty at both (f(z()) = \bottom, f(s(X)) = \bottom), h at D a
/// one-value symbol that is no generator, go one value, and go => f(h()). Every element of D is
/// z's or some s(d)'s, so f(h()) is empty, the step's target is nothing, and go, which has one
/// element, steps to none: no model, and only through the no-junk sentence. A final is a wrong
/// value. Pinned as KCore's ruling states the end; the fix belongs to another lane.
fn infinite_no_junk_probe() -> (String, String, String) {
    let module = "NJONE-FIVE-INFINITE";
    let definition = format!(
        r#"[]
module {module}
  sort SortD{{}} []
  sort SortP{{}} []
  symbol Lblz{{}}() : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lbls{{}}(SortD{{}}) : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblh{{}}() : SortD{{}} []
  symbol Lblgo{{}}() : SortP{{}} []
  symbol Lblf{{}}(SortD{{}}) : SortP{{}} [function{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblh{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblgo{{}}())) []
  axiom{{}} \or{{SortD{{}}}} (Lblz{{}}(), \exists{{SortD{{}}}} (X:SortD{{}}, Lbls{{}}(X:SortD{{}})), \bottom{{SortD{{}}}}()) [constructor{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortD{{}}, R}} (X0:SortD{{}}, Lblz{{}}()), \top{{R}} ())), \equals{{SortP{{}}, R}} (Lblf{{}}(X0:SortD{{}}), \and{{SortP{{}}}} (\bottom{{SortP{{}}}} (), \top{{SortP{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortD{{}}, R}} (X0:SortD{{}}, Lbls{{}}(X:SortD{{}})), \top{{R}} ())), \equals{{SortP{{}}, R}} (Lblf{{}}(X0:SortD{{}}), \and{{SortP{{}}}} (\bottom{{SortP{{}}}} (), \top{{SortP{{}}}} ()))) []
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), Lblf{{}}(Lblh{{}}())) []
endmodule []
"#
    );
    (definition, "Lblgo{}()".to_owned(), module.to_owned())
}

/// NJONE-5 probe 7: at d5da461e65 merged with main 6f02ce6066 the default run answers the final
/// f(h()) /\ not(go) recording t03's applied-blocks and t400's one-value, a wrong value; the strict
/// run stops open at t03's rule-blocks-with-undefined-result. The default must not answer a final.
#[test]
#[ignore = "wrong value: the default answers the final f(h()) where the no-junk sentence of an \
            infinite sort leaves no model (NJONE-5 probe 7, KCore 2026-12-05; fix in another lane)"]
fn an_infinite_no_junk_sort_beside_a_rewrite_to_an_empty_application_answers_no_final() {
    let inputs = infinite_no_junk_probe();
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let answer = record(&inputs, mode).answer;
        assert!(
            !matches!(answer, DirectAnswer::Finals(_)),
            "{mode:?}: {answer:?}"
        );
    }
}

/// NJONE-5 (1): a simplification is a claim, no sentence of the theory (kk:t217-simp-ens), so it
/// equates nothing and applies nothing toward a no-junk bound. D's no-junk sentence lists the
/// constructor a; h at D is no generator, applied only by q(h()) = go() (q a function). Marked
/// `simplification{}()` nothing is found and go => d answers; unmarked, the equation applies h at
/// an argument that is no free generators' term, and h is found.
#[test]
fn a_simplification_applies_nothing_toward_a_no_junk_bound() {
    let module = "NJONE-FIVE-SIMPLIFICATION";
    let inputs = |attributes: &str| {
        let definition = format!(
            r#"[]
module {module}
  sort SortD{{}} []
  sort SortP{{}} []
  symbol Lbla{{}}() : SortD{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblh{{}}() : SortD{{}} []
  symbol Lblgo{{}}() : SortP{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbld{{}}() : SortP{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblq{{}}(SortD{{}}) : SortP{{}} [function{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblh{{}}())) []
  axiom{{}} \or{{SortD{{}}}} (Lbla{{}}(), \bottom{{SortD{{}}}}()) [constructor{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortD{{}}, R}} (X0:SortD{{}}, Lblh{{}}()), \top{{R}} ())), \equals{{SortP{{}}, R}} (Lblq{{}}(X0:SortD{{}}), \and{{SortP{{}}}} (Lblgo{{}}(), \top{{SortP{{}}}} ()))) [{attributes}]
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), Lbld{{}}()) []
endmodule []
"#
        );
        (definition, "Lblgo{}()".to_owned(), module.to_owned())
    };
    let claim = inputs("simplification{}()");
    assert!(
        no_junk_bounds(&claim).is_empty(),
        "{:?}",
        no_junk_bounds(&claim)
    );
    let answer = record(&claim, ReadingModeArg::Default).answer;
    assert!(matches!(answer, DirectAnswer::Finals(_)), "{answer:?}");
    let sentence = inputs("");
    let bounds = no_junk_bounds(&sentence);
    assert!(
        bounds
            .iter()
            .any(|(_, sentence)| sentence.contains("beside Lblh ")),
        "{bounds:?}"
    );
}

/// NJONE-4 (KCore, t493): where the bounding generator declares `injective{}()` within
/// kk:t493-injective-attribute-alone's scope ((9): no `function{}()`), that entry's
/// `unique-output` states its one value too, so a strict run's open set names
/// `injective-attribute-meaning` after t400's and t397's points. The default reading
/// (`injectivity-unless-equated`) states no value count: the default record is unchanged, t400's
/// one-value and t397's functional-axiom alone. D's no-junk sentence lists the constructor a,
/// beside h at D, no generator, which the rewrite go => r(h()) applies. P's unused constructor
/// s : P -> P keeps P infinite under kk:t396-ctor-attribute-alone's default no junk, as in
/// `a_rewrite_at_a_confined_sort_withholds_by_what_its_bound_rests_on` (AUDIT396-5).
#[test]
fn a_no_junk_bound_at_an_injective_generator_opens_t493_in_strict_only() {
    let module = "NJONE-FOUR-INJECTIVE";
    let definition = format!(
        r#"[]
module {module}
  sort SortD{{}} []
  sort SortP{{}} []
  symbol Lbla{{}}() : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblh{{}}() : SortD{{}} []
  symbol Lblgo{{}}() : SortP{{}} []
  symbol Lblr{{}}(SortD{{}}) : SortP{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbls{{}}(SortP{{}}) : SortP{{}} [constructor{{}}(), functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lbla{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblh{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblgo{{}}())) []
  axiom{{}} \or{{SortD{{}}}} (Lbla{{}}(), \bottom{{SortD{{}}}}()) [constructor{{}}()]
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), Lblr{{}}(Lblh{{}}())) []
endmodule []
"#
    );
    // Moved (NJONE-9, KCore's demand route): the rewrite's right side alone demands nothing before
    // the run (the text alone holds the bound where the run meets h), and a strict run stops at
    // its own open point before it reaches r(h()), so the runs start at r(h()), where the start
    // applies h and the bound is found before the run, as the pin's readings ask.
    let inputs = (definition, "Lblr{}(Lblh{}())".to_owned(), module.to_owned());
    let all = ValueCountReadings {
        unique_output: true,
        ..ValueCountReadings::BOTH
    };
    let bounds = run_met_bounds(&inputs);
    assert!(
        bounds
            .iter()
            .any(|(readings, sentence)| *readings == all && sentence.contains("beside Lblh ")),
        "{bounds:?}"
    );
    let default = record(&inputs, ReadingModeArg::Default);
    match &default.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::NOJUNK_COUNT, "{cause}");
        }
        other => panic!("Default: {other:?}"),
    }
    let recorded: BTreeSet<String> = [
        ("constructor-term-value-count", "one-value"),
        ("functional-attribute-meaning", "functional-axiom"),
    ]
    .into_iter()
    .map(|(parameter, reading)| k_rust::direct_answer::reading_id(parameter, reading).unwrap())
    .collect();
    assert_eq!(
        default.readings.iter().cloned().collect::<BTreeSet<_>>(),
        recorded
    );
    match record(&inputs, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "Strict: {cause}");
            assert!(
                cause.starts_with(
                    "a strict run stops at the open point(s) constructor-term-value-count and \
                     functional-attribute-meaning and injective-attribute-meaning: "
                ),
                "Strict: {cause}"
            );
        }
        other => panic!("Strict: {other:?}"),
    }
}

/// NJONE-6 (item 4, KCore Q2): where t493's `unique-output` is a generator's only at-most ground,
/// the sort is confined under that reading alone. D's no-junk sentence lists a, declared
/// `injective{}()` and `anywhere{}()` (t493's scope; t400's reader's test leaves it out, and it
/// declares no `functional{}()`), beside h at D, no generator, which go => r(h()) applies. The
/// default (`injectivity-unless-equated`, no value count) has no bound and answers the final
/// r(h()), recording that reading; the strict run stops open at injective-attribute-meaning alone.
/// P's unused constructor s : P -> P keeps P infinite under kk:t396-ctor-attribute-alone's default
/// no junk, as in `a_rewrite_at_a_confined_sort_withholds_by_what_its_bound_rests_on`
/// (AUDIT396-5).
#[test]
fn a_no_junk_bound_resting_on_t493_alone_answers_by_default_and_opens_t493_in_strict() {
    let module = "NJONE-SIX-T493";
    let definition = format!(
        r#"[]
module {module}
  sort SortD{{}} []
  sort SortP{{}} []
  symbol Lbla{{}}() : SortD{{}} [injective{{}}(), anywhere{{}}()]
  symbol Lblh{{}}() : SortD{{}} []
  symbol Lblgo{{}}() : SortP{{}} []
  symbol Lblr{{}}(SortD{{}}) : SortP{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbls{{}}(SortP{{}}) : SortP{{}} [constructor{{}}(), functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblh{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblgo{{}}())) []
  axiom{{}} \or{{SortD{{}}}} (Lbla{{}}(), \bottom{{SortD{{}}}}()) [constructor{{}}()]
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), Lblr{{}}(Lblh{{}}())) []
endmodule []
"#
    );
    // Moved (NJONE-9, KCore's demand route): as in the pin above, the bound is read where the
    // start applies h (the text alone holds the bound where the run meets h).
    let inputs = (definition, "Lblr{}(Lblh{}())".to_owned(), module.to_owned());
    let only = ValueCountReadings {
        unique_output: true,
        unique_output_only: true,
        ..ValueCountReadings::default()
    };
    let bounds = run_met_bounds(&inputs);
    assert!(
        bounds
            .iter()
            .any(|(readings, sentence)| *readings == only && sentence.contains("beside Lblh ")),
        "{bounds:?}"
    );
    let default = record(&inputs, ReadingModeArg::Default);
    assert!(
        matches!(default.answer, DirectAnswer::Finals(_)),
        "Default: {:?}",
        default.answer
    );
    let unless_equated = k_rust::direct_answer::reading_id(
        "injective-attribute-meaning",
        "injectivity-unless-equated",
    )
    .unwrap();
    assert!(
        default.readings.contains(&unless_equated),
        "{:?}",
        default.readings
    );
    match record(&inputs, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "Strict: {cause}");
            assert!(
                cause.starts_with(
                    "a strict run stops at the open point(s) injective-attribute-meaning: "
                ),
                "Strict: {cause}"
            );
        }
        other => panic!("Strict: {other:?}"),
    }
}

/// KCore's Q-N3 (lane NJONE-2): a no-junk sentence that confines its sort finitely refuses
/// wherever the count is not decided, in two shapes NJONE did not find, each beside c4503's
/// hooked List over KItem, and in c4570's, a hooked function at the confined sort itself.
/// - (a) KItem's one generator f takes an argument at U, which U's no-junk sentence confines to
///   the constant u: KItem's bound goes through f's at-most part, which t400's `one-value`
///   states (f is selected), so the bound is reading-dependent. The default withholds recording
///   the readings it rests on, and the strict run stops open at their points.
/// - (b) KItem's one generator a is declared `function{}()` with its one-value sentence written:
///   no reader selects it, the sentence stands whole and the bound holds under every reading, so
///   the final d is wrong in both modes. Both refuse alike, recording nothing, with no open set.
/// - c4570 (MULTISORT2): JSON's no-junk sentence lists null alone, beside s2j hooked
///   JSON.string2json at JSON, whose values at "1" and "2" j2s's equations tell apart: the
///   default refuses (KRS: nomodel under one-value), the strict run opens on t400.
/// - KItem's one generator declared `functional{}()`: its at-most part holds under t397's
///   `functional-axiom` too, so t397 is recorded and opened beside t400 (KCore Q-N2, a8).
///   Elsewhere t400 alone.
///
/// Without the KItem (or JSON) no-junk sentence each text has a model and no bound is found.
///
/// Moved (cause: OVLAP-2 meets NJONE-6: a reading-free refusal outranks the count refusal,
/// NJONE-2's refusing_sentence order; no value moved): p's (and j2s's) equations apply a
/// function in their argument patterns beside a sibling of their number, an equated argument no
/// check decides, found with or without the no-junk sentence. Resting on no reading, it is the
/// refusal both modes report (at (b), whose bound rests on no reading either, the bound is
/// reported, first in form order), so these texts no longer show the bound's per-mode refusal; each
/// bound is still found with the readings above. The per-mode refusal by what the bound rests on
/// is pinned at a rewrite shape with no equated argument
/// (`a_rewrite_at_a_confined_sort_withholds_by_what_its_bound_rests_on`,
/// `a_rewrite_applying_a_symbol_at_a_confined_sort_withholds`). Before, the default refused with
/// the no-junk count's ticket recording the readings, the strict run stopped open at their points
/// (refused alike at (b)), and without the no-junk sentence the run's final stood.
#[test]
fn a_no_junk_sentence_confining_its_sort_finitely_withholds_by_what_its_bound_rests_on() {
    // No generator below declares functional{}() but the functional one's, so t400's one-value
    // alone is rested on, and t397's functional-axiom joins only there (KCore Q-N2; a8).
    let one_value = ValueCountReadings {
        one_value: true,
        ..ValueCountReadings::default()
    };
    let both = ValueCountReadings::BOTH;
    let functional = (
        "a functional{}() generator",
        list_commute_text(
            "NJONE-TWO-FUNCTIONAL",
            r"  symbol Lbla{}() : SortKItem{} [functional{}()]
  axiom{R} \exists{R} (Val:SortKItem{}, \equals{SortKItem{}, R} (Val:SortKItem{}, Lbla{}())) []
  axiom{} \or{SortKItem{}} (Lbla{}(), \bottom{SortKItem{}}()) [constructor{}()]",
        ),
        both,
    );
    let through_arguments = (
        "(a) through an argument sort",
        list_commute_text(
            "NJONE-TWO-THROUGH-ARGUMENTS",
            r"  sort SortU{} []
  symbol Lblu{}() : SortU{} []
  symbol Lblf{}(SortU{}) : SortKItem{} []
  axiom{R} \exists{R} (Val:SortU{}, \equals{SortU{}, R} (Val:SortU{}, Lblu{}())) []
  axiom{R} \exists{R} (Val:SortKItem{}, \equals{SortKItem{}, R} (Val:SortKItem{}, Lblf{}(X:SortU{}))) []
  axiom{} \or{SortU{}} (Lblu{}(), \bottom{SortU{}}()) [constructor{}()]
  axiom{} \or{SortKItem{}} (\exists{SortKItem{}} (X:SortU{}, Lblf{}(X:SortU{})), \bottom{SortKItem{}}()) [constructor{}()]",
        ),
        one_value,
    );
    let unselected = (
        "(b) no reader selecting the generator",
        list_commute_text(
            "NJONE-TWO-UNSELECTED",
            r"  symbol Lbla{}() : SortKItem{} [function{}()]
  axiom{R} \exists{R} (Val:SortKItem{}, \equals{SortKItem{}, R} (Val:SortKItem{}, Lbla{}())) []
  axiom{} \or{SortKItem{}} (Lbla{}(), \bottom{SortKItem{}}()) [constructor{}()]",
        ),
        ValueCountReadings::default(),
    );
    let json = (
        "c4570",
        control("c4570-multisort-h2-related-nomodel"),
        one_value,
    );
    for (name, inputs, readings) in [functional, through_arguments, unselected, json] {
        let bounds = no_junk_bounds(&inputs);
        assert!(
            !bounds.is_empty() && bounds.iter().all(|(found, _)| *found == readings),
            "{name}: {bounds:?}"
        );
        // Moved (cause: OVLAP-2 meets NJONE-6): a refusal resting on no reading is the one both
        // modes report (see the test's documentation): the equated argument, or at (b), whose
        // bound rests on no reading either, the bound, first in form order.
        let (expected, form) = if readings.is_empty() {
            (tickets::NOJUNK_COUNT, "(nojunk-bound)")
        } else {
            (tickets::EQ_ARG_EQUATED, "(equation-argument-equated)")
        };
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            match record(&inputs, mode).answer {
                DirectAnswer::Unsupported { ticket, cause } => {
                    assert_eq!(ticket, expected, "{name} in {mode:?}: {cause}");
                    assert!(cause.contains(form), "{name} in {mode:?}: {cause}");
                }
                other => panic!("{name} in {mode:?}: {other:?}"),
            }
        }
        let without_no_junk = {
            let mut parsed = parse_definition(&inputs.0).unwrap();
            let sort = if name == "c4570" {
                "SortJSON"
            } else {
                "SortKItem"
            };
            remove_axioms(
                &mut parsed,
                1,
                |pattern| matches!(pattern, Pattern::Or { sort: Sort::Application { name, .. }, .. } if name == sort),
            );
            (
                Printer::compact().print_definition(&parsed),
                inputs.1.clone(),
                inputs.2.clone(),
            )
        };
        let refused: Vec<UndecidedSentence> = found(&without_no_junk.0, &without_no_junk.2)
            .into_iter()
            .filter(|found| found.form.refuses())
            .collect();
        assert!(
            !refused.is_empty()
                && refused
                    .iter()
                    .all(|found| found.form == UndecidedForm::EquationArgumentEquated),
            "{name} without no-junk: {refused:?}"
        );
    }
}

/// The `nojunk-bound` sentences `inputs` holds, each with the readings its bound rests on.
fn no_junk_bounds(inputs: &(String, String, String)) -> Vec<(ValueCountReadings, String)> {
    found(&inputs.0, &inputs.2)
        .into_iter()
        .filter_map(|found| match found.form {
            UndecidedForm::NoJunkBound(readings) => Some((readings, found.sentence)),
            _ => None,
        })
        .collect()
}

/// The `nojunk-bound` sentences `inputs` holds that bear only where the run meets their symbol
/// (`TextSentences::run_met`, NJONE-9 (2)), each with the readings its bound rests on.
fn run_met_bounds(inputs: &(String, String, String)) -> Vec<(ValueCountReadings, String)> {
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    read_sentences(&parsed, &inputs.2, &loaded)
        .run_met
        .into_iter()
        .filter_map(|met| match met.found.form {
            UndecidedForm::NoJunkBound(readings) => Some((readings, met.found.sentence)),
            _ => None,
        })
        .collect()
}

/// A text of c4503's shape (LISTHOLE) whose KItem, the element sort of the List hooked
/// LIST.List, is declared by `items` (its symbols, their sentences and its no-junk sentence):
/// constants k1 and k2 of List and b and c of T, each written one value, b and c written apart,
/// p : List -> T with the equations p(cat(k1, k2)) = b and p(cat(k2, k1)) = c, and a run go => d.
/// Where `items` confines KItem to one element, the concatenations in both orders are one list
/// and p's equations tie apart values: no model.
fn list_commute_text(module: &str, items: &str) -> (String, String, String) {
    let definition = format!(
        r#"[]
module {module}
  sort SortS{{}} []
  sort SortKItem{{}} []
  sort SortT{{}} []
  hooked-sort SortList{{}} [concat{{}}(Lblcat{{}}()), element{{}}(Lblel{{}}()), hook{{}}("LIST.List"), unit{{}}(Lblunit{{}}())]
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  symbol Lblgo{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbld{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblk1{{}}() : SortList{{}} []
  symbol Lblk2{{}}() : SortList{{}} []
  symbol Lblb{{}}() : SortT{{}} []
  symbol Lblc{{}}() : SortT{{}} []
  symbol Lblp{{}}(SortList{{}}) : SortT{{}} [function{{}}()]
  hooked-symbol Lblunit{{}}() : SortList{{}} [function{{}}(), functional{{}}(), hook{{}}("LIST.unit"), total{{}}()]
  hooked-symbol Lblel{{}}(SortKItem{{}}) : SortList{{}} [function{{}}(), functional{{}}(), hook{{}}("LIST.element"), total{{}}()]
  hooked-symbol Lblcat{{}}(SortList{{}}, SortList{{}}) : SortList{{}} [function{{}}(), functional{{}}(), hook{{}}("LIST.concat"), total{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblgo{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lbld{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortList{{}}, \equals{{SortList{{}}, R}} (Val:SortList{{}}, Lblk1{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortList{{}}, \equals{{SortList{{}}, R}} (Val:SortList{{}}, Lblk2{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortT{{}}, \equals{{SortT{{}}, R}} (Val:SortT{{}}, Lblb{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortT{{}}, \equals{{SortT{{}}, R}} (Val:SortT{{}}, Lblc{{}}())) []
  axiom{{}} \not{{SortT{{}}}} (\and{{SortT{{}}}} (Lblb{{}}(), Lblc{{}}())) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortList{{}}, R}} (X0:SortList{{}}, Lblcat{{}}(Lblk1{{}}(), Lblk2{{}}())), \top{{R}} ())), \equals{{SortT{{}}, R}} (Lblp{{}}(X0:SortList{{}}), \and{{SortT{{}}}} (Lblb{{}}(), \top{{SortT{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortList{{}}, R}} (X0:SortList{{}}, Lblcat{{}}(Lblk2{{}}(), Lblk1{{}}())), \top{{R}} ())), \equals{{SortT{{}}, R}} (Lblp{{}}(X0:SortList{{}}), \and{{SortT{{}}}} (Lblc{{}}(), \top{{SortT{{}}}} ()))) []
{items}
  axiom{{}} \rewrites{{SortS{{}}}} (Lblgo{{}}(), Lbld{{}}()) []
endmodule []
"#
    );
    (definition, r"Lblgo{}()".to_owned(), module.to_owned())
}

/// The text of the control c5080-soundprobe-onto-one-inj-apart, with the no-junk sentence's
/// operands `generators` and `c`'s attributes `c_attributes`, and the sentences `extra` added:
/// sorts A < T by a written subsort sentence, the one `sortInjection{}()` symbol `inj`, `a1` of A
/// and `c` of T each written one value, T's no-junk sentence, and a run go => done.
fn onto_one_injection(
    generators: &str,
    c_attributes: &str,
    extra: &str,
) -> (String, String, String) {
    one_injection_text(
        "C5080-SOUNDPROBE-ONTO-ONE-INJ-APART",
        c_attributes,
        &format!("  axiom{{}} \\or{{SortT{{}}}} ({generators}) [constructor{{}}()]\n{extra}"),
    )
}

/// The text of the module `module`: sorts A < T by a written subsort sentence, the one
/// `sortInjection{}()` symbol `inj`, `a1` of A and `c` of T (attributes `c_attributes`) each
/// written one value, the sentences `sentences`, and a run go => done.
fn one_injection_text(
    module: &str,
    c_attributes: &str,
    sentences: &str,
) -> (String, String, String) {
    one_injection_text_of(module, c_attributes, true, sentences)
}

/// [`one_injection_text`], with `c`'s one-value sentence written only where `c_valued` holds.
fn one_injection_text_of(
    module: &str,
    c_attributes: &str,
    c_valued: bool,
    sentences: &str,
) -> (String, String, String) {
    let c_one_value = if c_valued {
        r"  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lblc{}())) []
"
    } else {
        ""
    };
    let definition = format!(
        r"[]
module {module}
  sort SortS{{}} []
  sort SortA{{}} []
  sort SortT{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  symbol Lblgo{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbldone{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbla1{{}}() : SortA{{}} []
  symbol Lblc{{}}() : SortT{{}} [{c_attributes}]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblgo{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lbldone{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortA{{}}, \equals{{SortA{{}}, R}} (Val:SortA{{}}, Lbla1{{}}())) []
{c_one_value}  axiom{{R}} \exists{{R}} (Val:SortT{{}}, \equals{{SortT{{}}, R}} (Val:SortT{{}}, inj{{SortA{{}}, SortT{{}}}} (From:SortA{{}}))) [subsort{{SortA{{}}, SortT{{}}}}()]
{sentences}
  axiom{{}} \rewrites{{SortS{{}}}} (Lblgo{{}}(), Lbldone{{}}()) []
endmodule []
"
    );
    (definition, "Lblgo{}()".to_owned(), module.to_owned())
}

/// c5080's no-junk operands: T is inj{A,T}'s image.
const ONTO_INJECTION: &str =
    r"\exists{SortT{}} (V:SortA{}, inj{SortA{}, SortT{}} (V:SortA{})), \bottom{SortT{}}()";

/// c5080: T's no-junk sentence makes every element of T inj{A,T}'s, and c, written one value and
/// carrying none of the attributes kk:t401-inj-ctor-distinct [ruling.kore] (4)'s scope test reads,
/// is apart from inj{A,T}'s image by the convention's sentence ((6)): its element is the
/// injection's and not, so the text has no model by t401's (7) and kk:t836-written-facts-no-
/// denotation's clause (i), the membership alone, in both modes, recording no reading (t401 is
/// settled): `nomodel {t401, t836}`, end.toml's (t836 (6i) names t401 beside t836). The cause:
/// without the whole-text step the run gives its finals.
#[test]
fn a_no_junk_sentence_onto_an_injection_beside_a_symbol_apart_from_it_answers_no_model() {
    let name = "c5080-soundprobe-onto-one-inj-apart";
    control_answers_no_model(name, UndecidedForm::NoJunkInjectionApart);
    let inputs = control(name);
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = record(&inputs, mode);
        assert!(
            record.readings.is_empty() && record.picks.is_empty(),
            "{name} in {mode:?}: {record:?}"
        );
    }
}

/// The module of the texts that equate c with an injected element ([`one_injection_text`]).
const EQUATED_MODULE: &str = "EQUATED-WITH-INJECTION";

/// The equation c() = inj{A,T}(a1()) as kompile writes an equation of a constant: an `\implies`
/// whose premise is `\and(\top, \top)` and whose value is conjoined with `\top`.
const C_EQUALS_INJECTED: &str = r"  axiom{R} \implies{R} (\and{R} (\top{R}(), \top{R}()), \equals{SortT{}, R} (Lblc{}(), \and{SortT{}} (inj{SortA{}, SortT{}} (Lbla1{}()), \top{SortT{}}()))) []";

/// The same equation under the premise `\and(\bottom, \top)`, which holds at no valuation.
const C_EQUALS_INJECTED_NEVER: &str = r"  axiom{R} \implies{R} (\and{R} (\bottom{R}(), \top{R}()), \equals{SortT{}, R} (Lblc{}(), \and{SortT{}} (inj{SortA{}, SortT{}} (Lbla1{}()), \top{SortT{}}()))) []";

/// A second symbol declared `sortInjection{}()`.
const SECOND_INJECTION: &str = r"  symbol inj2{From, To}(From) : To [sortInjection{}()]";

/// A written equation c() = inj{A,T}(a1()), applying at every valuation, beside c's and a1's
/// one-value sentences and the written subsort sentence A < T, at a c that carries none of the
/// attributes kk:t401-inj-ctor-distinct [ruling.kore] (4)'s scope test reads (the test reads no
/// equation of c, this one included: its (7)). The convention's sentence ((6)) holds c apart from
/// inj{A,T} at every element of A, and the equation makes c's one element inj{A,T}(a1)'s: no
/// model by t401's (7), in both modes, recording no reading (t401 is settled, the rest written).
/// The cause: without the whole-text step the default run gives its finals {done}, a wrong value.
#[test]
fn an_equation_of_a_symbol_apart_from_an_injection_to_an_injected_element_answers_no_model() {
    let inputs = one_injection_text(EQUATED_MODULE, "", C_EQUALS_INJECTED);
    answers_no_model(
        "c = inj(a1)",
        &inputs,
        UndecidedForm::EquatedInjectionApart,
        // c5110's end: t401's (7) and t836's (f), a tie of apart values (a8's OVLTOP-4d ruling 2
        // (b)).
        &BTreeSet::from(["kk:t401-inj-ctor-distinct".to_owned(), T836.to_owned()]),
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = record(&inputs, mode);
        assert!(
            record.readings.is_empty() && record.picks.is_empty(),
            "c = inj(a1) in {mode:?}: {record:?}"
        );
    }
}

/// The contrasts, each differing from the case above only in the cause: c declared
/// `function{}()`, which takes it out of t401's scope test, so its element may be inj{A,T}'s; or
/// the equation under a premise that holds at no valuation, so it states nothing. Either has a
/// model, nothing is decided false, and the run's finals stand.
#[test]
fn an_equation_to_an_injected_element_without_the_conventions_apartness_keeps_the_run() {
    for (context, inputs) in [
        (
            "c = inj(a1) with c a function",
            one_injection_text(EQUATED_MODULE, r"function{}()", C_EQUALS_INJECTED),
        ),
        (
            "c = inj(a1) under bottom",
            one_injection_text(EQUATED_MODULE, "", C_EQUALS_INJECTED_NEVER),
        ),
    ] {
        let parsed = parse_definition(&inputs.0).unwrap();
        let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
        let sentences = read_sentences(&parsed, &inputs.2, &loaded);
        assert!(
            sentences.decided_false.is_empty(),
            "{context}: {sentences:?}"
        );
        let answer = record(&inputs, ReadingModeArg::Default).answer;
        assert!(
            matches!(answer, DirectAnswer::Finals(_)),
            "{context}: {answer:?}"
        );
    }
}

/// The contrast with a second `sortInjection{}()` symbol, differing only in it: which injection
/// the convention names is kk:t841-several-sort-injections's matter, so the form is not read and
/// nothing is decided false of it.
#[test]
fn an_equation_to_an_injected_element_beside_two_injections_is_not_read() {
    let inputs = one_injection_text(
        EQUATED_MODULE,
        "",
        &format!("{C_EQUALS_INJECTED}\n{SECOND_INJECTION}"),
    );
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(
        sentences.decided_false.is_empty(),
        "two injections: {sentences:?}"
    );
    let answer = record(&inputs, ReadingModeArg::Default).answer;
    assert!(
        matches!(answer, DirectAnswer::Finals(_)),
        "two injections: {answer:?}"
    );
}

/// A second generator b of T, one value, beside inj{A,T}: c's element is b's or the injection's.
const ONTO_B_AND_INJECTION: &str = r"Lblb{}(), \exists{SortT{}} (V:SortA{}, inj{SortA{}, SortT{}} (V:SortA{})), \bottom{SortT{}}()";

/// b's declaration and one-value sentence.
const B_DECLARED: &str = r"  symbol Lblb{}() : SortT{} []
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lblb{}())) []";

/// c5080 with a second generator b that the text writes apart from c: c is apart from b by the
/// written sentence and from inj{A,T}'s image by t401's convention, so the text has no model by
/// t401's (7) and t836's clause (i) as before, `nomodel {t401, t836}`, in both modes. The
/// contrast, differing only in the cause: without the written apartness of c and b, c's element
/// may be b's, and nothing is decided false.
#[test]
fn a_no_junk_sentence_onto_an_injection_and_a_symbol_written_apart_answers_no_model() {
    let apart = format!(
        "{B_DECLARED}\n  axiom{{}} \\not{{SortT{{}}}} (\\and{{SortT{{}}}} (Lblc{{}}(), Lblb{{}}())) []"
    );
    answers_no_model(
        "c5080 with b written apart",
        &onto_one_injection(ONTO_B_AND_INJECTION, "", &apart),
        UndecidedForm::NoJunkInjectionApart,
        &BTreeSet::from(["kk:t401-inj-ctor-distinct".to_owned(), T836.to_owned()]),
    );
    let inputs = onto_one_injection(ONTO_B_AND_INJECTION, "", B_DECLARED);
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(
        sentences.decided_false.is_empty(),
        "c5080 with b not written apart: {sentences:?}"
    );
}

/// b's declaration as a constructor, and its one-value sentence.
const B_CONSTRUCTOR_DECLARED: &str = r"  symbol Lblb{}() : SortT{} [constructor{}()]
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lblb{}())) []";

/// NJMIXED (a8's ruling (1) of 2026-12-05): c5080's text with c a constructor, written one value,
/// and T's no-junk sentence listing inj{A,T} and b, c unlisted and not written apart from b.
/// t401's convention holds c apart from inj{A,T}'s image; where b is a constructor,
/// kk:t396-ctor-attribute-alone parts c from b under every reading where no sentence equates
/// their terms, and then c's element is a generator's and none's: no model, which krust does not
/// decide (it reads no t396 apartness at the no-junk sentence). Where b carries no attribute
/// t396 states nothing of b ((6)), and with a second `sortInjection{}()` symbol which injection
/// the convention names is kk:t841-several-sort-injections's matter; either way the run's `{done}`
/// is not shown to hold in every model. Each refuses in both modes
/// ([`UndecidedForm::NoJunkUnlistedConstructor`]); before NJMIXED each gave the run's finals
/// (the measured broad form, a generator without `constructor{}()` beside it).
#[test]
fn an_unlisted_constructor_beside_an_injection_and_another_generator_refuses() {
    let several = format!("{B_CONSTRUCTOR_DECLARED}\n{SECOND_INJECTION}");
    for (name, extra) in [
        ("one injection, b a constructor", B_CONSTRUCTOR_DECLARED),
        ("one injection, b no constructor", B_DECLARED),
        ("two injections, b a constructor", several.as_str()),
    ] {
        refuses_inputs(
            name,
            &onto_one_injection(ONTO_B_AND_INJECTION, r"constructor{}()", extra),
            UndecidedForm::NoJunkUnlistedConstructor,
            tickets::NOJUNK_COUNT,
        );
    }
}

/// NJMIXED's contrasts. The complete listing (c, b and inj{A,T}) leaves no symbol unlisted: no
/// refusing sentence is found, and the default run keeps its finals (the strict run stops at its
/// own step, go's and done's `functional{}()`). c a constructor written apart from b is the decided no model of
/// [`a_no_junk_sentence_onto_an_injection_and_a_symbol_written_apart_answers_no_model`] (t401's
/// convention and the written sentence part c from every generator), which the refusal does not
/// shadow: `nomodel {t401, t836}` in both modes.
#[test]
fn an_unlisted_constructor_contrasts_complete_listing_and_decided_apartness() {
    let listed = format!(r"Lblc{{}}(), {ONTO_B_AND_INJECTION}");
    let complete = onto_one_injection(&listed, r"constructor{}()", B_CONSTRUCTOR_DECLARED);
    let refused: Vec<UndecidedSentence> = found(&complete.0, &complete.2)
        .into_iter()
        .filter(|found| found.form.refuses())
        .collect();
    assert!(refused.is_empty(), "complete listing: {refused:?}");
    let answer = record(&complete, ReadingModeArg::Default).answer;
    assert!(
        matches!(answer, DirectAnswer::Finals(_)),
        "complete listing Default: {answer:?}"
    );
    // The strict run stops at its own step (go's and done's `functional{}()` beside
    // `constructor{}()`), not at the no-junk count.
    let answer = record(&complete, ReadingModeArg::Strict).answer;
    assert!(
        !matches!(&answer, DirectAnswer::Unsupported { ticket, .. } if *ticket == tickets::NOJUNK_COUNT),
        "complete listing Strict: {answer:?}"
    );
    let apart = format!(
        "{B_CONSTRUCTOR_DECLARED}\n  axiom{{}} \\not{{SortT{{}}}} (\\and{{SortT{{}}}} (Lblc{{}}(), Lblb{{}}())) []"
    );
    answers_no_model(
        "c a constructor written apart from b",
        &onto_one_injection(ONTO_B_AND_INJECTION, r"constructor{}()", &apart),
        UndecidedForm::NoJunkInjectionApart,
        &BTreeSet::from(["kk:t401-inj-ctor-distinct".to_owned(), T836.to_owned()]),
    );
}

/// The symbols `d` of T of the kinds the no-junk reading once skipped, each carrying
/// `constructor{}()`: with `function{}()` (no sentence decides the no-junk sentence false by it),
/// with `anywhere{}()`, and hooked.
const SKIPPED_KIND_CONSTRUCTORS: [(&str, &str); 3] = [
    (
        "d a constructor carrying function{}()",
        r"  symbol Lbld{}() : SortT{} [constructor{}(), function{}()]",
    ),
    (
        "d a constructor carrying anywhere{}()",
        r"  symbol Lbld{}() : SortT{} [constructor{}(), anywhere{}()]",
    ),
    (
        "d a hooked constructor",
        r#"  hooked-symbol Lbld{}() : SortT{} [constructor{}(), hook{}("NJMIXED2.d")]"#,
    ),
];

/// The same kinds without `constructor{}()`.
const SKIPPED_KIND_OTHERS: [(&str, &str); 3] = [
    (
        "d a function",
        r"  symbol Lbld{}() : SortT{} [function{}()]",
    ),
    (
        "d an anywhere symbol",
        r"  symbol Lbld{}() : SortT{} [anywhere{}()]",
    ),
    (
        "d a hooked function",
        r#"  hooked-symbol Lbld{}() : SortT{} [function{}(), hook{}("NJMIXED2.d")]"#,
    ),
];

/// NJMIXED's complete listing (c and b constructors, written one value, and inj{A,T}), the
/// symbol `d` declared `d_declared` beside it, listed among the generators where `d_listed` holds.
fn complete_listing_beside(d_declared: &str, d_listed: bool) -> (String, String, String) {
    let listed = if d_listed {
        format!(r"Lblc{{}}(), Lbld{{}}(), {ONTO_B_AND_INJECTION}")
    } else {
        format!(r"Lblc{{}}(), {ONTO_B_AND_INJECTION}")
    };
    onto_one_injection(
        &listed,
        r"constructor{}()",
        &format!("{B_CONSTRUCTOR_DECLARED}\n{d_declared}"),
    )
}

/// NJMIXED-2 (a8, 2026-12-05): an unlisted constructor beside a no-junk sentence of the theory
/// refuses whatever else it carries. NJMIXED's complete listing of T (c, b, inj{A,T}) beside a
/// constructor d of T it does not list, d carrying `function{}()`, `anywhere{}()` or a hook: a
/// `constructor{}()` symbol is a constructor whatever else it carries (KCore's member ruling), so
/// kk:t396-ctor-attribute-alone gives d an element and parts it from c and b where no sentence
/// equates their terms, and the no-junk sentence makes that element a generator's; for the
/// anywhere constructor, whose apartness t396 leaves unstated, whether a model keeps the run's
/// finals is not shown either. Each refuses in both modes
/// ([`UndecidedForm::NoJunkUnlistedConstructor`]). Measured on main's build (e7a702b720) before
/// the fix: each skipped the no-junk reading and answered the run's finals `{done}` in the
/// default mode, unchecked (the strict run stopped at go's and done's own open point).
#[test]
fn an_unlisted_constructor_of_a_once_skipped_kind_refuses() {
    for (name, d_declared) in SKIPPED_KIND_CONSTRUCTORS {
        refuses_inputs(
            name,
            &complete_listing_beside(d_declared, false),
            UndecidedForm::NoJunkUnlistedConstructor,
            tickets::NOJUNK_COUNT,
        );
    }
}

/// NJMIXED-2's contrasts, which keep answering: each constructor d of the case above listed among
/// the generators, so no constructor is unlisted; and d of each kind without `constructor{}()`,
/// unlisted, which is no generator and of which t396 states nothing ((6)), so the sentence beside
/// it refuses nothing. No refusing sentence is found, and the default run gives its finals. The
/// hooked d without `constructor{}()` carries `function{}()`: the load refuses a hook without it.
#[test]
fn a_no_junk_sentence_beside_no_unlisted_constructor_of_a_once_skipped_kind_keeps_the_run() {
    let cases = SKIPPED_KIND_CONSTRUCTORS
        .iter()
        .map(|(name, d_declared)| (*name, complete_listing_beside(d_declared, true)))
        .chain(
            SKIPPED_KIND_OTHERS
                .iter()
                .map(|(name, d_declared)| (*name, complete_listing_beside(d_declared, false))),
        );
    for (name, inputs) in cases {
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
}

/// The contrasts, each differing from c5080 only in the cause: the no-junk sentence also lists c,
/// so c's element is c's own generator's; or c is declared `function{}()`, which takes it out of
/// t401's scope test, so its element may be inj{A,T}'s. Either has a model, and the run's finals
/// stand.
#[test]
fn a_no_junk_sentence_onto_an_injection_without_the_conventions_apartness_keeps_the_run() {
    let listed = format!(r"Lblc{{}}(), {ONTO_INJECTION}");
    for (context, inputs) in [
        ("c5080 listing c", onto_one_injection(&listed, "", "")),
        (
            "c5080 with c a function",
            onto_one_injection(ONTO_INJECTION, r"function{}()", ""),
        ),
    ] {
        let parsed = parse_definition(&inputs.0).unwrap();
        let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
        let sentences = read_sentences(&parsed, &inputs.2, &loaded);
        assert!(
            sentences.decided_false.is_empty(),
            "{context}: {sentences:?}"
        );
        let answer = record(&inputs, ReadingModeArg::Default).answer;
        assert!(
            matches!(answer, DirectAnswer::Finals(_)),
            "{context}: {answer:?}"
        );
    }
}

/// The entries a no model names whose contradiction is kk:t401-inj-ctor-distinct's (7) and whose
/// other ingredient, `c`'s element, is kk:t400-ctor-functional's under each of its readings: t401
/// alone, t400 being recorded and not named (t836 naming line, 2026-12-05).
fn count_and_injection_entries() -> BTreeSet<String> {
    BTreeSet::from(["kk:t401-inj-ctor-distinct".to_owned()])
}

/// c5080's text with no sentence stating c's element, c carrying `c_attributes` and the
/// sentences `extra` added (the controls c5101-c5104).
fn onto_one_injection_unvalued(c_attributes: &str, extra: &str) -> (String, String, String) {
    one_injection_text_of(
        "ONTO-ONE-INJECTION-C-UNVALUED",
        c_attributes,
        false,
        &format!("  axiom{{}} \\or{{SortT{{}}}} ({ONTO_INJECTION}) [constructor{{}}()]\n{extra}"),
    )
}

/// The given texts answer `nomodel` of t401 and of the entries `beside`: the contradiction is
/// t401's (7), and c's element, stated by no written sentence, is kk:t400-ctor-functional's under
/// each of its readings ([ruling.kore] (2), (4): `one-value` and `at-least-one` share the
/// at-least part). t400 supplies only that value count, so it is recorded and not named (t836
/// naming line, 2026-12-05; before, it was named in both modes): the default end records its
/// one-value and the strict end is open on it ([`answers_value_count_no_model`]).
fn answers_no_model_of_count_and_injection(
    cases: &[(&str, (String, String, String))],
    form: UndecidedForm,
    beside: &[&str],
) {
    let mut entries = count_and_injection_entries();
    entries.extend(beside.iter().map(|entry| (*entry).to_owned()));
    for (context, inputs) in cases {
        answers_value_count_no_model(context, inputs, form, &entries);
    }
}

/// The controls c5101 (c carrying no attribute), c5102 (c `functional{}()` alone) and c5103 (c
/// `total{}()` alone): c5080 with no written sentence stating c's element. kk:t400-ctor-functional
/// [ruling.kore] (3)'s reader's test selects c in each (it reads neither attribute), and both of
/// its readings give c an element; t401's convention holds c apart from inj{A,T}'s image, onto
/// which the no-junk sentence puts every element of T. No model (t836's clause (i), the
/// membership alone, t401 named beside it as the entry supplying the apartness, t836 (6i)), t400
/// recorded and not named (T400UNNAME's ends): default `nomodel{t401, t836}` recording
/// one-value, strict open on t400. The cause: without the whole-text step the run gives finals
/// {done}. NJMIXED: c5101 with c a constructor answers the same in both modes: the decided no
/// model is left to this form, and the unlisted-constructor refusal does not answer first in the
/// strict run open on t400.
#[test]
fn a_no_junk_sentence_onto_an_injection_beside_a_symbol_the_count_reader_values_answers_no_model() {
    answers_no_model_of_count_and_injection(
        &[
            ("c5101", onto_one_injection_unvalued("", "")),
            ("c5102", onto_one_injection_unvalued(r"functional{}()", "")),
            ("c5103", onto_one_injection_unvalued(r"total{}()", "")),
            (
                "c5101 with c a constructor",
                onto_one_injection_unvalued(r"constructor{}()", ""),
            ),
        ],
        UndecidedForm::NoJunkInjectionApart,
        &[T836],
    );
}

/// The contrasts, each differing from c5101 or c5080 only in the cause: c5104, c declared
/// `function{}()` and `total{}()`, which takes it out of both t400's and t401's tests; and c5100,
/// c5080 beside a second, unused `sortInjection{}()` symbol, where which injection the convention
/// names is kk:t841-several-sort-injections's matter. Nothing is decided false, and the default
/// run's finals stand; the strict run stops at the readings go and done's step rests on, as at
/// c5080's other contrasts, and answers no model in neither mode.
#[test]
fn a_no_junk_sentence_onto_an_injection_beside_a_symbol_out_of_both_tests_keeps_the_run() {
    for (context, inputs) in [
        (
            "c5104",
            onto_one_injection_unvalued(r"function{}(), total{}()", ""),
        ),
        (
            "c5100",
            onto_one_injection(ONTO_INJECTION, "", SECOND_INJECTION),
        ),
    ] {
        let parsed = parse_definition(&inputs.0).unwrap();
        let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
        let sentences = read_sentences(&parsed, &inputs.2, &loaded);
        assert!(
            sentences.decided_false.is_empty(),
            "{context}: {sentences:?}"
        );
        let answer = record(&inputs, ReadingModeArg::Default).answer;
        assert!(
            matches!(answer, DirectAnswer::Finals(_)),
            "{context}: {answer:?}"
        );
        let answer = record(&inputs, ReadingModeArg::Strict).answer;
        assert!(
            !matches!(answer, DirectAnswer::NoModel { .. }),
            "{context} in Strict: {answer:?}"
        );
    }
}

/// The equation c() = inj{A,T}(a1()) of
/// [`an_equation_of_a_symbol_apart_from_an_injection_to_an_injected_element_answers_no_model`]
/// with no sentence stating c's element. The equation makes c()'s whole set inj{A,T}(a1)'s, and
/// both of t400's readings make it non-empty: an element of it is c's and inj{A,T}'s, which t401's
/// convention denies. `nomodel{t400, t401}` in both modes, recording nothing.
#[test]
fn an_equation_of_a_symbol_the_count_reader_values_to_an_injected_element_answers_no_model() {
    answers_no_model_of_count_and_injection(
        &[(
            "c = inj(a1), c unvalued",
            one_injection_text_of(EQUATED_MODULE, "", false, C_EQUALS_INJECTED),
        )],
        UndecidedForm::EquatedInjectionApart,
        &[T836],
    );
}

/// The controls of an overload family whose three written sentences have no common model
/// (kk:t836-written-facts-no-denotation (f)): the overload axiom `g(.., inj(K), ..) = s(K0, ..)`,
/// a bare `\equals` with no premise; `s`'s one-value sentence; and the no-confusion of `g` and
/// `s` at every argument. At any valuation `s(..)` is one element, `g(..)` is the same set, and
/// `g(..)` shares no element with `s(..)`: no model, under every reading, in both modes, and the
/// answer records no reading. c4134-c4136 add a second injection `inj2`, which `g`'s argument
/// does not need: `g` applied to a set is the union of its applications, all apart from `s`'s.
/// c641 writes the same three; its run alone gave `{c}` by default and stopped in strict mode.
#[test]
fn an_overload_axiom_beside_written_no_confusion_and_one_value_answers_no_model() {
    for name in [
        "c4514-t330fix2-t197-written-noconf-nomodel",
        "c380-ovl-covered-lower",
        "c381-ovl-uncovered-ticket",
        "c641-ovl-covered-down",
        "c4134-keysorder5-two-injections-overload",
        "c4135-keysorder6-inj2-term-inj-rule",
        "c4136-keysorder6-ovldown-inj2",
    ] {
        control_answers_no_model(name, UndecidedForm::WrittenEqualityApart);
        let inputs = control(name);
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let record = record(&inputs, mode);
            assert!(
                record.readings.is_empty() && record.picks.is_empty(),
                "{name} in {mode:?}: {record:?}"
            );
        }
    }
}

/// The contrasts: c4514's text with one of the three sentences left out. Without p's one-value
/// sentence nothing written gives p(v) an element (its element would rest on functional{}()
/// alone, kk:t397-functional-attribute-alone: c4537's text); without the no-confusion nothing
/// written keeps q's terms apart from p's; without the overload axiom nothing written makes
/// them one set. In each the sentence is not decided false, and no mode answers nomodel. Since
/// AUDIT396-5 each refuses in both modes at t396's default no junk of E (the text writes none),
/// where the run's own answer stood before.
#[test]
fn an_overload_axiom_missing_one_of_the_three_written_sentences_keeps_the_run() {
    type Drop = fn(&Pattern) -> bool;
    fn applies(pattern: &Pattern, head: &str) -> bool {
        matches!(pattern, Pattern::Application { symbol, .. } if symbol.name == head)
    }
    let name = "c4514-t330fix2-t197-written-noconf-nomodel";
    let one_value: Drop = |pattern| {
        matches!(pattern, Pattern::Exists { body, .. }
            if matches!(body.as_ref(), Pattern::Equals { right, .. } if applies(right, "Lblp")))
    };
    let no_confusion: Drop = |pattern| {
        matches!(pattern, Pattern::Not { argument, .. }
            if matches!(argument.as_ref(), Pattern::And { arguments, .. }
                if arguments.iter().any(|argument| applies(argument, "Lblp"))))
    };
    let overload: Drop = |pattern| matches!(pattern, Pattern::Equals { .. });
    let drops: [(&str, Drop); 3] = [
        ("p's one-value sentence", one_value),
        ("the no-confusion of q and p", no_confusion),
        ("the overload axiom", overload),
    ];
    for (dropped, drop) in drops {
        let context = format!("{name} without {dropped}");
        let inputs = edited(name, |definition| remove_axioms(definition, 1, drop));
        let parsed = parse_definition(&inputs.0).unwrap();
        let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
        let sentences = read_sentences(&parsed, &inputs.2, &loaded);
        assert!(
            sentences
                .decided_false
                .iter()
                .all(|found| found.form != UndecidedForm::WrittenEqualityApart),
            "{context}: {sentences:?}"
        );
        // Re-pinned (AUDIT396-5): E has no written no-junk sentence. Without the overload axiom q
        // is no member, so t396's default no junk confines E to the elements of a, p(v) and
        // inj{V,E}(v) beside q, no generator, whose functional axiom demands a value: a refusal
        // in both modes. Re-pinned (MEMGEN-2, t396 (14)): where the overload axiom stands, q is a
        // member carrying neither function{}() nor hook{}(), so a generator of E's default no
        // junk; it takes E, so nothing confines E finitely and the run's own answer stands.
        let default_bound = (dropped == "the overload axiom").then_some("SortE{}");
        keeps_the_run_or_refuses_at_a_default_bound(&context, &inputs, default_bound, false);
    }
}

/// The controls of kk:t330-ovl-fun-ctor's cap pair with capGas's no-confusion with inf written
/// (kk:t836-written-facts-no-denotation (6f), its chain): the overload axiom capGas(inj(K0)) =
/// capN(K0), capN's one equation capN(X0) = inf where X0 is in z, z's and inf's one-value
/// sentences, and the no-confusion of capGas and inf at every argument. At K0 = z's element the
/// equation applies, so capGas(inj(z)) is capN(z), which is inf's one element, and shares no
/// element with inf: no model, in both modes, from each of the three starts, recording nothing.
#[test]
fn an_overload_axiom_reaching_an_apart_value_through_an_equation_answers_no_model() {
    for name in [
        "c1810-kdoverload-t330-capgas-overload",
        "c1811-kdoverload-t330-capn-not-redefined",
        "c1812-kdoverload-t330-capgas-uncovered",
    ] {
        control_answers_no_model(name, UndecidedForm::WrittenEqualityApart);
        let inputs = control(name);
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let record = record(&inputs, mode);
            assert!(
                record.readings.is_empty() && record.picks.is_empty(),
                "{name} in {mode:?}: {record:?}"
            );
        }
    }
}

/// The contrasts: c1810's text with capN's equation under a requires, `\bottom` in place of its
/// `\top`, which holds at no valuation, so the equation states nothing of capN(z) and capN(z) may
/// be any element apart from inf; and c4510's text, c1810's without capGas's no-confusion with inf.
/// In neither is the overload axiom decided false. The first keeps the run's own answer in the
/// default mode, and the strict run stops at Gas's open no-junk point, capGas being out of t396
/// (4)'s clash (FREEGEN-3b); c4510 refuses in both at t396's default no junk of Gas
/// (AUDIT396-5).
#[test]
fn an_overload_axiom_whose_equation_does_not_reach_an_apart_value_keeps_the_run() {
    let unapplied = edited("c1810-kdoverload-t330-capgas-overload", |definition| {
        let mut changed = 0;
        for sentence in &mut definition.modules[0].sentences {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let Pattern::Implies { left, .. } = pattern.as_mut() else {
                continue;
            };
            let Pattern::And { arguments, .. } = left.as_mut() else {
                continue;
            };
            let Pattern::Top { sort } = &arguments[0] else {
                continue;
            };
            arguments[0] = Pattern::Bottom { sort: sort.clone() };
            changed += 1;
        }
        assert_eq!(changed, 1);
    });
    // Re-pinned (MEMGEN-2, t396 (14)): c4510's Gas has no written no-junk sentence, and capGas,
    // a member carrying neither function{}() nor hook{}() (anywhere, functional, injective), is
    // a generator of its default no junk beside inf and inj{N,Gas} (capN, a function member, is
    // none). capGas takes Gas, so nothing confines Gas finitely, no default bound fires, and the
    // run's own answer stands (before, capGas read as no generator, Gas confined to inf and
    // inj{N,Gas}(z), a refusal).
    for (context, inputs, default_bound) in [
        ("c1810 under a requires that fails", unapplied, None),
        (
            "c4510",
            control("c4510-c1810end-t330-written-overload-decides"),
            None,
        ),
    ] {
        let parsed = parse_definition(&inputs.0).unwrap();
        let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
        let sentences = read_sentences(&parsed, &inputs.2, &loaded);
        assert!(
            sentences
                .decided_false
                .iter()
                .all(|found| found.form != UndecidedForm::WrittenEqualityApart),
            "{context}: {sentences:?}"
        );
        // Moved (FREEGEN-3b, Layer 1): capGas is an overload member, out of t396 (4)'s clash
        // (its last bullets), so its terms are not kept apart in every model and Gas's no-junk
        // point is open (nojunk-unfree), which a strict run does not take: c1810's strict run
        // now stops there (a refusal, sound) instead of keeping capN(z).
        let strict_unfree = context.starts_with("c1810");
        keeps_the_run_or_refuses_at_a_default_bound(context, &inputs, default_bound, strict_unfree);
    }
}

/// In both modes `inputs` answer the run's own answer, no nomodel; or, where `default_bound`
/// names a sort, refuse with the no-junk count's ticket at t396's default no junk there
/// ([`UndecidedForm::NoJunkDefaultBound`], AUDIT396-2 G1); or, where `strict_unfree` holds, the
/// strict run refuses at an open no-junk point whose constructors Layer 1 does not keep apart
/// ([`UndecidedForm::NoJunkUnfree`]).
fn keeps_the_run_or_refuses_at_a_default_bound(
    context: &str,
    inputs: &(String, String, String),
    default_bound: Option<&str>,
    strict_unfree: bool,
) {
    let (definition, start, module) = inputs;
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let answer = record(inputs, mode).answer;
        assert!(
            !matches!(answer, DirectAnswer::NoModel { .. }),
            "{context} in {mode:?}: {answer:?}"
        );
        if strict_unfree && matches!(mode, ReadingModeArg::Strict) {
            match &answer {
                DirectAnswer::Unsupported { cause, .. } => assert!(
                    cause.contains("constructor-attribute-meaning")
                        && cause.contains("nojunk-unfree"),
                    "{context} in {mode:?}: {cause}"
                ),
                other => panic!("{context} in {mode:?}: {other:?}"),
            }
            continue;
        }
        if let Some(sort) = default_bound {
            match &answer {
                DirectAnswer::Unsupported { ticket, cause } => {
                    assert_eq!(*ticket, tickets::NOJUNK_COUNT, "{context} in {mode:?}");
                    assert!(
                        cause.contains(&format!(
                            "kk:t396-ctor-attribute-alone's default no junk at {sort}"
                        )) && cause.contains("(nojunk-default-bound)"),
                        "{context} in {mode:?}: {cause}"
                    );
                }
                other => panic!("{context} in {mode:?}: {other:?}"),
            }
            continue;
        }
        let unrefused =
            direct_record_unrefused(definition, module, start, BUDGET, mode, &[] as &[&str])
                .unwrap();
        assert_eq!(answer, unrefused.answer, "{context} in {mode:?}");
    }
}

/// The controls of two equation axioms of one function symbol, of one number and none of a
/// smaller one, that both apply at one argument and state two values written one element each
/// and written apart (kk:t836-written-facts-no-denotation, its clause (a)): the application is
/// both values' one element, which share none, so the text has no model, whatever the run
/// applies. c4180's run reaches the tie, but one member carries `non-executable{}()`, which the
/// run does not apply and which is a sentence of the theory all the same (its run alone gives
/// `b`); c4831's owise tie (kk:t210-eq-several-owise too) and c4850's unmarked one sit where no
/// run applies `g` (their runs alone give `d`). Both modes, no reading recorded.
#[test]
fn an_equation_tie_of_apart_values_answers_no_model_wherever_it_sits() {
    for name in [
        "c4180-nomodelset2-t836-tie-nonexec-axiom",
        "c4831-whole836-owise-unapplied-nomodel",
        "c4850-fnmeet-ctor-values-unapplied-nomodel",
    ] {
        control_answers_no_model(name, UndecidedForm::EquationTieApart);
        let inputs = control(name);
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let record = record(&inputs, mode);
            assert!(
                record.readings.is_empty() && record.picks.is_empty(),
                "{name} in {mode:?}: {record:?}"
            );
        }
    }
}

/// The controls of a written injectivity sentence against a shared value
/// (kk:t836-written-facts-no-denotation (g), reason (6g)): an overload axiom `k(inj(K0), ..) =
/// inj(s(K0, ..))` with no premise beside `k`'s written injectivity sentence, where `s`'s equation
/// and a hook give `s` one integer at two valuations whose arguments differ, and inj{Int, Exp}'s
/// one-value sentence is written along the written subsort. plusExp(inj(0), inj(1)) and
/// plusExp(inj(1), inj(0)) are both inj(1) by INT.add (c1616, c4511, c4543); dblExp at 0 and at
/// 1 is inj(0) by INT.mul's product with 0 (c4895); sqExp at 1 and at -1 is inj(1) by INT.mul's
/// square (c4971). The arguments inj(0) and inj(1), or inj(1) and inj(-1), are apart: two
/// integers under an injection one-to-one along the written subsort
/// (kk:t399-inj-coherence-convention [ruling] (3)). No reading takes part, so each answers no
/// model in both modes, from each start, recording nothing.
#[test]
fn an_overload_axiom_beside_written_injectivity_at_a_shared_value_answers_no_model() {
    for name in [
        "c1616-kdt493ctl-t330-plusexp-overload",
        "c4511-t330fix-plusexp-injective-nomodel",
        "c4543-wholeinj-plusexp-injective-unreached-nomodel",
        "c4895-t332ovl-zero-factor-unapplied-nomodel",
        "c4971-wholeinjbc-square-out-of-probe-ticket",
    ] {
        control_answers_no_model(name, UndecidedForm::WrittenInjectivityShared);
        let inputs = control(name);
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let record = record(&inputs, mode);
            assert!(
                record.readings.is_empty() && record.picks.is_empty(),
                "{name} in {mode:?}: {record:?}"
            );
        }
    }
}

/// The contrasts, each c4850's or c4180's text with one cause taken away: c4851 writes no
/// apartness of the two values; c4852's premises put the argument in two different constants;
/// c4181's second member is a `simplification` claim, no sentence of the theory; and c4850 with
/// `owise{}()` on its second equation, which then has 200 against the first's 50 and is
/// restricted wherever the first applies (kk:t12-eq-priority-owise [ruling.kore]). In none is a
/// tie decided false, and each mode keeps the run's own answer.
#[test]
fn an_equation_pair_missing_a_premise_of_the_tie_keeps_the_run() {
    let ranked = edited("c4850-fnmeet-ctor-values-unapplied-nomodel", |definition| {
        let mut marked = 0;
        for sentence in &mut definition.modules[0].sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            let Pattern::Implies { right, .. } = pattern.as_ref() else {
                continue;
            };
            let Pattern::Equals { right: value, .. } = right.as_ref() else {
                continue;
            };
            let Pattern::And { arguments, .. } = value.as_ref() else {
                continue;
            };
            if matches!(&arguments[0], Pattern::Application { symbol, .. } if symbol.name == "Lble")
            {
                attributes.0.push(parse_pattern("owise{}()").unwrap());
                marked += 1;
            }
        }
        assert_eq!(marked, 1);
    });
    for (context, inputs) in [
        ("c4851", control("c4851-fnmeet-ctor-values-not-apart-value")),
        ("c4852", control("c4852-fnmeet-requires-differ-value")),
        (
            "c4181",
            control("c4181-nomodelset2-t836-tie-simplification-claim"),
        ),
        ("c4850 with owise on its second equation", ranked),
    ] {
        let parsed = parse_definition(&inputs.0).unwrap();
        let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
        let sentences = read_sentences(&parsed, &inputs.2, &loaded);
        assert!(
            sentences
                .decided_false
                .iter()
                .all(|found| found.form != UndecidedForm::EquationTieApart),
            "{context}: {sentences:?}"
        );
        let (definition, start, module) = &inputs;
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let answer = record(&inputs, mode).answer;
            assert!(
                !matches!(answer, DirectAnswer::NoModel { .. }),
                "{context} in {mode:?}: {answer:?}"
            );
            let unrefused =
                direct_record_unrefused(definition, module, start, BUDGET, mode, &[] as &[&str])
                    .unwrap();
            assert_eq!(answer, unrefused.answer, "{context} in {mode:?}");
        }
    }
}

/// The contrast: c4971's text with `_*Int_` hooked `INT.add` in place of `INT.mul`, nothing else
/// changed. sqInt(I) is then I + I, a different integer at each integer, so no two valuations
/// give the overload axiom's right side one value while sqExp's argument differs: the sentence is
/// not decided false, and each mode keeps the run's own answer.
#[test]
fn an_overload_axiom_beside_written_injectivity_at_different_values_keeps_the_run() {
    let inputs = rehooked(
        "c4971-wholeinjbc-square-out-of-probe-ticket",
        "INT.mul",
        "INT.add",
    );
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(
        sentences
            .decided_false
            .iter()
            .all(|found| found.form != UndecidedForm::WrittenInjectivityShared),
        "{sentences:?}"
    );
    let (definition, start, module) = &inputs;
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let answer = record(&inputs, mode).answer;
        assert!(
            matches!(answer, DirectAnswer::Finals(_)),
            "in {mode:?}: {answer:?}"
        );
        let unrefused =
            direct_record_unrefused(definition, module, start, BUDGET, mode, &[] as &[&str])
                .unwrap();
        assert_eq!(answer, unrefused.answer, "in {mode:?}");
    }
}

/// The control's inputs with c3573's sentences at its sort `D` added to its module: three
/// constants of `D`, each denoting one element, pairwise apart, beside a no-junk sentence of two
/// of them. That sentence is decided false (kk:t836-written-facts-no-denotation (3)), and `D`
/// shares no symbol with the control's own sorts.
fn with_three_apart_at_d(name: &str) -> (String, String, String) {
    let added = parse_definition(
        "[]\nmodule D\n  sort SortD{} []\n  symbol Lbla{}() : SortD{} []\n  \
         symbol Lblb{}() : SortD{} []\n  symbol Lblc{}() : SortD{} []\n  \
         axiom{R} \\exists{R} (Val:SortD{}, \\equals{SortD{}, R} (Val:SortD{}, Lbla{}())) []\n  \
         axiom{R} \\exists{R} (Val:SortD{}, \\equals{SortD{}, R} (Val:SortD{}, Lblb{}())) []\n  \
         axiom{R} \\exists{R} (Val:SortD{}, \\equals{SortD{}, R} (Val:SortD{}, Lblc{}())) []\n  \
         axiom{} \\not{SortD{}} (\\and{SortD{}} (Lbla{}(), Lblb{}())) []\n  \
         axiom{} \\not{SortD{}} (\\and{SortD{}} (Lbla{}(), Lblc{}())) []\n  \
         axiom{} \\not{SortD{}} (\\and{SortD{}} (Lblb{}(), Lblc{}())) []\n  \
         axiom{} \\or{SortD{}} (Lbla{}(), Lblb{}(), \\bottom{SortD{}}()) [constructor{}()]\n\
         endmodule []\n",
    )
    .unwrap();
    let module = control(name).2;
    edited(name, |definition| {
        let target = definition
            .modules
            .iter_mut()
            .find(|found| found.name == module)
            .unwrap();
        target
            .sentences
            .extend(added.modules.into_iter().flat_map(|added| added.sentences));
    })
}

/// The entries of `answer`, a `nomodel`.
fn no_model_entries(context: &str, answer: &DirectAnswer) -> BTreeSet<String> {
    match answer {
        DirectAnswer::NoModel { entries, .. } => {
            entries.iter().map(|entry| (*entry).to_owned()).collect()
        }
        other => panic!("{context}: {other:?}"),
    }
}

/// A sentence decided false beside a unit law that leaves the theory no model (c106's,
/// kk:t100-ctor-unit (3)): the unit law's meeting reads the written facts alone, so it rests on
/// no reading and is itself a sentence of the text's decided false
/// ([`UndecidedForm::UnitLaw`]). Both no models are the text's under every reading, so the
/// answer is `nomodel` of both entries (`combine`'s union), in both modes, recording no reading.
/// The cause: without the whole-text step the run does not answer the unit law's no model, which
/// is the text's, and refuses the law it reads only in a fragment where the theory has a model
/// (`unit_law_run`); with it, c106's own text answers the unit law's entry alone.
#[test]
fn a_sentence_decided_false_joins_a_unit_laws_no_model() {
    let inputs = with_three_apart_at_d("c106-kerr-t100-b-swapped");
    let decided = no_junk_no_model();
    let unit_law = unit_law_ids();
    answers_unit_law_no_model(
        "c106-kerr-t100-b-swapped",
        &control("c106-kerr-t100-b-swapped"),
    );
    let (definition, start, module) = &inputs;
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = record(&inputs, mode);
        assert_eq!(
            no_model_entries(&format!("{mode:?}"), &record.answer),
            unit_law.union(&decided).cloned().collect(),
            "{mode:?}"
        );
        assert!(
            record.readings.is_empty(),
            "{mode:?}: {:?}",
            record.readings
        );
        let unrefused =
            direct_record_unrefused(definition, module, start, BUDGET, mode, &[] as &[&str])
                .unwrap();
        match unrefused.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::DECLARATION, "{mode:?}: {cause}");
                assert!(cause.contains("unit{}(..)"), "{mode:?}: {cause}");
            }
            other => panic!("{mode:?} without the step: {other:?}"),
        }
    }
}

/// The ids of a unit law's no model: kk:t100-ctor-unit, and kk:t836-written-facts-no-denotation,
/// whose construct, a tie of apart values, every meeting is, the law among its sentences (KCore's
/// ruling of 2026-12-05; a8's OVLTOP-4d ruling 2 (b); c106's and c4058's ends on main).
fn unit_law_ids() -> BTreeSet<String> {
    BTreeSet::from([
        "kk:t100-ctor-unit".to_owned(),
        "kk:t836-written-facts-no-denotation".to_owned(),
    ])
}

/// `inputs`' text holds a unit law whose meeting rests on no reading, which [`read_sentences`]
/// decides false ([`UndecidedForm::UnitLaw`], kk:t100-ctor-unit), and the run answers `nomodel`
/// of that entry and t836 ([`unit_law_ids`]) in both modes, recording no reading.
fn answers_unit_law_no_model(context: &str, inputs: &(String, String, String)) {
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(
        sentences
            .decided_false
            .iter()
            .any(|found| found.form == UndecidedForm::UnitLaw
                && found.entry == "kk:t100-ctor-unit"),
        "{context}: {sentences:?}"
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = record(inputs, mode);
        assert_eq!(
            no_model_entries(&format!("{context} {mode:?}"), &record.answer),
            unit_law_ids(),
            "{context} {mode:?}"
        );
        assert!(
            record.readings.is_empty(),
            "{context} {mode:?}: {:?}",
            record.readings
        );
    }
}

/// The unit law's entries named by which elements the meeting uses (KCore's ruling of 2026-12-04):
/// c106 as written meets `x` apart from `.E`, `x` one element by its written sentence and `.E`'s
/// element the law's, so the no model is {t100, t836} ([`answers_unit_law_no_model`], the control
/// of that kind). Without `x`'s one-value sentence, `x`, which carries no attribute, has
/// its element by kk:t400-ctor-functional's reader's test alone, the at-least part both readings
/// share: the meeting is decided false, and t400, supplying only that value count, is recorded
/// and not named beside t100 and t836, which supply the law and the construct (t836 naming line,
/// 2026-12-05; a8's OVLTOP-4d ruling 2 (i), (b)): the default end nomodel{t100, t836} recording
/// one-value, the strict end open on t400 (before, both modes named t400 beside t100). The cause:
/// with the sentence written, the meeting uses no element of t400's and records nothing.
#[test]
fn a_unit_law_meeting_records_t400_where_it_uses_an_element_only_t400_gives() {
    let inputs = edited("c106-kerr-t100-b-swapped", |definition| {
        remove_axioms(definition, 1, |pattern| one_value_of(pattern, "Lblx"));
    });
    answers_value_count_no_model_with(
        "c106 without x's one-value sentence",
        &inputs,
        UndecidedForm::UnitLaw,
        &unit_law_ids(),
        false,
    );
    answers_unit_law_no_model(
        "c106-kerr-t100-b-swapped",
        &control("c106-kerr-t100-b-swapped"),
    );
}

/// A sentence decided false in a text whose run is refused before the search (c99's: its unit
/// law lies outside every fragment krust reads it in, kk:t100-ctor-unit): the text has no model
/// under every reading, so the answer is that `nomodel`, not the refusal, in both modes; the
/// refusal is kept after the text's cause as secondary information. The cause: without the
/// whole-text step the same text answers the refusal.
#[test]
fn a_sentence_decided_false_answers_over_a_refusal_before_the_search() {
    let inputs = with_three_apart_at_d("c99-kerr-t100-unit-unruled");
    let decided = no_junk_no_model();
    let (definition, start, module) = &inputs;
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = record(&inputs, mode);
        assert_eq!(
            no_model_entries(&format!("{mode:?}"), &record.answer),
            decided,
            "{mode:?}"
        );
        if let DirectAnswer::NoModel { cause, .. } = &record.answer {
            let secondary = format!(
                "; the request's own refusal, which the text's answer stands over: unsupported \
                 ({}): ",
                tickets::DECLARATION
            );
            assert!(cause.contains(&secondary), "{mode:?}: {cause}");
        }
        assert!(
            record.readings.is_empty(),
            "{mode:?}: {:?}",
            record.readings
        );
        let unrefused =
            direct_record_unrefused(definition, module, start, BUDGET, mode, &[] as &[&str])
                .unwrap();
        match unrefused.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::DECLARATION, "{mode:?}: {cause}");
                assert!(cause.contains("unit"), "{mode:?}: {cause}");
            }
            other => panic!("{mode:?} without the step: {other:?}"),
        }
    }
}

/// The measurement a8 decides the forms' application from: every case of the catalogue whose text
/// holds a sentence the detector finds, with the forms found, the entries the sentences decided
/// false name (with their ingredients), the answers of both modes without the refusal, and the
/// end its `end.toml` states. Written to the file `NMREFUSE_TABLE` names.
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
        "| case | forms found | decided no model | default (unrefused) | strict (unrefused) | \
         end.toml end |"
            .to_owned(),
        "|---|---|---|---|---|---|".to_owned(),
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
        // The entries the sentences decided false name, with their ingredients: the whole-text
        // answer's set, which the unrefused columns leave out.
        let decided = read_sentences(&parsed, &module, &loaded).no_model_entries();
        rows.push(format!(
            "| {case} | {} | {} | {} | {} | {end} |",
            forms.join(", "),
            if decided.is_empty() {
                "-".to_owned()
            } else {
                format!("{decided:?}")
            },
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

/// A text with three simplification equations at `mul`, hooked `INT.mul`: two written without a
/// unique id or label, and one with the id `mul-one`.
const UNNAMED_EQUATIONS: &str = r#"[]
module NAMES
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-symbol Lblmul{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.mul"), functional{}()]
  axiom{R} \implies{R} (\top{R}(), \equals{SortInt{}, R} (Lblmul{}(VarX:SortInt{}, \dv{SortInt{}}("0")), \and{SortInt{}} (\dv{SortInt{}}("0"), \top{SortInt{}}()))) [simplification{}()]
  axiom{R} \implies{R} (\top{R}(), \equals{SortInt{}, R} (Lblmul{}(\dv{SortInt{}}("0"), VarX:SortInt{}), \and{SortInt{}} (\dv{SortInt{}}("0"), \top{SortInt{}}()))) [simplification{}()]
  axiom{R} \implies{R} (\top{R}(), \equals{SortInt{}, R} (Lblmul{}(VarX:SortInt{}, \dv{SortInt{}}("1")), \and{SortInt{}} (VarX:SortInt{}, \top{SortInt{}}()))) [simplification{}(), UNIQUE'Unds'ID{}("mul-one")]
endmodule []
"#;

/// Two equations written without a unique id or label are found under two names, each naming
/// what the text fixes of its sentence, its module and sentence index, beside `UNKNOWN`
/// (k-rust-a8's rule (b) of 2026-12-03): found sentences are deduplicated by name, so a shared
/// name would report one of them. The contrast, an equation carrying its id, is named by the id
/// alone; and the hook-never-paired sentence names the head's hook, by which a report counts it.
#[test]
fn equations_without_ids_are_named_apart() {
    let names: Vec<String> = found(UNNAMED_EQUATIONS, "NAMES")
        .into_iter()
        .filter(|found| found.form == UndecidedForm::HookNeverPaired)
        .map(|found| found.sentence)
        .collect();
    assert_eq!(
        names,
        [
            "the simplification equation UNKNOWN (sentence 2 of module NAMES) at the hooked symbol \
             Lblmul, hooked INT.mul",
            "the simplification equation UNKNOWN (sentence 3 of module NAMES) at the hooked symbol \
             Lblmul, hooked INT.mul",
            "the simplification equation mul-one at the hooked symbol Lblmul, hooked INT.mul",
        ],
    );
}

/// `add` hooked `INT.add`, `sub` hooked `INT.sub` and `and` hooked `BOOL.and`, for the
/// simplification equations below.
const ADD_SUB_AND: &str = r#"  hooked-symbol Lbladd{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.add"), functional{}()]
  hooked-symbol Lblsub{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.sub"), functional{}()]
  hooked-symbol Lbland{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), total{}(), hook{}("BOOL.and"), functional{}()]
"#;

/// The simplification equation `left = right` at sort `sort`, unconditional.
fn simplification(sort: &str, left: &str, right: &str) -> String {
    format!(
        "  axiom{{R}} \\implies{{R}} (\\top{{R}}(), \\equals{{{sort}, R}} ({left}, \\and{{{sort}}} ({right}, \\top{{{sort}}}()))) [simplification{{}}()]\n"
    )
}

/// Simplification equations at hooked symbols that the hooks' values show true are not found:
/// `add(I, 0) = I` and `sub(A, I) = add(A, sub(0, I))`, one linear form on both sides over the
/// integers (kk:t405-hook-attribute A, D), and `and(B, true) = B`, equal at both values of the
/// Bool carrier (t405 D). The cause: beside them `mul(X, 1) = X`, `mul` hooked `INT.mul`, which
/// neither decider reads (a product is no linear form, and Int is no finite carrier) and which no
/// valuation at 0 and 1 refutes, is still found, alone.
#[test]
fn simplifications_true_of_the_hooks_are_decided() {
    let extra = [
        ADD_SUB_AND.to_owned(),
        simplification(
            "SortInt{}",
            r#"Lbladd{}(VarI:SortInt{}, \dv{SortInt{}}("0"))"#,
            "VarI:SortInt{}",
        ),
        simplification(
            "SortInt{}",
            "Lblsub{}(VarA:SortInt{}, VarI:SortInt{})",
            r#"Lbladd{}(VarA:SortInt{}, Lblsub{}(\dv{SortInt{}}("0"), VarI:SortInt{}))"#,
        ),
        simplification(
            "SortBool{}",
            r#"Lbland{}(VarB:SortBool{}, \dv{SortBool{}}("true"))"#,
            "VarB:SortBool{}",
        ),
        simplification(
            "SortInt{}",
            r#"Lblmul{}(VarX:SortInt{}, \dv{SortInt{}}("1"))"#,
            "VarX:SortInt{}",
        ),
    ]
    .concat();
    let text = hook_condition_open::joined_text_with(&extra);
    let parsed = parse_definition(&text).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, hook_condition_open::MODULE).unwrap();
    let sentences = read_sentences(&parsed, hook_condition_open::MODULE, &loaded);
    assert!(sentences.decided_false.is_empty(), "{sentences:?}");
    let never_paired: Vec<&str> = sentences
        .undecided
        .iter()
        .filter(|found| found.form == UndecidedForm::HookNeverPaired)
        .map(|found| found.sentence.as_str())
        .collect();
    assert_eq!(never_paired.len(), 1, "{sentences:?}");
    assert!(
        never_paired[0].ends_with("at the hooked symbol Lblmul, hooked INT.mul"),
        "{never_paired:?}"
    );
}

/// Simplification equations at a symbol hooked `INT.and` that state a law of the bitwise and
/// (kk:t452-int-bitwise-twos-complement: bit k of the value is the and of the arguments' bits k)
/// are not found: `bitand(I1, bitand(I2, C)) = bitand(bitand(I1, I2), C)`, kore.k's
/// associativity lemma in its orientation, and `bitand(I, I) = I`. The cause:
/// beside them the same associativity at `bitxor`, hooked `INT.xor`, a hook with no row of laws,
/// is still found, alone.
#[test]
fn laws_of_the_bitwise_and_are_decided() {
    let extra = [
        r#"  hooked-symbol Lblbitand{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.and"), functional{}()]
  hooked-symbol Lblbitxor{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.xor"), functional{}()]
"#
        .to_owned(),
        simplification(
            "SortInt{}",
            "Lblbitand{}(VarI1:SortInt{}, Lblbitand{}(VarI2:SortInt{}, VarC:SortInt{}))",
            "Lblbitand{}(Lblbitand{}(VarI1:SortInt{}, VarI2:SortInt{}), VarC:SortInt{})",
        ),
        simplification(
            "SortInt{}",
            "Lblbitand{}(VarI:SortInt{}, VarI:SortInt{})",
            "VarI:SortInt{}",
        ),
        simplification(
            "SortInt{}",
            "Lblbitxor{}(VarI1:SortInt{}, Lblbitxor{}(VarI2:SortInt{}, VarC:SortInt{}))",
            "Lblbitxor{}(Lblbitxor{}(VarI1:SortInt{}, VarI2:SortInt{}), VarC:SortInt{})",
        ),
    ]
    .concat();
    let text = hook_condition_open::joined_text_with(&extra);
    let parsed = parse_definition(&text).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, hook_condition_open::MODULE).unwrap();
    let sentences = read_sentences(&parsed, hook_condition_open::MODULE, &loaded);
    assert!(sentences.decided_false.is_empty(), "{sentences:?}");
    let never_paired: Vec<&str> = sentences
        .undecided
        .iter()
        .filter(|found| found.form == UndecidedForm::HookNeverPaired)
        .map(|found| found.sentence.as_str())
        .collect();
    assert_eq!(never_paired.len(), 1, "{sentences:?}");
    assert!(
        never_paired[0].ends_with("at the hooked symbol Lblbitxor, hooked INT.xor"),
        "{never_paired:?}"
    );
}

/// `emod`, `tmod`, `shl` and `shr`, hooked `INT.emod`, `INT.tmod`, `INT.shl` and `INT.shr`, each
/// partial, and `and` hooked `BOOL.and`, for the value laws below.
const VALUE_LAW_HOOKS: &str = r#"  hooked-symbol Lblemod{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.emod")]
  hooked-symbol Lbltmod{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.tmod")]
  hooked-symbol Lblshl{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.shl")]
  hooked-symbol Lblshr{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.shr")]
  hooked-symbol Lbland{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), total{}(), hook{}("BOOL.and"), functional{}()]
"#;

/// The simplification equation `left = right` at `SortInt{}` requiring `condition` true.
fn conditional_simplification(condition: &str, left: &str, right: &str) -> String {
    format!(
        "  axiom{{R}} \\implies{{R}} (\\equals{{SortBool{{}}, R}} ({condition}, \\dv{{SortBool{{}}}}(\"true\")), \\equals{{SortInt{{}}, R}} ({left}, \\and{{SortInt{{}}}} ({right}, \\top{{SortInt{{}}}}()))) [simplification{{}}()]\n"
    )
}

/// The hook-never-paired and decided-false sentences of the HOOKOPEN text with `extra` added.
fn value_law_found(extra: &str) -> (Vec<String>, Vec<String>) {
    let text = hook_condition_open::joined_text_with(&[VALUE_LAW_HOOKS, extra].concat());
    let parsed = parse_definition(&text).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, hook_condition_open::MODULE).unwrap();
    let sentences = read_sentences(&parsed, hook_condition_open::MODULE, &loaded);
    let never_paired = sentences
        .undecided
        .iter()
        .filter(|found| found.form == UndecidedForm::HookNeverPaired)
        .map(|found| found.sentence.clone())
        .collect();
    let decided_false = sentences
        .decided_false
        .iter()
        .map(ToString::to_string)
        .collect();
    (never_paired, decided_false)
}

/// kore.k's conditional value lemmas at the integer hooks are decided true by the hooks' value
/// laws under their premises (kk:t31-int-division: `X modInt N` and `X %Int N` are `X` at
/// `0 <= X < N`; kk:t200-int-shift-log2: `X <<Int 0` and `X >>Int 0` are `X`, and `0 <<Int Y` and
/// `0 >>Int Y` are `0` at `Y >= 0`), each premise shown from the equation's `requires` by the
/// integer readers: none is found. The causes: the same `emod` and `shl` lemmas whose `requires`
/// does not imply the premise (`X <=Int N` in place of `X <Int N`, which admits `X = N`, where
/// `X modInt N` is 0; `-1 <=Int Y`, which admits `Y = -1`, where `0 <<Int Y` has no value) are
/// still found, and nothing else is, and nothing is decided false.
#[test]
fn conditional_value_laws_of_the_integer_hooks_are_decided() {
    let x = "VarX:SortInt{}";
    let n = "VarN:SortInt{}";
    let y = "VarY:SortInt{}";
    let zero = r#"\dv{SortInt{}}("0")"#;
    let below =
        |upper: &str| format!("Lbland{{}}(Lblle{{}}({zero}, {x}), Lbl{upper}{{}}({x}, {n}))");
    let at_least = |bound: &str| format!(r#"Lblle{{}}(\dv{{SortInt{{}}}}("{bound}"), {y})"#);
    let apply = |symbol: &str, left: &str, right: &str| format!("{symbol}{{}}({left}, {right})");
    let extra = [
        conditional_simplification(&below("lt"), &apply("Lblemod", x, n), x),
        conditional_simplification(&below("lt"), &apply("Lbltmod", x, n), x),
        simplification("SortInt{}", &apply("Lblshl", x, zero), x),
        simplification("SortInt{}", &apply("Lblshr", x, zero), x),
        conditional_simplification(&at_least("0"), &apply("Lblshl", zero, y), zero),
        conditional_simplification(&at_least("0"), &apply("Lblshr", zero, y), zero),
        conditional_simplification(&below("le"), &apply("Lblemod", x, n), x),
        conditional_simplification(&at_least("-1"), &apply("Lblshl", zero, y), zero),
    ]
    .concat();
    let (never_paired, decided_false) = value_law_found(&extra);
    assert!(decided_false.is_empty(), "{decided_false:?}");
    assert_eq!(never_paired.len(), 2, "{never_paired:?}");
    assert!(
        never_paired[0].ends_with("at the hooked symbol Lblemod, hooked INT.emod"),
        "{never_paired:?}"
    );
    assert!(
        never_paired[1].ends_with("at the hooked symbol Lblshl, hooked INT.shl"),
        "{never_paired:?}"
    );
}

/// The unconditional count-0 law's form at another count is no law: `shl(X, 1) = X` is false at
/// `X = 1`, where `1 <<Int 1` is 2 (kk:t200-int-shift-log2), so the text has no model
/// (kk:t340-hook-eq-values). The contrast, `shl(X, 0) = X`, differs only in the count and is
/// decided true (`conditional_value_laws_of_the_integer_hooks_are_decided`).
#[test]
fn a_shift_by_a_nonzero_count_said_to_be_its_operand_has_no_model() {
    let extra = simplification(
        "SortInt{}",
        r#"Lblshl{}(VarX:SortInt{}, \dv{SortInt{}}("1"))"#,
        "VarX:SortInt{}",
    );
    let (_, decided_false) = value_law_found(&extra);
    assert_eq!(decided_false.len(), 1, "{decided_false:?}");
    assert!(decided_false[0].contains("Lblshl"), "{decided_false:?}");
}

/// A text with K's sequence (`kseq`, `dotk`), the injection, `eqk` hooked `KEQUAL.eq` and the
/// equalities of three domains, `Int < KItem` and `Bool < KItem` written as subsort axioms, and
/// `String < KItem` written where `string_subsort`, with the sentences `extra` added.
fn keq_text(string_subsort: bool, extra: &str) -> String {
    let string_subsort = if string_subsort {
        r"  axiom{R} \exists{R} (Val:SortKItem{}, \equals{SortKItem{}, R} (Val:SortKItem{}, inj{SortString{}, SortKItem{}} (From:SortString{}))) [subsort{SortString{}, SortKItem{}}()]
"
    } else {
        ""
    };
    format!(
        r#"[]
module KEQTWINS
  sort SortK{{}} []
  sort SortKItem{{}} []
  hooked-sort SortInt{{}} [hook{{}}("INT.Int")]
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool")]
  hooked-sort SortString{{}} [hook{{}}("STRING.String")]
  symbol kseq{{}}(SortKItem{{}}, SortK{{}}) : SortK{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol dotk{{}}() : SortK{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortKItem{{}}, \equals{{SortKItem{{}}, R}} (Val:SortKItem{{}}, inj{{SortInt{{}}, SortKItem{{}}}} (From:SortInt{{}}))) [subsort{{SortInt{{}}, SortKItem{{}}}}()]
  axiom{{R}} \exists{{R}} (Val:SortKItem{{}}, \equals{{SortKItem{{}}, R}} (Val:SortKItem{{}}, inj{{SortBool{{}}, SortKItem{{}}}} (From:SortBool{{}}))) [subsort{{SortBool{{}}, SortKItem{{}}}}()]
{string_subsort}  hooked-symbol Lbleqk{{}}(SortK{{}}, SortK{{}}) : SortBool{{}} [function{{}}(), total{{}}(), functional{{}}(), hook{{}}("KEQUAL.eq")]
  hooked-symbol Lbleqint{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}} [function{{}}(), total{{}}(), functional{{}}(), hook{{}}("INT.eq")]
  hooked-symbol Lblneint{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}} [function{{}}(), total{{}}(), functional{{}}(), hook{{}}("INT.ne")]
  hooked-symbol Lbleqbool{{}}(SortBool{{}}, SortBool{{}}) : SortBool{{}} [function{{}}(), total{{}}(), functional{{}}(), hook{{}}("BOOL.eq")]
  hooked-symbol Lbleqstring{{}}(SortString{{}}, SortString{{}}) : SortBool{{}} [function{{}}(), total{{}}(), functional{{}}(), hook{{}}("STRING.eq")]
{extra}endmodule []
"#
    )
}

/// `lf` hooked `IO.log` at `(String, String) : K`, `tr` and `tk` hooked `IO.traceTerm` at
/// `(KItem) : K` and `(K) : K`, `ls` hooked `IO.logString` at `(String) : K`, and `mul` hooked
/// `INT.mul`, for the value laws at every argument below.
const VALUE_AT_EVERY_ARGUMENT_HOOKS: &str = r#"  hooked-symbol Lbllf{}(SortString{}, SortString{}) : SortK{} [function{}(), total{}(), hook{}("IO.log")]
  hooked-symbol Lbltr{}(SortKItem{}) : SortK{} [function{}(), total{}(), hook{}("IO.traceTerm")]
  hooked-symbol Lbltk{}(SortK{}) : SortK{} [function{}(), total{}(), hook{}("IO.traceTerm")]
  hooked-symbol Lblls{}(SortString{}) : SortK{} [function{}(), total{}(), hook{}("IO.logString")]
  hooked-symbol Lblmul{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), functional{}(), hook{}("INT.mul")]
"#;

/// `#logToFile(N, V) = .K`, `#trace(I) = .K` and `#traceK(K) = .K` at symbolic arguments are
/// decided true by the value kk:t740-io-logtofile-trace-unit states of `IO.log` and
/// `IO.traceTerm`, `.K` at every argument: none is found. The cause: the same sentence at `ls`,
/// hooked `IO.logString`, whose value no settled entry states (kk:t524-io-log-string), is still
/// found, and it alone is.
#[test]
fn the_io_log_and_trace_hooks_are_dot_k_at_every_argument() {
    let unit = |left: &str| simplification("SortK{}", left, "dotk{}()");
    let extra = [
        VALUE_AT_EVERY_ARGUMENT_HOOKS.to_owned(),
        unit("Lbllf{}(VarN:SortString{}, VarV:SortString{})"),
        unit("Lbltr{}(VarI:SortKItem{})"),
        unit("Lbltk{}(VarK:SortK{})"),
        unit("Lblls{}(VarS:SortString{})"),
    ]
    .concat();
    let (never_paired, decided_false) = keq_found(&keq_text(true, &extra));
    assert!(decided_false.is_empty(), "{decided_false:?}");
    assert_eq!(never_paired.len(), 1, "{never_paired:?}");
    assert!(
        never_paired[0].ends_with("at the hooked symbol Lblls, hooked IO.logString"),
        "{never_paired:?}"
    );
}

/// `2 *Int K ==Int K' *Int 2 = K ==Int K'` is decided true by the cancellation law of the product
/// of integers by a factor other than 0 (kk:t237-hook-eq-owed (3): `*Int` is the product; the
/// integers form an integral domain): it is not found. The cause: the same sentence with a
/// variable factor `C`, which may be 0, where `0 *Int K ==Int 0 *Int K'` is true at every `K` and
/// `K'`, is no case of the law. Under a requires that admits `C = 0` (`C ==Int C`) it is still
/// found, and it alone is; with no requires it is decided false (kk:t340-hook-eq-values: at
/// `C = 0`, `K = 1`, `K' = 0` the left side is true and the right false), and it alone is.
#[test]
fn a_product_by_a_nonzero_literal_cancels_under_int_equality() {
    let left = |factor: &str| {
        format!(
            "Lbleqint{{}}(Lblmul{{}}({factor}, VarK:SortInt{{}}), Lblmul{{}}(VarL:SortInt{{}}, {factor}))"
        )
    };
    let right = "Lbleqint{}(VarK:SortInt{}, VarL:SortInt{})";
    let admitting_zero = format!(
        "  axiom{{R}} \\implies{{R}} (\\equals{{SortBool{{}}, R}} (Lbleqint{{}}(VarC:SortInt{{}}, VarC:SortInt{{}}), \\dv{{SortBool{{}}}}(\"true\")), \\equals{{SortBool{{}}, R}} ({}, \\and{{SortBool{{}}}} ({right}, \\top{{SortBool{{}}}}()))) [simplification{{}}()]\n",
        left("VarC:SortInt{}")
    );
    let found = |sentences: &[String]| {
        keq_found(&keq_text(
            true,
            &[VALUE_AT_EVERY_ARGUMENT_HOOKS.to_owned(), sentences.concat()].concat(),
        ))
    };
    let literal = simplification("SortBool{}", &left(r#"\dv{SortInt{}}("2")"#), right);
    let (never_paired, decided_false) = found(&[literal.clone(), admitting_zero]);
    assert!(decided_false.is_empty(), "{decided_false:?}");
    assert_eq!(never_paired.len(), 1, "{never_paired:?}");
    assert!(
        never_paired[0].ends_with("at the hooked symbol Lbleqint, hooked INT.eq"),
        "{never_paired:?}"
    );
    let unconditional = simplification("SortBool{}", &left("VarC:SortInt{}"), right);
    let (never_paired, decided_false) = found(&[literal, unconditional]);
    assert!(never_paired.is_empty(), "{never_paired:?}");
    assert_eq!(decided_false.len(), 1, "{decided_false:?}");
    assert!(decided_false[0].contains("Lbleqint"), "{decided_false:?}");
}

/// `kseq(inj{S, KItem}(X), dotk) ==K kseq(inj{S, KItem}(Y), dotk) = X ==S Y`, kore.k's lemma at
/// `S` one of `Int`, `String` and `Bool`, with `==S` the hooked symbol `equality`.
fn keq_twin(sort: &str, equality: &str) -> String {
    keq_twin_through(sort, equality, &format!("inj{{{sort}, SortKItem{{}}}}"))
}

/// [`keq_twin`] with the item `item(X)` in place of the injection's.
fn keq_twin_through(sort: &str, equality: &str, item: &str) -> String {
    let wrap = |variable: &str| format!("kseq{{}}({item}({variable}:{sort}), dotk{{}}())");
    simplification(
        "SortBool{}",
        &format!("Lbleqk{{}}({}, {})", wrap("VarX"), wrap("VarY")),
        &format!("{equality}{{}}(VarX:{sort}, VarY:{sort})"),
    )
}

/// The hook-never-paired sentences of `text`, module `KEQTWINS`, and its sentences decided false.
fn keq_found(text: &str) -> (Vec<String>, Vec<String>) {
    let parsed = parse_definition(text).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, "KEQTWINS").unwrap();
    let sentences = read_sentences(&parsed, "KEQTWINS", &loaded);
    let never_paired = sentences
        .undecided
        .iter()
        .filter(|found| found.form == UndecidedForm::HookNeverPaired)
        .map(|found| found.sentence.clone())
        .collect();
    let decided_false = sentences
        .decided_false
        .iter()
        .map(|found| format!("{found:?}"))
        .collect();
    (never_paired, decided_false)
}

/// kore.k's three `==K` lemmas, at Int, String and Bool, are decided true on one basis: `==K` is
/// the equality of K's elements (kk:t32-keq-ite), `kseq` is injective (kk:t104-kseq-attributes
/// [ruling.kore], under every reading of kk:t396-ctor-attribute-alone where no sentence of the
/// theory equates two `kseq` terms) and so is each injection along the written subsort relation
/// (kk:t399-inj-coherence-convention [ruling] (3), settled), so the left side is true exactly
/// where `X` and `Y` are one element, as the hooked equality is. None is found and none is
/// false. The causes are the contrasts below.
#[test]
fn the_k_equality_lemmas_over_domain_values_are_decided_on_one_basis() {
    let extra = [
        keq_twin("SortInt{}", "Lbleqint"),
        keq_twin("SortString{}", "Lbleqstring"),
        keq_twin("SortBool{}", "Lbleqbool"),
    ]
    .concat();
    let (never_paired, decided_false) = keq_found(&keq_text(true, &extra));
    assert!(never_paired.is_empty(), "{never_paired:?}");
    assert!(decided_false.is_empty(), "{decided_false:?}");
}

/// The contrast of the wrapping's ground: the Int and Bool lemmas with the item built by `wrap`,
/// a symbol that does not carry `constructor{}()`, in place of the injection. No reading of
/// kk:t396-ctor-attribute-alone states anything of such a symbol (its reason (6)), so no basis
/// makes `wrap` one-to-one: both are found, the Bool twin with the Int one (the Bool carrier
/// does not decide it on another basis).
#[test]
fn the_k_equality_lemmas_through_a_symbol_of_no_stated_injectivity_are_found() {
    let extra = [
        "  symbol Lblwrapint{}(SortInt{}) : SortKItem{} []\n  symbol Lblwrapbool{}(SortBool{}) : SortKItem{} []\n".to_owned(),
        keq_twin_through("SortInt{}", "Lbleqint", "Lblwrapint{}"),
        keq_twin_through("SortBool{}", "Lbleqbool", "Lblwrapbool{}"),
    ]
    .concat();
    let (never_paired, _) = keq_found(&keq_text(true, &extra));
    assert_eq!(never_paired.len(), 2, "{never_paired:?}");
    assert!(
        never_paired
            .iter()
            .all(|found| found.ends_with("at the hooked symbol Lbleqk, hooked KEQUAL.eq")),
        "{never_paired:?}"
    );
}

/// The precondition of `kseq`'s injectivity in the decision above: no sentence of the theory that
/// is no claim equates two `kseq` terms (kk:t104-kseq-attributes [ruling.kore], second bullet).
/// The load guarantees it: a text that writes one, as a function equation headed by the
/// constructor or as `X = kseq(..)` under `\forall`, is refused, so no decision is ever made of
/// its sentences.
#[test]
fn a_text_equating_kseq_terms_by_a_sentence_is_refused_at_the_load() {
    use k_rust::k_rust_backend::definition::DefinitionError;
    use k_rust::k_rust_backend::rule::AxiomError;
    let headed = r"  axiom{R} \implies{R} (\top{R}(), \equals{SortK{}, R} (kseq{}(VarX:SortKItem{}, VarY:SortK{}), dotk{}())) []
";
    let parsed = parse_definition(&keq_text(true, headed)).unwrap();
    match BackendDefinition::internalize(&parsed, "KEQTWINS") {
        Err(DefinitionError::Verification(error)) => assert_eq!(
            error.message, "Expected function symbol, but found constructor symbol:",
            "{error:?}"
        ),
        other => panic!("the constructor-headed equation is not refused: {other:?}"),
    }
    let bound = r#"  axiom{R} \forall{R} (VarZ:SortK{}, \equals{SortK{}, R} (VarZ:SortK{}, kseq{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("0")), dotk{}()))) []
"#;
    let parsed = parse_definition(&keq_text(true, bound)).unwrap();
    assert!(
        matches!(
            BackendDefinition::internalize(&parsed, "KEQTWINS"),
            Err(DefinitionError::Axiom(AxiomError::TheorySentence(_)))
        ),
        "the bound equation is not refused"
    );
    // The cause: the same text without either sentence loads.
    let parsed = parse_definition(&keq_text(true, "")).unwrap();
    assert!(BackendDefinition::internalize(&parsed, "KEQTWINS").is_ok());
}

/// The contrast of the injection's scope: the String lemma where the text writes no subsort
/// axiom for `String < KItem`. kk:t399-inj-coherence-convention states the injectivity along the
/// written subsort relation only (its [ruling.kore] (3), (4)), so the lemma is found, alone; the
/// Int lemma beside it, whose pair is written, is decided.
#[test]
fn a_k_equality_lemma_through_an_unwritten_subsort_is_found() {
    let extra = [
        keq_twin("SortInt{}", "Lbleqint"),
        keq_twin("SortString{}", "Lbleqstring"),
    ]
    .concat();
    let (never_paired, _) = keq_found(&keq_text(false, &extra));
    assert_eq!(never_paired.len(), 1, "{never_paired:?}");
}

/// The false contrast: `==K` of the two sequences said equal to `X =/=Int Y` is false at
/// `X = Y`, where the left side is true and the right false, so the text has no model
/// (kk:t340-hook-eq-values): decided false, not found.
#[test]
fn a_k_equality_lemma_false_of_the_hooks_is_decided_false() {
    let (never_paired, decided_false) =
        keq_found(&keq_text(true, &keq_twin("SortInt{}", "Lblneint")));
    assert!(never_paired.is_empty(), "{never_paired:?}");
    assert_eq!(decided_false.len(), 1, "{decided_false:?}");
}

/// A simplification equation at a hooked symbol that the hooks' values show false answers
/// `nomodel` of kk:t340-hook-eq-values, in both modes: `add(I, 1) = I` at `I = 0` (1 against 0),
/// and `and(B, true) = true` at `B = false`. The cause: each differs from a sentence of
/// [`simplifications_true_of_the_hooks_are_decided`] only in the written value, and without the
/// whole-text step the run gives finals.
#[test]
fn a_simplification_false_of_the_hooks_answers_no_model() {
    for (sort, left, right) in [
        (
            "SortInt{}",
            r#"Lbladd{}(VarI:SortInt{}, \dv{SortInt{}}("1"))"#,
            "VarI:SortInt{}",
        ),
        (
            "SortBool{}",
            r#"Lbland{}(VarB:SortBool{}, \dv{SortBool{}}("true"))"#,
            r#"\dv{SortBool{}}("true")"#,
        ),
    ] {
        let extra = [ADD_SUB_AND.to_owned(), simplification(sort, left, right)].concat();
        answers_no_model(
            left,
            &hook_open_inputs(hook_condition_open::joined_text_with(&extra)),
            UndecidedForm::HookNeverPaired,
            &BTreeSet::from(["kk:t340-hook-eq-values".to_owned()]),
        );
    }
}

/// The texts that hold an equation of the existence form not decided
/// ([`UndecidedForm::ExistenceNoValue`] among [`read_sentences`]' undecided), with those equations:
/// every case of the catalogue, and the text `EXISTENCE_EXTRA` names as `PATH:MODULE` where it is
/// set (kore.k's compiled text). Forms only, no run. Written to the file `EXISTENCE_TABLE` names.
/// The existence form's decision is a function of the equation and the text alone: t836's text,
/// which holds one existence equation decided false and one not decided, gives the same
/// sentences when read twice on one load (whatever the first reading left on the thread or the
/// load) and when read on a second load of the same text. Its cause: both halves are found, so
/// the comparison is over a decided-false and an undecided existence equation, not over nothing.
#[test]
fn the_existence_decision_is_the_same_on_every_reading_of_the_text() {
    let (definition, _, module) = case_inputs(
        &kore_root::kore_root()
            .join("texts/t836-written-facts-no-denotation")
            .join("kore-k.toml"),
    );
    let parsed = parse_definition(&definition).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &module).unwrap();
    let first = read_sentences(&parsed, &module, &loaded);
    let existence = |found: UndecidedForm| found == UndecidedForm::ExistenceNoValue;
    assert!(
        first
            .decided_false
            .iter()
            .any(|found| existence(found.form))
            && first.undecided.iter().any(|found| existence(found.form)),
        "t836 holds both halves of the existence form: {first:?}"
    );
    assert_eq!(read_sentences(&parsed, &module, &loaded), first);
    let reloaded = BackendDefinition::internalize(&parsed, &module).unwrap();
    assert_eq!(read_sentences(&parsed, &module, &reloaded), first);
}

/// Three existence equations, each at a `total` head whose existence sentence is written:
/// `ra(X, Y) = X /Int Y requires Y >Int 0` (INT.tdiv's domain row, implied by the `requires`),
/// `rf(X, Y) = fa(X)` with `fa` written `functional{}()` alone, and `ru(X, Y) = fp(X)` with `fp`
/// a partial function no sentence gives a value.
const CENSUS_TEXT: &str = r#"[]
module CENSUS
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-symbol divInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.tdiv"), smt-hook{}("div")]
  hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
  symbol fa{}(SortInt{}) : SortInt{} [functional{}()]
  symbol fp{}(SortInt{}) : SortInt{} [function{}()]
  symbol ra{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}()]
  symbol rf{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}()]
  symbol ru{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}()]
  axiom{R} \exists{R} (Val:SortInt{}, \equals{SortInt{}, R} (Val:SortInt{}, ra{}(X:SortInt{}, Y:SortInt{}))) []
  axiom{R} \exists{R} (Val:SortInt{}, \equals{SortInt{}, R} (Val:SortInt{}, rf{}(X:SortInt{}, Y:SortInt{}))) []
  axiom{R} \exists{R} (Val:SortInt{}, \equals{SortInt{}, R} (Val:SortInt{}, ru{}(X:SortInt{}, Y:SortInt{}))) []
  axiom{R} \implies{R}(
      \and{R}(\equals{SortBool{}, R}(gtInt{}(Y:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")), \and{R}(
          \in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}),
          \and{R}(\in{SortInt{}, R}(Y0:SortInt{}, Y:SortInt{}), \top{R}()))),
      \equals{SortInt{}, R}(
          ra{}(X0:SortInt{}, Y0:SortInt{}),
          \and{SortInt{}}(divInt{}(X:SortInt{}, Y:SortInt{}), \top{SortInt{}}())))
      [UNIQUE'Unds'ID{}("ra-eq")]
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(
          \in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}),
          \and{R}(\in{SortInt{}, R}(Y0:SortInt{}, Y:SortInt{}), \top{R}()))),
      \equals{SortInt{}, R}(
          rf{}(X0:SortInt{}, Y0:SortInt{}),
          \and{SortInt{}}(fa{}(X:SortInt{}), \top{SortInt{}}())))
      [UNIQUE'Unds'ID{}("rf-eq")]
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(
          \in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}),
          \and{R}(\in{SortInt{}, R}(Y0:SortInt{}, Y:SortInt{}), \top{R}()))),
      \equals{SortInt{}, R}(
          ru{}(X0:SortInt{}, Y0:SortInt{}),
          \and{SortInt{}}(fp{}(X:SortInt{}), \top{SortInt{}}())))
      [UNIQUE'Unds'ID{}("ru-eq")]
endmodule []
"#;

/// The existence census counts three ways in a default-mode scope per equation (a8's ruling (2)
/// on CEILCLAIM-5): `ra` decided with no reading (INT.tdiv's row under `Y >Int 0`), `rf` decided
/// resting on kk:t397's `functional-axiom` (its one value at `fa(X)` rests on `functional{}()`
/// alone), named by the reading's id, and `ru` undecided, owing `fp(X)`'s definedness. In a
/// strict-mode scope `rf` is open at t397's point, and with no scope (the whole-text reading)
/// it is withheld, naming the reading: the cause in each case, beside `ra`, which neither mode
/// moves. None of the three is decided false, so the census is over the decisions alone.
#[test]
fn the_existence_census_counts_three_ways_in_a_reading_mode() {
    let parsed = parse_definition(CENSUS_TEXT).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, "CENSUS").unwrap();
    let equations = k_rust::whole_text::existence_equation_rules(&parsed, "CENSUS", &loaded);
    assert_eq!(equations.len(), 3, "the census is over ra, rf and ru");
    let sentences = read_sentences(&parsed, "CENSUS", &loaded);
    assert!(
        sentences
            .decided_false
            .iter()
            .all(|found| found.form != UndecidedForm::ExistenceNoValue),
        "{sentences:?}"
    );
    let point = OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING;
    let functional = point.parameter().reading_id("functional-axiom");
    let default = existence_census(&parsed, "CENSUS", &loaded, ReadingMode::Default);
    assert_eq!(default.decided, ["ra-eq"], "{default:?}");
    assert_eq!(
        default.decided_on,
        [("rf-eq".to_owned(), vec![functional.clone()])],
        "{default:?}"
    );
    assert_eq!(
        default.by_reading(),
        std::collections::BTreeMap::from([(functional.as_str(), vec!["rf-eq"])])
    );
    let [(undecided, cause)] = default.undecided.as_slice() else {
        panic!("one undecided equation: {default:?}");
    };
    assert_eq!(undecided, "ru-eq");
    assert!(matches!(cause, ValueNotShown::Owed(_)), "{cause:?}");
    // Strict: rf stops at t397's point, which the decision's scope records.
    let strict = existence_census(&parsed, "CENSUS", &loaded, ReadingMode::Strict);
    assert_eq!(strict.decided, ["ra-eq"], "{strict:?}");
    assert!(strict.decided_on.is_empty(), "{strict:?}");
    let equation = |name: &str| {
        equations
            .iter()
            .copied()
            .find(|rule| rule.attributes.unique_id == name)
            .unwrap()
    };
    match existence_decision(&loaded, equation("rf-eq"), ReadingMode::Strict).0 {
        ExistenceDecision::Undecided(ValueNotShown::AnsweredOpenPoint(_), opened) => {
            assert_eq!(opened, Some(point.into()));
        }
        other => panic!("rf is open in a strict scope: {other:?}"),
    }
    assert_eq!(
        strict
            .undecided
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>(),
        ["rf-eq", "ru-eq"]
    );
    // No scope: rf withheld, naming the reading.
    assert!(matches!(
        loaded.equation_value_not_shown(equation("rf-eq")),
        Some(ValueNotShown::AnsweredOpenPoint(readings)) if readings.iter().map(reading_id).eq([functional.clone()])
    ));
    assert_eq!(loaded.equation_value_not_shown(equation("ra-eq")), None);
}

/// The heads whose existence equations the text `EXISTENCE_PROBE` names as `PATH:MODULE` (a
/// compiled text, kore.k's) leaves decided false, against `EXISTENCE_PROBE_HEADS`, a
/// comma-separated list of symbol names: each must be decided false, and where
/// `EXISTENCE_PROBE_ONLY` is set no other head may be (an empty list then asserts none is). Prints
/// each witness and the wall time of [`read_sentences`], whose cost the whole-text answer pays on
/// every run.
#[test]
#[ignore = "reads a compiled text named by EXISTENCE_PROBE, run by hand"]
fn the_existence_probe_on_a_compiled_text() {
    let probe = std::env::var("EXISTENCE_PROBE").expect("EXISTENCE_PROBE is PATH:MODULE");
    let (path, module) = probe
        .rsplit_once(':')
        .expect("EXISTENCE_PROBE is PATH:MODULE");
    let parsed = parse_definition(&fs::read_to_string(path).unwrap()).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, module).unwrap();
    let start = std::time::Instant::now();
    let sentences = read_sentences(&parsed, module, &loaded);
    let elapsed = start.elapsed();
    // The decision is a function of the text, stops forgone within the probe included.
    assert_eq!(read_sentences(&parsed, module, &loaded), sentences);
    let mut found = BTreeSet::new();
    for sentence in &sentences.decided_false {
        if sentence.form == UndecidedForm::ExistenceNoValue {
            println!("decided false: {sentence}");
            let (_, head) = sentence.sentence.rsplit_once(" at ").unwrap();
            found.insert(head.to_owned());
        }
    }
    let undecided = sentences
        .undecided
        .iter()
        .filter(|sentence| sentence.form == UndecidedForm::ExistenceNoValue)
        .count();
    println!(
        "read_sentences {elapsed:?}: {} existence heads decided false, {undecided} existence \
         equations undecided",
        found.len()
    );
    let expected: BTreeSet<String> = std::env::var("EXISTENCE_PROBE_HEADS")
        .unwrap_or_default()
        .split(',')
        .filter(|head| !head.is_empty())
        .map(str::to_owned)
        .collect();
    let missing: Vec<&String> = expected.difference(&found).collect();
    assert!(missing.is_empty(), "not decided false: {missing:?}");
    if std::env::var_os("EXISTENCE_PROBE_ONLY").is_some() {
        let extra: Vec<&String> = found.difference(&expected).collect();
        assert!(extra.is_empty(), "decided false beyond the list: {extra:?}");
    }
}

#[test]
#[ignore = "a measurement over the whole catalogue, run by hand"]
fn measure_the_undecided_existence_equations() {
    let root = kore_root::kore_root();
    let mut texts: Vec<(String, String, String)> = Vec::new();
    if let Ok(extra) = std::env::var("EXISTENCE_EXTRA") {
        let (path, module) = extra
            .rsplit_once(':')
            .expect("EXISTENCE_EXTRA is PATH:MODULE");
        texts.push((
            path.to_owned(),
            fs::read_to_string(path).unwrap(),
            module.to_owned(),
        ));
    }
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
    for document in &documents {
        let (definition, _, module) = case_inputs(document);
        let case = document
            .parent()
            .unwrap()
            .strip_prefix(&root)
            .unwrap()
            .display()
            .to_string();
        texts.push((case, definition, module));
    }
    let mut rows = Vec::new();
    // One line per sentence (text, verdict, form, sentence), where `EXISTENCE_IDS` is set: the
    // equations by their ids, so that two runs compare line by line.
    let mut ids = Vec::new();
    // One line per obligation an undecided existence equation leaves (text, sentence, then
    // `cause_lines`), where `EXISTENCE_CAUSES` is set: the histogram's input.
    let mut obligations = Vec::new();
    let mut obligation_texts = Vec::new();
    let mut loaded_count = 0;
    for (name, definition, module) in &texts {
        let Ok(parsed) = parse_definition(definition) else {
            continue;
        };
        let Ok(loaded) = BackendDefinition::internalize(&parsed, module) else {
            continue;
        };
        loaded_count += 1;
        let sentences = read_sentences(&parsed, module, &loaded);
        // The decision is a function of the text: a second reading on the same load, after the
        // first left whatever it leaves on the thread and the load, finds the same sentences.
        assert_eq!(
            read_sentences(&parsed, module, &loaded),
            sentences,
            "{name}: a second reading differs"
        );
        for found in &sentences.decided_false {
            ids.push(format!(
                "{name}\tfalse\t{}\t{}",
                found.form.name(),
                found.sentence
            ));
        }
        for found in &sentences.undecided {
            ids.push(format!(
                "{name}\tundecided\t{}\t{}",
                found.form.name(),
                found.sentence
            ));
        }
        let undecided: Vec<&str> = sentences
            .undecided
            .iter()
            .filter(|found| found.form == UndecidedForm::ExistenceNoValue)
            .map(|found| found.sentence.as_str())
            .collect();
        if !undecided.is_empty() {
            let decided: Vec<String> = sentences
                .decided_false
                .iter()
                .map(ToString::to_string)
                .collect();
            // What each undecided existence equation leaves undischarged, counted by cause.
            let causes = undecided_existence_causes(&parsed, module, &loaded);
            let mut by_cause = std::collections::BTreeMap::<&str, usize>::new();
            for (sentence, cause) in &causes {
                *by_cause.entry(cause.name()).or_default() += 1;
                for line in cause_lines(&loaded, cause) {
                    obligations.push(format!("{name}\t{}\t{line}", sentence.sentence));
                }
                for line in obligation_lines(&loaded, cause) {
                    obligation_texts.push(format!("{name}\t{}\t{line}", sentence.sentence));
                }
            }
            let by_cause: Vec<String> = by_cause
                .iter()
                .map(|(cause, count)| format!("{cause} {count}"))
                .collect();
            rows.push(format!(
                "| {name} | {} | {} | {} |",
                decided.join("; "),
                undecided.join("; "),
                by_cause.join(", ")
            ));
        }
    }
    let count = rows.len();
    rows.insert(
        0,
        "| text | decided false too | undecided existence equations | not shown, by cause |"
            .to_owned(),
    );
    rows.insert(1, "|---|---|---|---|".to_owned());
    rows.push(String::new());
    rows.push(format!(
        "{} texts, {loaded_count} loaded, {count} with an undecided existence equation.",
        texts.len()
    ));
    let path = std::env::var("EXISTENCE_TABLE").expect("EXISTENCE_TABLE names the output file");
    fs::write(path, rows.join("\n") + "\n").unwrap();
    if let Ok(path) = std::env::var("EXISTENCE_IDS") {
        ids.push(String::new());
        fs::write(path, ids.join("\n")).unwrap();
    }
    if let Ok(path) = std::env::var("EXISTENCE_OBLIGATIONS") {
        obligation_texts.push(String::new());
        fs::write(path, obligation_texts.join("\n")).unwrap();
    }
    if let Ok(path) = std::env::var("EXISTENCE_CAUSES") {
        obligations.push(String::new());
        fs::write(path, obligations.join("\n")).unwrap();
    }
}

#[test]
#[ignore = "a diagnostic over one definition, run by hand"]
fn trace_what_existence_decisions_rest_on() {
    // A report of what the existence decision of each equation at the named heads rests on, on
    // the loaded definition: its cause where not shown, the decision walk's applied ids and the
    // theory each one is held in. It decides nothing.
    //
    // TRACE_DEFINITION=PATH:MODULE, TRACE_HEADS=symbol,..., TRACE_AXIOMS=id,... (described too,
    // and marked among the applied ids), TRACE_OUT=file (else stdout only), TRACE_SENTENCES=1 to
    // also list the existence sentences `read_sentences` finds at the heads.
    let list = |name: &str| -> Vec<String> {
        std::env::var(name)
            .unwrap_or_default()
            .split(',')
            .filter(|item| !item.is_empty())
            .map(str::to_owned)
            .collect()
    };
    let definition = std::env::var("TRACE_DEFINITION").expect("TRACE_DEFINITION is PATH:MODULE");
    let (path, module) = definition
        .rsplit_once(':')
        .expect("TRACE_DEFINITION is PATH:MODULE");
    let heads = list("TRACE_HEADS");
    let axioms = list("TRACE_AXIOMS");
    let parsed = parse_definition(&fs::read_to_string(path).unwrap()).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, module).unwrap();
    let mut out = Vec::new();
    for head in &heads {
        let rules: Vec<_> = loaded
            .function_theory()
            .values()
            .flat_map(std::collections::BTreeMap::values)
            .flatten()
            .filter(|rule| term_head(&rule.lhs) == *head)
            .collect();
        out.push(format!("head {head}: {} function equations", rules.len()));
        for rule in rules {
            // With no scope (every reading withheld), and in a default-mode scope of its own,
            // naming the readings the decision rests on there.
            let gives = loaded.equation_gives_a_value(rule);
            let (decision, applied) = existence_decision(&loaded, rule, ReadingMode::Default);
            let (cause, readings) = match decision {
                ExistenceDecision::Decided => (None, Vec::new()),
                ExistenceDecision::DecidedOn(readings) => {
                    (None, readings.iter().map(reading_id).collect())
                }
                ExistenceDecision::Undecided(cause, _) => (Some(cause), Vec::new()),
            };
            out.push(format!(
                "  equation {} priority {} gives_a_value(no scope) {gives} default: not_shown {} \
                 readings [{}] applied {}",
                rule.attributes.unique_id,
                rule.attributes.priority,
                cause.as_ref().map_or("-", ValueNotShown::name),
                readings.join(", "),
                applied.len()
            ));
            if let Some(
                ValueNotShown::UnhookedCeilEquation(id)
                | ValueNotShown::SimplificationClaim(id)
                | ValueNotShown::FunctionEquationEnsures(id)
                | ValueNotShown::UnfoldingLoop(id)
                | ValueNotShown::UnclassifiedAxiom(id),
            ) = &cause
            {
                out.push(format!("    cause names {id}"));
            }
            // A hooked ceil claim the decision applied: it rests on the row that decides the
            // claim at each instance the walk applied it at, never on the claim itself.
            let instances = if cause.is_none() {
                claim_instances_named(&loaded, rule)
            } else {
                Vec::new()
            };
            for id in &applied {
                // A simplification claim an existing decider proves valid rests on its entries.
                let proved = loaded
                    .simplification_proved(id)
                    .map_or_else(String::new, |entries| format!(" proved by {entries}"));
                out.push(format!(
                    "    applied {id} theory [{}]{}{proved}",
                    held_in(&loaded, id).join(", "),
                    if axioms.contains(id) {
                        " TRACE_AXIOM"
                    } else {
                        ""
                    }
                ));
                for (_, instance) in instances.iter().filter(|(claim, _)| claim == id) {
                    out.push(format!("      instance {instance}"));
                }
            }
        }
    }
    let described = axioms.iter().cloned().chain(
        [
            "d74a5051d6c5db6f1cd82d246016e530a2c889e65ad1871d4ef3c794a0ebbfdb",
            "4f1df0fcbe5672da3e37bad79f0a8a2e8ac5474f49364d679a98e61b384a27ab",
        ]
        .map(str::to_owned),
    );
    for id in described {
        let theories = held_in(&loaded, &id);
        out.push(format!(
            "axiom {id}: {}",
            if theories.is_empty() {
                "absent from every theory".to_owned()
            } else {
                format!(
                    "theory [{}], proved by {}",
                    theories.join(", "),
                    loaded.simplification_proved(&id).unwrap_or("nothing")
                )
            }
        ));
        // The written axioms by this id, by declaring module, whether or not a theory holds them.
        let wanted = id.as_str();
        let written: Vec<&str> = parsed
            .modules
            .iter()
            .flat_map(|module| {
                module
                    .sentences
                    .iter()
                    .filter_map(move |sentence| match sentence {
                        Sentence::Axiom { attributes, .. }
                            if attribute_string(attributes, "UNIQUE'Unds'ID") == Some(wanted) =>
                        {
                            Some(module.name.as_str())
                        }
                        _ => None,
                    })
            })
            .collect();
        out.push(format!("    written in [{}]", written.join(", ")));
        // Each written sentence by this id, every attribute with it, as k-rust's printer gives it.
        for (_, sentence) in written_axioms(&parsed, &id) {
            out.push(format!(
                "    sentence {}",
                Printer::compact().print_sentence(sentence)
            ));
        }
        for (head, origin) in axiom_heads_and_origins(&loaded, &id) {
            out.push(format!(
                "    head {head} source {} location {}",
                origin.source.as_deref().unwrap_or("-"),
                origin.location.as_deref().unwrap_or("-")
            ));
        }
    }
    if std::env::var_os("TRACE_SENTENCES").is_some() {
        let sentences = read_sentences(&parsed, module, &loaded);
        for (verdict, form, sentence) in sentences
            .decided_false
            .iter()
            .map(|found| ("false", found.form, found.sentence.as_str()))
            .chain(
                sentences
                    .undecided
                    .iter()
                    .map(|found| ("undecided", found.form, found.sentence.as_str())),
            )
        {
            if form == UndecidedForm::ExistenceNoValue
                && heads
                    .iter()
                    .any(|head| sentence.ends_with(&format!(" at {head}")))
            {
                out.push(format!("sentence {verdict}: {sentence}"));
            }
        }
    }
    out.push(String::new());
    let text = out.join("\n");
    print!("{text}");
    if let Ok(path) = std::env::var("TRACE_OUT") {
        fs::write(path, text).unwrap();
    }
}

#[test]
#[ignore = "a diagnostic over one definition, run by hand"]
fn count_hooked_ceil_equations_existence_decisions_rest_on() {
    // A count, over the existence equations whose decision gives a value on the loaded
    // definition, of those whose decision walk applied a ceil equation at an application of a
    // hooked symbol (which `applied_beyond_axioms` passes), told apart by whether that ceil
    // equation carries the `simplification` attribute (a claim, kk:t217) or not (an axiom). Each
    // decision runs in a default-mode scope of its own (`existence_decision`), and is counted
    // three ways: decided with no reading, decided resting on named readings, undecided; beside
    // the count with no scope, which withholds every reading. It decides nothing.
    //
    // CEILCLAIM_DEFINITION=PATH:MODULE, CEILCLAIM_OUT=directory. Writes there readings.tsv (each
    // reading a decided equation rests on, by id, with the equation and its head), rows.tsv (decided
    // equation, its head, the claim's id, head, hook), plain-rows.tsv (the same for the ceil
    // equations without the attribute), claims.tsv and plain.tsv (each distinct ceil equation:
    // id, head, hook, source, location, the hook's row of HOST_HOOK_DOMAINS and whether the
    // symbol is declared at the row's signature), ceil-equations.txt (each distinct one's written
    // sentence, every attribute with it, and its loaded sides) and summary.txt.
    use k_rust::k_rust_backend::builtin::{HOST_HOOK_DOMAINS, HookDomain, host_hook_row};
    use k_rust::k_rust_backend::externalize;
    use k_rust::k_rust_backend::rule::RuleRhs;
    use k_rust::k_rust_backend::term::TermKind;
    use std::collections::BTreeMap;
    let definition =
        std::env::var("CEILCLAIM_DEFINITION").expect("CEILCLAIM_DEFINITION is PATH:MODULE");
    let (path, module) = definition
        .rsplit_once(':')
        .expect("CEILCLAIM_DEFINITION is PATH:MODULE");
    let out = PathBuf::from(std::env::var("CEILCLAIM_OUT").expect("CEILCLAIM_OUT is a directory"));
    fs::create_dir_all(&out).unwrap();
    let parsed = parse_definition(&fs::read_to_string(path).unwrap()).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, module).unwrap();
    let ceil_rules = |id: &str| {
        loaded
            .ceil_theory()
            .values()
            .flat_map(BTreeMap::values)
            .flatten()
            .filter(|rule| rule.attributes.unique_id == id)
            .cloned()
            .collect::<Vec<_>>()
    };
    let print = |term: &k_rust::k_rust_backend::term::Term| {
        Printer::compact().print_pattern(&externalize::term(term))
    };
    let equations = k_rust::whole_text::existence_equation_rules(&parsed, module, &loaded);
    let mut decided = 0_usize;
    // The decisions in a default-mode scope of their own, three ways (a8's ruling (2) on
    // CEILCLAIM-5): with no reading, resting on readings, undecided; and with no scope, which
    // withholds every reading, for the baseline.
    let mut decided_no_reading = 0_usize;
    let mut decided_on_readings = 0_usize;
    let mut decided_no_scope = 0_usize;
    let mut on_readings = vec!["reading\tequation\thead".to_owned()];
    let mut by_reading = BTreeMap::<String, usize>::new();
    let mut decided_on = [0_usize; 2]; // [plain, simplification]
    let mut rows = [Vec::new(), Vec::new()];
    // Each distinct hooked ceil equation applied by a decision, by whether it is a claim.
    let mut distinct: [BTreeMap<
        String,
        Vec<std::sync::Arc<k_rust::k_rust_backend::rule::RewriteRule>>,
    >; 2] = [BTreeMap::new(), BTreeMap::new()];
    // The decisions withheld as a claim: equation, head, the claim's id (no row decides it at
    // the decision's instances, or it is no ceil claim at a hooked symbol).
    let mut withheld = vec!["equation\thead\tclaim_id".to_owned()];
    for rule in &equations {
        decided_no_scope += usize::from(loaded.equation_gives_a_value(rule));
        let (decision, applied) = existence_decision(&loaded, rule, ReadingMode::Default);
        let cause = match decision {
            ExistenceDecision::Decided => {
                decided_no_reading += 1;
                None
            }
            ExistenceDecision::DecidedOn(readings) => {
                decided_on_readings += 1;
                for reading in &readings {
                    let id = reading_id(reading);
                    on_readings.push(format!(
                        "{id}\t{}\t{}",
                        rule.attributes.unique_id,
                        term_head(&rule.lhs)
                    ));
                    *by_reading.entry(id).or_default() += 1;
                }
                None
            }
            ExistenceDecision::Undecided(cause, _) => Some(cause),
        };
        if let Some(ValueNotShown::SimplificationClaim(id)) = &cause {
            withheld.push(format!(
                "{}\t{}\t{id}",
                rule.attributes.unique_id,
                term_head(&rule.lhs),
            ));
        }
        if cause.is_some() {
            continue;
        }
        decided += 1;
        // What a decision through a claim rests on: the row deciding it at each instance.
        let instances = claim_instances_named(&loaded, rule);
        let mut on = [false; 2];
        for id in &applied {
            let ceil = ceil_rules(id);
            let hooked: Vec<_> = ceil
                .iter()
                .filter_map(|ceil| match ceil.lhs.kind() {
                    TermKind::Application { symbol, .. } => symbol
                        .attributes
                        .hook
                        .as_deref()
                        .map(|hook| (ceil, symbol.name.to_string(), hook.to_owned())),
                    _ => None,
                })
                .collect();
            for (ceil, head, hook) in hooked {
                let claim = usize::from(ceil.attributes.simplification);
                on[claim] = true;
                // What the decision rests on: for a claim, the row deciding it at each instance
                // the walk applied it at, one line each; for an axiom, the axiom.
                let rests: Vec<String> = if claim == 1 {
                    instances
                        .iter()
                        .filter(|(claim, _)| claim == id)
                        .map(|(_, instance)| instance.clone())
                        .collect()
                } else {
                    vec!["the ceil axiom".to_owned()]
                };
                for rests in rests {
                    rows[claim].push(format!(
                        "{}\t{}\t{id}\t{head}\t{hook}\t{rests}",
                        rule.attributes.unique_id,
                        term_head(&rule.lhs),
                    ));
                }
                distinct[claim]
                    .entry(id.clone())
                    .or_default()
                    .push(ceil.clone());
            }
        }
        for (count, on) in decided_on.iter_mut().zip(on) {
            *count += usize::from(on);
        }
    }
    let mut described = Vec::new();
    for (claim, file) in [(1, "claims.tsv"), (0, "plain.tsv")] {
        let mut lines = vec![
            "id\thead\thook\tsimplification\tsource\tlocation\thost_hook_domains_row\tentry\tat_row_signature"
                .to_owned(),
        ];
        for (id, ceils) in &distinct[claim] {
            let ceil = &ceils[0];
            let TermKind::Application { symbol, .. } = ceil.lhs.kind() else {
                unreachable!("a hooked ceil equation's left side is an application")
            };
            let hook = symbol.attributes.hook.as_deref().unwrap_or("-");
            let row = HOST_HOOK_DOMAINS.iter().find(|row| row.hook == hook);
            let domain = row.map_or_else(
                || "-".to_owned(),
                |row| match row.domain {
                    HookDomain::Every => "Every (total)".to_owned(),
                    HookDomain::Exactly(atoms) => format!("Exactly {atoms:?}"),
                    HookDomain::Includes(atoms) => format!("Includes {atoms:?}"),
                },
            );
            for origin in &ceil.attributes.origins {
                lines.push(format!(
                    "{id}\t{}\t{hook}\t{}\t{}\t{}\t{domain}\t{}\t{}",
                    symbol.name,
                    ceil.attributes.simplification,
                    origin.source.as_deref().unwrap_or("-"),
                    origin.location.as_deref().unwrap_or("-"),
                    row.map_or("-", |row| row.entry),
                    host_hook_row(&loaded, symbol).is_some()
                ));
            }
            described.push(format!(
                "ceil equation {id} ({}) at {} hook {hook}: simplification {}, {} application(s) in decisions",
                if claim == 1 { "claim" } else { "plain" },
                symbol.name,
                ceil.attributes.simplification,
                ceils.len()
            ));
            described.push(format!("  loaded lhs {}", print(&ceil.lhs)));
            if let RuleRhs::Term(rhs) = &ceil.rhs {
                described.push(format!("  loaded rhs {}", print(rhs)));
            }
            for (module, sentence) in written_axioms(&parsed, id) {
                described.push(format!(
                    "  written in {module}: {}",
                    Printer::compact().print_sentence(sentence)
                ));
            }
        }
        lines.push(String::new());
        fs::write(out.join(file), lines.join("\n")).unwrap();
    }
    for (claim, file) in [(1, "rows.tsv"), (0, "plain-rows.tsv")] {
        let mut lines = vec!["equation\thead\tceil_id\tceil_head\tceil_hook\trests_on".to_owned()];
        lines.extend(rows[claim].iter().cloned());
        lines.push(String::new());
        fs::write(out.join(file), lines.join("\n")).unwrap();
    }
    let withheld_count = withheld.len() - 1;
    withheld.push(String::new());
    fs::write(out.join("simplification-claims.tsv"), withheld.join("\n")).unwrap();
    described.push(String::new());
    fs::write(out.join("ceil-equations.txt"), described.join("\n")).unwrap();
    on_readings.push(String::new());
    fs::write(out.join("readings.tsv"), on_readings.join("\n")).unwrap();
    let readings: Vec<String> = by_reading
        .iter()
        .map(|(id, count)| format!("  {id}: {count} equation(s)\n"))
        .collect();
    let summary = format!(
        "existence equations {}\n\
         default-mode scope: decided with no reading {decided_no_reading}, decided resting on \
         named readings {decided_on_readings}, undecided {}\n{}\
         no scope (withholding every reading): decided {decided_no_scope}, undecided {}\n\
         decided (gives a value, default-mode scope) {decided}\n\
         decided resting on a hooked ceil equation carrying simplification {}\n\
         decided resting on a hooked ceil equation without simplification {}\n\
         applications: simplification (one per instance) {}, plain {}\n\
         distinct hooked ceil equations: simplification {}, plain {}\n\
         undecided {}, of which withheld as a simplification claim {withheld_count}\n",
        equations.len(),
        equations.len() - decided,
        readings.concat(),
        equations.len() - decided_no_scope,
        decided_on[1],
        decided_on[0],
        rows[1].len(),
        rows[0].len(),
        distinct[1].len(),
        distinct[0].len(),
        equations.len() - decided
    );
    print!("{summary}");
    fs::write(out.join("summary.txt"), summary).unwrap();
}

/// The written axiom sentences of `parsed` by the id `id`, each with its declaring module.
fn written_axioms<'d>(parsed: &'d Definition, id: &str) -> Vec<(&'d str, &'d Sentence)> {
    parsed
        .modules
        .iter()
        .flat_map(|module| {
            module
                .sentences
                .iter()
                .filter_map(move |sentence| match sentence {
                    Sentence::Axiom { attributes, .. }
                        if attribute_string(attributes, "UNIQUE'Unds'ID") == Some(id) =>
                    {
                        Some((module.name.as_str(), sentence))
                    }
                    _ => None,
                })
        })
        .collect()
}

/// The instances at which the decision of the existence equation `rule` applied a ceil claim at
/// a hooked symbol, each with the row of `HOST_HOOK_DOMAINS` that decides it there
/// (`BackendDefinition::equation_claim_instances`): a decision through a claim rests on that row
/// at these instances, never on the claim as written. Each is `id {var := term, ...} rests on
/// row HOOK (entry)`, or `rests on no row`; the terms are printed by k-rust's printer.
fn claim_instances_named(
    loaded: &BackendDefinition,
    rule: &k_rust::k_rust_backend::rule::RewriteRule,
) -> Vec<(String, String)> {
    use k_rust::k_rust_backend::externalize;
    loaded
        .equation_claim_instances(rule)
        .into_iter()
        .map(|(instance, row)| {
            let bindings: Vec<String> = instance
                .bindings
                .iter()
                .map(|(variable, value)| {
                    format!(
                        "{} := {}",
                        variable.name,
                        Printer::compact().print_pattern(&externalize::term(value))
                    )
                })
                .collect();
            let row = row.map_or_else(
                || "rests on no row".to_owned(),
                |row| format!("rests on row {} ({})", row.hook, row.entry),
            );
            (
                instance.id.clone(),
                format!("{} {{{}}} {row}", instance.id, bindings.join(", ")),
            )
        })
        .collect()
}

/// The theories of `loaded` that hold an equation by the id `id`, named as
/// `applied_beyond_axioms` tells them apart: a ceil equation at a hooked or an unhooked symbol,
/// a function equation with or without an `ensures`, a simplification of terms or of predicates.
fn held_in(loaded: &BackendDefinition, id: &str) -> Vec<String> {
    use k_rust::k_rust_backend::rule::Predicate;
    use k_rust::k_rust_backend::term::TermKind;
    let in_theory = |theory: &k_rust::k_rust_backend::rule::Theory| {
        theory
            .values()
            .flat_map(std::collections::BTreeMap::values)
            .flatten()
            .filter(|rule| rule.attributes.unique_id == id)
            .cloned()
            .collect::<Vec<_>>()
    };
    let mut held = Vec::new();
    for rule in in_theory(loaded.ceil_theory()) {
        let hooked = matches!(
            rule.lhs.kind(),
            TermKind::Application { symbol, .. } if symbol.attributes.hook.is_some()
        );
        held.push(
            if hooked {
                "hooked ceil"
            } else {
                "unhooked ceil"
            }
            .to_owned(),
        );
    }
    for rule in in_theory(loaded.function_theory()) {
        let ensures = rule
            .ensures
            .iter()
            .any(|ensured| *ensured != Predicate::True);
        held.push(
            if ensures {
                "function eq with ensures"
            } else {
                "function eq"
            }
            .to_owned(),
        );
    }
    for _ in in_theory(loaded.simplification_theory()) {
        held.push("simplification".to_owned());
    }
    for _ in loaded
        .predicate_simplification_theory()
        .values()
        .flatten()
        .filter(|rule| rule.attributes.unique_id == id)
    {
        held.push("predicate simplification".to_owned());
    }
    held
}

/// Each equation of `loaded`'s theories by the id `id`: its left side's head and each axiom
/// sentence it was internalized from.
fn axiom_heads_and_origins(
    loaded: &BackendDefinition,
    id: &str,
) -> Vec<(String, k_rust::k_rust_backend::rule::RuleOrigin)> {
    let mut found = Vec::new();
    for theory in [
        loaded.ceil_theory(),
        loaded.function_theory(),
        loaded.simplification_theory(),
    ] {
        for rule in theory
            .values()
            .flat_map(std::collections::BTreeMap::values)
            .flatten()
            .filter(|rule| rule.attributes.unique_id == id)
        {
            for origin in &rule.attributes.origins {
                found.push((term_head(&rule.lhs), origin.clone()));
            }
        }
    }
    for rule in loaded
        .predicate_simplification_theory()
        .values()
        .flatten()
        .filter(|rule| rule.attributes.unique_id == id)
    {
        for origin in &rule.attributes.origins {
            found.push(("predicate".to_owned(), origin.clone()));
        }
    }
    found
}

/// The lines `EXISTENCE_OBLIGATIONS` writes of one cause: one per obligation left, as
/// [`cause_lines`] writes it followed by its outermost shape ([`obligation_shape`]) and the
/// obligation itself, printed as a KORE pattern by
/// k-rust's printer (at the sort `SortKItem{}`, a predicate holding at every sort alike). Kept
/// apart from `EXISTENCE_CAUSES`, whose rows are counted by `sort | uniq`.
fn obligation_lines(loaded: &BackendDefinition, cause: &ValueNotShown) -> Vec<String> {
    let ValueNotShown::Owed(owed) = cause else {
        return Vec::new();
    };
    let sort = k_rust::k_rust_backend::term::Sort::simple("SortKItem");
    cause_lines(loaded, cause)
        .into_iter()
        .zip(owed.iter())
        .map(|(line, owed)| {
            let pattern =
                k_rust::k_rust_backend::externalize::predicate_pattern(&owed.obligation, &sort);
            format!(
                "{line}\t{}\t{}",
                obligation_shape(&owed.obligation),
                Printer::compact().print_pattern(&pattern)
            )
        })
        .collect()
}

/// The outermost shape of an obligation, for bucketing: the predicate's kind and, under a
/// `\ceil` (or a deferred operand's definedness, `defined`), the head of its term
/// ([`term_head`]).
fn obligation_shape(obligation: &k_rust::k_rust_backend::rule::Predicate) -> String {
    use k_rust::k_rust_backend::rule::Predicate;
    match obligation {
        Predicate::Ceil(term) => format!("ceil:{}", term_head(term)),
        Predicate::Defined(term) => format!("defined:{}", term_head(term)),
        Predicate::Equals(..) => "equals".to_owned(),
        Predicate::In(..) => "in".to_owned(),
        Predicate::Not(_) => "not".to_owned(),
        Predicate::And(_) => "and".to_owned(),
        Predicate::Or(_) => "or".to_owned(),
        Predicate::Exists(..) => "exists".to_owned(),
        Predicate::Absent(_) => "absent".to_owned(),
        _ => "other".to_owned(),
    }
}

/// A term's head: an application's symbol, an injection's (`inj>` before its operand's head), or
/// what kind of term it is.
fn term_head(term: &k_rust::k_rust_backend::term::Term) -> String {
    use k_rust::k_rust_backend::term::TermKind;
    match term.kind() {
        TermKind::Application { symbol, .. } => symbol.name.to_string(),
        TermKind::Injection { term, .. } => format!("inj>{}", term_head(term)),
        TermKind::DomainValue { .. } => "dv".to_owned(),
        TermKind::Variable(_) => "variable".to_owned(),
        TermKind::And(..) => "and".to_owned(),
        _ => "collection".to_owned(),
    }
}

/// The lines `EXISTENCE_CAUSES` writes of one cause (tab-separated: cause, owing symbol, its
/// hook, what the `requires` states): one per obligation left where obligations are left, else
/// one naming the cause; a cause naming an equation names its id, the theories of `loaded`
/// holding it and its head ([`equation_place`]) in the last column.
fn cause_lines(loaded: &BackendDefinition, cause: &ValueNotShown) -> Vec<String> {
    if let Some(id) = cause.equation_id() {
        return vec![format!(
            "{}\t-\t-\t{id} {}",
            cause.name(),
            equation_place(loaded, id)
        )];
    }
    match cause {
        ValueNotShown::Owed(owed) => owed
            .iter()
            .map(|owed| {
                let (symbol, hook) = match &owed.owed_by {
                    Some((symbol, hook)) => (symbol.as_str(), hook.as_deref().unwrap_or("-")),
                    None => ("-", "-"),
                };
                format!("owed\t{symbol}\t{hook}\t{}", owed.requires.name())
            })
            .collect(),
        ValueNotShown::AnsweredOpenPoint(readings) | ValueNotShown::RestedOnReading(readings) => {
            let readings: Vec<String> = readings
                .iter()
                .map(|reading| format!("{}#{}", reading.parameter, reading.reading))
                .collect();
            let readings = if readings.is_empty() {
                "no-default-reading".to_owned()
            } else {
                readings.join(",")
            };
            vec![format!("{}\t-\t-\t{readings}", cause.name())]
        }
        other => vec![format!("{}\t-\t-\t-", other.name())],
    }
}

/// The theories of `loaded` holding an equation by the id `id`, each with the head of its left
/// side, comma-separated (`function:firstAt`), or `none`.
fn equation_place(loaded: &BackendDefinition, id: &str) -> String {
    use k_rust::k_rust_backend::term::TermKind;
    let mut places = Vec::new();
    for (theory, rules) in [
        ("function", loaded.function_theory()),
        ("simplification", loaded.simplification_theory()),
        ("ceil", loaded.ceil_theory()),
    ] {
        for rule in rules
            .values()
            .flat_map(std::collections::BTreeMap::values)
            .flatten()
            .filter(|rule| rule.attributes.unique_id == id)
        {
            let head = match rule.lhs.kind() {
                TermKind::Application { symbol, .. } => symbol.name.to_string(),
                _ => "-".to_owned(),
            };
            places.push(format!("{theory}:{head}"));
        }
    }
    if loaded
        .predicate_simplification_theory()
        .values()
        .flatten()
        .any(|rule| rule.attributes.unique_id == id)
    {
        places.push("predicate-simplification".to_owned());
    }
    places.dedup();
    if places.is_empty() {
        "none".to_owned()
    } else {
        places.join(",")
    }
}

/// A text with one ceil sentence, `ceil-g`, at the unhooked function `g`: `\ceil(g(X)) = \top
/// requires X =/=Int 0`, written as a claim (`simplification`). The start `go` steps to `b` by a
/// rewrite axiom that no ceil sentence bears on.
const CEIL_SENTENCE_TEXT: &str = r#"[]
module CEILAXIOM
  sort SortS{} []
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-sort SortBool{} [hook{}("BOOL.Bool")]
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblb{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblg{}(SortInt{}) : SortInt{} [function{}()]
  hooked-symbol Lblne{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.ne"), functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblb{}())) [functional{}()]
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblgo{}(), Lblb{}())) []
  axiom{R} \implies{R} (\equals{SortBool{}, R} (Lblne{}(VarX:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")), \equals{R, R} (\ceil{SortInt{}, R} (Lblg{}(VarX:SortInt{})), \and{R} (\top{R}(), \top{R}()))) [UNIQUE'Unds'ID{}("ceil-g"), simplification{}()]
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lblb{}()) []
endmodule []
"#;

/// [`CEIL_SENTENCE_TEXT`]'s inputs with its ceil sentence edited on the parsed text: `axiom`
/// drops its `simplification` attribute, so that it is a sentence of the theory and no claim;
/// `unconditional` replaces its `requires` by `\top`. Nothing else changes.
fn ceil_sentence_inputs(axiom: bool, unconditional: bool) -> (String, String, String) {
    ceil_sentence_edited(axiom, unconditional, None, None)
}

/// [`ceil_sentence_inputs`], and the ceil sentence's equation edited too: `ceil` replaces its
/// left side (the `\ceil` pattern), `right` its right side, each a pattern parsed on its own.
fn ceil_sentence_edited(
    axiom: bool,
    unconditional: bool,
    ceil: Option<&str>,
    right: Option<&str>,
) -> (String, String, String) {
    let mut parsed = parse_definition(CEIL_SENTENCE_TEXT).unwrap();
    let mut edited = 0;
    for sentence in parsed
        .modules
        .iter_mut()
        .flat_map(|module| module.sentences.iter_mut())
    {
        let Sentence::Axiom {
            pattern,
            attributes,
            ..
        } = sentence
        else {
            continue;
        };
        if attribute_string(attributes, "UNIQUE'Unds'ID") != Some("ceil-g") {
            continue;
        }
        if axiom {
            let before = attributes.0.len();
            attributes.0.retain(|attribute| {
                !matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == "simplification")
            });
            assert_eq!(
                attributes.0.len() + 1,
                before,
                "one simplification attribute"
            );
        }
        if unconditional {
            let Pattern::Implies { sort, left, .. } = pattern.as_mut() else {
                panic!("ceil-g is an implication: {pattern:?}");
            };
            **left = Pattern::Top { sort: sort.clone() };
        }
        if ceil.is_some() || right.is_some() {
            let Pattern::Implies {
                right: equation, ..
            } = pattern.as_mut()
            else {
                panic!("ceil-g is an implication: {pattern:?}");
            };
            let Pattern::Equals {
                left: written_ceil,
                right: written_right,
                ..
            } = equation.as_mut()
            else {
                panic!("ceil-g's conclusion is an equation: {equation:?}");
            };
            if let Some(ceil) = ceil {
                **written_ceil = parse_pattern(ceil).unwrap();
            }
            if let Some(right) = right {
                **written_right = parse_pattern(right).unwrap();
            }
        }
        edited += 1;
    }
    assert_eq!(edited, 1, "the text holds ceil-g once");
    (
        Printer::compact().print_definition(&parsed),
        "Lblgo{}()\n".to_owned(),
        "CEILAXIOM".to_owned(),
    )
}

/// The sentences of `form` found in `inputs`' text.
fn found_of_form(inputs: &(String, String, String), form: UndecidedForm) -> Vec<String> {
    found(&inputs.0, &inputs.2)
        .into_iter()
        .filter(|found| found.form == form)
        .map(|found| found.sentence)
        .collect()
}

/// The `ceil-axiom-unread` form of a ceil axiom with a `requires`.
const CEIL_UNREAD_CONDITIONAL: UndecidedForm =
    UndecidedForm::CeilAxiomUnread(CeilEquationUnread::Conditional);

/// The `ceil-axiom-unread` form of a ceil axiom whose right side holds a variable its left side
/// does not bind.
const CEIL_UNREAD_UNBOUND: UndecidedForm =
    UndecidedForm::CeilAxiomUnread(CeilEquationUnread::UnboundResultVariables);

/// [`CEIL_SENTENCE_TEXT`]'s ceil sentence made an axiom with no `requires` and the right side
/// `\equals(Y, X)`, `Y` a variable its left side `\ceil(g(X))` does not bind: `bound` writes `X`
/// for `Y`, the one difference of the contrast.
fn ceil_axiom_right_inputs(bound: bool) -> (String, String, String) {
    let right = if bound {
        r"\equals{SortInt{}, R}(VarX:SortInt{}, VarX:SortInt{})"
    } else {
        r"\equals{SortInt{}, R}(VarY:SortInt{}, VarX:SortInt{})"
    };
    ceil_sentence_edited(true, true, None, Some(right))
}

/// [`CEIL_SENTENCE_TEXT`]'s ceil sentence made an axiom at the hooked symbol `ne` in place of
/// `g`: `\ceil(ne(X, 0)) = \top`, with its `requires` where `unconditional` is false.
fn ceil_axiom_hooked_inputs(unconditional: bool) -> (String, String, String) {
    ceil_sentence_edited(
        true,
        unconditional,
        Some(r#"\ceil{SortBool{}, R}(Lblne{}(VarX:SortInt{}, \dv{SortInt{}}("0")))"#),
        None,
    )
}

/// A conditional ceil axiom, `\ceil(g(X)) = \top requires X =/=Int 0` with no `simplification`,
/// is a sentence of the theory that the claim check and the definedness walk do not read (they
/// read only unconditional ceil equations), so the whole text answers its ticket, naming it and
/// the clause it fails, in both modes, and never nothing (k-rust-a8's rulings Q-M6 and
/// CONDAXTICKET-2 (2) of 2026-12-04). The text is valid and loads. The cause: without the
/// whole-text step the run gives its finals, and the two contrasts below differ only in the
/// sentence.
#[test]
fn a_conditional_ceil_axiom_answers_its_ticket() {
    let inputs = ceil_sentence_inputs(true, false);
    refuses_inputs(
        "conditional ceil axiom",
        &inputs,
        CEIL_UNREAD_CONDITIONAL,
        tickets::UNREAD_CEIL_AXIOM,
    );
    assert_eq!(
        found_of_form(&inputs, CEIL_UNREAD_CONDITIONAL),
        ["the ceil axiom ceil-g at Lblg, whose requires no check reads"],
    );
    for reason in [
        CeilEquationUnread::Conditional,
        CeilEquationUnread::UnboundResultVariables,
        CeilEquationUnread::RightSideNotPredicate,
        CeilEquationUnread::UnlicensedInjection,
    ] {
        let form = UndecidedForm::CeilAxiomUnread(reason);
        assert!(form.refuses(), "{reason:?}");
        assert_eq!(form.ticket(), tickets::UNREAD_CEIL_AXIOM, "{reason:?}");
        assert_eq!(form.name(), "ceil-axiom-unread", "{reason:?}");
    }
    assert!(tickets::ALL.contains(&tickets::UNREAD_CEIL_AXIOM));
}

/// A ceil axiom with no `requires` whose right side holds a variable its left side does not bind,
/// `\ceil(g(X)) = \equals(Y, X)`, is not read either (the walk reads only a ceil equation whose
/// instance fixes its right side), so the whole text answers the same ticket, the sentence naming
/// the variable and the clause (k-rust-a8's ruling CONDAXTICKET-2 (2)). The contrast differs only
/// in writing `X` for `Y`: read, no refusing form, and the default run gives finals.
#[test]
fn a_ceil_axiom_with_an_unbound_right_variable_answers_its_ticket() {
    let inputs = ceil_axiom_right_inputs(false);
    refuses_inputs(
        "ceil axiom with an unbound right variable",
        &inputs,
        CEIL_UNREAD_UNBOUND,
        tickets::UNREAD_CEIL_AXIOM,
    );
    assert_eq!(
        found_of_form(&inputs, CEIL_UNREAD_UNBOUND),
        [
            "the ceil axiom ceil-g at Lblg, whose right side holds VarY, which its left side does not bind and no check reads"
        ],
    );
    let bound = ceil_axiom_right_inputs(true);
    let refused: Vec<UndecidedSentence> = found(&bound.0, &bound.2)
        .into_iter()
        .filter(|found| found.form.refuses())
        .collect();
    assert!(refused.is_empty(), "{refused:?}");
    let answer = record(&bound, ReadingModeArg::Default).answer;
    assert!(matches!(answer, DirectAnswer::Finals(_)), "{answer:?}");
}

/// A text whose `Lblf` carries `attributes` beside the domain sentence `\ceil(f(I)) = \exists K.
/// I = c(K)`, over a sort with the other constructor `d()`, written apart from `c`.
fn domain_sentence_inputs(attributes: &str) -> (String, String, String) {
    let text = format!(
        r#"[]
module DOMAINHEAD
  sort SortS{{}} []
  symbol Lblc{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lbld{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblf{{}}(SortS{{}}) : SortS{{}} [{attributes}]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lbld{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblc{{}}(K:SortS{{}}))) [functional{{}}()]
  axiom{{}} \not{{SortS{{}}}} (\and{{SortS{{}}}} (Lblc{{}}(K:SortS{{}}), Lbld{{}}())) []
  axiom{{R}} \implies{{R}} (\top{{R}}(), \equals{{R, R}} (\ceil{{SortS{{}}, R}} (Lblf{{}}(I:SortS{{}})), \exists{{R}} (K:SortS{{}}, \equals{{SortS{{}}, R}} (I:SortS{{}}, Lblc{{}}(K:SortS{{}}))))) [UNIQUE'Unds'ID{{}}("domain-f")]
  axiom{{}} \rewrites{{SortS{{}}}} (Lbld{{}}(), Lblc{{}}(Lbld{{}}())) []
endmodule []
"#
    );
    (text, "Lbld{}()\n".to_owned(), "DOMAINHEAD".to_owned())
}

/// A proper domain at a total head: `\ceil(f(I)) = \exists K. I = c(K)` beside `f`'s
/// `function{}()` with `total{}()`, over a sort with the other constructor `d()`. At `I = d()`
/// the sentence gives `f` no value, which `total{}()`'s at-least part
/// (kk:t465-total-with-function) contradicts: no model (kk:t836). krust does not decide whether
/// the domain fails somewhere, so the whole text refuses it in both modes with the ceil axiom's
/// ticket, where before it was read only as where `f` is defined and the run gave its finals
/// (a8's ruling (b) of 2026-12-05, OVLTOP-4d item 1). The contrast differs only in `total{}()`:
/// beside `function{}()` alone the domain states only where `f` has a value, no form is found,
/// and the default run gives finals.
#[test]
fn a_proper_domain_at_a_total_head_answers_its_ticket() {
    const FORM: UndecidedForm = UndecidedForm::CeilDomainAtOneValueHead;
    let inputs = domain_sentence_inputs("function{}(), total{}()");
    refuses_inputs(
        "proper domain at a total head",
        &inputs,
        FORM,
        tickets::UNREAD_CEIL_AXIOM,
    );
    let sentences = found_of_form(&inputs, FORM);
    assert!(
        matches!(sentences.as_slice(), [sentence] if sentence.contains("domain-f") && sentence.contains("Lblf")),
        "{sentences:?}"
    );
    assert!(FORM.refuses());
    assert_eq!(FORM.name(), "ceil-domain-at-one-value-head");
    let partial = domain_sentence_inputs("function{}()");
    let refused: Vec<UndecidedSentence> = found(&partial.0, &partial.2)
        .into_iter()
        .filter(|found| found.form.refuses())
        .collect();
    assert!(refused.is_empty(), "{refused:?}");
    let answer = record(&partial, ReadingModeArg::Default).answer;
    assert!(matches!(answer, DirectAnswer::Finals(_)), "{answer:?}");
}

/// A proper domain at a head whose one value rests on `functional{}()` alone: the same domain
/// sentence as [`a_proper_domain_at_a_total_head_answers_its_ticket`], `f` declared
/// `functional{}()` with no `function{}()`. Under kk:t397's reading `functional-axiom` `f` has one
/// value at every argument, which the domain denies at `I = d()` (no model, kk:t836); under its
/// other reading the domain states only where `f` has a value. Whether the domain fails somewhere
/// is not decided and the reading is not opened, so the sentence is refused in both modes with
/// the ceil axiom's ticket, where before it was not seen and the run gave its finals (a8's ruling
/// (3) of 2026-12-05, OVLTOP-4d item 1: a proper domain must be seen).
#[test]
fn a_proper_domain_at_a_functional_alone_head_answers_its_ticket() {
    const FORM: UndecidedForm = UndecidedForm::CeilDomainAtOneValueHead;
    let inputs = domain_sentence_inputs("functional{}()");
    refuses_inputs(
        "proper domain at a functional-alone head",
        &inputs,
        FORM,
        tickets::UNREAD_CEIL_AXIOM,
    );
    let sentences = found_of_form(&inputs, FORM);
    assert!(
        matches!(sentences.as_slice(), [sentence] if sentence.contains("domain-f") && sentence.contains("Lblf")),
        "{sentences:?}"
    );
}

/// A proper domain at a hooked total head: `\ceil(ne(X, 0)) = (ne(X, 0) = true)`, unconditional
/// and no simplification, at `ne` hooked `INT.ne` with `function{}()`, `total{}()`. At `X = 0`
/// the sentence gives `ne` no value, which `total{}()`'s at-least part contradicts. The equation
/// is `hook-never-paired`'s, which refuses nothing: measured before this form saw it, the default
/// run gave its finals. Ruling (b) applies at a hooked head as well, so both forms are found and
/// the text refuses in both modes with the ceil axiom's ticket (a8's corrected ruling (2) of
/// 2026-12-05, OVLTOP-4d item 1). The contrast with `\top` on the right finds
/// `hook-never-paired` alone and gives finals
/// ([`a_conditional_ceil_axiom_at_a_hooked_symbol_reports_both_forms`]).
#[test]
fn a_proper_domain_at_a_hooked_total_head_answers_its_ticket() {
    const FORM: UndecidedForm = UndecidedForm::CeilDomainAtOneValueHead;
    let inputs = ceil_sentence_edited(
        true,
        true,
        Some(r#"\ceil{SortBool{}, R}(Lblne{}(VarX:SortInt{}, \dv{SortInt{}}("0")))"#),
        Some(
            r#"\equals{SortBool{}, R}(Lblne{}(VarX:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true"))"#,
        ),
    );
    refuses_inputs(
        "proper domain at a hooked total head",
        &inputs,
        FORM,
        tickets::UNREAD_CEIL_AXIOM,
    );
    let forms: Vec<UndecidedForm> = found(&inputs.0, &inputs.2)
        .into_iter()
        .map(|found| found.form)
        .collect();
    assert_eq!(forms, [UndecidedForm::HookNeverPaired, FORM]);
    let sentences = found_of_form(&inputs, FORM);
    assert!(
        matches!(sentences.as_slice(), [sentence] if sentence.contains("ceil-g") && sentence.contains("Lblne")),
        "{sentences:?}"
    );
}

/// The reason is the readers' clause negated on the loaded rule
/// (`definedness::ceil_equation_unread`, the clauses of `may_state_defined`), each in turn: the
/// loaded conditional `ceil-g` fails the first; with its `requires` emptied it is read; with its
/// right side then made a term it fails the third. The load builds every ceil equation with a
/// predicate right side, so no text reaches the third clause, and it is pinned on the rule.
#[test]
fn the_unread_reason_is_the_clause_the_loaded_rule_fails() {
    use k_rust::k_rust_backend::condition::Condition;
    use k_rust::k_rust_backend::rule::{RewriteRule, RuleRhs};
    let inputs = ceil_sentence_inputs(true, false);
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let rules: Vec<_> = loaded
        .ceil_theory()
        .values()
        .flat_map(std::collections::BTreeMap::values)
        .flatten()
        .filter(|rule| rule.attributes.unique_id == "ceil-g")
        .collect();
    assert_eq!(rules.len(), 1, "{rules:?}");
    let mut rule = RewriteRule::clone(rules[0]);
    assert_eq!(
        ceil_equation_unread(&rule),
        Some(CeilEquationUnread::Conditional)
    );
    rule.requires = Condition::default();
    assert_eq!(ceil_equation_unread(&rule), None);
    assert_eq!(unread_ceil_axiom(&rule), None);
    rule.rhs = RuleRhs::Term(rule.lhs.clone());
    assert_eq!(
        ceil_equation_unread(&rule),
        Some(CeilEquationUnread::RightSideNotPredicate)
    );
    // The sentence the whole text would name it by, pinned on the rule as no text reaches it.
    assert_eq!(
        unread_ceil_axiom(&rule),
        Some(UndecidedSentence {
            form: UndecidedForm::CeilAxiomUnread(CeilEquationUnread::RightSideNotPredicate),
            sentence: "the ceil axiom ceil-g at Lblg, whose right side is no predicate, which no check reads"
                .to_owned(),
        })
    );
}

/// The `ceil-axiom-unread` form of a ceil axiom whose left side holds an injection at a pair the
/// text writes no subsort for.
const CEIL_UNREAD_UNLICENSED: UndecidedForm =
    UndecidedForm::CeilAxiomUnread(CeilEquationUnread::UnlicensedInjection);

/// The part of [`ceil_injection_inputs`]' text before the subsort sentence it may hold.
const CEIL_INJECTION_HEAD: &str = r#"[]
module CEILINJ
  sort SortS{} []
  sort SortT{} []
  hooked-sort SortInt{} [hook{}("INT.Int")]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblb{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblh{}(SortT{}) : SortInt{} [function{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblb{}())) [functional{}()]
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblgo{}(), Lblb{}())) []
"#;

/// The subsort sentence `SortS < SortT` that [`ceil_injection_inputs`] adds where `licensed`.
const CEIL_INJECTION_SUBSORT: &str = r"  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, inj{SortS{}, SortT{}} (From:SortS{}))) [subsort{SortS{}, SortT{}}()]
";

/// The ceil axiom `ceil-h` with no `simplification`, unconditional, binding its one variable and
/// with the right side `\top`, at `h(inj{S, T}(X))`; then the start's one rewrite axiom.
const CEIL_INJECTION_AXIOM: &str = r#"  axiom{R} \implies{R} (\top{R}(), \equals{R, R} (\ceil{SortInt{}, R} (Lblh{}(inj{SortS{}, SortT{}} (VarX:SortS{}))), \and{R} (\top{R}(), \top{R}()))) [UNIQUE'Unds'ID{}("ceil-h")]
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lblb{}()) []
endmodule []
"#;

/// A text whose one ceil axiom, `\ceil(h(inj{S, T}(X))) = \top` with no `simplification` and no
/// `requires`, holds the injection `inj{S, T}`: `licensed` adds the subsort sentence `S < T`, the
/// one difference of the contrast.
fn ceil_injection_inputs(licensed: bool) -> (String, String, String) {
    let subsort = if licensed { CEIL_INJECTION_SUBSORT } else { "" };
    (
        format!("{CEIL_INJECTION_HEAD}{subsort}{CEIL_INJECTION_AXIOM}"),
        "Lblgo{}()\n".to_owned(),
        "CEILINJ".to_owned(),
    )
}

/// The ceil rules of `inputs`' loaded theory with the unique id `ceil-h`, and its records of ceil
/// axioms the load keeps no rule of with that id.
fn ceil_h_loaded(inputs: &(String, String, String)) -> (usize, usize) {
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let rules = loaded
        .ceil_theory()
        .values()
        .flat_map(std::collections::BTreeMap::values)
        .flatten()
        .filter(|rule| rule.attributes.unique_id == "ceil-h")
        .count();
    let records = loaded
        .unlicensed_ceil_axioms()
        .iter()
        .filter(|axiom| axiom.attributes.unique_id == "ceil-h")
        .count();
    (rules, records)
}

/// A ceil axiom whose left side holds an injection at a pair the text writes no subsort for,
/// `\ceil(h(inj{S, T}(X))) = \top` with no subsort `S < T`, is a sentence of every model: the text
/// states nothing of that injection (kk:t413-inj-no-subsort-pair [ruling] (2)), a relation from
/// `S` to sets of `T`, so `inj{S, T}(X)` may denote any element of `T` and the axiom constrains
/// `h` there. The load keeps no rule of it, so no reader of the ceil theory sees it, and records
/// it; the whole text answers the unread axiom's ticket, naming the axiom and the injection
/// (k-rust-a8's brief CONDAXTICKET-3 (2)). The contrast differs only in the subsort sentence: the
/// load keeps the rule, the walk reads it (unconditional, every variable bound, `\top`), no form
/// refuses and the default run gives finals.
#[test]
fn a_ceil_axiom_at_an_unlicensed_injection_answers_its_ticket() {
    let inputs = ceil_injection_inputs(false);
    assert_eq!(ceil_h_loaded(&inputs), (0, 1));
    refuses_inputs(
        "ceil axiom at an unlicensed injection",
        &inputs,
        CEIL_UNREAD_UNLICENSED,
        tickets::UNREAD_CEIL_AXIOM,
    );
    assert_eq!(
        found_of_form(&inputs, CEIL_UNREAD_UNLICENSED),
        [
            "the ceil axiom ceil-h at Lblh, whose left side holds inj{SortS{}, SortT{}}, an injection at a pair the text writes no subsort for, which no check reads"
        ],
    );
    let licensed = ceil_injection_inputs(true);
    assert_eq!(ceil_h_loaded(&licensed), (1, 0));
    let refused: Vec<UndecidedSentence> = found(&licensed.0, &licensed.2)
        .into_iter()
        .filter(|found| found.form.refuses())
        .collect();
    assert!(refused.is_empty(), "{refused:?}");
    let answer = record(&licensed, ReadingModeArg::Default).answer;
    assert!(matches!(answer, DirectAnswer::Finals(_)), "{answer:?}");
}

/// A conditional ceil axiom at a hooked symbol, `\ceil(ne(X, 0)) = \top requires ne(X, 0)`, falls
/// under two forms: `hook-never-paired` (a ceil equation at a hooked symbol, which no check pairs)
/// and `ceil-axiom-unread`. Both are in the undecided list, and the answer takes the first in
/// form order whose form refuses, the unread axiom's ticket (k-rust-a8's ruling CONDAXTICKET-2
/// (4)). The cause: the same axiom with no `requires` is still `hook-never-paired`, which refuses
/// nothing, and is no `ceil-axiom-unread`; the default run gives finals.
#[test]
fn a_conditional_ceil_axiom_at_a_hooked_symbol_reports_both_forms() {
    let inputs = ceil_axiom_hooked_inputs(false);
    refuses_inputs(
        "conditional ceil axiom at a hooked symbol",
        &inputs,
        CEIL_UNREAD_CONDITIONAL,
        tickets::UNREAD_CEIL_AXIOM,
    );
    let forms: Vec<UndecidedForm> = found(&inputs.0, &inputs.2)
        .into_iter()
        .map(|found| found.form)
        .collect();
    assert_eq!(
        forms,
        [UndecidedForm::HookNeverPaired, CEIL_UNREAD_CONDITIONAL]
    );
    assert_eq!(
        found_of_form(&inputs, CEIL_UNREAD_CONDITIONAL),
        ["the ceil axiom ceil-g at Lblne, whose requires no check reads"],
    );
    let unconditional = ceil_axiom_hooked_inputs(true);
    let forms: Vec<UndecidedForm> = found(&unconditional.0, &unconditional.2)
        .into_iter()
        .map(|found| found.form)
        .collect();
    assert_eq!(forms, [UndecidedForm::HookNeverPaired]);
    let answer = record(&unconditional, ReadingModeArg::Default).answer;
    assert!(matches!(answer, DirectAnswer::Finals(_)), "{answer:?}");
}

/// The contrasts of [`a_conditional_ceil_axiom_answers_its_ticket`], each differing from it in
/// one thing: the same sentence carrying `simplification` is a claim, which the definedness gate
/// validates or withholds, so no sentence of the form is found; and the axiom without its
/// `requires` is one the checks read. Neither text holds a refusing form, and the default run
/// gives finals.
#[test]
fn a_ceil_claim_or_an_unconditional_ceil_axiom_gives_no_ceil_ticket() {
    for (context, inputs) in [
        ("conditional ceil claim", ceil_sentence_inputs(false, false)),
        ("unconditional ceil axiom", ceil_sentence_inputs(true, true)),
    ] {
        let refused: Vec<UndecidedSentence> = found(&inputs.0, &inputs.2)
            .into_iter()
            .filter(|found| found.form.refuses())
            .collect();
        assert!(refused.is_empty(), "{context}: {refused:?}");
        let answer = record(&inputs, ReadingModeArg::Default).answer;
        assert!(
            matches!(answer, DirectAnswer::Finals(_)),
            "{context}: {answer:?}"
        );
    }
}

/// A theory with a list sort whose element and concatenation symbols carry their roles' hooks,
/// its unit symbol `dotLI` hooked `LIST.unit` where `unit_hooked`, its keys `keys`, and a
/// constant `Lblb{}()` of another sort, at which no rewrite axiom applies; with its start and
/// module, as [`record`] takes them.
fn list_sort_keys_inputs(keys: &str, unit_hooked: bool) -> (String, String, String) {
    let unit = if unit_hooked {
        r#"hooked-symbol dotLI{}() : SortLI{} [function{}(), total{}(), hook{}("LIST.unit")]"#
    } else {
        "symbol dotLI{}() : SortLI{} [function{}(), total{}()]"
    };
    let text = format!(
        r#"[]
module M
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  sort SortS{{}} []
  hooked-sort SortLI{{}} [hook{{}}("LIST.List"), {keys}]
  {unit}
  hooked-symbol liItem{{}}(SortInt{{}}) : SortLI{{}} [function{{}}(), total{{}}(), hook{{}}("LIST.element")]
  hooked-symbol liConcat{{}}(SortLI{{}}, SortLI{{}}) : SortLI{{}} [function{{}}(), total{{}}(), hook{{}}("LIST.concat")]
  symbol Lblb{{}}() : SortS{{}} [constructor{{}}()]
endmodule []
"#
    );
    (text, "Lblb{}()".to_owned(), "M".to_owned())
}

const LIST_KEYS_WITHOUT_UNIT: &str = "element{}(liItem{}()), concat{}(liConcat{}())";

/// A list sort declared with no `unit{}()` key, its unit symbol hooked `LIST.unit`, is a valid
/// text that means what it means with the key written: the key states nothing and the unit is
/// the symbol hooked with the unit hook (kk:t794-collection-sort-keys [ruling] and its (3)). So
/// the load takes that symbol as the unit, nothing is found, and the library answer gives its
/// finals in both modes, as the text with the key written does (k-rust-a8's ruling CLIREDS-9,
/// 2026-12-04, lifting A(i)'s ticket there).
#[test]
fn a_collection_sort_without_a_unit_key_runs_with_its_unit_by_the_hook() {
    let without = list_sort_keys_inputs(LIST_KEYS_WITHOUT_UNIT, true);
    let with_key = list_sort_keys_inputs(
        "unit{}(dotLI{}()), element{}(liItem{}()), concat{}(liConcat{}())",
        true,
    );
    let parsed = parse_definition(&without.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, "M").unwrap();
    let sentences = read_sentences(&parsed, "M", &loaded);
    assert!(sentences.unit_key_absent.is_empty(), "{sentences:?}");
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        for inputs in [&without, &with_key] {
            assert_eq!(
                summary(&record(inputs, mode).answer),
                "finals (1)",
                "{mode:?}"
            );
        }
    }
}

/// The residue: a list sort declared with no `unit{}()` key and no symbol at it hooked
/// `LIST.unit` has no one symbol to build its unit with. The text is valid and loads, and the
/// library answer names `KK-KRUST-L3-COLLECTION-UNIT` in both modes, read from the loaded
/// declarations and symbols, not from the start, which holds no list (k-rust-a8's rulings A(i)
/// and CLIREDS-9, 2026-12-04). The cause: the same run without the whole-text step gives its
/// finals, and the text of
/// [`a_collection_sort_without_a_unit_key_runs_with_its_unit_by_the_hook`], which differs in the
/// unit symbol's hook alone, gives its finals. The finding is no sentence: none of the refusing
/// forms is found.
#[test]
fn a_collection_sort_without_a_unit_answers_its_ticket() {
    let without = list_sort_keys_inputs(LIST_KEYS_WITHOUT_UNIT, false);
    let parsed = parse_definition(&without.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, "M").unwrap();
    let sentences = read_sentences(&parsed, "M", &loaded);
    assert_eq!(
        sentences
            .unit_key_absent
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        [
            "the collection sort SortLI names its element and concatenation and no unit{}(), and \
             no symbol at it is hooked LIST.unit"
        ]
    );
    assert!(
        sentences.decided_false.is_empty()
            && sentences
                .undecided
                .iter()
                .all(|found| !found.form.refuses()),
        "{sentences:?}"
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        assert_eq!(
            summary(&record(&without, mode).answer),
            format!("unsupported({})", tickets::COLLECTION_UNIT),
            "{mode:?}"
        );
    }
    let unrefused = direct_record_unrefused(
        &without.0,
        &without.2,
        &without.1,
        BUDGET,
        ReadingModeArg::Default,
        &[] as &[&str],
    )
    .unwrap();
    assert_eq!(summary(&unrefused.answer), "finals (1)");
    assert!(tickets::ALL.contains(&tickets::COLLECTION_UNIT));
}

fn summary(answer: &DirectAnswer) -> String {
    match answer {
        DirectAnswer::Finals(finals) => format!("finals ({})", finals.len()),
        DirectAnswer::Refused { entry, .. } => format!("refused({entry})"),
        DirectAnswer::Unsupported { ticket, .. } => format!("unsupported({ticket})"),
        DirectAnswer::Exhausted { .. } => "exhausted".to_owned(),
        DirectAnswer::NoModel { entries, .. } => format!("nomodel({entries:?})"),
        DirectAnswer::CouldNotApply { points, .. } => format!("could-not-apply({points:?})"),
        DirectAnswer::Unwritable { .. } => "unwritable".to_owned(),
        DirectAnswer::Undetermined { entry, .. } => format!("undetermined({entry})"),
    }
}

/// A hand-written text: `a`, `b` constructors of `S`, each one element; `c : S, S -> S` declared
/// with `attributes`; the axioms `extra`; and the rewrite `a => b`, which applies no `c`. The start
/// is `a`, whose run gives the final `b` wherever the text has a model. The constructor
/// `s : S -> S`, which no sentence applies, keeps `S` infinite under
/// kk:t396-ctor-attribute-alone's default no junk (no no-junk sentence is written at `S`, so that
/// default confines it, AUDIT396-4, a8's ruling (B)): with `a` and `b` its only generators, `S`
/// would be finite and `c`'s values a count krust does not make (`nojunk-default-bound`), ahead of
/// the forms these texts are about.
fn convention_inputs(attributes: &str, extra: &str) -> (String, String, String) {
    convention_inputs_with(
        "constructor{}(), functional{}()",
        attributes,
        &format!("{SUCCESSOR}\n{extra}"),
    )
}

/// [`convention_inputs`]' constructor `s : S -> S`.
const SUCCESSOR: &str = r"  symbol s{}(SortS{}) : SortS{} [constructor{}(), functional{}()]";

/// [`convention_inputs`] with `a` and `b` declared with `value_attributes`, and no `s`: where
/// `a` and `b` are no constructors, `s` would be `S`'s only generator, and no finite term of it is
/// at `S` (kk:t710-ctor-terms-finite).
fn convention_inputs_with(
    value_attributes: &str,
    attributes: &str,
    extra: &str,
) -> (String, String, String) {
    (
        format!(
            r"[]
module CONVENTION
  sort SortS{{}} []
  symbol a{{}}() : SortS{{}} [{value_attributes}]
  symbol b{{}}() : SortS{{}} [{value_attributes}]
  symbol c{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [{attributes}]
  axiom{{R}} \exists{{R}}(V:SortS{{}}, \equals{{SortS{{}}, R}}(V:SortS{{}}, a{{}}())) []
  axiom{{R}} \exists{{R}}(V:SortS{{}}, \equals{{SortS{{}}, R}}(V:SortS{{}}, b{{}}())) []
{extra}
  axiom{{}} \rewrites{{SortS{{}}}}(a{{}}(), b{{}}()) []
endmodule []"
        ),
        "a{}()\n".to_owned(),
        "CONVENTION".to_owned(),
    )
}

/// `c`'s written comm law, tagged as the law.
const WRITTEN_COMM: &str = r"  axiom{R} \equals{SortS{}, R}(c{}(X:SortS{}, Y:SortS{}), c{}(Y:SortS{}, X:SortS{})) [comm{}()]";

/// `c` one element at every argument (F1), `c` one way (F3), and `a`, `b` apart (F2): beside
/// `c`'s comm law the theory has no model. At `u` of `a` and `v` of `b`, `c(u, v)` is one element
/// and equals `c(v, u)`; one way puts it in `c(u and v, v and u)`, which is `c` applied to the
/// empty set, empty since `u` is not `v`.
const COMM_NO_MODEL_FACTS: &str = r"  axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, c{}(X1:SortS{}, X2:SortS{}))) []
  axiom{} \implies{SortS{}}(\and{SortS{}}(c{}(X1:SortS{}, X2:SortS{}), c{}(Y1:SortS{}, Y2:SortS{})), c{}(\and{SortS{}}(X1:SortS{}, Y1:SortS{}), \and{SortS{}}(X2:SortS{}, Y2:SortS{}))) []
  axiom{} \not{SortS{}}(\and{SortS{}}(a{}(), b{}())) []";

/// The convention-law forms of the text's sentences.
fn convention_forms(inputs: &(String, String, String)) -> Vec<UndecidedSentence> {
    found(&inputs.0, &inputs.2)
        .into_iter()
        .filter(|found| matches!(found.form, UndecidedForm::ConventionLawUnread(_)))
        .collect()
}

/// kk:t406-ctor-algebraic-attribute [ruling.kore] (5): `comm{}()` at an unhooked declaration adds
/// the law to the theory, and where no written axiom states it no check meets it with the text's
/// other sentences, so every answer that presumes a model refuses, naming the symbol and the law,
/// in both modes (the `convention-law-unread` form; lane T406CONV-2's item 5, the land condition
/// of the load accepting such a constructor). A constructor carrying the attribute loads (it is
/// equated, no free constructor), so without this form the run would answer `b`.
///
/// The causes, each a contrast that differs in one place: the same text with the law written as
/// an axiom finds no such form and gives its final; the same declaration without the attribute
/// finds none; and a hooked symbol carrying the attribute is the hook's, not this form's.
#[test]
fn a_convention_law_no_axiom_states_answers_its_ticket() {
    for law in ConventionLaw::ALL {
        let form = UndecidedForm::ConventionLawUnread(law);
        assert!(form.refuses(), "{law:?}");
        assert_eq!(form.ticket(), tickets::UNREAD_CONVENTION_LAW, "{law:?}");
        assert_eq!(form.name(), "convention-law-unread", "{law:?}");
    }
    assert!(tickets::ALL.contains(&tickets::UNREAD_CONVENTION_LAW));
    for (law, key) in [
        (ConventionLaw::Assoc, "assoc"),
        (ConventionLaw::Comm, "comm"),
        (ConventionLaw::Idem, "idem"),
    ] {
        for constructor in ["constructor{}(), ", ""] {
            let inputs =
                convention_inputs(&format!("{constructor}functional{{}}(), {key}{{}}()"), "");
            let context = format!("{constructor}{key}");
            refuses_inputs(
                &context,
                &inputs,
                UndecidedForm::ConventionLawUnread(law),
                tickets::UNREAD_CONVENTION_LAW,
            );
            assert_eq!(
                convention_forms(&inputs)
                    .into_iter()
                    .map(|found| found.sentence)
                    .collect::<Vec<_>>(),
                [format!(
                    "the {key} law of c, which its declaration's {key}{{}}() adds \
                     (kk:t406-ctor-algebraic-attribute (5)) and no written axiom states, met \
                     with the text's other sentences by no check"
                )],
                "{context}"
            );
        }
    }
    // The written law, at a symbol no `constructor{}()` marks and beside no no-confusion
    // sentence it meets: no form, and the run's final stands. (At a constructor the written law
    // is `constructor-law-unread`'s, and beside such sentences `written-law-meets-no-confusion`'s,
    // below.)
    let written = convention_inputs("functional{}(), comm{}()", WRITTEN_COMM);
    assert!(convention_forms(&written).is_empty());
    let refused: Vec<UndecidedSentence> = found(&written.0, &written.2)
        .into_iter()
        .filter(|found| found.form.refuses())
        .collect();
    assert!(refused.is_empty(), "{refused:?}");
    let answer = record(&written, ReadingModeArg::Default).answer;
    assert!(matches!(answer, DirectAnswer::Finals(_)), "{answer:?}");
    // No attribute: no convention, no form.
    let plain = convention_inputs("constructor{}(), functional{}()", "");
    assert!(convention_forms(&plain).is_empty());
    let answer = record(&plain, ReadingModeArg::Default).answer;
    assert!(matches!(answer, DirectAnswer::Finals(_)), "{answer:?}");
    // A hooked symbol carrying the attribute: its laws are the hook's.
    let hooked = (
        r#"[]
module CONVENTION
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-symbol add{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), functional{}(), hook{}("INT.add"), comm{}()]
  axiom{} \rewrites{SortInt{}}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2")) []
endmodule []"#
            .to_owned(),
        "\\dv{SortInt{}}(\"1\")\n".to_owned(),
        "CONVENTION".to_owned(),
    );
    assert!(convention_forms(&hooked).is_empty());
}

/// The control c4984 (end: no model by kk:t406-ctor-algebraic-attribute): the constructor `sumEE`
/// carries `idem{}()` and no axiom writes the law, which beside the overload axiom and `sumET`
/// written apart from `c` leaves the theory no model. The constructor loads (equated), and
/// without the whole-text step the default run answers the final `w`, a value no model supports;
/// the convention law's refusal stands over it in both modes. krust does not yet decide that
/// meeting, so the answer is the refusal, not the control's no model.
#[test]
fn the_idem_convention_control_refuses_never_its_final() {
    let name = "c4984-wholeinja2-rhs-apart-p-idem-ticket";
    refuses_inputs(
        name,
        &control(name),
        UndecidedForm::ConventionLawUnread(ConventionLaw::Idem),
        tickets::UNREAD_CONVENTION_LAW,
    );
}

/// The comm law beside `c` one element at every argument, `c` one way and `a`, `b` apart leaves
/// the theory no model ([`COMM_NO_MODEL_FACTS`]): with the law no written axiom states, the text
/// is valid and loads (the constructor is equated), and krust does not yet decide that meeting, so
/// the answer is the convention law's refusal in both modes, never the run's final `b`. The
/// cause: without the whole-text step the run gives that final, which no model supports.
#[test]
fn a_convention_law_meeting_written_injectivity_is_refused_never_answered() {
    let inputs = convention_inputs(
        "constructor{}(), functional{}(), comm{}()",
        COMM_NO_MODEL_FACTS,
    );
    refuses_inputs(
        "comm with written injectivity",
        &inputs,
        UndecidedForm::ConventionLawUnread(ConventionLaw::Comm),
        tickets::UNREAD_CONVENTION_LAW,
    );
}

/// A written law at a constructor (`constructor-law-unread`): `c` declared `constructor{}()`
/// with the comm law written as an axiom tagged `comm{}()`, with or without the attribute. The
/// load accepts that constructor, equated (05f730c7c9), and reads the law only as `c`'s heading
/// an equation; beside [`COMM_NO_MODEL_FACTS`] the theory has no model, and without the
/// whole-text step the default run answers the final `b`. So the answer refuses in both modes,
/// naming the law (a8, 2026-12-04: the lift lands only with the whole-text form). The cause: the
/// same texts with `c` no constructor find no such form (the law at a symbol no `constructor{}()`
/// marks is not this form; beside the no-model facts it is `written-law-meets-no-confusion`'s,
/// [`a_written_law_meeting_written_no_confusion_answers_its_ticket`]).
#[test]
fn a_written_law_at_a_constructor_answers_its_ticket() {
    let form = UndecidedForm::ConstructorLawUnread(ConventionLaw::Comm);
    assert!(form.refuses());
    assert_eq!(form.ticket(), tickets::UNREAD_CONVENTION_LAW);
    assert_eq!(form.name(), "constructor-law-unread");
    for (attributes, unmarked) in [
        ("constructor{}(), functional{}()", "functional{}()"),
        (
            "constructor{}(), functional{}(), comm{}()",
            "functional{}(), comm{}()",
        ),
    ] {
        for facts in ["", COMM_NO_MODEL_FACTS] {
            let inputs = convention_inputs(attributes, &format!("{WRITTEN_COMM}\n{facts}"));
            let context = format!("{attributes} {}", facts.len());
            refuses_inputs(&context, &inputs, form, tickets::UNREAD_CONVENTION_LAW);
            let laws: Vec<UndecidedSentence> = found(&inputs.0, &inputs.2)
                .into_iter()
                .filter(|found| {
                    matches!(
                        found.form,
                        UndecidedForm::ConventionLawUnread(_)
                            | UndecidedForm::ConstructorLawUnread(_)
                    )
                })
                .collect();
            assert_eq!(
                laws,
                [UndecidedSentence {
                    form,
                    sentence: "the written comm law of the constructor c, met with the text's \
                               other sentences by no check"
                        .to_owned(),
                }],
                "{context}"
            );
            let plain = convention_inputs(unmarked, &format!("{WRITTEN_COMM}\n{facts}"));
            assert!(
                found(&plain.0, &plain.2).iter().all(|found| !matches!(
                    found.form,
                    UndecidedForm::ConventionLawUnread(_) | UndecidedForm::ConstructorLawUnread(_)
                )),
                "{context}"
            );
        }
    }
}

/// `c`'s written assoc law, in kompile's form (kk:t406-ctor-algebraic-attribute kore.txt:37).
const WRITTEN_ASSOC: &str = r"  axiom{R} \equals{SortS{}, R}(c{}(c{}(K1:SortS{}, K2:SortS{}), K3:SortS{}), c{}(K1:SortS{}, c{}(K2:SortS{}, K3:SortS{}))) [assoc{}()]";

/// `c`'s written idem law, in kompile's form (kk:t406-ctor-algebraic-attribute kore.txt:40).
const WRITTEN_IDEM: &str =
    r"  axiom{R} \equals{SortS{}, R}(c{}(K:SortS{}, K:SortS{}), K:SortS{}) [idem{}()]";

/// `c` one element at every argument (F1), as kompile writes it for a functional production.
const C_ONE_VALUE: &str = r"  axiom{R} \exists{R}(V:SortS{}, \equals{SortS{}, R}(V:SortS{}, c{}(X1:SortS{}, X2:SortS{}))) []";

/// `c` one way (F3), which kompile writes for no symbol whose assoc, comm or idem law it writes
/// (kk:t406-ctor-algebraic-attribute [ruling.kore] (2)).
const C_ONE_WAY: &str = r"  axiom{} \implies{SortS{}}(\and{SortS{}}(c{}(X1:SortS{}, X2:SortS{}), c{}(Y1:SortS{}, Y2:SortS{})), c{}(\and{SortS{}}(X1:SortS{}, Y1:SortS{}), \and{SortS{}}(X2:SortS{}, Y2:SortS{}))) []";

/// `a` and `b` apart (F2), as kompile writes it for two constructors of one sort.
const A_B_APART: &str = r"  axiom{} \not{SortS{}}(\and{SortS{}}(a{}(), b{}())) []";

/// `c` apart from `a` (F2), which kompile writes for no symbol whose law it writes.
const C_A_APART: &str =
    r"  axiom{} \not{SortS{}}(\and{SortS{}}(c{}(X1:SortS{}, X2:SortS{}), a{}())) []";

/// The law forms (`convention-law-unread`, `constructor-law-unread`,
/// `written-law-meets-no-confusion`) of the text's sentences.
fn law_forms(inputs: &(String, String, String)) -> Vec<UndecidedSentence> {
    found(&inputs.0, &inputs.2)
        .into_iter()
        .filter(|found| {
            matches!(
                found.form,
                UndecidedForm::ConventionLawUnread(_)
                    | UndecidedForm::ConstructorLawUnread(_)
                    | UndecidedForm::WrittenLawMeetsNoConfusion(_)
            )
        })
        .collect()
}

/// For each written law at `c`, no constructor: the law, the declaration's attributes kompile
/// writes beside it (kk:t406-ctor-algebraic-attribute [ruling.kore] (1): `functional{}()`, and
/// `idem{}()` for idem), the sentences kompile writes beside it (`c`'s and `a`'s and `b`'s one
/// value, `a` and `b` apart), the no-confusion sentence it never writes that meets the law, and
/// the meeting the form's sentence names.
fn written_law_cases() -> [(
    ConventionLaw,
    &'static str,
    String,
    &'static str,
    &'static str,
); 3] {
    let meeting = "c written one way and a and b written apart, each written one value";
    [
        (
            ConventionLaw::Comm,
            "functional{}()",
            format!("{WRITTEN_COMM}\n{C_ONE_VALUE}\n{A_B_APART}"),
            C_ONE_WAY,
            meeting,
        ),
        (
            ConventionLaw::Assoc,
            "functional{}()",
            format!("{WRITTEN_ASSOC}\n{C_ONE_VALUE}\n{A_B_APART}"),
            C_ONE_WAY,
            meeting,
        ),
        (
            ConventionLaw::Idem,
            "functional{}(), idem{}()",
            format!("{WRITTEN_IDEM}\n{C_ONE_VALUE}\n{A_B_APART}"),
            C_A_APART,
            "c written apart from a, written one value",
        ),
    ]
}

/// A written law at a symbol no `constructor{}()` marks, beside written no-confusion sentences it
/// meets (`written-law-meets-no-confusion`, lane T406CONV-3, a8 2026-12-04). `c` is one element
/// at every argument and `a`, `b` are one element each and written apart: with `c` written one
/// way, the comm law gives `c(a, b) = c(b, a)`, one element in `c(a ∧ b, b ∧ a)`, empty; the
/// assoc law gives `c(a, b) = a` and `c(a, b) = b`; with `c` written apart from `a`, the idem law
/// puts `a`'s element `c(a, a)` in `c`'s image. No model, and no check meets the law with those
/// sentences, so every answer that presumes one refuses in both modes, naming the law and the
/// meeting; the cause: without the whole-text step the run answers the final `b`, which no model
/// supports (on main before this form, `Finals([b])`).
#[test]
fn a_written_law_meeting_written_no_confusion_answers_its_ticket() {
    for law in ConventionLaw::ALL {
        let form = UndecidedForm::WrittenLawMeetsNoConfusion(law);
        assert!(form.refuses(), "{law:?}");
        assert_eq!(form.ticket(), tickets::UNREAD_CONVENTION_LAW, "{law:?}");
        assert_eq!(form.name(), "written-law-meets-no-confusion", "{law:?}");
    }
    for (law, attributes, kompiled, meets, meeting) in written_law_cases() {
        let key = law.key();
        // With the declaration's attribute (or, for idem, without it): the law stays written,
        // so `convention-law-unread` is not found either way.
        let other = if law == ConventionLaw::Idem {
            "functional{}()".to_owned()
        } else {
            format!("functional{{}}(), {key}{{}}()")
        };
        for attributes in [attributes.to_owned(), other] {
            let inputs = convention_inputs(&attributes, &format!("{kompiled}\n{meets}"));
            let context = format!("{key} at [{attributes}]");
            let form = UndecidedForm::WrittenLawMeetsNoConfusion(law);
            refuses_inputs(&context, &inputs, form, tickets::UNREAD_CONVENTION_LAW);
            assert_eq!(
                law_forms(&inputs),
                [UndecidedSentence {
                    form,
                    sentence: format!("the written {key} law of c, met by no check with {meeting}"),
                }],
                "{context}"
            );
        }
    }
}

/// The written comm or assoc law at `c`, no constructor, with `c` one value and one way, beside
/// `a` and `b` declared `constructor{}()` and written apart by no sentence (lane T406CONV-4, a8
/// 2026-12-04). No sentence equates an `a`-term or a `b`-term with another term, and neither is
/// an overload family's member, so `constructor{}()` states them apart under every reading of
/// kk:t396-ctor-attribute-alone (its reason (4), "Where no sentence stands against it, it
/// holds"; (11)): the meeting of [`a_written_law_meeting_written_no_confusion_answers_its_ticket`]
/// holds, and the text has no model. So every answer that presumes one refuses in both modes,
/// recording no reading, never the run's final `b` (on main before this lane the default answer
/// was `Finals([b])`, a value against a no-model end; the unrefused strict run stops at
/// functional-attribute-meaning with constructor-term-value-count, kept after the refusal). The
/// cause: without the whole-text step the default run gives finals (`refuses_inputs`).
#[test]
fn constructors_apart_by_their_attribute_meet_a_written_law() {
    for (law, written) in [
        (ConventionLaw::Comm, WRITTEN_COMM),
        (ConventionLaw::Assoc, WRITTEN_ASSOC),
    ] {
        let key = law.key();
        let facts = format!("{written}\n{C_ONE_VALUE}\n{C_ONE_WAY}");
        let inputs = convention_inputs("functional{}()", &facts);
        let form = UndecidedForm::WrittenLawMeetsNoConfusion(law);
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let refused = record(&inputs, mode);
            assert!(refused.readings.is_empty(), "{key} {mode:?}: {refused:?}");
        }
        refuses_inputs(key, &inputs, form, tickets::UNREAD_CONVENTION_LAW);
        assert_eq!(
            law_forms(&inputs),
            [UndecidedSentence {
                form,
                sentence: format!(
                    "the written {key} law of c, met by no check with c written one way and a \
                     and b apart by constructor{{}}() under every reading \
                     (kk:t396-ctor-attribute-alone (4)), each written one value"
                ),
            }],
            "{key}"
        );
    }
}

/// The contrasts of [`a_written_law_meeting_written_no_confusion_answers_its_ticket`], each a
/// text with a model, which differs from a refused one in the cause alone.
///
/// - What kompile writes for a production with assoc, comm or idem (kk:t406-ctor-algebraic-
///   attribute [ruling.kore] (1)-(2): no `constructor{}()`, no no-confusion sentence of the
///   symbol), beside two constructors written apart: no form, no refusing sentence, and the run's
///   final stands. Kompile writes no no-confusion sentence of such a symbol, so the form never
///   holds of a kompiled production. Adding the one sentence kompile never writes (`c` one way,
///   or `c` apart from `a`) finds the form.
/// - `c` one way with no pair written apart: models exist (one element, every symbol denoting
///   it), so not this form; with the pair written apart the form is found. `a` and `b` carry no
///   `constructor{}()` here, so no reading of that attribute holds them apart either. The text
///   refuses all the same, by `written-law-meets-spelling` (lane ACNOMODEL): one way beside the
///   law meets it wherever two operands are apart, which no check asks.
#[test]
fn a_written_law_without_the_no_confusion_it_meets_is_no_form() {
    for (law, attributes, kompiled, meets, _) in written_law_cases() {
        let key = law.key();
        let inputs = convention_inputs(attributes, &kompiled);
        assert!(law_forms(&inputs).is_empty(), "{key}");
        let refused: Vec<UndecidedSentence> = found(&inputs.0, &inputs.2)
            .into_iter()
            .filter(|found| found.form.refuses())
            .collect();
        assert!(refused.is_empty(), "{key}: {refused:?}");
        let answer = record(&inputs, ReadingModeArg::Default).answer;
        assert!(
            matches!(answer, DirectAnswer::Finals(_)),
            "{key}: {answer:?}"
        );
        let met = convention_inputs(attributes, &format!("{kompiled}\n{meets}"));
        assert!(
            law_forms(&met)
                .iter()
                .any(|found| found.form == UndecidedForm::WrittenLawMeetsNoConfusion(law)),
            "{key}"
        );
    }
    for (law, written) in [
        (ConventionLaw::Comm, WRITTEN_COMM),
        (ConventionLaw::Assoc, WRITTEN_ASSOC),
    ] {
        let key = law.key();
        let alone = format!("{written}\n{C_ONE_VALUE}\n{C_ONE_WAY}");
        let inputs = convention_inputs_with("functional{}()", "functional{}()", &alone);
        assert!(law_forms(&inputs).is_empty(), "{key}");
        // Moved: the final stood here (cause: ACNOMODEL). The meeting above is not found, but `c`
        // one way beside its law is a sentence read as written that the law's other spellings
        // may contradict (`written-law-meets-spelling`): no check establishes the model, so the
        // answer refuses, in both modes.
        refuses_inputs(
            key,
            &inputs,
            UndecidedForm::WrittenLawMeetsSpelling(law, LawSpelling::OneWay),
            tickets::UNREAD_CONVENTION_LAW,
        );
        let apart = convention_inputs_with(
            "functional{}()",
            "functional{}()",
            &format!("{alone}\n{A_B_APART}"),
        );
        assert_eq!(
            law_forms(&apart)
                .into_iter()
                .map(|found| found.form)
                .collect::<Vec<_>>(),
            [UndecidedForm::WrittenLawMeetsNoConfusion(law)],
            "{key}"
        );
    }
}

/// `first : S -> S`, a function, with the equation `first(c(X, B)) = X` written as kompile writes
/// a function rule's: its argument bound by a membership.
const FIRST_OF_C: &str = r"  symbol first{}(SortS{}) : SortS{} [function{}()]
  axiom{R} \implies{R} (\and{R} (\top{R}(), \and{R} (\in{SortS{}, R} (X0:SortS{}, c{}(X:SortS{}, B:SortS{})), \top{R}())), \equals{SortS{}, R} (first{}(X0:SortS{}), \and{SortS{}} (X:SortS{}, \top{SortS{}}()))) []";

/// The forms `written-law-meets-spelling` of the text's sentences.
fn spelling_forms(inputs: &(String, String, String)) -> Vec<UndecidedSentence> {
    found(&inputs.0, &inputs.2)
        .into_iter()
        .filter(|found| matches!(found.form, UndecidedForm::WrittenLawMeetsSpelling(..)))
        .collect()
}

/// The control of lane ACNOMODEL (KCore's ruling of 2026-12-04): an equation over a written comm
/// law. `first(c(X, B)) = X` beside `c(X, Y) = c(Y, X)`, `c` one element at every argument and
/// `a`, `b` one element each and written apart: `first(c(a, b))` is `a` by the equation's instance
/// at `c(a, b)` and `b` by its instance at `c(b, a)`, one element, so `a = b`, and the text has no
/// model under every reading. The backend matches the equation by identity, at `c(a, b)` alone:
/// without the whole-text step the run from `first(c(a, b))` evaluates it to `a` and answers its
/// final `b` (`refuses_inputs`'s cause), a value no model supports. The law's other spelling
/// meets the equation by no check, so every answer refuses, in both modes, naming the law and the
/// equation. The same for the written assoc law, at which `first(c(c(a, b), a))` is `c(a, b)` by
/// one spelling and `a` by the other (not shown to leave no model: the form refuses where the
/// meeting may, an AC-invariance check being the precision ticket).
#[test]
fn an_equation_over_a_written_algebraic_law_answers_its_ticket() {
    for law in [ConventionLaw::Assoc, ConventionLaw::Comm] {
        for spelling in [
            LawSpelling::Injective,
            LawSpelling::OneWay,
            LawSpelling::Equation,
        ] {
            let form = UndecidedForm::WrittenLawMeetsSpelling(law, spelling);
            assert!(form.refuses(), "{law:?} {spelling:?}");
            assert_eq!(form.ticket(), tickets::UNREAD_CONVENTION_LAW);
            assert_eq!(form.name(), "written-law-meets-spelling");
        }
    }
    for (law, written) in [
        (ConventionLaw::Comm, WRITTEN_COMM),
        (ConventionLaw::Assoc, WRITTEN_ASSOC),
    ] {
        let key = law.key();
        let mut inputs = convention_inputs(
            "functional{}()",
            &format!("{written}\n{C_ONE_VALUE}\n{A_B_APART}\n{FIRST_OF_C}"),
        );
        inputs.1 = "first{}(c{}(a{}(), b{}()))\n".to_owned();
        refuses_inputs(
            key,
            &inputs,
            UndecidedForm::WrittenLawMeetsSpelling(law, LawSpelling::Equation),
            tickets::UNREAD_CONVENTION_LAW,
        );
        let laws = spelling_forms(&inputs);
        assert_eq!(laws.len(), 1, "{key}: {laws:?}");
        assert!(
            laws[0].sentence.starts_with(&format!(
                "the written {key} law of c, which gives an application of it other spellings, \
                 met by no check with the equation "
            )) && laws[0]
                .sentence
                .ends_with(" whose left side applies c, read as written"),
            "{key}: {laws:?}"
        );
        assert!(law_forms(&inputs).is_empty(), "{key}");
    }
    // An equation headed by the symbol itself: `c(X0, X1) = X0` at `c` declared `function{}()`
    // gives `c(a, b)` the value `a` and `c(b, a)` the value `b`, one element by the comm law.
    let headed = r"  axiom{R} \implies{R} (\and{R} (\top{R}(), \and{R} (\in{SortS{}, R} (X0:SortS{}, V0:SortS{}), \and{R} (\in{SortS{}, R} (X1:SortS{}, V1:SortS{}), \top{R}()))), \equals{SortS{}, R} (c{}(X0:SortS{}, X1:SortS{}), \and{SortS{}} (V0:SortS{}, \top{SortS{}}()))) []";
    let mut inputs = convention_inputs(
        "function{}()",
        &format!("{WRITTEN_COMM}\n{A_B_APART}\n{headed}"),
    );
    inputs.1 = "c{}(a{}(), b{}())\n".to_owned();
    refuses_inputs(
        "headed by c",
        &inputs,
        UndecidedForm::WrittenLawMeetsSpelling(ConventionLaw::Comm, LawSpelling::Equation),
        tickets::UNREAD_CONVENTION_LAW,
    );
}

/// The other two sentences of `written-law-meets-spelling`, each beside the written comm law
/// (with `c` one element at every argument, as kompile writes for a functional production, and
/// no pair written apart, so `written-law-meets-no-confusion` is not found): `injective{}()` at
/// `c`, which kk:t493-injective-attribute-alone's reading injectivity-axiom reads as `c` one way
/// (its readings part whether the text has a model, and the whole-text forms record none); and
/// a written sentence stating `c` one way. Each refuses in both modes; without the whole-text
/// step the run answers the final `b`.
#[test]
fn injectivity_beside_a_written_algebraic_law_answers_its_ticket() {
    for (spelling, attributes, extra) in [
        (
            LawSpelling::Injective,
            "functional{}(), injective{}()",
            String::new(),
        ),
        (LawSpelling::OneWay, "functional{}()", C_ONE_WAY.to_owned()),
    ] {
        let inputs = convention_inputs_with(
            "functional{}()",
            attributes,
            &format!("{WRITTEN_COMM}\n{C_ONE_VALUE}\n{extra}"),
        );
        let form = UndecidedForm::WrittenLawMeetsSpelling(ConventionLaw::Comm, spelling);
        refuses_inputs(
            spelling.name(),
            &inputs,
            form,
            tickets::UNREAD_CONVENTION_LAW,
        );
        assert_eq!(
            spelling_forms(&inputs)
                .into_iter()
                .map(|found| found.form)
                .collect::<Vec<_>>(),
            [form],
            "{spelling:?}"
        );
    }
}

/// The contrasts of [`an_equation_over_a_written_algebraic_law_answers_its_ticket`], each beside
/// the written comm law, where the backend's identity reading of `c`'s pairs is sound: a rewrite
/// rule whose left side applies `c` (an undecided match there halts or branches the run, never
/// fails), an equation whose right side alone applies it (it states a value of its left side,
/// whatever term spells it), and a written no-confusion sentence between `c` and `a` (the law
/// relates `c`'s applications to applications of `c` alone). No form is found and the run's
/// final stands. The idem law, which equates an application with an operand, is not this
/// form's.
#[test]
fn an_algebraic_law_beside_sentences_it_does_not_meet_keeps_the_run() {
    let rule = r"  axiom{} \rewrites{SortS{}}(c{}(X:SortS{}, Y:SortS{}), X:SortS{}) []";
    let right = r"  symbol twice{}(SortS{}) : SortS{} [function{}()]
  axiom{R} \implies{R} (\and{R} (\top{R}(), \and{R} (\in{SortS{}, R} (X0:SortS{}, X:SortS{}), \top{R}())), \equals{SortS{}, R} (twice{}(X0:SortS{}), \and{SortS{}} (c{}(X:SortS{}, X:SortS{}), \top{SortS{}}()))) []";
    for (context, extra) in [
        ("rewrite rule", rule),
        ("right side", right),
        ("apart from a", C_A_APART),
    ] {
        let inputs = convention_inputs_with(
            "functional{}()",
            "functional{}()",
            &format!("{WRITTEN_COMM}\n{C_ONE_VALUE}\n{extra}"),
        );
        let refused: Vec<UndecidedSentence> = found(&inputs.0, &inputs.2)
            .into_iter()
            .filter(|found| found.form.refuses())
            .collect();
        assert!(refused.is_empty(), "{context}: {refused:?}");
        // The rule meets the final `b` undecided (`b` is no application of `c` by any written
        // sentence), so that run may halt; the text is not refused.
        if context != "rewrite rule" {
            let answer = record(&inputs, ReadingModeArg::Default).answer;
            assert!(
                matches!(answer, DirectAnswer::Finals(_)),
                "{context}: {answer:?}"
            );
        }
    }
    let idem = convention_inputs(
        "functional{}(), idem{}()",
        &format!("{WRITTEN_IDEM}\n{C_ONE_VALUE}\n{FIRST_OF_C}"),
    );
    assert!(spelling_forms(&idem).is_empty());
}

/// A map binding one key twice is the application of its concatenation symbol to two maps that
/// share the key, which MAP.concat's hook gives no value (kk:t36-map-concat, settled); where a
/// written sentence states that concatenation exactly one element at every argument, no subset
/// of the carrier is both, and the text has no model in either mode
/// (kk:t836-written-facts-no-denotation (c), its hook form; control c4257). The cause: c62, the
/// same text without the written sentence, keeps its run's empty finals.
///
/// The entries are end.toml's, t836 alone: the record carries the fact that states the one value
/// (a written sentence, not `function{}()` with `total{}()`) and the hook as the no value, so
/// neither kk:t465 nor kk:t190 is named. Before, every ground `total` record named t190.
#[test]
fn a_repeated_map_key_against_a_written_one_value_sentence_has_no_model() {
    const WRITTEN: &str = "c4257-h2none6-t36-map-concat-shared-written-one-value";
    let written = control(WRITTEN);
    let unwritten = control("c62-c1-map-concat-shared");
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let answer = record(&written, mode).answer;
        assert_eq!(
            no_model_ids(&answer),
            Some(end_no_model(WRITTEN)),
            "c4257 in {mode:?}: {answer:?}"
        );
        let answer = record(&unwritten, mode).answer;
        assert!(
            matches!(&answer, DirectAnswer::Finals(finals) if finals.is_empty()),
            "c62 in {mode:?}: {answer:?}"
        );
    }
}

/// c4464: `f` carries `function{}()` and `functional{}()` and no sentence states its one value;
/// its one equation states `f(a)` the empty set (kk:t128-eq-rhs-bottom). Under the default
/// reading `functional-axiom` of kk:t397-functional-attribute-alone, `f(a)` is one element too,
/// and no set is both: a default run records the reading and answers no model; under the other
/// reading `f(a)` is only empty, so the end is open on t397 and a strict run stops at its
/// parameter (end.toml's `[[end]] open`). Before, the claim was not checked at a symbol whose
/// one value rests on `functional{}()` alone, and both modes gave the empty finals, the strict
/// one deciding t397 silently. The cause: the same text without `functional{}()` claims no one
/// value, and keeps the empty finals in both modes, with no reading.
///
/// The default answer names end.toml's `[default_end]`, t836 alone (KCore's ruling of
/// 2026-12-04: `functional{}()` alone is t836 (c) under the recorded reading; t397, unsettled,
/// is no id of the nomodel). Before, every ground `total` record named t190.
#[test]
fn an_empty_equation_against_a_functional_attribute_alone_rests_on_t397() {
    const CONTROL: &str = "c4464-singlesb2-t836-c-functional-attribute";
    const FUNCTIONAL_AXIOM: &str = "kk:t397-functional-attribute-alone#functional-axiom";
    let inputs = control(CONTROL);
    let default = record(&inputs, ReadingModeArg::Default);
    assert_eq!(
        no_model_ids(&default.answer),
        ids(&[T836]),
        "{:?}",
        default.answer
    );
    assert!(
        default
            .readings
            .iter()
            .any(|reading| reading == FUNCTIONAL_AXIOM),
        "{:?}",
        default.readings
    );
    match record(&inputs, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{cause}");
            assert!(cause.contains("functional-attribute-meaning"), "{cause}");
        }
        other => panic!("{other:?}"),
    }
    let unclaimed = edited(CONTROL, |definition| {
        for module in &mut definition.modules {
            for sentence in &mut module.sentences {
                if let Sentence::SymbolDeclaration {
                    symbol, attributes, ..
                } = sentence
                    && symbol.name == "Lblf"
                {
                    attributes.0.retain(|attribute| {
                        !matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == "functional")
                    });
                }
            }
        }
    });
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = record(&unclaimed, mode);
        assert!(
            matches!(&record.answer, DirectAnswer::Finals(finals) if finals.is_empty())
                && record.readings.is_empty(),
            "without functional{{}}() in {mode:?}: {record:?}"
        );
    }
}

/// The text of module `FUNCTIONAL-ALONE` in which `symbol`, whose one value rests on
/// `functional{}()` alone when `functional` is that attribute (and on nothing when it is empty),
/// reaches the empty set at `0` by its own route, with nothing else in the text making a claim:
///
/// - `Lbllog2`, hooked `INT.log2`, whose hook gives `log2(0)` no value (`domains.md`: `log2Int`
///   is undefined off the positive integers), and which has no equation;
/// - `Lblf`, whose one equation states `f(X) = plog2(X)` with `plog2` the same hook as a partial
///   function, so `f(0)`'s result reaches an undefined hook application;
/// - `Lblg`, whose one equation states `g(X) = h(X)`, with `h` a partial function whose one
///   equation states `h(X)` the empty set (kk:t128-eq-rhs-bottom), so `g(0)`'s result is found
///   `\bottom` a step after `g`'s equation;
/// - `Lblt`, declared `total{}()` beside `function{}()`, whose one equation states
///   `t(X) = g(X)`, with `g` and `h` as for `Lblg`: here a stated claim is made too;
/// - `Lbltlog2`, declared so, whose one equation states `tlog2(X) = log2(X)`, with `log2` as for
///   `Lbllog2`;
/// - `Lbltg`, declared so, whose one equation states `tg(X) = g(X)`, with `g`'s own one equation
///   stating `g(X)` the empty set.
///
/// No sentence states the one value of any symbol.
fn functional_alone_route(symbol: &str, functional: &str) -> String {
    let equation = |left: &str, right: &str| {
        format!(
            "  axiom{{R}} \\implies{{R}} (\\and{{R}} (\\top{{R}} (), \\and{{R}} (\\in{{SortInt{{}}, R}} (X0:SortInt{{}}, VarX:SortInt{{}}), \\top{{R}} ())), \\equals{{SortInt{{}}, R}} ({left}{{}}(X0:SortInt{{}}), \\and{{SortInt{{}}}} ({right}, \\top{{SortInt{{}}}} ()))) []\n"
        )
    };
    let declaration = |name: &str, attributes: &str| {
        format!("  symbol {name}{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(){attributes}]\n")
    };
    let hooked = |name: &str, attributes: &str| {
        format!(
            "  hooked-symbol {name}{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(){attributes}, hook{{}}(\"INT.log2\")]\n"
        )
    };
    let sentences = match symbol {
        "Lbllog2" => hooked("Lbllog2", functional),
        "Lblf" => [
            hooked("Lblplog2", ""),
            declaration("Lblf", functional),
            equation("Lblf", "Lblplog2{}(VarX:SortInt{})"),
        ]
        .concat(),
        "Lblg" => [
            declaration("Lblh", ""),
            declaration("Lblg", functional),
            equation("Lblg", "Lblh{}(VarX:SortInt{})"),
            equation("Lblh", "\\bottom{SortInt{}} ()"),
        ]
        .concat(),
        "Lblt" => [
            declaration("Lblh", ""),
            declaration("Lblg", functional),
            declaration("Lblt", ", total{}()"),
            equation("Lblt", "Lblg{}(VarX:SortInt{})"),
            equation("Lblg", "Lblh{}(VarX:SortInt{})"),
            equation("Lblh", "\\bottom{SortInt{}} ()"),
        ]
        .concat(),
        "Lbltlog2" => [
            hooked("Lbllog2", functional),
            declaration("Lbltlog2", ", total{}()"),
            equation("Lbltlog2", "Lbllog2{}(VarX:SortInt{})"),
        ]
        .concat(),
        "Lbltg" => [
            declaration("Lblg", functional),
            declaration("Lbltg", ", total{}()"),
            equation("Lbltg", "Lblg{}(VarX:SortInt{})"),
            equation("Lblg", "\\bottom{SortInt{}} ()"),
        ]
        .concat(),
        other => panic!("no route for {other}"),
    };
    format!(
        "[]\nmodule FUNCTIONAL-ALONE\n  hooked-sort SortInt{{}} [hook{{}}(\"INT.Int\")]\n  sort SortS{{}} []\n  symbol Lblk{{}}(SortInt{{}}) : SortS{{}} []\n{sentences}endmodule []\n"
    )
}

/// The start `k(symbol(at))` in [`functional_alone_route`]'s text for `symbol`, with
/// `functional{}()` or without it.
fn functional_alone_inputs(symbol: &str, functional: bool, at: &str) -> (String, String, String) {
    (
        functional_alone_route(symbol, if functional { ", functional{}()" } else { "" }),
        format!("Lblk{{}}({symbol}{{}}(\\dv{{SortInt{{}}}}(\"{at}\")))"),
        "FUNCTIONAL-ALONE".to_owned(),
    )
}

/// `symbol`'s route of [`functional_alone_route`] at `0` is c4464's text by another road: under
/// the default reading `functional-axiom` of kk:t397-functional-attribute-alone the application
/// is one element and the empty set, which no set is, so a default run records the reading and
/// answers no model; under the other it is only empty, so the end is open on t397 and a strict
/// run stops at its parameter. The cause: the same text without `functional{}()` claims no one
/// value and keeps the empty finals in both modes, with no reading.
fn empty_functional_attribute_alone_rests_on_t397(symbol: &str) {
    const FUNCTIONAL_AXIOM: &str = "kk:t397-functional-attribute-alone#functional-axiom";
    let inputs = functional_alone_inputs(symbol, true, "0");
    let default = record(&inputs, ReadingModeArg::Default);
    assert!(
        no_model_ids(&default.answer) == ids(&[T836])
            && default
                .readings
                .iter()
                .any(|reading| reading == FUNCTIONAL_AXIOM),
        "{symbol} in Default: {default:?}"
    );
    match record(&inputs, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{symbol}: {cause}");
            assert!(
                cause.contains("functional-attribute-meaning"),
                "{symbol}: {cause}"
            );
        }
        other => panic!("{symbol} in Strict: {other:?}"),
    }
    let inputs = functional_alone_inputs(symbol, false, "0");
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = record(&inputs, mode);
        assert!(
            matches!(&record.answer, DirectAnswer::Finals(finals) if finals.is_empty())
                && record.readings.is_empty(),
            "{symbol} without functional{{}}() in {mode:?}: {record:?}"
        );
    }
}

/// `k(symbol(1))` gives the finals `k(0)` in both modes and records no reading: its one value is
/// used by no step, so the end rests on no reading of kk:t397.
fn functional_attribute_alone_value_rests_on_nothing(symbol: &str) {
    let inputs = functional_alone_inputs(symbol, true, "1");
    let expected = vec![parse_pattern(r#"Lblk{}(\dv{SortInt{}}("0"))"#).unwrap()];
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = record(&inputs, mode);
        assert!(
            record.answer == DirectAnswer::Finals(expected.clone()) && record.readings.is_empty(),
            "{symbol}(1) in {mode:?}: {record:?}"
        );
    }
}

/// A hooked symbol whose one value rests on `functional{}()` alone, whose hook gives
/// `log2(0)` no value. Before, the claim was not checked at such a hooked symbol, and the hook's
/// record asked the reading before the step's dependence was read: a default run answered
/// "possibly no model", and a strict one gave the empty finals, deciding t397 silently.
#[test]
fn an_empty_hook_against_a_functional_attribute_alone_rests_on_t397() {
    empty_functional_attribute_alone_rests_on_t397("Lbllog2");
    functional_attribute_alone_value_rests_on_nothing("Lbllog2");
}

/// An equation's result that reaches `\bottom` a step after the equation, at an undefined hook
/// application (`f`) or at an equation's own empty right side (`g`). Before, the lineage asked
/// the reading where it took the equation's step, before the work's dependence was read when
/// the record was made: a default run answered "possibly no model", and a strict one gave the
/// empty finals, deciding t397 silently; and at `f(1)`, whose value rests on no reading, a
/// default run recorded the reading and a strict one stopped at it.
#[test]
fn an_empty_result_against_a_functional_attribute_alone_rests_on_t397() {
    for symbol in ["Lblf", "Lblg"] {
        empty_functional_attribute_alone_rests_on_t397(symbol);
    }
    functional_attribute_alone_value_rests_on_nothing("Lblf");
}

/// A symbol declared `total{}()` reaches `\bottom` at `0` through a symbol whose one value rests
/// on `functional{}()` alone, by each route: `t(0)` a step after `g`'s equation, `tlog2(0)` at
/// `log2`'s hook, `tg(0)` at `g`'s own empty equation. The `total` claim is contradicted in
/// every reading of kk:t397-functional-attribute-alone, so both modes answer no model and
/// record no reading, as they do where the inner symbol carries no `functional{}()`. Without
/// the `total` step the end rests on the reading
/// ([`an_empty_result_against_a_functional_attribute_alone_rests_on_t397`]).
///
/// The one value is `function{}()` with `total{}()` alone, no written sentence and no
/// `functional{}()` at the `total` symbol, and the no value is a term its result reached, no
/// `ensures`: the answer names kk:t465-total-with-function alone (KCore's ruling of
/// 2026-12-04), the control of [`the_entries_of_a_refuted_ensures_are_t190_beside_the_fact`].
#[test]
fn a_stated_claim_before_a_functional_attribute_alone_rests_on_no_reading() {
    let mut wrong = Vec::new();
    for symbol in ["Lblt", "Lbltlog2", "Lbltg"] {
        for functional in [true, false] {
            let inputs = functional_alone_inputs(symbol, functional, "0");
            for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
                let record = record(&inputs, mode);
                if no_model_ids(&record.answer) != ids(&[T465]) || !record.readings.is_empty() {
                    wrong.push(format!(
                        "{symbol}(0) with functional{{}}() {functional} in {mode:?}: {:?} {:?}",
                        record.answer, record.readings
                    ));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// The text of module `ENSURES-FACTS`: `f : Int -> Int`, declared `function{}()` with
/// `attributes` after it, a written one-value sentence `\exists Val. Val = f(K0)` where `written`,
/// and one equation `f(X) = right` conjoined with `ensures`; the start `k(f(-1))`.
fn ensures_facts_inputs(
    attributes: &str,
    written: bool,
    right: &str,
    ensures: &str,
) -> (String, String, String) {
    let existence = if written {
        "  axiom{R} \\exists{R} (Val:SortInt{}, \\equals{SortInt{}, R} (Val:SortInt{}, Lblf{}(K0:SortInt{}))) []\n"
    } else {
        ""
    };
    (
        format!(
            "[]\nmodule ENSURES-FACTS\n  hooked-sort SortInt{{}} [hook{{}}(\"INT.Int\")]\n  hooked-sort SortBool{{}} [hook{{}}(\"BOOL.Bool\")]\n  sort SortS{{}} []\n  symbol Lblk{{}}(SortInt{{}}) : SortS{{}} []\n  hooked-symbol Lblge{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}} [function{{}}(), hook{{}}(\"INT.ge\")]\n  symbol Lblf{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(){attributes}]\n{existence}  axiom{{R}} \\implies{{R}} (\\and{{R}} (\\top{{R}} (), \\and{{R}} (\\in{{SortInt{{}}, R}} (X0:SortInt{{}}, VarX:SortInt{{}}), \\top{{R}} ())), \\equals{{SortInt{{}}, R}} (Lblf{{}}(X0:SortInt{{}}), \\and{{SortInt{{}}}} ({right}, {ensures}))) []\nendmodule []\n"
        ),
        "Lblk{}(Lblf{}(\\dv{SortInt{}}(\"-1\")))".to_owned(),
        "ENSURES-FACTS".to_owned(),
    )
}

/// An equation whose `ensures` (`X >=Int 0`) is false at `-1` gives `f(-1)` no value
/// (kk:t15-eq-ensures), against a fact that states it one: the text has no model by
/// kk:t190-eq-ens-total for the equation's no value and by the fact's entry beside it, t836 (c)
/// for a written one-value sentence ({t190, t836}), t465 for `function{}()` with `total{}()`
/// alone ({t190, t465}) (KCore's NOMODELSET rulings of 2026-12-04, the union per stated fact).
/// The contrasts differ in one cause each: a `\bottom` right side in place of the `ensures` is
/// no `ensures`, so t190 is not named ({t836}; {t465}, as
/// [`a_stated_claim_before_a_functional_attribute_alone_rests_on_no_reading`]); and with no fact
/// stating a one value the application is only empty, and the run gives the empty finals.
#[test]
fn the_entries_of_a_refuted_ensures_are_t190_beside_the_fact() {
    const ENSURES: &str = "\\equals{SortBool{}, SortInt{}} (Lblge{}(VarX:SortInt{}, \\dv{SortInt{}}(\"0\")), \\dv{SortBool{}}(\"true\"))";
    const VALUE: &str = "VarX:SortInt{}";
    const EMPTY: &str = "\\bottom{SortInt{}} ()";
    const NO_ENSURES: &str = "\\top{SortInt{}} ()";
    let mut wrong = Vec::new();
    for ((attributes, written, right, ensures), expected) in [
        (("", true, VALUE, ENSURES), ids(&[T190, T836])),
        (("", true, EMPTY, NO_ENSURES), ids(&[T836])),
        ((", total{}()", false, VALUE, ENSURES), ids(&[T190, T465])),
        ((", total{}()", false, EMPTY, NO_ENSURES), ids(&[T465])),
    ] {
        let inputs = ensures_facts_inputs(attributes, written, right, ensures);
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let answer = record(&inputs, mode).answer;
            if no_model_ids(&answer) != expected {
                wrong.push(format!(
                    "{attributes:?}, written {written}, {right} in {mode:?}: {answer:?}"
                ));
            }
        }
    }
    let unstated = ensures_facts_inputs("", false, VALUE, ENSURES);
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let answer = record(&unstated, mode).answer;
        if !matches!(&answer, DirectAnswer::Finals(finals) if finals.is_empty()) {
            wrong.push(format!("no fact in {mode:?}: {answer:?}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// c4110: `chr`, hooked `STRING.chr`, declared `function{}()` with `total{}()` and stated one
/// value by a written sentence, whose hook gives `chr` no value off the code points
/// (kk:t174-chr-off-range, settled): `total{}()` beside `function{}()` and the written sentence
/// both state the one value, two reading-free routes of equal rank, so the answer is no model
/// named {t465, t836} in both modes (KCore's naming ruling, adopted by a8 2026-12-05, Q-K2), not
/// t190 (a hook's no value, no `ensures`). Moved: {t836} alone, end.toml's set, which is stale
/// under that ruling (for KRS). Before that, every ground `total` record named t190.
#[test]
fn a_hooked_total_with_a_written_sentence_names_t465_and_t836() {
    const CONTROL: &str = "c4110-chrrec-t174-chr-written-one-value";
    let inputs = control(CONTROL);
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let answer = record(&inputs, mode).answer;
        assert_eq!(
            no_model_ids(&answer),
            ids(&[
                "kk:t465-total-with-function",
                "kk:t836-written-facts-no-denotation"
            ]),
            "{mode:?}: {answer:?}"
        );
    }
}

/// c4465: two `owise` equations of `f`, of one number, both applying at `a`'s element, one with
/// `\bottom` as its right side and the other `b`, which a written one-value sentence makes one
/// element: `f(a)` is the empty set and one element, which no set is, so the text has no model in
/// both modes, by kk:t210-eq-several-owise and kk:t836-written-facts-no-denotation (a')
/// (end.toml's set). c180 is the same tie of two unmarked equations, whose end names t836 alone.
/// Before, an empty side was no tie the whole-text step read, and both gave the empty finals.
/// The cause ([`answers_no_model`]): without the whole-text step the runs give their finals.
#[test]
fn an_equation_tie_with_one_empty_side_has_no_model() {
    control_answers_no_model(
        "c4465-singlesb2-t210-owise-empty-tie",
        UndecidedForm::EquationTieApart,
    );
    control_answers_no_model(
        "c180-tie-empty-beside-value",
        UndecidedForm::EquationTieApart,
    );
}

/// The control of five constants at a sort hooked `BOOL.Bool`, each written one element, written
/// apart around a cycle a, b, c, d, e, a.
const APART_CYCLE: &str = "c2251-finfollow-apart-cycle-bool";

/// Whether `pattern` is `\not(\and(x(), y()))` of the constants `one` and `other`, in either
/// order.
fn constants_apart(pattern: &Pattern, one: &str, other: &str) -> bool {
    let Pattern::Not { argument, .. } = pattern else {
        return false;
    };
    let Pattern::And { arguments, .. } = argument.as_ref() else {
        return false;
    };
    let names: Vec<&str> = arguments
        .iter()
        .filter_map(|argument| match argument {
            Pattern::Application { symbol, .. } => Some(symbol.name.as_str()),
            _ => None,
        })
        .collect();
    names == [one, other] || names == [other, one]
}

/// Whether `pattern` is the one-value sentence of the constant `name`.
fn one_value_of(pattern: &Pattern, name: &str) -> bool {
    let Pattern::Exists { body, .. } = pattern else {
        return false;
    };
    matches!(body.as_ref(), Pattern::Equals { right, .. }
        if matches!(right.as_ref(), Pattern::Application { symbol, .. } if symbol.name == name))
}

/// Adds the written axiom `text` to the only module of `definition`.
fn add_axiom(definition: &mut Definition, text: &str) {
    let [module] = definition.modules.as_mut_slice() else {
        panic!("one module");
    };
    module.sentences.push(Sentence::Axiom {
        parameters: vec!["R".to_owned()],
        pattern: Box::new(parse_pattern(text).unwrap()),
        attributes: Attributes::default(),
    });
}

/// c2251 with the cycle cut to four: e's one-value sentence and its two apart sentences dropped,
/// d written apart from a; then the `extra` written axioms.
fn even_cycle(extra: &[&str]) -> (String, String, String) {
    edited(APART_CYCLE, |definition| {
        remove_axioms(definition, 3, |pattern| {
            one_value_of(pattern, "Lble")
                || constants_apart(pattern, "Lbld", "Lble")
                || constants_apart(pattern, "Lble", "Lbla")
        });
        add_axiom(
            definition,
            r"\not{SortB{}}(\and{SortB{}}(Lbld{}(), Lbla{}()))",
        );
        for text in extra {
            add_axiom(definition, text);
        }
    })
}

/// The inputs hold no sentence of the finite-carrier form, and give finals with no reading in
/// both modes.
fn carrier_finals_stand(context: &str, inputs: &(String, String, String)) {
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(
        sentences.decided_false.is_empty()
            && !sentences
                .undecided
                .iter()
                .any(|found| found.form == UndecidedForm::FiniteCarrierApart),
        "{context}: {sentences:?}"
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = record(inputs, mode);
        assert!(
            matches!(&record.answer, DirectAnswer::Finals(finals) if !finals.is_empty())
                && record.readings.is_empty(),
            "{context} in {mode:?}: {record:?}"
        );
    }
}

/// c2251: a sort hooked `BOOL.Bool` is exactly true and false (kk:t405-hook-attribute D), and
/// five constants each written one element and written apart around a cycle of five need a value
/// that changes at each of five steps and ends where it started: no model, in both modes, with
/// no reading (end.toml's set, t405 alone). Before, both modes answered go's finals. The cause:
/// the same constants apart around a cycle of four, two-coloured, keep their run; so does that
/// cycle with an unconditional equation axiom `a() = c()`, a merge of two constants on one side,
/// which the colouring meets. (A bare `\equals` axiom is no sentence the load runs.)
#[test]
fn an_odd_cycle_of_apart_constants_at_bool_has_no_model() {
    control_answers_no_model(APART_CYCLE, UndecidedForm::FiniteCarrierApart);
    carrier_finals_stand("the cycle of four", &even_cycle(&[]));
    carrier_finals_stand(
        "a = c on the cycle of four",
        &even_cycle(&[
            r"\implies{R}(\and{R}(\top{R}(), \top{R}()),\equals{SortB{}, R}(Lbla{}(), \and{SortB{}}(Lblc{}(), \top{SortB{}}())))",
        ]),
    );
}

/// The literals are vertices, each its value: on the cycle of four, a written true and c written
/// false put the two values on one side of an even path, a cycle of three with the literals'
/// own apartness, so the text has no model (t405 D: two values, distinct, and no other). The
/// cause: c written true too keeps the run.
#[test]
fn constants_written_at_bool_literals_are_coloured_by_them() {
    let entries = BTreeSet::from(["kk:t405-hook-attribute".to_owned()]);
    answers_no_model(
        "a true, c false",
        &even_cycle(&[
            r#"\implies{R}(\and{R}(\top{R}(), \top{R}()),\equals{SortB{}, R}(Lbla{}(), \and{SortB{}}(\dv{SortB{}}("true"), \top{SortB{}}())))"#,
            r#"\implies{R}(\and{R}(\top{R}(), \top{R}()),\equals{SortB{}, R}(Lblc{}(), \and{SortB{}}(\dv{SortB{}}("false"), \top{SortB{}}())))"#,
        ]),
        UndecidedForm::FiniteCarrierApart,
        &entries,
    );
    carrier_finals_stand(
        "a and c true",
        &even_cycle(&[
            r#"\implies{R}(\and{R}(\top{R}(), \top{R}()),\equals{SortB{}, R}(Lbla{}(), \and{SortB{}}(\dv{SortB{}}("true"), \top{SortB{}}())))"#,
            r#"\implies{R}(\and{R}(\top{R}(), \top{R}()),\equals{SortB{}, R}(Lblc{}(), \and{SortB{}}(\dv{SortB{}}("true"), \top{SortB{}}())))"#,
        ]),
    );
}

/// Where krust does not establish a colouring meets the written sentences, every answer that
/// presumes a model refuses with the form's ticket, in both modes, never the run's finals
/// (k-rust-a8's ruling, lane FINCARRIER): a written apart from e, which no written sentence makes
/// one element, a sentence the check does not read. The cause ([`refuses_inputs`]): the run
/// without the refusal gives its finals. Two constants written equal and written apart are
/// decided instead ([`a_class_written_equal_and_apart_has_no_model_at_any_sort`]).
#[test]
fn an_apart_graph_at_bool_not_decided_refuses_with_its_ticket() {
    assert_eq!(tickets::FINITE_APART, "KK-KRUST-L3-FINITE-APART");
    assert!(tickets::ALL.contains(&tickets::FINITE_APART));
    assert!(UndecidedForm::FiniteCarrierApart.refuses());
    refuses_inputs(
        "a apart from e",
        &even_cycle(&[r"\not{SortB{}}(\and{SortB{}}(Lbla{}(), Lble{}()))"]),
        UndecidedForm::FiniteCarrierApart,
        tickets::FINITE_APART,
    );
}

/// The unconditional equation axiom `a() = b()` at the plain sort of [`apart_class_text`].
const A_EQUATION_B: &str = r"\implies{R}(\and{R}(\top{R}(), \top{R}()), \equals{SortS{}, R}(Lbla{}(), \and{SortS{}}(Lblb{}(), \top{SortS{}}())))";

/// A text of two constants `a` and `b` of a plain sort `S` (no hook), each declared with
/// `attributes`, made one set by the written axiom `merge`, `one` written apart from `other`,
/// beside `b`'s one-value sentence where `one_value`; the start is `go`, of another sort, which
/// no rewrite axiom moves.
fn apart_class_text(
    attributes: &str,
    one_value: bool,
    merge: &str,
    (one, other): (&str, &str),
) -> (String, String, String) {
    let existence = if one_value {
        r"axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblb{}())) []"
    } else {
        ""
    };
    (
        format!(
            r"[]
module APART-CLASS
  sort SortS{{}} []
  sort SortP{{}} []
  symbol Lbla{{}}() : SortS{{}} [{attributes}]
  symbol Lblb{{}}() : SortS{{}} [{attributes}]
  symbol Lblgo{{}}() : SortP{{}} [constructor{{}}()]
  {existence}
  axiom{{R}} {merge} []
  axiom{{}} \not{{SortS{{}}}} (\and{{SortS{{}}}} ({one}{{}}(), {other}{{}}())) []
endmodule []
"
        ),
        "Lblgo{}()".to_owned(),
        "APART-CLASS".to_owned(),
    )
}

/// A class of constants written equal and written apart, one of which has an element, has no
/// model at any sort, by kk:t836-written-facts-no-denotation (f) (KCore, 2026-12-04, lane
/// FINCARRIER-2): the merges make the class one set, the apartness makes that set share no element
/// with itself, so it is empty, against the element. At a plain sort, with `b`'s one-value
/// sentence written, `a = b` by an equation axiom and `a` apart from `b`: `nomodel{t836}` in both
/// modes. (A constant written apart from itself, and `a = b` as a bare `\equals`, are sentences
/// the load refuses as unread, `krust-theory-sentence-unread`, before the whole text is read; the
/// form decides them where a load reads them.) At a sort hooked `BOOL.Bool`,
/// on the cycle of four, `a = b` with the two written apart: `nomodel{t836}`, not the carrier's
/// ticket (before, it refused; the carrier's size takes no part). Where no sentence of `a` or `b`
/// is written and kk:t400-ctor-functional's reader's test selects them (no attribute), each of
/// its readings states an element: t400, supplying only that value count, is recorded and not
/// named (t836 naming line, 2026-12-05; before, it was named beside t836 by ruling a8 NOMODELSET
/// (ii)): the default end nomodel{t836} recording one-value, the strict end open on t400. Before,
/// the plain-sort texts answered go's finals. The cause ([`answers_no_model`]): without the
/// whole-text step the runs give their finals.
#[test]
fn a_class_written_equal_and_apart_has_no_model_at_any_sort() {
    let t836 = BTreeSet::from(["kk:t836-written-facts-no-denotation".to_owned()]);
    for (context, inputs) in [
        (
            "a = b, a apart from b",
            apart_class_text("function{}()", true, A_EQUATION_B, ("Lbla", "Lblb")),
        ),
        (
            "a = b at Bool on the cycle of four",
            even_cycle(&[
                r"\implies{R}(\and{R}(\top{R}(), \top{R}()),\equals{SortB{}, R}(Lbla{}(), \and{SortB{}}(Lblb{}(), \top{SortB{}}())))",
            ]),
        ),
    ] {
        answers_no_model(context, &inputs, UndecidedForm::WrittenEqualityApart, &t836);
    }
    answers_value_count_no_model(
        "a = b, a apart from b, elements t400's",
        &apart_class_text("", false, A_EQUATION_B, ("Lbla", "Lblb")),
        UndecidedForm::WrittenEqualityApart,
        &t836,
    );
}

/// A text of one sort `S` with `e` and `x` of no argument, each written one value and written
/// apart, and `c : S, S -> S` declared with `c_attributes` (which carry `unit{}(e())`, so the
/// theory holds `c(K, e()) = K = c(e(), K)`, kk:t100-ctor-unit [ruling.kore] (2)), beside the
/// sentences `extra`; its start `c(x, e())`, which the law makes `x`.
fn unit_text(c_attributes: &str, extra: &[&str]) -> (String, String, String) {
    unit_text_of(c_attributes, true, extra)
}

/// [`unit_text`], with `e` and `x` written apart where `apart` holds and not otherwise.
fn unit_text_of(c_attributes: &str, apart: bool, extra: &[&str]) -> (String, String, String) {
    let text = format!(
        "[]\nmodule M\n  sort SortS{{}} []\n  symbol Lble{{}}() : SortS{{}} []\n  \
         symbol Lblx{{}}() : SortS{{}} []\n  \
         symbol Lblc{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [{c_attributes}]\n  \
         axiom{{R}} \\exists{{R}} (Val:SortS{{}}, \\equals{{SortS{{}}, R}} (Val:SortS{{}}, Lble{{}}())) [functional{{}}()]\n  \
         axiom{{R}} \\exists{{R}} (Val:SortS{{}}, \\equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblx{{}}())) [functional{{}}()]\n{}{}endmodule []\n",
        if apart {
            "  axiom{} \\not{SortS{}} (\\and{SortS{}} (Lble{}(), Lblx{}())) []\n"
        } else {
            ""
        },
        extra
            .iter()
            .map(|sentence| format!("  {sentence}\n"))
            .collect::<String>()
    );
    (
        text,
        "Lblc{}(Lblx{}(), Lble{}())".to_owned(),
        "M".to_owned(),
    )
}

const UNIT_ATTRIBUTE: &str = "unit{}(Lble{}())";

/// kk:t100-ctor-unit [ruling.kore] (4)'s exact erratum forms at `c`: (a) with `c`'s application
/// first and `d = x`, (a) with the conjuncts exchanged and `d = e`, and (b), its inner pairs in
/// the order written; each `axiom{}`, unconditional, its variables pairwise different.
const UNIT_ERRATA: [&str; 3] = [
    r"axiom{} \not{SortS{}} (\and{SortS{}} (Lblc{}(X0:SortS{}, X1:SortS{}), Lblx{}())) [constructor{}()]",
    r"axiom{} \not{SortS{}} (\and{SortS{}} (Lble{}(), Lblc{}(Y0:SortS{}, Y1:SortS{}))) [constructor{}()]",
    r"axiom{} \implies{SortS{}} (\and{SortS{}} (Lblc{}(X0:SortS{}, X1:SortS{}), Lblc{}(Y0:SortS{}, Y1:SortS{})), Lblc{}(\and{SortS{}} (X0:SortS{}, Y0:SortS{}), \and{SortS{}} (X1:SortS{}, Y1:SortS{}))) [constructor{}()]",
];

/// The erratum control (KCore Q-C2): kk:t100-ctor-unit [ruling.kore] (4)'s exact forms are
/// dropped, not sentences, so they leave the text its model ((5): `e`, `x` and the terms `c`
/// builds from them modulo the law). Nothing of the whole text is found, the unit-law form not
/// decided among it, and both modes answer the start's law normal form `x`, recording nothing.
#[test]
fn a_unit_laws_exact_errata_leave_the_text_its_finals() {
    let inputs = unit_text(UNIT_ATTRIBUTE, &UNIT_ERRATA);
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(
        sentences.decided_false.is_empty() && sentences.undecided.is_empty(),
        "{sentences:?}"
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = record(&inputs, mode);
        match &record.answer {
            DirectAnswer::Finals(finals) => assert_eq!(
                finals
                    .iter()
                    .map(|pattern| Printer::compact().print_pattern(pattern))
                    .collect::<Vec<_>>(),
                ["Lblx{}()"],
                "{mode:?}"
            ),
            other => panic!("{mode:?}: {other:?}"),
        }
        assert!(
            record.readings.is_empty(),
            "{mode:?}: {:?}",
            record.readings
        );
    }
}

/// A sentence of no erratum form that contradicts the unit law (KCore Q-C2; kk:t100-ctor-unit
/// [ruling.kore] (4), its last point: it "stays in the theory, and the text has no model there
/// by (3)'s principle"). Each has no model with the law: `c(x, e())` is `x`, one element apart
/// from `e`. No answer may be a final:
///
/// - (b) with one inner pair exchanged (no renaming of the form) states `c` one way, which the
///   no-model check meets with `x` apart from `e` (`unit_law_no_model` (b)): `nomodel` of t100,
///   resting on no reading, in both modes;
/// - a hand-written `\not(\equals(c(X, e()), X))`, (a) spelled `\implies(.., \bottom)`, (a)
///   under a `\top` premise, and (a) with `e()` for a variable: the load reads none of them and
///   refuses the text (ticket krust-theory-sentence-unread);
/// - an equation `c(X0, X1) = X1` at `c` declared `function{}()` (so `c(x, e())` is `e` by it and
///   `x` by the law), and (a) under `axiom{R}` at `d = y`, a symbol nothing gives an element
///   (kk:t833-erratum-parametric-variant (5): "where no application of d has an element, the
///   variant holds and this entry states no no model"): the load reads both, and the whole text
///   finds the law not decided ([`UndecidedForm::UnitLawUnread`]), so every answer that presumes
///   a model refuses. Before that form, `kore-exec` answered `e` and `c(x, e())` as finals here.
///   (a) under `axiom{R}` at `d = x`, which has an element, is decided
///   ([`a_parametric_unit_variant_with_an_element_leaves_no_model`]).
#[test]
fn a_sentence_that_contradicts_a_unit_law_answers_no_final() {
    let modes = [ReadingModeArg::Default, ReadingModeArg::Strict];
    let one_pair_exchanged = unit_text(
        UNIT_ATTRIBUTE,
        &[
            r"axiom{} \implies{SortS{}} (\and{SortS{}} (Lblc{}(X0:SortS{}, X1:SortS{}), Lblc{}(Y0:SortS{}, Y1:SortS{})), Lblc{}(\and{SortS{}} (X0:SortS{}, Y0:SortS{}), \and{SortS{}} (Y1:SortS{}, X1:SortS{}))) [constructor{}()]",
        ],
    );
    for mode in modes {
        let record = record(&one_pair_exchanged, mode);
        match &record.answer {
            DirectAnswer::NoModel { entries, .. } => {
                assert_eq!(
                    entries,
                    &BTreeSet::from(["kk:t100-ctor-unit", "kk:t836-written-facts-no-denotation"]),
                    "{mode:?}"
                );
            }
            other => panic!("one pair exchanged, {mode:?}: {other:?}"),
        }
        assert!(
            record.readings.is_empty(),
            "{mode:?}: {:?}",
            record.readings
        );
    }
    for (context, sentence) in [
        (
            "not equals",
            r"axiom{} \not{SortS{}} (\equals{SortS{}, SortS{}} (Lblc{}(X:SortS{}, Lble{}()), X:SortS{})) []",
        ),
        (
            "implies bottom",
            r"axiom{} \implies{SortS{}} (\and{SortS{}} (Lblc{}(X0:SortS{}, X1:SortS{}), Lblx{}()), \bottom{SortS{}}()) []",
        ),
        (
            "top premise",
            r"axiom{} \implies{SortS{}} (\top{SortS{}}(), \not{SortS{}} (\and{SortS{}} (Lblc{}(X0:SortS{}, X1:SortS{}), Lblx{}()))) []",
        ),
        (
            "unit argument",
            r"axiom{} \not{SortS{}} (\and{SortS{}} (Lblc{}(X0:SortS{}, Lble{}()), Lblx{}())) []",
        ),
    ] {
        let inputs = unit_text(UNIT_ATTRIBUTE, &[sentence]);
        let parsed = parse_definition(&inputs.0).unwrap();
        let load = BackendDefinition::internalize(&parsed, &inputs.2);
        assert!(load.is_err(), "{context}: the load reads the sentence");
        for mode in modes {
            match record(&inputs, mode).answer {
                DirectAnswer::Unsupported { .. } | DirectAnswer::Refused { .. } => {}
                other => panic!("{context}, {mode:?}: {other:?}"),
            }
        }
    }
    for (context, c_attributes, sentences, names) in [
        (
            "equation",
            "function{}(), unit{}(Lble{}())",
            [
                r"axiom{R} \implies{R} (\and{R} (\top{R}(), \and{R} (\in{SortS{}, R} (X0:SortS{}, V0:SortS{}), \and{R} (\in{SortS{}, R} (X1:SortS{}, V1:SortS{}), \top{R}()))), \equals{SortS{}, R} (Lblc{}(X0:SortS{}, X1:SortS{}), \and{SortS{}} (V1:SortS{}, \top{SortS{}}()))) []",
            ]
            .as_slice(),
            "function",
        ),
        (
            "sort parameter, no element",
            UNIT_ATTRIBUTE,
            [UNIT_NO_ELEMENT_SYMBOL, UNIT_VARIANT_NO_ELEMENT].as_slice(),
            "KK-ERRATUM-PARAMETRIC",
        ),
    ] {
        let inputs = unit_text(c_attributes, sentences);
        let parsed = parse_definition(&inputs.0).unwrap();
        let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
        let sentences = read_sentences(&parsed, &inputs.2, &loaded);
        assert!(
            sentences.decided_false.is_empty(),
            "{context}: {sentences:?}"
        );
        assert_eq!(
            sentences
                .undecided
                .iter()
                .map(|found| found.form)
                .collect::<Vec<_>>(),
            [UndecidedForm::UnitLawUnread],
            "{context}: {sentences:?}"
        );
        assert!(UndecidedForm::UnitLawUnread.refuses());
        for mode in modes {
            match record(&inputs, mode).answer {
                DirectAnswer::Unsupported { ticket, cause } => {
                    assert_eq!(ticket, tickets::DECLARATION, "{context}, {mode:?}: {cause}");
                    assert!(
                        cause.contains("(unit-law-unread)")
                            && cause.contains("Lblc with Lble")
                            && cause.contains(names),
                        "{context}, {mode:?}: {cause}"
                    );
                }
                other => panic!("{context}, {mode:?}: {other:?}"),
            }
        }
    }
}

/// A list sort hooked `LIST.List` whose concatenation `liConcat`, hooked `LIST.concat`, carries
/// `unit{}(dotLI())`, so the theory holds its unit law (kk:t100-ctor-unit [ruling.kore] (2), hooked
/// included by KCore's Q-T3 of 2026-12-04), beside `extra`; its start
/// `liConcat(liItem(1), dotLI())`, which the law and the hook make `liItem(1)`.
fn hooked_unit_text(extra: &str) -> (String, String, String) {
    (
        format!(
            r#"[]
module M
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  hooked-sort SortLI{{}} [hook{{}}("LIST.List"), unit{{}}(dotLI{{}}()), element{{}}(liItem{{}}()), concat{{}}(liConcat{{}}())]
  hooked-symbol dotLI{{}}() : SortLI{{}} [function{{}}(), total{{}}(), hook{{}}("LIST.unit")]
  hooked-symbol liItem{{}}(SortInt{{}}) : SortLI{{}} [function{{}}(), total{{}}(), hook{{}}("LIST.element")]
  hooked-symbol liConcat{{}}(SortLI{{}}, SortLI{{}}) : SortLI{{}} [function{{}}(), total{{}}(), hook{{}}("LIST.concat"), unit{{}}(dotLI{{}}())]
  {extra}
endmodule []
"#
        ),
        r#"liConcat{}(liItem{}(\dv{SortInt{}}("1")), dotLI{}())"#.to_owned(),
        "M".to_owned(),
    )
}

/// A hooked unit symbol's law is read only through the hook's computation. Beside it, a sentence
/// the load reads as no rule and that applies the symbol or its unit may contradict the law
/// (kk:t100-ctor-unit [ruling.kore] (4), its last point), and no check meets the two, so the text
/// is refused with the unit-law-unread form, in both modes. Before, `kore-exec` and the direct
/// record answered the final `liItem(1)` at each of: (4)(a)'s form under `axiom{R}` and (4)(b)'s
/// under `axiom{R}` (kk:t833-erratum-parametric-variant's silence), (4)(b) with one inner pair
/// exchanged (a written one way), and the unit written apart from `liItem`. A hand-written
/// `\not` of the law at one argument is refused by the load (krust-theory-sentence-unread).
///
/// The contrasts run as before, giving `liItem(1)`: the text alone; (4)(a)'s exact erratum form,
/// which reaches a hooked symbol too and is out of the theory by (4); and a one-value sentence at
/// the concatenation. A kompiled text importing `MAP` (cases/c25-map-equal), whose `_Map_` carries
/// `unit{}(.Map)` beside kompile's unit, assoc and comm laws and rules matching maps, finds no
/// such sentence and gives its final by default (its strict run stops at a reading, as before).
#[test]
fn a_hooked_unit_law_beside_a_sentence_read_without_it_refuses() {
    let modes = [ReadingModeArg::Default, ReadingModeArg::Strict];
    for (context, extra) in [
        (
            "(a) under axiom{R}",
            r"axiom{R} \not{SortLI{}} (\and{SortLI{}} (liConcat{}(X0:SortLI{}, X1:SortLI{}), dotLI{}())) []",
        ),
        (
            "(b) under axiom{R}",
            r"axiom{R} \implies{SortLI{}} (\and{SortLI{}} (liConcat{}(X0:SortLI{}, X1:SortLI{}), liConcat{}(Y0:SortLI{}, Y1:SortLI{})), liConcat{}(\and{SortLI{}} (X0:SortLI{}, Y0:SortLI{}), \and{SortLI{}} (X1:SortLI{}, Y1:SortLI{}))) []",
        ),
        (
            "one pair exchanged",
            r"axiom{} \implies{SortLI{}} (\and{SortLI{}} (liConcat{}(X0:SortLI{}, X1:SortLI{}), liConcat{}(Y0:SortLI{}, Y1:SortLI{})), liConcat{}(\and{SortLI{}} (X0:SortLI{}, Y0:SortLI{}), \and{SortLI{}} (Y1:SortLI{}, X1:SortLI{}))) []",
        ),
        (
            "unit apart",
            r"axiom{} \not{SortLI{}} (\and{SortLI{}} (dotLI{}(), liItem{}(Y:SortInt{}))) []",
        ),
    ] {
        let inputs = hooked_unit_text(extra);
        let parsed = parse_definition(&inputs.0).unwrap();
        let loaded = BackendDefinition::internalize(&parsed, "M").unwrap();
        let sentences = read_sentences(&parsed, "M", &loaded);
        assert!(
            sentences.decided_false.is_empty(),
            "{context}: {sentences:?}"
        );
        assert_eq!(
            sentences
                .undecided
                .iter()
                .map(|found| found.form)
                .collect::<Vec<_>>(),
            [UndecidedForm::UnitLawUnread],
            "{context}: {sentences:?}"
        );
        for mode in modes {
            match record(&inputs, mode).answer {
                DirectAnswer::Unsupported { ticket, cause } => {
                    assert_eq!(ticket, tickets::DECLARATION, "{context}, {mode:?}: {cause}");
                    assert!(
                        cause.contains("(unit-law-unread)")
                            && cause.contains("liConcat with dotLI")
                            && cause.contains("liConcat hooked"),
                        "{context}, {mode:?}: {cause}"
                    );
                }
                other => panic!("{context}, {mode:?}: {other:?}"),
            }
        }
    }
    let not_law = hooked_unit_text(
        r"axiom{} \not{SortLI{}} (\equals{SortLI{}, SortLI{}} (liConcat{}(X:SortLI{}, dotLI{}()), X:SortLI{})) []",
    );
    for mode in modes {
        match record(&not_law, mode).answer {
            DirectAnswer::Unsupported { .. } | DirectAnswer::Refused { .. } => {}
            other => panic!("not of the law, {mode:?}: {other:?}"),
        }
    }
    for (context, extra) in [
        ("alone", ""),
        (
            "exact erratum",
            r"axiom{} \not{SortLI{}} (\and{SortLI{}} (liConcat{}(X0:SortLI{}, X1:SortLI{}), dotLI{}())) []",
        ),
        (
            "one value",
            r"axiom{R} \exists{R} (Val:SortLI{}, \equals{SortLI{}, R} (Val:SortLI{}, liConcat{}(K0:SortLI{}, K1:SortLI{}))) [functional{}()]",
        ),
    ] {
        let inputs = hooked_unit_text(extra);
        for mode in modes {
            assert_eq!(
                summary(&record(&inputs, mode).answer),
                "finals (1)",
                "{context}, {mode:?}"
            );
        }
    }
    let kompiled = case_inputs(&kore_root::kore_root().join("cases/c25-map-equal/kore-k.toml"));
    let parsed = parse_definition(&kompiled.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &kompiled.2).unwrap();
    assert!(
        !read_sentences(&parsed, &kompiled.2, &loaded)
            .undecided
            .iter()
            .any(|found| found.form == UndecidedForm::UnitLawUnread)
    );
    assert_eq!(
        summary(&record(&kompiled, ReadingModeArg::Default).answer),
        "finals (1)"
    );
    // The strict run stops at a reading its run takes, as before; no declaration refusal.
    assert_ne!(
        summary(&record(&kompiled, ReadingModeArg::Strict).answer),
        format!("unsupported({})", tickets::DECLARATION)
    );
}

/// A symbol `y` of `S` with no sentence of its value, declared `anywhere{}()`, which takes it out
/// of kk:t400-ctor-functional's reader's test ([ruling.kore] (3)): nothing gives it an element.
const UNIT_NO_ELEMENT_SYMBOL: &str = r"symbol Lbly{}() : SortS{} [anywhere{}()]";

/// kk:t100-ctor-unit [ruling.kore] (4)(a)'s form at `c` and `d = y` under `axiom{R}`, `R` unused.
const UNIT_VARIANT_NO_ELEMENT: &str =
    r"axiom{R} \not{SortS{}} (\and{SortS{}} (Lblc{}(X0:SortS{}, X1:SortS{}), Lbly{}())) []";

/// kk:t100-ctor-unit [ruling.kore] (4)(a)'s form at `c` and `d = x` under `axiom{R}`, `R` unused.
const UNIT_VARIANT_APART_X: &str =
    r"axiom{R} \not{SortS{}} (\and{SortS{}} (Lblc{}(X0:SortS{}, X1:SortS{}), Lblx{}())) []";

/// kk:t100-ctor-unit [ruling.kore] (4)(b)'s form at `c` under `axiom{R}`, `R` unused.
const UNIT_VARIANT_ONE_WAY: &str = r"axiom{R} \implies{SortS{}} (\and{SortS{}} (Lblc{}(X0:SortS{}, X1:SortS{}), Lblc{}(Y0:SortS{}, Y1:SortS{})), Lblc{}(\and{SortS{}} (X0:SortS{}, Y0:SortS{}), \and{SortS{}} (X1:SortS{}, Y1:SortS{}))) []";

const PARAMETRIC_VARIANT: &str = "kk:t833-erratum-parametric-variant";

/// `inputs`' text has no model by kk:t833-erratum-parametric-variant (5) alone, with `ingredient`
/// beside it: [`read_sentences`] decides the unit law false naming t833 ([`UndecidedForm::UnitLaw`])
/// and finds nothing undecided, and the run answers `nomodel` of t833 (and the ingredient) in both
/// modes, recording no reading.
fn answers_variant_no_model(
    context: &str,
    inputs: &(String, String, String),
    ingredient: Option<&str>,
) {
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(
        sentences
            .decided_false
            .iter()
            .any(|found| found.form == UndecidedForm::UnitLaw
                && found.entry == PARAMETRIC_VARIANT
                && found.ingredient == ingredient),
        "{context}: {sentences:?}"
    );
    assert!(sentences.undecided.is_empty(), "{context}: {sentences:?}");
    let expected = BTreeSet::from([PARAMETRIC_VARIANT.to_owned()]);
    // t400 recorded, not named (t836 naming line, 2026-12-05; before, named beside t833).
    if ingredient.is_some() {
        answers_value_count_no_model_with(
            context,
            inputs,
            UndecidedForm::UnitLaw,
            &expected,
            false,
        );
        return;
    }
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = record(inputs, mode);
        assert_eq!(
            no_model_entries(&format!("{context} {mode:?}"), &record.answer),
            expected,
            "{context} {mode:?}"
        );
        assert!(
            record.readings.is_empty(),
            "{context} {mode:?}: {:?}",
            record.readings
        );
    }
}

/// `inputs`' text holds a parametric variant kk:t833-erratum-parametric-variant gives no no model
/// at: nothing decides it false, and no answer is a value, in either mode.
fn refuses_variant(context: &str, inputs: &(String, String, String)) {
    let parsed = parse_definition(&inputs.0).unwrap();
    if let Ok(loaded) = BackendDefinition::internalize(&parsed, &inputs.2) {
        let sentences = read_sentences(&parsed, &inputs.2, &loaded);
        assert!(
            sentences.decided_false.is_empty(),
            "{context}: {sentences:?}"
        );
        assert!(
            sentences
                .undecided
                .iter()
                .any(|found| found.form == UndecidedForm::UnitLawUnread),
            "{context}: {sentences:?}"
        );
    }
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(inputs, mode).answer {
            DirectAnswer::Unsupported { .. } | DirectAnswer::Refused { .. } => {}
            other => panic!("{context}, {mode:?}: {other:?}"),
        }
    }
}

/// A sentence of kk:t100-ctor-unit [ruling.kore] (4)(a)'s form under `axiom{R}`, `R` unused, is
/// no erratum and states its fact, `c` apart from `d` (kk:t833-erratum-parametric-variant (2),
/// (3)); beside the unit law it leaves the text no model where an application of `d` has an
/// element `y`, `c(y, e1)` being `{y}` for an element `e1` of `e()` ((5)). Each answers `nomodel`
/// of t833 in both modes: `d = x`, whose one-value sentence is written, in either order of the
/// conjuncts; `d = e` and `d = c`, whose elements the law gives (every `a` is in `c(a, e())`); and
/// `d = y`, a symbol with no attribute and no sentence of its value, whose element is
/// kk:t400-ctor-functional's existence alone, recorded and not named beside t833 (t836 naming
/// line, 2026-12-05: default nomodel{t833} recording one-value, strict open on t400; before,
/// named). (4)(b)'s form under `axiom{R}`
/// states `c` one way, and leaves the text no model where `S` has an element `y` outside `e()`
/// ((5)): `x`, written one value and apart from `e`, answers t833; `y`, written apart from `e`
/// with its element t400's alone, t833 recording t400. Without the variant the text is
/// `unit_text`'s, which has its finals (`c` neither one way nor apart from anything). The cause:
/// at `d = y` declared `anywhere{}()`, which t400's test leaves out, nothing gives `y` an element,
/// t833 states no no model, and the text is refused ([`refuses_variant`]).
#[test]
fn a_parametric_unit_variant_with_an_element_leaves_no_model() {
    for (context, extra, ingredient) in [
        ("d = x", vec![UNIT_VARIANT_APART_X], None),
        (
            "d = x, exchanged",
            vec![
                r"axiom{R} \not{SortS{}} (\and{SortS{}} (Lblx{}(), Lblc{}(Y0:SortS{}, Y1:SortS{}))) []",
            ],
            None,
        ),
        (
            "d = e",
            vec![
                r"axiom{R} \not{SortS{}} (\and{SortS{}} (Lble{}(), Lblc{}(Y0:SortS{}, Y1:SortS{}))) []",
            ],
            None,
        ),
        (
            "d = c",
            vec![
                r"axiom{R} \not{SortS{}} (\and{SortS{}} (Lblc{}(X0:SortS{}, X1:SortS{}), Lblc{}(Y0:SortS{}, Y1:SortS{}))) []",
            ],
            None,
        ),
        (
            "d = y, t400",
            vec![
                r"symbol Lbly{}() : SortS{} []",
                r"axiom{R} \not{SortS{}} (\and{SortS{}} (Lblc{}(X0:SortS{}, X1:SortS{}), Lbly{}())) []",
            ],
            Some("kk:t400-ctor-functional"),
        ),
    ] {
        answers_variant_no_model(context, &unit_text(UNIT_ATTRIBUTE, &extra), ingredient);
    }
    answers_variant_no_model(
        "(4)(b), x apart from e",
        &unit_text(UNIT_ATTRIBUTE, &[UNIT_VARIANT_ONE_WAY]),
        None,
    );
    answers_variant_no_model(
        "(4)(b), y apart from e, t400",
        &unit_text_of(
            UNIT_ATTRIBUTE,
            false,
            &[
                r"symbol Lbly{}() : SortS{} []",
                r"axiom{} \not{SortS{}} (\and{SortS{}} (Lble{}(), Lbly{}())) []",
                UNIT_VARIANT_ONE_WAY,
            ],
        ),
        Some("kk:t400-ctor-functional"),
    );
    refuses_variant(
        "d = y, anywhere",
        &unit_text(
            UNIT_ATTRIBUTE,
            &[UNIT_NO_ELEMENT_SYMBOL, UNIT_VARIANT_NO_ELEMENT],
        ),
    );
    let (definition, start, module) = unit_text(UNIT_ATTRIBUTE, &[]);
    match direct_record(
        &definition,
        &module,
        &start,
        BUDGET,
        ReadingModeArg::Default,
    )
    .unwrap()
    .answer
    {
        DirectAnswer::Finals(_) => {}
        other => panic!("without the variant: {other:?}"),
    }
}

/// A parametric variant kk:t833-erratum-parametric-variant gives no no model at, or that krust
/// does not read as t833 rules it, is refused in both modes, never answered a value; each differs
/// from the decided `d = x` variant ([`a_parametric_unit_variant_with_an_element_leaves_no_model`])
/// only in the cause:
///
/// - `d` an alias of `x`: t833 (6) reads the sentence with the alias expanded, and krust does not
///   expand it here, so the sentence as written is not read;
/// - the other operand `\exists Z:R. x()`, which uses `R`: no instance-by-instance copy of a
///   sentence with an empty list, which (5) does not rule;
/// - (4)(b)'s variant where nothing gives `S` an element outside `e()` (`x` not written apart
///   from `e`): the variant and the law alone may hold, and (5) states no no model there; with
///   `x` written apart from `e` it is decided (the test above).
#[test]
fn a_parametric_unit_variant_with_no_ruled_no_model_is_refused() {
    for (context, inputs) in [
        (
            "alias",
            unit_text(
                UNIT_ATTRIBUTE,
                &[
                    r"alias Lbly{}() : SortS{} where Lbly{}() := Lblx{}() []",
                    UNIT_VARIANT_NO_ELEMENT,
                ],
            ),
        ),
        (
            "sort variable",
            unit_text(
                UNIT_ATTRIBUTE,
                &[
                    r"axiom{R} \not{SortS{}} (\and{SortS{}} (Lblc{}(X0:SortS{}, X1:SortS{}), \exists{SortS{}} (Z:R, Lblx{}()))) []",
                ],
            ),
        ),
        (
            "(4)(b), no element outside e",
            unit_text_of(UNIT_ATTRIBUTE, false, &[UNIT_VARIANT_ONE_WAY]),
        ),
    ] {
        refuses_variant(context, &inputs);
    }
}

/// c4225: c106's text, whose unit law meets the written facts by t100 (3)'s steps, with (4)(a)'s
/// variant under `axiom{R}` at `d = x`, which leaves the text no model by t833 (5)'s steps. Each
/// no model stands without the other, so the answer's set is their union, `{kk:t100-ctor-unit,
/// kk:t833-erratum-parametric-variant, kk:t836-written-facts-no-denotation}` (end.toml; t836 by
/// t100's route, a tie of apart values, the variant's naming its own entry alone), in both modes,
/// recording no reading. The cause: c106, the text without the variant, names {t100, t836}
/// ([`answers_unit_law_no_model`]).
#[test]
fn a_parametric_unit_variant_joins_the_unit_laws_own_no_model() {
    let inputs = control("c4225-errparam2-t833-mixed-union");
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    let union = BTreeSet::from([
        "kk:t100-ctor-unit",
        PARAMETRIC_VARIANT,
        "kk:t836-written-facts-no-denotation",
    ]);
    assert_eq!(sentences.no_model_entries(), union, "{sentences:?}");
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = record(&inputs, mode);
        assert_eq!(
            no_model_entries(&format!("{mode:?}"), &record.answer),
            union.iter().map(|entry| (*entry).to_owned()).collect(),
            "{mode:?}"
        );
        assert!(
            record.readings.is_empty(),
            "{mode:?}: {:?}",
            record.readings
        );
    }
    answers_unit_law_no_model(
        "c106-kerr-t100-b-swapped",
        &control("c106-kerr-t100-b-swapped"),
    );
}

/// The unit-law form not decided is found only outside the fragments where the theory has a
/// model and where the no-model check finds no meeting: not at c97 (a fragment, its finals
/// `{x}`), c99 (a fragment, its run refused by the direct route alone, since a step may meet the
/// law), c106 (decided false, [`UndecidedForm::UnitLaw`]) or c170 (a meeting resting on a
/// reading, a run's).
#[test]
fn the_unit_law_form_is_found_only_where_nothing_decides_the_model() {
    for name in [
        "c97-kerr-t100-unit",
        "c99-kerr-t100-unit-unruled",
        "c106-kerr-t100-b-swapped",
        "c170-nomodel-t396-unit-ctor",
    ] {
        let inputs = control(name);
        assert!(
            !found(&inputs.0, &inputs.2)
                .iter()
                .any(|found| found.form == UndecidedForm::UnitLawUnread),
            "{name}"
        );
    }
}

/// `c`'s equation `c(X0, X1) = X1` beside its unit law ([`a_sentence_that_contradicts_a_unit_law_answers_no_final`]).
const UNIT_EQUATION: &str = r"axiom{R} \implies{R} (\and{R} (\top{R}(), \and{R} (\in{SortS{}, R} (X0:SortS{}, V0:SortS{}), \and{R} (\in{SortS{}, R} (X1:SortS{}, V1:SortS{}), \top{R}()))), \equals{SortS{}, R} (Lblc{}(X0:SortS{}, X1:SortS{}), \and{SortS{}} (V1:SortS{}, \top{SortS{}}()))) []";

/// t100's (a) at `c` under `axiom{R}`, its sort-parameter silence.
const UNIT_PARAMETRIC: &str =
    r"axiom{R} \not{SortS{}} (\and{SortS{}} (Lblc{}(X0:SortS{}, X1:SortS{}), Lblx{}())) []";

/// t100 (4)(b) at `symbol` of `sort` with one inner pair exchanged: no erratum form, so a written
/// sentence stating `symbol` one way.
fn one_way(symbol: &str, sort: &str) -> String {
    format!(
        r"axiom{{}} \implies{{{sort}}} (\and{{{sort}}} ({symbol}{{}}(X0:{sort}, X1:{sort}), {symbol}{{}}(Y0:{sort}, Y1:{sort})), {symbol}{{}}(\and{{{sort}}} (X0:{sort}, Y0:{sort}), \and{{{sort}}} (Y1:{sort}, X1:{sort}))) [constructor{{}}()]"
    )
}

/// `symbol` of `sort` written one value.
fn one_value(symbol: &str, sort: &str) -> String {
    format!(
        r"axiom{{R}} \exists{{R}} (Val:{sort}, \equals{{{sort}, R}} (Val:{sort}, {symbol}{{}}())) [functional{{}}()]"
    )
}

/// `first` and `second` of `sort` written apart.
fn apart(first: &str, second: &str, sort: &str) -> String {
    format!(r"axiom{{}} \not{{{sort}}} (\and{{{sort}}} ({first}{{}}(), {second}{{}}())) []")
}

/// A second sort `T` with `d : T, T -> T` declared with `unit{}(e2())`, whose own unit law meets
/// the facts of `T` in a way that leaves the theory no model (`unit_law::unit_law_no_model`),
/// as `meeting` says: `"constructor"` (`d` and `e2` carry `constructor{}()`, so `d` is apart
/// from `e2` by kk:t396's `constructors-for-sort`, a reading), `"one-value"` (`d` written one way
/// and declared `function{}()`, `z1` and `z2` written one value and apart, `e2` one element by
/// kk:t400's `one-value` alone: meeting (c), a reading) or `"written"` (`d` written one way, `z`
/// written one value and apart from `e2`: meeting (b), resting on no reading) or `"existence"`
/// (`"written"` without `z`'s one-value sentence: meeting (b) by kk:t400's existence, resting on
/// no reading and naming t400).
fn second_unit_law(meeting: &str) -> Vec<String> {
    let mut sentences = vec!["sort SortT{} []".to_owned()];
    match meeting {
        "constructor" => sentences.extend([
            "symbol Lble2{}() : SortT{} [constructor{}()]".to_owned(),
            "symbol Lbld{}(SortT{}, SortT{}) : SortT{} [constructor{}(), unit{}(Lble2{}())]"
                .to_owned(),
        ]),
        "one-value" => sentences.extend([
            "symbol Lble2{}() : SortT{} []".to_owned(),
            "symbol Lblz1{}() : SortT{} []".to_owned(),
            "symbol Lblz2{}() : SortT{} []".to_owned(),
            "symbol Lbld{}(SortT{}, SortT{}) : SortT{} [function{}(), unit{}(Lble2{}())]"
                .to_owned(),
            one_way("Lbld", "SortT{}"),
            one_value("Lblz1", "SortT{}"),
            one_value("Lblz2", "SortT{}"),
            apart("Lblz1", "Lblz2", "SortT{}"),
        ]),
        "written" => sentences.extend([
            "symbol Lble2{}() : SortT{} []".to_owned(),
            "symbol Lblz{}() : SortT{} []".to_owned(),
            "symbol Lbld{}(SortT{}, SortT{}) : SortT{} [unit{}(Lble2{}())]".to_owned(),
            one_way("Lbld", "SortT{}"),
            one_value("Lblz", "SortT{}"),
            apart("Lble2", "Lblz", "SortT{}"),
        ]),
        // As "written" with `z`'s one-value sentence left out: `z`'s element is kk:t400's
        // existence's alone, the at-least part both its readings share, so meeting (b) rests on
        // no reading and names t400 beside t100.
        "existence" => sentences.extend([
            "symbol Lble2{}() : SortT{} []".to_owned(),
            "symbol Lblz{}() : SortT{} []".to_owned(),
            "symbol Lbld{}(SortT{}, SortT{}) : SortT{} [unit{}(Lble2{}())]".to_owned(),
            one_way("Lbld", "SortT{}"),
            apart("Lble2", "Lblz", "SortT{}"),
        ]),
        other => panic!("no meeting {other}"),
    }
    sentences
}

/// UNITCONTRA-2 (KCore 2026-12-04, fix B): outside the fragments, every unit law needs a meeting
/// of its own, or the text is refused. `c`'s law beside its equation `c(X0, X1) = X1` (`c(x, e())`
/// is `e` by it and `x` by the law) meets no fact the check reads, and the text has no model or
/// rests on an open point. A second law `d` at another sort
/// whose own meeting leaves the theory no model, resting on `constructors-for-sort`, on
/// `one-value` or on no reading, says nothing of `c`'s: its no model names `d`'s entries
/// without `c`'s, an answer about the theory without `c`'s law. So the whole text finds
/// `unit-law-unread` at `c` and decides nothing false, and both modes refuse with
/// KK-KRUST-L3-DECLARATION, naming `c`, before any meeting at `d`. Before this, the text read
/// `d`'s meeting as the theory's: kore-exec answered `c(x, e())`'s finals (the whole text found
/// nothing), and the direct route answered `nomodel` (a reading the run takes, or none) or a
/// strict stop at `constructor-attribute-meaning`. Without `d` the text is refused as before.
/// Moved: the rows beside t100's (a) under `axiom{R}` are now
/// [`a_unit_laws_parametric_variant_is_its_own_meeting_beside_another_laws_meeting`] (cause:
/// T833READ; KCore merge rule 2026-12-04): the t833 reader decides that variant false, which is
/// `c`'s own meeting, so only the equation rows still have none.
#[test]
fn a_unit_law_without_its_own_meeting_is_refused_before_another_laws_meeting() {
    for (context, c_attributes, sentence) in
        [("equation", "function{}(), unit{}(Lble{}())", UNIT_EQUATION)]
    {
        for meeting in [
            None,
            Some("constructor"),
            Some("one-value"),
            Some("written"),
        ] {
            let context = format!("{context}, d's meeting {meeting:?}");
            let mut extra = vec![sentence.to_owned()];
            extra.extend(meeting.map(second_unit_law).unwrap_or_default());
            let extra = extra.iter().map(String::as_str).collect::<Vec<_>>();
            let inputs = unit_text(c_attributes, &extra);
            let parsed = parse_definition(&inputs.0).unwrap();
            let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
            let sentences = read_sentences(&parsed, &inputs.2, &loaded);
            assert!(
                sentences.decided_false.is_empty(),
                "{context}: {sentences:?}"
            );
            let [unread] = sentences.undecided.as_slice() else {
                panic!("{context}: {sentences:?}");
            };
            assert_eq!(unread.form, UndecidedForm::UnitLawUnread, "{context}");
            assert!(
                unread.sentence.contains("the unit law of Lblc with Lble (")
                    && meeting.is_some() == unread.sentence.contains("unit law of Lbld"),
                "{context}: {}",
                unread.sentence
            );
            for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
                let record = record(&inputs, mode);
                match &record.answer {
                    DirectAnswer::Unsupported { ticket, cause } => {
                        assert_eq!(
                            *ticket,
                            tickets::DECLARATION,
                            "{context}, {mode:?}: {cause}"
                        );
                        assert!(
                            cause.contains("(unit-law-unread)") && cause.contains("Lblc with Lble"),
                            "{context}, {mode:?}: {cause}"
                        );
                    }
                    other => panic!("{context}, {mode:?}: {other:?}"),
                }
                assert!(
                    record.readings.is_empty(),
                    "{context}, {mode:?}: {:?}",
                    record.readings
                );
            }
        }
    }
}

/// Moved: the "sort parameter" rows of
/// [`a_unit_law_without_its_own_meeting_is_refused_before_another_laws_meeting`] (cause:
/// T833READ; KCore merge rule 2026-12-04: a variant the reader decides counts as its own law's
/// meeting). t100's (a) at `c` under `axiom{R}` states `c` apart from `x`
/// (kk:t833-erratum-parametric-variant (2), (3)), and beside `c`'s unit law it leaves the text
/// no model, `c(x, e1)` being `{x}` for an element `e1` of `e()` ((5)). That is `c`'s own
/// meeting and rests on no reading, so `unit-law-unread` at `c` is no longer the answer: the
/// whole text decides the variant false naming t833, finds nothing undecided, and every row
/// answers `nomodel`, never a value. Per `d`'s meeting:
/// - none: `nomodel{t833}` in both modes, recording no reading;
/// - "written" (`d`'s meeting rests on no reading): the whole text decides `d`'s law false too
///   and both modes answer the union `nomodel{t100, t833}`, recording no reading;
/// - "constructor" and "one-value" (`d`'s meeting needs kk:t396's `constructors-for-sort` or
///   kk:t400's `one-value`): the whole text decides `c`'s variant alone, and Strict answers
///   `nomodel{t833}` with no reading. Default answers `nomodel{t833}` with no reading at
///   "constructor", as K2/K3 give (its cause shows the request's own refusal at `c`, not `d`'s
///   meeting ranked below, so it may agree with K2/K3 by accident), and at "one-value" too, as
///   KCore K2/K3 give (the top rank is the minimal reading sets; reading-free outranks). Moved
///   (lane KONEVAL): "one-value" answered `nomodel{t100, t833}` recording
///   `kk:t400-ctor-functional#one-value` (the move UNITCONTRA-4 foresaw).
#[test]
fn a_unit_laws_parametric_variant_is_its_own_meeting_beside_another_laws_meeting() {
    const T100: &str = "kk:t100-ctor-unit";
    // A t100 meeting is t836's construct (a8's OVLTOP-4d ruling 2 (b)); t833's variant is not.
    const T836: &str = "kk:t836-written-facts-no-denotation";
    // (d's meeting, d's law decided false, Default's (ids beside t833, readings), Strict's ids
    // beside t833; Strict records no reading).
    type Row = (
        Option<&'static str>,
        bool,
        (&'static [&'static str], &'static [&'static str]),
        &'static [&'static str],
    );
    let rows: [Row; 4] = [
        (None, false, (&[], &[]), &[]),
        (Some("constructor"), false, (&[], &[]), &[]),
        // Moved (lane KONEVAL, the move UNITCONTRA-4 foresaw): the run's no model, resting on
        // t400's `one-value`, is outranked by t833's sentence decided false resting on none
        // (KCore R3), so the answer is that sentence's alone, recording nothing.
        (Some("one-value"), false, (&[], &[]), &[]),
        (Some("written"), true, (&[T100, T836], &[]), &[T100, T836]),
    ];
    for (meeting, d_decided, default, strict) in rows {
        let context = format!("d's meeting {meeting:?}");
        let mut extra = vec![UNIT_PARAMETRIC.to_owned()];
        extra.extend(meeting.map(second_unit_law).unwrap_or_default());
        let extra = extra.iter().map(String::as_str).collect::<Vec<_>>();
        let inputs = unit_text(UNIT_ATTRIBUTE, &extra);
        let parsed = parse_definition(&inputs.0).unwrap();
        let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
        let sentences = read_sentences(&parsed, &inputs.2, &loaded);
        assert!(sentences.undecided.is_empty(), "{context}: {sentences:?}");
        let mut expected_false = vec![(
            UndecidedForm::UnitLaw,
            PARAMETRIC_VARIANT,
            "an axiom whose sort parameters its pattern does not use states Lblc apart from \
             Lblx, beside the unit law of Lblc with Lble",
        )];
        if d_decided {
            expected_false.push((
                UndecidedForm::UnitLaw,
                T100,
                "the unit law of Lbld with Lble2",
            ));
        }
        assert_eq!(
            sentences
                .decided_false
                .iter()
                .map(|found| (found.form, found.entry, found.sentence.as_str()))
                .collect::<Vec<_>>(),
            expected_false,
            "{context}: {sentences:?}"
        );
        for (mode, (ids, readings)) in [
            (ReadingModeArg::Default, default),
            (ReadingModeArg::Strict, (strict, &[][..])),
        ] {
            let record = record(&inputs, mode);
            let expected: BTreeSet<String> = std::iter::once(PARAMETRIC_VARIANT)
                .chain(ids.iter().copied())
                .map(str::to_owned)
                .collect();
            assert_eq!(
                no_model_entries(&format!("{context}, {mode:?}"), &record.answer),
                expected,
                "{context}, {mode:?}"
            );
            assert_eq!(record.readings, readings, "{context}, {mode:?}");
        }
    }
}

/// The one native control UNITCONTRA-2 moves: c4226 is c106's text (`plus`'s law meeting its
/// written facts on no reading) beside a second sort whose `times` carries `unit{}(one())` and
/// t100 (4)(b) at `times` written `axiom{R}` (the sort-parameter silence). `times`'s law has no
/// meeting of its own, so krust refuses the text (`unit-law-unread` at `times`) in both modes,
/// where it answered `nomodel{t100}` by `plus`'s meeting alone. The control's end argues
/// `nomodel{t100}` by kk:t833-erratum-parametric-variant (5) (the variant and `times`'s law have
/// a model of one element, so they add no id), a reading krust does not compute: a refusal, not
/// a wrong value (an open question for a8).
#[test]
fn c4226_is_refused_at_its_unread_unit_law() {
    let inputs = control("c4226-errparam2-t833-variant-no-step");
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(&inputs, mode).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::DECLARATION, "{mode:?}: {cause}");
                assert!(
                    cause.contains("(unit-law-unread)")
                        && cause.contains("Lbltimes with Lblone")
                        && cause.contains("unit law of Lblplus"),
                    "{mode:?}: {cause}"
                );
            }
            other => panic!("{mode:?}: {other:?}"),
        }
    }
}

/// c5562's text (krs native control c5562-varprobe-unit-law-var-ctor-apart-nomodel), with the
/// constructor `third` put in `u`'s place: `None` keeps `u{R}() : R`, `Some("")` drops it, and
/// `Some(declaration)` writes that declaration instead.
fn c5562_text(third: Option<&str>) -> (String, String, String) {
    let third = third.unwrap_or("symbol Lblu{R}() : R [constructor{}()]");
    (
        format!(
            "[]\nmodule M\n  sort SortS{{}} []\n  sort SortP{{}} []\n  \
             symbol Lble{{}}() : SortS{{}} [constructor{{}}()]\n  \
             symbol Lblc{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [constructor{{}}(), unit{{}}(Lble{{}}())]\n  \
             {third}\n  \
             symbol Lbltop{{}}() : SortP{{}} [constructor{{}}()]\n  \
             symbol Lblfin{{}}() : SortP{{}} [constructor{{}}()]\n  \
             axiom{{R}} \\implies{{SortS{{}}}} (\\and{{SortS{{}}}} (Lblc{{}}(X0:SortS{{}}, X1:SortS{{}}), Lblc{{}}(Y0:SortS{{}}, Y1:SortS{{}})), Lblc{{}}(\\and{{SortS{{}}}} (X0:SortS{{}}, Y0:SortS{{}}), \\and{{SortS{{}}}} (X1:SortS{{}}, Y1:SortS{{}}))) [constructor{{}}()]\n  \
             axiom{{}} \\rewrites{{SortP{{}}}} (Lbltop{{}}(), Lblfin{{}}()) []\nendmodule []\n"
        ),
        "Lbltop{}()".to_owned(),
        "M".to_owned(),
    )
}

/// VARUNIT, c5562: `c` carries `unit{}(e())`, `c` one way is written under `axiom{R}` (the
/// parametric variant, a fact by kk:t833-erratum-parametric-variant (3)), and `u{R}() : R`
/// carries `constructor{}()`. Its instance `u{S}` is a constructor of `S` (KCore, 2026-12-05),
/// apart from `e` under every reading of kk:t396-ctor-attribute-alone, with an element by its
/// reason (5); by t833 (5)'s (b) steps every element of `S` is `e()`'s, `u{S}()`'s too, which
/// the apartness denies: no model, `nomodel{t833}` in both modes, recording no reading
/// (c5562's end.toml). Before, the variant reader read no instance of `u` at `S` and only a
/// written apartness, so a default run answered the value `{fin}` (a wrong value) and a strict
/// one stopped at constructor-attribute-meaning.
///
/// The sibling with a constructor `x` of `S` in `u`'s place is the same no model, and was the
/// same wrong value (the variant reader read no apartness of `constructor{}()`).
#[test]
fn c5562_the_unit_law_beside_a_variable_result_constructor_has_no_model() {
    answers_variant_no_model("c5562", &c5562_text(None), None);
    answers_variant_no_model(
        "c5562 with x of S for u",
        &c5562_text(Some("symbol Lblx{}() : SortS{} [constructor{}()]")),
        None,
    );
    let parsed = parse_definition(&c5562_text(None).0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, "M").unwrap();
    let sentences = read_sentences(&parsed, "M", &loaded);
    assert!(
        sentences.decided_false.iter().any(|found| found.sentence
            == "an axiom whose sort parameters its pattern does not use states Lblc one way, \
                beside the unit law of Lblc with Lble and the constructor Lblu{SortS{}} apart \
                from Lble under every reading of kk:t396-ctor-attribute-alone"),
        "{sentences:?}"
    );
}

/// c5562's contrast without `u`: `S = {0}`, `e = c(0, 0) = 0` is a model, so nothing is decided
/// false and no no model is answered. The answers are those of the text before VARUNIT, which
/// reads nothing new here (no variable-result constructor, no constructor of `S` but `c` and
/// `e`): a strict run stops at constructor-attribute-meaning (the meeting of `c` apart from `e`
/// that only `constructors-for-sort` states), and a default run, which takes no such reading,
/// refuses before running, since the parametric variant puts the theory in neither unit-law
/// fragment, at the silence sort-parameter-variant. `{fin}` would be a correct value; the
/// refusal is a precision gap of the fragment test, not of this lane.
#[test]
fn c5562_without_the_variable_result_constructor_keeps_its_answers() {
    let inputs = c5562_text(Some(""));
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, "M").unwrap();
    let sentences = read_sentences(&parsed, "M", &loaded);
    assert!(sentences.decided_false.is_empty(), "{sentences:?}");
    match record(&inputs, ReadingModeArg::Default).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::DECLARATION, "{cause}");
            assert!(cause.contains("sort-parameter-variant"), "{cause}");
        }
        other => panic!("{other:?}"),
    }
    match record(&inputs, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{cause}");
            assert!(cause.contains("constructor-attribute-meaning"), "{cause}");
        }
        other => panic!("{other:?}"),
    }
}

/// UNITCONTRA-2's decided control: two unit laws outside the fragments, each with its own
/// meeting resting on no reading, each a sentence decided false, and the no model names the
/// union of their entries. `c` at `S` is written one way and `y`, written apart from `e` with no
/// one-value sentence, has a value by kk:t400's existence (an element both its readings state):
/// meeting (b), t400 recorded and not named (t836 naming line, 2026-12-05). `d` at `T` meets (b)
/// with `z` written one value: {t100, t836}, recording nothing (every meeting is t836's construct,
/// a8's OVLTOP-4d ruling 2 (b)). The reading-free meeting outranks the one recording t400 (KCore
/// R3), so the answer is `nomodel{t100, t836}` in both modes, recording no reading (before the
/// naming line, `nomodel{t100, t400}`).
#[test]
fn unit_laws_each_with_its_own_meeting_answer_the_union_of_their_entries() {
    let mut sentences = vec![
        "sort SortS{} []".to_owned(),
        "symbol Lble{}() : SortS{} []".to_owned(),
        "symbol Lbly{}() : SortS{} []".to_owned(),
        format!("symbol Lblc{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [{UNIT_ATTRIBUTE}]"),
        one_way("Lblc", "SortS{}"),
        apart("Lble", "Lbly", "SortS{}"),
    ];
    sentences.extend(second_unit_law("written"));
    let inputs = (
        format!(
            "[]\nmodule M\n{}endmodule []\n",
            sentences
                .iter()
                .map(|sentence| format!("  {sentence}\n"))
                .collect::<String>()
        ),
        "Lblc{}(Lbly{}(), Lble{}())".to_owned(),
        "M".to_owned(),
    );
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(sentences.undecided.is_empty(), "{sentences:?}");
    assert_eq!(
        sentences
            .decided_false
            .iter()
            .map(|sentence| (
                sentence.form,
                sentence.sentence.as_str(),
                sentence.ingredient
            ))
            .collect::<Vec<_>>(),
        [
            (
                UndecidedForm::UnitLaw,
                "the unit law of Lblc with Lble",
                Some("kk:t400-ctor-functional")
            ),
            (
                UndecidedForm::UnitLaw,
                "the unit law of Lbld with Lble2",
                None
            ),
        ],
        "{sentences:?}"
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = record(&inputs, mode);
        match &record.answer {
            DirectAnswer::NoModel { entries, cause } => assert_eq!(
                entries,
                &BTreeSet::from(["kk:t100-ctor-unit", "kk:t836-written-facts-no-denotation"]),
                "{mode:?}: {cause}"
            ),
            other => panic!("{mode:?}: {other:?}"),
        }
        assert!(
            record.readings.is_empty(),
            "{mode:?}: {:?}",
            record.readings
        );
    }
}

/// UNITCONTRA-3 (KCore R3, 2026-12-04): the whole-text route and the direct record answer one id
/// set, the same-rank union: the union of the entries of the meetings at the top rank, a meeting
/// resting on no reading above one resting on a reading. Ids are part of the value, so a route
/// naming another set gives another answer.
///
/// `c` at `S` is written one way, and `x`, written one value, is written apart from `e`: meeting
/// (b) on the written facts alone, kk:t100-ctor-unit's no model under every reading. Beside it, a
/// second law `d` at `T`:
/// - (A) `"one-value"`: `d`'s own meeting (c) reads `e2` one element by kk:t400's `one-value`
///   alone, a reading. It ranks below `c`'s, so the answer is `nomodel{t100}`, and no mode
///   records `one-value`, since the answer does not rest on it.
/// - (B) `"existence"`: `d`'s own meeting (b) uses `z`'s element, which only kk:t400's existence
///   supplies (the at-least part both its readings share). t400, supplying only that value
///   count, is recorded and not named (t836 naming line, 2026-12-05), so the meeting ranks below
///   `c`'s reading-free one and adds nothing: `nomodel{t100}` (before, `nomodel{t100, t400}`).
///
/// Each text is checked to be what it claims (`unit_law_meetings`), then both routes are asked in
/// both modes: the whole text's decided no model (`read_sentences`) and the direct record name
/// the same set, that set, recording no reading.
#[test]
fn both_routes_answer_the_same_rank_union_of_unit_law_meetings() {
    for (meeting, expected) in [
        // Every t100 meeting is t836's construct (a8's OVLTOP-4d ruling 2 (b)).
        (
            "one-value",
            vec!["kk:t100-ctor-unit", "kk:t836-written-facts-no-denotation"],
        ),
        (
            "existence",
            vec!["kk:t100-ctor-unit", "kk:t836-written-facts-no-denotation"],
        ),
    ] {
        let one_way_c = one_way("Lblc", "SortS{}");
        let mut extra = vec![one_way_c.as_str()];
        let second = second_unit_law(meeting);
        extra.extend(second.iter().map(String::as_str));
        let inputs = unit_text(UNIT_ATTRIBUTE, &extra);
        let parsed = parse_definition(&inputs.0).unwrap();
        let meetings = unit_law::unit_law_meetings(&parsed, &inputs.2);
        let [(c_law, Some(c_meeting)), (d_law, Some(d_meeting))] = meetings.as_slice() else {
            panic!("{meeting}: {meetings:?}");
        };
        assert_eq!((c_law.symbol, d_law.symbol), ("Lblc", "Lbld"), "{meeting}");
        assert!(
            c_meeting.rests_on_no_reading() && c_meeting.ingredient().is_none(),
            "{meeting}: {c_meeting:?}"
        );
        match meeting {
            "one-value" => assert!(
                d_meeting.one_value_reading && !d_meeting.constructor_facts,
                "{meeting}: {d_meeting:?}"
            ),
            _ => assert!(
                d_meeting.rests_on_no_reading()
                    && d_meeting.ingredient() == Some(unit_law::VALUE_COUNT_ENTRY),
                "{meeting}: {d_meeting:?}"
            ),
        }
        let expected: BTreeSet<&str> = expected.into_iter().collect();
        let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
        let sentences = read_sentences(&parsed, &inputs.2, &loaded);
        assert!(sentences.undecided.is_empty(), "{meeting}: {sentences:?}");
        let mut decided = vec!["the unit law of Lblc with Lble"];
        if meeting == "existence" {
            decided.push("the unit law of Lbld with Lble2");
        }
        assert_eq!(
            sentences
                .decided_false
                .iter()
                .map(|sentence| sentence.sentence.as_str())
                .collect::<Vec<_>>(),
            decided,
            "{meeting}: {sentences:?}"
        );
        let whole_text = sentences.no_model_entries();
        assert_eq!(whole_text, expected, "{meeting}: the whole-text route");
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let record = record(&inputs, mode);
            match &record.answer {
                DirectAnswer::NoModel { entries, cause } => assert_eq!(
                    entries, &whole_text,
                    "{meeting}, {mode:?}: the direct record against the whole text: {cause}"
                ),
                other => panic!("{meeting}, {mode:?}: {other:?}"),
            }
            assert!(
                record.readings.is_empty(),
                "{meeting}, {mode:?}: {:?}",
                record.readings
            );
        }
    }
}

/// With no element stated for `a` or `b` (each declared `function{}()`, which t400's reader's
/// test leaves out, and no one-value sentence written), `a` and `b` may both denote the empty
/// set, which meets `a = b` and their apartness: not a no model, and the run's finals stand in
/// both modes.
#[test]
fn a_class_written_equal_and_apart_with_no_element_keeps_its_run() {
    carrier_finals_stand(
        "a = b, a apart from b, no element",
        &apart_class_text("function{}()", false, A_EQUATION_B, ("Lbla", "Lblb")),
    );
}

/// At a sort hooked `BOOL.Bool`, `a = true` and `b = a` by equation axioms and `a` written apart
/// from `b`, with no one-value sentence written and `a`, `b` declared `function{}()` (which
/// t400's reader's test leaves out): the class's element is the literal's, one value by
/// kk:t405-hook-attribute D, so t405 is named beside t836 (an ingredient t836 (f) does not
/// admit), in both modes.
#[test]
fn a_class_written_equal_and_apart_with_a_bool_literal_names_t405() {
    let text = r#"[]
module APART-CLASS-BOOL
  hooked-sort SortB{} [hook{}("BOOL.Bool")]
  sort SortP{} []
  symbol Lbla{}() : SortB{} [function{}()]
  symbol Lblb{}() : SortB{} [function{}()]
  symbol Lblgo{}() : SortP{} [constructor{}()]
  axiom{R} \implies{R}(\and{R}(\top{R}(), \top{R}()), \equals{SortB{}, R}(Lbla{}(), \and{SortB{}}(\dv{SortB{}}("true"), \top{SortB{}}()))) []
  axiom{R} \implies{R}(\and{R}(\top{R}(), \top{R}()), \equals{SortB{}, R}(Lblb{}(), \and{SortB{}}(Lbla{}(), \top{SortB{}}()))) []
  axiom{} \not{SortB{}} (\and{SortB{}} (Lbla{}(), Lblb{}())) []
endmodule []
"#;
    answers_no_model(
        "a = true, b = a, a apart from b",
        &(
            text.to_owned(),
            "Lblgo{}()".to_owned(),
            "APART-CLASS-BOOL".to_owned(),
        ),
        UndecidedForm::WrittenEqualityApart,
        &BTreeSet::from([
            "kk:t405-hook-attribute".to_owned(),
            "kk:t836-written-facts-no-denotation".to_owned(),
        ]),
    );
}

/// The set a no model names where two literals' values (kk:t405-hook-attribute D) take part.
fn t405_t836() -> BTreeSet<String> {
    BTreeSet::from([
        "kk:t405-hook-attribute".to_owned(),
        "kk:t836-written-facts-no-denotation".to_owned(),
    ])
}

/// A text whose constant `a`, declared `function{}()` at a sort hooked `hook`, is given the
/// literals `one` and `other` by two unconditional equation axioms, which make the three one set;
/// no apartness is written. The start is `go`, of another sort, which no rewrite axiom moves.
fn literal_class_text(hook: &str, one: &str, other: &str) -> (String, String, String) {
    literal_class_text_at(
        &format!(r#"hooked-sort SortX{{}} [hook{{}}("{hook}")]"#),
        "SortX{}",
        one,
        other,
    )
}

/// [`literal_class_text`] at the sort `sort`, which the sort declarations `declarations` declare.
fn literal_class_text_at(
    declarations: &str,
    sort: &str,
    one: &str,
    other: &str,
) -> (String, String, String) {
    let equation = |literal: &str| {
        format!(
            r#"axiom{{R}} \implies{{R}}(\and{{R}}(\top{{R}}(), \top{{R}}()), \equals{{{sort}, R}}(Lbla{{}}(), \and{{{sort}}}(\dv{{{sort}}}("{literal}"), \top{{{sort}}}()))) []"#
        )
    };
    (
        format!(
            r#"[]
module LITERAL-CLASS
  {declarations}
  sort SortP{{}} []
  symbol Lbla{{}}() : {sort} [function{{}}()]
  symbol Lblgo{{}}() : SortP{{}} [constructor{{}}()]
  {}
  {}
endmodule []
"#,
            equation(one),
            equation(other)
        ),
        "Lblgo{}()".to_owned(),
        "LITERAL-CLASS".to_owned(),
    )
}

/// Two literals that kk:t405-hook-attribute D gives different values, made one set by written
/// equation axioms, leave the text no model with no written apartness: D states each literal one
/// element and the two apart, so `nomodel{t405, t836}` in both modes (KCore, 2026-12-04, lane
/// FINCARRIER-3), at Int, String, Bytes, Bool and a Float pair whose values K's text states.
/// Before, these texts answered go's finals. The cause ([`answers_no_model`]): without the
/// whole-text step the runs give their finals; and `7` with `07` at Int, one integer by D, keep
/// the run.
///
/// A NaN literal against a number of its own format, an infinity included, is such a pair (KCore,
/// 2026-12-04, lane FINCARRIER-4, Q-F2): the token NaN writes a NaN datum of its format
/// (domains.md:1497, 1541), which is no number, so whichever NaN it names it is not 1.0's
/// element. Before, these answered go's finals, a NaN side stating nothing; two NaNs and a NaN
/// of another format refuse ([`literal_classes_whose_apartness_is_unruled_refuse`]).
#[test]
fn literals_of_different_values_made_one_set_are_apart_with_no_model() {
    for (hook, one, other) in [
        ("INT.Int", "1", "2"),
        ("STRING.String", "ab", "ac"),
        ("BYTES.Bytes", "ab", "ac"),
        ("BOOL.Bool", "true", "false"),
        ("FLOAT.Float", "1.0", "2.0"),
        ("FLOAT.Float", "NaN", "1.0"),
        ("FLOAT.Float", "NaNf", "-Infinityf"),
    ] {
        answers_no_model(
            &format!("{hook}: a = {one}, a = {other}"),
            &literal_class_text(hook, one, other),
            UndecidedForm::WrittenEqualityApart,
            &t405_t836(),
        );
    }
    carrier_finals_stand(
        "INT.Int: a = 7, a = 07",
        &literal_class_text("INT.Int", "7", "07"),
    );
}

/// FINCARRIER-2's refusal of true and false merged moves: on the cycle of four, `a` written
/// apart from `b` and `d`, `a = true` and `a = false` by equation axioms make the two literals one
/// set, which kk:t405-hook-attribute D states are two elements: `nomodel{t405, t836}` in both
/// modes, not the carrier's ticket (before, it refused with `KK-KRUST-L3-FINITE-APART`).
#[test]
fn bool_literals_merged_on_an_apart_cycle_have_no_model() {
    answers_no_model(
        "a = true, a = false on the cycle of four",
        &even_cycle(&[
            r#"\implies{R}(\and{R}(\top{R}(), \top{R}()),\equals{SortB{}, R}(Lbla{}(), \and{SortB{}}(\dv{SortB{}}("true"), \top{SortB{}}())))"#,
            r#"\implies{R}(\and{R}(\top{R}(), \top{R}()),\equals{SortB{}, R}(Lbla{}(), \and{SortB{}}(\dv{SortB{}}("false"), \top{SortB{}}())))"#,
        ]),
        UndecidedForm::WrittenEqualityApart,
        &t405_t836(),
    );
}

/// A class written equal and apart whose members are declared `function{}()` beside `total{}()`,
/// with no one-value sentence written: kk:t465-total-with-function states each one value at every
/// argument, so the class has an element and the text no model, `nomodel{t465, t836}` in both
/// modes (KCore, 2026-12-04, lane FINCARRIER-3). Before, it answered go's finals. The cause:
/// `function{}()` alone states no element and keeps the run
/// ([`a_class_written_equal_and_apart_with_no_element_keeps_its_run`]).
#[test]
fn a_class_written_equal_and_apart_of_total_functions_names_t465() {
    answers_no_model(
        "a = b, a apart from b, function and total",
        &apart_class_text(
            "function{}(), total{}()",
            false,
            A_EQUATION_B,
            ("Lbla", "Lblb"),
        ),
        UndecidedForm::WrittenEqualityApart,
        &BTreeSet::from([
            "kk:t465-total-with-function".to_owned(),
            "kk:t836-written-facts-no-denotation".to_owned(),
        ]),
    );
}

/// `inputs`' no model rests on the reading `reading` (its id holds `reading_name`) and no other:
/// no sentence of the text is decided false under every reading; a default run answers
/// `nomodel(entries)` recording the reading, and a strict run stops at its point.
fn no_model_rests_on(
    context: &str,
    inputs: &(String, String, String),
    entries: &BTreeSet<String>,
    reading_name: &str,
) {
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(
        sentences.decided_false.is_empty(),
        "{context}: {sentences:?}"
    );
    let default = record(inputs, ReadingModeArg::Default);
    match &default.answer {
        DirectAnswer::NoModel { entries: given, .. } => {
            let given: BTreeSet<String> = given.iter().map(|entry| (*entry).to_owned()).collect();
            assert_eq!(&given, entries, "{context}");
        }
        other => panic!("{context} in default mode: {other:?}"),
    }
    assert!(
        default.readings.iter().any(|id| id.ends_with(reading_name)),
        "{context}: {default:?}"
    );
    match record(inputs, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{context}: {cause}");
        }
        other => panic!("{context} in strict mode: {other:?}"),
    }
}

/// A class written equal and apart whose members are declared `function{}()` and
/// `functional{}()`, with no one-value sentence written: their element rests on
/// kk:t397-functional-attribute-alone's `functional-axiom` (unsettled), so a default run answers
/// `nomodel{t836}` recording that reading, and a strict run stops at
/// functional-attribute-meaning (KCore, 2026-12-04, lane FINCARRIER-3). Before, both modes
/// answered go's finals. The cause: `function{}()` alone keeps the run
/// ([`a_class_written_equal_and_apart_with_no_element_keeps_its_run`]).
#[test]
fn a_class_written_equal_and_apart_of_functional_alone_rests_on_t397() {
    no_model_rests_on(
        "a = b, a apart from b, function and functional",
        &apart_class_text(
            "function{}(), functional{}()",
            false,
            A_EQUATION_B,
            ("Lbla", "Lblb"),
        ),
        &BTreeSet::from(["kk:t836-written-facts-no-denotation".to_owned()]),
        "functional-axiom",
    );
}

/// The two zero tokens of binary64 made one set: two elements only under `written-sign` of
/// float-zero-literal-sign (kk:t290-float-literal-neg-zero), so a default run answers
/// `nomodel{t405, t836}` recording it and a strict run stops at the point (KCore, 2026-12-04,
/// lane FINCARRIER-3). The cause: `0.0` with `0.00`, one zero of one sign, keeps the run.
#[test]
fn float_zeros_made_one_set_are_apart_under_written_sign() {
    no_model_rests_on(
        "FLOAT.Float: a = 0.0, a = -0.0",
        &literal_class_text("FLOAT.Float", "0.0", "-0.0"),
        &t405_t836(),
        "written-sign",
    );
    carrier_finals_stand(
        "FLOAT.Float: a = 0.0, a = 0.00",
        &literal_class_text("FLOAT.Float", "0.0", "0.00"),
    );
}

/// A class merging two literals whose identity K's text does not state in every reading refuses
/// with `KK-KRUST-L3-FINITE-APART` in both modes (KCore, 2026-12-04, lane FINCARRIER-4, Q-F1): a
/// run treats the two as one element or as two, and either may be false. Two NaN literals of one
/// format (`NaN` and `NaNd`, one stored text: which NaN each names kk:t90-float-literal-forms
/// leaves open), two NaNs of two formats (`NaN` and `NaNf`), a NaN against another format's
/// number (`NaNf` and `1.0`), an above-range Float
/// (`1.0e400` and `2.0`), an MInt pair at a width, and a sort with no builtin hook's `\dv`s.
/// Before, every one of these answered go's finals (FINCARRIER-3's contrast "NaN and NaNf, the
/// run stands" among them). The cause ([`refuses_inputs`]): without the refusal the runs give
/// their finals; and `7` with `07` at Int keeps the run
/// ([`literals_of_different_values_made_one_set_are_apart_with_no_model`]).
#[test]
fn literal_classes_whose_apartness_is_unruled_refuse() {
    for (context, inputs) in [
        (
            "FLOAT.Float: a = NaN, a = NaNd",
            literal_class_text("FLOAT.Float", "NaN", "NaNd"),
        ),
        (
            "FLOAT.Float: a = NaN, a = NaNf",
            literal_class_text("FLOAT.Float", "NaN", "NaNf"),
        ),
        (
            "FLOAT.Float: a = NaNf, a = 1.0",
            literal_class_text("FLOAT.Float", "NaNf", "1.0"),
        ),
        (
            "FLOAT.Float: a = 1.0e400, a = 2.0",
            literal_class_text("FLOAT.Float", "1.0e400", "2.0"),
        ),
        (
            "MINT.MInt at width 8: a = 1p8, a = 2p8",
            literal_class_text_at(
                r#"hooked-sort SortMInt{S} [hook{}("MINT.MInt"), hasDomainValues{}()]
  sort Sort8{} []"#,
                "SortMInt{Sort8{}}",
                "1p8",
                "2p8",
            ),
        ),
        (
            "a sort with no hook: a = x, a = y",
            literal_class_text_at("sort SortX{} [hasDomainValues{}()]", "SortX{}", "x", "y"),
        ),
    ] {
        refuses_inputs(
            context,
            &inputs,
            UndecidedForm::FiniteCarrierApart,
            tickets::FINITE_APART,
        );
    }
}

/// A hooked `INT.add` declared at `(L, L) : N`, `L` with no hook, so the hook gives it no value
/// there under `hook-carries`, declared `function{}()`, `total{}()` and `functional{}()`:
/// kk:t465-total-with-function states its one value at every argument with `functional{}()`
/// present (function's at-most part and total's at-least part hold verbatim beside it; KCore,
/// 2026-12-04, lane FINCARRIER-4, Q-F3), so `hook_silence` finds it with t465 alone (the entry
/// that states the no model there, not t836: a8's OVLTOP-4d ruling 2 (ii)), a
/// default run answers that no model recording `hook-carries` alone (no t397 reading), and a
/// strict run stops at hook-at-declared-sort, not at t397's point. Before, `functional{}()` set
/// the t465 fact aside.
#[test]
fn a_hook_silence_beside_function_total_and_functional_names_t465() {
    let text = r#"[]
module M
  sort SortS{} []
  hooked-sort SortN{} [hook{}("INT.Int")]
  sort SortL{} []
  symbol Lblgo{}() : SortS{} []
  symbol Lbldone{}() : SortS{} []
  hooked-symbol Lblplus{}(SortL{}, SortL{}) : SortN{} [function{}(), total{}(), functional{}(), hook{}("INT.add")]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbldone{}())) []
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblgo{}(), Lbldone{}())) []
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lbldone{}()) []
endmodule []
"#;
    let parsed = parse_definition(text).unwrap();
    let found = hook_silence(&parsed, "M").expect("plus's hook is silent at (L, L)");
    assert_eq!(
        found.entries,
        BTreeSet::from(["kk:t465-total-with-function"]),
        "{found:?}"
    );
    let inputs = (text.to_owned(), "Lblgo{}()".to_owned(), "M".to_owned());
    let default = record(&inputs, ReadingModeArg::Default);
    assert!(
        matches!(&default.answer, DirectAnswer::NoModel { .. })
            && !default.readings.is_empty()
            && default
                .readings
                .iter()
                .all(|id| id.ends_with("hook-carries")),
        "{default:?}"
    );
    match record(&inputs, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{cause}");
            assert!(cause.contains("hook-at-declared-sort"), "{cause}");
        }
        other => panic!("strict: {other:?}"),
    }
}

/// OVLAP's P1 ([`OVERLAP_P1`]): `a`, a function constant, equated with the constructor `b` by
/// `a() = b()`, and `f`'s two equations of one number at `\in(X0, a())` (value 1) and
/// `\in(X0, b())` (value 2). The equation makes the two memberships one, so both equations apply
/// at `b()` and state two values: no model under every reading (kk:t836-written-facts-no-denotation
/// (a)). The run matched `a()` as written: against `b()` neither matched nor refuted, so the
/// second equation applied alone and `go` answered `box(2)` in default mode (a wrong value), and
/// a strict run stopped at functional-attribute-meaning, which misstates what the answer rests
/// on. Now the text refuses in both modes at the equated argument (k-rust-a8's ruling of
/// 2026-12-04: interim refusal is right); without the refusal the run still gives its final,
/// which is what the refusal withholds.
///
/// Both equations are found, the first applying `a` (a function) and the second `b`. `b` heads
/// the right side of `a() = b()`, whose other side is headed by `a`, which the no-junk sentence
/// lists: a function generator, not a function that leaves a generator free, so the equation
/// equates two generator terms and ties `b` (k-rust-a8's tie rule of 2026-12-05, OVLAP-3). Moved
/// by that rule (OVLAP-2 found the first alone, `b` heading only a right side); the answer, a
/// refusal at this form, is unchanged.
#[test]
fn an_equation_overlap_through_an_equated_argument_refuses() {
    let inputs = (
        OVERLAP_P1.to_owned(),
        "Lblgo{}()".to_owned(),
        "P1".to_owned(),
    );
    refuses_inputs(
        "P1",
        &inputs,
        UndecidedForm::EquationArgumentEquated,
        tickets::EQ_ARG_EQUATED,
    );
    // Moved (FREEGEN-3b): `a() = b()` is a function-value equation (`a` a function heads it),
    // which equates no constructor terms (t396 (4); k-rust-a8's ruling 1), so Layer 1 keeps `b`
    // apart and the tie class, which reads Layer 1, no longer holds it. The equation applying
    // `a` is still found and the text still refuses.
    let found = found(&inputs.0, &inputs.2);
    assert_eq!(
        found.iter().map(|found| found.form).collect::<Vec<_>>(),
        [UndecidedForm::EquationArgumentEquated],
        "{found:?}"
    );
    assert!(found[0].sentence.contains("applies Lbla"), "{found:?}");
}

/// Contrasts of [`an_equation_overlap_through_an_equated_argument_refuses`]: `a` a free
/// constructor with no equation ([`OVERLAP_FREE_A`]), whose pattern the run decides against
/// `b()`, finds no sentence of the form and answers `box(1)` in default mode. With `a() = c()`,
/// `c` written apart from `b` ([`OVERLAP_A_IS_C`]), the two memberships are apart, so no overlap;
/// but the run matches `a()` as written against `c()` and leaves `f(c())` unevaluated
/// (`box(f(c()))`), and no check decides the membership by `a`'s equation, so the text refuses
/// as P1 does (interim: deciding it by the equation would answer `box(1)`).
#[test]
fn an_equation_overlap_contrasts_through_a_free_or_equated_argument() {
    let free = (
        OVERLAP_FREE_A.to_owned(),
        "Lblgo{}()".to_owned(),
        "P1".to_owned(),
    );
    assert!(found(&free.0, &free.2).is_empty());
    match record(&free, ReadingModeArg::Default).answer {
        DirectAnswer::Finals(finals) => assert_eq!(
            finals,
            [parse_pattern(r#"Lblbox{}(\dv{SortInt{}}("1"))"#).unwrap()]
        ),
        other => panic!("free a: {other:?}"),
    }
    let equated = (
        OVERLAP_A_IS_C.to_owned(),
        "Lblgo{}()".to_owned(),
        "P1".to_owned(),
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(&equated, mode).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(
                    ticket,
                    tickets::EQ_ARG_EQUATED,
                    "a = c in {mode:?}: {cause}"
                );
                assert!(
                    cause.contains("equation-argument-equated"),
                    "a = c in {mode:?}: {cause}"
                );
            }
            other => panic!("a = c in {mode:?}: {other:?}"),
        }
    }
}

/// [`OVERLAP_P1`] with `a` a free constructor with a written one-value sentence and no
/// equation.
const OVERLAP_FREE_A: &str = r#"[]
module P1
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortD{} []
  sort SortP{} []
  symbol Lbla{}() : SortD{} [constructor{}(), functional{}()]
  symbol Lblb{}() : SortD{} [constructor{}(), functional{}()]
  symbol Lblgo{}() : SortP{} [constructor{}(), functional{}()]
  symbol Lblbox{}(SortInt{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblf{}(SortD{}) : SortInt{} [function{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lbla{}())) []
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblb{}())) []
  axiom{} \not{SortD{}} (\and{SortD{}} (Lbla{}(), Lblb{}())) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lbla{}()), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortD{}), \and{SortInt{}} (\dv{SortInt{}}("1"), \top{SortInt{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lblb{}()), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortD{}), \and{SortInt{}} (\dv{SortInt{}}("2"), \top{SortInt{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblgo{}(), Lblbox{}(Lblf{}(Lbla{}()))) []
endmodule []
"#;

/// [`OVERLAP_P1`] with `a() = c()`, `c` a constructor with a written one-value sentence written
/// apart from `b`, listed in the no-junk sentence.
const OVERLAP_A_IS_C: &str = r#"[]
module P1
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortD{} []
  sort SortP{} []
  symbol Lbla{}() : SortD{} [function{}(), functional{}()]
  symbol Lblb{}() : SortD{} [constructor{}(), functional{}()]
  symbol Lblc{}() : SortD{} [constructor{}(), functional{}()]
  symbol Lblgo{}() : SortP{} [constructor{}(), functional{}()]
  symbol Lblbox{}(SortInt{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblf{}(SortD{}) : SortInt{} [function{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lbla{}())) []
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblb{}())) []
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblc{}())) []
  axiom{} \not{SortD{}} (\and{SortD{}} (Lblb{}(), Lblc{}())) []
  axiom{} \or{SortD{}} (Lbla{}(), Lblb{}(), Lblc{}(), \bottom{SortD{}}()) [constructor{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lbla{}()), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortD{}), \and{SortInt{}} (\dv{SortInt{}}("1"), \top{SortInt{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lblb{}()), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortD{}), \and{SortInt{}} (\dv{SortInt{}}("2"), \top{SortInt{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortD{}, R} (Lbla{}(), \and{SortD{}} (Lblc{}(), \top{SortD{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblgo{}(), Lblbox{}(Lblf{}(Lbla{}()))) []
endmodule []
"#;

/// OVLAP's probe P1, verbatim.
const OVERLAP_P1: &str = r#"[]
module P1
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortD{} []
  sort SortP{} []
  symbol Lbla{}() : SortD{} [function{}(), functional{}()]
  symbol Lblb{}() : SortD{} [constructor{}(), functional{}()]
  symbol Lblgo{}() : SortP{} [constructor{}(), functional{}()]
  symbol Lblbox{}(SortInt{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblf{}(SortD{}) : SortInt{} [function{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lbla{}())) []
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblb{}())) []
  axiom{} \or{SortD{}} (Lbla{}(), Lblb{}(), \bottom{SortD{}}()) [constructor{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lbla{}()), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortD{}), \and{SortInt{}} (\dv{SortInt{}}("1"), \top{SortInt{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lblb{}()), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortD{}), \and{SortInt{}} (\dv{SortInt{}}("2"), \top{SortInt{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortD{}, R} (Lbla{}(), \and{SortD{}} (Lblb{}(), \top{SortD{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblgo{}(), Lblbox{}(Lblf{}(Lbla{}()))) []
endmodule []
"#;

/// OVLAP-2's probe at a function root: `a` a function constant with no equation, one element
/// by its written one-value sentence, beside the constructor `b`, and `f`'s two equations of one
/// number at `\in(X0, a())` (value 1) and `\in(X0, b())` (value 2), `go => box(f(a()))`.
///
/// - [`OVERLAP_FUNCTION_ROOT`]: no sentence fixes `a`'s element. In a model where it is `b`'s,
///   both equations apply at it and state 1 and 2, so that interpretation is no model
///   (kk:t836-written-facts-no-denotation (a)); in every model `a()` is apart from `b()`, only
///   the first equation applies at `a()`, and the answer is `box(1)`. Its constructor
///   `s : D -> D`, which no sentence applies, keeps `D` infinite under
///   kk:t396-ctor-attribute-alone's default no junk (`D` has no written no-junk sentence):
///   without it the default confines `D` to `b`'s element, the text is the no-junk one below,
///   and `a`, no generator, refuses there first (AUDIT396-5).
/// - [`OVERLAP_FUNCTION_ROOT_NO_JUNK`]: the same without `s`, with the no-junk sentence
///   `\or(b(), \bottom)`.
///   Every element of `D` is then `b`'s, so `a()` is `b()` in every interpretation, both
///   equations apply there and state two values: no model under every reading (t836 (a)).
///
/// The run matches `\in(X0, a())` against `a()` as written and leaves `\in(X0, b())` against
/// `a()` neither matched nor refuted, so the first equation applied alone: before OVLAP-2,
/// `box(1)` in default mode for both texts (kore-exec run and search gave the same), a WRONG
/// VALUE for the no-junk one; a strict run stopped at functional-attribute-meaning, which
/// misstates what the no-junk text's answer rests on. Now `a`, a function, is no free generator,
/// and both texts refuse in both modes at the argument (k-rust-a8's OVLAP-2 ruling of
/// 2026-12-04: refusing at function roots is right for now); the first text's `box(1)` is lost
/// until the overlap is decided.
///
/// Moved (cause: OVLAP-2 meets NJONE-6: a reading-free refusal outranks the count refusal,
/// NJONE-2's refusing_sentence order; no value moved): the no-junk text also states a no-junk
/// bound, `\or(b(), \bottom)` confining `D` to one element beside `a`, a function no sentence
/// determines, resting on t400's one-value and t397's functional-axiom. It is found beside the
/// equated argument, which, resting on no reading, is the refusal both modes report.
#[test]
fn an_equation_overlap_through_a_function_root_argument() {
    let bound = UndecidedForm::NoJunkBound(ValueCountReadings::BOTH);
    for (name, text, forms) in [
        (
            "function root",
            OVERLAP_FUNCTION_ROOT,
            &[UndecidedForm::EquationArgumentEquated][..],
        ),
        (
            "function root, no-junk",
            OVERLAP_FUNCTION_ROOT_NO_JUNK,
            &[bound, UndecidedForm::EquationArgumentEquated][..],
        ),
    ] {
        let inputs = (text.to_owned(), "Lblgo{}()".to_owned(), "P1".to_owned());
        refuses_inputs(
            name,
            &inputs,
            UndecidedForm::EquationArgumentEquated,
            tickets::EQ_ARG_EQUATED,
        );
        let found = found(&inputs.0, &inputs.2);
        assert_eq!(
            found.iter().map(|found| found.form).collect::<Vec<_>>(),
            forms,
            "{name}: {found:?}"
        );
        assert!(
            found
                .iter()
                .all(|found| found.form != UndecidedForm::EquationArgumentEquated
                    || found.sentence.contains("applies Lbla")),
            "{name}: {found:?}"
        );
    }
}

/// The tie closure triggers the refusal ([`UndecidedForm::EquationArgumentEquated`], OVLAP-2),
/// not only a symbol heading an equation of its own:
/// - [`OVERLAP_COMM_ARGUMENT`]: `f`'s argument `\in(X0, p(b(), c()))` with `p` declared
///   `comm{}()`, beside `\in(X0, p(c(), b()))`: the law makes the two one set. Found; the text
///   refuses first at its unread comm law (`KK-KRUST-L3-UNREAD-CONVENTION-LAW`): this form is
///   last in form order, so another refusing sentence names its own.
/// - [`OVERLAP_RIGHT_SIDE_TIE`]: `c` a constructor that heads only the RIGHT side of an equation
///   (`x() = c()`), in `f`'s argument `\in(X0, c())` beside `\in(X0, b())`. `x` is a function, and
///   a function-headed other side leaves a generator free (k-rust-a8's tie rule of 2026-12-05,
///   OVLAP-3: the equation gives `x`'s value and makes no two generator terms one; so the
///   prelude's `append(kseq(..), T) = kseq(..)` leaves `kseq` free), so it is not found and
///   answers `box(1)` in default mode, the value its sentences state: `c` is written apart from
///   `b`, so only the first equation applies at `c()`, whatever `x()` is.
#[test]
fn an_equation_overlap_through_a_tied_argument_refuses() {
    let right = (
        OVERLAP_RIGHT_SIDE_TIE.to_owned(),
        "Lblgo{}()".to_owned(),
        "P1".to_owned(),
    );
    assert!(
        found_of_form(&right, UndecidedForm::EquationArgumentEquated).is_empty(),
        "right-side tie"
    );
    match record(&right, ReadingModeArg::Default).answer {
        DirectAnswer::Finals(finals) => assert_eq!(
            finals,
            [parse_pattern(r#"Lblbox{}(\dv{SortInt{}}("1"))"#).unwrap()]
        ),
        other => panic!("right-side tie: {other:?}"),
    }
    let comm = (
        OVERLAP_COMM_ARGUMENT.to_owned(),
        "Lblgo{}()".to_owned(),
        "P1".to_owned(),
    );
    let found = found_of_form(&comm, UndecidedForm::EquationArgumentEquated);
    assert!(
        found.len() == 2
            && found
                .iter()
                .all(|sentence| sentence.contains("applies Lblp")),
        "{found:?}"
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(&comm, mode).answer {
            DirectAnswer::Unsupported { ticket, .. } => assert_eq!(
                ticket, "KK-KRUST-L3-UNREAD-CONVENTION-LAW",
                "comm in {mode:?}"
            ),
            other => panic!("comm in {mode:?}: {other:?}"),
        }
    }
}

/// [`OVERLAP_FREE_A`]'s shape with `c` (a constructor, one element, apart from `b`) heading the
/// right side of `x() = c()` (`x` a function constant), `f`'s equations at `\in(X0, c())` (1) and
/// `\in(X0, b())` (2), `go => box(f(c()))`.
const OVERLAP_RIGHT_SIDE_TIE: &str = r#"[]
module P1
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortD{} []
  sort SortP{} []
  symbol Lblx{}() : SortD{} [function{}(), functional{}()]
  symbol Lblb{}() : SortD{} [constructor{}(), functional{}()]
  symbol Lblc{}() : SortD{} [constructor{}(), functional{}()]
  symbol Lblgo{}() : SortP{} [constructor{}(), functional{}()]
  symbol Lblbox{}(SortInt{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblf{}(SortD{}) : SortInt{} [function{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblx{}())) []
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblb{}())) []
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblc{}())) []
  axiom{} \not{SortD{}} (\and{SortD{}} (Lblb{}(), Lblc{}())) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lblc{}()), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortD{}), \and{SortInt{}} (\dv{SortInt{}}("1"), \top{SortInt{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lblb{}()), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortD{}), \and{SortInt{}} (\dv{SortInt{}}("2"), \top{SortInt{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortD{}, R} (Lblx{}(), \and{SortD{}} (Lblc{}(), \top{SortD{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblgo{}(), Lblbox{}(Lblf{}(Lblc{}()))) []
endmodule []
"#;

/// `p : D x D -> E` a `comm{}()` constructor, `b` and `c` constructors of `D`, `f`'s equations
/// at `\in(X0, p(b(), c()))` (1) and `\in(X0, p(c(), b()))` (2), `go => box(f(p(b(), c())))`.
const OVERLAP_COMM_ARGUMENT: &str = r#"[]
module P1
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortD{} []
  sort SortE{} []
  sort SortP{} []
  symbol Lblb{}() : SortD{} [constructor{}(), functional{}()]
  symbol Lblc{}() : SortD{} [constructor{}(), functional{}()]
  symbol Lblp{}(SortD{}, SortD{}) : SortE{} [constructor{}(), functional{}(), comm{}()]
  symbol Lblgo{}() : SortP{} [constructor{}(), functional{}()]
  symbol Lblbox{}(SortInt{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblf{}(SortE{}) : SortInt{} [function{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblb{}())) []
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblc{}())) []
  axiom{} \not{SortD{}} (\and{SortD{}} (Lblb{}(), Lblc{}())) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortE{}, R} (X0:SortE{}, Lblp{}(Lblb{}(), Lblc{}())), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortE{}), \and{SortInt{}} (\dv{SortInt{}}("1"), \top{SortInt{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortE{}, R} (X0:SortE{}, Lblp{}(Lblc{}(), Lblb{}())), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortE{}), \and{SortInt{}} (\dv{SortInt{}}("2"), \top{SortInt{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblgo{}(), Lblbox{}(Lblf{}(Lblp{}(Lblb{}(), Lblc{}())))) []
endmodule []
"#;

/// [`OVERLAP_P1`] with `a` a function constant with no equation and no no-junk sentence.
const OVERLAP_FUNCTION_ROOT: &str = r#"[]
module P1
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortD{} []
  sort SortP{} []
  symbol Lbla{}() : SortD{} [function{}(), functional{}()]
  symbol Lblb{}() : SortD{} [constructor{}(), functional{}()]
  symbol Lbls{}(SortD{}) : SortD{} [constructor{}(), functional{}()]
  symbol Lblgo{}() : SortP{} [constructor{}(), functional{}()]
  symbol Lblbox{}(SortInt{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblf{}(SortD{}) : SortInt{} [function{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lbla{}())) []
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblb{}())) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lbla{}()), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortD{}), \and{SortInt{}} (\dv{SortInt{}}("1"), \top{SortInt{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lblb{}()), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortD{}), \and{SortInt{}} (\dv{SortInt{}}("2"), \top{SortInt{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblgo{}(), Lblbox{}(Lblf{}(Lbla{}()))) []
endmodule []
"#;

/// [`OVERLAP_FUNCTION_ROOT`] with the no-junk sentence of `D` listing `b` alone (and no `s`).
const OVERLAP_FUNCTION_ROOT_NO_JUNK: &str = r#"[]
module P1
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortD{} []
  sort SortP{} []
  symbol Lbla{}() : SortD{} [function{}(), functional{}()]
  symbol Lblb{}() : SortD{} [constructor{}(), functional{}()]
  symbol Lblgo{}() : SortP{} [constructor{}(), functional{}()]
  symbol Lblbox{}(SortInt{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblf{}(SortD{}) : SortInt{} [function{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lbla{}())) []
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblb{}())) []
  axiom{} \or{SortD{}} (Lblb{}(), \bottom{SortD{}}()) [constructor{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lbla{}()), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortD{}), \and{SortInt{}} (\dv{SortInt{}}("1"), \top{SortInt{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lblb{}()), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortD{}), \and{SortInt{}} (\dv{SortInt{}}("2"), \top{SortInt{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblgo{}(), Lblbox{}(Lblf{}(Lbla{}()))) []
endmodule []
"#;

/// The no-junk sentence of NJONE-5's probe 7 (KCore, 2026-12-05): `D = z() | s(D)`.
const COVERAGE_NO_JUNK: &str = r"  axiom{} \or{SortD{}} (Lblz{}(), \exists{SortD{}} (X:SortD{}, Lbls{}(X:SortD{})), \bottom{SortD{}}()) [constructor{}()]";
/// f's equation at z(): `f(z()) = \bottom`.
const COVERAGE_F_AT_Z: &str = r"  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lblz{}()), \top{R} ())), \equals{SortP{}, R} (Lblf{}(X0:SortD{}), \and{SortP{}} (\bottom{SortP{}} (), \top{SortP{}} ()))) []";
/// f's equation at s(X): `f(s(X)) = \bottom`.
const COVERAGE_F_AT_S: &str = r"  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lbls{}(X:SortD{})), \top{R} ())), \equals{SortP{}, R} (Lblf{}(X0:SortD{}), \and{SortP{}} (\bottom{SortP{}} (), \top{SortP{}} ()))) []";
/// The rule `go => f(h())`.
const COVERAGE_GO: &str = r"  axiom{} \rewrites{SortP{}} (Lblgo{}(), Lblf{}(Lblh{}())) []";
/// The rule `g(z()) => a()`.
const COVERAGE_G_AT_Z: &str = r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lblz{}()), Lbla{}()) []";
/// The rule `g(s(X)) => b()`.
const COVERAGE_G_AT_S: &str =
    r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lbls{}(X:SortD{})), Lblb{}()) []";
/// A hooked `Bool` and a condition `c()` on it, which no equation computes.
const COVERAGE_CONDITION: &str = r#"  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  symbol Lblc{}() : SortBool{} [function{}(), functional{}()]"#;
/// f's equation at z() under the condition: `f(z()) = \bottom requires c()`.
const COVERAGE_F_AT_Z_REQUIRES: &str = r#"  axiom{R} \implies{R} (\and{R} (\equals{SortBool{}, R} (Lblc{}(), \dv{SortBool{}}("true")), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lblz{}()), \top{R} ())), \equals{SortP{}, R} (Lblf{}(X0:SortD{}), \and{SortP{}} (\bottom{SortP{}} (), \top{SortP{}} ()))) []"#;
/// f's equation at z() otherwise: `f(z()) = \bottom [owise]`, its premise the negation of the
/// other's beside its own membership.
const COVERAGE_F_AT_Z_OWISE: &str = r#"  axiom{R} \implies{R} (\and{R} (\not{R} (\or{R} (\and{R} (\equals{SortBool{}, R} (Lblc{}(), \dv{SortBool{}}("true")), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lblz{}()), \top{R} ())), \bottom{R} ())), \and{R} (\in{SortD{}, R} (X0:SortD{}, Lblz{}()), \top{R} ())), \equals{SortP{}, R} (Lblf{}(X0:SortD{}), \and{SortP{}} (\bottom{SortP{}} (), \top{SortP{}} ()))) [owise{}()]"#;
/// The rule `g(s(z())) => b()`.
const COVERAGE_G_AT_S_Z: &str =
    r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lbls{}(Lblz{}())), Lblb{}()) []";
/// The rule `g(s(s(X))) => b()`.
const COVERAGE_G_AT_S_S: &str =
    r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lbls{}(Lbls{}(X:SortD{}))), Lblb{}()) []";

/// NJONE-5's probe 7 (KCore, 2026-12-05), with the sentences `sentences` beside the declarations
/// and the one-value sentences of h and go: z and s free constructors at D, h a one-value symbol
/// at D that is no generator, f : D -> P a function, g : D -> P, a and b constructors at P, and go
/// one value; started at `start`.
fn coverage_probe(module: &str, sentences: &[&str], start: &str) -> (String, String, String) {
    let definition = format!(
        r"[]
module {module}
  sort SortD{{}} []
  sort SortP{{}} []
  symbol Lblz{{}}() : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lbls{{}}(SortD{{}}) : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblh{{}}() : SortD{{}} []
  symbol Lblgo{{}}() : SortP{{}} []
  symbol Lbla{{}}() : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblb{{}}() : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblg{{}}(SortD{{}}) : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblf{{}}(SortD{{}}) : SortP{{}} [function{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblh{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblgo{{}}())) []
{}
endmodule []
",
        sentences.join("\n")
    );
    (definition, start.to_owned(), module.to_owned())
}

/// The forms of the sentences found in `inputs`' text.
fn found_forms(inputs: &(String, String, String)) -> Vec<UndecidedForm> {
    found(&inputs.0, &inputs.2)
        .iter()
        .map(|found| found.form)
        .collect()
}

/// `inputs` refuse in both modes naming the no-junk coverage's ticket.
fn refuses_at_coverage(context: &str, inputs: &(String, String, String)) {
    assert!(
        found_forms(inputs).contains(&UndecidedForm::NoJunkCoverage),
        "{context}: {:?}",
        found(&inputs.0, &inputs.2)
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(inputs, mode).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::NOJUNK_COVERAGE, "{context} in {mode:?}");
                assert!(cause.contains("nojunk-coverage"), "{context}: {cause}");
            }
            other => panic!("{context} in {mode:?}: {other:?}"),
        }
    }
}

/// KRS's COVERAGE controls (main 6473de425b), whose end is {} by default: no reading of the
/// run's points yields a final, and krust printing the final f(h()) is the wrong value (KCore,
/// 2026-12-05; NJCOV). D's elements are z's and s-terms', so h()'s element is covered by f's
/// equations, each `\bottom`: f(h()) is empty, and go, one element, has no successor under t03's
/// applied-blocks and is not final. The cover is stated by
/// - c5220: a written no-junk sentence (NJONE-5's probe 7);
/// - c5223: the same, h a function with no equation;
/// - c5222: no written no-junk sentence: kk:t396-ctor-attribute-alone's default reading
///   constructors-unless-equated states it from z's and s's `constructor{}()` (open on t03 and
///   t396; a refusal in both modes is sound, e1 2026-12-05).
///
/// The default run answered the final f(h()), matching f's patterns against h() as written; now
/// c5220 and c5223 refuse in both modes at the coverage ([`UndecidedForm::NoJunkCoverage`]), and
/// without the refusal the run still gives that final, which the refusal withholds. c5222's
/// coverage rests on t396's default reading ([`UndecidedForm::NoJunkCoverageByConstructors`],
/// NJCOV-2 (2)): its default run refuses at the coverage recording the reading, and its strict
/// run, naming no reading of constructor-attribute-meaning, stops open there (moved from the
/// coverage's refusal in Strict: that refusal took the reading's no junk silently).
#[test]
fn the_coverage_controls_refuse_where_the_no_junk_empties_the_application() {
    for name in [
        "c5220-coverage-nojunk-fn-empty-every-generator",
        "c5223-coverage-nojunk-fn-empty-at-function-arg",
    ] {
        let inputs = control(name);
        refuses_inputs(
            name,
            &inputs,
            UndecidedForm::NoJunkCoverage,
            tickets::NOJUNK_COVERAGE,
        );
        refuses_at_coverage(name, &inputs);
    }
    let name = "c5222-coverage-ctor-attr-nojunk-fn-empty";
    let inputs = control(name);
    assert!(
        found_forms(&inputs).contains(&UndecidedForm::NoJunkCoverageByConstructors),
        "{name}: {:?}",
        found(&inputs.0, &inputs.2)
    );
    for (mode, ticket) in [
        (ReadingModeArg::Default, tickets::NOJUNK_COVERAGE),
        (ReadingModeArg::Strict, tickets::STRICT_STOP),
    ] {
        match record(&inputs, mode).answer {
            DirectAnswer::Unsupported {
                ticket: given,
                cause,
            } => {
                assert_eq!(given, ticket, "{name} in {mode:?}: {cause}");
                assert!(cause.contains("nojunk-coverage-constructors"), "{cause}");
            }
            other => panic!("{name} in {mode:?}: {other:?}"),
        }
    }
}

/// c5221, the over-reach guard of the coverage (KRS COVERAGE): no no-junk sentence and no
/// `constructor{}()` on z or s, so nothing states that h()'s element is covered, and f(h()) may
/// have one where it is junk. Its default end is the residual `\and(f(h()), \not(go))`, which
/// krust's run gives: the form is not found, and the answer is the run's own, a final.
#[test]
fn the_coverage_guard_with_no_stated_no_junk_keeps_its_residual_final() {
    let name = "c5221-coverage-plain-generators-fn-junk-residual";
    let inputs = control(name);
    assert!(
        !found_forms(&inputs).contains(&UndecidedForm::NoJunkCoverage),
        "{name}: {:?}",
        found(&inputs.0, &inputs.2)
    );
    let (definition, start, module) = &inputs;
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let refused = record(&inputs, mode).answer;
        let unrefused =
            direct_record_unrefused(definition, module, start, BUDGET, mode, &[] as &[&str])
                .unwrap()
                .answer;
        assert_eq!(summary(&refused), summary(&unrefused), "{name} in {mode:?}");
        if mode == ReadingModeArg::Default {
            assert!(
                matches!(refused, DirectAnswer::Finals(_)),
                "{name}: {refused:?}"
            );
        }
    }
}

/// OVLAP-3's probe of c5184's shape ([`OVERLAP_UNIT_VARIABLE_SIDE`]): the written unit law
/// `K = c(K, e())` makes `d()` the set of `c(d(), e())`, so both of `f`'s equations apply at
/// `d()` and state 1 and 2: no model under every reading (kk:t836-written-facts-no-denotation
/// (a); under kk:t396-ctor-attribute-alone's default `c` is besides apart from `d`, which the law
/// contradicts). A value would be wrong. The load refuses the law in both of its shapes, before
/// any whole-text sentence is read, so no value is given in either mode: as a top-level
/// `\equals` it is a theory sentence k-rust does not read (krust-theory-sentence-unread), and in
/// kompile's `\implies` shape its variable left side is no equation the backend reads. The tie
/// [`tied_generators`] gives `c` here (a variable other side) is pinned in the library's own
/// tests (`whole_text::tests`); it is what the equated-argument form must meet if the load ever
/// reads such a law.
#[test]
fn a_unit_law_with_a_variable_side_over_an_equation_argument_is_refused_at_the_load() {
    for (name, text, cause) in [
        (
            "\\equals",
            OVERLAP_UNIT_VARIABLE_SIDE,
            "krust-theory-sentence-unread",
        ),
        (
            "\\implies",
            OVERLAP_UNIT_VARIABLE_SIDE_IMPLIES,
            "the equation does not have a shape the backend reads",
        ),
    ] {
        let inputs = (text.to_owned(), "Lblgo{}()".to_owned(), "P1".to_owned());
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            match record(&inputs, mode).answer {
                DirectAnswer::Unsupported {
                    ticket,
                    cause: given,
                } => {
                    assert_eq!(ticket, tickets::AXIOM, "{name} in {mode:?}: {given}");
                    assert!(given.contains(cause), "{name} in {mode:?}: {given}");
                }
                other => panic!("{name} in {mode:?}: {other:?}"),
            }
        }
    }
}

/// A partial cover (f stated only at z()): f(h()) may have an element at h() = s(d), so the
/// coverage form is not found and the text is answered as before.
#[test]
fn a_partial_coverage_keeps_the_run() {
    let inputs = coverage_probe(
        "NJCOV-PARTIAL",
        &[COVERAGE_NO_JUNK, COVERAGE_F_AT_Z, COVERAGE_GO],
        "Lblgo{}()",
    );
    assert!(
        !found_forms(&inputs).contains(&UndecidedForm::NoJunkCoverage),
        "{:?}",
        found(&inputs.0, &inputs.2)
    );
    let answer = record(&inputs, ReadingModeArg::Default).answer;
    assert!(matches!(answer, DirectAnswer::Finals(_)), "{answer:?}");
}

/// NJONE-5's probe 7 started at f(h()) itself: the run refused at the start's undefined instances
/// (undefined-initial-instances) in both modes; the whole text now refuses first at the coverage,
/// keeping the run's refusal as the secondary line.
#[test]
fn a_no_junk_coverage_started_at_the_empty_application_refuses() {
    let inputs = coverage_probe(
        "NJCOV-START",
        &[
            COVERAGE_NO_JUNK,
            COVERAGE_F_AT_Z,
            COVERAGE_F_AT_S,
            COVERAGE_GO,
        ],
        "Lblf{}(Lblh{}())",
    );
    refuses_at_coverage("start f(h())", &inputs);
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let (definition, start, module) = &inputs;
        let unrefused =
            direct_record_unrefused(definition, module, start, BUDGET, mode, &[] as &[&str])
                .unwrap();
        assert!(
            matches!(unrefused.answer, DirectAnswer::Unsupported { .. }),
            "start f(h()) without the refusal in {mode:?}: {:?}",
            unrefused.answer
        );
    }
}

/// Rule left sides that cover every generator (NJCOV (ii)): g(z()) => a and g(s(X)) => b, started
/// at g(h()). h() is z()'s or some s(d)'s, so g(h()) is an instance of one rule's left side and
/// steps; a final g(h()) is a wrong value. Refused in both modes at the coverage; the run alone
/// already refused here, at the match of g(z()) against g(h()) it leaves undecided
/// ([`tickets::UNDECIDED`]), which the coverage's ticket now names first. The contrast: with only
/// g(z()) => a nothing covers s, g(h()) may be g(s(d)), which no rule steps, and the text is
/// answered as before.
#[test]
fn a_rule_coverage_of_every_generator_refuses_beside_an_uncomputed_symbol() {
    let covering = coverage_probe(
        "NJCOV-RULES",
        &[COVERAGE_NO_JUNK, COVERAGE_G_AT_Z, COVERAGE_G_AT_S],
        "Lblg{}(Lblh{}())",
    );
    refuses_at_coverage("g at z() and s(X)", &covering);
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let (definition, start, module) = &covering;
        let unrefused =
            direct_record_unrefused(definition, module, start, BUDGET, mode, &[] as &[&str])
                .unwrap()
                .answer;
        assert_eq!(
            summary(&unrefused),
            format!("unsupported({})", tickets::UNDECIDED),
            "g at z() and s(X) without the refusal in {mode:?}"
        );
    }
    let partial = coverage_probe(
        "NJCOV-RULES-PARTIAL",
        &[COVERAGE_NO_JUNK, COVERAGE_G_AT_Z],
        "Lblg{}(Lblh{}())",
    );
    assert!(
        !found_forms(&partial).contains(&UndecidedForm::NoJunkCoverage),
        "g at z() only: {:?}",
        found(&partial.0, &partial.2)
    );
    let (definition, start, module) = &partial;
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let refused = record(&partial, mode).answer;
        let unrefused =
            direct_record_unrefused(definition, module, start, BUDGET, mode, &[] as &[&str])
                .unwrap()
                .answer;
        assert_eq!(
            summary(&refused),
            summary(&unrefused),
            "g at z() only in {mode:?}"
        );
    }
}

/// Heads alone are no cover (lane NJCOV-LAND): `g(z()) => a` and `g(s(z())) => b` write z and s
/// at g's argument, yet g(h()) may be g(s(s(d))), an instance of neither, which no rule steps; the
/// form is not found and the run's answer stands, in both modes. With `g(s(s(X))) => b` beside
/// them, every form at s's argument under g(s(_)) is covered, so every form at g's argument is,
/// and the text refuses at the coverage.
#[test]
fn a_rule_coverage_by_heads_alone_is_no_cover() {
    let partial = coverage_probe(
        "NJCOV-HEADS",
        &[COVERAGE_NO_JUNK, COVERAGE_G_AT_Z, COVERAGE_G_AT_S_Z],
        "Lblg{}(Lblh{}())",
    );
    assert!(
        !found_forms(&partial).contains(&UndecidedForm::NoJunkCoverage),
        "g at z() and s(z()): {:?}",
        found(&partial.0, &partial.2)
    );
    let (definition, start, module) = &partial;
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let refused = record(&partial, mode).answer;
        let unrefused =
            direct_record_unrefused(definition, module, start, BUDGET, mode, &[] as &[&str])
                .unwrap()
                .answer;
        assert_eq!(
            summary(&refused),
            summary(&unrefused),
            "g at z() and s(z()) in {mode:?}"
        );
    }
    let nested = coverage_probe(
        "NJCOV-NESTED",
        &[
            COVERAGE_NO_JUNK,
            COVERAGE_G_AT_Z,
            COVERAGE_G_AT_S_Z,
            COVERAGE_G_AT_S_S,
        ],
        "Lblg{}(Lblh{}())",
    );
    refuses_at_coverage("g at z(), s(z()) and s(s(X))", &nested);
}

/// Conditions are set aside, never a reason to miss a cover (e1, 2026-12-05, lane NJCOV-LAND):
/// `f(z()) = \bottom requires c()` beside its `owise` twin states `\bottom` at z() whatever c()
/// is, and with `f(s(X)) = \bottom` every form of D at f's argument is covered, so f(h()) is
/// empty and the final f(h()) a wrong value. krust does not decide that the two conditions are
/// exhaustive together; it counts both, and the text refuses at the coverage in both modes.
#[test]
fn a_cover_under_conditions_that_are_exhaustive_together_refuses() {
    let inputs = coverage_probe(
        "NJCOV-OWISE",
        &[
            COVERAGE_CONDITION,
            COVERAGE_NO_JUNK,
            COVERAGE_F_AT_Z_REQUIRES,
            COVERAGE_F_AT_Z_OWISE,
            COVERAGE_F_AT_S,
            COVERAGE_GO,
        ],
        "Lblgo{}()",
    );
    refuses_at_coverage("f at z() requires c() and owise, and at s(X)", &inputs);
}

/// NJCOV-2 (1)'s text (k-rust-a8, 2026-12-05): D = z | s(D) written, so infinite (no no-junk
/// bound bears on D), a and b constructors of E, h : E -> D a function with the one equation
/// h(a()) = z() and a one-value sentence, f : D -> P with a one-value sentence and
/// f(z()) = done() and f(s(X)) = done(), go, other, fin and out : P -> Q constructors of Q, and
/// the rules `rules`.
///
/// Moved (NJCOV-2b): f's equations stated `\bottom`, and the rules rewrote go, no constructor, to
/// f(..) at go's own sort: the unevaluated function application may be go(), so the rule applied
/// again by narrowing and the run never ended. Now the stuck application sits under the
/// constructor out, apart from go(), and f has one value (done()) at every generator.
fn met_coverage_text(module: &str, rules: &[&str]) -> (String, String, String) {
    let definition = format!(
        r"[]
module {module}
  sort SortD{{}} []
  sort SortE{{}} []
  sort SortP{{}} []
  sort SortQ{{}} []
  symbol Lblz{{}}() : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lbls{{}}(SortD{{}}) : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lbla{{}}() : SortE{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblb{{}}() : SortE{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblh{{}}(SortE{{}}) : SortD{{}} [function{{}}()]
  symbol Lblf{{}}(SortD{{}}) : SortP{{}} [function{{}}()]
  symbol Lbldone{{}}() : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblgo{{}}() : SortQ{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblother{{}}() : SortQ{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblfin{{}}() : SortQ{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblout{{}}(SortP{{}}) : SortQ{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblh{{}}(K0:SortE{{}}))) []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblf{{}}(K0:SortD{{}}))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortE{{}}, R}} (X0:SortE{{}}, Lbla{{}}()), \top{{R}} ())), \equals{{SortD{{}}, R}} (Lblh{{}}(X0:SortE{{}}), \and{{SortD{{}}}} (Lblz{{}}(), \top{{SortD{{}}}} ()))) []
{COVERAGE_NO_JUNK}
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortD{{}}, R}} (X0:SortD{{}}, Lblz{{}}()), \top{{R}} ())), \equals{{SortP{{}}, R}} (Lblf{{}}(X0:SortD{{}}), \and{{SortP{{}}}} (Lbldone{{}}(), \top{{SortP{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortD{{}}, R}} (X0:SortD{{}}, Lbls{{}}(X:SortD{{}})), \top{{R}} ())), \equals{{SortP{{}}, R}} (Lblf{{}}(X0:SortD{{}}), \and{{SortP{{}}}} (Lbldone{{}}(), \top{{SortP{{}}}} ()))) []
{}
endmodule []
",
        rules.join("\n")
    );
    (definition, "Lblgo{}()".to_owned(), module.to_owned())
}

/// NJCOV-2 (1), the run-time coverage (k-rust-a8, 2026-12-05): h has an equation, so the static
/// form does not count it, and h(b()) is an application the run leaves unevaluated (h's one
/// equation is at a()). The run reaches f(h(b())): the no junk makes h(b()) z's or some s-term's
/// element, at each of which f is done(), so f(h(b())) is done() and the final the run gives
/// without the refusal, out(f(h(b()))), is the wrong value. Found once the run met it, refused by
/// the written no-junk sentence (a reading-free refusal; t396 bears nowhere at D, whose no junk
/// is written, ruling (B)) in a default run; a strict run stops open before it meets it. The
/// contrast: the run never meets it (out(f(h(b()))) is
/// only the right side of a rule for `other`, which the run from go never reaches), so the watch
/// finds nothing and the run's final stands.
#[test]
fn a_coverage_the_run_meets_at_a_function_with_equations_refuses() {
    let met = met_coverage_text(
        "NJCOV2-MET",
        &[r"  axiom{} \rewrites{SortQ{}} (Lblgo{}(), Lblout{}(Lblf{}(Lblh{}(Lblb{}())))) []"],
    );
    let forms = found_forms(&met);
    assert!(
        !forms.contains(&UndecidedForm::NoJunkCoverage)
            && !forms.contains(&UndecidedForm::NoJunkCoverageByConstructors),
        "before the run: {:?}",
        found(&met.0, &met.2)
    );
    let parsed = parse_definition(&met.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &met.2).unwrap();
    let watches = read_sentences(&parsed, &met.2, &loaded).coverage_met;
    assert!(
        watches.iter().any(|watch| {
            watch.form == UndecidedForm::NoJunkCoverage && watch.symbols.contains("Lblh")
        }),
        "{watches:?}"
    );
    let (definition, start, module) = &met;
    let unrefused = |mode| {
        direct_record_unrefused(definition, module, start, BUDGET, mode, &[] as &[&str])
            .unwrap()
            .answer
    };
    let default = unrefused(ReadingModeArg::Default);
    assert!(
        matches!(&default, DirectAnswer::Finals(finals) if finals.len() == 1),
        "f(h(b())) without the refusal in Default: {default:?}"
    );
    match record(&met, ReadingModeArg::Default).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::NOJUNK_COVERAGE, "Default: {cause}");
            assert!(
                cause.contains("nojunk-coverage)")
                    && cause.contains("Lblh, whose application the run reached unevaluated")
                    && cause.contains("the argument 0 of Lblf"),
                "Default: {cause}"
            );
        }
        other => panic!("f(h(b())) in Default: {other:?}"),
    }
    // Re-pinned (NJCOV-2d, after the merge of AUDIT396-2): without the whole-text step a strict
    // run stops open at functional-attribute-meaning and constructor-term-value-count together
    // at the first step: the state it reaches, out(f(h(b()))), is claimed reached only by reading
    // both points, as a default run does (functional-axiom, one-value). A strict stop states no
    // value; the default run's refusal is as pinned.
    //
    // Moved (NJCOV-3b, the watch at every visited state; a8 confirmed, 2026-12-05): the strict
    // run does visit out(f(h(b()))), and the watch refuses there in both modes, naming h at f's
    // argument 0 (NJCOV-2d pinned the strict stop here, measured without the watch). The refusal
    // rests on the written no-junk sentence, so it is reading-free and holds in every mode; any
    // order between a strict stop and a refusal is sound. Neither answer states a value.
    let strict = unrefused(ReadingModeArg::Strict);
    assert!(
        matches!(
            &strict,
            DirectAnswer::Unsupported { ticket, cause }
                if *ticket == tickets::STRICT_STOP
                    && cause.contains("functional-attribute-meaning")
                    && cause.contains("constructor-term-value-count")
        ),
        "f(h(b())) without the refusal in Strict: {strict:?}"
    );
    match record(&met, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::NOJUNK_COVERAGE, "Strict: {cause}");
            assert!(
                cause.contains("nojunk-coverage)")
                    && cause.contains("Lblh, whose application the run reached unevaluated")
                    && cause.contains("the argument 0 of Lblf"),
                "Strict: {cause}"
            );
        }
        other => panic!("f(h(b())) in Strict: {other:?}"),
    }
    let unmet = met_coverage_text(
        "NJCOV2-UNMET",
        &[
            r"  axiom{} \rewrites{SortQ{}} (Lblgo{}(), Lblfin{}()) []",
            r"  axiom{} \rewrites{SortQ{}} (Lblother{}(), Lblout{}(Lblf{}(Lblh{}(Lblb{}())))) []",
        ],
    );
    let answer = record(&unmet, ReadingModeArg::Default).answer;
    assert!(
        matches!(&answer, DirectAnswer::Finals(finals) if finals.len() == 1),
        "unmet in Default: {answer:?}"
    );
    // Re-pinned (NJCOV-2d), as at the met text: the state go => fin() reaches is claimed only by
    // reading functional-attribute-meaning and constructor-term-value-count together, so a strict
    // run halts open there at depth 1 (was its final fin()). A stop states no value.
    let answer = record(&unmet, ReadingModeArg::Strict).answer;
    assert!(
        matches!(
            &answer,
            DirectAnswer::Unsupported { ticket, cause }
                if *ticket == tickets::STRICT_STOP
                    && cause.contains("functional-attribute-meaning")
                    && cause.contains("constructor-term-value-count")
        ),
        "unmet in Strict: {answer:?}"
    );
}

/// NJCOV-3, the coverage at every state the run visits (k-rust-a8's ruling, 2026-12-05): the run
/// steps go to out(f(h(b()))), where h(b()) is left unevaluated at f's argument, which f's
/// equations cover, and then out(X) to fin(), so its one end, fin(), holds no application of h
/// and the end check finds nothing. The junk met mid-run must equal a generator in every model,
/// and a step that would fire on that generator does not fire on it, so the run may take a
/// branch no model takes; the state holding it ends its path and the text refuses at the
/// coverage in both modes, naming the position the intermediate state held it at. Without the
/// refusal a default run answers fin().
///
/// Re-pinned (NJCOV-3b, after the merge of NJCOV-2d): without the refusal a strict run stops open
/// at functional-attribute-meaning and constructor-term-value-count together at its first step,
/// as at `a_coverage_the_run_meets_at_a_function_with_equations_refuses`: out(f(h(b()))) is
/// claimed reached only by reading both points (was: the final fin()). With the whole-text step
/// the strict answer is the coverage's refusal, as in a default run. Neither states a value.
#[test]
fn a_coverage_the_run_meets_at_an_intermediate_state_refuses() {
    let mid = met_coverage_text(
        "NJCOV3-MID",
        &[
            r"  axiom{} \rewrites{SortQ{}} (Lblgo{}(), Lblout{}(Lblf{}(Lblh{}(Lblb{}())))) []",
            r"  axiom{} \rewrites{SortQ{}} (Lblout{}(X:SortP{}), Lblfin{}()) []",
        ],
    );
    let (definition, start, module) = &mid;
    let unrefused = |mode| {
        direct_record_unrefused(definition, module, start, BUDGET, mode, &[] as &[&str])
            .unwrap()
            .answer
    };
    let default = unrefused(ReadingModeArg::Default);
    assert!(
        matches!(&default, DirectAnswer::Finals(finals) if finals.len() == 1),
        "fin() without the refusal in Default: {default:?}"
    );
    let strict = unrefused(ReadingModeArg::Strict);
    assert!(
        matches!(
            &strict,
            DirectAnswer::Unsupported { ticket, cause }
                if *ticket == tickets::STRICT_STOP
                    && cause.contains("functional-attribute-meaning")
                    && cause.contains("constructor-term-value-count")
        ),
        "fin() without the refusal in Strict: {strict:?}"
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(&mid, mode).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::NOJUNK_COVERAGE, "{mode:?}: {cause}");
                assert!(
                    cause.contains("nojunk-coverage)")
                        && cause.contains("Lblh, whose application the run reached unevaluated")
                        && cause.contains("the argument 0 of Lblf"),
                    "{mode:?}: {cause}"
                );
            }
            other => panic!("out(f(h(b()))) mid-run in {mode:?}: {other:?}"),
        }
    }
}

/// t396's confinement at a coverage (NJCOV-2 (2) under k-rust-a8's ruling (B), 2026-12-05): with
/// no no-junk sentence written at D, under kk:t396-ctor-attribute-alone's default reading
/// constructors-unless-equated D's elements are its constructors', a's and b's (g a function
/// with no equation is none), which f's equations cover. f(g()) is then empty, and the final
/// f(g()) is the wrong value. Found by t396's route: a default run refuses recording that
/// reading, a strict run naming no reading of constructor-attribute-meaning stops open there.
///
/// Moved (ruling (B), as AUDIT396-4 reads it): where a no-junk sentence listing a, b and g is
/// written, it alone confines D, g among its generators, and t396 bears nowhere at D; f's
/// equations do not cover g, so neither form is found and the run's answer stands (it was
/// refused by t396's route beside the written sentence, NJCOV-2's superseded ruling 2). So it
/// stands with g a constructor too.
///
/// Moved (NJCOV-2d): D has a third constructor s : D -> D, at which f's third equation gives
/// \bottom too, and which the written no-junk sentence lists. It keeps D infinite under t396's
/// default no junk: with D confined to a's and b's two elements, the run meeting g() at D was a
/// no-junk default bound (AUDIT396-2), named in a default run ahead of the coverage this text
/// pins. D's finiteness is incidental to the coverage, which needs only the generators covered.
#[test]
fn a_coverage_of_t396s_confinement_bears_only_where_no_no_junk_is_written() {
    let text = |module: &str, g_attributes: &str| {
        let no_junk = if module.ends_with("UNWRITTEN") {
            ""
        } else {
            r"  axiom{} \or{SortD{}} (Lbla{}(), Lblb{}(), Lblg{}(), \exists{SortD{}} (X:SortD{}, Lbls{}(X:SortD{})), \bottom{SortD{}}()) [constructor{}()]"
        };
        let definition = format!(
            r"[]
module {module}
  sort SortD{{}} []
  sort SortP{{}} []
  symbol Lbla{{}}() : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblb{{}}() : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lbls{{}}(SortD{{}}) : SortD{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblg{{}}() : SortD{{}} [{g_attributes}]
  symbol Lblf{{}}(SortD{{}}) : SortP{{}} [function{{}}()]
  symbol Lblgo{{}}() : SortP{{}} []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblgo{{}}())) []
{no_junk}
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortD{{}}, R}} (X0:SortD{{}}, Lbla{{}}()), \top{{R}} ())), \equals{{SortP{{}}, R}} (Lblf{{}}(X0:SortD{{}}), \and{{SortP{{}}}} (\bottom{{SortP{{}}}} (), \top{{SortP{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortD{{}}, R}} (X0:SortD{{}}, Lblb{{}}()), \top{{R}} ())), \equals{{SortP{{}}, R}} (Lblf{{}}(X0:SortD{{}}), \and{{SortP{{}}}} (\bottom{{SortP{{}}}} (), \top{{SortP{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortD{{}}, R}} (X0:SortD{{}}, Lbls{{}}(X:SortD{{}})), \top{{R}} ())), \equals{{SortP{{}}, R}} (Lblf{{}}(X0:SortD{{}}), \and{{SortP{{}}}} (\bottom{{SortP{{}}}} (), \top{{SortP{{}}}} ()))) []
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), Lblf{{}}(Lblg{{}}())) []
endmodule []
"
        );
        (definition, "Lblgo{}()".to_owned(), module.to_owned())
    };
    let answers_as_run = |text: &(String, String, String), name: &str| {
        let forms = found_forms(text);
        assert!(
            !forms.contains(&UndecidedForm::NoJunkCoverage)
                && !forms.contains(&UndecidedForm::NoJunkCoverageByConstructors),
            "{name}: {:?}",
            found(&text.0, &text.2)
        );
        let (definition, start, module) = text;
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let unrefused =
                direct_record_unrefused(definition, module, start, BUDGET, mode, &[] as &[&str])
                    .unwrap()
                    .answer;
            assert_eq!(
                summary(&record(text, mode).answer),
                summary(&unrefused),
                "{name} in {mode:?}"
            );
        }
    };
    answers_as_run(
        &text("NJCOV2-BOTH", "function{}()"),
        "g a function, written",
    );
    let function = text("NJCOV2-BOTH-UNWRITTEN", "function{}()");
    let forms = found(&function.0, &function.2);
    assert!(
        forms.iter().any(|found| {
            found.form == UndecidedForm::NoJunkCoverageByConstructors
                && found.sentence.contains("kk:t396-ctor-attribute-alone")
                && found.sentence.contains("beside Lblg")
        }) && !forms
            .iter()
            .any(|found| found.form == UndecidedForm::NoJunkCoverage),
        "{forms:?}"
    );
    let constructor_reading = k_rust::direct_answer::reading_id(
        "constructor-attribute-meaning",
        "constructors-unless-equated",
    )
    .unwrap();
    let default = record(&function, ReadingModeArg::Default);
    match &default.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::NOJUNK_COVERAGE, "Default: {cause}");
            assert!(cause.contains("nojunk-coverage-constructors"), "{cause}");
        }
        other => panic!("Default: {other:?}"),
    }
    assert!(
        default.readings.contains(&constructor_reading),
        "{:?}",
        default.readings
    );
    match record(&function, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "Strict: {cause}");
            assert!(
                cause.contains("constructor-attribute-meaning")
                    && cause.contains("nojunk-coverage-constructors"),
                "{cause}"
            );
        }
        other => panic!("Strict: {other:?}"),
    }
    answers_as_run(
        &text(
            "NJCOV2-BOTH-CTOR",
            "constructor{}(), functional{}(), injective{}()",
        ),
        "g a constructor, written",
    );
}

/// c5184's shape (native control c5184-lawprobe4-written-unit-right-side-ctor-rewrite-lhs-step)
/// with an equation `f` over it: `c : S, S -> S` a constructor whose right unit law with `e` is
/// written with no attribute and the variable on the LEFT side, `K = c(K, e())`, `f`'s equations
/// at `\in(X0, c(X, Y))` (1) and `\in(X0, d())` (2), `d` a constructor, `go => box(f(d()))`.
const OVERLAP_UNIT_VARIABLE_SIDE: &str = r#"[]
module P1
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortS{} []
  sort SortP{} []
  symbol Lble{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lbld{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblc{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol Lblgo{}() : SortP{} [constructor{}(), functional{}()]
  symbol Lblbox{}(SortInt{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblf{}(SortS{}) : SortInt{} [function{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lble{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbld{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}(K0:SortS{}, K1:SortS{}))) [functional{}()]
  axiom{R} \equals{SortS{}, R} (K:SortS{}, Lblc{}(K:SortS{}, Lble{}())) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, Lblc{}(VarX:SortS{}, VarY:SortS{})), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortS{}), \and{SortInt{}} (\dv{SortInt{}}("1"), \top{SortInt{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, Lbld{}()), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortS{}), \and{SortInt{}} (\dv{SortInt{}}("2"), \top{SortInt{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblgo{}(), Lblbox{}(Lblf{}(Lbld{}()))) []
endmodule []
"#;

/// [`OVERLAP_UNIT_VARIABLE_SIDE`] with the unit law in kompile's equation shape,
/// `\implies(\and(\top, \top), \equals(K, \and(c(K, e()), \top)))`.
const OVERLAP_UNIT_VARIABLE_SIDE_IMPLIES: &str = r#"[]
module P1
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortS{} []
  sort SortP{} []
  symbol Lble{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lbld{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblc{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol Lblgo{}() : SortP{} [constructor{}(), functional{}()]
  symbol Lblbox{}(SortInt{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblf{}(SortS{}) : SortInt{} [function{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lble{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbld{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}(K0:SortS{}, K1:SortS{}))) [functional{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortS{}, R} (K:SortS{}, \and{SortS{}} (Lblc{}(K:SortS{}, Lble{}()), \top{SortS{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, Lblc{}(VarX:SortS{}, VarY:SortS{})), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortS{}), \and{SortInt{}} (\dv{SortInt{}}("1"), \top{SortInt{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, Lbld{}()), \top{R} ())), \equals{SortInt{}, R} (Lblf{}(X0:SortS{}), \and{SortInt{}} (\dv{SortInt{}}("2"), \top{SortInt{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblgo{}(), Lblbox{}(Lblf{}(Lbld{}()))) []
endmodule []
"#;

/// Klop's shape at three arguments (KLOPREF): `f`'s equation `f(X, X, c()) = a()`, in kompile's
/// form, its first two argument patterns repeating `VarX`, beside `k() = g(k())`, with the
/// sibling `SIBLING` stands in for (empty: none). `a` and `b` are written apart; `c`, `d` and `g`
/// are free constructors. The start `check(a())` rewrites to `found()` without applying `f`.
///
/// `k` carries `function{}()` alone, with no one-value sentence (k-rust-a8's ruling (2) of
/// 2026-12-05, TARGETCYC-2b): with one, `k() = g(k())` makes `k()`'s value a term that is its own
/// proper subterm, which under kk:t710-ctor-terms-finite's default `generated` no element is, so
/// the text had no model and the `equation-value-cycle` form refused it. KLOPREF's pins are about
/// non-left-linearity; the value cycle has its own pins.
const NON_LEFT_LINEAR: &str = r"[]
module M
  sort SortS{} []
  sort SortP{} []
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblb{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblc{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lbld{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblk{}() : SortS{} [function{}()]
  symbol Lblg{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol Lblf{}(SortS{}, SortS{}, SortS{}) : SortS{} [function{}(), functional{}()]
  symbol Lblcheck{}(SortS{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblfound{}() : SortP{} [constructor{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbla{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblb{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbld{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblg{}(K0:SortS{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblf{}(K0:SortS{}, K1:SortS{}, K2:SortS{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblcheck{}(K0:SortS{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblfound{}())) [functional{}()]
  axiom{} \not{SortS{}} (\and{SortS{}} (Lbla{}(), Lblb{}())) []
  axiom{} \not{SortP{}} (\and{SortP{}} (Lblcheck{}(X0:SortS{}), Lblfound{}())) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, VarX:SortS{}), \and{R} (\in{SortS{}, R} (X1:SortS{}, VarX:SortS{}), \and{R} (\in{SortS{}, R} (X2:SortS{}, Lblc{}()), \top{R} ())))), \equals{SortS{}, R} (Lblf{}(X0:SortS{}, X1:SortS{}, X2:SortS{}), \and{SortS{}} (Lbla{}(), \top{SortS{}} ()))) []
  SIBLING
  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortS{}, R} (Lblk{}(), \and{SortS{}} (Lblg{}(Lblk{}()), \top{SortS{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblcheck{}(Lbla{}()), Lblfound{}()) []
endmodule []
";

/// [`NON_LEFT_LINEAR`] with the sibling `f(X, g(X), THIRD) = b()` carrying `ATTRIBUTES`.
fn non_left_linear_inputs(sibling: Option<(&str, &str)>) -> (String, String, String) {
    let sibling = sibling.map_or(String::new(), |(third, attributes)| {
        r"axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, VarX:SortS{}), \and{R} (\in{SortS{}, R} (X1:SortS{}, Lblg{}(VarX:SortS{})), \and{R} (\in{SortS{}, R} (X2:SortS{}, THIRD), \top{R} ())))), \equals{SortS{}, R} (Lblf{}(X0:SortS{}, X1:SortS{}, X2:SortS{}), \and{SortS{}} (Lblb{}(), \top{SortS{}} ()))) [ATTRIBUTES]"
            .replace("THIRD", third)
            .replace("ATTRIBUTES", attributes)
    });
    (
        NON_LEFT_LINEAR.replace("SIBLING", &sibling),
        r"Lblcheck{}(Lbla{}())".to_owned(),
        "M".to_owned(),
    )
}

/// KLOPREF: an equation that is not left-linear (`f(X, X, c()) = a()`) beside a sibling of its
/// number (`f(X, g(X), c()) = b()`) is refused in both modes (`equation-non-left-linear`): the
/// two meet at `(u, u, c())` wherever an element `u` is `g(u)`, and state `a` and `b` there,
/// which are written apart: no model (kk:t836-written-facts-no-denotation (a)). Whether such an
/// element exists, the unification `X = g(X)` failing by the occurs check alone, is not decided:
/// `k() = g(k())` gives one where `k` has a value, which the text leaves open. The run gives
/// `found()` without the refusal.
///
/// It does not fire, and the run's `found()` stands, where:
/// - the equation stands alone: one equation at a repeated variable states one value wherever
///   it applies;
/// - the sibling's third argument is `d()`, apart from `c()` as two free constructors are, under
///   every reading of kk:t396-ctor-attribute-alone, whatever `VarX` is: the two never meet;
/// - the sibling carries `owise{}()`, a greater number: kk:t12-eq-priority-owise restricts it to
///   where the first does not apply.
#[test]
fn a_non_left_linear_equation_beside_an_unseparated_sibling_refuses() {
    let meets = non_left_linear_inputs(Some((r"Lblc{}()", "")));
    refuses_inputs(
        "meets",
        &meets,
        UndecidedForm::EquationNonLeftLinear,
        tickets::EQ_NON_LEFT_LINEAR,
    );
    assert!(tickets::ALL.contains(&tickets::EQ_NON_LEFT_LINEAR));
    // Both equations repeat VarX (the sibling at X0 and inside g(VarX) at X1), each beside the
    // other.
    let found = found_of_form(&meets, UndecidedForm::EquationNonLeftLinear);
    assert!(
        found.len() == 2
            && found
                .iter()
                .all(|found| found.contains("repeat the variable VarX")),
        "{found:?}"
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(&meets, mode).answer {
            DirectAnswer::Unsupported { cause, .. } => assert!(
                cause.contains("(equation-non-left-linear)"),
                "{mode:?}: {cause}"
            ),
            other => panic!("{mode:?}: {other:?}"),
        }
    }
    for (name, inputs) in [
        ("alone", non_left_linear_inputs(None)),
        (
            "separated by c() and d()",
            non_left_linear_inputs(Some((r"Lbld{}()", ""))),
        ),
        (
            "owise sibling",
            non_left_linear_inputs(Some((r"Lblc{}()", r"owise{}()"))),
        ),
    ] {
        assert!(
            found_of_form(&inputs, UndecidedForm::EquationNonLeftLinear).is_empty(),
            "{name}"
        );
        let answer = record(&inputs, ReadingModeArg::Default).answer;
        assert!(
            matches!(answer, DirectAnswer::Finals(_)),
            "{name}: {answer:?}"
        );
    }
}

/// The text of the module NO-VALUE: sorts S and T, a run go => done, a constant `a` of T written
/// one value, a constructor `c : T -> T` carrying `constructor{}()` alone (its one-value sentence
/// written where `c_valued` holds), a function `f : -> T` carrying `function{}()` alone, with no
/// sentence of its value, and the sentence `sentence`.
fn no_value_text(c_valued: bool, sentence: &str) -> (String, String, String) {
    no_value_text_of("constructor{}()", c_valued, sentence)
}

/// [`no_value_text`] with `c` carrying the attributes `c_attributes`.
fn no_value_text_of(
    c_attributes: &str,
    c_valued: bool,
    sentence: &str,
) -> (String, String, String) {
    let c_one_value = if c_valued {
        r"  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lblc{}(K0:SortT{}))) []
"
    } else {
        ""
    };
    let definition = format!(
        r"[]
module NO-VALUE
  sort SortS{{}} []
  sort SortT{{}} []
  symbol Lblgo{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbldone{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbla{{}}() : SortT{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblc{{}}(SortT{{}}) : SortT{{}} [{c_attributes}]
  symbol Lblf{{}}() : SortT{{}} [function{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblgo{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lbldone{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortT{{}}, \equals{{SortT{{}}, R}} (Val:SortT{{}}, Lbla{{}}())) []
{c_one_value}{sentence}
  axiom{{}} \rewrites{{SortS{{}}}} (Lblgo{{}}(), Lbldone{{}}()) []
endmodule []
"
    );
    (definition, "Lblgo{}()".to_owned(), "NO-VALUE".to_owned())
}

/// A written sentence giving `c`'s term at `argument` no value, `\not(\ceil(c(..)))`, carrying
/// `constructor{}()`, with which the load passes a `\not` (a bare `\equals`, a `\forall` and an
/// unmarked `\not` it refuses as theory sentences it does not read, before any answer).
fn not_ceil(argument: &str) -> String {
    format!(
        r"  axiom{{R}} \not{{R}} (\ceil{{SortT{{}}, R}} (Lblc{{}}({argument}))) [constructor{{}}()]"
    )
}

/// The sentence `c(X) = \bottom`, a bare `\equals` with no attribute.
const C_EQUALS_BOTTOM: &str =
    r"  axiom{R} \equals{SortT{}, R} (Lblc{}(X:SortT{}), \bottom{SortT{}} ()) []";

/// The spellings of a written sentence giving `c`'s term no value that the load passes, each
/// with what it is.
fn no_value_spellings() -> [(&'static str, String); 2] {
    [
        ("not(ceil(c(X)))", not_ceil("X:SortT{}")),
        ("not(ceil(c(a)))", not_ceil("Lbla{}()")),
    ]
}

/// The bare `\equals` spelling is refused at load, as a theory sentence the load does not read:
/// no answer is given beside it, so it needs no whole-text decision.
#[test]
fn a_bare_equality_giving_a_constructor_term_no_value_is_refused_at_load() {
    for c_valued in [true, false] {
        let (definition, _, module) = no_value_text(c_valued, C_EQUALS_BOTTOM);
        let parsed = parse_definition(&definition).unwrap();
        assert!(
            BackendDefinition::internalize(&parsed, &module).is_err(),
            "c valued {c_valued}"
        );
    }
}

/// A written sentence that is no claim and gives a constructor's term no value, at an element
/// variable or at the constant a, written one value (a8's ruling 2 of 2026-12-05, OVLTOP-4d).
/// Every carrier is non-empty, the argument has an element, and c's term there has at least one:
/// by c's written one-value sentence, or, with none written, by kk:t400-ctor-functional, whose
/// reader's test selects c (no `function{}()`, result sort no `SortK`) and both of whose
/// readings state that at-least part. The sentence states the term empty: no model
/// (kk:t836-written-facts-no-denotation's construct, its (4a')), `nomodel {t836}` where c's
/// one-value sentence is written, in both modes, recording no reading. Where t400 gives the
/// element, t400 supplies only that value count, so it is recorded and not named (t836 naming
/// line, 2026-12-05; before, `nomodel {t400, t836}` in both modes): the default end
/// `nomodel {t836}` recording one-value, the strict end open on t400. The cause: without the
/// whole-text step the run gives its finals {done}.
#[test]
fn a_written_sentence_giving_a_constructor_term_no_value_answers_no_model() {
    let entries = BTreeSet::from([T836.to_owned()]);
    for (spelling, sentence) in no_value_spellings() {
        let context = format!("{spelling}, c valued");
        let inputs = no_value_text(true, &sentence);
        answers_no_model(&context, &inputs, UndecidedForm::WrittenNoValue, &entries);
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let record = record(&inputs, mode);
            assert!(
                record.readings.is_empty() && record.picks.is_empty(),
                "{context} in {mode:?}: {record:?}"
            );
        }
        answers_value_count_no_model(
            &format!("{spelling}, c unvalued"),
            &no_value_text(false, &sentence),
            UndecidedForm::WrittenNoValue,
            &entries,
        );
    }
}

/// The contrasts, each differing from a case above only in the cause: c applied to f(), a
/// function with no sentence of its value, which may denote nothing, so c's term there may be
/// empty and the sentence holds in a model where f() is; or c declared `function{}()` with no
/// sentence of its value, which t400's test does not select, so c's term may be empty
/// everywhere. No sentence of the form is found, and the default run's finals stand.
#[test]
fn a_written_sentence_giving_a_term_not_surely_nonempty_no_value_keeps_the_run() {
    for (spelling, c_attributes, c_valued, argument) in [
        ("not(ceil(c(f())))", "constructor{}()", true, "Lblf{}()"),
        ("not(ceil(c(f())))", "constructor{}()", false, "Lblf{}()"),
        (
            "not(ceil(c(X))), c a function",
            "function{}()",
            false,
            "X:SortT{}",
        ),
    ] {
        let context = format!("{spelling}, c valued {c_valued}");
        // T's constructor s : T -> T, which no sentence applies, keeps T infinite under
        // kk:t396-ctor-attribute-alone's default no junk where c is no constructor: without it the
        // default confines T to a's element, and c, no generator, refuses there first
        // (AUDIT396-5), which is incidental to this contrast.
        let sentence = format!(
            "  symbol Lbls{{}}(SortT{{}}) : SortT{{}} [constructor{{}}(), functional{{}}()]\n{}",
            not_ceil(argument)
        );
        let inputs = no_value_text_of(c_attributes, c_valued, &sentence);
        let parsed = parse_definition(&inputs.0).unwrap();
        let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
        let sentences = read_sentences(&parsed, &inputs.2, &loaded);
        assert!(
            sentences
                .decided_false
                .iter()
                .all(|found| found.form != UndecidedForm::WrittenNoValue)
                && sentences
                    .undecided
                    .iter()
                    .all(|found| found.form != UndecidedForm::WrittenNoValue),
            "{context}: {sentences:?}"
        );
        let answer = record(&inputs, ReadingModeArg::Default).answer;
        assert!(
            matches!(answer, DirectAnswer::Finals(_)),
            "{context}: {answer:?}"
        );
    }
}

/// [`NON_LEFT_LINEAR`] with the sibling axiom `sibling`, written whole.
fn non_left_linear_beside(sibling: &str) -> (String, String, String) {
    (
        NON_LEFT_LINEAR.replace("SIBLING", sibling),
        r"Lblcheck{}(Lbla{}())".to_owned(),
        "M".to_owned(),
    )
}

/// KLOPREF-2 (k-rust-a8's ruling of 2026-12-05): the critical pair of a non-left-linear equation
/// and its sibling at their unifier. `f(X, X, c()) = a()` beside `f(a(), Y, c()) = VALUE` meet
/// exactly at `X = Y = a()`.
/// - `VALUE` is `Y`, so both state `a()` there, one term (the BOOL prelude's
///   `B xorBool B = false` beside `false xorBool B = B`): wherever both apply they state one
///   value. Not found, and the run's `found()` stands in both modes.
/// - `VALUE` is `b()`: they state `a()` and `b()` there, which the text writes apart, so it has
///   no model (kk:t836-written-facts-no-denotation (a)). krust does not decide that here and
///   refuses in both modes, never the run's finals.
#[test]
fn a_non_left_linear_critical_pair_of_one_term_does_not_fire() {
    let sibling = |value: &str| {
        r"axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, Lbla{}()), \and{R} (\in{SortS{}, R} (X1:SortS{}, VarY:SortS{}), \and{R} (\in{SortS{}, R} (X2:SortS{}, Lblc{}()), \top{R} ())))), \equals{SortS{}, R} (Lblf{}(X0:SortS{}, X1:SortS{}, X2:SortS{}), \and{SortS{}} (VALUE, \top{SortS{}} ()))) []"
            .replace("VALUE", value)
    };
    let agreeing = non_left_linear_beside(&sibling("VarY:SortS{}"));
    assert!(
        found_of_form(&agreeing, UndecidedForm::EquationNonLeftLinear).is_empty(),
        "{:?}",
        found(&agreeing.0, &agreeing.2)
    );
    // The default run's finals stand; a strict run stops earlier at the constructors' open
    // points, never at this form.
    let answer = record(&agreeing, ReadingModeArg::Default).answer;
    assert!(matches!(answer, DirectAnswer::Finals(_)), "{answer:?}");
    match record(&agreeing, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, .. } => {
            assert_ne!(ticket, tickets::EQ_NON_LEFT_LINEAR);
        }
        DirectAnswer::Finals(_) => {}
        other => panic!("Strict: {other:?}"),
    }
    let apart = non_left_linear_beside(&sibling(r"Lblb{}()"));
    refuses_inputs(
        "critical pair apart",
        &apart,
        UndecidedForm::EquationNonLeftLinear,
        tickets::EQ_NON_LEFT_LINEAR,
    );
    let found = found_of_form(&apart, UndecidedForm::EquationNonLeftLinear);
    assert!(
        found.len() == 1 && found[0].contains("are not one term"),
        "{found:?}"
    );
}

/// KLOPREF-2's guard: a clash at a function symbol separates nothing. `f(X, X, c()) = a()`
/// beside `f(Y, Z, k()) = b()`, `k` a function: `k()` may denote `c()`'s element, so the two may
/// meet, and the form is found, naming the pair. (The run refuses by the earlier
/// `equation-argument-equated` form too, which this pin does not read.)
#[test]
fn a_non_left_linear_clash_at_a_function_fires() {
    let inputs = non_left_linear_beside(
        r"axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, VarY:SortS{}), \and{R} (\in{SortS{}, R} (X1:SortS{}, VarZ:SortS{}), \and{R} (\in{SortS{}, R} (X2:SortS{}, Lblk{}()), \top{R} ())))), \equals{SortS{}, R} (Lblf{}(X0:SortS{}, X1:SortS{}, X2:SortS{}), \and{SortS{}} (Lblb{}(), \top{SortS{}} ()))) []",
    );
    let found = found_of_form(&inputs, UndecidedForm::EquationNonLeftLinear);
    assert!(
        found.len() == 1
            && (found[0].contains("only up to Lblk{}() against Lblc{}()")
                || found[0].contains("only up to Lblc{}() against Lblk{}()")),
        "{found:?}"
    );
}

/// A function `f` over a hooked map (a sort passing the library collection test, its element at
/// `SortKItem{}`), its equation `f(PATTERN) = a()` beside `f(unit()) = b()`.
const MAP_NON_LEFT_LINEAR: &str = r#"[]
module M
  sort SortKItem{} []
  sort SortS{} []
  sort SortP{} []
  hooked-sort SortMap{} [hook{}("MAP.Map"), unit{}(Lblunit{}()), element{}(Lblitem{}()), concat{}(Lblcat{}())]
  hooked-symbol Lblunit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol Lblitem{}(SortKItem{}, SortKItem{}) : SortMap{} [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol Lblcat{}(SortMap{}, SortMap{}) : SortMap{} [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblb{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblf{}(SortMap{}) : SortS{} [function{}()]
  symbol Lblcheck{}(SortS{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblfound{}() : SortP{} [constructor{}(), functional{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortMap{}, R} (X0:SortMap{}, PATTERN), \top{R} ())), \equals{SortS{}, R} (Lblf{}(X0:SortMap{}), \and{SortS{}} (Lbla{}(), \top{SortS{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortMap{}, R} (X0:SortMap{}, Lblunit{}()), \top{R} ())), \equals{SortS{}, R} (Lblf{}(X0:SortMap{}), \and{SortS{}} (Lblb{}(), \top{SortS{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblcheck{}(Lbla{}()), Lblfound{}()) []
endmodule []
"#;

/// KLOPREF-2 (b): a hooked collection's unit and a concatenation holding an item share no
/// element (kk:t34-collection-values [ruling.kore] (2)(c); a concatenation whose items repeat a
/// key has no value, kk:t36-map-concat, so shares none either). `f(item(K, K) M) = a()` beside
/// `f(unit()) = b()` is not found, the shape of the kompiled cell-map functions whose key repeats
/// in the item. The contrast `f(M M) = a()`, no item, may be the empty map (`M` the unit): the
/// unit against it is undecided, found.
#[test]
fn a_map_unit_separates_a_non_left_linear_concatenation_holding_an_item() {
    let inputs = |pattern: &str| {
        (
            MAP_NON_LEFT_LINEAR.replace("PATTERN", pattern),
            r"Lblcheck{}(Lbla{}())".to_owned(),
            "M".to_owned(),
        )
    };
    let item = inputs(r"Lblcat{}(Lblitem{}(VarK:SortKItem{}, VarK:SortKItem{}), VarM:SortMap{})");
    assert!(
        found_of_form(&item, UndecidedForm::EquationNonLeftLinear).is_empty(),
        "{:?}",
        found(&item.0, &item.2)
    );
    let no_item = inputs(r"Lblcat{}(VarM:SortMap{}, VarM:SortMap{})");
    let found = found_of_form(&no_item, UndecidedForm::EquationNonLeftLinear);
    assert!(
        found.len() == 1 && found[0].contains("repeat the variable VarM"),
        "{found:?}"
    );
}

/// Two injections into `SortS{}` from `SortA{}` and `SortB{}`, both subsorts written, under
/// `f(inj{A,S}(X), inj{A,S}(X)) = a()` beside `f(inj{B,S}(Y), Z) = b()`; `EXTRA` adds sentences.
const INJ_NON_LEFT_LINEAR: &str = r"[]
module M
  sort SortA{} []
  sort SortB{} []
  sort SortC{} []
  sort SortS{} []
  sort SortP{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblb{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblf{}(SortS{}, SortS{}) : SortS{} [function{}()]
  symbol Lblcheck{}(SortS{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblfound{}() : SortP{} [constructor{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, inj{SortA{}, SortS{}} (From:SortA{}))) [subsort{SortA{}, SortS{}}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, inj{SortB{}, SortS{}} (From:SortB{}))) [subsort{SortB{}, SortS{}}()]
  EXTRA
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, inj{SortA{}, SortS{}} (VarX:SortA{})), \and{R} (\in{SortS{}, R} (X1:SortS{}, inj{SortA{}, SortS{}} (VarX:SortA{})), \top{R} ()))), \equals{SortS{}, R} (Lblf{}(X0:SortS{}, X1:SortS{}), \and{SortS{}} (Lbla{}(), \top{SortS{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, inj{SortB{}, SortS{}} (VarY:SortB{})), \and{R} (\in{SortS{}, R} (X1:SortS{}, VarZ:SortS{}), \top{R} ()))), \equals{SortS{}, R} (Lblf{}(X0:SortS{}, X1:SortS{}), \and{SortS{}} (Lblb{}(), \top{SortS{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblcheck{}(Lbla{}()), Lblfound{}()) []
endmodule []
";

/// KLOPREF-2 (c): injections from two sorts with no common lower sort in the written subsort
/// relation share no element (kk:t401-inj-ctor-distinct [ruling] (2)), so the two equations of
/// [`INJ_NON_LEFT_LINEAR`] never both apply: not found. It is found where:
/// - `SortC{} < SortA{}` and `SortC{} < SortB{}` are written: a common lower sort, whose injected
///   elements both injections give by coherence ([ruling] (3)), so the two may meet;
/// - a second symbol carries `sortInjection{}()`: which one t401's conventions are about is
///   unstated (kk:t841-several-sort-injections (4)), so they separate nothing.
#[test]
fn injections_from_sorts_with_no_common_lower_sort_separate_a_non_left_linear_equation() {
    let inputs = |extra: &str| {
        (
            INJ_NON_LEFT_LINEAR.replace("EXTRA", extra),
            r"Lblcheck{}(Lbla{}())".to_owned(),
            "M".to_owned(),
        )
    };
    let apart = inputs("");
    // The same with `SortA{} < SortS{}` written only as the chain `SortA{} < SortC{} < SortS{}`:
    // the relation is the written pairs closed under transitivity
    // (kk:t399-inj-coherence-convention [ruling.kore] (4)), so the convention holds there too.
    let chain = (
        apart.0.replace(
            r"axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, inj{SortA{}, SortS{}} (From:SortA{}))) [subsort{SortA{}, SortS{}}()]",
            r"axiom{R} \exists{R} (Val:SortC{}, \equals{SortC{}, R} (Val:SortC{}, inj{SortA{}, SortC{}} (From:SortA{}))) [subsort{SortA{}, SortC{}}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, inj{SortC{}, SortS{}} (From:SortC{}))) [subsort{SortC{}, SortS{}}()]",
        ),
        apart.1.clone(),
        apart.2.clone(),
    );
    assert!(
        chain.0.contains("subsort{SortA{}, SortC{}}")
            && !chain.0.contains("subsort{SortA{}, SortS{}}")
    );
    for (name, inputs) in [("direct pairs", &apart), ("a chain", &chain)] {
        assert!(
            found_of_form(inputs, UndecidedForm::EquationNonLeftLinear).is_empty(),
            "{name}: {:?}",
            found(&inputs.0, &inputs.2)
        );
    }
    for (name, extra) in [
        (
            "common lower sort",
            r"axiom{R} \exists{R} (Val:SortA{}, \equals{SortA{}, R} (Val:SortA{}, inj{SortC{}, SortA{}} (From:SortC{}))) [subsort{SortC{}, SortA{}}()]
  axiom{R} \exists{R} (Val:SortB{}, \equals{SortB{}, R} (Val:SortB{}, inj{SortC{}, SortB{}} (From:SortC{}))) [subsort{SortC{}, SortB{}}()]",
        ),
        (
            "two sort injections",
            r"symbol inj2{From, To}(From) : To [sortInjection{}()]",
        ),
    ] {
        let found = found_of_form(&inputs(extra), UndecidedForm::EquationNonLeftLinear);
        assert!(
            found.len() == 1 && found[0].contains("repeat the variable VarX"),
            "{name}: {found:?}"
        );
    }
}

/// k-rust-a8's ruling of 2026-12-05 on KLOPREF-2, kk:t401-inj-ctor-distinct [ruling] (1): an
/// injection into `SortS{}` and a constructor of `SortS{}` share no element, so
/// `f(inj{A,S}(X), inj{A,S}(X)) = a()` beside `f(w(), Z) = b()`, `w` a free constructor of
/// `SortS{}`, never both apply: not found (contractsec's `lev(inj{Id}(X), ..)` beside
/// `lev(witness(), _)`). It is found where t401's scope does not select the pair: `w` carries
/// `anywhere{}()`, or a second symbol carries `sortInjection{}()`
/// (kk:t841-several-sort-injections (4)).
#[test]
fn an_injection_against_a_constructor_of_its_target_sort_separates_a_non_left_linear_equation() {
    let inputs = |w_attributes: &str, extra: &str| {
        let text = INJ_NON_LEFT_LINEAR
            .replace(
                "EXTRA",
                &format!("symbol Lblw{{}}() : SortS{{}} [{w_attributes}]\n  {extra}"),
            )
            .replace(r"inj{SortB{}, SortS{}} (VarY:SortB{})", r"Lblw{}()");
        assert!(text.contains(r"(X0:SortS{}, Lblw{}())"));
        (text, r"Lblcheck{}(Lbla{}())".to_owned(), "M".to_owned())
    };
    let apart = inputs("constructor{}(), functional{}()", "");
    assert!(
        found_of_form(&apart, UndecidedForm::EquationNonLeftLinear).is_empty(),
        "{:?}",
        found(&apart.0, &apart.2)
    );
    for (name, inputs) in [
        (
            "an anywhere constructor",
            inputs("constructor{}(), functional{}(), anywhere{}()", ""),
        ),
        (
            "two sort injections",
            inputs(
                "constructor{}(), functional{}()",
                r"symbol inj2{From, To}(From) : To [sortInjection{}()]",
            ),
        ),
    ] {
        let found = found_of_form(&inputs, UndecidedForm::EquationNonLeftLinear);
        assert!(
            found.len() == 1 && found[0].contains("repeat the variable VarX"),
            "{name}: {found:?}"
        );
    }
}

/// `f(X, X) = a()` at `f`'s argument sort `SORT`, beside `f(FIRST, SECOND) = b()`; the three
/// builtin-hooked sorts and a hookless token sort `SortTok{}` are declared, and `yes` is a
/// function of `SortBool{}` (the load refuses a constructor of a hooked sort or of one with
/// domain values, so a constructor never meets a domain value of its own sort).
const DV_NON_LEFT_LINEAR: &str = r#"[]
module M
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-sort SortBool{} [hook{}("BOOL.Bool")]
  hooked-sort SortFloat{} [hook{}("FLOAT.Float")]
  sort SortTok{} [hasDomainValues{}()]
  sort SortS{} []
  sort SortP{} []
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblb{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblyes{}() : SortBool{} [function{}()]
  symbol Lblf{}(SORT, SORT) : SortS{} [function{}()]
  symbol Lblcheck{}(SortS{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblfound{}() : SortP{} [constructor{}(), functional{}()]
  axiom{} \not{SortS{}} (\and{SortS{}} (Lbla{}(), Lblb{}())) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SORT, R} (X0:SORT, VarX:SORT), \and{R} (\in{SORT, R} (X1:SORT, VarX:SORT), \top{R} ()))), \equals{SortS{}, R} (Lblf{}(X0:SORT, X1:SORT), \and{SortS{}} (Lbla{}(), \top{SortS{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SORT, R} (X0:SORT, FIRST), \and{R} (\in{SORT, R} (X1:SORT, SECOND), \top{R} ()))), \equals{SortS{}, R} (Lblf{}(X0:SORT, X1:SORT), \and{SortS{}} (Lblb{}(), \top{SortS{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblcheck{}(Lbla{}()), Lblfound{}()) []
endmodule []
"#;

/// k-rust-a8's ruling of 2026-12-05 on KLOPREF-2, kk:t405-hook-attribute (D): two domain values
/// of one builtin-hooked sort whose canonical texts differ are two values, so `f(X, X) = a()`
/// beside `f(1, 2) = b()` at `SortInt{}` never both apply: not found. Found:
/// - `1.0` and `1.00` at `SortFloat{}`, one value (one canonical text): the two meet at
///   `X = 1.0`, where they state `a()` and `b()`, which the text writes apart;
/// - `yes()` and `true` at `SortBool{}`, a function against a domain value: `yes()` may
///   denote `true`, undecided.
///
/// `"x"` and `"y"` at the hookless token sort `SortTok{}` are apart only under
/// kk:t440-hookless-token-dv's sentence (a) (t405 (D) holds only at a hooked sort; KLOPREF-3):
/// re-pinned from `equation-non-left-linear` to `equation-non-left-linear-hookless`, which
/// rests on that point (`hookless_non_left_linear_rests_on_t440` pins its answers).
#[test]
fn distinct_domain_values_separate_a_non_left_linear_equation() {
    let inputs = |sort: &str, first: &str, second: &str| {
        (
            DV_NON_LEFT_LINEAR
                .replace("SORT", sort)
                .replace("FIRST", first)
                .replace("SECOND", second),
            r"Lblcheck{}(Lbla{}())".to_owned(),
            "M".to_owned(),
        )
    };
    let apart = inputs(
        "SortInt{}",
        r#"\dv{SortInt{}}("1")"#,
        r#"\dv{SortInt{}}("2")"#,
    );
    assert!(
        found_of_form(&apart, UndecidedForm::EquationNonLeftLinear).is_empty(),
        "{:?}",
        found(&apart.0, &apart.2)
    );
    for (name, inputs, why) in [
        (
            "1.0 and 1.00",
            inputs(
                "SortFloat{}",
                r#"\dv{SortFloat{}}("1.0")"#,
                r#"\dv{SortFloat{}}("1.00")"#,
            ),
            "are not one term",
        ),
        (
            "a Bool function against a domain value",
            inputs("SortBool{}", r"Lblyes{}()", r#"\dv{SortBool{}}("true")"#),
            "only up to",
        ),
    ] {
        let found = found_of_form(&inputs, UndecidedForm::EquationNonLeftLinear);
        assert!(
            found.len() == 1
                && found[0].contains("repeat the variable VarX")
                && found[0].contains(why),
            "{name}: {found:?}"
        );
    }
    let hookless = inputs(
        "SortTok{}",
        r#"\dv{SortTok{}}("x")"#,
        r#"\dv{SortTok{}}("y")"#,
    );
    assert!(
        found_of_form(&hookless, UndecidedForm::EquationNonLeftLinear).is_empty(),
        "{:?}",
        found(&hookless.0, &hookless.2)
    );
    let found = found_of_form(&hookless, UndecidedForm::EquationNonLeftLinearHookless);
    assert!(
        found.len() == 1
            && found[0].contains("repeat the variable VarX")
            && found[0].contains("kk:t440-hookless-token-dv"),
        "two hookless token values: {found:?}"
    );
}

/// A `SortK` constant `dotk` carrying `constructor{}()` alone, as kompile declares `dotk`, and
/// the sentence giving its term no value: t400's reader's test does not select a symbol of
/// result `SortK`.
const DOTK_NO_VALUE: &str = r"  sort SortK{} []
  symbol Lbldotk{}() : SortK{} [constructor{}()]
  axiom{R} \not{R} (\ceil{SortK{}, R} (Lbldotk{}())) [constructor{}()]";

/// a8's ruling 1 of 2026-12-05 (OVLTOP-4d): a written sentence giving a term no value where an
/// element of the term would rest on a `constructor{}()` symbol t400's reader's test does not
/// select, with no written one-value sentence, is refused in both modes
/// (`written-no-value-residue`, KK-KRUST-L3-UNDECIDED), not decided `nomodel`: that symbol's
/// at-least part is kk:t396-ctor-attribute-alone's (5), which yields to the written sentence
/// under that entry's `stated-laws-only` (its (7)). The cases: a `dotk`-like constant at
/// `SortK`; `c` carrying `anywhere{}()` beside `constructor{}()`, its argument X or the constant
/// a; and `c` selected, applied to the `dotk`-like constant (a residue symbol in an argument).
/// The cause: without the refusal the run gives its finals {done}.
#[test]
fn a_written_sentence_giving_a_residue_constructor_term_no_value_is_refused() {
    let anywhere = "constructor{}(), anywhere{}()";
    let dotk_argument = r"  sort SortK{} []
  symbol Lbldotk{}() : SortK{} [constructor{}()]
  symbol Lblk{}(SortK{}) : SortT{} [constructor{}()]
  axiom{R} \not{R} (\ceil{SortT{}, R} (Lblk{}(Lbldotk{}()))) [constructor{}()]";
    for (context, inputs) in [
        ("dotk at SortK", no_value_text(false, DOTK_NO_VALUE)),
        (
            "anywhere c at X",
            no_value_text_of(anywhere, false, &not_ceil("X:SortT{}")),
        ),
        (
            "anywhere c at a",
            no_value_text_of(anywhere, false, &not_ceil("Lbla{}()")),
        ),
        ("k(dotk), k selected", no_value_text(false, dotk_argument)),
    ] {
        refuses_inputs(
            context,
            &inputs,
            UndecidedForm::WrittenNoValueResidue,
            tickets::UNDECIDED,
        );
    }
}

/// The kompiled texts of k2lean's fixtures, each with the prelude's `append` (its left sides
/// linear, `append(kseq(K, KS), T)` beside `append(dotk(), T)`), hold no equation that is not
/// left-linear beside a sibling it is neither separated from nor shown to agree with.
///
/// KLOPREF found the form, before KLOPREF-2's unification, at 44 of the 45 fixture directories
/// (57 sentences). KLOPREF-2 (k-rust-a8's ruling of 2026-12-05) decides each:
/// - the BOOL prelude's `B xorBool B = false` beside `false xorBool B = B` (43): they meet at
///   `B = false` and state `false` there, one term;
/// - a user function over a cell map, its item's key repeated in the item, beside the sibling
///   at the map's unit (escrow, fuel, freekey (2), drf, handoff, twolayer (3), twoparam (2),
///   walk (2)): the unit against a concatenation holding an item, separated (b);
/// - contractsec's `lev(inj{Id}(X), X |-> L M)` beside `lev(inj{Int}(_), _)`: injections from
///   `Id` and `Int`, no common lower sort, `Int < Value < Expr` and `Id < Expr` written,
///   separated (c);
/// - contractsec's `lev(inj{Id}(X), X |-> L M)` beside `lev(witness(), _)` and its other
///   siblings of that class (`read(_)`, `disclose(E)`, `E1 + E2`, `E1 < E2`, by contractsec.k):
///   an injection into `Expr` against a constructor of `Expr`, separated by
///   kk:t401-inj-ctor-distinct [ruling] (1) (k-rust-a8's later ruling of 2026-12-05).
#[test]
fn kompiled_fixtures_hold_no_non_left_linear_sentence() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../k2lean/tests/fixtures");
    let (scanned, hits) = form_hits(&[root], UndecidedForm::EquationNonLeftLinear);
    assert!(scanned > 0);
    assert!(hits.is_empty(), "{hits:#?}");
}

/// The same over kcore's f2-examples, kompiled texts of every library module (109 MB: run by
/// hand).
#[test]
#[ignore = "a scan of kcore's f2-examples, run by hand"]
fn f2_examples_hold_no_non_left_linear_sentence() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../kcore/kcore-spec/f2-examples");
    let (scanned, hits) = form_hits(&[root], UndecidedForm::EquationNonLeftLinear);
    assert!(scanned > 0);
    assert!(hits.is_empty(), "{hits:#?}");
}

/// The kompiled texts under `roots` (each `definition.kore`, or `*.kore` beside it) whose last
/// module, kompile's main module, loads: how many, and the sentences of `form` found in them.
fn form_hits(roots: &[PathBuf], form: UndecidedForm) -> (usize, Vec<String>) {
    let (scanned, hits) = forms_hits(roots, &[form]);
    (scanned, hits.into_iter().map(|(_, hit)| hit).collect())
}

/// [`form_hits`] of each of `forms` in one scan, each hit beside its form.
fn forms_hits(roots: &[PathBuf], forms: &[UndecidedForm]) -> (usize, Vec<(UndecidedForm, String)>) {
    let mut documents = Vec::new();
    for root in roots {
        for entry in fs::read_dir(root).unwrap().flatten() {
            let path = entry.path();
            if path.is_dir() {
                let definition = path.join("definition.kore");
                if definition.exists() {
                    documents.push(definition);
                }
            } else if path
                .extension()
                .is_some_and(|extension| extension == "kore")
            {
                documents.push(path);
            }
        }
    }
    documents.sort();
    let mut scanned = 0;
    let mut hits = Vec::new();
    for document in documents {
        let text = fs::read_to_string(&document).unwrap();
        let Ok(parsed) = parse_definition(&text) else {
            continue;
        };
        let Some(module) = parsed.modules.last().map(|module| module.name.clone()) else {
            continue;
        };
        let Ok(loaded) = BackendDefinition::internalize(&parsed, &module) else {
            continue;
        };
        scanned += 1;
        hits.extend(
            undecided_sentences(&parsed, &module, &loaded)
                .into_iter()
                .filter(|found| forms.contains(&found.form))
                .map(|found| {
                    (
                        found.form,
                        format!("{}: {}", document.display(), found.sentence),
                    )
                }),
        );
    }
    (scanned, hits)
}

/// NJUNREAD: kompile's constructor-attributed sentences (no-junk, with `\top` at a sort with
/// domain values; no-confusion; injectivity) are each read, so no kompiled text of k2lean's
/// fixtures holds a `constructor-axiom-unread` sentence.
#[test]
fn kompiled_fixtures_hold_no_unread_constructor_axiom() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../k2lean/tests/fixtures");
    let (scanned, hits) = form_hits(&[root], UndecidedForm::ConstructorAxiomUnread);
    assert!(scanned > 0);
    assert!(hits.is_empty(), "{hits:#?}");
}

/// NJUNREAD (PROBEC3): native/controls/c5326-probec3-nojunk-diagonal-generator-nomodel,
/// `\or(a, \exists X. f(X, X))` carrying `constructor{}()`, whose end is
/// nomodel{kk:t396-ctor-attribute-alone, kk:t836-written-facts-no-denotation}. The load sets the
/// axiom aside and no reader read it (no `\bottom`), so the run's finals {a} were given in both
/// modes. Now refused in both modes (`constructor-axiom-unread`); a precision answer, the no
/// model, is a later lane's.
#[test]
fn an_unread_constructor_axiom_refuses_c5326() {
    refuses_inputs(
        "c5326",
        &control("c5326-probec3-nojunk-diagonal-generator-nomodel"),
        UndecidedForm::ConstructorAxiomUnread,
        tickets::UNREAD_CONSTRUCTOR_AXIOM,
    );
}

/// NJUNREAD meets FREEGEN-3b's RULE: a written no-confusion sentence at sort parameters,
/// `\not(\and(c{S}(), d{S}()))` carrying `constructor{}()`, adds nothing only where Layer 1 keeps
/// the two instances apart (kk:t396-ctor-attribute-alone (4)'s clash, gated). With both plain
/// constructors it is read; with `c` declared `anywhere{}()`, out of the clash's scope
/// (kk:t818-kore-anywhere-apart), the sentence states an apartness no reader holds, and it is
/// found unread. The bare `constructor{}()` attribute is no longer enough.
#[test]
fn a_parametric_no_confusion_sentence_is_read_only_where_layer_one_keeps_the_pair_apart() {
    let text = |c_attributes: &str| {
        format!(
            r"[]
module M
  sort SortD{{}} []
  symbol Lblc{{S}}() : SortD{{}} [constructor{{}}(), functional{{}}(){c_attributes}]
  symbol Lbld{{S}}() : SortD{{}} [constructor{{}}(), functional{{}}()]
  axiom{{S}} \not{{SortD{{}}}} (\and{{SortD{{}}}} (Lblc{{S}}(), Lbld{{S}}())) [constructor{{}}()]
endmodule []
"
        )
    };
    let unread = |definition: &str| {
        found(definition, "M")
            .into_iter()
            .filter(|found| found.form == UndecidedForm::ConstructorAxiomUnread)
            .map(|found| found.sentence)
            .collect::<Vec<_>>()
    };
    let apart = unread(&text(""));
    assert!(apart.is_empty(), "{apart:?}");
    let withheld = unread(&text(", anywhere{}()"));
    assert_eq!(withheld.len(), 1, "{withheld:?}");
}

/// NJUNREAD: c5326's text with the no-junk sentence's `\bottom` written, `n` given as `operand`.
fn diagonal_text(operand: &str) -> (String, String, String) {
    let text = format!(
        r"[]
module M
  sort SortS{{}} []
  symbol Lbla{{}}() : SortS{{}} [constructor{{}}()]
  symbol Lblf{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [constructor{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lbla{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblf{{}}(K0:SortS{{}}, K1:SortS{{}}))) []
  axiom{{}} \or{{SortS{{}}}} (Lbla{{}}(), {operand}, \bottom{{SortS{{}}}}()) [constructor{{}}()]
endmodule []
"
    );
    (text, "Lbla{}()".to_owned(), "M".to_owned())
}

/// NJUNREAD step 2: a no-junk operand lists its head's whole image only where the head's
/// arguments are distinct variables its own `\exists` binders bind, each once. `\exists X.
/// f(X, X)` covers f's diagonal alone, so with `\bottom` written the sentence is not read as
/// listing f, and refuses (`constructor-axiom-unread`) in both modes; so do an operand with a
/// free argument and one with a binder no argument uses. The contrast `\exists X. \exists Y.
/// f(X, Y)` is read as before: no unread sentence, and the run's finals stand.
#[test]
fn a_no_junk_operand_lists_a_generator_only_at_distinct_bound_variables() {
    for (name, operand) in [
        (
            "diagonal",
            r"\exists{SortS{}} (X:SortS{}, Lblf{}(X:SortS{}, X:SortS{}))",
        ),
        (
            "free",
            r"\exists{SortS{}} (X:SortS{}, Lblf{}(X:SortS{}, Y:SortS{}))",
        ),
        (
            "unused binder",
            r"\exists{SortS{}} (Z:SortS{}, \exists{SortS{}} (X:SortS{}, \exists{SortS{}} (Y:SortS{}, Lblf{}(X:SortS{}, Y:SortS{}))))",
        ),
    ] {
        refuses_inputs(
            name,
            &diagonal_text(operand),
            UndecidedForm::ConstructorAxiomUnread,
            tickets::UNREAD_CONSTRUCTOR_AXIOM,
        );
    }
    let inputs = diagonal_text(
        r"\exists{SortS{}} (X:SortS{}, \exists{SortS{}} (Y:SortS{}, Lblf{}(X:SortS{}, Y:SortS{})))",
    );
    let unread: Vec<UndecidedSentence> = found(&inputs.0, &inputs.2)
        .into_iter()
        .filter(|found| found.form == UndecidedForm::ConstructorAxiomUnread)
        .collect();
    assert!(unread.is_empty(), "{unread:?}");
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let answer = record(&inputs, mode).answer;
        assert!(
            matches!(answer, DirectAnswer::Finals(_)),
            "{mode:?}: {answer:?}"
        );
    }
}

/// NOJUNKFORM: a text of constructors `a`, `f(S)`, `g(S, S)` of one sort `S`, each with its
/// one-value sentence, with `axiom` written; `omitted` adds a constructor `b` with its one-value
/// sentence, which no no-junk operand below lists.
fn spelled_no_junk_text(omitted: bool, axiom: &str) -> (String, String, String) {
    let b = if omitted {
        r"
  symbol Lblb{}() : SortS{} [constructor{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblb{}())) []"
    } else {
        ""
    };
    let text = format!(
        r"[]
module M
  sort SortS{{}} []
  symbol Lbla{{}}() : SortS{{}} [constructor{{}}()]
  symbol Lblf{{}}(SortS{{}}) : SortS{{}} [constructor{{}}()]
  symbol Lblg{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [constructor{{}}()]{b}
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lbla{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblf{{}}(K0:SortS{{}}))) []
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblg{{}}(K0:SortS{{}}, K1:SortS{{}}))) []
  {axiom}
endmodule []
"
    );
    (text, "Lbla{}()".to_owned(), "M".to_owned())
}

/// The listing operands of [`spelled_no_junk_text`]'s no-junk sentence: `a`, `f` and `g`, each
/// at distinct bound variables.
const LISTED_A_F_G: &str = r"Lbla{}(), \exists{SortS{}} (X:SortS{}, Lblf{}(X:SortS{})), \exists{SortS{}} (X:SortS{}, \exists{SortS{}} (Y:SortS{}, Lblg{}(X:SortS{}, Y:SortS{})))";

/// What a test compares of two answers whose causes print a sentence in its own spelling: the
/// answer's kind with its ticket, entry, entries or finals.
fn answer_shape(answer: &DirectAnswer) -> String {
    match answer {
        DirectAnswer::Finals(finals) => format!("finals {finals:?}"),
        DirectAnswer::Refused { entry, .. } => format!("refused {entry}"),
        DirectAnswer::Unsupported { ticket, .. } => format!("unsupported {ticket}"),
        DirectAnswer::NoModel { entries, .. } => format!("nomodel {entries:?}"),
        other => format!("{other:?}"),
    }
}

/// NOJUNKFORM (k-rust-a8's ruling of 2026-12-05): an axiom holds where its pattern denotes the
/// whole carrier, `\or` is associative with unit `\bottom`, and attributes do not change what a
/// sentence states (kk:t396-ctor-attribute-alone (3)). So `\or(a, f.., g..)` states the same no
/// junk with or without a `\bottom` operand, nested or flat, with or without `constructor{}()`,
/// and every spelling is read as the `\bottom`-terminated `constructor{}()` one kompile writes:
/// the same forms found and the same answer in both modes. Before, the spellings without the
/// `\bottom` were found `constructor-axiom-unread` (refused) and those without the attribute were
/// refused at the load (`krust-theory-sentence-unread`). The cause, by contrast: with every
/// symbol of `S` listed no sentence is found and the run gives its finals; with `b` declared and
/// left out, the no-junk sentence is found beside `b` in every spelling.
#[test]
fn a_no_junk_sentence_is_read_by_its_meaning_not_its_spelling() {
    let bottom = r"\bottom{SortS{}}()";
    let nested = r"Lbla{}(), \or{SortS{}} (\exists{SortS{}} (X:SortS{}, Lblf{}(X:SortS{})), \exists{SortS{}} (X:SortS{}, \exists{SortS{}} (Y:SortS{}, Lblg{}(X:SortS{}, Y:SortS{}))))";
    let spellings = [
        (
            "no bottom",
            format!(r"axiom{{}} \or{{SortS{{}}}} ({LISTED_A_F_G}) [constructor{{}}()]"),
        ),
        (
            "nested, no bottom",
            format!(r"axiom{{}} \or{{SortS{{}}}} ({nested}) [constructor{{}}()]"),
        ),
        (
            "no attribute",
            format!(r"axiom{{}} \or{{SortS{{}}}} ({LISTED_A_F_G}, {bottom}) []"),
        ),
        (
            "no attribute, no bottom",
            format!(r"axiom{{}} \or{{SortS{{}}}} ({LISTED_A_F_G}) []"),
        ),
    ];
    let kompiled =
        format!(r"axiom{{}} \or{{SortS{{}}}} ({LISTED_A_F_G}, {bottom}) [constructor{{}}()]");
    for omitted in [false, true] {
        let reference = spelled_no_junk_text(omitted, &kompiled);
        let forms = |inputs: &(String, String, String)| -> Vec<UndecidedForm> {
            found(&inputs.0, &inputs.2)
                .into_iter()
                .map(|found| found.form)
                .collect()
        };
        let reference_forms = forms(&reference);
        assert!(
            !reference_forms.contains(&UndecidedForm::ConstructorAxiomUnread),
            "{reference_forms:?}"
        );
        assert_eq!(reference_forms.is_empty(), !omitted, "{reference_forms:?}");
        let reference_answers: Vec<String> = [ReadingModeArg::Default, ReadingModeArg::Strict]
            .into_iter()
            .map(|mode| answer_shape(&record(&reference, mode).answer))
            .collect();
        if !omitted {
            assert!(
                reference_answers
                    .iter()
                    .all(|answer| answer.starts_with("finals")),
                "{reference_answers:?}"
            );
        }
        for (name, axiom) in &spellings {
            let context = format!("{name}, b omitted: {omitted}");
            let inputs = spelled_no_junk_text(omitted, axiom);
            assert_eq!(forms(&inputs), reference_forms, "{context}");
            let answers: Vec<String> = [ReadingModeArg::Default, ReadingModeArg::Strict]
                .into_iter()
                .map(|mode| answer_shape(&record(&inputs, mode).answer))
                .collect();
            assert_eq!(answers, reference_answers, "{context}");
        }
    }
}

/// NOJUNKFORM-2 (k-rust-a8's ruling (b) of 2026-12-05: set aside listings only): an `\or`, with
/// or without `\bottom`, one of whose operands lists no generator's whole image
/// (`\exists X. g(X, X)`, g's diagonal) is refused in both modes, never skipped. Carrying
/// `constructor{}()` the load sets it aside and no reader reads it (`constructor-axiom-unread`);
/// without the attribute the load does not set it aside, it is no no-junk listing, and refuses it
/// as a sentence of the theory it neither runs nor reads (`krust-theory-sentence-unread`). The
/// contrast, `\exists X. \exists Y. g(X, Y)` in the same spellings, is read, its run giving its
/// finals (`a_no_junk_sentence_is_read_by_its_meaning_not_its_spelling`).
#[test]
fn a_no_junk_shaped_axiom_with_an_unlisting_operand_is_refused_in_every_spelling() {
    let operands = r"Lbla{}(), \exists{SortS{}} (X:SortS{}, Lblf{}(X:SortS{})), \exists{SortS{}} (X:SortS{}, Lblg{}(X:SortS{}, X:SortS{}))";
    for (name, bottom) in [("bottom", r", \bottom{SortS{}}()"), ("no bottom", "")] {
        refuses_inputs(
            name,
            &spelled_no_junk_text(
                false,
                &format!(r"axiom{{}} \or{{SortS{{}}}} ({operands}{bottom}) [constructor{{}}()]"),
            ),
            UndecidedForm::ConstructorAxiomUnread,
            tickets::UNREAD_CONSTRUCTOR_AXIOM,
        );
        let inputs = spelled_no_junk_text(
            false,
            &format!(r"axiom{{}} \or{{SortS{{}}}} ({operands}{bottom}) []"),
        );
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let context = format!("{name}, no attribute, {mode:?}");
            match &record(&inputs, mode).answer {
                DirectAnswer::Unsupported { ticket, cause } => {
                    assert_eq!(*ticket, tickets::AXIOM, "{context}: {cause}");
                    assert!(
                        cause.contains("krust-theory-sentence-unread"),
                        "{context}: {cause}"
                    );
                }
                other => panic!("{context}: {other:?}"),
            }
        }
    }
}

/// NOJUNKFORM-2 (k-rust-a8's ruling (a) of 2026-12-05): an axiom carrying `simplification{}()`
/// is a claim, not a sentence (kk:t217), so no reader counts it as a confinement, whatever it
/// spells. With `b` declared and left out, the `\bottom`-terminated listing of `a`, `f` and `g`
/// carrying `constructor{}()` is found beside `b` as a no-junk sentence; the same listing carrying
/// `simplification{}()` too is found beside nothing, and is refused as a set-aside axiom no reader
/// reads (`constructor-axiom-unread`), never counted.
#[test]
fn a_simplification_listing_is_counted_by_no_confinement_reader() {
    let listing = format!(r"\or{{SortS{{}}}} ({LISTED_A_F_G}, \bottom{{SortS{{}}}}())");
    let forms = |attributes: &str| -> Vec<UndecidedForm> {
        let inputs = spelled_no_junk_text(true, &format!(r"axiom{{}} {listing} [{attributes}]"));
        found(&inputs.0, &inputs.2)
            .into_iter()
            .map(|found| found.form)
            .collect()
    };
    let sentence = forms("constructor{}()");
    assert!(!sentence.is_empty(), "{sentence:?}");
    assert!(
        !sentence.contains(&UndecidedForm::ConstructorAxiomUnread),
        "{sentence:?}"
    );
    let claim = forms("constructor{}(), simplification{}()");
    assert_eq!(claim, [UndecidedForm::ConstructorAxiomUnread], "{claim:?}");
}

/// NJROUTES (k-rust-a8's ruling of 2026-12-05): a route that loads a definition and answers
/// without reading the text refuses, before the load, an axiom the load sets aside and no reader
/// reads, by the same test the whole text's `constructor-axiom-unread` form asks
/// (`whole_text::unread_set_aside_axiom`, `Backend::refuse_unread_set_aside`): here the
/// `constructor{}()` `\or` one of whose operands is `g`'s diagonal, which lists no generator's
/// whole image. krun's library backend (`KrunDefinition::backend`) is such a route. The contrast:
/// the listing of `a`, `f` and `g` loads, beside kompile's no-confusion, injectivity and
/// `\top`-operand `\or` sentences, which carry `constructor{}()` too and which readers read.
#[test]
fn a_route_that_reads_no_text_refuses_an_unread_set_aside_axiom_at_the_load() {
    let diagonal = r"axiom{} \or{SortS{}} (Lbla{}(), \exists{SortS{}} (X:SortS{}, Lblf{}(X:SortS{})), \exists{SortS{}} (X:SortS{}, Lblg{}(X:SortS{}, X:SortS{})), \bottom{SortS{}}()) [constructor{}()]";
    let kompiled = format!(
        r"axiom{{}} \or{{SortS{{}}}} ({LISTED_A_F_G}, \bottom{{SortS{{}}}}()) [constructor{{}}()]
  axiom{{}} \not{{SortS{{}}}} (\and{{SortS{{}}}} (Lbla{{}}(), Lblf{{}}(X0:SortS{{}}))) [constructor{{}}()]
  axiom{{}} \implies{{SortS{{}}}} (\and{{SortS{{}}}} (Lblf{{}}(X0:SortS{{}}), Lblf{{}}(Y0:SortS{{}})), Lblf{{}}(\and{{SortS{{}}}} (X0:SortS{{}}, Y0:SortS{{}}))) [constructor{{}}()]
  axiom{{}} \or{{SortS{{}}}} (\top{{SortS{{}}}}(), \bottom{{SortS{{}}}}()) [constructor{{}}()]"
    );
    let krun_backend = |text: &str| {
        let frontend = k_rust::definition::Definition {
            main_module: "M".to_owned(),
            modules: Vec::new(),
            attributes: Default::default(),
        };
        let variables = std::collections::BTreeMap::new();
        k_rust::krun::KrunDefinition {
            main_module: "M",
            syntax_module: "M",
            frontend_definition: &frontend,
            configuration_variables: &variables,
            execution_rewrite_order: &[],
            definition_kore: text,
        }
        .backend(k_rust::backend::BackendOptions::DEFAULT)
        .map(drop)
        .map_err(|error| format!("{error:?}"))
    };
    let (text, _, module) = spelled_no_junk_text(false, diagonal);
    let unread =
        k_rust::whole_text::unread_set_aside_axiom(&parse_definition(&text).unwrap(), &module)
            .expect("the diagonal is set aside and read by no reader");
    assert_eq!(unread.form, UndecidedForm::ConstructorAxiomUnread);
    let refused = k_rust::backend::Backend::refuse_unread_set_aside(
        &parse_definition(&text).unwrap(),
        &module,
    )
    .unwrap_err()
    .to_string();
    assert!(
        refused.contains(tickets::UNREAD_CONSTRUCTOR_AXIOM)
            && refused.ends_with("(constructor-axiom-unread)"),
        "{refused}"
    );
    let krun = krun_backend(&text).unwrap_err();
    assert!(
        krun.contains(tickets::UNREAD_CONSTRUCTOR_AXIOM)
            && krun.contains("constructor-axiom-unread"),
        "{krun}"
    );
    let (text, _, module) = spelled_no_junk_text(false, &kompiled);
    assert_eq!(
        k_rust::whole_text::unread_set_aside_axiom(&parse_definition(&text).unwrap(), &module)
            .map(|found| found.to_string()),
        None
    );
    krun_backend(&text).unwrap();
    // `\not(\ceil(a()))` gives `a()` no value. The whole text reads it (`no_value_sentences`,
    // which decides it), so it is no `constructor-axiom-unread` there; a route that reads no
    // text runs no such reader, and refuses it.
    let no_value = r"axiom{R} \not{R} (\ceil{SortS{}, R} (Lbla{}())) [constructor{}()]";
    let (text, _, module) = spelled_no_junk_text(false, no_value);
    assert!(
        !found(&text, &module)
            .iter()
            .any(|found| found.form == UndecidedForm::ConstructorAxiomUnread)
    );
    assert!(
        k_rust::whole_text::unread_set_aside_axiom(&parse_definition(&text).unwrap(), &module)
            .is_some()
    );
    let krun = krun_backend(&text).unwrap_err();
    assert!(krun.contains("constructor-axiom-unread"), "{krun}");
}

/// NOJUNKFORM: a no-junk sentence of one operand, `\exists X. f(X)` as the whole axiom, states
/// what `\or(\exists X. f(X))` would: every element of `S` is f's. It is not read as a no-junk
/// sentence yet: the load refuses it, with or without `constructor{}()`, as a sentence of the
/// theory it neither runs nor reads (`krust-theory-sentence-unread`), in both modes, so no answer
/// stands beside it. The cause: the same operand beside `a` and `g` under an `\or` is read
/// (`a_no_junk_sentence_is_read_by_its_meaning_not_its_spelling`).
#[test]
fn a_one_operand_no_junk_sentence_is_refused_at_the_load() {
    for attributes in ["constructor{}()", ""] {
        let inputs = spelled_no_junk_text(
            false,
            &format!(
                r"axiom{{}} \exists{{SortS{{}}}} (X:SortS{{}}, Lblf{{}}(X:SortS{{}})) [{attributes}]"
            ),
        );
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let context = format!("[{attributes}] {mode:?}");
            match &record(&inputs, mode).answer {
                DirectAnswer::Unsupported { ticket, cause } => {
                    assert_eq!(*ticket, tickets::AXIOM, "{context}: {cause}");
                    assert!(
                        cause.contains("krust-theory-sentence-unread"),
                        "{context}: {cause}"
                    );
                }
                other => panic!("{context}: {other:?}"),
            }
        }
    }
}

/// NJUNREAD step 1: each other constructor-attributed shape the load sets aside, read or
/// refused. Read: a no-junk sentence with `\top` (it holds in every model), a no-confusion
/// sentence at distinct variables, an injectivity sentence, a `\not(\ceil(..))` (the no-value
/// form's). Refused in both modes (or decided false): a lone `\bottom`, a `\not` of one symbol's
/// two applications, a `\not` at a ground argument, an `\implies` of no injectivity shape.
#[test]
fn each_set_aside_constructor_shape_is_read_or_refused() {
    let text = |axiom: &str| {
        (
            format!(
                r"[]
module M
  sort SortS{{}} []
  symbol Lbla{{}}() : SortS{{}} [constructor{{}}()]
  symbol Lblb{{}}() : SortS{{}} [constructor{{}}()]
  symbol Lblf{{}}(SortS{{}}) : SortS{{}} [constructor{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lbla{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblb{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblf{{}}(K0:SortS{{}}))) []
  {axiom}
endmodule []
"
            ),
            "Lbla{}()".to_owned(),
            "M".to_owned(),
        )
    };
    for (name, axiom) in [
        (
            "top",
            r"axiom{} \or{SortS{}} (\top{SortS{}}(), Lbla{}(), \bottom{SortS{}}()) [constructor{}()]",
        ),
        (
            "apart",
            r"axiom{} \not{SortS{}} (\and{SortS{}} (Lblf{}(X0:SortS{}), Lbla{}())) [constructor{}()]",
        ),
        (
            "injectivity",
            r"axiom{} \implies{SortS{}} (\and{SortS{}} (Lblf{}(X0:SortS{}), Lblf{}(Y0:SortS{})), Lblf{}(\and{SortS{}} (X0:SortS{}, Y0:SortS{}))) [constructor{}()]",
        ),
        (
            "no value",
            r"axiom{} \not{SortS{}} (\ceil{SortS{}, SortS{}} (Lblb{}())) [constructor{}()]",
        ),
    ] {
        let inputs = text(axiom);
        let unread: Vec<UndecidedSentence> = found(&inputs.0, &inputs.2)
            .into_iter()
            .filter(|found| found.form == UndecidedForm::ConstructorAxiomUnread)
            .collect();
        assert!(unread.is_empty(), "{name}: {unread:?}");
    }
    for (name, axiom) in [
        ("bottom", r"axiom{} \bottom{SortS{}}() [constructor{}()]"),
        (
            "apart of one symbol",
            r"axiom{} \not{SortS{}} (\and{SortS{}} (Lblf{}(X0:SortS{}), Lblf{}(Y0:SortS{}))) [constructor{}()]",
        ),
        (
            "apart at a ground argument",
            r"axiom{} \not{SortS{}} (\and{SortS{}} (Lblf{}(Lbla{}()), Lblb{}())) [constructor{}()]",
        ),
        (
            "implies",
            r"axiom{} \implies{SortS{}} (Lbla{}(), Lblb{}()) [constructor{}()]",
        ),
    ] {
        let inputs = text(axiom);
        let unread = found(&inputs.0, &inputs.2)
            .into_iter()
            .any(|found| found.form == UndecidedForm::ConstructorAxiomUnread);
        assert!(unread, "{name}");
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let answer = record(&inputs, mode).answer;
            assert!(
                matches!(
                    answer,
                    DirectAnswer::Unsupported { .. } | DirectAnswer::NoModel { .. }
                ),
                "{name} in {mode:?}: {answer:?}"
            );
        }
    }
}

/// a8's ruling 3 of 2026-12-05 (OVLTOP-4d): the spellings of a sentence giving a term no value
/// that the written-no-value form does not read, at `c` carrying no attribute (t400's reader's
/// test selects it) or `constructor{}()`, no one-value sentence of it written, the axiom
/// unmarked or carrying `constructor{}()`. Each is refused at load, or loads and is refused at
/// the whole text in both modes (`written-no-value-unread`, KK-KRUST-L3-UNDECIDED), or loads
/// and is read: never do the run's finals {done} stand beside it. The table prints which.
#[test]
fn a_no_value_sentence_in_an_unread_spelling_never_keeps_the_run() {
    #[derive(Debug)]
    enum Outcome {
        LoadRefuses,
        Unread,
        Read,
    }
    let in_a = r"\in{SortT{}, R} (X:SortT{}, Lbla{}())";
    let kompiled_premise =
        r"\and{R} (\top{R} (), \and{R} (\in{SortT{}, R} (X0:SortT{}, Lbla{}()), \top{R} ()))";
    let shapes = [
        (
            r"\implies(\in, c(X) = \bottom)",
            format!(
                r"\implies{{R}} ({in_a}, \equals{{SortT{{}}, R}} (Lblc{{}}(X:SortT{{}}), \bottom{{SortT{{}}}} ()))"
            ),
        ),
        (
            r"\implies(\in, \bottom = c(X))",
            format!(
                r"\implies{{R}} ({in_a}, \equals{{SortT{{}}, R}} (\bottom{{SortT{{}}}} (), Lblc{{}}(X:SortT{{}})))"
            ),
        ),
        (
            r"\implies(\top, c(X) = \bottom)",
            r"\implies{R} (\top{R} (), \equals{SortT{}, R} (Lblc{}(X:SortT{}), \bottom{SortT{}} ()))"
                .to_owned(),
        ),
        (
            r"kompiled equation, c(X0) = \and(\bottom, \top)",
            format!(
                r"\implies{{R}} ({kompiled_premise}, \equals{{SortT{{}}, R}} (Lblc{{}}(X0:SortT{{}}), \and{{SortT{{}}}} (\bottom{{SortT{{}}}} (), \top{{SortT{{}}}} ())))"
            ),
        ),
        (
            r"\implies(\in, \not(\ceil(c(X))))",
            format!(
                r"\implies{{R}} ({in_a}, \not{{R}} (\ceil{{SortT{{}}, R}} (Lblc{{}}(X:SortT{{}}))))"
            ),
        ),
        (
            r"\forall X. \bottom = c(X)",
            r"\forall{R} (X:SortT{}, \equals{SortT{}, R} (\bottom{SortT{}} (), Lblc{}(X:SortT{})))"
                .to_owned(),
        ),
        (
            r"\ceil(c(X)) = \bottom",
            r"\equals{SortT{}, R} (\ceil{SortT{}, SortT{}} (Lblc{}(X:SortT{})), \bottom{SortT{}} ())"
                .to_owned(),
        ),
        (
            r"\and(\not(\ceil(c(X))), \top)",
            r"\and{R} (\not{R} (\ceil{SortT{}, R} (Lblc{}(X:SortT{}))), \top{R} ())".to_owned(),
        ),
    ];
    let mut table = Vec::new();
    for c_attributes in ["", "constructor{}()"] {
        for (shape, body) in &shapes {
            for marked in ["", "constructor{}()"] {
                let context = format!("{shape}, c [{c_attributes}], axiom [{marked}]");
                let inputs = no_value_text_of(
                    c_attributes,
                    false,
                    &format!("  axiom{{R}} {body} [{marked}]"),
                );
                let parsed = parse_definition(&inputs.0).unwrap();
                let Ok(loaded) = BackendDefinition::internalize(&parsed, &inputs.2) else {
                    table.push((context, Outcome::LoadRefuses));
                    continue;
                };
                let sentences = read_sentences(&parsed, &inputs.2, &loaded);
                let outcome = if sentences
                    .undecided
                    .iter()
                    .any(|found| found.form == UndecidedForm::WrittenNoValueUnread)
                {
                    Outcome::Unread
                } else {
                    Outcome::Read
                };
                for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
                    let answer = record(&inputs, mode).answer;
                    assert!(
                        !matches!(answer, DirectAnswer::Finals(_)),
                        "{context} ({outcome:?}) in {mode:?}: {answer:?}"
                    );
                }
                table.push((context, outcome));
            }
        }
    }
    for (context, outcome) in &table {
        eprintln!("{outcome:?}\t{context}");
    }
}

/// TARGETCYC's text: `S` with the constructors `z`, `s(S)` and `go`, the function `f : S -> S`
/// declared with `F_ATTRIBUTES`, `F_EXISTS` in place of its one-value sentence, `SYMBOLS` among
/// the declarations, `EQUATIONS` as its equation axioms, and the rule `go => z`.
const TARGET_CYCLE: &str = r"[]
module TARGET
  sort SortS{} []
  hooked-sort SortBool{} [hook{}(BOOLHOOK), hasDomainValues{}()]
  symbol Lblz{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lbls{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblf{}(SortS{}) : SortS{} [F_ATTRIBUTES]
  SYMBOLS
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblz{}())) []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbls{}(K0:SortS{}))) []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) []
  F_EXISTS
  EQUATIONS
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lblz{}()) []
endmodule []
";

/// `f`'s one-value sentence, as kompile writes it.
const TARGET_F_EXISTS: &str = r"axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblf{}(K0:SortS{}))) [functional{}()]";

/// An equation axiom of `head : S -> S` in kompile's form, `head(X0)` with `\in(X0, X)`, the
/// premise's first conjunct `requires` and the right side `value`.
fn target_equation(head: &str, requires: &str, value: &str) -> String {
    target_equation_at(head, "X:SortS{}", requires, value)
}

/// [`target_equation`] at the argument pattern `left`: `head(X0)` with `\in(X0, left)`.
fn target_equation_at(head: &str, left: &str, requires: &str, value: &str) -> String {
    format!(
        r"axiom{{R}} \implies{{R}} (\and{{R}} ({requires}, \and{{R}} (\in{{SortS{{}}, R}} (X0:SortS{{}}, {left}), \top{{R}} ())), \equals{{SortS{{}}, R}} ({head}{{}}(X0:SortS{{}}), \and{{SortS{{}}}} ({value}, \top{{SortS{{}}}} ()))) []"
    )
}

/// [`TARGET_CYCLE`] filled in, with the start `go`.
fn target_cycle_inputs(
    f_attributes: &str,
    f_exists: bool,
    symbols: &str,
    equations: &[String],
) -> (String, String, String) {
    (
        TARGET_CYCLE
            .replace("BOOLHOOK", r#""BOOL.Bool""#)
            .replace("F_ATTRIBUTES", f_attributes)
            .replace("F_EXISTS", if f_exists { TARGET_F_EXISTS } else { "" })
            .replace("SYMBOLS", symbols)
            .replace("EQUATIONS", &equations.join("\n  ")),
        r"Lblgo{}()".to_owned(),
        "TARGET".to_owned(),
    )
}

#[test]
fn value_cycle_names_the_first_available_existence_basis() {
    let cycle = target_equation("Lblf", r"\top{R} ()", r"Lbls{}(Lblf{}(X:SortS{}))");
    for (attributes, basis) in [
        ("function{}()", "its written one-value sentence"),
        ("function{}(), total{}()", "total{}()"),
        ("function{}(), total{}(), functional{}()", "functional{}()"),
    ] {
        let inputs = target_cycle_inputs(attributes, true, "", std::slice::from_ref(&cycle));
        let found = found_of_form(&inputs, UndecidedForm::EquationValueCycle);
        assert_eq!(found.len(), 1, "{attributes}: {found:?}");
        assert!(
            found[0].contains(&format!("Lblf has a value at every argument ({basis})")),
            "{attributes}: {found:?}"
        );
    }
}

/// TARGETCYC (k-rust-a8's ruling of 2026-12-05): `f(X) = s(f(X))` beside `f`'s value at every
/// argument (`functional{}()` and its one-value sentence) leaves the text no model under
/// kk:t710-ctor-terms-finite's default `generated`, `f(x)`'s value being a term that is its own
/// proper subterm. krust answered `{z}` by default (the run never applies `f`), recording t400's
/// one-value and t397's functional-axiom: a wrong value. Now refused in both modes
/// (`equation-value-cycle`, its own ticket), recording no reading. The strict run stopped open
/// at kk:t397's and kk:t400's points before; the whole-text refusal now comes first.
///
/// So is the cycle under a premise not decided false (`requires true = true`, which holds
/// everywhere), and one through another function at the same arguments, `f(X) = s(g(X))`,
/// `g(X) = f(X)`, `g` with no value of its own: the composed equations state `f(X) = s(f(X))`.
/// So are, since TARGETCYC-4a, cycles at other arguments no measure decides to end,
/// `f(X) = s(f(s(X)))` and, through `g`, `f(X) = s(g(X))`, `g(X) = f(s(X))`: `f(x)`,
/// `f(s(x))`, ... would be terms each a proper subterm of the one before, without end (a known
/// soundness gap from TARGETCYC-2b, where they answered `{z}`).
///
/// It does not fire, and the run's `{z}` stands, where:
/// - `f` has at most one value (`function{}()` alone, no one-value sentence): `f(X) = \bottom`
///   satisfies the cycle;
/// - the premise is decided false (`requires false = true`, two domain values of `BOOL.Bool`
///   two by kk:t405-hook-attribute (D)): the equation states nothing;
/// - the arguments decrease structurally, `f(s(X)) = s(f(X))`, directly or through `g`
///   (`f(s(X)) = s(g(X))`, `g(X) = f(X)`): the descent ends.
#[test]
fn an_equation_cycle_through_constructors_beside_a_value_refuses() {
    let functional = "function{}(), functional{}()";
    let unconditional = r"\top{R} ()";
    let cycle = target_equation("Lblf", unconditional, r"Lbls{}(Lblf{}(X:SortS{}))");
    let target = target_cycle_inputs(functional, true, "", std::slice::from_ref(&cycle));
    refuses_inputs(
        "target",
        &target,
        UndecidedForm::EquationValueCycle,
        tickets::EQ_VALUE_CYCLE,
    );
    assert!(tickets::ALL.contains(&tickets::EQ_VALUE_CYCLE));
    let found = found_of_form(&target, UndecidedForm::EquationValueCycle);
    assert!(
        found.len() == 1
            && found[0].contains("(Lblf -> Lblf)")
            && found[0].contains("Lblf has a value at every argument (functional{}())"),
        "{found:?}"
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(&target, mode).answer {
            DirectAnswer::Unsupported { cause, .. } => {
                assert!(
                    cause.contains("(equation-value-cycle)"),
                    "{mode:?}: {cause}"
                );
            }
            other => panic!("{mode:?}: {other:?}"),
        }
    }
    let true_true = r#"\equals{SortBool{}, R} (\dv{SortBool{}}("true"), \dv{SortBool{}}("true"))"#;
    let scc = target_cycle_inputs(
        functional,
        true,
        r"symbol Lblg{}(SortS{}) : SortS{} [function{}()]",
        &[
            target_equation("Lblf", unconditional, r"Lbls{}(Lblg{}(X:SortS{}))"),
            target_equation("Lblg", unconditional, r"Lblf{}(X:SortS{})"),
        ],
    );
    for (name, inputs) in [
        (
            "premise not decided",
            target_cycle_inputs(
                functional,
                true,
                "",
                &[target_equation(
                    "Lblf",
                    true_true,
                    r"Lbls{}(Lblf{}(X:SortS{}))",
                )],
            ),
        ),
        ("f = s(g), g = f", scc.clone()),
        (
            "varied arguments f(X) = s(f(s(X)))",
            target_cycle_inputs(
                functional,
                true,
                "",
                &[target_equation(
                    "Lblf",
                    unconditional,
                    r"Lbls{}(Lblf{}(Lbls{}(X:SortS{})))",
                )],
            ),
        ),
        (
            "varied arguments f = s(g), g(X) = f(s(X))",
            target_cycle_inputs(
                functional,
                true,
                r"symbol Lblg{}(SortS{}) : SortS{} [function{}()]",
                &[
                    target_equation("Lblf", unconditional, r"Lbls{}(Lblg{}(X:SortS{}))"),
                    target_equation("Lblg", unconditional, r"Lblf{}(Lbls{}(X:SortS{}))"),
                ],
            ),
        ),
    ] {
        refuses_inputs(
            name,
            &inputs,
            UndecidedForm::EquationValueCycle,
            tickets::EQ_VALUE_CYCLE,
        );
    }
    let found = found_of_form(&scc, UndecidedForm::EquationValueCycle);
    assert!(
        found.len() == 2
            && found
                .iter()
                .any(|found| found.contains("(Lblf -> Lblg -> Lblf)"))
            && found
                .iter()
                .any(|found| found.contains("(Lblg -> Lblf -> Lblg)")),
        "{found:?}"
    );
    let false_true =
        r#"\equals{SortBool{}, R} (\dv{SortBool{}}("false"), \dv{SortBool{}}("true"))"#;
    for (name, inputs) in [
        (
            "at most one value",
            target_cycle_inputs("function{}()", false, "", std::slice::from_ref(&cycle)),
        ),
        (
            "premise decided false",
            target_cycle_inputs(
                functional,
                true,
                "",
                &[target_equation(
                    "Lblf",
                    false_true,
                    r"Lbls{}(Lblf{}(X:SortS{}))",
                )],
            ),
        ),
        (
            "structural decrease f(s(X)) = s(f(X))",
            target_cycle_inputs(
                functional,
                true,
                "",
                &[target_equation_at(
                    "Lblf",
                    r"Lbls{}(X:SortS{})",
                    unconditional,
                    r"Lbls{}(Lblf{}(X:SortS{}))",
                )],
            ),
        ),
        (
            "structural decrease through g, f(s(X)) = s(g(X)), g(X) = f(X)",
            target_cycle_inputs(
                functional,
                true,
                r"symbol Lblg{}(SortS{}) : SortS{} [function{}()]",
                &[
                    target_equation_at(
                        "Lblf",
                        r"Lbls{}(X:SortS{})",
                        unconditional,
                        r"Lbls{}(Lblg{}(X:SortS{}))",
                    ),
                    target_equation("Lblg", unconditional, r"Lblf{}(X:SortS{})"),
                ],
            ),
        ),
    ] {
        assert!(
            found_of_form(&inputs, UndecidedForm::EquationValueCycle).is_empty(),
            "{name}"
        );
        match record(&inputs, ReadingModeArg::Default).answer {
            DirectAnswer::Finals(finals) => {
                assert!(format!("{finals:?}").contains("Lblz"), "{name}: {finals:?}");
            }
            other => panic!("{name}: {other:?}"),
        }
    }
}

/// An equation axiom of `head : S, second -> S` in kompile's form, `head(X0, X1)` with
/// `\in(X0, left0)` and `\in(X1, left1)`, the premise's first conjunct `requires`, the right side
/// `value` and the attributes `attributes`.
fn target_equation2(
    head: &str,
    second: &str,
    [left0, left1]: [&str; 2],
    requires: &str,
    value: &str,
    attributes: &str,
) -> String {
    format!(
        r"axiom{{R}} \implies{{R}} (\and{{R}} ({requires}, \and{{R}} (\in{{SortS{{}}, R}} (X0:SortS{{}}, {left0}), \and{{R}} (\in{{{second}, R}} (X1:{second}, {left1}), \top{{R}} ()))), \equals{{SortS{{}}, R}} ({head}{{}}(X0:SortS{{}}, X1:{second}), \and{{SortS{{}}}} ({value}, \top{{SortS{{}}}} ()))) [{attributes}]"
    )
}

/// TARGETCYC-4a (k-rust-a8's rule of 2026-12-05, measures 1 and 4, KCore's principle): a cycle
/// at other arguments is refused unless a well-founded measure decides its chains end. `k` and
/// `b` are functional (their one-value sentences written), so a cycle that does not end leaves
/// no model under kk:t710-ctor-terms-finite's default `generated`.
///
/// Answers (the run's `{z}` stands):
/// - a fixed position decreasing structurally while another grows,
///   `k(s(X), Y) = s(k(X, s(Y)))` (measure 1, position 0; `s` apart and injective);
/// - a premise-contradicting edge, `b(X, B) = s(b(s(X), false))` under `requires B = true`: at
///   the call, `false = true` is two domain values two by kk:t405-hook-attribute (D), so no
///   equation of `b` applies there (measure 4); no position decreases;
/// - that edge's owise sibling alone, `b(s(X), B) = s(b(X, true))` [owise], position 0 decreasing.
///
/// Refuses (`equation-value-cycle`, both modes):
/// - alternating positions, `k(s(X), Y) = s(k(X, s(Y)))` beside `k(z, s(Y)) = s(k(s(z), Y))`:
///   `k(s(z), w)`, `k(z, s(w))`, `k(s(z), w)`, ... has no end, and no fixed position decreases on
///   both;
/// - the premise-contradicting edge beside its owise sibling: the owise premise holds exactly
///   where `B = true` fails (kk:t12-eq-priority-owise), so `b(s(x), false)` goes on to
///   `b(x, true)` and back without end; the edge stays and position 0 grows on it.
#[test]
fn a_cycle_at_other_arguments_refuses_unless_a_measure_decides_it_ends() {
    let unconditional = r"\top{R} ()";
    let symbols = r"symbol Lblk{}(SortS{}, SortS{}) : SortS{} [function{}(), functional{}()]
  symbol Lblb{}(SortS{}, SortBool{}) : SortS{} [function{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblk{}(K0:SortS{}, K1:SortS{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblb{}(K0:SortS{}, K1:SortBool{}))) [functional{}()]";
    let inputs = |equations: &[String]| {
        target_cycle_inputs("function{}(), functional{}()", true, symbols, equations)
    };
    let descent = target_equation2(
        "Lblk",
        "SortS{}",
        [r"Lbls{}(X:SortS{})", "Y:SortS{}"],
        unconditional,
        r"Lbls{}(Lblk{}(X:SortS{}, Lbls{}(Y:SortS{})))",
        "",
    );
    let back = target_equation2(
        "Lblk",
        "SortS{}",
        [r"Lblz{}()", r"Lbls{}(Y:SortS{})"],
        unconditional,
        r"Lbls{}(Lblk{}(Lbls{}(Lblz{}()), Y:SortS{}))",
        "",
    );
    let b_true = r#"\equals{SortBool{}, R} (B:SortBool{}, \dv{SortBool{}}("true"))"#;
    let flips = target_equation2(
        "Lblb",
        "SortBool{}",
        ["X:SortS{}", "B:SortBool{}"],
        b_true,
        r#"Lbls{}(Lblb{}(Lbls{}(X:SortS{}), \dv{SortBool{}}("false")))"#,
        "",
    );
    let owise = target_equation2(
        "Lblb",
        "SortBool{}",
        [r"Lbls{}(X:SortS{})", "B:SortBool{}"],
        &format!(r"\not{{R}} ({b_true})"),
        r#"Lbls{}(Lblb{}(X:SortS{}, \dv{SortBool{}}("true")))"#,
        "owise{}()",
    );
    for (name, inputs) in [
        (
            "k(s(X), Y) = s(k(X, s(Y)))",
            inputs(std::slice::from_ref(&descent)),
        ),
        (
            "b(X, B) = s(b(s(X), false)) requires B = true",
            inputs(std::slice::from_ref(&flips)),
        ),
        (
            "b(s(X), B) = s(b(X, true)) [owise] alone",
            inputs(std::slice::from_ref(&owise)),
        ),
    ] {
        assert!(
            found_of_form(&inputs, UndecidedForm::EquationValueCycle).is_empty(),
            "{name}"
        );
        match record(&inputs, ReadingModeArg::Default).answer {
            DirectAnswer::Finals(finals) => {
                assert!(format!("{finals:?}").contains("Lblz"), "{name}: {finals:?}");
            }
            other => panic!("{name}: {other:?}"),
        }
    }
    for (name, inputs, chain) in [
        (
            "alternating positions",
            inputs(&[descent.clone(), back]),
            "(Lblk -> Lblk)",
        ),
        (
            "the premise-contradicting edge beside its owise sibling",
            inputs(&[flips, owise]),
            "(Lblb -> Lblb)",
        ),
    ] {
        refuses_inputs(
            name,
            &inputs,
            UndecidedForm::EquationValueCycle,
            tickets::EQ_VALUE_CYCLE,
        );
        let found = found_of_form(&inputs, UndecidedForm::EquationValueCycle);
        assert!(
            !found.is_empty()
                && found.iter().all(|found| found.contains(chain)
                    && found.contains("at other arguments")
                    && found.contains("functional{}()")),
            "{name}: {found:?}"
        );
    }
}

/// TARGETCYC-3 (k-rust-a8's ruling of 2026-12-05): `f(X) = h(f(X))` with `h(Y) = s(Y)`, `f`
/// functional, is `f(X) = s(f(X))`: every value of `h(a)` is `s(a)`, so `f(x)`'s value would be
/// a term its own proper subterm, no model under kk:t710-ctor-terms-finite's default
/// `generated`. The context now goes through `h`'s argument, which every equation of `h`
/// unfolds unconditionally to a non-empty constructor context; refused in both modes, also
/// through `h` twice (`f(X) = h(h(f(X)))`). Before, the context stopped at `h` and the run
/// answered `{z}`: a wrong value.
///
/// Since TARGETCYC-4c (k-rust-a8's ruling (a) of 2026-12-05: only a bare call is shallow) it is
/// refused too where `h` is
/// - opaque (declared `function{}()`, no equation axiom): `f(x) = h(f(x))` has a model only
///   where `h` has a fixed point, which is not decided;
/// - conditional on a premise not decided true (`requires p(X) = true`, `p` opaque): where it
///   fails, `h`'s value is not stated, and a fixed point is again not decided;
/// - partial, `h(s(X)) = s(s(X))`: likewise.
///
/// Before TARGETCYC-4c these three answered the run's `{z}`, the context stopping at `h`.
#[test]
fn an_equation_cycle_through_an_unfolding_function_refuses() {
    let functional = "function{}(), functional{}()";
    let unconditional = r"\top{R} ()";
    let h = r"symbol Lblh{}(SortS{}) : SortS{} [function{}()]";
    let through_h = target_equation("Lblf", unconditional, r"Lblh{}(Lblf{}(X:SortS{}))");
    let h_unfolds = target_equation("Lblh", unconditional, r"Lbls{}(X:SortS{})");
    let target = target_cycle_inputs(functional, true, h, &[through_h.clone(), h_unfolds.clone()]);
    refuses_inputs(
        "f = h(f), h = s",
        &target,
        UndecidedForm::EquationValueCycle,
        tickets::EQ_VALUE_CYCLE,
    );
    let found = found_of_form(&target, UndecidedForm::EquationValueCycle);
    assert!(
        found.len() == 1
            && found[0].contains("(Lblf -> Lblf)")
            && found[0].contains("Lblf has a value at every argument (functional{}())"),
        "{found:?}"
    );
    refuses_inputs(
        "f = h(h(f)), h = s",
        &target_cycle_inputs(
            functional,
            true,
            h,
            &[
                target_equation("Lblf", unconditional, r"Lblh{}(Lblh{}(Lblf{}(X:SortS{})))"),
                h_unfolds.clone(),
            ],
        ),
        UndecidedForm::EquationValueCycle,
        tickets::EQ_VALUE_CYCLE,
    );
    let p_true = r#"\equals{SortBool{}, R} (Lblp{}(X:SortS{}), \dv{SortBool{}}("true"))"#;
    for (name, inputs) in [
        (
            "opaque h",
            target_cycle_inputs(functional, true, h, std::slice::from_ref(&through_h)),
        ),
        (
            "h conditional on p(X) = true, p opaque",
            target_cycle_inputs(
                functional,
                true,
                &format!("{h}\n  symbol Lblp{{}}(SortS{{}}) : SortBool{{}} [function{{}}()]"),
                &[
                    through_h.clone(),
                    target_equation("Lblh", p_true, r"Lbls{}(X:SortS{})"),
                ],
            ),
        ),
        (
            "partial h(s(X)) = s(s(X))",
            target_cycle_inputs(
                functional,
                true,
                h,
                &[
                    through_h.clone(),
                    target_equation_at(
                        "Lblh",
                        r"Lbls{}(X:SortS{})",
                        unconditional,
                        r"Lbls{}(Lbls{}(X:SortS{}))",
                    ),
                ],
            ),
        ),
    ] {
        refuses_inputs(
            name,
            &inputs,
            UndecidedForm::EquationValueCycle,
            tickets::EQ_VALUE_CYCLE,
        );
        let found = found_of_form(&inputs, UndecidedForm::EquationValueCycle);
        assert!(
            found.iter().any(|found| found.contains("(Lblf -> Lblf)")),
            "{name}: {found:?}"
        );
    }
}

/// TARGETCYC-4c (k-rust-a8's rulings (a) and (c) of 2026-12-05): the cycle search follows a call
/// through any context, and through middle functions whose equations take pattern arguments;
/// only a bare call (the right side the call itself, under `\and` operands alone) is shallow.
/// `f` is functional (its one-value sentence written) beside each.
///
/// Refuses (`equation-value-cycle`, both modes):
/// - `fi(X) = fi(X) +Int 1`, `fi : Int -> Int` functional: deep through a hook, at the same
///   arguments; no integer is its own successor. Before, the context stopped at `+Int` and the
///   cycle was not found.
/// - `f(X) = g(f(X))`, `g` an opaque function: deep through a function, a model only where `g`
///   has a fixed point, not decided.
/// - `f(X) = s(g(X))`, `g(s(Y)) = f(s(s(Y)))`: through a middle function with a pattern argument
///   (before, not followed); `f(x)`, `f(s(s(y)))`, ... grows without end where `x` is `s(y)`.
///
/// Answers (the run's `{z}` stands):
/// - the bare-call cycle `f(z) = f(go)`, `f(go) = f(z)`: no context, not this form;
/// - `f(s(X)) = g(f(X))`, `g` opaque: deep through a function, but position 0 decreases on the
///   one closing (measure 1), so the chains end and each value is fixed by the one below;
/// - `f(s(X)) = s(g(s(X)))`, `g(s(Y)) = f(Y)`: through the pattern-headed middle, `Y` tracked as
///   a proper subterm of `f`'s argument, so position 0 decreases (measure 1).
#[test]
fn the_cycle_search_follows_every_context_and_pattern_arguments() {
    let functional = "function{}(), functional{}()";
    let unconditional = r"\top{R} ()";
    let g = r"symbol Lblg{}(SortS{}) : SortS{} [function{}()]";
    let hook = r#"hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  symbol Lblfi{}(SortInt{}) : SortInt{} [function{}(), functional{}()]
  hooked-symbol Lbladd{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
  axiom{R} \exists{R} (Val:SortInt{}, \equals{SortInt{}, R} (Val:SortInt{}, Lblfi{}(K0:SortInt{}))) [functional{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortInt{}, R} (X0:SortInt{}, X:SortInt{}), \top{R} ())), \equals{SortInt{}, R} (Lblfi{}(X0:SortInt{}), \and{SortInt{}} (Lbladd{}(Lblfi{}(X:SortInt{}), \dv{SortInt{}}("1")), \top{SortInt{}} ()))) []"#;
    for (name, inputs, chain) in [
        (
            "fi(X) = fi(X) +Int 1",
            target_cycle_inputs(functional, true, hook, &[]),
            "(Lblfi -> Lblfi)",
        ),
        (
            "f(X) = g(f(X)), g opaque",
            target_cycle_inputs(
                functional,
                true,
                g,
                &[target_equation(
                    "Lblf",
                    unconditional,
                    r"Lblg{}(Lblf{}(X:SortS{}))",
                )],
            ),
            "(Lblf -> Lblf)",
        ),
        (
            "f(X) = s(g(X)), g(s(Y)) = f(s(s(Y)))",
            target_cycle_inputs(
                functional,
                true,
                g,
                &[
                    target_equation("Lblf", unconditional, r"Lbls{}(Lblg{}(X:SortS{}))"),
                    target_equation_at(
                        "Lblg",
                        r"Lbls{}(Y:SortS{})",
                        unconditional,
                        r"Lblf{}(Lbls{}(Lbls{}(Y:SortS{})))",
                    ),
                ],
            ),
            "(Lblf -> Lblg -> Lblf)",
        ),
    ] {
        refuses_inputs(
            name,
            &inputs,
            UndecidedForm::EquationValueCycle,
            tickets::EQ_VALUE_CYCLE,
        );
        let found = found_of_form(&inputs, UndecidedForm::EquationValueCycle);
        assert!(
            found
                .iter()
                .any(|found| found.contains(chain) && found.contains("functional{}()")),
            "{name}: {found:?}"
        );
    }
    for (name, inputs) in [
        (
            "bare calls f(z) = f(go), f(go) = f(z)",
            target_cycle_inputs(
                functional,
                true,
                "",
                &[
                    target_equation_at("Lblf", r"Lblz{}()", unconditional, r"Lblf{}(Lblgo{}())"),
                    target_equation_at("Lblf", r"Lblgo{}()", unconditional, r"Lblf{}(Lblz{}())"),
                ],
            ),
        ),
        (
            "f(s(X)) = g(f(X)), g opaque",
            target_cycle_inputs(
                functional,
                true,
                g,
                &[target_equation_at(
                    "Lblf",
                    r"Lbls{}(X:SortS{})",
                    unconditional,
                    r"Lblg{}(Lblf{}(X:SortS{}))",
                )],
            ),
        ),
        (
            "f(s(X)) = s(g(s(X))), g(s(Y)) = f(Y)",
            target_cycle_inputs(
                functional,
                true,
                g,
                &[
                    target_equation_at(
                        "Lblf",
                        r"Lbls{}(X:SortS{})",
                        unconditional,
                        r"Lbls{}(Lblg{}(Lbls{}(X:SortS{})))",
                    ),
                    target_equation_at(
                        "Lblg",
                        r"Lbls{}(Y:SortS{})",
                        unconditional,
                        r"Lblf{}(Y:SortS{})",
                    ),
                ],
            ),
        ),
    ] {
        assert!(
            found_of_form(&inputs, UndecidedForm::EquationValueCycle).is_empty(),
            "{name}"
        );
        match record(&inputs, ReadingModeArg::Default).answer {
            DirectAnswer::Finals(finals) => {
                assert!(format!("{finals:?}").contains("Lblz"), "{name}: {finals:?}");
            }
            other => panic!("{name}: {other:?}"),
        }
    }
}

/// TARGETCYC-4d (k-rust-a8's ruling (2) of 2026-12-05): a deep cycle of a hooked symbol's
/// written equations is no exempt sentence. With no registry row ruling the points where it may
/// fail to descend, it is found naming the hook, an unruled hooked-equation cycle, and the text
/// is refused in both modes. The refusal names the hook form's ticket, which comes first in form
/// order: neither equation is shown to agree with a written meaning of its hook (none at
/// `INT.abs`; none buildable at `ci`'s signature). The cycle sentence is found beside it, in its
/// own form `hooked-equation-cycle-unruled`, whose ticket (`KK-KRUST-L3-HOOK-CYCLE-UNRULED`, lane
/// HOOKCYC) names the refusal where no hook form comes first:
/// - `hi(X) = hi(X) +Int 1`, `hi` total and hooked `INT.abs`, which no ruling names;
/// - `ci(X, Y) = 1 +Int ci(X +Int 1, Y)`, `ci` total and hooked `STRING.countAllOccurrences`:
///   that hook's ruling reads the prelude's equation by its shape (the rest of the haystack
///   after the first occurrence), so a cycle of another shape at the same hook is unruled; the
///   ruling is per equation, not per hook.
///
/// The prelude's own `countAllOccurrences` cycle loads and is read by count-empty-needle
/// (`direct_answer::a_run_at_the_empty_needle_reads_count_empty_needle`).
#[test]
fn an_unruled_hooked_equation_cycle_is_found_naming_the_hook() {
    let functional = "function{}(), functional{}()";
    let add = r#"hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-symbol Lbladd{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]"#;
    let hi = format!(
        r#"{add}
  hooked-symbol Lblhi{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}(), hook{{}}("INT.abs")]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortInt{{}}, R}} (X0:SortInt{{}}, X:SortInt{{}}), \top{{R}} ())), \equals{{SortInt{{}}, R}} (Lblhi{{}}(X0:SortInt{{}}), \and{{SortInt{{}}}} (Lbladd{{}}(Lblhi{{}}(X:SortInt{{}}), \dv{{SortInt{{}}}}("1")), \top{{SortInt{{}}}} ()))) []"#
    );
    let ci = format!(
        r#"{add}
  hooked-symbol Lblci{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}(), hook{{}}("STRING.countAllOccurrences")]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortInt{{}}, R}} (X0:SortInt{{}}, X:SortInt{{}}), \and{{R}} (\in{{SortInt{{}}, R}} (Y0:SortInt{{}}, Y:SortInt{{}}), \top{{R}} ()))), \equals{{SortInt{{}}, R}} (Lblci{{}}(X0:SortInt{{}}, Y0:SortInt{{}}), \and{{SortInt{{}}}} (Lbladd{{}}(\dv{{SortInt{{}}}}("1"), Lblci{{}}(Lbladd{{}}(X:SortInt{{}}, \dv{{SortInt{{}}}}("1")), Y:SortInt{{}})), \top{{SortInt{{}}}} ()))) []"#
    );
    for (name, symbols, hook, chain) in [
        (
            "hi(X) = hi(X) +Int 1",
            hi,
            "hooked INT.abs",
            "(Lblhi -> Lblhi)",
        ),
        (
            "ci(X, Y) = 1 +Int ci(X +Int 1, Y)",
            ci,
            "hooked STRING.countAllOccurrences",
            "(Lblci -> Lblci)",
        ),
    ] {
        let inputs = target_cycle_inputs(functional, true, &symbols, &[]);
        let found = found_of_form(&inputs, UndecidedForm::HookedEquationCycleUnruled);
        assert!(
            found.iter().any(|found| found.contains(hook)
                && found.contains(chain)
                && found.contains("an unruled hooked-equation cycle")),
            "{name}: {found:?}"
        );
        // Found in its own form only, never also as a cycle of an unhooked symbol.
        assert!(
            found_of_form(&inputs, UndecidedForm::EquationValueCycle).is_empty(),
            "{name}"
        );
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            match record(&inputs, mode).answer {
                DirectAnswer::Unsupported { ticket, cause } => {
                    assert_eq!(
                        ticket,
                        tickets::HOOK_SENTENCE,
                        "{name} in {mode:?}: {cause}"
                    );
                }
                other => panic!("{name} in {mode:?}: {other:?}"),
            }
        }
    }
    // Where no hook form comes first, the refusal names the form's own ticket, by which the
    // instances reach KCore (lane HOOKCYC, k-rust-a8's ruling of 2026-12-05).
    assert_eq!(
        UndecidedForm::HookedEquationCycleUnruled.ticket(),
        tickets::HOOK_CYCLE_UNRULED
    );
    assert!(UndecidedForm::HookedEquationCycleUnruled.refuses());
    assert!(UndecidedForm::HookNeverPaired < UndecidedForm::HookedEquationCycleUnruled);
    assert!(tickets::ALL.contains(&tickets::HOOK_CYCLE_UNRULED));
}

/// The kompiled texts of k2lean's fixtures hold no `equation-value-cycle` sentence at the same
/// arguments: no function equation there closes a chain on its own application.
///
/// Since TARGETCYC-4c (every context but a bare call deep, k-rust-a8's ruling (a)) the
/// recursions there through a hook context (`_orBool_`, `_+Int_`, `_*Int_`) are found at other
/// arguments (29 sentences in 14 fixtures at 4c's commit): over hooked lists and maps, an
/// overload member's list (`len`), and a chain of ground constants (`fee(C) = fee(B) *Int 2`).
/// Those read have models; none is at the same arguments. The prelude's hooked
/// `countAllOccurrences`, found at 4c, is read by count-empty-needle since TARGETCYC-4d
/// (`k_rust_backend::registry_rows::HOOKED_CYCLE_RULINGS`), and not found; no other cycle of a
/// hooked symbol's equations is there (no `hooked-equation-cycle-unruled` sentence).
#[test]
fn kompiled_fixtures_hold_no_literal_value_cycle_sentence() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../k2lean/tests/fixtures");
    let (scanned, hits) = forms_hits(
        &[root],
        &[
            UndecidedForm::EquationValueCycle,
            UndecidedForm::HookedEquationCycleUnruled,
        ],
    );
    assert!(scanned > 0);
    assert!(
        hits.iter()
            .all(|(form, hit)| *form == UndecidedForm::EquationValueCycle
                && hit.contains("at other arguments")
                && !hit.contains("countAllOccurrences")),
        "{hits:#?}"
    );
}

/// WAPART: a text with T's no-junk sentence over the one generator c : B -> T, B's no-junk
/// sentence over tt and ff (written apart), a symbol beside c at T with its written one-value
/// sentence, and the run go => d, beside the sentences `apart` writes.
fn wapart_text(symbol: &str, apart: &[&str]) -> (String, String, String) {
    let module = "WAPART";
    let head = format!(
        r#"[]
module {module}
  sort SortB{{}} []
  sort SortT{{}} []
  sort SortS{{}} []
  symbol Lbltt{{}}() : SortB{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblff{{}}() : SortB{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblc{{}}(SortB{{}}) : SortT{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblgo{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbld{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
"#
    );
    let declarations = match symbol {
        "n" => concat!(
            "  symbol Lbln{}() : SortT{} []\n",
            r"  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lbln{}())) []",
            "\n",
        ),
        "g" => concat!(
            "  symbol Lblg{}(SortB{}) : SortT{} []\n",
            r"  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lblg{}(K0:SortB{}))) []",
            "\n",
        ),
        other => panic!("{other}"),
    };
    let tail = concat!(
        r"  axiom{R} \exists{R} (Val:SortB{}, \equals{SortB{}, R} (Val:SortB{}, Lbltt{}())) []",
        "\n",
        r"  axiom{R} \exists{R} (Val:SortB{}, \equals{SortB{}, R} (Val:SortB{}, Lblff{}())) []",
        "\n",
        r"  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lblc{}(K0:SortB{}))) []",
        "\n",
        r"  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) []",
        "\n",
        r"  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbld{}())) []",
        "\n",
        r"  axiom{} \not{SortB{}} (\and{SortB{}} (Lbltt{}(), Lblff{}())) [constructor{}()]",
        "\n",
        r"  axiom{} \not{SortS{}} (\and{SortS{}} (Lblgo{}(), Lbld{}())) [constructor{}()]",
        "\n",
        r"  axiom{} \or{SortB{}} (Lbltt{}(), Lblff{}(), \bottom{SortB{}}()) [constructor{}()]",
        "\n",
        r"  axiom{} \or{SortT{}} (\exists{SortT{}} (X0:SortB{}, Lblc{}(X0:SortB{})), \bottom{SortT{}}()) [constructor{}()]",
        "\n",
        r"  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lbld{}()) []",
        "\n",
        "endmodule []\n",
    );
    let mut definition = [head.as_str(), declarations].concat();
    for sentence in apart {
        definition.push_str("  ");
        definition.push_str(sentence);
        definition.push('\n');
    }
    definition.push_str(tail);
    (definition, "Lblgo{}()".to_owned(), module.to_owned())
}

/// WAPART (a8's ruling of 2026-12-05): `\not(\and(f(..), g(..)))` states f and g apart at every
/// argument only where each application's arguments are pairwise distinct element variables,
/// none shared across the two sides, and the `\not` is the whole axiom.
///
/// - Linear: `\not(\and(n(), c(X)))` parts n's element from every c-term; with T's no-junk
///   sentence (T is c's image) and n's written one-value sentence the text has no model
///   (kk:t836-written-facts-no-denotation), in both modes.
/// - Ground: `\not(\and(n(), c(tt())))` parts n from c(tt) only; the text has a model
///   (n = c(ff)). Never a no model.
/// - Ground at both of B's elements: the two parts n from c(tt) and from c(ff), and so, by B's
///   no-junk sentence, from every c-term: no model, which krust does not decide from sentences it
///   does not read as apart everywhere. Never the run's finals.
/// - Shared: `\not(\and(g(X), c(X)))` parts g from c only on the diagonal; the text has a model
///   (g(tt) = c(ff), g(ff) = c(tt)). Never a no model.
///
/// None of the three non-linear texts is read as apart (`nojunk-apart`); each meets the symbol
/// and every generator in a written `\not\and`, which krust does not decide, so each refuses with
/// the no-junk count's ticket in both modes (`nojunk-apart-unread`). Each is pinned with the
/// sentences carrying `constructor{}()`, as kompile writes no-confusion, which the load leaves
/// to the whole-text reading; without it the load refuses each non-linear sentence itself
/// (`KK-KRUST-L3-AXIOM`), also pinned. Until WAPART the three were found as `nojunk-apart` and
/// refused the same way (the verdict already read only the linear shape): not a wrong no model
/// at 255a745aaf, a misnamed form.
#[test]
fn written_apartness_is_read_only_at_distinct_variables() {
    for attributes in ["", "constructor{}()"] {
        let linear = format!(
            r"axiom{{}} \not{{SortT{{}}}} (\and{{SortT{{}}}} (Lbln{{}}(), Lblc{{}}(X:SortB{{}}))) [{attributes}]"
        );
        answers_no_model(
            &format!("linear [{attributes}]"),
            &wapart_text("n", &[&linear]),
            UndecidedForm::NoJunkApart,
            &no_junk_no_model(),
        );
        let ground = |at: &str| {
            format!(
                r"axiom{{}} \not{{SortT{{}}}} (\and{{SortT{{}}}} (Lbln{{}}(), Lblc{{}}({at}))) [{attributes}]"
            )
        };
        let (tt, ff) = (ground("Lbltt{}()"), ground("Lblff{}()"));
        let shared = format!(
            r"axiom{{}} \not{{SortT{{}}}} (\and{{SortT{{}}}} (Lblg{{}}(X:SortB{{}}), Lblc{{}}(X:SortB{{}}))) [{attributes}]"
        );
        for (context, inputs) in [
            ("ground", wapart_text("n", &[&tt])),
            ("ground at both", wapart_text("n", &[&tt, &ff])),
            ("shared", wapart_text("g", &[&shared])),
        ] {
            let context = format!("{context} [{attributes}]");
            let parsed = parse_definition(&inputs.0).unwrap();
            let loaded = BackendDefinition::internalize(&parsed, &inputs.2);
            if attributes.is_empty() {
                assert!(loaded.is_err(), "{context}: the load reads the sentence");
            } else {
                let loaded = loaded.unwrap();
                let sentences = read_sentences(&parsed, &inputs.2, &loaded);
                assert!(
                    sentences.decided_false.is_empty(),
                    "{context}: {sentences:?}"
                );
                assert!(
                    sentences
                        .undecided
                        .iter()
                        .any(|found| found.form == UndecidedForm::NoJunkApartUnread)
                        && sentences
                            .undecided
                            .iter()
                            .all(|found| found.form != UndecidedForm::NoJunkApart),
                    "{context}: {sentences:?}"
                );
            }
            for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
                match record(&inputs, mode).answer {
                    DirectAnswer::Unsupported { ticket, cause } if attributes.is_empty() => {
                        assert_eq!(
                            ticket, "KK-KRUST-L3-AXIOM",
                            "{context} in {mode:?}: {cause}"
                        );
                    }
                    DirectAnswer::Unsupported { ticket, cause } => {
                        assert_eq!(
                            ticket,
                            tickets::NOJUNK_COUNT,
                            "{context} in {mode:?}: {cause}"
                        );
                        assert!(
                            cause.contains("(nojunk-apart-unread)"),
                            "{context} in {mode:?}: {cause}"
                        );
                    }
                    other => panic!("{context} in {mode:?}: {other:?}"),
                }
            }
        }
    }
}

/// WAPART: the form that alone keeps a wrong value out. c : B, Int -> T, T's no-junk sentence
/// over c (T unbounded: no no-junk bound confines it), B = {tt, ff} by its no-junk and
/// no-confusion sentences, n : T with its written one-value sentence, and
/// `\not(\and(n(), c(tt(), Y)))` beside `\not(\and(n(), c(ff(), Y)))`, each with a ground
/// argument. n's element is some c(b, i) by the no-junk sentence, with b tt's or ff's, and none by
/// the two: the text has no model (kk:t836-written-facts-no-denotation). Neither sentence states
/// n apart from c at every argument, so krust does not decide it and refuses in both modes
/// (`nojunk-apart-unread`); the run alone gives the final d, the wrong value read as not apart
/// (`nojunk-unlisted`, measured) would answer. The two sentences carry `constructor{}()` and no
/// reader takes them as apartness, so NJUNREAD's `constructor-axiom-unread` refuses each too;
/// no other refusing form is found.
#[test]
fn ground_apart_sentences_covering_a_generator_refuse_rather_than_answer() {
    let module = "WAPART-UNBOUNDED";
    let definition = format!(
        r#"[]
module {module}
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  sort SortB{{}} []
  sort SortT{{}} []
  sort SortS{{}} []
  symbol Lbltt{{}}() : SortB{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblff{{}}() : SortB{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblc{{}}(SortB{{}}, SortInt{{}}) : SortT{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbln{{}}() : SortT{{}} []
  symbol Lblgo{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbld{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortB{{}}, \equals{{SortB{{}}, R}} (Val:SortB{{}}, Lbltt{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortB{{}}, \equals{{SortB{{}}, R}} (Val:SortB{{}}, Lblff{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortT{{}}, \equals{{SortT{{}}, R}} (Val:SortT{{}}, Lblc{{}}(K0:SortB{{}}, K1:SortInt{{}}))) []
  axiom{{R}} \exists{{R}} (Val:SortT{{}}, \equals{{SortT{{}}, R}} (Val:SortT{{}}, Lbln{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblgo{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lbld{{}}())) []
  axiom{{}} \not{{SortB{{}}}} (\and{{SortB{{}}}} (Lbltt{{}}(), Lblff{{}}())) [constructor{{}}()]
  axiom{{}} \not{{SortS{{}}}} (\and{{SortS{{}}}} (Lblgo{{}}(), Lbld{{}}())) [constructor{{}}()]
  axiom{{}} \or{{SortB{{}}}} (Lbltt{{}}(), Lblff{{}}(), \bottom{{SortB{{}}}}()) [constructor{{}}()]
  axiom{{}} \or{{SortT{{}}}} (\exists{{SortT{{}}}} (X0:SortB{{}}, \exists{{SortT{{}}}} (X1:SortInt{{}}, Lblc{{}}(X0:SortB{{}}, X1:SortInt{{}}))), \bottom{{SortT{{}}}}()) [constructor{{}}()]
  axiom{{}} \not{{SortT{{}}}} (\and{{SortT{{}}}} (Lbln{{}}(), Lblc{{}}(Lbltt{{}}(), Y:SortInt{{}}))) [constructor{{}}()]
  axiom{{}} \not{{SortT{{}}}} (\and{{SortT{{}}}} (Lbln{{}}(), Lblc{{}}(Lblff{{}}(), Y:SortInt{{}}))) [constructor{{}}()]
  axiom{{}} \rewrites{{SortS{{}}}} (Lblgo{{}}(), Lbld{{}}()) []
endmodule []
"#
    );
    let inputs = (definition, "Lblgo{}()".to_owned(), module.to_owned());
    let parsed = parse_definition(&inputs.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inputs.2).unwrap();
    let sentences = read_sentences(&parsed, &inputs.2, &loaded);
    assert!(sentences.decided_false.is_empty(), "{sentences:?}");
    let refusing: Vec<UndecidedForm> = sentences
        .undecided
        .iter()
        .map(|found| found.form)
        .filter(|form| form.refuses())
        .collect();
    assert!(
        refusing.contains(&UndecidedForm::NoJunkApartUnread)
            && refusing.iter().all(|form| matches!(
                form,
                UndecidedForm::NoJunkApartUnread | UndecidedForm::ConstructorAxiomUnread
            )),
        "{sentences:?}"
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(&inputs, mode).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::NOJUNK_COUNT, "{mode:?}: {cause}");
                assert!(cause.contains("(nojunk-apart-unread)"), "{mode:?}: {cause}");
            }
            other => panic!("{mode:?}: {other:?}"),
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
        "without the refusal: {:?}",
        unrefused.answer
    );
}

/// NJCOV-2c's probe: sorts D, P and A, h a one-value symbol at D that is no generator, go one
/// value at P, a a constructor at P and g : D -> P a constructor, the declarations `declarations`
/// and the sentences `sentences` beside them, and the rule go => g(h()); started at go. The
/// rules written in `sentences` rewrite g at D's forms, so where they cover every generator of D
/// the run leaves g(h()) as written though the no junk makes h()'s element a covered one.
fn coverage_instance_text(
    module: &str,
    declarations: &str,
    sentences: &[&str],
) -> (String, String, String) {
    coverage_term_text(module, declarations, r"Lblg{}(Lblh{}())", sentences)
}

/// [`coverage_instance_text`] with the rule go => g(`held`) for go => g(h()) (NJCOV-2e): the
/// run holds `held` at g's argument.
fn coverage_term_text(
    module: &str,
    declarations: &str,
    held: &str,
    sentences: &[&str],
) -> (String, String, String) {
    let definition = format!(
        r"[]
module {module}
  sort SortD{{}} []
  sort SortP{{}} []
{declarations}
  symbol Lblh{{}}() : SortD{{}} []
  symbol Lblgo{{}}() : SortP{{}} []
  symbol Lbla{{}}() : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblg{{}}(SortD{{}}) : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblh{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblgo{{}}())) []
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), {held}) []
{}
endmodule []
",
        sentences.join("\n")
    );
    (definition, "Lblgo{}()".to_owned(), module.to_owned())
}

/// `inputs` refuse at a coverage of t396's default no junk
/// ([`UndecidedForm::NoJunkCoverageByConstructors`]): a default run refuses recording the
/// reading, and a strict run stops (at that reading's point, or an earlier one).
fn refuses_at_constructor_coverage(context: &str, inputs: &(String, String, String)) {
    assert!(
        found_forms(inputs).contains(&UndecidedForm::NoJunkCoverageByConstructors),
        "{context}: {:?}",
        found(&inputs.0, &inputs.2)
    );
    match record(inputs, ReadingModeArg::Default).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::NOJUNK_COVERAGE, "{context}: {cause}");
            assert!(
                cause.contains("nojunk-coverage-constructors"),
                "{context}: {cause}"
            );
        }
        other => panic!("{context}: {other:?}"),
    }
    match record(inputs, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{context} in Strict: {cause}");
        }
        other => panic!("{context} in Strict: {other:?}"),
    }
}

/// `inputs` find no coverage form, and a default run answers as the run does without the
/// whole-text refusal (here the run's own stop at the match of g(h()) it leaves undecided).
fn finds_no_coverage(context: &str, inputs: &(String, String, String)) {
    let forms = found_forms(inputs);
    assert!(
        !forms.iter().any(|form| form.name().contains("coverage")),
        "{context}: {forms:?}"
    );
    let (definition, start, module) = inputs;
    let refused = record(inputs, ReadingModeArg::Default).answer;
    let unrefused = direct_record_unrefused(
        definition,
        module,
        start,
        BUDGET,
        ReadingModeArg::Default,
        &[] as &[&str],
    )
    .unwrap()
    .answer;
    assert_eq!(summary(&refused), summary(&unrefused), "{context}");
}

/// A sort-parametric constructor gives one generator per instance (kk:t396-ctor-attribute-alone
/// (14); k-rust-a8's ruling of 2026-12-05, NJCOV-2c): c{S}(S) at D, beside z, is c{D} and c{P} over
/// the text's sorts. The rules g(z()), g(c{D}(X)) and g(c{P}(Y)) cover every one, so t396's default
/// no junk makes h()'s element one they rewrite, and an answer leaving g(h()) as written would be
/// wrong: refused at the coverage (no coverage was found before, the generator read at its sort
/// variable, which no rule writes). The cause: without the rule at c{P} the instance c{P} is
/// uncovered, so h()'s element may be one no rule rewrites: no coverage is found, and the run
/// answers as its own steps decide.
#[test]
fn a_sort_parametric_constructor_is_covered_per_instance() {
    const DECLARATIONS: &str = r"  symbol Lblz{}() : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{S}(S) : SortD{} [constructor{}()]";
    const AT_Z: &str = r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lblz{}()), Lbla{}()) []";
    const AT_C_D: &str =
        r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lblc{SortD{}}(X:SortD{})), Lbla{}()) []";
    const AT_C_P: &str =
        r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lblc{SortP{}}(Y:SortP{})), Lbla{}()) []";
    refuses_at_constructor_coverage(
        "every instance",
        &coverage_instance_text("PARAM-ALL", DECLARATIONS, &[AT_Z, AT_C_D, AT_C_P]),
    );
    finds_no_coverage(
        "c{P} uncovered",
        &coverage_instance_text("PARAM-SOME", DECLARATIONS, &[AT_Z, AT_C_D]),
    );
}

/// The injections into D along the written subsorts are generators whose forms are the elements
/// of the sort below (kk:t396-ctor-attribute-alone (14); k-rust-a8's ruling of 2026-12-05,
/// NJCOV-2c: inj{A, D} of each generator of A). A's elements are a1's and a2-terms' by t396's
/// default no junk (a2 recursive, so D is not finitely confined), and the rules g(d()),
/// g(inj{A, D}(a1())) and g(inj{A, D}(a2(X))) cover every element of D: refused at the coverage
/// (no coverage was found before, inj's argument read against D's generators). Without the rule at
/// a2 the injection's forms inj{A, D}(a2(..)) are uncovered, and no coverage is found.
#[test]
fn an_injection_is_covered_by_the_generators_of_the_sort_below() {
    const DECLARATIONS: &str = r"  sort SortA{} []
  symbol Lbld{}() : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbla1{}() : SortA{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbla2{}(SortA{}) : SortA{} [constructor{}(), functional{}(), injective{}()]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, inj{SortA{}, SortD{}} (From:SortA{}))) [subsort{SortA{}, SortD{}}()]";
    const AT_D: &str = r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lbld{}()), Lbla{}()) []";
    const AT_A1: &str =
        r"  axiom{} \rewrites{SortP{}} (Lblg{}(inj{SortA{}, SortD{}}(Lbla1{}())), Lbla{}()) []";
    const AT_A2: &str = r"  axiom{} \rewrites{SortP{}} (Lblg{}(inj{SortA{}, SortD{}}(Lbla2{}(X:SortA{}))), Lbla{}()) []";
    refuses_at_constructor_coverage(
        "every element of A",
        &coverage_instance_text("INJ-ALL", DECLARATIONS, &[AT_D, AT_A1, AT_A2]),
    );
    finds_no_coverage(
        "a2 uncovered",
        &coverage_instance_text("INJ-SOME", DECLARATIONS, &[AT_D, AT_A1]),
    );
}

/// Where the sort below is one whose generators krust does not count, the coverage is not decided
/// and refused (k-rust-a8's ruling of 2026-12-05, NJCOV-2c: never answered unchecked). The written
/// no junk of D lists d and inj{L{P}, D}; L{P} is an instance of the sort-parametric sort L, whose
/// generators krust does not count (t396's default no junk is given up at a sort with sort
/// parameters), so whether g(inj{L{P}, D}(nil{P}())) covers L{P}'s elements is not decided.
///
/// Moved (lane STRICTREST, k-rust-a8's ruling of 2026-12-05: the strict stop is keyed on what the
/// decision rests on). No sentence is written at L{P}: only t396's default no junk could make
/// nil{P}() its one element, the cover's one chance to hold; with no no junk there L{P} has
/// elements no rule writes and nothing is covered. So the question rests on t396's
/// constructor-attribute-meaning, and the coverage takes the form
/// [`UndecidedForm::NoJunkCoverageByConstructors`] (it was
/// [`UndecidedForm::NoJunkCoverageUndecided`], refused in Strict as reading-free: a strict answer
/// resting on an ungranted point): a default run still refuses, now recording
/// constructors-unless-equated, and a strict run stops at that point. The same where a function
/// the run leaves unevaluated is met at g's argument (the watch's sentence, found as the run
/// reaches g(k(e2()))). The cause: with the rule g(inj{L{P}, D}(X)) at every element of L{P} the
/// coverage is decided on the written no junk alone, refused at [`UndecidedForm::NoJunkCoverage`].
#[test]
fn a_coverage_through_a_sort_whose_generators_are_not_counted_rests_on_t396() {
    const DECLARATIONS: &str = r"  sort SortL{S} []
  symbol Lbld{}() : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblnil{S}() : SortL{S} [constructor{}()]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{} \or{SortD{}} (Lbld{}(), \exists{SortD{}} (X:SortL{SortP{}}, inj{SortL{SortP{}}, SortD{}}(X:SortL{SortP{}})), \bottom{SortD{}}()) [constructor{}()]";
    const AT_D: &str = r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lbld{}()), Lbla{}()) []";
    const AT_A1: &str = r"  axiom{} \rewrites{SortP{}} (Lblg{}(inj{SortL{SortP{}}, SortD{}}(Lblnil{SortP{}}())), Lbla{}()) []";
    const AT_A: &str = r"  axiom{} \rewrites{SortP{}} (Lblg{}(inj{SortL{SortP{}}, SortD{}}(X:SortL{SortP{}})), Lbla{}()) []";
    let inputs = coverage_instance_text("UNCOUNTED", DECLARATIONS, &[AT_D, AT_A1]);
    assert!(
        !found_forms(&inputs).contains(&UndecidedForm::NoJunkCoverageUndecided),
        "{:?}",
        found(&inputs.0, &inputs.2)
    );
    refuses_at_constructor_coverage("uncounted", &inputs);
    refuses_recording_and_stopping_at_t396("uncounted", &inputs);
    // A function k with the one equation k(e1()) = d(), met unevaluated at g's argument: no
    // symbol of the text is found before the run, the watch finds k where the run reaches it.
    let met = (
        format!(
            r"[]
module UNCOUNTED-MET
  sort SortD{{}} []
  sort SortP{{}} []
  sort SortE{{}} []
{DECLARATIONS}
  symbol Lble1{{}}() : SortE{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lble2{{}}() : SortE{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblk{{}}(SortE{{}}) : SortD{{}} [function{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortD{{}}, \equals{{SortD{{}}, R}} (Val:SortD{{}}, Lblk{{}}(K0:SortE{{}}))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortE{{}}, R}} (X0:SortE{{}}, Lble1{{}}()), \top{{R}} ())), \equals{{SortD{{}}, R}} (Lblk{{}}(X0:SortE{{}}), \and{{SortD{{}}}} (Lbld{{}}(), \top{{SortD{{}}}} ()))) []
  symbol Lblgo{{}}() : SortP{{}} []
  symbol Lbla{{}}() : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblg{{}}(SortD{{}}) : SortP{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblgo{{}}())) []
  axiom{{}} \rewrites{{SortP{{}}}} (Lblgo{{}}(), Lblg{{}}(Lblk{{}}(Lble2{{}}()))) []
{AT_D}
{AT_A1}
endmodule []
"
        ),
        "Lblgo{}()".to_owned(),
        "UNCOUNTED-MET".to_owned(),
    );
    assert!(
        !found_forms(&met)
            .iter()
            .any(|form| form.name().contains("coverage")),
        "{:?}",
        found(&met.0, &met.2)
    );
    refuses_recording_and_stopping_at_t396("uncounted, met", &met);
    let decided = coverage_instance_text("UNCOUNTED-VAR", DECLARATIONS, &[AT_D, AT_A]);
    let forms = found_forms(&decided);
    assert!(
        forms.contains(&UndecidedForm::NoJunkCoverage)
            && !forms.contains(&UndecidedForm::NoJunkCoverageUndecided)
            && !forms.contains(&UndecidedForm::NoJunkCoverageByConstructors),
        "{forms:?}"
    );
}

/// A default run of `inputs` refuses at a coverage of t396's default no junk, recording
/// constructors-unless-equated, and a strict run stops at constructor-attribute-meaning.
fn refuses_recording_and_stopping_at_t396(context: &str, inputs: &(String, String, String)) {
    let constructor_reading = k_rust::direct_answer::reading_id(
        "constructor-attribute-meaning",
        "constructors-unless-equated",
    )
    .unwrap();
    let default = record(inputs, ReadingModeArg::Default);
    match &default.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::NOJUNK_COVERAGE, "{context}: {cause}");
            assert!(
                cause.contains("nojunk-coverage-constructors"),
                "{context}: {cause}"
            );
        }
        other => panic!("{context}: {other:?}"),
    }
    assert!(
        default.readings.contains(&constructor_reading),
        "{context}: {:?}",
        default.readings
    );
    match record(inputs, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{context} in Strict: {cause}");
            assert!(
                cause.contains("constructor-attribute-meaning"),
                "{context} in Strict: {cause}"
            );
        }
        other => panic!("{context} in Strict: {other:?}"),
    }
}

/// A default run of `inputs` refuses at a no-junk coverage of the form named `form` (as the
/// cause prints it), naming `naming`.
fn default_refuses_at_coverage(
    context: &str,
    inputs: &(String, String, String),
    form: &str,
    naming: &str,
) {
    match record(inputs, ReadingModeArg::Default).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::NOJUNK_COVERAGE, "{context}: {cause}");
            assert!(
                cause.contains(&format!("({form})")) && cause.contains(naming),
                "{context}: {cause}"
            );
        }
        other => panic!("{context}: {other:?}"),
    }
}

/// Two `sortInjection{}()` symbols, inj and inj2, at A below D (NJCOV-2e, k-rust-a8's ruling 2 of
/// 2026-12-05): t396's default no junk at D lists d and both injections from A (a1 and a2-terms,
/// a2 recursive so that no sort is finitely confined), and the rules g(d()), g(inj{A, D}(a1()))
/// and g(inj{A, D}(a2(X))) write inj alone. Whether inj2{A, D}(a1())'s element is
/// inj{A, D}(a1())'s is unstated (kk:t841-several-sort-injections (3)), so a run holding
/// g(inj2{A, D}(a1())) has a rule that may apply in some model and not in another: the watch of
/// the terms finds it at t396's form (here the run's own match already stops there). The
/// contrast: g(inj{A, D}(a2(a1()))) and g(d()), terms a rule matches as written, are found by
/// nothing (the coverage was decided before by how many injections were covered, never by the
/// term).
#[test]
fn a_term_of_an_injection_beside_another_is_not_decided_covered() {
    const DECLARATIONS: &str = r"  sort SortA{} []
  symbol Lbld{}() : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbla1{}() : SortA{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbla2{}(SortA{}) : SortA{} [constructor{}(), functional{}(), injective{}()]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol inj2{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, inj{SortA{}, SortD{}} (From:SortA{}))) [subsort{SortA{}, SortD{}}()]";
    const RULES: [&str; 3] = [
        r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lbld{}()), Lbla{}()) []",
        r"  axiom{} \rewrites{SortP{}} (Lblg{}(inj{SortA{}, SortD{}}(Lbla1{}())), Lbla{}()) []",
        r"  axiom{} \rewrites{SortP{}} (Lblg{}(inj{SortA{}, SortD{}}(Lbla2{}(X:SortA{}))), Lbla{}()) []",
    ];
    let inj2 = coverage_term_text(
        "TWO-INJ-HELD2",
        DECLARATIONS,
        r"Lblg{}(inj2{SortA{}, SortD{}}(Lbla1{}()))",
        &RULES,
    );
    // The watch of the terms, read at a final holding each term: the run's own match here stops
    // at inj2 against inj (an indeterminate step), so the run never reaches the final itself.
    let parsed = parse_definition(&inj2.0).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, &inj2.2).unwrap();
    let met_at = |held: &str| {
        let state = parse_pattern(held).unwrap();
        read_sentences(&parsed, &inj2.2, &loaded)
            .coverage_met_in(&[&state])
            .undecided
            .into_iter()
            .filter(|found| found.form.name().contains("coverage"))
            .collect::<Vec<_>>()
    };
    let found = met_at(r"Lblg{}(inj2{SortA{}, SortD{}}(Lbla1{}()))");
    assert!(
        found.iter().any(|found| {
            found.form == UndecidedForm::NoJunkCoverageByConstructors
                && found.sentence.contains("beside inj2")
        }),
        "inj2 held: {found:?}"
    );
    let found = met_at(r"Lblg{}(inj{SortA{}, SortD{}}(Lbla2{}(Lbla1{}())))");
    assert!(found.is_empty(), "inj held: {found:?}");
    let found = met_at(r"Lblg{}(Lbld{}())");
    assert!(found.is_empty(), "d held: {found:?}");
}

/// A constructor argument of another sort is covered in its own carrier (NJCOV-2e, k-rust-a8's
/// ruling 3 of 2026-12-05): D's written no junk lists d and k(B), B's lists b1 and b2(B) (b2
/// recursive, so that no sort is finitely confined). The rules g(d()), g(k(b1())) and
/// g(k(b2(Y))) cover every element of D, b1 and b2 covering B's carrier at k's argument: the cover
/// is decided, found at the written form, and a run holding g(k(hb())), hb no generator of B, has
/// a rule that applies in every model, refused. The contrast: without the rule at b2 B's carrier
/// is not covered at k's argument, so no cover of D is found, and the run, whose own match of
/// hb() against b1() is undecided, answers as its own steps decide.
#[test]
fn a_constructor_argument_is_covered_in_its_own_carrier() {
    const DECLARATIONS: &str = r"  sort SortB{} []
  symbol Lbld{}() : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblk{}(SortB{}) : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblb1{}() : SortB{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblb2{}(SortB{}) : SortB{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblhb{}() : SortB{} []
  axiom{R} \exists{R} (Val:SortB{}, \equals{SortB{}, R} (Val:SortB{}, Lblhb{}())) []
  axiom{} \or{SortD{}} (Lbld{}(), \exists{SortD{}} (X:SortB{}, Lblk{}(X:SortB{})), \bottom{SortD{}}()) [constructor{}()]
  axiom{} \or{SortB{}} (Lblb1{}(), \exists{SortB{}} (X:SortB{}, Lblb2{}(X:SortB{})), \bottom{SortB{}}()) [constructor{}()]";
    const AT_D: &str = r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lbld{}()), Lbla{}()) []";
    const AT_B1: &str = r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lblk{}(Lblb1{}())), Lbla{}()) []";
    const AT_B2: &str =
        r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lblk{}(Lblb2{}(Y:SortB{}))), Lbla{}()) []";
    const HELD: &str = r"Lblg{}(Lblk{}(Lblhb{}()))";
    let covered = coverage_term_text("CARRIER-COVERED", DECLARATIONS, HELD, &[AT_D, AT_B1, AT_B2]);
    assert!(
        found_forms(&covered).contains(&UndecidedForm::NoJunkCoverage),
        "{:?}",
        found(&covered.0, &covered.2)
    );
    default_refuses_at_coverage(
        "carrier covered",
        &covered,
        "nojunk-coverage",
        "beside Lblh",
    );
    finds_no_coverage(
        "carrier not covered",
        &coverage_term_text("CARRIER-UNCOVERED", DECLARATIONS, HELD, &[AT_D, AT_B1]),
    );
}

/// A written no junk whose cover descends into a sort confined only by t396's default no junk
/// rests on that reading (NJCOV-2e, k-rust-a8's ruling 4 of 2026-12-05): D's written no junk lists
/// d and k(B), and B has no written one, its generators b1 and b2(B) by t396's default. The rules
/// g(d()), g(k(b1())) and g(k(b2(Y))) cover D through that reading, so the coverage is found at
/// t396's form: a default run refuses recording the reading, a strict one stops open (it refused
/// before, at the written form).
#[test]
fn a_written_cover_through_a_default_confinement_rests_on_t396() {
    const DECLARATIONS: &str = r"  sort SortB{} []
  symbol Lbld{}() : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblk{}(SortB{}) : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblb1{}() : SortB{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblb2{}(SortB{}) : SortB{} [constructor{}(), functional{}(), injective{}()]
  axiom{} \or{SortD{}} (Lbld{}(), \exists{SortD{}} (X:SortB{}, Lblk{}(X:SortB{})), \bottom{SortD{}}()) [constructor{}()]";
    const RULES: [&str; 3] = [
        r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lbld{}()), Lbla{}()) []",
        r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lblk{}(Lblb1{}())), Lbla{}()) []",
        r"  axiom{} \rewrites{SortP{}} (Lblg{}(Lblk{}(Lblb2{}(Y:SortB{}))), Lbla{}()) []",
    ];
    let inputs = coverage_instance_text("WRITTEN-OVER-DEFAULT", DECLARATIONS, &RULES);
    assert!(
        !found_forms(&inputs).contains(&UndecidedForm::NoJunkCoverage),
        "{:?}",
        found(&inputs.0, &inputs.2)
    );
    refuses_at_constructor_coverage("written over default", &inputs);
}

/// KLOPREF-3, KCore's correction to KLOPREF-2: kk:t405-hook-attribute (D) separates two domain
/// values only at a hooked sort. At `SortTok{}`, declared `hasDomainValues{}()` with no
/// `hook{}()`, `f(X, X) = a()` beside `f("x", "y") = b()` never both apply only under
/// kk:t440-hookless-token-dv's sentence (a) (`distinct-texts`, `distinct-elements`); under
/// `unconstrained` or `every-string-one-element` `"x"` and `"y"` may be one element, where the
/// two state `a()` and `b()`, which the text writes apart. So:
/// - a default run naming no reading answers, recording `distinct-elements`;
/// - a strict run naming none stops open at `hookless-token-literal` (not passed over);
/// - a run naming `distinct-texts` answers under it; one naming `unconstrained` or
///   `every-string-one-element` refuses (`KK-KRUST-L3-EQ-NON-LEFT-LINEAR`, or not taken where
///   krust has no path for that reading), in either mode;
/// - the whole-text answer of the other routes (`TextAnswer::in_mode`) reads it the same way.
///
/// Contrast: `1` and `2` at the hooked `SortInt{}` separate under every reading (t405 (D)), so
/// both modes answer and no t440 reading is recorded.
#[test]
fn hookless_non_left_linear_rests_on_t440() {
    use k_rust::backend::execution::TextAnswer;
    use k_rust::k_rust_backend::open_point::NamedReadings;
    const T440: &str = "kk:t440-hookless-token-dv";
    let start = r"Lblcheck{}(Lbla{}())";
    // A constructor `s : S -> S` keeps `SortS{}` infinite, so kk:t396-ctor-attribute-alone's
    // default no junk does not confine it finitely beside `f` (nojunk-default-bound), and the
    // run reaches the critical pair this test is about.
    let text = |sort: &str, first: &str, second: &str| {
        DV_NON_LEFT_LINEAR
            .replace("SORT", sort)
            .replace("FIRST", first)
            .replace("SECOND", second)
            .replace(
                "  symbol Lblyes{}()",
                "  symbol Lbls{}(SortS{}) : SortS{} [constructor{}(), functional{}()]\n  symbol Lblyes{}()",
            )
    };
    let answers = |record: &DirectRecord| {
        !matches!(
            record.answer,
            DirectAnswer::Unsupported { .. } | DirectAnswer::NoModel { .. }
        )
    };
    let hookless = text(
        "SortTok{}",
        r#"\dv{SortTok{}}("x")"#,
        r#"\dv{SortTok{}}("y")"#,
    );
    let default = direct_record(&hookless, "M", start, BUDGET, ReadingModeArg::Default).unwrap();
    assert!(
        answers(&default)
            && default
                .readings
                .iter()
                .any(|id| *id == format!("{T440}#distinct-elements")),
        "default: {default:?}"
    );
    let strict = direct_record(&hookless, "M", start, BUDGET, ReadingModeArg::Strict).unwrap();
    match &strict.answer {
        DirectAnswer::Unsupported { ticket, cause } => assert!(
            *ticket == tickets::STRICT_STOP
                && cause.contains("hookless-token-literal")
                && cause.contains("(equation-non-left-linear-hookless)"),
            "strict: {cause}"
        ),
        other => panic!("strict: {other:?}"),
    }
    for (reading, refuses) in [
        ("distinct-texts", false),
        ("distinct-elements", false),
        ("unconstrained", true),
        ("every-string-one-element", true),
    ] {
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            // The fixture's constructors carry `functional{}()`, so a strict run also stops at
            // t397 and t400, whatever t440 says; the run names those too, which keeps this
            // about t440.
            let mut named = vec![format!("{T440}#{reading}")];
            if matches!(mode, ReadingModeArg::Strict) {
                named.push("kk:t397-functional-attribute-alone#functional-axiom".to_owned());
                named.push("kk:t400-ctor-functional#one-value".to_owned());
            }
            let record = direct_record_under(&hookless, "M", start, BUDGET, mode, &named).unwrap();
            if refuses {
                // Refused at the equation, or the reading not taken at all (krust has no path
                // that reads t440 so: `CouldNotApply`), which answers nothing either.
                assert!(
                    matches!(
                        &record.answer,
                        DirectAnswer::Unsupported { ticket, .. }
                            if *ticket == tickets::EQ_NON_LEFT_LINEAR
                    ) || matches!(
                        &record.answer,
                        DirectAnswer::CouldNotApply { cause, .. }
                            if cause.contains("hookless-token-literal")
                    ),
                    "{reading} {mode:?}: {record:?}"
                );
            } else {
                assert!(answers(&record), "{reading} {mode:?}: {record:?}");
            }
        }
    }
    let parsed = parse_definition(&hookless).unwrap();
    let loaded = BackendDefinition::internalize(&parsed, "M").unwrap();
    let whole = TextAnswer::of(read_sentences(&parsed, "M", &loaded));
    let none = NamedReadings::default();
    let strict = whole.clone().in_mode(ReadingMode::Strict, &none);
    assert_eq!(
        strict
            .undecided
            .as_ref()
            .and_then(|undecided| undecided.strict_stop.clone()),
        Some(vec!["hookless-token-literal"]),
        "{strict:?}"
    );
    let default = whole.in_mode(ReadingMode::Default, &none);
    assert!(
        default.undecided.is_none()
            && default
                .readings
                .iter()
                .any(|taken| taken.parameter == "hookless-token-literal"
                    && taken.reading == "distinct-elements"),
        "{default:?}"
    );
    let hooked = text(
        "SortInt{}",
        r#"\dv{SortInt{}}("1")"#,
        r#"\dv{SortInt{}}("2")"#,
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        // As above: a strict run names t397 and t400, which the fixture's constructors need.
        let named: Vec<String> = if matches!(mode, ReadingModeArg::Strict) {
            vec![
                "kk:t397-functional-attribute-alone#functional-axiom".to_owned(),
                "kk:t400-ctor-functional#one-value".to_owned(),
            ]
        } else {
            Vec::new()
        };
        let record = direct_record_under(&hooked, "M", start, BUDGET, mode, &named).unwrap();
        assert!(
            answers(&record) && !record.readings.iter().any(|id| id.starts_with(T440)),
            "hooked {mode:?}: {record:?}"
        );
    }
}

/// c4536's shape (lane OVLCOV): inj2 and inj, both `sortInjection{}()`, sumEE at (E, E) and
/// sumEI at (E, V), the overload axiom sumEE(K0, inj{V, E}(K1)) = sumEI(K0, K1) and the rule
/// sumEI(X, Y) => c; no sentence relates inj2 to inj.
pub(crate) const OVERLOAD_MEET_TEXT: &str = r"[]
module OVLMEET
  sort SortE{} []
  sort SortV{} []
  symbol inj2{From, To}(From) : To [sortInjection{}()]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol Lbla{}() : SortE{} [constructor{}(), functional{}()]
  symbol Lblc{}() : SortE{} [constructor{}(), functional{}()]
  symbol Lblv{}() : SortV{} [constructor{}(), functional{}()]
  symbol LblsumEE{}(SortE{}, SortE{}) : SortE{} [anywhere{}(), functional{}(), injective{}()]
  symbol LblsumEI{}(SortE{}, SortV{}) : SortE{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, inj{SortV{}, SortE{}} (From:SortV{}))) [subsort{SortV{}, SortE{}}()]
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, inj2{SortV{}, SortE{}} (From:SortV{}))) []
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, Lbla{}())) []
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, Lblc{}())) []
  axiom{R} \exists{R} (Val:SortV{}, \equals{SortV{}, R} (Val:SortV{}, Lblv{}())) []
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, LblsumEE{}(K0:SortE{}, K1:SortE{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, LblsumEI{}(K0:SortE{}, K1:SortV{}))) [functional{}()]
  axiom{} \not{SortE{}} (\and{SortE{}} (Lbla{}(), Lblc{}())) []
  axiom{} \not{SortE{}} (\and{SortE{}} (LblsumEE{}(X0:SortE{}, X1:SortE{}), Lblc{}())) [constructor{}()]
  axiom{R} \equals{SortE{}, R} (LblsumEE{}(K0:SortE{}, inj{SortV{}, SortE{}} (K1:SortV{})), LblsumEI{}(K0:SortE{}, K1:SortV{})) [symbol-overload{}(LblsumEE{}(), LblsumEI{}())]
  axiom{} \rewrites{SortE{}} (LblsumEI{}(X:SortE{}, Y:SortV{}), Lblc{}()) []
endmodule []
";

/// An overload axiom is a written equation and holds as written (lane OVLCOV, k-rust-a8's ruling
/// of 2026-12-05): sumEE(a, inj2(v)), the start of c4536, may be sumEI's element where inj2(v)
/// shares one with some inj(y), which is unstated (kk:t841-several-sort-injections (3)), so the
/// rule on sumEI may apply where the run's step found none. Whether the start has a successor is
/// not decided: refused in both modes (the run alone answered {sumEE(a, inj2(v))}, c4536's wrong
/// value). sumEE(a, c), a constructor beside the axiom's injection, may meet the axiom's left side
/// alike (lane OVLALIGN): beside several `sortInjection{}()` symbols which of them t401's
/// convention parts c from is unstated (kk:t841-several-sort-injections (4)), so c and inj(y) may
/// share an element, and the watch finds it at the start, refused in both modes (before OVLALIGN
/// the watch read c as decided apart and the run's own step refused it as an indeterminate step).
/// The contrasts, measured: sumEE(a, inj(v)), the written injection at the axiom's sorts, is a
/// decided meeting the run's own step applies (finals {c}); neither it nor sumEE(a, X) is found by
/// the watch, nor (OVLALIGN) is sumEE(a, f) with f a `function{}()` symbol: the step leaves the
/// last two to its conditions.
#[test]
fn an_overload_axiom_meeting_another_injection_refuses_in_both_modes() {
    let inputs = |start: &str| {
        (
            OVERLOAD_MEET_TEXT.to_owned(),
            start.to_owned(),
            "OVLMEET".to_owned(),
        )
    };
    let inj2 = inputs(r"LblsumEE{}(Lbla{}(), inj2{SortV{}, SortE{}}(Lblv{}()))");
    match record(&inj2, ReadingModeArg::Default).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::UNDECIDED, "{cause}");
            assert!(
                cause.contains("(overload-axiom-meet-undecided)")
                    && cause.contains("inj2{SortV{}, SortE{}}(Lblv{}())"),
                "{cause}"
            );
        }
        other => panic!("inj2 held: {other:?}"),
    }
    // The direct record reads the watch at every state it visits (NJCOV-3's state watch, which
    // the overload watch rides on): the start is visited before its step's open point, so the
    // strict run refuses there too, as the execution route does
    // (`cli::kore_exec_withholds_overload_axiom_meet_in_both_modes`). It stopped open at the
    // step's point while the direct route read its finals alone, a non-value either way.
    match record(&inj2, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::UNDECIDED, "{cause}");
            assert!(cause.contains("(overload-axiom-meet-undecided)"), "{cause}");
        }
        other => panic!("inj2 held, strict: {other:?}"),
    }
    let finals = |start: &str| match record(&inputs(start), ReadingModeArg::Default).answer {
        DirectAnswer::Finals(finals) => finals,
        other => panic!("{start}: {other:?}"),
    };
    assert_eq!(
        finals(r"LblsumEE{}(Lbla{}(), inj{SortV{}, SortE{}}(Lblv{}()))"),
        vec![parse_pattern(r"Lblc{}()").unwrap()]
    );
    // Answered its start before APARTSTEP parted c from inj(..) no longer beside two injections;
    // refused as an indeterminate step after it, until OVLALIGN's watch found the meeting at the
    // start, before the step.
    let constructor = inputs(r"LblsumEE{}(Lbla{}(), Lblc{}())");
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(&constructor, mode).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::UNDECIDED, "{mode:?}: {cause}");
                assert!(
                    cause.contains("(overload-axiom-meet-undecided)")
                        && cause.contains("neither an injection nor a function"),
                    "{mode:?}: {cause}"
                );
            }
            other => panic!("constructor held, {mode:?}: {other:?}"),
        }
    }
    // The watch alone, read at a state holding each term, in the text and in the text with a
    // function f of SortE.
    let with_function = OVERLOAD_MEET_TEXT.replace(
        "  symbol Lblv{}() : SortV{} [constructor{}(), functional{}()]\n",
        "  symbol Lblv{}() : SortV{} [constructor{}(), functional{}()]\n  \
         symbol Lblf{}() : SortE{} [function{}()]\n",
    );
    assert_ne!(with_function, OVERLOAD_MEET_TEXT);
    let met_at_in = |text: &str, held: &str| {
        let parsed = parse_definition(text).unwrap();
        let loaded = BackendDefinition::internalize(&parsed, "OVLMEET").unwrap();
        let state = parse_pattern(held).unwrap();
        read_sentences(&parsed, "OVLMEET", &loaded)
            .coverage_met_in(&[&state])
            .undecided
            .into_iter()
            .filter(|found| found.form == UndecidedForm::OverloadAxiomMeetUndecided)
            .count()
    };
    let met_at = |held: &str| met_at_in(OVERLOAD_MEET_TEXT, held);
    for held in [
        r"LblsumEE{}(Lbla{}(), inj2{SortV{}, SortE{}}(Lblv{}()))",
        r"LblsumEE{}(Lbla{}(), Lblc{}())",
    ] {
        assert_eq!(met_at(held), 1, "{held}");
    }
    for held in [
        r"LblsumEE{}(Lbla{}(), inj{SortV{}, SortE{}}(Lblv{}()))",
        r"LblsumEE{}(Lbla{}(), X:SortE{})",
    ] {
        assert_eq!(met_at(held), 0, "{held}");
    }
    assert_eq!(
        met_at_in(&with_function, r"LblsumEE{}(Lbla{}(), Lblf{}())"),
        0
    );
}

/// No watch where nothing the axiom's left side may meet is applied in a rule (lane OVLCOV): the
/// same text with the rule on sumEE's applications to two variables of SortE instead of on
/// sumEI, so no rule's left side applies the lesser production, and with one injection symbol,
/// where the run's step reads the axiom itself (its lift writes inj, and t401's convention
/// holds): neither text has the watch, and each answers as its run decides.
#[test]
fn an_overload_axiom_with_no_rule_on_its_lesser_or_one_injection_is_not_watched() {
    let watches = |text: &str| {
        let parsed = parse_definition(text).unwrap();
        let loaded = BackendDefinition::internalize(&parsed, "OVLMEET").unwrap();
        read_sentences(&parsed, "OVLMEET", &loaded)
            .coverage_met
            .iter()
            .filter(|watch| watch.overload.is_some())
            .count()
    };
    assert_eq!(watches(OVERLOAD_MEET_TEXT), 1);
    let no_rule = OVERLOAD_MEET_TEXT.replace(
        r"\rewrites{SortE{}} (LblsumEI{}(X:SortE{}, Y:SortV{}), Lblc{}())",
        r"\rewrites{SortE{}} (Lbla{}(), Lblc{}())",
    );
    assert_eq!(watches(&no_rule), 0);
    let one_injection = OVERLOAD_MEET_TEXT.replace(
        "  symbol inj2{From, To}(From) : To [sortInjection{}()]\n",
        "  symbol inj2{From, To}(From) : To []\n",
    );
    assert_eq!(watches(&one_injection), 0);
}

/// VARCTOR: a symbol carrying `constructor{}()` whose result sort is a sort variable, here
/// `v{S}() : S`, is a constructor at every sort, at its instance there, and so a generator of
/// kk:t396-ctor-attribute-alone's default no junk at each (t396 (14), per instance). krust does
/// not count those instances; before VARCTOR every default no junk was given up silently on its
/// account, and F's, confining F to a, b (and v{F}), was read as missing: k at F, a function with
/// no equation the start applies, gave the run's finals p(k()) in both modes, where without v the
/// same text refuses (`nojunk-default-bound`). Now each consumer of the default refuses where it
/// would read it, naming v: here in both modes (the no-junk count's ticket).
/// - a sort with no other constructor, Q, has a default no junk too, v{Q} its generator: m at Q,
///   applied by the start r(m()), refuses alike;
/// - the contrast: the start p(a()) asks nothing of a default (k and m are applied nowhere the run
///   meets), and the finals p(a()) stand in both modes.
#[test]
fn a_constructor_at_a_sort_variable_result_refuses_where_a_default_no_junk_is_read() {
    let module = "VARCTOR";
    let text = |start: &str| {
        (
            format!(
                r#"[]
module {module}
  sort SortF{{}} []
  sort SortQ{{}} []
  sort SortP{{}} []
  symbol Lbla{{}}() : SortF{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblb{{}}() : SortF{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblv{{S}}() : S [constructor{{}}(), functional{{}}()]
  symbol Lblk{{}}() : SortF{{}} [function{{}}()]
  symbol Lblm{{}}() : SortQ{{}} [function{{}}()]
  symbol Lblp{{}}(SortF{{}}) : SortP{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblr{{}}(SortQ{{}}) : SortP{{}} [constructor{{}}(), functional{{}}()]
endmodule []
"#
            ),
            start.to_owned(),
            module.to_owned(),
        )
    };
    let refused = |name: &str, inputs: &(String, String, String), beside: &str| {
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let answer = record(inputs, mode).answer;
            let DirectAnswer::Unsupported { ticket, cause, .. } = answer else {
                panic!("{name} in {mode:?}: {answer:?}")
            };
            assert_eq!(ticket, tickets::NOJUNK_COUNT, "{name} in {mode:?}");
            assert!(
                cause.contains("(nojunk-default-bound)")
                    && cause.contains(beside)
                    && cause.contains("variable result sort Lblv"),
                "{name} in {mode:?}: {cause}"
            );
        }
    };
    refused("F", &text("Lblp{}(Lblk{}())"), "beside Lblk at SortF{}");
    refused("Q", &text("Lblr{}(Lblm{}())"), "beside Lblm at SortQ{}");
    let nothing = text("Lblp{}(Lbla{}())");
    assert!(
        !found_forms(&nothing).contains(&UndecidedForm::NoJunkDefaultBound),
        "nothing asks: {:?}",
        found(&nothing.0, &nothing.2)
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        match record(&nothing, mode).answer {
            DirectAnswer::Finals(finals) => {
                assert!(
                    format!("{finals:?}").contains("Lbla"),
                    "nothing asks in {mode:?}: {finals:?}"
                );
            }
            other => panic!("nothing asks in {mode:?}: {other:?}"),
        }
    }
}

/// VARCTOR, KRS's control c5541-kdmemprobe2-nojunk-var-result-ctor-unlisted-nomodel (inlined: it
/// lives on KRS's probe branch). c5121's text (the overload family g at Exp, p at Int, closed under
/// meets; the hand-written no junk of Exp listing c, done, the injections from Int and Key, p and
/// g; the rule top(p(X)) => fin; the start top(c())) with one more symbol `v{R}() : R` carrying
/// `constructor{}()`. Its instance v{Exp}() is a generator of Exp the written no junk does not
/// list, so that sentence is incomplete and equates v{Exp}()'s element with a listed one's (KCore,
/// OVLCLEAN-5); the end under the defaults is no model {t396, t407, t836}, strict open on t396
/// and t407. Before VARCTOR the completeness test read only the symbols declared of result Exp,
/// took the no junk as complete and the family clean, and the default mode answered c5121's value
/// top(c()) by overload-equal's apartness of p(X) from c: a wrong value. Now the instance counts as
/// unlisted, the family is not clean, and neither mode answers a value.
#[test]
fn an_unlisted_constructor_at_a_sort_variable_result_leaves_a_written_no_junk_incomplete() {
    let module = "C5541";
    let definition = format!(
        r#"[]
module {module}
  sort SortInt{{}} []
  sort SortKey{{}} []
  sort SortExp{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}(), injective{{}}()]
  symbol one{{}}() : SortInt{{}} [constructor{{}}(), functional{{}}()]
  symbol key{{}}() : SortKey{{}} [constructor{{}}(), functional{{}}()]
  symbol c{{}}() : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol done{{}}() : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol g{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol p{{}}(SortInt{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol v{{R}}() : R [constructor{{}}()]
  axiom{{R}} \exists{{R}}(V:SortExp{{}}, \equals{{SortExp{{}}, R}}(V:SortExp{{}}, inj{{SortInt{{}}, SortExp{{}}}}(F:SortInt{{}}))) [subsort{{SortInt{{}}, SortExp{{}}}}()]
  axiom{{R}} \exists{{R}}(V:SortExp{{}}, \equals{{SortExp{{}}, R}}(V:SortExp{{}}, inj{{SortKey{{}}, SortExp{{}}}}(F:SortKey{{}}))) [subsort{{SortKey{{}}, SortExp{{}}}}()]
  axiom{{R}} \exists{{R}}(Val:SortInt{{}}, \equals{{SortInt{{}}, R}}(Val:SortInt{{}}, one{{}}())) []
  axiom{{R}} \exists{{R}}(Val:SortKey{{}}, \equals{{SortKey{{}}, R}}(Val:SortKey{{}}, key{{}}())) []
  axiom{{R}} \exists{{R}}(Val:SortExp{{}}, \equals{{SortExp{{}}, R}}(Val:SortExp{{}}, c{{}}())) []
  axiom{{R}} \exists{{R}}(Val:SortExp{{}}, \equals{{SortExp{{}}, R}}(Val:SortExp{{}}, done{{}}())) []
  axiom{{R}} \exists{{R}}(Val:SortExp{{}}, \equals{{SortExp{{}}, R}}(Val:SortExp{{}}, g{{}}(K0:SortExp{{}}))) [functional{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortExp{{}}, \equals{{SortExp{{}}, R}}(Val:SortExp{{}}, p{{}}(K0:SortInt{{}}))) [functional{{}}()]
  axiom{{R}} \equals{{SortExp{{}}, R}}(g{{}}(inj{{SortInt{{}}, SortExp{{}}}}(X:SortInt{{}})), p{{}}(X:SortInt{{}})) [symbol-overload{{}}(g{{}}(), p{{}}())]
  axiom{{}} \or{{SortExp{{}}}}(c{{}}(), done{{}}(), \exists{{SortExp{{}}}}(X0:SortInt{{}}, inj{{SortInt{{}}, SortExp{{}}}}(X0:SortInt{{}})), \exists{{SortExp{{}}}}(X0:SortKey{{}}, inj{{SortKey{{}}, SortExp{{}}}}(X0:SortKey{{}})), \exists{{SortExp{{}}}}(X0:SortInt{{}}, p{{}}(X0:SortInt{{}})), \exists{{SortExp{{}}}}(X0:SortExp{{}}, g{{}}(X0:SortExp{{}})), \bottom{{SortExp{{}}}}()) [constructor{{}}()]
  sort SortTop{{}} []
  symbol top{{}}(SortExp{{}}) : SortTop{{}} [constructor{{}}(), functional{{}}()]
  symbol fin{{}}() : SortTop{{}} [constructor{{}}(), functional{{}}()]
  axiom{{}} \not{{SortTop{{}}}}(\and{{SortTop{{}}}}(top{{}}(X0:SortExp{{}}), fin{{}}())) [constructor{{}}()]
  axiom{{}} \implies{{SortTop{{}}}}(\and{{SortTop{{}}}}(top{{}}(X0:SortExp{{}}), top{{}}(Y0:SortExp{{}})), top{{}}(\and{{SortExp{{}}}}(X0:SortExp{{}}, Y0:SortExp{{}}))) [constructor{{}}()]
  axiom{{}} \rewrites{{SortTop{{}}}}(top{{}}(p{{}}(X:SortInt{{}})), fin{{}}()) []
endmodule []
"#
    );
    let refused = |name: &str, inputs: &(String, String, String)| {
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let answer = record(inputs, mode).answer;
            let DirectAnswer::Unsupported { ticket, cause, .. } = answer else {
                panic!("{name} in {mode:?}: {answer:?}")
            };
            assert_eq!(ticket, tickets::NOJUNK_COUNT, "{name} in {mode:?}");
            assert!(
                cause.contains("(nojunk-unlisted-constructor)")
                    && cause.contains("v's instance at SortExp{}"),
                "{name} in {mode:?}: {cause}"
            );
        }
    };
    refused(
        "c5541",
        &(definition, "top{}(c{}())".to_owned(), module.to_owned()),
    );
    // No overload family: the written no junk of Exp lists c and done, not v{Exp}(). The
    // whole-text reader of written no junks finds v's instance beside it as it finds an unlisted
    // constructor declared at Exp (before VARCTOR it read only those, and the run answered).
    let plain = format!(
        r#"[]
module {module}
  sort SortExp{{}} []
  sort SortTop{{}} []
  symbol c{{}}() : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol done{{}}() : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol v{{R}}() : R [constructor{{}}()]
  symbol top{{}}(SortExp{{}}) : SortTop{{}} [constructor{{}}(), functional{{}}()]
  axiom{{}} \or{{SortExp{{}}}}(c{{}}(), done{{}}(), \bottom{{SortExp{{}}}}()) [constructor{{}}()]
  axiom{{}} \rewrites{{SortTop{{}}}}(top{{}}(c{{}}()), top{{}}(done{{}}())) []
endmodule []
"#
    );
    refused(
        "no family",
        &(plain, "top{}(c{}())".to_owned(), module.to_owned()),
    );
}
