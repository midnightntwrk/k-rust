//! krust's own answer to a native case (`k_rust::direct_answer`): the refusal-reason table and
//! the strict `final` search behind it. The invalid texts are the catalogue's own malformed
//! programs (`krs/semantics/kore/malformed`), each answered with the entry its `end.toml` states;
//! the runs are of hand-written KORE texts whose symbols carry the attributes the backend
//! executes, which no catalogue text has, and of a compiled K definition for a strict stop.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use k_rust::{
    backend::{
        Backend, BackendOptions, ChainRequest, ChainStepRequest, CollectionRoleOutput,
        ExecuteRequest, HeldExecutionMark, HeldExecutionResult, InProcess, KoreExecutionMark,
        KoreExecutionResult, KoreSearchResponse, ObservationEventOutput, ObservedRequest,
        OpenPointNames, PickOutput, Probe, ProbeArrival, ProbeDecision, ProbeLeaf, ProbeMark,
        ProbeRules, ReadingModeArg, SearchPatternRequest, SearchRequest, SearchResponse,
        StateMatchRequest, UnwritableOutput,
    },
    builtin::embedded,
    direct_answer::{
        Budget, DirectAnswer, DirectFailure, DirectRecord, RecordDocument, UNDETERMINED_ENTRY,
        direct_answer, direct_record, direct_record_under, nomodel_term, normal_end, reason_term,
        search_answer, tickets, undetermined_term,
    },
    kast::{Sort, parser::parse_term},
    kompile::{
        CompilationBackend, CompileOptions, ConfigurationAssembler, ProgramGrammar,
        compile_loaded_definition,
    },
    kore::{
        ast::Pattern,
        canonical::CollectionLaws,
        end_form,
        parser::{parse_definition, parse_pattern},
        printer::Printer,
    },
    outer::{LoadOptions, ResolvedSource, load_with_options},
};
use serde_json::{Value, json};

const BUDGET: Budget = Budget {
    max_depth: 100_000,
    max_breadth: 1_000,
};

#[path = "../support/kore_root.rs"]
mod kore_root;

fn catalogue() -> PathBuf {
    kore_root::kore_root()
}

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

fn answer(definition: &str, module: &str, start: &str) -> DirectAnswer {
    direct_answer(definition, module, start, BUDGET).unwrap()
}

fn printed(finals: &[Pattern]) -> Vec<String> {
    finals
        .iter()
        .map(|pattern| Printer::compact().print_pattern(pattern))
        .collect()
}

fn compact(text: &str) -> String {
    Printer::compact().print_pattern(&parse_pattern(text).unwrap())
}

/// The parameter kk:t400-ctor-functional's count of a constructor term is read at.
const VALUE_COUNT: &str = "constructor-term-value-count";
/// The parameter kk:t397-functional-attribute-alone's meaning of `functional{}()` is read at.
const FUNCTIONAL_MEANING: &str = "functional-attribute-meaning";
/// The reading id of t400's `one-value`, the registry's decided default of [`VALUE_COUNT`].
const ONE_VALUE: &str = "kk:t400-ctor-functional#one-value";
/// The reading id of t397's `functional-axiom`, the decided default of [`FUNCTIONAL_MEANING`].
const FUNCTIONAL_AXIOM: &str = "kk:t397-functional-attribute-alone#functional-axiom";
/// What a default run records at an end whose constructor term carries `functional{}()` too: its
/// at most one value rests on the pair, t400's `one-value` or t397's `functional-axiom`, either
/// sufficing (ruling a8, 2026-12-02: the pair at every site asking t400's at-most part).
const ONE_VALUE_PAIR: [&str; 2] = [FUNCTIONAL_AXIOM, ONE_VALUE];

/// `record`, a strict run's, stops at the count of the end its rule wrote: the strict-stop
/// ticket at `parameter` ([`VALUE_COUNT`], or [`FUNCTIONAL_MEANING`] where no one-value sentence
/// speaks of the constructor), taking no reading. A rewrite gives each element of its left side
/// a successor among the elements of its right side, so an end claiming that its finals are the
/// constructor term `b` over-claims wherever `b` may denote several elements, which a strict
/// run, taking no reading of kk:t400-ctor-functional, cannot exclude (ruling a8, 2026-12-02: the
/// catalogue ends change, the answer form stays; the strict end at a rule-written, t400-selected
/// constructor is this stop, at the final leaf, end site C1). A default run reads `one-value`
/// there and answers the end. The answer's cause does not tell an end's stop from a step's;
/// the backend's own tests pin the place.
#[track_caller]
fn assert_stops_at_end_count(record: &DirectRecord, parameter: &str, context: &str) {
    match &record.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::STRICT_STOP, "{context}: {cause}");
            assert!(
                cause.contains(&format!("strict stop at the parameter {parameter})")),
                "{context}: {cause}"
            );
        }
        other => panic!("{context}: {other:?}"),
    }
    assert!(
        record.readings.is_empty(),
        "{context}: {:?}",
        record.readings
    );
}

/// `record`, a strict run's, stops at the count of an end whose constructor term carries
/// `functional{}()` too ([`ONE_VALUE_PAIR`]): either reading sufficing, the end parts only
/// where both points take another reading, so the stop is at [`VALUE_COUNT`] and
/// [`FUNCTIONAL_MEANING`] together (kk:t397's and kk:t400's ends: open on both), not at one of
/// them, taking no reading. Re-pinned from [`assert_stops_at_end_count`] at one point when the
/// pair's stop became a set (STOPSET with T400-END).
#[track_caller]
fn assert_stops_at_end_pair(record: &DirectRecord, context: &str) {
    match &record.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::STRICT_STOP, "{context}: {cause}");
            assert!(
                cause.contains("strict stop at the parameters ")
                    && cause.contains(" together)")
                    && cause.contains(VALUE_COUNT)
                    && cause.contains(FUNCTIONAL_MEANING),
                "{context}: {cause}"
            );
        }
        other => panic!("{context}: {other:?}"),
    }
    assert!(
        record.readings.is_empty(),
        "{context}: {:?}",
        record.readings
    );
}

/// The catalogue entry of [`VALUE_COUNT`]'s point, as an end.toml's `open` names it.
const VALUE_COUNT_ENTRY: &str = "kk:t400-ctor-functional";
/// The catalogue entry of [`FUNCTIONAL_MEANING`]'s point, as an end.toml's `open` names it.
const FUNCTIONAL_MEANING_ENTRY: &str = "kk:t397-functional-attribute-alone";

/// `record`, a strict run's, stops at the count of the end its rule wrote, at the points the
/// control's end.toml opens that end on (`open`, [`control_open_entries`]): t400's and t397's
/// together where it opens on both, the constructor carrying `functional{}()` too
/// ([`assert_stops_at_end_pair`]), and t400's alone where it opens on t400 alone
/// ([`assert_stops_at_end_count`]). Read from end.toml, not hard-coded, so a catalogue re-open
/// moves the expectation with it.
#[track_caller]
fn assert_stops_at_control_end_count(record: &DirectRecord, open: &[String], context: &str) {
    let opens = |entry: &str| open.iter().any(|open| open == entry);
    match (opens(VALUE_COUNT_ENTRY), opens(FUNCTIONAL_MEANING_ENTRY)) {
        (true, true) => assert_stops_at_end_pair(record, context),
        (true, false) => assert_stops_at_end_count(record, VALUE_COUNT, context),
        _ => panic!("{context}: end.toml opens no end count: {open:?}"),
    }
}

/// The records of a strict and a default run of `start` in `definition`'s module `module`.
fn strict_and_default(definition: &str, module: &str, start: &str) -> (DirectRecord, DirectRecord) {
    let run = |mode| direct_record(definition, module, start, BUDGET, mode).unwrap();
    (run(ReadingModeArg::Strict), run(ReadingModeArg::Default))
}

/// Every malformed program of the native flow is refused naming the entry its `end.toml` states:
/// the first entry, in the family's order, of a condition its text breaks
/// (kk:t414-duplicate-declaration reason (5)). Its cause is that validity violation too, for
/// every program: on any load error the load consults validity first, so a check of the load
/// that fires first on an invalid text (a duplicate declaration, an import of no module, a sort
/// or symbol out of scope, a sort variable repeated or unlisted, an alias's free, repeated or
/// ill-sorted variables, ...) does not name the cause. The contrast, a valid text whose load
/// fails, keeps the load's own cause
/// (`a_valid_text_whose_load_fails_answers_the_loads_own_cause`).
#[test]
fn every_malformed_native_program_is_refused_naming_its_entry() {
    let mut seen = 0;
    for directory in fs::read_dir(catalogue().join("malformed")).unwrap() {
        let directory = directory.unwrap().path();
        let document = directory.join("kore-k.toml");
        if !document.exists() {
            continue;
        }
        let end: toml::Table = fs::read_to_string(directory.join("end.toml"))
            .unwrap()
            .parse()
            .unwrap();
        let expected = end["end"]["refused"].as_str().unwrap();
        let (definition, start, module) = case_inputs(&document);
        match answer(&definition, &module, &start) {
            DirectAnswer::Refused { entry, cause } => {
                assert_eq!(entry, expected, "{}: {cause}", directory.display());
                assert!(
                    cause.contains(&format!("invalid KORE ({expected})")),
                    "{}: the cause is the validity violation: {cause}",
                    directory.display()
                );
            }
            other => panic!("{}: {other:?}", directory.display()),
        }
        seen += 1;
    }
    // Not the corpus size, which krs grows: only that the sweep found a program to answer.
    assert!(
        seen > 0,
        "the sweep found no malformed native program under {}",
        catalogue().join("malformed").display()
    );
}

/// A valid text whose load fails is no refusal: validity names no entry, so the load's own error
/// decides, and the cause is the load's. Here the load reads an `\or` axiom without
/// `constructor{}()` and of no no-junk shape (a `\top` operand) as no axiom it supports. (Before
/// NOJUNKFORM the text wrote `\or(a, \bottom)`, a no-junk sentence the load now sets aside
/// whatever its attributes and the whole text reads: its run gives `{a}`, as in
/// `whole_text::a_no_junk_sentence_is_read_by_its_meaning_not_its_spelling`.)
#[test]
fn a_valid_text_whose_load_fails_answers_the_loads_own_cause() {
    let text = r"
[]
module M
  sort SortS{} []
  symbol Lbla{}() : SortS{} [constructor{}()]
  axiom{} \or{SortS{}}(Lbla{}(), \top{SortS{}}()) []
endmodule []
";
    assert_eq!(
        k_rust::kore::validity::first_violation(
            &k_rust::kore::parser::parse_definition(text).unwrap()
        ),
        None
    );
    match answer(text, "M", "Lbla{}()") {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::AXIOM, "{cause}");
            assert!(
                cause.starts_with(
                    "the load refuses the text: unsupported: the axiom at sentence 2 of module M, \
                     an \\or, "
                ) && cause.contains("krust-theory-sentence-unread")
                    && !cause.contains("invalid KORE")
                    && !cause.contains("Invalid axiom"),
                "{cause}"
            );
        }
        other => panic!("{other:?}"),
    }
}

// The rewrite axioms write their left side as `\and(L, \top)`; a bare left side, as the
// catalogue's texts write it, is read as that conjunction (`a_bare_left_side_...`).
const CONSTRUCTORS: &str = r"
[]
module M
  sort SortS{} []
  symbol Lbla{}() : SortS{} [constructor{}()]
  symbol Lblb{}() : SortS{} [constructor{}()]
  symbol Lblc{}() : SortS{} [constructor{}()]
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lbla{}(), \top{SortS{}}()), Lblb{}()) []
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lbla{}(), \top{SortS{}}()), Lblc{}()) []
endmodule []
";

const BARE_LEFT: &str = r"
[]
module M
  sort SortS{} []
  symbol Lbla{}() : SortS{} [constructor{}()]
  symbol Lblb{}() : SortS{} [constructor{}()]
  axiom{} \rewrites{SortS{}} (Lbla{}(), Lblb{}()) []
endmodule []
";

const WRAPPED_LEFT: &str = r"
[]
module M
  sort SortS{} []
  symbol Lbla{}() : SortS{} [constructor{}()]
  symbol Lblb{}() : SortS{} [constructor{}()]
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lbla{}(), \top{SortS{}}()), Lblb{}()) []
endmodule []
";

const HOOKED_PLAIN: &str = r#"
[]
module M
  sort SortS{} []
  hooked-symbol Lbla{}() : SortS{} [hook{}("INT.abs")]
  symbol Lblb{}() : SortS{} []
  symbol Lblc{}() : SortS{} [constructor{}()]
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lbla{}(), \top{SortS{}}()), Lblb{}()) []
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lbla{}(), \top{SortS{}}()), Lblc{}()) []
endmodule []
"#;

/// A hooked `chrChar` declared `total`, reached off the code points: kk:t174-chr-off-range
/// settles no value there, which the declaration contradicts.
const TOTAL_CHR_OFF_RANGE: &str = r#"
[]
module M
  hooked-sort SortInt{} [hasDomainValues{}(), hook{}("INT.Int")]
  hooked-sort SortString{} [hasDomainValues{}(), hook{}("STRING.String")]
  sort SortS{} []
  hooked-symbol LbltotalChrChar{}(SortInt{}) : SortString{}
    [function{}(), total{}(), hook{}("STRING.chr")]
  symbol Lblgo{}() : SortS{} [constructor{}()]
  symbol LbldoneS{}(SortString{}) : SortS{} [constructor{}()]
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lblgo{}(), \top{SortS{}}()), LbldoneS{}(LbltotalChrChar{}(\dv{SortInt{}}("-1")))) []
endmodule []
"#;

/// A `total` declaration against a hook's settled no value leaves the text no model
/// (kk:t174-chr-off-range, with the declaration; a8's ruling): the run records a contradicted
/// `total` claim of `totalChrChar` by its hook, and the answer is `nomodel` of the entry of the
/// fact that states the one value, `function{}()` with `total{}()` and no written sentence
/// (kk:t465-total-with-function alone; KCore's ruling of 2026-12-04), not the run's ends. The no
/// value is the hook's, no `ensures`, so kk:t190-eq-ens-total is not named (it was before).
#[test]
fn a_total_declaration_against_a_hooks_settled_no_value_answers_no_model() {
    match answer(TOTAL_CHR_OFF_RANGE, "M", "Lblgo{}()") {
        DirectAnswer::NoModel { entries, cause } => {
            assert_eq!(
                entries,
                BTreeSet::from([k_rust::direct_answer::TOTAL_WITH_FUNCTION]),
                "{cause}"
            );
            assert!(cause.contains("contradicted claim"), "{cause}");
        }
        other => panic!("{other:?}"),
    }
}

/// [`TOTAL_CHR_OFF_RANGE`]'s text with a second rule from `go` that writes the constructor `d`,
/// at `ARGUMENT`: `chrChar`'s argument in `go => doneS(totalChrChar(ARGUMENT))`.
const TOTAL_CHR_BESIDE_AN_END: &str = r#"
[]
module M
  hooked-sort SortInt{} [hasDomainValues{}(), hook{}("INT.Int")]
  hooked-sort SortString{} [hasDomainValues{}(), hook{}("STRING.String")]
  sort SortS{} []
  hooked-symbol LbltotalChrChar{}(SortInt{}) : SortString{}
    [function{}(), total{}(), hook{}("STRING.chr")]
  symbol Lblgo{}() : SortS{} [constructor{}()]
  symbol Lbld{}() : SortS{} [constructor{}()]
  symbol LbldoneS{}(SortString{}) : SortS{} [constructor{}()]
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lblgo{}(), \top{SortS{}}()), LbldoneS{}(LbltotalChrChar{}(\dv{SortInt{}}("ARGUMENT")))) []
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lblgo{}(), \top{SortS{}}()), Lbld{}()) []
endmodule []
"#;

/// A no model whose derivation takes no reading pre-empts the count an end owes (ruling a8,
/// 2026-12-02 ~03:50): the theory has no model under every reading, so no claim about a reached
/// state is made and the count bears on nothing. At `-1`, off the code points, `chrChar` has no
/// value (kk:t174-chr-off-range) against its `total` declaration (kk:t465-total-with-function), which
/// leaves the text no model, found with no reading taken, so a strict run answers that no model,
/// not the stop at the count of the end `d` its other rule wrote. The contrast differs only in the
/// argument: at `65`, a code point, the declaration holds, the text keeps its models, and the
/// strict run stops at the count of its rule-written ends (`d`, and `doneS` of the one-character
/// string). A default run answers the no model too. Whether its record should list the
/// `one-value` the end `d` read, which bears on no claim the answer makes, is left open: the
/// record does not tell an end's reading from a step's. Where a no model rests on a reading, a
/// strict run stops on that reading instead
/// (`a_no_model_that_rests_on_t400s_one_value_records_it`).
///
/// Moved (lane KONEVAL-REG step 0, 2026-12-05): the contrast at `65` read the text as keeping its
/// models. The declaration states one value at every argument, `-1` among them, where the hook's
/// settled row gives none, so the text has no model whatever the run reaches: at `65` too both
/// modes answer nomodel {t465}, recording nothing (before, the strict run stopped at the ends'
/// count; the default run was not pinned). The contrast that keeps the models drops
/// `total{}()`: `function{}()` alone states no value at `-1`, and the strict run at `65` stops at
/// the count of its ends.
#[test]
fn a_reading_free_no_model_pre_empts_an_ends_count() {
    let off_range = TOTAL_CHR_BESIDE_AN_END.replace("ARGUMENT", "-1");
    let (strict, default) = strict_and_default(&off_range, "M", "Lblgo{}()");
    for (record, mode) in [(&strict, "strict"), (&default, "default")] {
        match &record.answer {
            DirectAnswer::NoModel { entries, cause } => {
                assert_eq!(
                    entries,
                    &BTreeSet::from([k_rust::direct_answer::TOTAL_WITH_FUNCTION]),
                    "{mode}: {cause}"
                );
                assert!(cause.contains("contradicted claim"), "{mode}: {cause}");
            }
            other => panic!("{mode}: {other:?}"),
        }
    }
    assert!(strict.readings.is_empty(), "{:?}", strict.readings);
    let in_range = TOTAL_CHR_BESIDE_AN_END.replace("ARGUMENT", "65");
    let (strict, default) = strict_and_default(&in_range, "M", "Lblgo{}()");
    for (record, mode) in [(&strict, "strict"), (&default, "default")] {
        match &record.answer {
            DirectAnswer::NoModel { entries, cause } => assert_eq!(
                entries,
                &BTreeSet::from([k_rust::direct_answer::TOTAL_WITH_FUNCTION]),
                "{mode}, in range: {cause}"
            ),
            other => panic!("{mode}, in range: {other:?}"),
        }
        assert!(
            record.readings.is_empty(),
            "{mode}, in range: {:?}",
            record.readings
        );
    }
    let partial = in_range.replace("[function{}(), total{}(),", "[function{}(),");
    assert_ne!(partial, in_range);
    let (strict, _) = strict_and_default(&partial, "M", "Lblgo{}()");
    assert_stops_at_end_count(&strict, VALUE_COUNT, "strict, in range, partial");
}

const GROWING: &str = r"
[]
module M
  sort SortS{} []
  symbol Lblz{}() : SortS{} [constructor{}()]
  symbol Lbls{}(SortS{}) : SortS{} [constructor{}()]
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lbls{}(X:SortS{}), \top{SortS{}}()), Lbls{}(Lbls{}(X:SortS{}))) []
endmodule []
";

/// A valid text with constructors ends at both successors of its start: a default run answers
/// them, reading `one-value` of the ends its rules wrote; a strict run stops at their count
/// ([`assert_stops_at_end_count`]).
#[test]
fn a_run_of_constructors_answers_its_finals() {
    let (strict, default) = strict_and_default(CONSTRUCTORS, "M", "Lbla{}()");
    match &default.answer {
        DirectAnswer::Finals(finals) => {
            let mut finals = printed(finals);
            finals.sort();
            assert_eq!(finals, [compact("Lblb{}()"), compact("Lblc{}()")]);
        }
        other => panic!("{other:?}"),
    }
    assert_eq!(default.readings, [ONE_VALUE]);
    assert_stops_at_end_count(&strict, VALUE_COUNT, "strict");
}

/// A plain symbol (no constructor, function or anywhere role) that carries a hook is valid KORE
/// the backend does not run: a hook evaluates a computed symbol. It is unsupported, never
/// refused, since no validity condition names an attribute.
#[test]
fn a_hooked_plain_symbol_is_unsupported_not_refused() {
    match answer(HOOKED_PLAIN, "M", "Lbla{}()") {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::PLAIN_SYMBOL, "{cause}");
            assert!(cause.contains("Lbla"), "{cause}");
        }
        other => panic!("{other:?}"),
    }
}

/// A list sort whose keys name symbols that carry no hook; `RULE` is the text's one rewrite
/// axiom. [`hooked`] hooks some of them with their roles.
const LIST_KEYS: &str = r#"
[]
module M
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortKItem{} []
  sort SortS{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  hooked-sort SortL{}
    [hook{}("LIST.List"), unit{}(Lbldot{}()), element{}(Lblitem{}()), concat{}(Lblcat{}())]
  symbol Lbldot{}() : SortL{} [function{}(), total{}()]
  symbol Lblitem{}(SortInt{}) : SortL{} [function{}(), total{}()]
  symbol Lblcat{}(SortL{}, SortL{}) : SortL{} [function{}(), total{}()]
  symbol Lbla{}() : SortS{} [constructor{}()]
  symbol Lblb{}() : SortS{} [constructor{}()]
  symbol Lblwrap{}(SortL{}) : SortS{} [constructor{}()]
  hooked-symbol Lblmake{}(SortInt{}, SortInt{}) : SortL{} [function{}(), total{}(), hook{}("LIST.make")]
  hooked-symbol Lblsize{}(SortL{}) : SortInt{} [function{}(), total{}(), hook{}("LIST.size")]
  RULE
endmodule []
"#;

/// The rule that builds a list: `a => wrap(item(1))`.
const BUILDS_A_LIST: &str = r#"axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lbla{}(), \top{SortS{}}()), Lblwrap{}(Lblitem{}(\dv{SortInt{}}("1")))) []"#;

/// The rule that builds the empty list: `a => wrap(make(0, 1))`.
const BUILDS_AN_EMPTY_LIST: &str = r#"axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lbla{}(), \top{SortS{}}()), Lblwrap{}(Lblmake{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("1")))) []"#;

/// A rule no run from `a` applies that builds the empty list: `b => wrap(make(0, 1))`.
const UNUSED_BUILDS_AN_EMPTY_LIST: &str = r#"axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lblb{}(), \top{SortS{}}()), Lblwrap{}(Lblmake{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("1")))) []"#;

/// The rule that applies no symbol of the list sort: `a => b`.
const BUILDS_NO_LIST: &str =
    r"axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lbla{}(), \top{SortS{}}()), Lblb{}()) []";

/// `LIST_KEYS` with `rule`, and with each role of `roles` (`unit`, `element`, `concat`) hooked
/// on the symbol its key names.
fn hooked(rule: &str, roles: &[&str]) -> String {
    let mut text = LIST_KEYS.replace("RULE", rule);
    for (role, declared, hooked) in [
        (
            "unit",
            "symbol Lbldot{}() : SortL{} [function{}(), total{}()]",
            r#"hooked-symbol Lbldot{}() : SortL{} [function{}(), total{}(), hook{}("LIST.unit")]"#,
        ),
        (
            "element",
            "symbol Lblitem{}(SortInt{}) : SortL{} [function{}(), total{}()]",
            r#"hooked-symbol Lblitem{}(SortInt{}) : SortL{} [function{}(), total{}(), hook{}("LIST.element")]"#,
        ),
        (
            "concat",
            "symbol Lblcat{}(SortL{}, SortL{}) : SortL{} [function{}(), total{}()]",
            r#"hooked-symbol Lblcat{}(SortL{}, SortL{}) : SortL{} [function{}(), total{}(), hook{}("LIST.concat")]"#,
        ),
    ] {
        if roles.contains(&role) {
            text = text.replace(declared, hooked);
        }
    }
    text
}

/// Only the element is hooked: the unit and the concatenation are played by no symbol
/// (kk:t794-collection-sort-keys), but the list the run ends at has one item, written with the
/// element alone, so a default run answers its finals, reading `one-value` of the `wrap(..)` its
/// rule wrote; a strict run stops at that count ([`assert_stops_at_end_count`]).
#[test]
fn a_final_whose_list_needs_only_played_roles_answers_its_finals() {
    let (strict, default) =
        strict_and_default(&hooked(BUILDS_A_LIST, &["element"]), "M", "Lbla{}()");
    match &default.answer {
        DirectAnswer::Finals(finals) => assert_eq!(
            printed(finals),
            [compact(r#"Lblwrap{}(Lblitem{}(\dv{SortInt{}}("1")))"#)]
        ),
        other => panic!("{other:?}"),
    }
    assert_eq!(default.readings, [ONE_VALUE]);
    assert_stops_at_end_count(&strict, VALUE_COUNT, "strict");
}

/// The element and the concatenation are hooked, the unit is played by no symbol
/// (kk:t794-collection-sort-keys): the run ends at the empty list `LIST.make` builds, a settled
/// value the signature names no symbol to write (`Lbldot` is a plain symbol), so the end is
/// `unwritable(SortL{}, kk:t794-collection-sort-keys)` in a default run, which reads `one-value`
/// of the `wrap(..)` its rule wrote. A strict run stops at that count
/// ([`assert_stops_at_end_count`]) before any end, so it states no `unwritable`.
#[test]
fn a_final_holding_an_unwritable_list_answers_unwritable() {
    let definition = hooked(BUILDS_AN_EMPTY_LIST, &["element", "concat"]);
    let (strict, default) = strict_and_default(&definition, "M", "Lbla{}()");
    match &default.answer {
        DirectAnswer::Unwritable { sort, entry, cause } => {
            assert_eq!(sort.to_string(), "SortL{}", "{cause}");
            assert_eq!(*entry, "kk:t794-collection-sort-keys", "{cause}");
            assert!(cause.contains("unit"), "{cause}");
        }
        other => panic!("{other:?}"),
    }
    // `SortL` is a list sort of kind Other, so `LIST.make`'s decided empty list at it rests on
    // kk:t207 hook-carries in a default run (OTHERHOOKS, k-rust-a8's ruling 2026-12-04).
    assert_eq!(
        default.readings,
        ["kk:t207-hook-result-sort#hook-carries", ONE_VALUE]
    );
    // A strict run stops at that hook point, which it meets before the end's count.
    assert_stops_at_end_count(&strict, "hook-at-declared-sort", "strict");
    let record = default.document().unwrap();
    let json = serde_json::to_value(&record).unwrap();
    assert_eq!(json["answer"], "unwritable", "{json}");
    assert_eq!(json["sort"], "SortL{}", "{json}");
    assert_eq!(
        json["reason"]["value"], "kk:t794-collection-sort-keys",
        "{json}"
    );
    assert_eq!(
        RecordDocument::from_json(&json.to_string()).unwrap(),
        record
    );
}

/// The same unwritable list built only by a rule no run from `a` applies: no final holds it,
/// and the run answers its finals.
#[test]
fn a_run_that_builds_an_unwritable_list_only_in_an_unused_axiom_answers_its_finals() {
    match answer(
        &hooked(UNUSED_BUILDS_AN_EMPTY_LIST, &["element", "concat"]),
        "M",
        "Lbla{}()",
    ) {
        DirectAnswer::Finals(finals) => assert_eq!(printed(&finals), [compact("Lbla{}()")]),
        other => panic!("{other:?}"),
    }
}

/// Every role hooked: a default run ends at the list it builds, written with the role symbols,
/// reading `one-value` of the `wrap(..)` its rule wrote; a strict run stops at that count
/// ([`assert_stops_at_end_count`]).
#[test]
fn a_run_that_builds_a_list_of_hooked_roles_answers_its_finals() {
    let (strict, default) = strict_and_default(
        &hooked(BUILDS_A_LIST, &["unit", "element", "concat"]),
        "M",
        "Lbla{}()",
    );
    match &default.answer {
        DirectAnswer::Finals(finals) => assert_eq!(
            printed(finals),
            [compact(r#"Lblwrap{}(Lblitem{}(\dv{SortInt{}}("1")))"#)]
        ),
        other => panic!("{other:?}"),
    }
    assert_eq!(default.readings, [ONE_VALUE]);
    assert_stops_at_end_count(&strict, VALUE_COUNT, "strict");
}

/// No role hooked and no hooked symbol of the sort applied: nothing builds a list, and the run
/// answers its finals. `SortL` is a list sort of `SortInt` by its hook and its `element{}()` key
/// (kk:t794-collection-sort-keys (3)) though no symbol plays a role, so the load takes
/// `LIST.make` into it and `LIST.size` from it as declarations that denote values of their sorts.
/// The finals are a default run's, which reads `one-value` of the `b` its rule wrote; a strict
/// run stops at that count ([`assert_stops_at_end_count`]).
#[test]
fn a_run_that_builds_no_list_at_unhooked_keys_answers_its_finals() {
    let (strict, default) = strict_and_default(&hooked(BUILDS_NO_LIST, &[]), "M", "Lbla{}()");
    match &default.answer {
        DirectAnswer::Finals(finals) => assert_eq!(printed(finals), [compact("Lblb{}()")]),
        other => panic!("{other:?}"),
    }
    assert_eq!(default.readings, [ONE_VALUE]);
    assert_stops_at_end_count(&strict, VALUE_COUNT, "strict");
}

/// The unit is played by no symbol: the empty list the run ends at has no writing.
const UNIT_UNPLAYED: &[&str] = &["element", "concat"];
/// Every role is played: the same empty list is written with the unit.
const EVERY_ROLE: &[&str] = &["unit", "element", "concat"];

/// A backend of the text whose run from `a` ends at `wrap(make(0, 1))`, the empty list, with
/// `roles` hooked.
fn empty_list_backend(roles: &[&str]) -> Backend {
    Backend::new(
        &hooked(BUILDS_AN_EMPTY_LIST, roles),
        "M",
        BackendOptions::DEFAULT,
    )
    .unwrap()
}

fn start() -> Pattern {
    parse_pattern("Lbla{}()").unwrap()
}

/// The reported state of each search form's JSON, from `a`, of the text with `roles` hooked:
/// `search`, `searchPaths`, `searchPattern` and `searchPatternPaths`.
fn every_search_form(roles: &[&str]) -> Vec<(&'static str, Value)> {
    let target = parse_pattern("X:SortS{}").unwrap();
    let parse = |text: String| serde_json::from_str::<Value>(&text).unwrap();
    let mut forms = Vec::new();
    let mut backend = empty_list_backend(roles);
    let json = parse(backend.search_json(SearchRequest::new(start())).unwrap());
    forms.push(("search", json["states"][0].clone()));
    let json = parse(
        backend
            .search_paths_json(SearchRequest::new(start()))
            .unwrap(),
    );
    forms.push(("searchPaths", json["witnesses"][0].clone()));
    let json = parse(
        backend
            .search_pattern_json(SearchPatternRequest::new(start(), target.clone()))
            .unwrap(),
    );
    forms.push(("searchPattern", json["matches"][0]["state"].clone()));
    let json = parse(
        backend
            .search_pattern_paths_json(SearchPatternRequest::new(start(), target))
            .unwrap(),
    );
    forms.push(("searchPatternPaths", json["matches"][0]["witness"].clone()));
    forms
}

/// A final of `search_kore` that holds the empty list where no symbol plays the unit carries the
/// mark `unwritable` (kk:t794-collection-sort-keys): its KORE is the text the same final has
/// where the unit is played, `wrap(dot())`, which there states the empty list and here applies
/// the plain symbol `Lbldot`, so the text alone states another value. Where the unit is played,
/// the same final carries no mark: the cause of the mark is the unplayed role alone.
#[test]
fn a_searchs_final_holding_an_unwritable_list_is_marked() {
    let search = |roles: &[&str]| -> KoreSearchResponse {
        empty_list_backend(roles)
            .search_kore(SearchRequest::new(start()))
            .unwrap()
    };
    let unwritable = search(UNIT_UNPLAYED);
    let written = search(EVERY_ROLE);
    assert_eq!(unwritable.states.len(), 1, "{unwritable:?}");
    assert_eq!(written.states.len(), 1, "{written:?}");
    assert_eq!(
        unwritable.states[0].unwritable,
        Some(UnwritableOutput {
            sort: "SortL{}".to_owned(),
            role: CollectionRoleOutput::Unit,
            entry: "kk:t794-collection-sort-keys".to_owned(),
        })
    );
    assert_eq!(written.states[0].unwritable, None);
    assert_eq!(
        printed(&[unwritable.states[0].state.clone()]),
        printed(&[written.states[0].state.clone()])
    );
}

/// Every search form's JSON marks the reported state that holds the unwritable empty list with
/// `unwritable: {sort, role, entry}`, and writes no `unwritable` key for the same state where
/// the unit is played; the state's KORE is the same in both.
#[test]
fn every_search_forms_json_marks_a_state_holding_an_unwritable_list() {
    let mark = json!({
        "sort": "SortL{}",
        "role": "unit",
        "entry": "kk:t794-collection-sort-keys",
    });
    let unwritable = every_search_form(UNIT_UNPLAYED);
    let written = every_search_form(EVERY_ROLE);
    assert_eq!(unwritable.len(), written.len());
    for ((form, marked), (_, plain)) in unwritable.iter().zip(&written) {
        assert_eq!(marked["unwritable"], mark, "{form}: {marked}");
        assert!(plain.get("unwritable").is_none(), "{form}: {plain}");
        assert!(!plain["state"].is_null(), "{form}: {plain}");
        assert_eq!(marked["state"], plain["state"], "{form}");
    }
}

/// `Backend::run_cli`, the run of `krun` and `kore-exec`, from `a` on the text whose run ends at
/// the empty list, with `roles` hooked, as a search where `search`, else as an execution.
fn run_driver(
    roles: &[&str],
    search: Option<k_rust::backend::execution::SearchRunOptions>,
) -> Result<k_rust::backend::execution::BackendRunOutput, Box<dyn std::error::Error>> {
    use k_rust::backend::execution::BackendRunOptions;
    use k_rust_backend::{rewrite::ExecutionMode, simplify::DEFAULT_MAX_SIMPLIFICATION_ITERATIONS};
    let mut backend = empty_list_backend(roles);
    let (initial, request_literals) = backend.internalize_executable(None, &start()).unwrap();
    let function_symbols = backend
        .select_definition(None)
        .unwrap()
        .function_symbol_names();
    backend.run_cli(
        None,
        initial,
        BackendRunOptions {
            depth: u64::MAX,
            max_simplification_iterations: DEFAULT_MAX_SIMPLIFICATION_ITERATIONS,
            breadth_limit: None,
            execute_to_branch: false,
            cut_point_rules: Default::default(),
            terminal_rules: Default::default(),
            strategy: ExecutionMode::Any,
            search,
            match_target: None,
            function_symbols,
            stop_leaves: None,
            step_timeout: None,
            moving_average_timeout: false,
            capture_stdout: false,
            execution_input: None,
            request_literals,
            start_readings: Vec::new(),
            reading_mode: Default::default(),
            named_readings: Default::default(),
            text: Default::default(),
        },
    )
}

/// `krun`'s and `kore-exec`'s search (`Backend::run_cli`) prints one pattern, which has no place
/// for the mark, so a search whose match holds the unwritable empty list is refused, naming the
/// sort, the role and the entry; where the unit is played, the same search prints its result.
#[test]
fn the_run_drivers_search_refuses_a_match_holding_an_unwritable_list() {
    use k_rust::backend::execution::SearchRunOptions;
    use k_rust_backend::search::SearchType;
    let run = |roles: &[&str]| {
        run_driver(
            roles,
            Some(SearchRunOptions {
                search_type: SearchType::Final,
                pattern: None,
                bound: None,
            }),
        )
    };
    let Err(error) = run(UNIT_UNPLAYED) else {
        panic!("the search of the unwritable list printed its result");
    };
    let error = error.to_string();
    for part in ["SortL{}", "unit", "kk:t794-collection-sort-keys"] {
        assert!(error.contains(part), "{error}");
    }
    if let Err(error) = run(EVERY_ROLE) {
        panic!("the search of the written list is refused: {error}");
    }
}

/// The mark of a state holding the empty list where no symbol plays the unit.
fn unit_mark() -> UnwritableOutput {
    UnwritableOutput {
        sort: "SortL{}".to_owned(),
        role: CollectionRoleOutput::Unit,
        entry: "kk:t794-collection-sort-keys".to_owned(),
    }
}

/// The final of `execute_kore` and of `execute_kore_held` that holds the empty list where no
/// symbol plays the unit carries the mark `unwritable` (kk:t794-collection-sort-keys), and the
/// same final where the unit is played carries none, its KORE the same text: the cause of the
/// mark is the unplayed role alone.
#[test]
fn an_executes_final_holding_an_unwritable_list_is_marked() {
    let execute = |roles: &[&str]| -> KoreExecutionResult {
        empty_list_backend(roles)
            .execute_kore(ExecuteRequest::new(start()))
            .unwrap()
    };
    let held = |roles: &[&str]| -> HeldExecutionResult {
        empty_list_backend(roles)
            .execute_kore_held(
                ExecuteRequest::new(start()),
                ProbeRules::default(),
                InProcess::default(),
            )
            .unwrap()
    };
    let unwritable = execute(UNIT_UNPLAYED);
    let written = execute(EVERY_ROLE);
    assert_eq!(unwritable.leaves.len(), 1, "{unwritable:?}");
    assert_eq!(written.leaves.len(), 1, "{written:?}");
    assert_eq!(unwritable.leaves[0].unwritable, Some(unit_mark()));
    assert_eq!(written.leaves[0].unwritable, None);
    assert_eq!(
        printed(&[unwritable.leaves[0].state.clone()]),
        printed(&[written.leaves[0].state.clone()])
    );
    let unwritable = held(UNIT_UNPLAYED);
    let written = held(EVERY_ROLE);
    assert_eq!(unwritable.leaves.len(), 1);
    assert_eq!(written.leaves.len(), 1);
    assert_eq!(unwritable.leaves[0].unwritable, Some(unit_mark()));
    assert_eq!(written.leaves[0].unwritable, None);
}

/// `BUILDS_AN_EMPTY_LIST` with the label `mk`, so that a request can stop before it.
const BUILDS_AN_EMPTY_LIST_AS_MK: &str = r#"axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lbla{}(), \top{SortS{}}()), Lblwrap{}(Lblmake{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("1")))) [label{}("mk")]"#;

/// The state that holds the empty list in each execute form's JSON, from `a`, of the text with
/// `roles` hooked: the final of `execute` and of `executeObserved`, and the candidate of a
/// `cut-point` leaf that stops before the rule that builds the list.
fn every_execute_form(roles: &[&str]) -> Vec<(&'static str, Value)> {
    let parse = |text: String| serde_json::from_str::<Value>(&text).unwrap();
    let mut forms = Vec::new();
    let mut backend = empty_list_backend(roles);
    let json = parse(backend.execute_json(ExecuteRequest::new(start())).unwrap());
    forms.push(("execute", json["leaves"][0].clone()));
    let json = parse(
        backend
            .execute_observed_json(ObservedRequest {
                request: ExecuteRequest::new(start()),
                rules: None,
            })
            .unwrap(),
    );
    forms.push(("executeObserved", json["leaves"][0].clone()));
    let mut backend = Backend::new(
        &hooked(BUILDS_AN_EMPTY_LIST_AS_MK, roles),
        "M",
        BackendOptions::DEFAULT,
    )
    .unwrap();
    let json = parse(
        backend
            .execute_json(ExecuteRequest {
                cut_point_rules: vec!["mk".to_owned()],
                ..ExecuteRequest::new(start())
            })
            .unwrap(),
    );
    assert_eq!(json["leaves"][0]["reason"], "cut-point", "{json}");
    forms.push((
        "execute cut-point candidate",
        json["leaves"][0]["candidates"][0].clone(),
    ));
    forms
}

/// Every execute form's JSON marks the state that holds the unwritable empty list with
/// `unwritable: {sort, role, entry}`, and writes no `unwritable` key for the same state where
/// the unit is played; the state's KORE is the same in both.
#[test]
fn every_execute_forms_json_marks_a_state_holding_an_unwritable_list() {
    let mark = serde_json::to_value(unit_mark()).unwrap();
    let unwritable = every_execute_form(UNIT_UNPLAYED);
    let written = every_execute_form(EVERY_ROLE);
    assert_eq!(unwritable.len(), written.len());
    for ((form, marked), (_, plain)) in unwritable.iter().zip(&written) {
        assert_eq!(marked["unwritable"], mark, "{form}: {marked}");
        assert!(plain.get("unwritable").is_none(), "{form}: {plain}");
        assert!(!plain["state"].is_null(), "{form}: {plain}");
        assert_eq!(marked["state"], plain["state"], "{form}");
    }
}

/// `krun`'s and `kore-exec`'s execution (`Backend::run_cli` without a search) prints the finals
/// as one pattern, which has no place for the mark, so a run whose final holds the unwritable
/// empty list is refused, naming the sort, the role and the entry; where the unit is played,
/// the same run prints its final.
#[test]
fn the_run_drivers_execution_refuses_a_final_holding_an_unwritable_list() {
    let Err(error) = run_driver(UNIT_UNPLAYED, None) else {
        panic!("the execution of the unwritable list printed its final");
    };
    let error = error.to_string();
    for part in [
        "an execution final",
        "SortL{}",
        "unit",
        "kk:t794-collection-sort-keys",
    ] {
        assert!(error.contains(part), "{error}");
    }
    if let Err(error) = run_driver(EVERY_ROLE, None) {
        panic!("the execution of the written list is refused: {error}");
    }
}

/// A probe that latches at every point it is asked and converts each mark it is told of with
/// [`KoreExecutionMark::of`] and [`HeldExecutionMark::held`], as a caller whose request may end
/// without a result keeps its marks.
#[derive(Default)]
struct LatchingProbe {
    marks: Vec<KoreExecutionMark>,
    held: Vec<HeldExecutionMark>,
}

impl Probe for LatchingProbe {
    fn observe(&mut self, _: &ProbeArrival<'_>) -> ProbeDecision {
        ProbeDecision::Latch("latched".to_owned())
    }

    fn ended(&mut self, _: &ProbeLeaf<'_>) {}

    fn latched(&mut self, mark: &ProbeMark) {
        self.marks
            .push(KoreExecutionMark::of(mark, false, false).unwrap());
        self.held
            .push(HeldExecutionMark::held(mark, false, false).unwrap());
    }
}

/// The marks of a probe that latches after `mk`, the step that builds the empty list, from `a`
/// on the text with `roles` hooked: the result's, and those the probe converted when it was
/// told of them.
fn latched_marks(roles: &[&str]) -> (KoreExecutionResult, LatchingProbe) {
    let mut backend = Backend::new(
        &hooked(BUILDS_AN_EMPTY_LIST_AS_MK, roles),
        "M",
        BackendOptions::DEFAULT,
    )
    .unwrap();
    let mut probe = LatchingProbe::default();
    let result = backend
        .execute_kore_with_probe(
            ExecuteRequest::new(start()),
            ProbeRules {
                before: Default::default(),
                after: ["mk".to_owned()].into(),
            },
            InProcess {
                probe: Some(&mut probe),
                ..InProcess::default()
            },
        )
        .unwrap();
    (result, probe)
}

/// A mark made after `mk` observes the successor that holds the empty list: converted inside the
/// probe's `latched` callback by `ExecutionMark::of` and `ExecutionMark::held`, which are given no
/// definition, its leaf and its listed leaves carry the mark `unwritable` where no symbol plays
/// the unit, as the result's own mark does, and none where the unit is played, the leaf's KORE
/// the same text in both: the cause of the mark is the unplayed role alone.
#[test]
fn a_probes_mark_converted_in_its_callback_marks_an_unwritable_list() {
    let (result, probe) = latched_marks(UNIT_UNPLAYED);
    let [mark] = probe.marks.as_slice() else {
        panic!("one mark: {:?}", probe.marks);
    };
    // The conversion in the callback is the result's own: the same JSON, marks included.
    assert_eq!(
        serde_json::to_value(&result.marks).unwrap(),
        serde_json::to_value(&probe.marks).unwrap()
    );
    assert_eq!(mark.leaf.unwritable, Some(unit_mark()), "{mark:?}");
    assert!(!mark.leaves.is_empty());
    for leaf in &mark.leaves {
        assert_eq!(leaf.unwritable, Some(unit_mark()), "{leaf:?}");
    }
    let [held] = probe.held.as_slice() else {
        panic!("one held mark");
    };
    assert_eq!(held.leaf.unwritable, Some(unit_mark()));
    assert!(
        held.leaves
            .iter()
            .all(|leaf| leaf.unwritable == Some(unit_mark()))
    );

    let (written_result, written) = latched_marks(EVERY_ROLE);
    let [written_mark] = written.marks.as_slice() else {
        panic!("one mark: {:?}", written.marks);
    };
    assert_eq!(
        serde_json::to_value(&written_result.marks).unwrap(),
        serde_json::to_value(&written.marks).unwrap()
    );
    assert_eq!(written_mark.leaf.unwritable, None);
    let unmarked = |leaf: &k_rust::backend::KoreExecutionLeaf| leaf.unwritable.is_none();
    assert!(written_mark.leaves.iter().all(unmarked));
    assert!(
        written
            .held
            .iter()
            .all(|held| held.leaf.unwritable.is_none())
    );
    assert_eq!(
        printed(std::slice::from_ref(&mark.leaf.state)),
        printed(std::slice::from_ref(&written_mark.leaf.state))
    );
}

/// An observation event's kind and the marks of its `before` and `after`.
type EventMarks = (
    &'static str,
    Option<UnwritableOutput>,
    Option<UnwritableOutput>,
);

/// The kind and the `before` and `after` marks of each transition and evaluation event `events`
/// holds, in order.
fn observed_marks(events: &[ObservationEventOutput<Pattern>]) -> Vec<EventMarks> {
    events
        .iter()
        .filter_map(|event| match event {
            ObservationEventOutput::Transition {
                before_unwritable,
                after_unwritable,
                ..
            } => Some((
                "transition",
                before_unwritable.clone(),
                after_unwritable.clone(),
            )),
            ObservationEventOutput::Evaluation {
                before_unwritable,
                after_unwritable,
                ..
            } => Some((
                "evaluation",
                before_unwritable.clone(),
                after_unwritable.clone(),
            )),
            ObservationEventOutput::Uncommitted { .. } => None,
        })
        .collect()
}

/// `BUILDS_AN_EMPTY_LIST` and a rule that drops the list: `a => wrap(make(0, 1))` and
/// `wrap(L) => b`, so the run passes through the empty list and ends at `b`.
const BUILDS_AND_DROPS_AN_EMPTY_LIST: &str = r#"axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lbla{}(), \top{SortS{}}()), Lblwrap{}(Lblmake{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("1")))) []
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lblwrap{}(VarL:SortL{}), \top{SortS{}}()), Lblb{}()) []"#;

/// A backend of the text whose run from `a` passes through `wrap(make(0, 1))`, the empty list,
/// and ends at `b`, with `roles` hooked.
fn passes_an_empty_list_backend(roles: &[&str]) -> Backend {
    Backend::new(
        &hooked(BUILDS_AND_DROPS_AN_EMPTY_LIST, roles),
        "M",
        BackendOptions::DEFAULT,
    )
    .unwrap()
}

/// An observed run `a => wrap(make(0, 1)) => b` passes through the empty list: the evaluation
/// that normalizes `make(0, 1)` to it carries the mark on its `after` (`afterUnwritable`) where
/// no symbol plays the unit, and the transition `wrap(L) => b` on its `before`
/// (`beforeUnwritable`); the transition from `a` leaves `wrap(make(0, 1))`, an application of
/// the hooked `make`, which states its value, and carries none, as the final `b` does. Where the
/// unit is played, no event carries a mark, the events' states the same text. The KORE form, the
/// JSON form and an observed search's state mark them alike.
#[test]
fn an_observation_events_state_holding_an_unwritable_list_is_marked() {
    let observed = |roles: &[&str]| -> KoreExecutionResult {
        passes_an_empty_list_backend(roles)
            .execute_observed_kore(ObservedRequest {
                request: ExecuteRequest::new(start()),
                rules: None,
            })
            .unwrap()
    };
    let unwritable = observed(UNIT_UNPLAYED);
    let written = observed(EVERY_ROLE);
    assert_eq!(unwritable.leaves.len(), 1);
    assert_eq!(unwritable.leaves[0].unwritable, None);
    let marks = observed_marks(&unwritable.leaves[0].observations);
    let transitions: Vec<_> = marks
        .iter()
        .filter(|(kind, _, _)| *kind == "transition")
        .collect();
    assert_eq!(
        transitions,
        [
            &("transition", None, None),
            &("transition", Some(unit_mark()), None)
        ],
        "{marks:?}"
    );
    assert!(
        marks
            .iter()
            .any(|(kind, _, after)| *kind == "evaluation" && *after == Some(unit_mark())),
        "{marks:?}"
    );
    let plain = observed_marks(&written.leaves[0].observations);
    assert_eq!(plain.len(), marks.len());
    assert!(
        plain
            .iter()
            .all(|(_, before, after)| before.is_none() && after.is_none()),
        "{plain:?}"
    );
    let state = |events: &[ObservationEventOutput<Pattern>]| {
        events
            .iter()
            .filter_map(|event| match event {
                ObservationEventOutput::Transition { before, .. } => Some(before.clone()),
                ObservationEventOutput::Evaluation { .. }
                | ObservationEventOutput::Uncommitted { .. } => None,
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        printed(&state(&unwritable.leaves[0].observations)),
        printed(&state(&written.leaves[0].observations))
    );

    let parse = |text: String| serde_json::from_str::<Value>(&text).unwrap();
    let json = |roles: &[&str]| {
        let mut backend = passes_an_empty_list_backend(roles);
        let execute = parse(
            backend
                .execute_observed_json(ObservedRequest {
                    request: ExecuteRequest::new(start()),
                    rules: None,
                })
                .unwrap(),
        );
        let search = parse(
            backend
                .search_observed_json(ObservedRequest {
                    request: SearchRequest::new(start()),
                    rules: None,
                })
                .unwrap(),
        );
        [
            execute["leaves"][0]["observations"].clone(),
            search["states"][0]["observations"].clone(),
        ]
    };
    let mark = serde_json::to_value(unit_mark()).unwrap();
    for (events, plain) in json(UNIT_UNPLAYED).iter().zip(json(EVERY_ROLE)) {
        let transitions: Vec<_> = events
            .as_array()
            .unwrap()
            .iter()
            .filter(|event| event["kind"] == "transition")
            .collect();
        assert_eq!(transitions.len(), 2, "{events}");
        assert!(transitions[0].get("beforeUnwritable").is_none(), "{events}");
        assert_eq!(transitions[1]["beforeUnwritable"], mark, "{events}");
        assert!(
            events
                .as_array()
                .unwrap()
                .iter()
                .any(|event| event["kind"] == "evaluation" && event["afterUnwritable"] == mark),
            "{events}"
        );
        for event in plain.as_array().unwrap() {
            assert!(event.get("afterUnwritable").is_none(), "{plain}");
            assert!(event.get("beforeUnwritable").is_none(), "{plain}");
        }
    }
}

/// An execution from `a` on the text with `roles` hooked that matches its states against
/// `wrap(X)`, also as the one-step chain `wrap(X)`.
fn matched_wrap(roles: &[&str]) -> KoreExecutionResult {
    let pattern = parse_pattern("Lblwrap{}(VarX:SortL{})").unwrap();
    empty_list_backend(roles)
        .execute_kore(ExecuteRequest {
            match_states: Some(StateMatchRequest {
                pattern: pattern.clone(),
                proof_agreement: false,
                chain: Some(ChainRequest {
                    steps: vec![ChainStepRequest {
                        pattern,
                        imports: Vec::new(),
                        exports: Vec::new(),
                        unless: None,
                    }],
                    partial_cap: 256,
                }),
            }),
            ..ExecuteRequest::new(start())
        })
        .unwrap()
}

/// The state that reaches `wrap(X)` holds the empty list: where no symbol plays the unit, the
/// reach carries the mark `unwritable`, and so do the chain completion's step, for its state and
/// for its binding of `X` to the empty list (`bindingsUnwritable`). Where the unit is played,
/// none carries a mark, the states and the binding the same text.
#[test]
fn a_state_match_and_a_chain_step_holding_an_unwritable_list_are_marked() {
    let unwritable = matched_wrap(UNIT_UNPLAYED);
    let written = matched_wrap(EVERY_ROLE);
    let matches = unwritable.state_matches.as_ref().unwrap();
    let plain = written.state_matches.as_ref().unwrap();
    let reach = matches.first_clean_reach.as_ref().unwrap();
    let plain_reach = plain.first_clean_reach.as_ref().unwrap();
    assert_eq!(reach.unwritable, Some(unit_mark()));
    assert_eq!(plain_reach.unwritable, None);
    assert_eq!(
        printed(std::slice::from_ref(&reach.state)),
        printed(std::slice::from_ref(&plain_reach.state))
    );
    let first_step = |found: &k_rust::backend::StateMatchesOutput<Pattern>| {
        let chain = found.chain.as_ref().unwrap();
        chain.first_clean_completion.as_ref().unwrap().steps[0].clone()
    };
    let step = first_step(matches);
    let plain_step = first_step(plain);
    assert_eq!(step.unwritable, Some(unit_mark()));
    assert_eq!(step.bindings_unwritable, Some(unit_mark()), "{step:?}");
    assert_eq!(plain_step.unwritable, None);
    assert_eq!(plain_step.bindings_unwritable, None);
    assert_eq!(step.bindings.len(), 1, "{step:?}");
    assert_eq!(
        printed(&[step.bindings[0].value.clone()]),
        printed(&[plain_step.bindings[0].value.clone()])
    );
    let json = serde_json::to_value(&unwritable).unwrap();
    let mark = serde_json::to_value(unit_mark()).unwrap();
    assert_eq!(json["stateMatches"]["firstCleanReach"]["unwritable"], mark);
    let step = &json["stateMatches"]["chain"]["firstCleanCompletion"]["steps"][0];
    assert_eq!(step["unwritable"], mark);
    assert_eq!(step["bindingsUnwritable"], mark);
    let plain = serde_json::to_value(&written).unwrap();
    assert!(
        plain["stateMatches"]["firstCleanReach"]
            .get("unwritable")
            .is_none()
    );
    let plain_step = &plain["stateMatches"]["chain"]["firstCleanCompletion"]["steps"][0];
    assert!(plain_step.get("unwritable").is_none());
    assert!(plain_step.get("bindingsUnwritable").is_none());
}

/// A rewrite axiom whose left side is a bare application, as every rewrite axiom of the
/// catalogue's hand-written texts is, denotes the left side `\and(L, \top)`: `L` and `\and(L,
/// \top)` have the same instances, since `\top` holds of every element. So the bare text answers
/// the finals of `WRAPPED_LEFT`, the same rule written with the conjunction, and neither is
/// unsupported or refused. The finals are a default run's, which reads `one-value` of the `b`
/// the rule wrote; a strict run of either stops at that count ([`assert_stops_at_end_count`]).
#[test]
fn a_bare_left_side_answers_the_finals_of_its_conjunction_with_top() {
    let (strict, bare) = strict_and_default(BARE_LEFT, "M", "Lbla{}()");
    match &bare.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(printed(finals), [compact("Lblb{}()")]);
        }
        other => panic!("{other:?}"),
    }
    assert_eq!(bare.readings, [ONE_VALUE]);
    let (wrapped_strict, wrapped) = strict_and_default(WRAPPED_LEFT, "M", "Lbla{}()");
    assert_eq!(bare, wrapped);
    assert_stops_at_end_count(&strict, VALUE_COUNT, "bare strict");
    assert_eq!(strict, wrapped_strict);
}

// A plain constant, whose definedness no sentence states: it may denote no element, one or
// several. `SortS`'s constructor `Lbls`, which no sentence applies, keeps it infinite under
// kk:t396-ctor-attribute-alone's default no junk (no no-junk sentence is written): without it
// the default confines `SortS` to `Lblb`'s elements, and `Lbla`, no generator, which the start
// applies, refuses first (AUDIT396-5), which is incidental to the pins reading this text.
const PLAIN_START: &str = r"
[]
module M
  sort SortS{} []
  symbol Lbla{}() : SortS{} []
  symbol Lblb{}() : SortS{} [constructor{}()]
  symbol Lbls{}(SortS{}) : SortS{} [constructor{}()]
endmodule []
";

// [`PLAIN_START`] with the rule `a => b` (and `Lbls`, for the same reason).
const PLAIN_START_STEPS: &str = r"
[]
module M
  sort SortS{} []
  symbol Lbla{}() : SortS{} []
  symbol Lblb{}() : SortS{} [constructor{}()]
  symbol Lbls{}(SortS{}) : SortS{} [constructor{}()]
  axiom{} \rewrites{SortS{}} (Lbla{}(), Lblb{}()) []
endmodule []
";

// A plain constant of `SortB` and a rule that matches an injection along no stated subsort, which
// the load does not take: whether `Lblb{}()` is in the image of `inj{SortA{}, SortB{}}` no sentence
// states (kk:t413-inj-no-subsort-pair [ruling] (2), (3)). `Lbls` keeps `SortB` infinite under
// kk:t396-ctor-attribute-alone's default no junk, as in [`PLAIN_START`] (AUDIT396-5).
const PLAIN_START_UNTAKEN_RULE: &str = r"
[]
module M
  sort SortA{} []
  sort SortB{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol Lblb{}() : SortB{} []
  symbol Lblc{}() : SortB{} [constructor{}()]
  symbol Lbls{}(SortB{}) : SortB{} [constructor{}()]
  axiom{} \rewrites{SortB{}}(inj{SortA{}, SortB{}}(X:SortA{}), Lblc{}()) []
endmodule []
";

/// In a theory that states no rewrite axiom a start is final, whatever it denotes: no state has
/// a successor (kk:t02-step-successors), so the final states reached from `Lbla{}()` are exactly
/// the states it denotes, none, one or several, and the end is `{Lbla{}()}` in every model,
/// although no sentence decides `Lbla{}()`'s definedness. Strict and default runs answer it, and
/// take no reading. The contrasts still answer that the definedness is undecided: the same start
/// stepped to `Lblb{}()`, which denotes one element where `Lbla{}()` may denote none; and a start
/// at no step under a rule the load does not take, where that no rule rewrites it is more than
/// the theory states. The first is a default run's, which reads `one-value` of the `b` the rule
/// wrote; a strict run stops at that count before it ([`assert_stops_at_end_count`]). The second
/// asks no count, in either mode.
#[test]
fn a_start_of_a_theory_with_no_rewrite_is_its_own_end_whatever_it_denotes() {
    for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
        let record = direct_record(PLAIN_START, "M", "Lbla{}()", BUDGET, mode).unwrap();
        match &record.answer {
            DirectAnswer::Finals(finals) => assert_eq!(printed(finals), [compact("Lbla{}()")]),
            other => panic!("{other:?}"),
        }
        assert!(record.readings.is_empty(), "{:?}", record.readings);
    }
    let undecided = |record: &DirectRecord| match &record.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::UNDECIDED, "{cause}");
        }
        other => panic!("{other:?}"),
    };
    let (strict, default) = strict_and_default(PLAIN_START_STEPS, "M", "Lbla{}()");
    undecided(&default);
    assert_eq!(default.readings, [ONE_VALUE]);
    assert_stops_at_end_count(&strict, VALUE_COUNT, "steps strict");
    let (strict, default) = strict_and_default(PLAIN_START_UNTAKEN_RULE, "M", "Lblb{}()");
    for record in [&strict, &default] {
        undecided(record);
        assert!(record.readings.is_empty(), "{:?}", record.readings);
    }
}

/// kk:t413-inj-no-subsort-pair: `inj` applied at `SortA{}, SortB{}` and at `SortA{}, SortA{}`
/// with no subsort sentence, in two unattributed `\equals` axioms, and no rewrite axiom. The text
/// is valid and has a meaning, so krust may not refuse it as having none ([ruling] (4)); its
/// ruled end is `finals {Lbla{}()}` ([ruling.kore.end]), which is krust's target. Today the load
/// reads neither axiom (no rewrite, no equation under an implication, no sentence its attributes
/// give a role), so the run answers that it does not read that axiom's form. The same text
/// without the two axioms answers the ruled end: the start's undecided definedness is no reason
/// in a theory with no rewrite axiom.
#[test]
fn t413s_text_is_unsupported_at_its_unread_axioms_never_refused() {
    let document = catalogue().join("texts/t413-inj-no-subsort-pair/kore-k.toml");
    let (text, start, module) = case_inputs(&document);
    for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
        let record = direct_record(&text, &module, &start, BUDGET, mode).unwrap();
        match &record.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, tickets::AXIOM, "{cause}");
                assert!(
                    cause.starts_with("the load refuses the text: unsupported: the axiom at ")
                        && cause.contains(", an \\equals, ")
                        && cause.contains("krust-theory-sentence-unread"),
                    "{cause}"
                );
            }
            other => panic!("{other:?}"),
        }
        assert!(record.readings.is_empty(), "{:?}", record.readings);
    }
    let without_axioms = r"
[]
module T413-INJ-NO-SUBSORT-PAIR
  sort SortA{} []
  sort SortB{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol Lbla{}() : SortA{} []
  symbol Lblb{}() : SortB{} []
endmodule []
";
    match answer(without_axioms, &module, &start) {
        DirectAnswer::Finals(finals) => assert_eq!(printed(&finals), [compact("Lbla{}()")]),
        other => panic!("{other:?}"),
    }
}

/// A theory with a unit law inside one of `kore::unit_law::UnitFragment`'s fragments, whose run
/// meets no application of the law's symbol once the start is in the law's normal form, answers
/// the finals of that start, in either mode and resting on no reading: c97 (`plus(x, .E)` is
/// `x`, no rewrite axiom; the ground terms modulo the law are a model) and c98 (the same start,
/// then `x => .E`). The `.E` c98's rule writes is one element under both of
/// kk:t400-ctor-functional's readings, the unit law at `plus`, which that entry's test selects,
/// bounding it (its end.toml; `SymbolAttributes::one_element_by_unit_law`), so its end owes no
/// count. Each finals are end.toml's for a default-mode run ([`control_default_mode_finals`]).
///
/// c171 and c173 left this list when kk:t710-ctor-terms-finite was ruled (KRS kdfinfollow,
/// d6bbe66107): their ends are now open, finals under t710's `one-step` and no model under its
/// default `generated` ([`a_sort_whose_generators_build_no_finite_term_has_no_model_under_generated`]).
#[test]
fn a_unit_law_in_a_fragment_answers_the_finals_of_the_start_in_normal_form() {
    for control in ["c97-kerr-t100-unit", "c98-kerr-t100-unit-step"] {
        let end = control_default_mode_finals(control);
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let record = control_record(control, mode);
            match &record.answer {
                DirectAnswer::Finals(finals) => {
                    assert_eq!(printed(finals), end, "{control} {mode:?}");
                }
                other => panic!("{control} {mode:?}: {other:?}"),
            }
            assert!(
                record.readings.is_empty(),
                "{control} {mode:?}: {:?}",
                record.readings
            );
        }
    }
}

/// A sort with no hook, no domain values and no sort below it, each of whose generators (the
/// symbols that carry `constructor{}()` at it) takes an argument at such a sort, has no finite
/// term: under the no junk kk:t396-ctor-attribute-alone's default `constructors-unless-equated`
/// states beside kk:t710-ctor-terms-finite's default `generated` its carrier is empty, and no
/// carrier is (introduction-to-matching-logic.tex:704-707). So a default run answers
/// `nomodel("kk:t710-ctor-terms-finite")` before the search, recording both defaults, and a strict
/// run stops at the two points, recording neither: c2198 (`s(T) : T` alone), c171 and c173 (`c`
/// of `(S, S)` with a unit law, whose fragment's model is one of t710's `one-step` only) and c4882
/// (`fa(B) : A`, `gb(A) : B`, mutually). Each default end is end.toml's. (c1753, `k(S) : S`, is
/// refused by the load before the check: its equation `k(c) = g(c)` has no form the backend reads.)
/// A request naming `one-step`, under which c2198 has a model, is not applied (no code path of
/// krust's takes that reading, `NamedReadings::from_ids`), before this check. The contrasts, which differ only in a base, answer go's finals in either mode,
/// recording no t710 reading: c2199 (c2198's text with `z() : T`). (c2194, c2198's sort hooked
/// `BOOL.Bool`, is refused by the load before the check: a constructor at a hooked sort.)
#[test]
fn a_sort_whose_generators_build_no_finite_term_has_no_model_under_generated() {
    const T396: &str = "kk:t396-ctor-attribute-alone#constructors-unless-equated";
    const T710: &str = "kk:t710-ctor-terms-finite#generated";
    for control in [
        "c2198-finfollow-no-base-plain-sort",
        "c171-nomodel-t396-unit-near-miss",
        "c173-nomodel-unit-c-unvalued",
        "c4882-njnest-cycle-no-joint-base",
    ] {
        let default = control_record(control, ReadingModeArg::Default);
        match &default.answer {
            DirectAnswer::NoModel { entries, cause } => {
                assert_eq!(
                    entries,
                    &BTreeSet::from(["kk:t710-ctor-terms-finite"]),
                    "{control}: {cause}"
                );
                assert!(cause.contains("no finite term"), "{control}: {cause}");
            }
            other => panic!("{control} Default: {other:?}"),
        }
        assert_eq!(default.readings, [T396, T710], "{control}");
        let strict = control_record(control, ReadingModeArg::Strict);
        match &strict.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, tickets::STRICT_STOP, "{control}: {cause}");
                assert!(
                    cause.contains("constructor-attribute-meaning")
                        && cause.contains("constructor-terms-finite"),
                    "{control}: {cause}"
                );
            }
            other => panic!("{control} Strict: {other:?}"),
        }
        assert!(
            strict.readings.is_empty(),
            "{control}: {:?}",
            strict.readings
        );
    }
    let (text, start, module) = case_inputs(
        &catalogue().join("native/controls/c2198-finfollow-no-base-plain-sort/kore-k.toml"),
    );
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = direct_record_under(
            &text,
            &module,
            &start,
            BUDGET,
            mode,
            &["kk:t710-ctor-terms-finite#one-step"],
        )
        .unwrap();
        match &record.answer {
            DirectAnswer::CouldNotApply { points, .. } => {
                assert_eq!(
                    *points,
                    OpenPointNames::One("constructor-terms-finite".to_owned()),
                    "{mode:?}"
                );
            }
            other => panic!("one-step {mode:?}: {other:?}"),
        }
    }
    for control in ["c2199-finfollow-base-plain-sort"] {
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let record = control_record(control, mode);
            match &record.answer {
                DirectAnswer::Finals(finals) => {
                    assert_eq!(
                        printed(finals),
                        [compact("Lblgo{}()")],
                        "{control} {mode:?}"
                    );
                }
                other => panic!("{control} {mode:?}: {other:?}"),
            }
            assert!(
                !record
                    .readings
                    .iter()
                    .any(|reading| reading.starts_with("kk:t710")),
                "{control} {mode:?}: {:?}",
                record.readings
            );
        }
    }
}

/// PARPROBE-K (KRS's PARPROBE (B), c5410..c5414): a sort-parametric symbol that carries
/// `constructor{}()` is a generator at each of its instances whose result sort is the sort
/// (kk:t396-ctor-attribute-alone (14) read at the instances; KCore's ruling of 2026-12-05 on
/// PARPROBE, edge (b)), beside `s(S) : S`. Measured 2026-12-05 before the fix, `kore-exec`
/// answered `{go}` in both modes at all five (the direct record shares its no-model check,
/// `theory_no_model`, and was not measured apart): c5413 (`h{Q}(Q) : Q`, whose one
/// instance at S takes S) and c5414 (`h{Q}(Q, S) : S`, taking S at every instance) were WRONG
/// VALUES, the no-base reader returning nothing at a constructor at a sort variable and grounding
/// a sort-parametric constructor's result. Now both answer end.toml's `[default_end]`,
/// `nomodel("kk:t710-ctor-terms-finite")` recording both defaults, and a strict run stops at the
/// two points (its `[[end]]` is open on them). The bases keep `{go}` in both modes, end.toml's
/// end: c5410 (`h{Q}() : S`), c5411 (`h{Q}(Q) : S`, its instance at P a ground base) and c5412
/// (the family's `h{Q}(Q) : T`).
///
/// PARNOBASE's controls (c5420..c5423) read the same way, each end.toml's end: `h{Q}(Q) : Q`
/// adds no base, so c5421's X (the result of no other symbol, so S whose one `s` takes X) and
/// c5423's mutual T and U have none, `nomodel` by default and the strict stop; `h{Q}(P) : Q`
/// (c5420) and `h{Q, R}(R) : Q`, its R grounded by P (c5422), are bases at every sort, `{go}`.
///
/// Where the reader cannot enumerate the instances, it refuses in both modes, naming
/// `tickets::DECLARATION`: c5413's text beside an unhooked sort with parameters `L{E}`, each of
/// whose instances has the generator `h{L{E}}` the reader does not read.
#[test]
fn parprobe_sort_parametric_constructors_are_generators_at_each_instance() {
    const T396: &str = "kk:t396-ctor-attribute-alone#constructors-unless-equated";
    const T710: &str = "kk:t710-ctor-terms-finite#generated";
    for control in [
        "c5413-parprobe-no-base-var-result-nomodel",
        "c5414-parprobe-no-base-param-takes-sort-nomodel",
        "c5421-parnobase-var-result-plain-sort-nomodel",
        "c5423-parnobase-var-result-family-nomodel",
    ] {
        assert_eq!(
            control_open_entries(control),
            ["kk:t396-ctor-attribute-alone", "kk:t710-ctor-terms-finite"],
            "{control}"
        );
        let default = control_record(control, ReadingModeArg::Default);
        match &default.answer {
            DirectAnswer::NoModel { entries, cause } => {
                assert_eq!(
                    entries,
                    &BTreeSet::from(["kk:t710-ctor-terms-finite"]),
                    "{control}: {cause}"
                );
                assert!(
                    cause.contains("the sort Sort") && cause.contains("Lblh"),
                    "{control}: {cause}"
                );
            }
            other => panic!("{control} Default: {other:?}"),
        }
        assert_eq!(default.readings, [T396, T710], "{control}");
        let strict = control_record(control, ReadingModeArg::Strict);
        match &strict.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, tickets::STRICT_STOP, "{control}: {cause}");
                assert!(
                    cause.contains("constructor-attribute-meaning")
                        && cause.contains("constructor-terms-finite"),
                    "{control}: {cause}"
                );
            }
            other => panic!("{control} Strict: {other:?}"),
        }
        assert!(
            strict.readings.is_empty(),
            "{control}: {:?}",
            strict.readings
        );
    }
    for control in [
        "c5410-parprobe-no-base-param-nullary-value",
        "c5411-parprobe-no-base-param-arg-value",
        "c5412-parprobe-no-base-family-param-arg-value",
        "c5420-parnobase-var-result-base-value",
        "c5422-parnobase-var-result-unfixed-value",
    ] {
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let record = control_record(control, mode);
            match &record.answer {
                DirectAnswer::Finals(finals) => {
                    assert_eq!(
                        printed(finals),
                        control_finals(control),
                        "{control} {mode:?}"
                    );
                }
                other => panic!("{control} {mode:?}: {other:?}"),
            }
            assert!(
                record.readings.is_empty(),
                "{control} {mode:?}: {:?}",
                record.readings
            );
        }
    }
    let (text, start, module) = case_inputs(
        &catalogue().join("native/controls/c5413-parprobe-no-base-var-result-nomodel/kore-k.toml"),
    );
    let parametric = text.replacen(
        "  sort SortP{} []\n",
        "  sort SortP{} []\n  sort SortL{E} []\n",
        1,
    );
    assert_ne!(parametric, text, "the edit applies");
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = direct_record(&parametric, &module, &start, BUDGET, mode).unwrap();
        match &record.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, tickets::DECLARATION, "{mode:?}: {cause}");
                assert!(
                    cause.contains("Lblh") && cause.contains("SortL"),
                    "{mode:?}: {cause}"
                );
            }
            other => panic!("parametric {mode:?}: {other:?}"),
        }
        assert!(
            record.readings.is_empty(),
            "{mode:?}: {:?}",
            record.readings
        );
    }
}

/// c4924 (OVLCTRL): `check(Y, L(v, Y))` against r1's `check(X, X)` asks `Y = L(v, Y)`, a cycle
/// through `L`, a member of the overload family `{Q, L}` (closed under meets) whose sort `T`
/// writes no no junk. Refuting it rests on three facts, none written (KCore's ruling of
/// 2026-12-04): the no junk of `T`, kk:t396-ctor-attribute-alone's `constructors-unless-equated`;
/// its restriction to finite terms, kk:t710-ctor-terms-finite's `generated`; and `L`'s no
/// confusion, which no reading of t396 states of a member, kk:t407-overload-uncovered's
/// `overload-equal` (revised: each member injective in a family closed under meets). So the
/// default run answers `other` recording all three, and a strict run stops on them together.
/// Two records are known over-records left for a8's word, pinned here so that their removal
/// moves the pin: kk:t197's `overload-equal`, which the load lists for every constructor overload
/// (TODO(OVLREC-4924 a); the overload axiom is written and no step lifts through it), and
/// kk:t400's `one-value`, though every symbol writes its one-value sentence (TODO(OVLREC-4924 c)).
#[test]
fn a_cycle_through_an_overload_member_rests_on_no_junk_finiteness_and_the_members_no_confusion() {
    const CONTROL: &str = "c4924-ovlctrl-member-unwritten-cycle-conditioned";
    let default = control_record(CONTROL, ReadingModeArg::Default);
    match &default.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(printed(finals), [compact("Lblother{}()")]);
        }
        other => panic!("Default: {other:?}"),
    }
    assert_eq!(
        default.readings,
        [
            "kk:t197-overload-ctor#overload-equal",
            "kk:t396-ctor-attribute-alone#constructors-unless-equated",
            "kk:t400-ctor-functional#one-value",
            "kk:t407-overload-uncovered#overload-equal",
            "kk:t710-ctor-terms-finite#generated",
        ]
    );
    let strict = control_record(CONTROL, ReadingModeArg::Strict);
    match &strict.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::STRICT_STOP, "{cause}");
            for point in [
                "constructor-attribute-meaning",
                "overload-uncovered-arguments",
                "constructor-terms-finite",
            ] {
                assert!(cause.contains(point), "{point}: {cause}");
            }
        }
        other => panic!("Strict: {other:?}"),
    }
    assert!(strict.readings.is_empty(), "{:?}", strict.readings);
}

/// c5305 and c5307 (PAIRPROBE): whether `p(one, a)` and `p(one, b)` share an element, `p` the
/// least member of an overload family closed under meets at argument tuples that differ (`a`
/// apart from `b`), rests on kk:t407-overload-uncovered alone; c5305 asks it of r's left side,
/// c5307 of r's requires `X = p(one, a)`. Under the default reading `overload-equal` they share
/// none, r does not apply and the start is final (end.toml's `[default_end]`); the strict end is
/// open on the entry, so a strict run answers no value.
/// Before PHASEFACT the default run noted the reading outside every phase of the run (the debug
/// assertion of `path_facts`) and panicked.
///
/// Pinned as measured (2026-12-05), no wrong value:
/// - c5305 default: a conditioned list, the start where the two share no element and `fin` where
///   they share one, recording `overload-equal` (with t197's and t400's readings).
///   SOUND-IMPRECISE: each entry holds in every model, and under `overload-equal` the second
///   denotes nothing and the first's condition holds, which is the end's finals; the end writer
///   does not yet decide a written condition under a reading the run took (queued separately).
/// - c5305 strict: the strict stop at overload-uncovered-arguments, no reading: the end is open
///   on kk:t407-overload-uncovered.
/// - c5307 default: refused undecided at the match of r's requires, recording the readings the
///   run took before it. SOUND-IMPRECISE (no answer where the end is the start).
/// - c5307 strict: the strict stop at constructor-term-value-count (kk:t400-ctor-functional),
///   no reading. A non-value, but at a point the end does not rest on (every one value is
///   written): imprecise in which point it names.
///
/// The default readings are pinned exactly as measured: t197's `overload-equal` and t400's
/// `one-value` are recorded beside t407's, beyond the one reading end.toml's `[default_end]`
/// names. Id-set over-recording; a fix that drops them moves this pin knowingly.
#[test]
fn a_member_against_itself_at_apart_arguments_rests_on_overload_equal() {
    const C5305: &str = "c5305-pairprobe-member-self-rule-lhs-apart-arg";
    const C5307: &str = "c5307-pairprobe-member-self-requires-equals";
    let taken = [
        "kk:t197-overload-ctor#overload-equal",
        ONE_VALUE,
        "kk:t407-overload-uncovered#overload-equal",
    ];

    let default = control_record(C5305, ReadingModeArg::Default);
    match &default.answer {
        DirectAnswer::Finals(finals) => assert_eq!(
            printed(finals),
            [
                compact(
                    r"\and{SortTop{}}(check{}(p{}(one{}(), b{}())), \not{SortTop{}}(check{}(p{}(one{}(), a{}()))))",
                ),
                compact(
                    r"\and{SortTop{}}(fin{}(), \ceil{SortTop{}, SortTop{}}(\and{SortTop{}}(check{}(p{}(one{}(), a{}())), check{}(p{}(one{}(), b{}())))))",
                ),
            ]
        ),
        other => panic!("{C5305} default: {other:?}"),
    }
    assert_eq!(default.readings, taken, "{C5305}");

    let default = control_record(C5307, ReadingModeArg::Default);
    match &default.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::UNDECIDED, "{C5307}: {cause}");
            assert_eq!(cause, "an indeterminate step: match", "{C5307}");
        }
        other => panic!("{C5307} default: {other:?}"),
    }
    assert_eq!(default.readings, taken, "{C5307}");

    for (control, parameter) in [
        (C5305, "overload-uncovered-arguments"),
        (C5307, "constructor-term-value-count"),
    ] {
        let strict = control_record(control, ReadingModeArg::Strict);
        match &strict.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, tickets::STRICT_STOP, "{control}: {cause}");
                assert!(
                    cause.contains(&format!("strict stop at the parameter {parameter}")),
                    "{control}: {cause}"
                );
            }
            other => panic!("{control} strict: {other:?}"),
        }
        assert!(
            strict.readings.is_empty(),
            "{control}: {:?}",
            strict.readings
        );
    }
}

/// c7, c11, c15 and c77 (c11's text): `d => f(a)`, `f` written `function{}()`, whose equation
/// gives `f(a)` the value `b`. The rule writes `f(a)`, not `b`: the equation states `f(x) = b`
/// at each element `x` of `a`, and `function{}()` bounds `f(x)` to at most one element
/// (kk:t244-eq-many-valued-no-functional [ruling.kore] (5)), so `b` is one element under both of
/// kk:t400-ctor-functional's readings and the end `{b}` rests on no count. Each control's run
/// answers end.toml's finals in both modes, recording no reading.
///
/// c7's S has a no-junk sentence confining it to a, b, c and d, beside f, which is not covered (no
/// equation at c or d). Restored by NJONE-9 (KCore's demand route): f stands only in its own
/// equations, whose arguments are free generators' terms and whose two numbers (40 and 50, or
/// e's open one) are separated by disjoint arguments (kk:t12-eq-priority-owise), and in the
/// rewrite's right side; the run meets f only at a, where e gives b, so nothing demands a value of
/// f where nothing determines it.
#[test]
fn a_functions_value_the_rule_did_not_write_rests_on_no_count() {
    for control in [
        "c7-t425-disjoint",
        "c11-t210-tie-agrees",
        "c15-simplification-claim",
        "c77-dd-t03-unmet-applied",
    ] {
        let end = control_default_mode_finals(control);
        for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
            let record = control_record(control, mode);
            match &record.answer {
                DirectAnswer::Finals(finals) => {
                    assert_eq!(printed(finals), end, "{control} {mode:?}");
                }
                other => panic!("{control} {mode:?}: {other:?}"),
            }
            assert!(
                record.readings.is_empty(),
                "{control} {mode:?}: {:?}",
                record.readings
            );
        }
    }
}

/// kk:t100-ctor-unit's meeting (c) with `e` one element by kk:t400-ctor-functional's `one-value`
/// alone (`c` one way by a written sentence and unvalued, `x` and `r` apart): a default run
/// answers nomodel recording `one-value`, and a strict run stops at its point. `x`'s and `r`'s
/// elements are t400's existence alone (no one-value sentence of either is written), an
/// ingredient (`UnitNoModel::ingredient`) that t400, supplying only a value count, records and
/// does not name (t836 naming line, 2026-12-05; a8's OVLTOP-4d ruling 2 (i)): the set is t100's
/// and t836's, whose construct, a tie of apart values, the meeting is (ruling 2 (b)); before,
/// t400 was named beside t100.
#[test]
fn a_no_model_that_rests_on_t400s_one_value_records_it() {
    let text = "[]\nmodule M\n  sort SortS{} []\n  symbol Lble{}() : SortS{} []\n  \
         symbol Lblx{}() : SortS{} []\n  symbol Lblr{}() : SortS{} []\n  \
         symbol Lblc{}(SortS{}, SortS{}) : SortS{} [anywhere{}(), unit{}(Lble{}())]\n  \
         axiom{} \\not{SortS{}} (\\and{SortS{}} (Lblr{}(), Lblx{}())) []\n  \
         axiom{} \\implies{SortS{}} (\\and{SortS{}} (Lblc{}(X0:SortS{}, X1:SortS{}), \
         Lblc{}(Y0:SortS{}, Y1:SortS{})), Lblc{}(\\and{SortS{}} (Y0:SortS{}, X0:SortS{}), \
         \\and{SortS{}} (Y1:SortS{}, X1:SortS{}))) []\nendmodule []\n";
    let default = direct_record(text, "M", "Lblx{}()", BUDGET, ReadingModeArg::Default).unwrap();
    match &default.answer {
        DirectAnswer::NoModel { entries, .. } => {
            assert_eq!(
                entries,
                &BTreeSet::from(["kk:t100-ctor-unit", "kk:t836-written-facts-no-denotation"])
            );
        }
        other => panic!("{other:?}"),
    }
    assert_eq!(default.readings, ["kk:t400-ctor-functional#one-value"]);
    let strict = direct_record(text, "M", "Lblx{}()", BUDGET, ReadingModeArg::Strict).unwrap();
    match &strict.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::STRICT_STOP, "{cause}");
            assert!(cause.contains("constructor-term-value-count"), "{cause}");
        }
        other => panic!("{other:?}"),
    }
}

/// A unit law (kk:t100-ctor-unit [ruling.kore] (2)) beside facts that leave the theory no model
/// ((3)) answers `nomodel` of kk:t100-ctor-unit and kk:t836-written-facts-no-denotation, whose
/// construct the meeting is (a8's OVLTOP-4d ruling 2 (b)), before any search, as c106's end states,
/// recording the readings the derivation rests on (a8's ruling): c106 (the law, `plus` one way
/// by a written sentence that is no erratum, and `x`, which has a value, apart from `.E`) rests
/// on none, in either mode; c125 (`c` one way by kk:t396's constructors-for-sort, and valued, `r`
/// and `x` apart and valued; `r` by kk:t400's reader's test alone, which rests on neither of its
/// readings) and c170 (`c` and `e` apart by constructors-for-sort) rest on constructors-for-sort,
/// which is not the row's default; krust has no run that computes under it, so a request that
/// names it is not applied (`could not apply`). The default `constructors-unless-equated` states
/// no no confusion at `c`, whose unit law
/// has it on its left side (ruling a8, 2026-11-29), so a default run gives no nomodel of the law
/// there and records no constructors-for-sort (c125 answers kk:t710's no model instead, its `c`
/// building no finite term); c170 is then refused before the search, its law meeting a fact
/// that keeps the fragment's model out (whose end under
/// the default is `e`, beside `c` and `e` apart, which the fragment test still reads as
/// constructors-for-sort states it, the most facts any reading gives). A strict run
/// stops at the point (`KK-KRUST-E2-OPEN-SET`), the answer depending on the row. (c172, c170's
/// text beside a rule pair, is refused by the load before the check: its rules' priority `-1` is
/// a step krust does not compute.)
#[test]
fn a_unit_law_beside_facts_that_leave_no_model_answers_nomodel() {
    const T396: &str = "kk:t396-ctor-attribute-alone#constructors-for-sort";
    let inputs = |control: &str| {
        case_inputs(&catalogue().join(format!("native/controls/{control}/kore-k.toml")))
    };
    let nomodel =
        |control: &str, modes: &[ReadingModeArg], readings: &[&str], recorded: &[&str]| {
            let (text, start, module) = inputs(control);
            for &mode in modes {
                let record =
                    direct_record_under(&text, &module, &start, BUDGET, mode, readings).unwrap();
                match &record.answer {
                    DirectAnswer::NoModel { entries, cause } => {
                        assert_eq!(
                            entries,
                            &BTreeSet::from([
                                "kk:t100-ctor-unit",
                                "kk:t836-written-facts-no-denotation"
                            ]),
                            "{control} {mode:?}: {cause}"
                        );
                        assert!(cause.contains("no model"), "{control} {mode:?}: {cause}");
                    }
                    other => panic!("{control} {mode:?}: {other:?}"),
                }
                assert_eq!(record.readings, recorded, "{control} {mode:?}");
                let document = record.document().unwrap();
                let json = serde_json::to_value(&document).unwrap();
                assert_eq!(json["answer"], "nomodel", "{control} {mode:?}");
                // The set's entries, in `reasons`; `reason` is for refused, unsupported and
                // unwritable only.
                assert_eq!(
                    json["reasons"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|reason| reason["value"].as_str().unwrap())
                        .collect::<Vec<_>>(),
                    ["kk:t100-ctor-unit", "kk:t836-written-facts-no-denotation"],
                    "{control} {mode:?}"
                );
                assert!(json.get("reason").is_none(), "{control} {mode:?}");
                assert_eq!(
                    RecordDocument::from_json(&json.to_string()).unwrap(),
                    document,
                    "{control} {mode:?}"
                );
            }
        };
    let both = [ReadingModeArg::Strict, ReadingModeArg::Default];
    nomodel("c106-kerr-t100-b-swapped", &both, &[], &[]);
    for control in [
        "c125-kdefaults-t396-unit-one-way",
        "c170-nomodel-t396-unit-ctor",
    ] {
        let (text, start, module) = inputs(control);
        // No run of krust's computes under constructors-for-sort: the backend reads the
        // default, so a request that names it is not applied.
        for mode in both {
            let named = direct_record_under(&text, &module, &start, BUDGET, mode, &[T396]).unwrap();
            match &named.answer {
                DirectAnswer::CouldNotApply { points, .. } => {
                    assert_eq!(
                        *points,
                        OpenPointNames::One("constructor-attribute-meaning".to_owned()),
                        "{control} {mode:?}"
                    );
                }
                other => panic!("{control} {mode:?}: {other:?}"),
            }
        }
        // The default `constructors-unless-equated` states no no confusion at `c`, whose unit
        // law has it on its left side: no nomodel of the law, and constructors-for-sort not
        // recorded. c125's `c`, the one constructor of S, takes S, so beside the no junk the
        // default states its default end is kk:t710's no model (end.toml's [default_end];
        // [`a_sort_whose_generators_build_no_finite_term_has_no_model_under_generated`]); c170's
        // `e` carries `constructor{}()` too, a base.
        let default =
            direct_record(&text, &module, &start, BUDGET, ReadingModeArg::Default).unwrap();
        match (&default.answer, control) {
            (DirectAnswer::NoModel { entries, cause }, "c125-kdefaults-t396-unit-one-way") => {
                assert_eq!(
                    entries,
                    &BTreeSet::from(["kk:t710-ctor-terms-finite"]),
                    "{control}: {cause}"
                );
            }
            (DirectAnswer::Unsupported { ticket, cause }, "c170-nomodel-t396-unit-ctor") => {
                assert_eq!(*ticket, tickets::DECLARATION, "{control}: {cause}");
            }
            (other, _) => panic!("{control} Default: {other:?}"),
        }
        assert!(
            !default.readings.iter().any(|reading| reading == T396),
            "{control}: {:?}",
            default.readings
        );
        let record = direct_record(&text, &module, &start, BUDGET, ReadingModeArg::Strict).unwrap();
        match &record.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, tickets::STRICT_STOP, "{control}: {cause}");
                assert!(
                    cause.contains("constructor-attribute-meaning") && cause.contains(T396),
                    "{control}: {cause}"
                );
            }
            other => panic!("{control}: {other:?}"),
        }
        assert!(
            record.readings.is_empty(),
            "{control}: {:?}",
            record.readings
        );
    }
}

/// A theory with a symbol declared, unhooked, with `unit{}(e())` states its unit law
/// (kk:t100-ctor-unit [ruling.kore] (2)); where the no-model check finds nothing and the theory
/// lies outside the fragments, or its run may meet the law, it gives no finals in either mode,
/// naming the cause it can tell: c99 (`plus(x, x)` is in normal form and applies `plus`; kore.k's
/// KK-WAVE0-L3-UNSTATED) and c104 and c108 (a unit declared nowhere; KK-UNIT-UNDECLARED). The
/// contrasts answer finals: c100, the same sentences without the attribute, and c900, whose
/// `unit{}(..)` is a hooked list's. c103 and c107, kk:t100 (4)'s sentences under `axiom{R}`, are
/// decided by kk:t833-erratum-parametric-variant
/// ([`a_parametric_unit_variant_answers_its_no_model`]).
#[test]
fn a_theory_with_an_unread_unit_law_answers_no_finals() {
    for (control, names) in [
        (
            "c99-kerr-t100-unit-unruled",
            "normal form still applies Lblplus",
        ),
        ("c104-kerr-unit-undeclared", "KK-UNIT-UNDECLARED"),
        ("c108-kerr-unit-undeclared-step", "KK-UNIT-UNDECLARED"),
    ] {
        let document = catalogue().join(format!("native/controls/{control}/kore-k.toml"));
        let (text, start, module) = case_inputs(&document);
        for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
            match direct_record(&text, &module, &start, BUDGET, mode)
                .unwrap()
                .answer
            {
                DirectAnswer::Unsupported { ticket, cause } => {
                    assert_eq!(ticket, tickets::DECLARATION, "{control} {mode:?}: {cause}");
                    assert!(
                        cause.contains("unit") && cause.contains(names),
                        "{control} {mode:?}: {cause}"
                    );
                }
                other => panic!("{control} {mode:?}: {other:?}"),
            }
        }
    }
    for control in ["c100-kerr-t100-no-unit", "c900-cases3-t34-list-order"] {
        let document = catalogue().join(format!("native/controls/{control}/kore-k.toml"));
        let (text, start, module) = case_inputs(&document);
        let record =
            direct_record(&text, &module, &start, BUDGET, ReadingModeArg::Default).unwrap();
        assert!(
            matches!(record.answer, DirectAnswer::Finals(_)),
            "{control}: {:?}",
            record.answer
        );
    }
}

/// c107: kk:t100-ctor-unit [ruling.kore] (4)(a)'s sentence at `plus` and `x` written `axiom{R}`,
/// `R` unused, is no erratum and states `plus` apart from `x` (kk:t833-erratum-parametric-variant
/// (2), (3)); `x`'s one-value sentence gives an element `x1`, and `plus(x1, e)` is `{x1}` for an
/// element `e` of `.E`, so the text has no model by t833 (5): `nomodel` of t833 alone (end.toml),
/// in both modes, recording no reading. c103: (4)(b)'s sentence at `plus` written `axiom{R}`
/// states `plus` one way; `x1`, an element of `x`, is no element of `.E` (written apart), and
/// `plus(x1, e)` and `plus(e, x1)` are `{x1}`, so the sentence puts `x1` within `plus` at the empty
/// set: `nomodel` of t833 alone too. Both printed finals before the unit-law form not decided,
/// and were refused from then until t833's steps were read. The cause: c98, the same text without
/// the sentence, meets the unit law nowhere.
#[test]
fn a_parametric_unit_variant_answers_its_no_model() {
    for control in ["c103-kerr-t100-parametric", "c107-kerr-t100-a-parametric"] {
        let document = catalogue().join(format!("native/controls/{control}/kore-k.toml"));
        let (text, start, module) = case_inputs(&document);
        for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
            let record = direct_record(&text, &module, &start, BUDGET, mode).unwrap();
            match &record.answer {
                DirectAnswer::NoModel { entries, .. } => assert_eq!(
                    entries,
                    &BTreeSet::from(["kk:t833-erratum-parametric-variant"]),
                    "{control} {mode:?}"
                ),
                other => panic!("{control} {mode:?}: {other:?}"),
            }
            assert!(
                record.readings.is_empty(),
                "{control} {mode:?}: {:?}",
                record.readings
            );
        }
    }
    let document = catalogue().join("native/controls/c98-kerr-t100-unit-step/kore-k.toml");
    let (text, start, module) = case_inputs(&document);
    let record = direct_record(&text, &module, &start, BUDGET, ReadingModeArg::Default).unwrap();
    assert!(
        !matches!(record.answer, DirectAnswer::NoModel { .. }),
        "c98: {:?}",
        record.answer
    );
}

/// c706's text writes `a` and `b` apart and `c` one way (form F3), so `c(b)` shares no element
/// with r1's left side `c(\and(\top, a))`, which denotes what `c(a)` does: the start is final in
/// either mode, with no remainder of r1 left on it. Before the one-way sentence was read, krust
/// answered `c(b)` beside `\not(c(a))` and a conditioned step to `r`.
#[test]
fn a_rule_whose_left_side_a_one_way_sentence_separates_leaves_no_remainder() {
    let document = catalogue().join("native/controls/c706-lhs-top-and-apart/kore-k.toml");
    let (text, start, module) = case_inputs(&document);
    for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
        match direct_record(&text, &module, &start, BUDGET, mode)
            .unwrap()
            .answer
        {
            DirectAnswer::Finals(finals) => {
                assert_eq!(printed(&finals), [compact("Lblc{}(Lblb{}())")], "{mode:?}");
            }
            other => panic!("{mode:?}: {other:?}"),
        }
    }
}

/// kk:t401-inj-ctor-distinct's convention (settled, so no reading of it is recorded): c444's
/// constants `c` and `d` of `T` are plain, with no attribute, and its text writes `S < T`, so
/// each is apart from every `inj{S, T}(y)`. At the start `inj{S, T}(a)` r1 applies and r2's left
/// side `d` does not meet it; at `c` neither left side meets it, so `{c}` is the end of a default
/// run (its end.toml's `[default_end]`), which reads `one-value` of the `c` r1 wrote; a strict
/// run stops at that count ([`assert_stops_at_end_count`]), its end.toml's end open on
/// kk:t400-ctor-functional. c448 writes `A < B` and `B < M` only, and the closure's `A < M` puts
/// `c` apart from r's left side `inj{A, M}(a)`, so the start `c` is final (its end.toml) in
/// either mode, no rule writing it.
#[test]
fn a_symbol_in_the_injection_convention_is_apart_from_an_injection_into_its_sort() {
    let finals_of = |record: &DirectRecord, case: &str| match &record.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(printed(finals), [compact("Lblc{}()")], "{case}");
        }
        other => panic!("{case}: {other:?}"),
    };
    let case = "c444-inj-ctor-apart";
    let default = control_record(case, ReadingModeArg::Default);
    finals_of(&default, case);
    assert_eq!(default.readings, [ONE_VALUE]);
    assert_stops_at_end_count(
        &control_record(case, ReadingModeArg::Strict),
        VALUE_COUNT,
        case,
    );
    let case = "c448-inj-ctor-chain";
    for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
        let record = control_record(case, mode);
        finals_of(&record, case);
        assert!(record.readings.is_empty(), "{case}: {:?}", record.readings);
    }
}

/// A valid text whose `$MODULE` names none of its modules denotes no theory, so the request is
/// refused naming kk:t462-requested-module-absent. The contrast, the text's own module, answers
/// finals in a default run (a strict one stops at the count of the ends its rules wrote,
/// [`assert_stops_at_end_count`]).
#[test]
fn a_module_the_text_lacks_is_refused_by_its_entry() {
    match answer(CONSTRUCTORS, "N", "Lbla{}()") {
        DirectAnswer::Refused { entry, cause } => {
            assert_eq!(
                entry,
                k_rust::direct_answer::REQUESTED_MODULE_ABSENT,
                "{cause}"
            );
            assert_eq!(entry, "kk:t462-requested-module-absent");
        }
        other => panic!("{other:?}"),
    }
    let (strict, default) = strict_and_default(CONSTRUCTORS, "M", "Lbla{}()");
    assert!(
        matches!(default.answer, DirectAnswer::Finals(_)),
        "{default:?}"
    );
    assert_stops_at_end_count(&strict, VALUE_COUNT, "strict");
}

/// A start that is no valid pattern of the module's theory denotes no state to run from: the
/// request is refused naming kk:t463-start-not-valid-pattern, whichever pattern condition the
/// start fails (that entry's (5)): here an undeclared head (condition 3), an argument of another
/// sort (1b) and an application of another arity (1b). The cause says the start is no valid
/// pattern, never that the text is invalid KORE (its (4) and (7)). The contrast, a declared
/// start, answers finals.
#[test]
fn a_start_that_is_no_valid_pattern_is_refused_by_its_entry() {
    let text = r"
[]
module M
  sort SortA{} []
  sort SortC{} []
  symbol Lbla{}() : SortA{} [constructor{}()]
  symbol Lblc{}() : SortC{} [constructor{}()]
  symbol Lblf{}(SortA{}) : SortA{} [constructor{}()]
endmodule []
";
    for (start, named) in [
        ("Lbld{}()", "Lbld"),
        ("Lblf{}(Lblc{}())", "Lblf"),
        ("Lblf{}(Lbla{}(), Lbla{}())", "Lblf"),
    ] {
        match answer(text, "M", start) {
            DirectAnswer::Refused { entry, cause } => {
                assert_eq!(
                    entry,
                    k_rust::direct_answer::START_NOT_VALID_PATTERN,
                    "{start}: {cause}"
                );
                assert_eq!(entry, "kk:t463-start-not-valid-pattern");
                assert!(
                    cause.starts_with("the start is no valid pattern of the module M: "),
                    "{start}: {cause}"
                );
                assert!(cause.contains(named), "{start}: {cause}");
                assert!(!cause.contains("invalid KORE"), "{start}: {cause}");
            }
            other => panic!("{start}: {other:?}"),
        }
    }
    match answer(text, "M", "Lblf{}(Lbla{}())") {
        DirectAnswer::Finals(finals) => {
            assert_eq!(printed(&finals), [compact("Lblf{}(Lbla{}())")]);
        }
        other => panic!("{other:?}"),
    }
}

/// The catalogue's own case, texts/t463-start-not-valid-pattern, read from its native document
/// as the native flow reads it, answers the end its entry rules:
/// refused("kk:t463-start-not-valid-pattern").
#[test]
fn the_catalogues_start_that_is_no_valid_pattern_is_refused() {
    let directory = catalogue().join("texts/t463-start-not-valid-pattern");
    let (definition, start, module) = case_inputs(&directory.join("kore-k.toml"));
    let entry: toml::Table = fs::read_to_string(directory.join("entry.toml"))
        .unwrap()
        .parse()
        .unwrap();
    let expected = entry["ruling"]["kore"]["end"]["refused"].as_str().unwrap();
    match answer(&definition, &module, &start) {
        DirectAnswer::Refused { entry, cause } => assert_eq!(entry, expected, "{cause}"),
        other => panic!("{other:?}"),
    }
}

/// A start that is a valid pattern of the theory but one the backend does not take, a predicate
/// that states no term, is no refusal: the search refuses it, and the answer is the start ticket.
#[test]
fn a_valid_start_the_search_refuses_answers_the_start_ticket() {
    match answer(CONSTRUCTORS, "M", r"\top{SortS{}}()") {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::START, "{cause}");
            assert!(cause.starts_with("the search refuses: "), "{cause}");
        }
        other => panic!("{other:?}"),
    }
}

/// A start whose sort is a sort variable no request declares is read as an `axiom{}`'s pattern,
/// with none in scope, and breaks no condition kk:t463-start-not-valid-pattern's class names: it
/// answers the start ticket, never a refusal by that entry.
#[test]
fn a_start_with_a_sort_variable_answers_the_start_ticket() {
    match answer(CONSTRUCTORS, "M", r"\top{S}()") {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::START, "{cause}");
            assert!(
                cause.starts_with("the start is no valid pattern of the module M: "),
                "{cause}"
            );
        }
        other => panic!("{other:?}"),
    }
}

/// A run that grows without end spends the depth budget: exhausted. The contrast, a start no
/// rule applies to, is its own final, so the budget, not the text, decides the first.
#[test]
fn a_run_past_the_depth_budget_is_exhausted() {
    match direct_answer(
        GROWING,
        "M",
        r"Lbls{}(Lblz{}())",
        Budget {
            max_depth: 20,
            ..BUDGET
        },
    )
    .unwrap()
    {
        DirectAnswer::Exhausted { cause } => assert!(cause.contains("depth"), "{cause}"),
        other => panic!("{other:?}"),
    }
    assert_eq!(
        direct_answer(
            GROWING,
            "M",
            r"Lblz{}()",
            Budget {
                max_depth: 20,
                ..BUDGET
            }
        )
        .unwrap(),
        DirectAnswer::Finals(vec![parse_pattern("Lblz{}()").unwrap()])
    );
}

/// A frontier wider than the breadth budget answers exhausted, whatever the host: the start's two
/// successors under a budget of one state. The contrast, the same text and start under a budget
/// of two, finishes with both in a default run, reading `one-value` of the ends the rules wrote;
/// a strict run stops at that count ([`assert_stops_at_end_count`]), not at the budget.
#[test]
fn a_run_past_the_breadth_budget_is_exhausted() {
    let narrow = Budget {
        max_breadth: 1,
        ..BUDGET
    };
    match direct_answer(CONSTRUCTORS, "M", "Lbla{}()", narrow).unwrap() {
        DirectAnswer::Exhausted { cause } => assert!(cause.contains("breadth"), "{cause}"),
        other => panic!("{other:?}"),
    }
    let wide = Budget {
        max_breadth: 2,
        ..BUDGET
    };
    let run = |mode| direct_record(CONSTRUCTORS, "M", "Lbla{}()", wide, mode).unwrap();
    assert_stops_at_end_count(&run(ReadingModeArg::Strict), VALUE_COUNT, "wide strict");
    let default = run(ReadingModeArg::Default);
    assert_eq!(default.readings, [ONE_VALUE]);
    assert!(matches!(
        default.answer,
        DirectAnswer::Finals(ref finals) if finals.len() == 2
    ));
}

const HOOKS: &str = r"
module MAIN
  imports INT
  imports STRING
  syntax Pgm ::= chr(Int) | done(String)
  configuration <k> $PGM:Pgm </k>
  rule chr(N) => done(chrChar(N))
endmodule
";

/// Compile `source` (main and syntax module `MAIN`) with the prelude, and print the initial
/// configuration whose `$PGM` is `program` at sort `Pgm`.
fn compile(source: &str, program: &str) -> (String, String) {
    let mut resolver = |_: &str, required: &str| {
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = load_with_options(
        ResolvedSource::new("test.k", source),
        "MAIN",
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            ..CompilationBackend::Rust.load_options()
        },
    )
    .unwrap();
    let artifacts = compile_loaded_definition(&loaded, CompileOptions::default()).unwrap();
    let frontend = loaded.into_definition();
    let grammar = ProgramGrammar::new(&frontend).unwrap();
    let mut assembler =
        ConfigurationAssembler::new(&grammar, "MAIN", "MAIN", &artifacts.configuration_variables);
    assembler.program(&Sort::new("Pgm"), program).unwrap();
    // The assembled application, a request pattern of the theory, as the direct answer reads
    // a request's start.
    let start = Printer::compact().print_pattern(&assembler.finish().unwrap().pattern);
    (artifacts.definition_kore, start)
}

/// A strict run stopped at an open point (chrChar of a surrogate's number, the parameter
/// string-surrogate-code-points) answers the strict-stop ticket, never `open`: krust does not
/// run the readings to compare their ends. The contrast, chrChar inside its range, asks no
/// string point: a default run answers finals, reading the pair of the `done(..)` its rule wrote,
/// and a strict run stops at that count instead ([`assert_stops_at_end_count`]; moved by the
/// end site's ruling, a8 2026-12-02). Moved: the stop was chrChar off its range, kk:t174's
/// former row; settled, it has no
/// value and the strict run stops at the step's rule-blocks-with-undefined-result instead
/// (cause: CHRROWS).
#[test]
fn a_strict_stop_is_unsupported_until_the_readings_are_compared() {
    let (definition, start) = compile(HOOKS, "chr(55296)");
    match answer(&definition, "MAIN", &start) {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{cause}");
            assert!(cause.contains("string-surrogate-code-points"), "{cause}");
        }
        other => panic!("{other:?}"),
    }
    let (definition, start) = compile(HOOKS, "chr(-1)");
    match answer(&definition, "MAIN", &start) {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{cause}");
            assert!(
                cause.contains("rule-blocks-with-undefined-result"),
                "{cause}"
            );
        }
        other => panic!("{other:?}"),
    }
    let (definition, start) = compile(HOOKS, "chr(65)");
    let (strict, default) = strict_and_default(&definition, "MAIN", &start);
    assert!(
        matches!(default.answer, DirectAnswer::Finals(ref finals) if finals.len() == 1),
        "{default:?}"
    );
    assert_eq!(default.readings, ONE_VALUE_PAIR);
    assert_stops_at_end_pair(&strict, "chr(65) strict");
}

/// A search response over JSON values, its states and entries as given.
fn response(states: Value, incomplete: Value, extra: Value) -> SearchResponse {
    let mut document = json!({
        "schemaVersion": 1,
        "modality": "state-set",
        "states": states,
        "effects": [],
        "incomplete": incomplete,
    });
    for (key, value) in extra.as_object().unwrap() {
        document[key] = value.clone();
    }
    serde_json::from_value(document).unwrap()
}

fn state(term: &str) -> Value {
    json!({"state": term, "depth": 1, "trace": []})
}

/// The answer of `response` in a strict search, its end taken as it is: the stage of the end is
/// [`normal_end`]'s, tested on KORE patterns below. The theory states a rewrite axiom.
fn classify(response: &SearchResponse) -> Result<DirectAnswer<Value>, DirectFailure> {
    search_answer(response, ReadingModeArg::Strict, true, Ok)
}

/// [`classify`] of a search in a theory that states no rewrite axiom.
fn classify_with_no_rewrite(
    response: &SearchResponse,
) -> Result<DirectAnswer<Value>, DirectFailure> {
    search_answer(response, ReadingModeArg::Strict, false, Ok)
}

fn open_point(parameter: &str) -> Value {
    json!({"kind": "indeterminate", "state": state("s"),
           "reason": {"kind": "open-point", "parameter": parameter}})
}

fn depth_bound() -> Value {
    json!({"kind": "depth-bound", "state": state("s")})
}

fn unsupported_hook() -> Value {
    json!({"kind": "simplification", "state": state("s"),
           "error": {"kind": "unsupported-hook", "hook": "H", "reason": "r", "term": "t"}})
}

/// A start with no instance denotes no value, so the answer is no final configuration
/// (kk:t07-undefined-initial-term). The contrast, the same empty result without the mark, is
/// the same answer reached by a run, and a mark beside a state is a defect.
#[test]
fn a_start_with_no_instance_has_no_finals() {
    let bottom = response(json!([]), json!([]), json!({"initialBottom": true}));
    assert_eq!(classify(&bottom), Ok(DirectAnswer::Finals(Vec::new())));
    let marked = response(
        json!([state("a")]),
        json!([]),
        json!({"initialBottom": true}),
    );
    assert!(classify(&marked).is_err());
}

/// In a theory that states no rewrite axiom, the start's undecided definedness is no reason on a
/// final: no state has a successor, so the final is the start and denotes exactly its states,
/// however many the start denotes. The contrasts keep the row: the same final where the theory
/// states a rewrite axiom (no rule was found to rewrite the start, a finding that may read more
/// than the theory states), and the same mark on a state the search left incomplete.
#[test]
fn the_starts_open_definedness_bears_on_no_final_of_a_theory_with_no_rewrite() {
    let marked = |depth: u64| {
        json!({"state": "a", "depth": depth, "trace": [],
            "diagnostics": [{"kind": "undefined-initial-instances", "definedness": ["d"]}]})
    };
    assert_eq!(
        classify_with_no_rewrite(&response(json!([marked(0)]), json!([]), json!({}))),
        Ok(DirectAnswer::Finals(vec![json!("a")]))
    );
    let ticket = |answer: Result<DirectAnswer<Value>, DirectFailure>| match answer.unwrap() {
        DirectAnswer::Unsupported { ticket, .. } => ticket,
        other => panic!("{other:?}"),
    };
    for depth in [0, 1] {
        assert_eq!(
            ticket(classify(&response(
                json!([marked(depth)]),
                json!([]),
                json!({})
            ))),
            tickets::UNDECIDED
        );
    }
    // Without the mark the entry alone is a spent budget, `exhausted`.
    assert_eq!(
        ticket(classify_with_no_rewrite(&response(
            json!([]),
            json!([{"kind": "depth-bound", "state": marked(0)}]),
            json!({})
        ))),
        tickets::UNDECIDED
    );
}

/// The answer of several reasons does not depend on their order: an unsupported reason beats a
/// spent budget, and of two tickets the lesser in String order is answered.
#[test]
fn reasons_combine_whatever_their_order() {
    let tickets_seen =
        |incomplete: Value| match classify(&response(json!([]), incomplete, json!({}))).unwrap() {
            DirectAnswer::Unsupported { ticket, .. } => ticket,
            other => panic!("{other:?}"),
        };
    let both = [open_point("p"), unsupported_hook()];
    let reversed = [unsupported_hook(), open_point("p")];
    let lesser = tickets::STRICT_STOP.min(tickets::HOOK);
    assert_eq!(tickets_seen(json!(both)), lesser);
    assert_eq!(tickets_seen(json!(reversed)), lesser);
    assert_eq!(
        tickets_seen(json!([depth_bound(), open_point("p")])),
        tickets::STRICT_STOP
    );
    assert_eq!(
        tickets_seen(json!([open_point("p"), depth_bound()])),
        tickets::STRICT_STOP
    );
    assert!(matches!(
        classify(&response(json!([]), json!([depth_bound()]), json!({}))),
        Ok(DirectAnswer::Exhausted { .. })
    ));
}

/// A stop of the host gives no answer, whatever else the run met; the contrast, the same run
/// without it, answers.
#[test]
fn a_stop_of_the_host_gives_no_answer() {
    let cancelled = json!({"kind": "cancelled", "state": state("s")});
    assert!(
        classify(&response(
            json!([]),
            json!([cancelled, open_point("p")]),
            json!({})
        ))
        .is_err()
    );
    assert!(classify(&response(json!([]), json!([open_point("p")]), json!({}))).is_ok());
}

/// A reading taken in a strict search is a defect, no answer; a value the definition leaves open
/// that the run read and a contradicted claim each answer their ticket. Each contrast is the same finals without the member, which answer finals.
#[test]
fn every_mark_of_the_response_has_its_answer() {
    let plain = response(json!([state("a")]), json!([]), json!({}));
    assert_eq!(classify(&plain), Ok(DirectAnswer::Finals(vec![json!("a")])));
    let read = response(
        json!([state("a")]),
        json!([]),
        json!({"readings": [{"parameter": "p", "reading": "r"}]}),
    );
    assert!(classify(&read).is_err());
    assert_eq!(
        search_answer(&read, ReadingModeArg::Default, true, Ok),
        Ok(DirectAnswer::Finals(vec![json!("a")])),
        "a default search's readings are its record's, no reason"
    );
    let ticket = |extra: Value, finals: Value| match classify(&response(finals, json!([]), extra))
        .unwrap()
    {
        DirectAnswer::Unsupported { ticket, .. } => ticket,
        other => panic!("{other:?}"),
    };
    assert_eq!(
        ticket(
            json!({"implementationChosenValues": [{"hook": "INT.tdiv", "class": "outside-domain"}]}),
            json!([state("a")])
        ),
        tickets::CHOSEN_VALUE
    );
    let marked = json!([{"state": "a", "depth": 1, "trace": [],
        "diagnostics": [{"kind": "implementation-chosen-value", "hook": "H", "class": "c"}]}]);
    assert_eq!(ticket(json!({}), marked), tickets::CHOSEN_VALUE);
}

/// The stage of the end decides the answer of finals only: an end it rejects is a defect, no
/// answer, never a refusal or `unsupported`; an end it rewrites is answered rewritten. The
/// contrast, an answer that is no `finals`, is not taken to the stage at all.
#[test]
fn the_stage_of_the_end_decides_only_an_answer_of_finals() {
    let plain = response(json!([state("a")]), json!([]), json!({}));
    let defect = |_: Vec<Value>| Err(DirectFailure("an end the search may not report".to_owned()));
    assert_eq!(
        search_answer(&plain, ReadingModeArg::Strict, true, defect),
        Err(DirectFailure("an end the search may not report".to_owned()))
    );
    assert_eq!(
        search_answer(&plain, ReadingModeArg::Strict, true, |_| Ok(vec![json!(
            "b"
        )])),
        Ok(DirectAnswer::Finals(vec![json!("b")]))
    );
    let spent = response(json!([state("a")]), json!([depth_bound()]), json!({}));
    assert!(matches!(
        search_answer(&spent, ReadingModeArg::Strict, true, defect),
        Ok(DirectAnswer::Exhausted { .. })
    ));
}

/// A mark's answer names the registry row the mark carries, on a path and in the run's list; a
/// mark written without one is named by its class alone.
#[test]
fn a_marks_answer_names_its_row() {
    let cause = |extra: Value, finals: Value| match classify(&response(finals, json!([]), extra))
        .unwrap()
    {
        DirectAnswer::Unsupported { cause, .. } => cause,
        other => panic!("{other:?}"),
    };
    let listed = |entry: Value| {
        cause(
            json!({"implementationChosenValues": [entry]}),
            json!([state("a")]),
        )
    };
    assert!(
        listed(json!({
            "hook": "FLOAT.neg",
            "class": "nan-sign",
            "row": "float-neg-nan"
        }))
        .contains("(nan-sign, row float-neg-nan)")
    );
    let unrowed = listed(json!({"hook": "MYHOOKS.off", "class": "outside-domain"}));
    assert!(unrowed.contains("(outside-domain)"), "{unrowed}");
    assert!(!unrowed.contains("row"), "{unrowed}");
    let on_path = cause(
        json!({}),
        json!([{"state": "a", "depth": 1, "trace": [], "diagnostics": [{
            "kind": "implementation-chosen-value", "hook": "STRING.rfind",
            "class": "outside-domain", "row": "find-start-off-range"}]}]),
    );
    assert!(
        on_path.contains("(outside-domain, row find-start-off-range)"),
        "{on_path}"
    );
}

/// A default run at chrChar of a surrogate's number takes the registry's reading of
/// string-surrogate-code-points and the record names it by its full id; the same text in strict
/// mode stops there and the record names no reading. Under `scalar-values-only` the rule
/// `chr(N) => done(chrChar(N))` applies with no value on its right-hand side, so the run also
/// takes rule-blocks-with-undefined-result's default `applied-blocks`
/// (kk:t03-applied-rule-blocks): `chr(55296)` has no successor and is not final, so the run has
/// no final state, where under `undefined-rhs-does-not-block` it would be one. The record names
/// both. Moved: the text was `chr(-1)`, which recorded kk:t174's former row's `no-value`; settled,
/// it records `applied-blocks` alone (cause: CHRROWS).
#[test]
fn a_default_run_records_its_readings_and_a_strict_run_none() {
    let (definition, start) = compile(HOOKS, "chr(55296)");
    let default =
        direct_record(&definition, "MAIN", &start, BUDGET, ReadingModeArg::Default).unwrap();
    assert_eq!(
        default.readings,
        [
            APPLIED_BLOCKS,
            "kk:t802-string-surrogate-characters#scalar-values-only"
        ],
        "{:?}",
        default.answer
    );
    let strict =
        direct_record(&definition, "MAIN", &start, BUDGET, ReadingModeArg::Strict).unwrap();
    assert!(strict.readings.is_empty(), "{strict:?}");
    assert!(
        matches!(strict.answer, DirectAnswer::Unsupported { ticket, .. } if ticket == tickets::STRICT_STOP),
        "{strict:?}"
    );
    assert_eq!(
        strict.document().unwrap().readings,
        Vec::<String>::new(),
        "the document states the empty list"
    );
}

/// A record document must state `readings`: one without it does not read, and the same document
/// with the member reads. `picks` is optional on reading, a record of none.
#[test]
fn a_record_without_readings_does_not_read() {
    let with = json!({"answer": "exhausted", "cause": "the depth bound", "readings": []});
    let document = RecordDocument::from_json(&with.to_string()).unwrap();
    assert!(document.readings.is_empty());
    assert!(document.picks.is_empty());
    let without = json!({"answer": "exhausted", "cause": "the depth bound"});
    let error = RecordDocument::from_json(&without.to_string()).unwrap_err();
    assert!(error.to_string().contains("readings"), "{error}");
    let picked = json!({"answer": "exhausted", "cause": "the depth bound", "readings": [],
        "picks": [{"row": "float-to-int-non-finite", "pick": "unspecified"}]});
    let document = RecordDocument::from_json(&picked.to_string()).unwrap();
    assert_eq!(
        document.picks,
        [pick("float-to-int-non-finite", "unspecified")]
    );
}

const PICKS: &str = r#"
module MAIN
  imports DOMAINS
  imports FLOAT
  syntax Pgm ::= chr(Int) | "nan" | find(Int) | done(String) | doneI(Int)
  syntax Float ::= f(Float) [function, total]
  rule f(F) => F
  configuration <k> $PGM:Pgm </k>
  rule chr(N) => done(chrChar(N))
  rule nan => doneI(Float2Int(f(NaN)))
  rule find(I) => doneI(findString("hello", "h", I))
endmodule
"#;

/// The full id of rule-blocks-with-undefined-result's default `applied-blocks`, which a default
/// run takes at a step whose rule applies with no value on its right-hand side.
const APPLIED_BLOCKS: &str = "kk:t03-applied-rule-blocks#applied-blocks";

fn pick(row: &str, pick: &str) -> PickOutput {
    PickOutput {
        row: row.to_owned(),
        pick: pick.to_owned(),
    }
}

/// A default run's record names, beside its readings, krust's own picks at rows whose choice
/// gives `rest`, by row and pick: `unspecified` at `Float2Int` of NaN (float-to-int-non-finite,
/// the hook declared `total`). A run reading only decided rows (the `applied-blocks` of
/// rule-blocks-with-undefined-result at the step that writes chrChar(-1), which has no value,
/// kk:t174 settled; string-surrogate-code-points' default `scalar-values-only` at chrChar(55296))
/// and a strict run record none, and the document writes `picks` as `[]`. A find from a
/// negative index searches from 0 and reads no row of its own; its end, the `doneI(0)` its rule
/// wrote, records the decided pair of that constructor's count (ruling a8, 2026-12-02), and no
/// pick. Moved: chrChar(-1) also recorded kk:t174's
/// former row's `no-value`, and chrChar(55296) kk:t712's former row's (cause: CHRROWS). Moved:
/// chrChar(55296) recorded the pick `no-value` and
/// find(-1) the pick `from-start` of find-negative-index; the first is now the row's default,
/// the second the value of a settled entry, no row (cause: KCore's rel51).
#[test]
fn a_default_runs_record_names_krusts_picks_and_a_decided_run_none() {
    let (program, row, name) = ("nan", "float-to-int-non-finite", "unspecified");
    let (definition, start) = compile(PICKS, program);
    let record =
        direct_record(&definition, "MAIN", &start, BUDGET, ReadingModeArg::Default).unwrap();
    assert_eq!(record.picks, [pick(row, name)], "{program}: {record:?}");
    let id = k_rust_backend::open_point::Parameter::named(row)
        .unwrap()
        .reading_id(name);
    assert!(record.readings.contains(&id), "{program}: {record:?}");
    let document = serde_json::to_value(record.document().unwrap()).unwrap();
    assert_eq!(
        document["picks"],
        json!([{"row": row, "pick": name}]),
        "{program}"
    );
    let strict =
        direct_record(&definition, "MAIN", &start, BUDGET, ReadingModeArg::Strict).unwrap();
    assert!(strict.picks.is_empty(), "{program}: {strict:?}");
    let (definition, start) = compile(PICKS, "chr(-1)");
    let decided =
        direct_record(&definition, "MAIN", &start, BUDGET, ReadingModeArg::Default).unwrap();
    assert_eq!(decided.readings, [APPLIED_BLOCKS], "{decided:?}");
    assert!(decided.picks.is_empty(), "{decided:?}");
    let document = serde_json::to_value(decided.document().unwrap()).unwrap();
    assert_eq!(document["picks"], json!([]));
    for (program, readings) in [
        (
            "chr(55296)",
            &[
                APPLIED_BLOCKS,
                "kk:t802-string-surrogate-characters#scalar-values-only",
            ][..],
        ),
        ("find(-1)", &ONE_VALUE_PAIR[..]),
    ] {
        let (definition, start) = compile(PICKS, program);
        let decided =
            direct_record(&definition, "MAIN", &start, BUDGET, ReadingModeArg::Default).unwrap();
        assert_eq!(decided.readings, readings, "{program}: {decided:?}");
        assert!(decided.picks.is_empty(), "{program}: {decided:?}");
    }
}

/// TARGETCYC-4d (k-rust-a8's ruling (1) of 2026-12-05): the prelude's `countAllOccurrences`
/// equation (`domains.md`:1896-1899) closes a deep cycle on the hooked symbol, which at the empty
/// needle states `x = 1 +Int x`. That point is the registry row count-empty-needle (kk:t176),
/// under each of whose readings one sentence yields, so the text loads, and a run that reaches
/// `countAllOccurrences(S, "")` reads it by the row: a default run gives `n + 1` (3 at `"ab"`),
/// recording count-empty-needle's `description`; a strict run stops at the row. `s` hides the
/// constants from the constant folder.
#[test]
fn a_run_at_the_empty_needle_reads_count_empty_needle() {
    const COUNT: &str = r#"
module MAIN
  imports INT
  imports STRING
  syntax Pgm ::= "count" | doneI(Int)
  syntax String ::= s(String) [function, total]
  rule s(S) => S
  configuration <k> $PGM:Pgm </k>
  rule count => doneI(countAllOccurrences(s("ab"), s("")))
endmodule
"#;
    let (definition, start) = compile(COUNT, "count");
    let (strict, default) = strict_and_default(&definition, "MAIN", &start);
    let DirectAnswer::Finals(ref finals) = default.answer else {
        panic!("{default:?}");
    };
    assert!(
        printed(finals)
            .iter()
            .any(|end| end.contains(r#"\dv{SortInt{}}("3")"#)),
        "{default:?}"
    );
    let description = k_rust_backend::open_point::Parameter::named("count-empty-needle")
        .unwrap()
        .reading_id("description");
    assert!(default.readings.contains(&description), "{default:?}");
    match &strict.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::STRICT_STOP, "{cause}");
            assert!(cause.contains("count-empty-needle"), "{cause}");
        }
        other => panic!("{other:?}"),
    }
    assert!(strict.readings.is_empty(), "{strict:?}");
}

/// TARGETCYC-4d: the prelude's modules, loaded whole, hold no `equation-value-cycle` sentence
/// (k-rust-a8's ruling (2) of 2026-12-05): every cycle of a hooked symbol's written equations
/// there is ruled by a registry row of its hook, so a text importing them is not refused for one.
#[test]
fn the_prelude_holds_no_value_cycle_sentence() {
    const PRELUDE: &str = r#"
module MAIN
  imports DOMAINS
  imports FLOAT
  imports BYTES
  syntax Pgm ::= "go"
  configuration <k> $PGM:Pgm </k>
endmodule
"#;
    let (definition, _) = compile(PRELUDE, "go");
    let parsed = parse_definition(&definition).unwrap();
    let loaded =
        k_rust_backend::definition::BackendDefinition::internalize(&parsed, "MAIN").unwrap();
    let cycles: Vec<String> = k_rust::whole_text::undecided_sentences(&parsed, "MAIN", &loaded)
        .into_iter()
        .filter(|found| {
            matches!(
                found.form,
                k_rust::whole_text::UndecidedForm::EquationValueCycle
                    | k_rust::whole_text::UndecidedForm::HookedEquationCycleUnruled
            )
        })
        .map(|found| found.sentence)
        .collect();
    assert!(cycles.is_empty(), "{cycles:#?}");
}

/// The embedded builtin sources the census reads ([`embedded`]): every one but `prelude.md`,
/// which only requires others.
const BUILTIN_SOURCES: [&str; 8] = [
    "domains.md",
    "kast.md",
    "ffi.md",
    "json.md",
    "rat.md",
    "substitution.md",
    "timer.md",
    "unification.k",
];

/// The root modules of the embedded builtin sources, by krust's own outer parser: each module
/// no module of those sources imports, with the source declaring it. Every builtin module is in
/// the import closure of some root.
fn builtin_roots() -> Vec<(&'static str, String)> {
    let mut modules = Vec::new();
    let mut imported = BTreeSet::new();
    for source in BUILTIN_SOURCES {
        let text = embedded(source).unwrap().text;
        let code = if source.ends_with(".md") {
            k_rust::outer::extract_fenced_k_code(&text, "k").unwrap()
        } else {
            text
        };
        let parsed = k_rust::outer::parse(source, &code).unwrap();
        for module in parsed.modules {
            imported.extend(module.imports.iter().map(|import| import.module.clone()));
            modules.push((source, module.name));
        }
    }
    modules.retain(|(_, name)| !imported.contains(name));
    modules
}

/// [`compile`]'s definition, or why it does not compile.
fn try_compile(source: &str) -> Result<String, String> {
    let mut resolver = |_: &str, required: &str| {
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = load_with_options(
        ResolvedSource::new("test.k", source),
        "MAIN",
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            ..CompilationBackend::Rust.load_options()
        },
    )
    .map_err(|error| format!("load: {error}"))?;
    compile_loaded_definition(&loaded, CompileOptions::default())
        .map(|artifacts| artifacts.definition_kore)
        .map_err(|error| format!("compile: {error}"))
}

/// HOOKCYC census (lane HOOKCYC, k-rust-a8's ruling of 2026-12-05): every root module of the
/// embedded builtin sources ([`builtin_roots`]), compiled alone into a main module, and the
/// `equation-value-cycle` and `hooked-equation-cycle-unruled` sentences its text holds, with the
/// ticket of the sentence that names the text's refusal.
#[test]
#[ignore = "the census, run by hand"]
fn builtin_value_cycle_census() {
    use k_rust::whole_text::{UndecidedForm, refusing_sentence, undecided_sentences};
    let mut seen = BTreeSet::new();
    for (source, root) in builtin_roots() {
        let main = format!(
            "requires \"{source}\"\nmodule MAIN\n  imports {root}\n  syntax Pgm ::= \"go\"\n  configuration <k> $PGM:Pgm </k>\nendmodule\n"
        );
        let definition = match try_compile(&main) {
            Ok(definition) => definition,
            Err(error) => {
                eprintln!("CENSUS {source} {root}: not swept: {error}");
                continue;
            }
        };
        let parsed = parse_definition(&definition).unwrap();
        let loaded =
            match k_rust_backend::definition::BackendDefinition::internalize(&parsed, "MAIN") {
                Ok(loaded) => loaded,
                Err(error) => {
                    eprintln!("CENSUS {source} {root}: not swept: internalize: {error}");
                    continue;
                }
            };
        let found = undecided_sentences(&parsed, "MAIN", &loaded);
        let ticket = refusing_sentence(&found).map(|found| found.form.ticket());
        eprintln!("CENSUS {source} {root}: swept, refusal ticket {ticket:?}");
        for found in found {
            if matches!(
                found.form,
                UndecidedForm::EquationValueCycle | UndecidedForm::HookedEquationCycleUnruled
            ) && seen.insert(found.sentence.clone())
            {
                eprintln!("CENSUS   {}: {}", found.form.name(), found.sentence);
            }
        }
    }
}

/// Every ticket is a whole name of the tickets' alphabet (`^[A-Z][A-Z0-9]*(-[A-Z0-9]+)+$`,
/// native/tools/expect.ts), and no two are one: an `unsupported` answer always names one of them.
#[test]
fn every_ticket_is_a_named_ticket() {
    let mut seen = std::collections::BTreeSet::new();
    for ticket in tickets::ALL {
        let mut parts = ticket.split('-');
        let head = parts.next().unwrap();
        let rest: Vec<_> = parts.collect();
        assert!(
            head.starts_with(|c: char| c.is_ascii_uppercase())
                && head
                    .chars()
                    .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit())
                && !rest.is_empty()
                && rest.iter().all(|part| {
                    !part.is_empty()
                        && part
                            .chars()
                            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit())
                }),
            "{ticket}"
        );
        assert!(seen.insert(ticket), "{ticket} twice");
    }
}

const BOXED_STRING: &str = r#"
[]
module M
  hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
  sort SortS{} []
  symbol Lblbox{}(SortString{}) : SortS{} [constructor{}()]
endmodule []
"#;

/// A start whose literal writes U+00E9 as itself is no KORE text: it is refused naming
/// kk:t492-raw-non-ascii-literal, with the citation and the literal's pre-order node in the
/// cause. The contrast, the same code point written as an escape, runs: no rule applies, so its
/// one final is the start.
#[test]
fn a_start_with_a_raw_character_is_refused_by_its_entry() {
    match answer(
        BOXED_STRING,
        "M",
        "Lblbox{}(\\dv{SortString{}}(\"caf\u{e9}\"))",
    ) {
        DirectAnswer::Refused { entry, cause } => {
            assert_eq!(entry, "kk:t492-raw-non-ascii-literal", "{cause}");
            assert!(cause.contains("pattern node 2"), "{cause}");
            assert!(cause.contains("U+00E9"), "{cause}");
            assert!(
                cause.contains("kore-syntax.md:17-29, String literals; kore-syntax.md:323"),
                "{cause}"
            );
        }
        other => panic!("{other:?}"),
    }
    let escaped = r#"Lblbox{}(\dv{SortString{}}("caf\xe9"))"#;
    match answer(BOXED_STRING, "M", escaped) {
        DirectAnswer::Finals(finals) => assert_eq!(printed(&finals), [compact(escaped)]),
        other => panic!("{other:?}"),
    }
}

const BINARY_HEAD: &str = r"
[]
module M
  sort SortS{} []
  symbol Lblp{}(SortS{}, SortS{}) : SortS{} []
  symbol Lbla{}() : SortS{} [constructor{}()]
endmodule []
";

/// A start holding an associative application with no operand is no pattern, whatever its head
/// declares (kk:t691-assoc-chain (1)(f)): it is refused naming that entry, under either notation
/// and below the start's root, with (1)(f) in the cause.
#[test]
fn a_start_with_a_zero_operand_associative_application_is_refused_by_its_entry() {
    for start in [
        r"\left-assoc{}(Lblp{}())",
        r"\right-assoc{}(Lblp{}())",
        r"Lblp{}(Lbla{}(), \left-assoc{}(Lblp{}()))",
    ] {
        match answer(BINARY_HEAD, "M", start) {
            DirectAnswer::Refused { entry, cause } => {
                assert_eq!(entry, "kk:t691-assoc-chain", "{start}: {cause}");
                assert!(cause.contains("(1)(f)"), "{start}: {cause}");
            }
            other => panic!("{start}: {other:?}"),
        }
    }
}

// A symbolic run: `f(a)` rewrites to `b`, and `f(X)` with `X` unknown is either. The
// constructors' one-value sentences (form F1) are written as a kompiled text writes them: the
// step binds `X` to `a`, reading it as one element, which is not what the tests over this text
// are about (without them a strict run stops at constructor-term-value-count).
const SYMBOLIC: &str = r"
[]
module M
  sort SortS{} []
  sort SortW{} []
  symbol Lbla{}() : SortS{} [constructor{}()]
  symbol Lblb{}() : SortS{} [constructor{}()]
  symbol Lblf{}(SortS{}) : SortS{} [constructor{}()]
  symbol Lblw{}() : SortW{} [constructor{}()]
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lbla{}())) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblb{}())) []
  axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, Lblf{}(K0:SortS{}))) []
  axiom{R} \exists{R}(Val:SortW{}, \equals{SortW{}, R}(Val:SortW{}, Lblw{}())) []
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lblf{}(Lbla{}()), \top{SortS{}}()), Lblb{}()) []
endmodule []
";

fn sort_s() -> k_rust::kore::ast::Sort {
    k_rust::kore::ast::Sort::Application {
        name: "SortS".to_owned(),
        arguments: Vec::new(),
    }
}

/// The start of the symbolic run over `SYMBOLIC`, whose free variable `X` its finals may say.
fn symbolic_start() -> Pattern {
    parse_pattern("Lblf{}(X:SortS{})").unwrap()
}

/// `normal_end` of the finals written `finals` over `SYMBOLIC`, of [`symbolic_start`].
fn end_of(finals: &[&str]) -> Result<Vec<Pattern>, DirectFailure> {
    let definition = parse_definition(SYMBOLIC).unwrap();
    let finals: Vec<_> = finals
        .iter()
        .map(|text| parse_pattern(text).unwrap())
        .collect();
    normal_end(&definition, "M", &sort_s(), &symbolic_start(), &finals)
}

/// A conditioned end, a final whose state carries the condition under which it is reached, is
/// answered, in normal form: the end's own normal form is itself, and every final has the shape
/// of one. The written final applies a law (a `\top` operand), so the answer is not the text as
/// written. A ground end is answered too, and an `\or` at the end's sort is two finals.
#[test]
fn a_conditioned_end_is_answered_in_normal_form() {
    let definition = parse_definition(SYMBOLIC).unwrap();
    let laws = CollectionLaws::of(&definition);
    let written =
        r"\and{SortS{}}(\top{SortS{}}(), \not{SortS{}}(Lblf{}(Lbla{}())), Lblf{}(X:SortS{}))";
    let normal = end_of(&[written]).expect("a conditioned end is answered");
    assert_eq!(normal.len(), 1);
    assert_eq!(
        end_form::is_normal_end(&sort_s(), &normal, &symbolic_start(), &laws),
        Ok(true)
    );
    assert_eq!(end_form::end_shape_violation(&sort_s(), &normal), None);
    assert_ne!(normal, [parse_pattern(written).unwrap()]);
    assert_eq!(
        end_of(&["Lblb{}()"]).unwrap(),
        [parse_pattern("Lblb{}()").unwrap()]
    );
    let split = end_of(&[r"\or{SortS{}}(Lbla{}(), Lblb{}())"]).unwrap();
    assert_eq!(
        end_form::is_normal_end(&sort_s(), &split, &symbolic_start(), &laws),
        Ok(true)
    );
    let unbound = end_of(&["Lblf{}(Y:SortS{})"]).unwrap_err();
    assert!(unbound.0.contains("unbound name"), "{unbound}");
    assert_eq!(split.len(), 2);
}

/// Each final is sort-checked as the search wrote it, before the normal form is taken: the
/// normal form of `\and(\bottom, w)` is `\bottom`, which the end drops, so the ill-sorted `w`
/// (of sort W in a conjunction at S) would leave no trace after it. It is a defect. So is a
/// final at a sort other than the start's.
#[test]
fn a_final_is_sort_checked_before_its_normal_form() {
    let definition = parse_definition(SYMBOLIC).unwrap();
    let absorbed = parse_pattern(r"\and{SortS{}}(\bottom{SortS{}}(), Lblw{}())").unwrap();
    let after = end_form::normalize_end(
        &sort_s(),
        std::slice::from_ref(&absorbed),
        &symbolic_start(),
        &CollectionLaws::of(&definition),
    )
    .unwrap();
    assert!(after.is_empty(), "the normal form drops it: {after:?}");
    assert_eq!(end_form::end_shape_violation(&sort_s(), &after), None);
    let failure = end_of(&[r"\and{SortS{}}(\bottom{SortS{}}(), Lblw{}())"]).unwrap_err();
    assert!(failure.0.contains("final 0"), "{failure}");
    let other_sort = end_of(&["Lblb{}()", "Lblw{}()"]).unwrap_err();
    assert!(other_sort.0.contains("final 1"), "{other_sort}");
}

/// A well-sorted final whose normal form fails the shape of a final (a conjunction of two
/// states) is a defect, no answer.
#[test]
fn a_final_that_fails_the_shape_is_a_defect() {
    let failure = end_of(&[r"\and{SortS{}}(Lbla{}(), Lblb{}())"]).unwrap_err();
    assert!(failure.0.contains("shape"), "{failure}");
}

/// A run from a start with a variable, whose one rule applies only where `X` is `a`, ends in
/// conditioned finals (the untaken branch keeps `f(X)` under the condition that the rule's left
/// side does not hold): krust answers them, in normal form, where it answered `unsupported`
/// before. The finals are a default run's, which reads `one-value` of the `b` the rule wrote; a
/// strict run stops at that count ([`assert_stops_at_end_count`]).
#[test]
fn a_symbolic_run_answers_its_end_in_normal_form() {
    let definition = parse_definition(SYMBOLIC).unwrap();
    let laws = CollectionLaws::of(&definition);
    let (strict, default) = strict_and_default(SYMBOLIC, "M", "Lblf{}(X:SortS{})");
    assert_stops_at_end_count(&strict, VALUE_COUNT, "strict");
    assert_eq!(default.readings, [ONE_VALUE]);
    match default.answer {
        DirectAnswer::Finals(finals) => {
            assert!(
                finals
                    .iter()
                    .any(|pattern| matches!(pattern, Pattern::And { .. })),
                "a conditioned final: {:?}",
                printed(&finals)
            );
            assert!(
                end_form::is_normal_end(&sort_s(), &finals, &symbolic_start(), &laws) == Ok(true),
                "{:?}",
                printed(&finals)
            );
            assert_eq!(end_form::end_shape_violation(&sort_s(), &finals), None);
        }
        other => panic!("{other:?}"),
    }
}

/// Named readings (`direct_record_under`): the run takes them and its record lists them whole,
/// in either mode, beside the answer it gives under them; a reading krust's code has no path for
/// is a could-not-apply naming the parameter, taking none; a malformed list gives no answer.
#[test]
fn a_run_under_named_readings_lists_them_or_could_not_apply_them() {
    let applied = "kk:t03-applied-rule-blocks#applied-blocks";
    let signed = "kk:t538-bytes-mint-signedness#signed";
    for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
        let record = direct_record_under(
            PLAIN_START,
            "M",
            "Lbla{}()",
            BUDGET,
            mode,
            &[signed, applied],
        )
        .unwrap();
        match &record.answer {
            DirectAnswer::Finals(finals) => assert_eq!(printed(finals), [compact("Lbla{}()")]),
            other => panic!("{other:?}"),
        }
        assert_eq!(record.readings, [applied, signed], "{mode:?}");
        assert!(record.picks.is_empty(), "{mode:?}");
        let document = record.document().unwrap();
        assert_eq!(document.parameter, None);
        assert_eq!(document.parameters, None);

        let other = "kk:t03-applied-rule-blocks#undefined-rhs-does-not-block";
        let record =
            direct_record_under(PLAIN_START, "M", "Lbla{}()", BUDGET, mode, &[other]).unwrap();
        match &record.answer {
            DirectAnswer::CouldNotApply { points, cause } => {
                assert_eq!(
                    *points,
                    OpenPointNames::One("rule-blocks-with-undefined-result".to_owned())
                );
                assert!(cause.contains(other), "{cause}");
            }
            answer => panic!("{answer:?}"),
        }
        assert!(record.readings.is_empty());
        let document = serde_json::to_value(record.document().unwrap()).unwrap();
        assert_eq!(document["answer"], json!("could-not-apply"));
        assert_eq!(
            document["parameter"],
            json!("rule-blocks-with-undefined-result")
        );
        assert!(document.get("parameters").is_none(), "{document}");

        for malformed in [
            &["kk:t03-applied-rule-blocks#no-such-reading"][..],
            &["t03#applied-blocks"],
            &[applied, applied],
        ] {
            let failure =
                direct_record_under(PLAIN_START, "M", "Lbla{}()", BUDGET, mode, malformed)
                    .unwrap_err();
            assert!(failure.0.contains("malformed"), "{failure}");
        }
    }
}

// N is Int's domain by its sort hook alone: no hasDomainValues{}(). E has neither, so a \dv of
// it is read by no convention.
const HOOK_ALONE: &str = r#"
[]
module M
  sort SortS{} []
  hooked-sort SortN{} [hook{}("INT.Int")]
  sort SortE{} []
  symbol Lblgo{}() : SortS{} [constructor{}()]
  symbol Lblc{}(SortN{}) : SortS{} [constructor{}()]
  symbol Lbld{}(SortE{}) : SortS{} [constructor{}()]
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lblgo{}(), \top{SortS{}}()), Lblc{}(\dv{SortN{}}("07"))) []
endmodule []
"#;

/// A sort declared with a builtin domain's hook is that domain whether or not it carries
/// `hasDomainValues{}()`: kk:t405-hook-attribute [ruling.kore] (3) keys the sort convention on the
/// hook attribute alone, and KORE's validity conditions name no attribute
/// (kk:t440-hookless-token-dv (2)). So `\dv{SortN{}}("07")` in the text is the integer 7, its
/// canonical text `7`, and a default run answers finals, reading `one-value` of the `c(..)` its
/// rule wrote (a strict run stops at that count, [`assert_stops_at_end_count`]); before, the
/// load refused the text for the missing attribute. A start that writes such a literal is read
/// too, and is its own end in either mode. The contrast: a `\dv` of a sort with neither
/// attribute is still refused at the start.
#[test]
fn a_domain_value_at_a_sort_hooked_alone_is_its_hooks_value() {
    let (strict, default) = strict_and_default(HOOK_ALONE, "M", "Lblgo{}()");
    match &default.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(printed(finals), [compact(r#"Lblc{}(\dv{SortN{}}("7"))"#)]);
        }
        other => panic!("{other:?}"),
    }
    assert_eq!(default.readings, [ONE_VALUE]);
    assert_stops_at_end_count(&strict, VALUE_COUNT, "strict");
    for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
        let start = r#"Lblc{}(\dv{SortN{}}("5"))"#;
        match direct_record(HOOK_ALONE, "M", start, BUDGET, mode)
            .unwrap()
            .answer
        {
            DirectAnswer::Finals(finals) => {
                assert_eq!(printed(&finals), [compact(start)], "{mode:?}");
            }
            other => panic!("{mode:?}: {other:?}"),
        }
        let unread = r#"Lbld{}(\dv{SortE{}}("5"))"#;
        let answer = direct_record(HOOK_ALONE, "M", unread, BUDGET, mode)
            .unwrap()
            .answer;
        assert!(
            !matches!(answer, DirectAnswer::Finals(_)),
            "{mode:?}: {answer:?}"
        );
    }
}

/// The record of the native control `control` in `mode`.
fn control_record(control: &str, mode: ReadingModeArg) -> k_rust::direct_answer::DirectRecord {
    let document = catalogue().join(format!("native/controls/{control}/kore-k.toml"));
    let (text, start, module) = case_inputs(&document);
    direct_record(&text, &module, &start, BUDGET, mode).unwrap()
}

/// The finals `end.toml` of the native control `control` states as its one end.
fn control_finals(control: &str) -> Vec<String> {
    let end: toml::Table =
        fs::read_to_string(catalogue().join(format!("native/controls/{control}/end.toml")))
            .unwrap()
            .parse()
            .unwrap();
    end["end"].as_array().unwrap()[0]["finals"]
        .as_array()
        .unwrap()
        .iter()
        .map(|final_| compact(final_.as_str().unwrap()))
        .collect()
}

/// The finals `end.toml` of the native control `control` states under the registry's decided
/// defaults (`[default_end]`), where its end is open.
fn control_default_finals(control: &str) -> Vec<String> {
    let end: toml::Table =
        fs::read_to_string(catalogue().join(format!("native/controls/{control}/end.toml")))
            .unwrap()
            .parse()
            .unwrap();
    end["default_end"]["finals"]
        .as_array()
        .unwrap()
        .iter()
        .map(|final_| compact(final_.as_str().unwrap()))
        .collect()
}

/// The finals a default-mode run of the native control `control` ends in, by `end.toml`: the
/// finals it states under the registry's decided defaults (`[default_end]`), beside an open strict
/// end or an exact one they differ from (DEEPREVIEW Q23 (a), SCHEMA 2.3's EXACT_STRICT_DEFAULT),
/// else its `[[end]]`'s, the strict end being the default-mode end as well.
fn control_default_mode_finals(control: &str) -> Vec<String> {
    let end: toml::Table =
        fs::read_to_string(catalogue().join(format!("native/controls/{control}/end.toml")))
            .unwrap()
            .parse()
            .unwrap();
    end.get("default_end")
        .and_then(|default| default.get("finals"))
        .or_else(|| end["end"].as_array().unwrap()[0].get("finals"))
        .unwrap_or_else(|| panic!("{control}: no finals a default-mode run ends in"))
        .as_array()
        .unwrap()
        .iter()
        .map(|final_| compact(final_.as_str().unwrap()))
        .collect()
}

/// The native FLOATSLICE controls whose Float is `SortF`, hooked `FLOAT.Float`, with no
/// `SortFloat`: a `\dv{SortF{}}("0.1")` is the binary64 datum nearest 0.1
/// (kk:t405-hook-attribute D), which the `FLOAT` hooks now read, and their values are written at
/// `SortF`, the declared result sort. Before, the readers read a Float only at `SortFloat`, so
/// both runs of both controls answered `KK-KRUST-L3-HOOK`.
///
/// c510's four results are exact data, its end in a default run, which reads the pair of the
/// `c(..)` its rule wrote (`c` is written `functional{}()` too); a strict run stops at that count
/// ([`assert_stops_at_end_count`]). c505's `0.1 + 0.2` is inexact,
/// the open point float-inexact-arithmetic-rounding: a default-mode run records `nearest-even`
/// and ends in end.toml's `[default_end]`; a strict run stops there, its end being open on
/// kk:t804-float-inexact-arithmetic.
#[test]
fn floatslice_controls_at_a_float_sort_of_another_name_reach_their_ends() {
    let control = "c510-floatslice-arith-exact";
    let default = control_record(control, ReadingModeArg::Default);
    match &default.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(printed(finals), control_default_mode_finals(control));
        }
        other => panic!("{control} default: {other:?}"),
    }
    assert_eq!(default.readings, ONE_VALUE_PAIR);
    assert_stops_at_end_pair(&control_record(control, ReadingModeArg::Strict), control);
    let control = "c505-floatslice-t140-inexact-sum";
    let record = control_record(control, ReadingModeArg::Default);
    match &record.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(printed(finals), control_default_mode_finals(control));
        }
        other => panic!("{control} default: {other:?}"),
    }
    assert!(
        record
            .readings
            .iter()
            .any(|taken| taken.ends_with("#nearest-even")),
        "{:?}",
        record.readings
    );
    match control_record(control, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{control}: {cause}");
            assert!(
                cause.contains("float-inexact-arithmetic-rounding"),
                "{control}: {cause}"
            );
        }
        other => panic!("{control} strict: {other:?}"),
    }
}

/// The native controls whose value is `expFloat`, `sinFloat`, `cosFloat`, `atanFloat` or
/// `atan2Float` at a finite nonzero operand, an irrational real value: rows
/// float-exp-sin-cos-atan-rounding (kk:t725-float-exp-sin-cos-atan (4)) and
/// float-atan2-irrational-rounding (kk:t532-float-atan2 (3a)) decide `nearest-even`, the datum
/// nearest it, which the correctly rounded evaluator computes. A default-mode run records the
/// row's reading and ends in end.toml's `[default_end]` (e rounded at c4266, sin 1, cos 1,
/// arctan 1 and atan2(1, 1) at c4267-c4270, pi/2 at c3937's quarter turn, `{d}` at c3938, whose
/// `ex` is not total: the rounding names the value whatever the declaration); a strict run stops
/// at the rounding row, the end being open on the entry. Moved (cause: lane FLOATEVAL, a8's
/// ruling of 2026-12-02): the default runs of c3938 and c4266-c4270 refused the final holding the
/// value they did not compute (`ValueUncomputed`); c3937's quarter turn at a zero token was the
/// unsupported hook reading nothing in both modes (cause, with FLOATEVAL: FZERO's reading of the
/// zero token's sign and the order beside a zero). c1003's `atan2(0.0, 1.0)` under the default
/// `ordinate-first` is the angle 0, a zero of unstated sign, its default end `{c(true)}`, and a
/// strict run stops at atan2-argument-order; c1000's zeros read no row and end in its finals in
/// a default run (moved, cause FLOAT-STATED and FZERO: c1000 and c1003 answered
/// `KK-KRUST-L3-HOOK`). c1000's
/// strict run stops at the count of `c(..)`, T400-END's pair (e1's decision for c3489 on STOPSET
/// with T400-END), which its end.toml does not yet open.
#[test]
fn floateval_controls_reach_their_rounded_ends() {
    for (control, row) in [
        (
            "c3937-floatnan3-atan2-quarter-turn-total",
            "float-atan2-irrational-rounding",
        ),
        (
            "c3938-floatnan4-exp-number-not-total",
            "float-exp-sin-cos-atan-rounding",
        ),
        (
            "c4266-floatround-exp-one",
            "float-exp-sin-cos-atan-rounding",
        ),
        (
            "c4267-floatround-sin-one",
            "float-exp-sin-cos-atan-rounding",
        ),
        (
            "c4268-floatround-cos-one",
            "float-exp-sin-cos-atan-rounding",
        ),
        (
            "c4269-floatround-atan-one",
            "float-exp-sin-cos-atan-rounding",
        ),
        (
            "c4270-floatround-atan2-one-one",
            "float-atan2-irrational-rounding",
        ),
        ("c1003-float-atan2-order", "atan2-argument-order"),
    ] {
        let default = control_record(control, ReadingModeArg::Default);
        match &default.answer {
            DirectAnswer::Finals(finals) => {
                assert_eq!(
                    printed(finals),
                    control_default_mode_finals(control),
                    "{control}"
                );
            }
            other => panic!("{control} default: {other:?}"),
        }
        let taken = if row == "atan2-argument-order" {
            "#ordinate-first"
        } else {
            "#nearest-even"
        };
        assert!(
            default
                .readings
                .iter()
                .any(|reading| reading.ends_with(taken)),
            "{control}: {:?}",
            default.readings
        );
        assert!(!control_open_entries(control).is_empty(), "{control}");
        let strict = control_record(control, ReadingModeArg::Strict);
        match &strict.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, tickets::STRICT_STOP, "{control}: {cause}");
                assert!(
                    cause.contains(&format!("strict stop at the parameter {row})")),
                    "{control}: {cause}"
                );
            }
            other => panic!("{control} strict: {other:?}"),
        }
        assert!(
            strict.readings.is_empty(),
            "{control}: {:?}",
            strict.readings
        );
    }
    let control = "c1000-float-transcendental-at-zero";
    match &control_record(control, ReadingModeArg::Default).answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(
                printed(finals),
                control_default_mode_finals(control),
                "{control}"
            );
        }
        other => panic!("{control} default: {other:?}"),
    }
    assert_stops_at_end_pair(&control_record(control, ReadingModeArg::Strict), control);
}

/// c3930's `add(NaN, 1.0)` is the point of kk:t837-float-arith-nan-operand, its end open on
/// that entry and kk:t03-applied-rule-blocks (end.toml). A default-mode run takes the registry's
/// default `nan-propagates`, records it, and ends in end.toml's `[default_end]`, `{d}`; a strict
/// run stops at float-arith-nan-operand. Before, krust computed the NaN with no reading in both
/// modes, so the strict run ended in `{d}` too (a silent pick).
#[test]
fn a_nan_operand_of_float_addition_reads_float_arith_nan_operand() {
    let control = "c3930-floatnan3-add-nan-rest";
    let record = control_record(control, ReadingModeArg::Default);
    match &record.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(printed(finals), control_default_finals(control));
        }
        other => panic!("{control} default: {other:?}"),
    }
    assert!(
        record
            .readings
            .iter()
            .any(|taken| taken == "kk:t837-float-arith-nan-operand#nan-propagates"),
        "{:?}",
        record.readings
    );
    match control_record(control, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{control}: {cause}");
            assert!(
                cause.contains("float-arith-nan-operand"),
                "{control}: {cause}"
            );
        }
        other => panic!("{control} strict: {other:?}"),
    }
}

/// The native RANGEMAP controls whose ends are open on a reading of the RANGEMAP hooks main
/// evaluates. Each declares `N` with `INT.Int`'s sort hook and `B` with `BOOL.Bool`'s, and no
/// `SortInt` or `SortBool`: a key or a bound `\dv{SortN{}}("3")` is the integer 3
/// (kk:t405-hook-attribute D), which the hooks now read. Before, the readers read an Int only at
/// `SortInt`, so no hook read a range or a key, and no run reached the point its end is open on.
///
/// A strict run of each now stops at that point, its end's open reading. c1403's default run
/// answers end.toml's `[default_end]`: `[3, 3) r|-> 1` holds no key, so under the decided
/// default `empty-range-no-value` it has no value, and the start has no final. The default runs
/// of the others, and both runs of the settled c1400 and c1401, are pinned by
/// `rangemap_controls_reach_their_ends`.
#[test]
fn rangemap_controls_at_an_int_sort_of_another_name_stop_at_their_open_points() {
    for (control, point) in [
        (
            "c1402-rangebuf-t469-merged-find-range",
            "rangemap-contiguous-split-writing",
        ),
        (
            "c1403-rangebuf-t469-empty-range-element",
            "rangemap-empty-range-element",
        ),
        (
            "c1404-rangebuf-t355-lookup-off-domain",
            "rangemap-off-domain",
        ),
        ("c1405-rangebuf-t355-concat-overlap", "rangemap-off-domain"),
        (
            "c1410-rangebuf-t355-find-range-off-domain",
            "rangemap-off-domain",
        ),
        ("c1414-range5-t469-choice-empty", "rangemap-choice-empty"),
        ("c1415-range5-t716-choice-rest", "rangemap-choice-which-key"),
    ] {
        match control_record(control, ReadingModeArg::Strict).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::STRICT_STOP, "{control}: {cause}");
                assert!(cause.contains(point), "{control}: {cause}");
            }
            other => panic!("{control} strict: {other:?}"),
        }
    }
    let control = "c1403-rangebuf-t469-empty-range-element";
    let record = control_record(control, ReadingModeArg::Default);
    match &record.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(printed(finals), control_default_finals(control));
        }
        other => panic!("{control} default: {other:?}"),
    }
    assert!(
        record
            .readings
            .iter()
            .any(|taken| taken.ends_with("#empty-range-no-value")),
        "{:?}",
        record.readings
    );
}

/// The finals end.toml states for `control` in `mode`: in the default mode `[default_end]`'s
/// where it states one (beside an open strict end, or an exact one it differs from, DEEPREVIEW
/// Q23 (a)), else the one `[[end]]`'s where it states finals; `None` where the end is open in
/// that mode.
fn control_end_in(control: &str, mode: ReadingModeArg) -> Option<Vec<String>> {
    let end: toml::Table =
        fs::read_to_string(catalogue().join(format!("native/controls/{control}/end.toml")))
            .unwrap()
            .parse()
            .unwrap();
    let finals = |table: &toml::Value| {
        table.get("finals").map(|finals| {
            finals
                .as_array()
                .unwrap()
                .iter()
                .map(|final_| compact(final_.as_str().unwrap()))
                .collect()
        })
    };
    let strict = || finals(&end["end"].as_array().unwrap()[0]);
    match mode {
        ReadingModeArg::Default => end.get("default_end").and_then(finals).or_else(strict),
        _ => strict(),
    }
}

/// The entries end.toml's one `[[end]]` states `control`'s strict end open on (its `open`, a
/// string or a list of them); empty where the end is decided.
fn control_open_entries(control: &str) -> Vec<String> {
    let end: toml::Table =
        fs::read_to_string(catalogue().join(format!("native/controls/{control}/end.toml")))
            .unwrap()
            .parse()
            .unwrap();
    match end["end"].as_array().unwrap()[0].get("open") {
        None => Vec::new(),
        Some(toml::Value::String(entry)) => vec![entry.clone()],
        Some(toml::Value::Array(entries)) => entries
            .iter()
            .map(|entry| entry.as_str().unwrap().to_owned())
            .collect(),
        Some(other) => panic!("{control}: open {other:?}"),
    }
}

/// The FLOATNAN controls whose end.toml states strict finals at a rule-written constructor that
/// carries `functional{}()`, whose end T400-END opens on {t397, t400}: pinned as open on both
/// until e5 opens the end.toml (the test fails once it does, to drop the control from here).
/// Empty since e5 opened c3489's end (8b97173dff).
const FLOATNAN_ENDS_TO_OPEN: [&str; 0] = [];

/// The FLOATNAN controls at a silence of a described hook that no row reads (KCore's (b2)):
/// end.toml withholds, open on t03 and t400 alone (KRS kdt468float).
const WITHHELD_AT_A_SILENCE: [&str; 3] = [
    "c3682-floatnan2-exponent-nan-not-total",
    "c3684-floatnan2-atan2-nan-rest",
    "c3936-floatnan3-exp-nan-not-total",
];

/// The native FLOATNAN controls whose `FLOAT` hook meets an operand where no sentence and no
/// decided row states a value (a NaN) reach end.toml's ends: only the declaration constrains the
/// application
/// (`builtin::declaration_reading`). Declared total with its one-value axiom written, it is one
/// Float no sentence names (kk:t296-total-silent-hook), the end decided in both modes. Declared a
/// function alone, it is kk:t468-rand-uuid-results's point: a default-mode run records `rest`
/// and ends in `[default_end]`, the application's definedness the condition of its final; a
/// strict run stops there. Moved: before, krust gave IEEE 754's NaN at floor, round, root, max
/// and min, and refused exponent, log, exp and atan2 as hooks with no evaluator.
///
/// Which point a strict end is open on is read from end.toml's `[[end]] open`, not inferred from
/// its finals' absence: an end open on kk:t400-ctor-functional (the count of the constructor term
/// a rule wrote, T400-END) is not t468's. There a default-mode run records t400's `one-value`
/// and ends in `[default_end]`'s finals, and a strict run stops at t400's point,
/// constructor-term-value-count, or at t397's and t400's points together where end.toml opens it
/// on both, the constructor carrying `functional{}()` too ([`assert_stops_at_control_end_count`]).
/// Moved: c3488's end was decided (cause: KRS T400K3 0aebe06592 opened c3488 on t400); c3686's
/// strict end is open on {t397, t400} (e5-t400end).
///
/// c3489's end.toml still states its strict finals, `{c(expo(NaN))}`, though `c` is a
/// rule-written constructor declared `functional{}()`: T400-END's end count is asked there as at
/// c3686, and krust stops at the pair (the {t397, t400} pair through `answer_either`, e1's
/// decision on STOPSET with T400-END). Until e5 opens that end, it is pinned as open on both
/// ([`FLOATNAN_ENDS_TO_OPEN`]), the end.toml's finals its default run's.
///
/// Not pinned here: c1000 and c1003, whose values a sentence or a decided row states (t725 (3),
/// row atan2-argument-order), and c3937 and c3938 (atan2's quarter turn, `expFloat(1.0)`), whose
/// values rows float-atan2-irrational-rounding and float-exp-sin-cos-atan-rounding decide, all
/// pinned by `floateval_controls_reach_their_rounded_ends`; c3933 and c3939 (`^Float` at a NaN,
/// row float-arith-nan-operand); c3934 (`%Float` at a NaN, pinned by
/// `a_remainder_at_a_nan_is_a_nan_no_sentence_names`); c3935 (Float2String's spelling).
#[test]
fn floatnan_controls_reach_their_declaration_readings() {
    for control in [
        "c3488-floatnan-floor-nan",
        "c3489-floatnan-exponent-nan",
        // Declared a function alone, at a silence of a described hook: withheld, a held final
        // (KCore's (b2) ruling, below). c3932, c3683, c3685, c3931 and c3686 read their
        // nan-operand rows now (`a_nan_operand_reads_its_rows_nan_propagates`). Moved: c3683,
        // c3685 and c3931 were withheld here, the rows unread, and c3686 reached its finals by
        // the declaration without recording t846 (cause: FLOATROWS-5; KRS DECIDED7).
        "c3682-floatnan2-exponent-nan-not-total",
        "c3684-floatnan2-atan2-nan-rest",
        "c3936-floatnan3-exp-nan-not-total",
    ] {
        let mut open = control_open_entries(control);
        let to_open = FLOATNAN_ENDS_TO_OPEN.contains(&control);
        if to_open {
            assert!(
                open.is_empty(),
                "{control}: end.toml now opens its end ({open:?}): drop it from \
                 FLOATNAN_ENDS_TO_OPEN"
            );
            open = vec![
                FUNCTIONAL_MEANING_ENTRY.to_owned(),
                VALUE_COUNT_ENTRY.to_owned(),
            ];
        }
        let open_on = |entry: &str| open.iter().any(|open| open == entry);
        // The ends KRS rewrote (kdt468float, c7239b274a): a described hook's silence withholds,
        // its end open on t03 and t400 with the final conditioned on the application's
        // definedness.
        let withheld = WITHHELD_AT_A_SILENCE.contains(&control);
        let (on_rest, on_count) = (withheld, open_on(VALUE_COUNT_ENTRY));
        // kk:t03-applied-rule-blocks beside t400 (c3682, e5-t400end): which rules block once
        // the step's hook application is read.
        assert!(
            open.iter().all(|entry| {
                entry == "kk:t03-applied-rule-blocks"
                    || entry == VALUE_COUNT_ENTRY
                    || entry == FUNCTIONAL_MEANING_ENTRY
                    // KRS ENDS493D (68bc77ade0): t493 joins the strict open set of c3489's end.
                    || entry == "kk:t493-injective-attribute-alone"
            }),
            "{control}: open {open:?}"
        );
        // KCore's ruling (FLOATROWS (b2), 2026-12-04): each hook here is described at its
        // signature (atan2 at a NaN; exponent and exp redeclared without `total`, so no
        // kk:t296-total-silent-hook), and the operand is a silence no reading reads. The
        // application is withheld, a held final as kk:t841's withholding is
        // (`builtin::withheld_at_a_silence`): nothing of the hook is recorded or stopped at, the
        // run records t03's and t400's defaults, and a strict run stops at t03's point, as
        // end.toml (rewritten by KRS kdt468float) states. Moved: these ends opened on t468 and
        // krust's withholding was pinned against the ruling, not the end; c3682 and c3936 had
        // answered KK-KRUST-L3-HOOK before main's f9c85d2029.
        if on_rest {
            for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
                let record = control_record(control, mode);
                assert!(
                    !record
                        .readings
                        .iter()
                        .any(|taken| taken.starts_with("kk:t468-rand-uuid-results")),
                    "{control} {mode:?}: {:?}",
                    record.readings
                );
                match mode {
                    ReadingModeArg::Default => {
                        let expected = control_end_in(control, mode).unwrap();
                        let DirectAnswer::Finals(finals) = &record.answer else {
                            panic!("{control} {mode:?}: {:?}", record.answer);
                        };
                        assert_eq!(
                            finals.len(),
                            expected.len(),
                            "{control}: {:?} against {expected:?}",
                            printed(finals)
                        );
                        assert!(
                            record.readings.iter().any(|taken| taken == ONE_VALUE),
                            "{control}: {:?}",
                            record.readings
                        );
                    }
                    // Strict: the application's definedness unknown, whether the step's rule
                    // blocks is kk:t03-applied-rule-blocks's point, which end.toml opens too.
                    _ => match &record.answer {
                        DirectAnswer::Unsupported { ticket, cause } => {
                            assert_eq!(*ticket, tickets::STRICT_STOP, "{control}: {cause}");
                            assert!(
                                open_on("kk:t03-applied-rule-blocks")
                                    && cause.contains("rule-blocks-with-undefined-result"),
                                "{control}: {cause}"
                            );
                        }
                        other => panic!("{control} {mode:?}: {other:?}"),
                    },
                }
            }
            continue;
        }
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let record = control_record(control, mode);
            let rest = record
                .readings
                .iter()
                .any(|taken| taken == "kk:t468-rand-uuid-results#rest");
            let one_value = record.readings.iter().any(|taken| taken == ONE_VALUE);
            let end = match mode {
                ReadingModeArg::Strict if to_open => None,
                _ => control_end_in(control, mode),
            };
            // Where the end is open on t468 too, the strict run stops at t468's point, met at
            // the hook's application in the step, before the end's count is asked (below).
            if end.is_none() && on_count && !on_rest {
                assert_stops_at_control_end_count(&record, &open, control);
                continue;
            }
            match (end, record.answer) {
                (Some(expected), DirectAnswer::Finals(finals)) => {
                    // The finals are compared by count: krust writes each Float literal in its
                    // canonical spelling (`NaNp53x11`, `1.0p53x11`) where end.toml keeps the
                    // start's (`NaN`, `1.0`), the same elements (kk:t90-float-literal-forms (2),
                    // (3)); a comparison up to the spelling is e1's to provide.
                    assert_eq!(
                        finals.len(),
                        expected.len(),
                        "{control} {mode:?}: {:?} against {expected:?}",
                        printed(&finals)
                    );
                    assert_eq!(rest, on_rest, "{control} {mode:?}: {:?}", record.readings);
                    if on_count {
                        assert!(one_value, "{control} {mode:?}: {:?}", record.readings);
                    }
                    // Under rest the final is conditioned on the application's definedness: an
                    // `\and` one of whose operands is a `\ceil`, as end.toml's.
                    if rest {
                        for final_ in &finals {
                            assert!(
                                matches!(final_, Pattern::And { arguments, .. }
                                if arguments.iter().any(|operand| {
                                    matches!(operand, Pattern::Ceil { .. })
                                })),
                                "{control} {mode:?}: {:?}",
                                printed(&finals)
                            );
                        }
                    }
                }
                // The stop names the point the end is open on, t468's (an end count is
                // asserted above, [`assert_stops_at_control_end_count`]).
                (None, DirectAnswer::Unsupported { ticket, cause }) => {
                    assert_eq!(ticket, tickets::STRICT_STOP, "{control}: {cause}");
                    assert!(
                        on_rest && cause.contains("random-and-uuid-results"),
                        "{control}: {cause}"
                    );
                }
                (expected, other) => panic!("{control} {mode:?}: {other:?}, end {expected:?}"),
            }
        }
    }
}

/// c3934: `rm(NaN, 3.0)`, `%Float` at a NaN operand, is kk:t809-float-rem-special-operands' point
/// nan-operand, decided `nan-operand-nan`: "a NaN of the operands' format, which NaN datum not
/// named". A default-mode run records that reading and ends in end.toml's `[default_end]`,
/// `c(rm(NaN, 3.0))`, the application standing for the NaN it does not name, with no condition
/// (the reading gives it a value); a strict run stops at the point. Moved: the default run gave
/// the format's NaN literal's element, a datum no reading names (cause: a8's ruling of
/// 2026-12-01). The final is compared by its shape, krust spelling a NaN `\dv` canonically
/// (`NaNp53x11`) where end.toml keeps `NaN`.
#[test]
fn a_remainder_at_a_nan_is_a_nan_no_sentence_names() {
    let control = "c3934-floatnan3-rem-nan-operand";
    let record = control_record(control, ReadingModeArg::Default);
    assert!(
        record
            .readings
            .iter()
            .any(|taken| taken.ends_with("#nan-operand-nan")),
        "{:?}",
        record.readings
    );
    match &record.answer {
        DirectAnswer::Finals(finals) => {
            let expected = control_default_finals(control);
            assert_eq!(finals.len(), expected.len(), "{:?}", printed(finals));
            // `c` applied to the `%Float` application itself, not to a Float `\dv`.
            for final_ in finals {
                assert!(
                    matches!(final_, Pattern::Application { arguments, .. }
                        if matches!(arguments.as_slice(), [Pattern::Application { .. }])),
                    "{:?} against {expected:?}",
                    printed(finals)
                );
            }
        }
        other => panic!("{control} default: {other:?}"),
    }
    match control_record(control, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{control}: {cause}");
            assert!(
                cause.contains("float-rem-nan-operand"),
                "{control}: {cause}"
            );
        }
        other => panic!("{control} strict: {other:?}"),
    }
}

/// c3932: `rt(NaN, 2)`, `rootFloat` at a NaN and N >= 1, is kk:t844-float-root-special-operands'
/// point nan-operand, row float-root-nan-operand, decided `nan-propagates`: a NaN of binary64,
/// which datum not named, so the application has a value. A default-mode run records that
/// reading (not kk:t468-rand-uuid-results's, the point of a hook described nowhere) and ends in
/// one final, `d`, with no definedness condition (the reading gives the application a value); a
/// strict run stops at the row: end.toml's end (KRS kdt468float, c7239b274a, opens it on t844).
/// Moved: the default run recorded t468's `rest` and split on the application's definedness; the
/// strict run stopped at t468.
///
/// The same holds at the other nan-operand rows, each decided `nan-propagates` ("a NaN of ...
/// Which NaN datum is not said"): c3683 `logFloat(NaN)` (kk:t848, float-transcendental-nan-operand),
/// c3685 `maxFloat(NaN, 1.0)` (kk:t846, float-max-min-nan-operand) and c3931 `roundFloat(NaN, ..)`
/// (kk:t847, float-round-nan-operand), each ending in `d`; and c3686 `mn(2.0, NaN)`, `minFloat`
/// declared total, whose end is the application itself, `{c(mn(2.0, NaN))}`, and whose strict end
/// is open on t846 beside {t397, t400}: krust stops at t846's row first, the step's hook read
/// before the end's count. Moved: c3683, c3685 and c3931 were withheld as silences (a conditioned
/// final, t03 recorded); c3686 reached its finals by the declaration without recording t846
/// (cause: FLOATROWS-5; KRS DECIDED7 opened c3686 on t846).
#[test]
fn a_nan_operand_reads_its_rows_nan_propagates() {
    for (control, entry, row) in [
        (
            "c3932-floatnan3-root-nan-rest",
            "kk:t844-float-root-special-operands",
            "float-root-nan-operand",
        ),
        (
            "c3683-floatnan2-log-nan-rest",
            "kk:t848-float-log-tan-asin-acos-special-operands",
            "float-transcendental-nan-operand",
        ),
        (
            "c3685-floatnan2-max-nan-rest",
            "kk:t846-float-max-min-special-operands",
            "float-max-min-nan-operand",
        ),
        (
            "c3931-floatnan3-round-nan-rest",
            "kk:t847-float-round-special-operands",
            "float-round-nan-operand",
        ),
        (
            "c3686-floatnan2-min-nan-total",
            "kk:t846-float-max-min-special-operands",
            "float-max-min-nan-operand",
        ),
    ] {
        reads_its_nan_operand_row(control, entry, row);
    }
}

/// [`a_nan_operand_reads_its_rows_nan_propagates`] at one control.
fn reads_its_nan_operand_row(control: &str, entry: &str, row: &str) {
    assert!(
        control_open_entries(control)
            .iter()
            .any(|open| open == entry),
        "{control}"
    );
    assert_eq!(control_default_finals(control).len(), 1, "{control}");
    let record = control_record(control, ReadingModeArg::Default);
    assert!(
        record
            .readings
            .iter()
            .any(|taken| taken == &format!("{entry}/nan-operand#nan-propagates")),
        "{control}: {:?}",
        record.readings
    );
    assert!(
        !record
            .readings
            .iter()
            .any(|taken| taken.starts_with("kk:t468-rand-uuid-results")),
        "{control}: {:?}",
        record.readings
    );
    match &record.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(finals.len(), 1, "{control}: {:?}", printed(finals));
            for final_ in finals {
                assert!(
                    !matches!(final_, Pattern::And { .. }),
                    "{control}: an unconditioned final: {:?}",
                    printed(finals)
                );
            }
        }
        other => panic!("{control} default: {other:?}"),
    }
    match control_record(control, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{control}: {cause}");
            assert!(cause.contains(row), "{control}: {cause}");
        }
        other => panic!("{control} strict: {other:?}"),
    }
}

/// c4751: `log(Infinity)`, `logFloat` declared a function alone, is
/// kk:t848-float-log-tan-asin-acos-special-operands's point log-infinity, row float-log-infinity,
/// decided `infinity-limit` under kk:t144-float-comparisons's `ends`: `c(Infinity)`, then `d`. A
/// default-mode run records both rows and ends in end.toml's `[default_end]`, `{d}`, no
/// condition; a strict run stops at the premise float-infinity-token-order first (the end open on
/// t848 and t144). Moved: the application was withheld as a silence, a conditioned final (cause:
/// FLOATROWS-6).
#[test]
fn log_at_infinity_reads_t848s_log_infinity_row() {
    let control = "c4751-floatsup7-log-infinity-rest";
    let open = control_open_entries(control);
    for entry in [
        "kk:t848-float-log-tan-asin-acos-special-operands",
        "kk:t144-float-comparisons",
    ] {
        assert!(open.iter().any(|open| open == entry), "{control}: {open:?}");
    }
    let record = control_record(control, ReadingModeArg::Default);
    for (entry, reading) in [
        (
            "kk:t848-float-log-tan-asin-acos-special-operands",
            "#infinity-limit",
        ),
        ("kk:t144-float-comparisons", "#ends"),
    ] {
        assert!(
            record
                .readings
                .iter()
                .any(|taken| taken.starts_with(entry) && taken.ends_with(reading)),
            "{entry}{reading}: {:?}",
            record.readings
        );
    }
    match &record.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(printed(finals), control_default_finals(control));
        }
        other => panic!("{control} default: {other:?}"),
    }
    match control_record(control, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{control}: {cause}");
            assert!(
                cause.contains("float-infinity-token-order"),
                "{control}: {cause}"
            );
        }
        other => panic!("{control} strict: {other:?}"),
    }
}

/// c4431: `rt(-0.0, 3)`, `rootFloat` at a negative zero, is kk:t819-float-root-off-domain's
/// point (5), row float-root-zero-sign, decided `operand-sign`: the root of a zero is the operand
/// itself, -0.0. A default-mode run records that reading beside kk:t290-float-literal-neg-zero's
/// `written-sign` (the result rests on which zero the token names) and ends in end.toml's
/// `[default_end]`, `{c(-0.0p53x11)}`; a strict run stops at the row, the end open on t819 and
/// t290. Moved: krust read no root row there, so a strict run stopped at t290 alone, and the
/// even root `rootFloat(-0.0, 2)` was the positive zero (cause: FLOATROOT).
#[test]
fn a_root_of_a_negative_zero_reads_float_root_zero_sign() {
    let control = "c4431-floatsup-t819-root-negative-zero";
    let open = control_open_entries(control);
    for entry in [
        "kk:t819-float-root-off-domain",
        "kk:t290-float-literal-neg-zero",
    ] {
        assert!(open.iter().any(|open| open == entry), "{control}: {open:?}");
    }
    let record = control_record(control, ReadingModeArg::Default);
    for taken in [
        "kk:t819-float-root-off-domain#operand-sign",
        "kk:t290-float-literal-neg-zero#written-sign",
    ] {
        assert!(
            record.readings.iter().any(|reading| reading == taken),
            "{taken}: {:?}",
            record.readings
        );
    }
    match &record.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(
                printed(finals),
                control_default_finals(control),
                "{control}"
            );
        }
        other => panic!("{control} default: {other:?}"),
    }
    match control_record(control, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{control}: {cause}");
            assert!(cause.contains("float-root-zero-sign"), "{control}: {cause}");
        }
        other => panic!("{control} strict: {other:?}"),
    }
}

/// The native RANGEMAP controls whose runs hold a range map built by `elementRng`, `concat` or
/// `.RangeMap` reach their ends: such a writing is the range map's normal form (k-rust-a8's
/// ruling of 2026-11-29), which stands in a configuration, in an argument and in a final as the
/// map it denotes, and which the observers read. Before, a run that held one was refused there.
/// Each pinned mode's end is end.toml's: its one `[[end]]` where it states finals (c1400, c1401,
/// c1406, c1407, c1409 and c1411 in both modes), else `[default_end]` in the default mode, the
/// others' strict runs stopping at their open points (`rangemap_controls_at_an_int_sort_of_another_name_stop_at_their_open_points`).
/// Moved: c1409 was pinned in the default mode only, its strict run stopping at
/// rangemap-remove-improper-range (cause: KCore's rel51 dropped the row, kk:t717 settled at the
/// text's `M`, which `removeRng` computes with no reading in both modes).
///
/// Not pinned: c1413's default run lists `keys_list` and `values` in krust's order (class
/// `rangemap-order`), refused as a chosen value. c1415 is pinned with the other controls of
/// rangemap-choice-which-key (`t716_rangemap_choice_controls_keep_the_unnamed_choice`).
#[test]
fn rangemap_controls_reach_their_ends() {
    let both = [ReadingModeArg::Strict, ReadingModeArg::Default];
    let default = [ReadingModeArg::Default];
    for (control, modes) in [
        ("c1400-rangebuf-rangemap-in-keys-or-default", &both[..]),
        ("c1401-rangebuf-rangemap-lookup-find-range", &both[..]),
        ("c1402-rangebuf-t469-merged-find-range", &default[..]),
        ("c1403-rangebuf-t469-empty-range-element", &default[..]),
        ("c1404-rangebuf-t355-lookup-off-domain", &default[..]),
        ("c1405-rangebuf-t355-concat-overlap", &default[..]),
        ("c1406-rangebuf-t565-update", &both[..]),
        ("c1407-rangebuf-t359-remove", &both[..]),
        ("c1408-rangebuf-t717-update-improper", &default[..]),
        ("c1409-rangebuf-t717-remove-improper", &both[..]),
        ("c1410-rangebuf-t355-find-range-off-domain", &default[..]),
        ("c1411-rangebuf-rangemap-stands", &both[..]),
        ("c1412-range4-rangemap-two-maps", &default[..]),
        ("c1414-range5-t469-choice-empty", &default[..]),
    ] {
        for &mode in modes {
            let expected = control_end_in(control, mode)
                .unwrap_or_else(|| panic!("{control} {mode:?}: end.toml states no finals"));
            match control_record(control, mode).answer {
                DirectAnswer::Finals(finals) => {
                    assert_eq!(printed(&finals), expected, "{control} {mode:?}");
                }
                other => panic!("{control} {mode:?}: {other:?}"),
            }
        }
    }
}

/// The native controls of kk:t806-rangemap-non-int-arguments (settled) reach end.toml's one end in
/// both modes, taking no reading: a pair `[A, B)` one of whose bounds is a String is no range, so
/// `updateRng` (c1789) and `removeRng` (c1790) have no value at it and the start has no final; a
/// String key is in no range map, so `in_keys` is false and `lookupOrDefault` gives its default
/// (c1791, `r(false, 9)`), and `lookup` has no value (c1792), which is no point of
/// rangemap-off-domain. Before, krust read neither a String bound nor a String key, and each run
/// ended on the unevaluated hook application.
#[test]
fn t806_rangemap_controls_at_non_int_arguments_reach_their_ends() {
    for control in [
        "c1789-kdt806-t806-update-non-int-bound",
        "c1790-kdt806-t806-remove-non-int-bound",
        "c1791-kdt806-t806-key-non-int",
        "c1792-kdt806-t806-lookup-non-int",
    ] {
        for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
            let expected = control_end_in(control, mode)
                .unwrap_or_else(|| panic!("{control} {mode:?}: end.toml states no finals"));
            let record = control_record(control, mode);
            match &record.answer {
                DirectAnswer::Finals(finals) => {
                    assert_eq!(printed(finals), expected, "{control} {mode:?}");
                }
                other => panic!("{control} {mode:?}: {other:?}"),
            }
            assert!(
                !record
                    .readings
                    .iter()
                    .any(|taken| taken.contains("rangemap")),
                "{control} {mode:?}: {:?}",
                record.readings
            );
        }
    }
}

/// The native controls of kk:t841-several-sort-injections (4) over RANGEMAP reach end.toml's one
/// end in both modes, taking no reading: each text declares `inj` and `inj2` with
/// `sortInjection{}()`, so which of them K's account of subsorts is about, the injection whose
/// image of an Int the hooks read as that Int, is unstated, with no reading ([ruling.kore] (2)).
/// The bounds and the key written with `inj` are then no stated Ints, `elementRng` and `in_keys`
/// are held, and the final is the start itself: at the String key "m" (c4139), at the Int key 0
/// (c4390), and at String bounds (c4391). Before, krust read `inj` as that injection and answered
/// false, true and no final. The contrast is c1791, the same shape with `inj` alone, whose String
/// key is in no range map: `in_keys` is false there
/// (`t806_rangemap_controls_at_non_int_arguments_reach_their_ends`), and so it stays.
#[test]
fn rangemap_controls_with_several_sort_injections_hold_the_hook() {
    for control in [
        "c4139-injapart-two-injections-range-key",
        "c4390-injapart4-int-key",
        "c4391-injapart4-non-int-bounds",
        "c1791-kdt806-t806-key-non-int",
    ] {
        for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
            let expected = control_end_in(control, mode)
                .unwrap_or_else(|| panic!("{control} {mode:?}: end.toml states no finals"));
            let record = control_record(control, mode);
            match &record.answer {
                DirectAnswer::Finals(finals) => {
                    assert_eq!(printed(finals), expected, "{control} {mode:?}");
                }
                other => panic!("{control} {mode:?}: {other:?}"),
            }
            assert!(
                record.readings.is_empty() && record.picks.is_empty(),
                "{control} {mode:?}: {record:?}"
            );
        }
    }
}

/// The native controls of kk:t451-collection-member-order whose end is open on the entry (c1131
/// `Set2List` of three integers, c1132 `keys_list` and c1133 `values` of two keys whose values are
/// apart): the listing differs between models, and its application denotes it in each, so krust
/// leaves it unevaluated in every reading mode. Each run ends at one final holding the
/// application, which holds in every model, takes no reading of the entry and stops nowhere, and
/// the strict and default runs give the same final: no order of krust's is taken in either.
/// (Moved by T451RESID: a strict run stopped at collection-member-order and a default run listed by
/// krust's order recording `value-order`; this test was
/// `t451_listing_controls_stop_strictly_at_collection_member_order`.) (Moved by STOPPOLL-3: the
/// strict runs of c1132 and c1133 stopped at t396's point in their start's facts and definedness
/// decisions, accepted as a named incompleteness; that stop is now withdrawn, since the one final
/// holds the start's term, so it denotes nothing wherever the start does, in every reading, and
/// the strict runs reach the final.)
#[test]
fn t451_listing_controls_end_at_the_unevaluated_listing_in_every_mode() {
    for control in [
        "c1131-kdcollq2-t451-set2list-integers",
        "c1132-kdcollq2b-t451-keys-list-two-keys",
        "c1133-kdcollq2b-t451-values-apart",
    ] {
        let finals = [ReadingModeArg::Strict, ReadingModeArg::Default].map(|mode| {
            let record = control_record(control, mode);
            assert!(
                !record
                    .readings
                    .iter()
                    .any(|taken| taken.contains("collection-member-order")),
                "{control} {mode:?}: {record:?}"
            );
            match &record.answer {
                DirectAnswer::Finals(finals) if finals.len() == 1 => printed(finals),
                other => panic!("{control} {mode:?}: {other:?}"),
            }
        });
        assert_eq!(finals[0], finals[1], "{control}");
    }
}

/// Whether `answer`, of a run in `mode`, is the strict stop at kk:t396-ctor-attribute-alone's
/// point (constructor-attribute-meaning), a named incompleteness the strict run of c1130 meets.
/// Its keys are free constructors that `constructor{}()` alone states apart; the separation reads
/// them through t396's point, which a strict run stops at, and the loop-head poll (the start
/// state's own normalization, `search`'s `polled_phase`) raises that stop where it was formerly
/// recorded and lost. It is not the start's facts or definedness decision, whose stop a run
/// withdraws where every final keeps the start's definedness (STOPPOLL-3): the normalization
/// computes the listing, so the final is not the start's term. Every reading of
/// t396 states two such constructors apart (its (4) leaves open only no junk and constructors a
/// sentence equates), so the stop is no part of the end: krust-t396unify (t396 (4): free
/// constructors reading-free) reads nothing there, and the strict runs reach the catalogue finals
/// again. Only a strict run, and only this stop, is accepted.
fn strict_t396_stop(mode: ReadingModeArg, answer: &DirectAnswer) -> bool {
    mode == ReadingModeArg::Strict
        && matches!(
            answer,
            DirectAnswer::Unsupported { ticket, cause }
                if *ticket == tickets::STRICT_STOP
                    && cause.contains("strict stop at the parameter constructor-attribute-meaning")
        )
}

/// The native FLOAT controls whose ends are open on kk:t142-float-inexact-rounding: an inexact
/// `Int2Float` at a tie of either parity (c327, c1756) and an inexact `roundFloat` (c1335, a
/// binary64 0.1 into binary32; c1336, a tie). A strict run stops at float-inexact-conversion; a
/// default-mode run takes the registry's default `nearest-even`, records it by that reading (no
/// krust pick), and ends in end.toml's `[default_end]`. Moved: both modes ended in the
/// nearest-even finals and recorded nothing (cause: the hooks rounded to nearest-even under the
/// local amendment AM-4 and never asked the row).
#[test]
fn float_inexact_conversion_controls_stop_strict_and_record_the_default() {
    let nearest_even = k_rust_backend::open_point::Parameter::named("float-inexact-conversion")
        .unwrap()
        .reading_id("nearest-even");
    for control in [
        "c327-floatslice-t142-int2float-inexact",
        "c1756-kdfollowa-t142-int2float-down",
        "c1335-float-round-t142-inexact",
        "c1336-float-round-t142-tie",
    ] {
        match control_record(control, ReadingModeArg::Strict).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::STRICT_STOP, "{control}: {cause}");
                assert!(
                    cause.contains("float-inexact-conversion"),
                    "{control}: {cause}"
                );
            }
            other => panic!("{control} strict: {other:?}"),
        }
        let record = control_record(control, ReadingModeArg::Default);
        match &record.answer {
            DirectAnswer::Finals(finals) => {
                assert_eq!(
                    printed(finals),
                    control_default_mode_finals(control),
                    "{control}"
                );
            }
            other => panic!("{control} default: {other:?}"),
        }
        assert!(
            record.readings.contains(&nearest_even),
            "{control}: {record:?}"
        );
        assert!(record.picks.is_empty(), "{control}: {record:?}");
    }
}

/// The configuration term of a final: the first conjunct of its top-level `\and`, the final
/// itself where it is no conjunction, printed compactly.
fn final_term(final_: &Pattern) -> String {
    match final_ {
        Pattern::And { arguments, .. } if !arguments.is_empty() => {
            Printer::compact().print_pattern(&arguments[0])
        }
        other => Printer::compact().print_pattern(other),
    }
}

/// The native controls of kk:t716-rangemap-choice-which-key at a range map binding two or more
/// keys, in both modes. The row is decided `rest`: in each interpretation `choice(M)` is one key
/// `M` binds, the same at every writing, and no sentence names which, so a default-mode run takes
/// `rest` as any decided default, records it, takes no pick, and computes no key. Every final
/// keeps the application `ch(M)`, which denotes the right key in every model:
///
/// - c1415 (`t(ch(M))`) and c2182 (`c(eqk([ch(M)], [10]))`) end at `[default_end]` exactly.
/// - c2131 (`t(10) => u`, 10 a key `M` binds) ends at `[default_end]`'s two branches, `t(ch(M))`
///   where `ch(M)` is not 10 and `u` where it is: the `u` branch the least key 0 lost.
/// - c2130 (`t(5) => u`, 5 bound by no map) and c2133 (`p(X, X) => same` at two maps of
///   disjoint keys) end at `[default_end]`'s term and also at a branch whose condition equates
///   `ch(M)` with a key `M` does not bind, or the two choices: unsatisfiable in every model, so
///   sound, and coarser than `[default_end]`, since krust's matcher does not read that `ch(M)` is
///   one of `M`'s keys (pinned as it stands, so that reading it shows here).
///
/// A strict run stops at rangemap-choice-which-key. end.toml's strict end is no longer open on the
/// row at c1415 (DEEPREVIEW Q23 (a), a8, 2026-12-11): every reading's models are models of the
/// unnamed list, so the strict end is that list, `[default_end]`'s before; krust's strict run,
/// frozen, still stops (lane STRICTFORM's report). The others stay open, on the row and on the
/// count of the term a step writes (STRICTSWEEP's rule 1).
///
/// Moved: c1415's, c2130's, c2131's and c2133's default runs answered `t(0)` or `p(0, 20)`, and
/// c2182's `c(false)`, by krust's pick `least-first`, the least key, a value models of `rest`
/// choosing another key falsify (c2131 then steps to `u`, c2182 gives `c(true)`) (cause: a8's
/// ruling of 2026-12-04, T716REST).
#[test]
fn t716_rangemap_choice_controls_keep_the_unnamed_choice() {
    let rest = k_rust_backend::open_point::Parameter::named("rangemap-choice-which-key")
        .unwrap()
        .reading_id("rest");
    for (control, exact, extra) in [
        ("c1415-range5-t716-choice-rest", true, None),
        ("c2182-choiceeq2-t716-keq-bound-key", true, None),
        ("c2131-choicekeys-t716-bound-key-open", false, None),
        (
            "c2130-choicekeys-t716-unbound-key-apart",
            false,
            Some("Lblu{}()"),
        ),
        (
            "c2133-choicekeys-t716-disjoint-maps-apart",
            false,
            Some("Lblsame{}()"),
        ),
    ] {
        let expected = control_default_mode_finals(control);
        let record = control_record(control, ReadingModeArg::Default);
        assert!(record.picks.is_empty(), "{control}: {record:?}");
        assert!(record.readings.contains(&rest), "{control}: {record:?}");
        let DirectAnswer::Finals(finals) = &record.answer else {
            panic!("{control} default: {record:?}");
        };
        if exact {
            assert_eq!(printed(finals), expected, "{control}");
        } else {
            let mut terms: BTreeSet<String> = finals.iter().map(final_term).collect();
            let wanted: BTreeSet<String> = expected
                .iter()
                .map(|final_| final_term(&parse_pattern(final_).unwrap()))
                .collect();
            if let Some(extra) = extra {
                assert!(terms.remove(&compact(extra)), "{control}: {terms:?}");
            }
            assert_eq!(terms, wanted, "{control}");
            assert_eq!(finals.len(), expected.len() + usize::from(extra.is_some()));
        }
        match control_record(control, ReadingModeArg::Strict).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::STRICT_STOP, "{control}: {cause}");
                assert!(
                    cause.contains("rangemap-choice-which-key"),
                    "{control}: {cause}"
                );
            }
            other => panic!("{control} strict: {other:?}"),
        }
        assert!(
            control_open_entries(control).contains(&"kk:t716-rangemap-choice-which-key".to_owned())
                || control_end_in(control, ReadingModeArg::Strict).as_ref() == Some(&expected),
            "{control}"
        );
    }
}

/// The native controls of kk:t764-array-sort's pair, in both modes: c1250 holds `arr(.List, 2, 0)`
/// and `arr(ListItem(0), 2, 0)` as written, c1263 the second as an evaluated update writes its
/// list, `.List ListItem(0)`; each beside `arr(ListItem(1), 2, 0)`, a different map. The row
/// array-value-identity is decided `rest`: arr's no-confusion instance at the pair is held open,
/// so `==K` at the pair stays applied while the neighbour's is `false`. A default-mode run records
/// `rest` and ends at `[default_end]` exactly, `c(eqk([A], [B]), false)`; a strict run stops at
/// the row, the strict end being open on the entry. Moved: both modes gave `c(false, false)`
/// with no reading, representations taken silently (KDIFF W1; ticket krust-array-value-identity).
#[test]
fn t764_array_pair_controls_keep_keq_applied() {
    let rest = k_rust_backend::open_point::Parameter::named("array-value-identity")
        .unwrap()
        .reading_id("rest");
    for control in [
        "c1250-kdt764val-t764-rest-pair",
        "c1263-kdt764fix-t764-evaluated-update",
    ] {
        let record = control_record(control, ReadingModeArg::Default);
        assert!(record.picks.is_empty(), "{control}: {record:?}");
        assert!(record.readings.contains(&rest), "{control}: {record:?}");
        let DirectAnswer::Finals(finals) = &record.answer else {
            panic!("{control} default: {record:?}");
        };
        assert_eq!(
            printed(finals),
            control_default_mode_finals(control),
            "{control}"
        );
        match control_record(control, ReadingModeArg::Strict).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::STRICT_STOP, "{control}: {cause}");
                assert!(cause.contains("array-value-identity"), "{control}: {cause}");
            }
            other => panic!("{control} strict: {other:?}"),
        }
        assert!(
            control_open_entries(control).contains(&"kk:t764-array-sort".to_owned()),
            "{control}"
        );
    }
}

/// The native controls of kk:t451-collection-member-order at two or more members: `SET.choice`
/// and `MAP.choice` (c422 to c425, c780, c781), `Set2List` (c1131), `keys_list` (c1132) and
/// `values` of two different values (c1133). The text gives each application exactly one value
/// and names none, and which member or order it is differs between the interpretations of every
/// reading of the point, so the end is the application itself, unevaluated, which denotes the
/// right element in every model (ruling a8, 2026-11-30; SCHEMA.md 2.3): settled, in both modes,
/// with no reading recorded. The finals are those of each control's `end.toml` on KRS's branches
/// kdchoiceres and kdlistres (batches 2 and 3), not yet on main, whose `end.toml` still refuses
/// the default-mode end; once they land, read them with `control_finals`. (Moved: krust's
/// default run took `value-order` and gave its least member or increasing listing, and a strict
/// run stopped at the point.) (Moved by STOPPOLL-3: the strict runs of c422, c1132 and c1133
/// stopped at t396's point in their start's facts and definedness decisions, accepted as a named
/// incompleteness. Each final holds the start's term, so where two members coincide and the
/// collection has no value, the final denotes nothing as the start does, pointwise, in every
/// reading: no claim rests on the point, and the run withdraws the stop, naming it on the
/// final's path (`withdrawn-start-stop`). c425's stop stands ([`c425_strict_stop`]).)
#[test]
fn t451_controls_end_at_the_unevaluated_application() {
    for (control, end) in [
        (
            "c422-nd-t451-choice-numerals",
            r#"Lblr{}(Lblch{}(Lblcat{}(Lblit{}(Lblk{}(\dv{SortN{}}("10"))), Lblit{}(Lblk{}(\dv{SortN{}}("9"))))))"#,
        ),
        (
            "c423-nd-t451-choice-written-order",
            r#"Lblr{}(Lblch{}(Lblcat{}(Lblit{}(Lblk{}(\dv{SortN{}}("1"))), Lblit{}(Lblk{}(\dv{SortN{}}("2"))))))"#,
        ),
        (
            "c424-nd-t451-map-choice",
            r#"Lblr{}(Lblch{}(Lblmerge{}(Lblbind{}(Lblk{}(\dv{SortN{}}("1")), Lblk{}(\dv{SortN{}}("9"))), Lblbind{}(Lblk{}(\dv{SortN{}}("2")), Lblk{}(\dv{SortN{}}("0"))))))"#,
        ),
        (
            "c425-nd-choice-unnamed",
            r#"Lblr{}(Lblch{}(Lblcat{}(Lblit{}(Lblj{}(Lblf{}())), Lblit{}(Lblk{}(\dv{SortN{}}("1"))))))"#,
        ),
        (
            "c780-nd-t451-choice-int-injections",
            r#"Lblr{}(Lblch{}(Lblcat{}(Lblit{}(inj{SortN{}, SortKItem{}}(\dv{SortN{}}("10"))), Lblcat{}(Lblit{}(inj{SortN{}, SortKItem{}}(\dv{SortN{}}("11"))), Lblit{}(inj{SortN{}, SortKItem{}}(\dv{SortN{}}("9")))))))"#,
        ),
        (
            "c781-nd-choice-inj-source-below",
            r#"Lblr2{}(Lblch{}(Lblcat{}(Lblit{}(inj{SortA{}, SortKItem{}}(Lbla{}())), Lblit{}(inj{SortN{}, SortKItem{}}(\dv{SortN{}}("1"))))), Lblch{}(Lblcat{}(Lblit{}(inj{SortN{}, SortKItem{}}(\dv{SortN{}}("1"))), Lblit{}(inj{SortZ{}, SortKItem{}}(Lblz{}())))))"#,
        ),
        (
            "c1131-kdcollq2-t451-set2list-integers",
            r#"Lblr{}(Lbls2l{}(Lblcat{}(Lblel{}(inj{SortN{}, SortKItem{}}(\dv{SortN{}}("10"))), Lblcat{}(Lblel{}(inj{SortN{}, SortKItem{}}(\dv{SortN{}}("11"))), Lblel{}(inj{SortN{}, SortKItem{}}(\dv{SortN{}}("9")))))))"#,
        ),
        (
            "c1132-kdcollq2b-t451-keys-list-two-keys",
            r#"Lblr{}(Lblkl{}(Lblmerge{}(Lblbind{}(Lblk{}(\dv{SortN{}}("1")), Lblk{}(\dv{SortN{}}("9"))), Lblbind{}(Lblk{}(\dv{SortN{}}("2")), Lblk{}(\dv{SortN{}}("0"))))))"#,
        ),
        (
            "c1133-kdcollq2b-t451-values-apart",
            r#"Lblr{}(Lblvals{}(Lblmerge{}(Lblbind{}(Lblk{}(\dv{SortN{}}("1")), Lblk{}(\dv{SortN{}}("9"))), Lblbind{}(Lblk{}(\dv{SortN{}}("2")), Lblk{}(\dv{SortN{}}("0"))))))"#,
        ),
    ] {
        for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
            let record = control_record(control, mode);
            match &record.answer {
                DirectAnswer::Finals(finals) => {
                    assert_eq!(printed(finals), [compact(end)], "{control} {mode:?}");
                }
                // c425's strict stop at t397's point, a named incompleteness
                // ([`c425_strict_stop`]).
                answer if control == "c425-nd-choice-unnamed" && c425_strict_stop(mode, answer) => {
                }
                other => panic!("{control} {mode:?}: {other:?}"),
            }
            assert!(
                record
                    .readings
                    .iter()
                    .all(|taken| !taken.contains("collection-member-order")),
                "{control} {mode:?}: {:?}",
                record.readings
            );
        }
    }
}

/// Whether `answer`, of c425's run in `mode`, is the strict stop at
/// kk:t397-functional-attribute-alone's point (`functional-attribute-meaning`), a named
/// incompleteness. c425 (`f : -> P`, function and functional, no equation; the start
/// `r(ch(cat(it(k(1)), it(j(f())))))`) asks it through the `\ceil` of `f()` in its start's facts
/// decision (a polled stop) and again in its definedness decision, where the simplification of
/// that `\ceil` raises it (`rewrite::initial_definedness`). The end does not rest on it
/// (end.toml's argument: the final holds the start's term, so it denotes nothing wherever the
/// start does). The start-phase withdrawal (STOPPOLL-3) takes only a decision that stopped and
/// still gave the start's definedness; a raised point leaves the obligation `\ceil(f())` open,
/// and carried into the start's step as its definedness it asks the point again there (traced:
/// a held run met it at depth 0), so the stop stands. Open for a8: whether a step whose subject
/// is the start itself, unchanged, may leave the carried `\ceil` unasked.
fn c425_strict_stop(mode: ReadingModeArg, answer: &DirectAnswer) -> bool {
    mode == ReadingModeArg::Strict
        && matches!(
            answer,
            DirectAnswer::Unsupported { ticket, cause }
                if *ticket == tickets::STRICT_STOP
                    && cause.contains("strict stop at the parameter functional-attribute-meaning)")
        )
}

/// c1130: `keys_list` and `Set2List` of one member or none, and `values` of two bindings that
/// share one value, list the same in every order, so no reading of kk:t451-collection-member-order
/// parts the end, which is end.toml's computed listing in both modes.
#[test]
fn c1130_listings_that_no_order_parts_are_computed() {
    let control = "c1130-kdcollq2-t451-lists-value-order";
    for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
        match control_record(control, mode).answer {
            DirectAnswer::Finals(finals) => {
                assert_eq!(printed(&finals), control_finals(control), "{mode:?}");
            }
            // The strict stop at t396's point, a named incompleteness ([`strict_t396_stop`]).
            answer if strict_t396_stop(mode, &answer) => {}
            other => panic!("{mode:?}: {other:?}"),
        }
    }
}

/// c56-h3-keq-true: `KEQUAL.eq` at `(K, K) : B`, `B` hooked `BOOL.Bool` under another name than
/// `SortBool`. The library's value `true` is a Boolean, an element of `B` (kk:t405-hook-attribute
/// D), so it stands at the declared sort as `\dv{SortB{}}("true")` (kk:t207-hook-result-sort
/// (1)). Before, the evaluator's `\dv{SortBool{}}` was dropped as of another sort, and the run
/// stopped at an unevaluated `KEQUAL.eq`.
///
/// `true` identifies the element `kseq(k(7), dotk)` denotes with the one `kseq(k(07), dotk)`
/// denotes, the same term once the literals are one integer. `k` is a constructor
/// kk:t400-ctor-functional's reader's test selects ([ruling.kore] (3): a symbol sentence at
/// `SortKItem`, no `function{}()`), so its written one-value axiom states its at most one value
/// only under `one-value` ([ruling.kore] (1), (4); ruling a8 (ii)). Under `at-least-one`, `k(7)`
/// may denote two elements, which `KEQUAL.eq` also compares with each other, so `true` rests on
/// the count (ruling a8, which sites ask t400 (3')): a default-mode run records `one-value` and
/// ends in end.toml's finals, and a strict run stops at constructor-term-value-count. c57 (the
/// literals apart, `false` by apartness) asks nothing there and is the contrast. end.toml's
/// argument still says no unsettled entry bears on c56's end (reported to e1 and a8 for
/// c57's shape: open on kk:t400-ctor-functional, `[default_end]` `c(true)`), so the finals are
/// read as a default-mode run's.
#[test]
fn c56_keq_at_a_bool_sort_of_another_name_answers_its_end() {
    let control = "c56-h3-keq-true";
    let default = control_record(control, ReadingModeArg::Default);
    match &default.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(printed(finals), control_default_mode_finals(control));
        }
        other => panic!("{other:?}"),
    }
    // `k` is written `functional{}()` too, so its at most one value rests on the pair, t400's
    // `one-value` or t397's `functional-axiom`, either sufficing (ruling a8, 2026-12-02: the
    // pair at every site asking t400's at-most part): a default run records both.
    assert_eq!(
        default.readings,
        [
            "kk:t397-functional-attribute-alone#functional-axiom",
            "kk:t400-ctor-functional#one-value"
        ]
    );
    match control_record(control, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{cause}");
            assert!(cause.contains("constructor-term-value-count"), "{cause}");
        }
        other => panic!("{other:?}"),
    }
}

// c58-h3-keq-ctors-apart's KEQUAL part with its apartness carried by `constructor{}()`, not by
// written facts (c58's own, which the c58 test below reads): `a` and `b` two constructors of KItem.
const KEQ_CTORS_APART: &str = r#"
[]
module M
  sort SortS{} []
  sort SortK{} []
  sort SortKItem{} []
  hooked-sort SortB{} [hook{}("BOOL.Bool")]
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{}(SortB{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), functional{}(), injective{}()]
  symbol dotk{}() : SortK{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbla{}() : SortKItem{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblb{}() : SortKItem{} [constructor{}(), functional{}(), injective{}()]
  hooked-symbol Lbleqk{}(SortK{}, SortK{}) : SortB{} [function{}(), total{}(), functional{}(), hook{}("KEQUAL.eq")]
  hooked-symbol Lblnek{}(SortK{}, SortK{}) : SortB{} [function{}(), total{}(), functional{}(), hook{}("KEQUAL.ne")]
  symbol Lbld{}(SortB{}, SortB{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lblgo{}(), \top{SortS{}}()), Lbld{}(Lbleqk{}(kseq{}(Lbla{}(), dotk{}()), kseq{}(Lblb{}(), dotk{}())), Lblnek{}(kseq{}(Lbla{}(), dotk{}()), kseq{}(Lblb{}(), dotk{}())))) []
endmodule []
"#;

/// The KEQUAL part of c58-h3-keq-ctors-apart and c57-h3-keq-literals-apart: `KEQUAL.eq` and
/// `KEQUAL.ne` of two different sequences at `(K, K) : B`, `B` hooked `BOOL.Bool`. The values
/// `false` and `true` are Booleans, elements of `B`, and stand at the declared sort
/// (kk:t405-hook-attribute D; kk:t207-hook-result-sort (1)): the final is
/// `d(\dv{SortB{}}("false"), \dv{SortB{}}("true"))`, c57's shape with c58's arguments, in a
/// default run, which reads the pair of the `d(..)` its rule wrote (`d` is written
/// `functional{}()`). A strict run stops there at both points of the pair together
/// ([`assert_stops_at_end_pair`]; T400-END, ruling a8 2026-12-02). `a` and `b` are apart by
/// `constructor{}()` alone, no written sentence, and no sentence equates their terms, so every
/// reading of kk:t396-ctor-attribute-alone states their distinctness (reason (4); corrected
/// ruling a8, 2026-12-01): the default run records no reading of that point beside the pair,
/// and the strict stop is at the pair, not at it. (The contrast where the readings part, a
/// constructor against one that heads an equation, is `term::head`'s
/// `constructor_grounds_part_kseq_injections_and_domain_values`.)
#[test]
fn keq_of_apart_sequences_at_a_bool_sort_of_another_name_is_false_there() {
    let (strict, default) = strict_and_default(KEQ_CTORS_APART, "M", "Lblgo{}()");
    match &default.answer {
        DirectAnswer::Finals(finals) => assert_eq!(
            printed(finals),
            [compact(
                r#"Lbld{}(\dv{SortB{}}("false"), \dv{SortB{}}("true"))"#
            )]
        ),
        other => panic!("{other:?}"),
    }
    assert_eq!(default.readings, ONE_VALUE_PAIR);
    assert_stops_at_end_pair(&strict, "strict");
}

/// c57-h3-keq-literals-apart: `KEQUAL.eq` and `KEQUAL.ne` of `kseq(k(7), dotk)` and
/// `kseq(k(8), dotk)` at `(K, K) : B`. The two literals of `N`, a sort hooked `INT.Int` alone, are
/// different integers and so apart (kk:t405-hook-attribute [ruling.kore] (3)); `k` and `kseq` are
/// one way by written facts, which carry that apartness up to the sequences. The default-mode end
/// is end.toml's `c(false, true)`, read by a default run as `one-value` of the `c(..)` its rule
/// wrote. end.toml's strict end is open on kk:t400-ctor-functional (the final's `c(..)` reaching
/// one element in one model and two in another, t400's at-least-one). An ordinary step does not
/// ask the count (ruling a8, which sites ask t400: the end it writes is the same under both
/// readings, and a `false` equality is no decision by identity), but the end does: a8 ruled
/// (2026-12-02) that the strict end at a rule-written, t400-selected constructor is the stop at
/// its count, so the strict run stops there ([`assert_stops_at_end_count`]).
#[test]
fn c57_keq_of_sequences_of_apart_literals_answers_its_end() {
    end_at_a_rule_written_constructor("c57-h3-keq-literals-apart");
}

/// c58-h3-keq-ctors-apart: `KEQUAL.eq` of `kseq(a, dotk)` and `kseq(b, dotk)`, where the text writes
/// that `a` and `b` are apart and that `kseq` is one way, so the sequences are different elements.
/// The default-mode end is end.toml's `c(false)`; the strict run stops at the count of the `c(..)`
/// its rule wrote, as at c57.
#[test]
fn c58_keq_of_sequences_of_written_apart_items_answers_its_end() {
    end_at_a_rule_written_constructor("c58-h3-keq-ctors-apart");
}

/// The native control `control`'s default run ends in end.toml's finals for a default-mode run,
/// reading `one-value` alone, and its strict run stops at the count of the end its rule wrote
/// ([`assert_stops_at_end_count`]).
#[track_caller]
fn end_at_a_rule_written_constructor(control: &str) {
    let default = control_record(control, ReadingModeArg::Default);
    match &default.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(
                printed(finals),
                control_default_mode_finals(control),
                "{control}"
            );
        }
        other => panic!("{control}: {other:?}"),
    }
    assert_eq!(default.readings, [ONE_VALUE], "{control}");
    assert_stops_at_end_count(
        &control_record(control, ReadingModeArg::Strict),
        VALUE_COUNT,
        control,
    );
}

// c58-h3-keq-ctors-apart without its fact that `a` and `b` are apart: some models make them one
// element and others two, so `eqk(kseq(a, dotk), kseq(b, dotk))` is true in some and false in
// others.
const KEQ_ITEMS_UNDECIDED: &str = r#"
[]
module M
  sort SortS{} []
  sort SortK{} []
  sort SortKItem{} []
  hooked-sort SortB{} [hook{}("BOOL.Bool")]
  symbol Lblgo{}() : SortS{} []
  symbol Lblc{}(SortB{}) : SortS{} []
  symbol kseq{}(SortKItem{}, SortK{}) : SortK{} []
  symbol dotk{}() : SortK{} []
  symbol Lbla{}() : SortKItem{} []
  symbol Lblb{}() : SortKItem{} []
  hooked-symbol Lbleqk{}(SortK{}, SortK{}) : SortB{} [function{}(), total{}(), hook{}("KEQUAL.eq")]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}(K0:SortB{}))) []
  axiom{R} \exists{R} (Val:SortK{}, \equals{SortK{}, R} (Val:SortK{}, kseq{}(K0:SortKItem{}, K1:SortK{}))) []
  axiom{R} \exists{R} (Val:SortK{}, \equals{SortK{}, R} (Val:SortK{}, dotk{}())) []
  axiom{R} \exists{R} (Val:SortKItem{}, \equals{SortKItem{}, R} (Val:SortKItem{}, Lbla{}())) []
  axiom{R} \exists{R} (Val:SortKItem{}, \equals{SortKItem{}, R} (Val:SortKItem{}, Lblb{}())) []
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblgo{}(), Lblc{}(X0:SortB{}))) []
  axiom{} \implies{SortK{}} (\and{SortK{}} (kseq{}(X0:SortKItem{}, X1:SortK{}), kseq{}(Y0:SortKItem{}, Y1:SortK{})), kseq{}(\and{SortKItem{}} (X0:SortKItem{}, Y0:SortKItem{}), \and{SortK{}} (X1:SortK{}, Y1:SortK{}))) []
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lblc{}(Lbleqk{}(kseq{}(Lbla{}(), dotk{}()), kseq{}(Lblb{}(), dotk{}())))) []
endmodule []
"#;

// c57-h3-keq-literals-apart without its fact that `k` is one way: some models send 7 and 8 to one
// item, so the two sequences are one element there and two elsewhere.
const KEQ_LITERALS_UNDECIDED: &str = r#"
[]
module M
  sort SortS{} []
  sort SortK{} []
  sort SortKItem{} []
  hooked-sort SortN{} [hook{}("INT.Int")]
  hooked-sort SortB{} [hook{}("BOOL.Bool")]
  symbol Lblgo{}() : SortS{} []
  symbol Lblc{}(SortB{}, SortB{}) : SortS{} []
  symbol kseq{}(SortKItem{}, SortK{}) : SortK{} []
  symbol dotk{}() : SortK{} []
  symbol Lblk{}(SortN{}) : SortKItem{} []
  hooked-symbol Lbleqk{}(SortK{}, SortK{}) : SortB{} [function{}(), total{}(), hook{}("KEQUAL.eq")]
  hooked-symbol Lblnek{}(SortK{}, SortK{}) : SortB{} [function{}(), total{}(), hook{}("KEQUAL.ne")]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}(K0:SortB{}, K1:SortB{}))) []
  axiom{R} \exists{R} (Val:SortK{}, \equals{SortK{}, R} (Val:SortK{}, kseq{}(K0:SortKItem{}, K1:SortK{}))) []
  axiom{R} \exists{R} (Val:SortK{}, \equals{SortK{}, R} (Val:SortK{}, dotk{}())) []
  axiom{R} \exists{R} (Val:SortKItem{}, \equals{SortKItem{}, R} (Val:SortKItem{}, Lblk{}(K0:SortN{}))) []
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblgo{}(), Lblc{}(X0:SortB{}, X1:SortB{}))) []
  axiom{} \implies{SortK{}} (\and{SortK{}} (kseq{}(X0:SortKItem{}, X1:SortK{}), kseq{}(Y0:SortKItem{}, Y1:SortK{})), kseq{}(\and{SortKItem{}} (X0:SortKItem{}, Y0:SortKItem{}), \and{SortK{}} (X1:SortK{}, Y1:SortK{}))) []
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lblc{}(Lbleqk{}(kseq{}(Lblk{}(\dv{SortN{}}("7")), dotk{}()), kseq{}(Lblk{}(\dv{SortN{}}("8")), dotk{}())), Lblnek{}(kseq{}(Lblk{}(\dv{SortN{}}("7")), dotk{}()), kseq{}(Lblk{}(\dv{SortN{}}("8")), dotk{}())))) []
endmodule []
"#;

/// c57's and c58's texts without the fact that sets their sequences apart: `KEQUAL.eq` of them is
/// true in some models and false in others, which the evaluator cannot tell. The run does not
/// present the state holding the unevaluated `eqk` (and `nek`) as a final, which would read as
/// the semantics' answer; it stops at the hook, as it does for one on constructor-like arguments.
/// Before, both texts answered that state as their one final in both modes.
#[test]
fn keq_of_sequences_not_known_apart_stops_at_the_hook() {
    for text in [KEQ_ITEMS_UNDECIDED, KEQ_LITERALS_UNDECIDED] {
        for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
            match direct_record(text, "M", "Lblgo{}()", BUDGET, mode)
                .unwrap()
                .answer
            {
                DirectAnswer::Unsupported { ticket, cause } => {
                    assert_eq!(ticket, tickets::HOOK, "{mode:?}: {cause}");
                    assert!(cause.contains("KEQUAL"), "{mode:?}: {cause}");
                }
                other => panic!("{mode:?}: {other:?}"),
            }
        }
    }
}

/// c59-h3-keq-undecided: c58's text with `e` in `b`'s place and no fact that sets `a` and `e`
/// apart, so `eqk` of the two sequences is true in some models and false in others. end.toml's end
/// is unsupported (kore.k's KK-WAVE0-L3-UNSTATED); krust stops at the hook in both modes. Before,
/// it answered the state holding the unevaluated `eqk` as its one final.
#[test]
fn c59_keq_of_sequences_not_known_apart_is_unsupported() {
    let control = "c59-h3-keq-undecided";
    for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
        match control_record(control, mode).answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::HOOK, "{mode:?}: {cause}");
            }
            other => panic!("{mode:?}: {other:?}"),
        }
    }
}

/// c1203-kdparam-t207-free-other-sig: `fr` hooked `FFI.free` at `(N) : N`, `N` hooked `INT.Int`.
/// The library's value `.K` is no integer, so it lies outside the declared result sort, the
/// point kk:t207-hook-result-sort (7). A strict run stops there, naming the row
/// hook-at-declared-sort. Under its decided default `hook-carries` (the row's scope note at (7))
/// `fr(5)` has no value; go's right side then denotes nothing, and under t03's default
/// `applied-blocks` go has no successor and is no final: the end is no finals, both readings
/// recorded. Before, every mode stopped at `FFI.free` having no evaluator (after the load, which
/// refused `\dv{SortN{}}` for want of hasDomainValues). end.toml states the same: the end open on
/// t207 and t03, and `[default_end]` no finals under those two defaults.
#[test]
fn c1203_free_at_an_int_sort_has_no_value_under_hook_carries() {
    let control = "c1203-kdparam-t207-free-other-sig";
    match control_record(control, ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{cause}");
            assert!(cause.contains("hook-at-declared-sort"), "{cause}");
        }
        other => panic!("strict: {other:?}"),
    }
    let record = control_record(control, ReadingModeArg::Default);
    match &record.answer {
        DirectAnswer::Finals(finals) => assert!(finals.is_empty(), "{finals:?}"),
        other => panic!("default: {other:?}"),
    }
    for reading in [
        "kk:t207-hook-result-sort#hook-carries",
        "kk:t03-applied-rule-blocks#applied-blocks",
    ] {
        assert!(
            record.readings.iter().any(|taken| taken == reading),
            "{reading}: {:?}",
            record.readings
        );
    }
}

/// The native Float controls whose finals hold a binary32 or binary64 value in range: c326's
/// maxValueFloat, Int2Float of -3 and the literal 0.1, c932's MAP.lookup value 2.0 at a KItem
/// hooked FLOAT.Float, and the t142 pair's Int2Float at a tie, c327 (2^24 + 1) and c1756
/// (2^24 + 3), under the decided nearest-even. krust's values were the datums end.toml derives;
/// its finals wrote them in its own term text, a decimal rounded to 9 or 17 digits
/// (`1.67772160e+07p24x8`, `3.40282347e+38p24x8`), where end.toml writes each in kore.k's one
/// spelling of a number, the datum's exact decimal expansion and `pNxM`
/// (`16777216.0p24x8`, `340282346638528859811704183484516925440.0p24x8`). Both name one datum, so
/// the disagreement was spelling alone, which SCHEMA.md 2.3 ("What stays out") leaves to the
/// writers. krust now writes a final's Float `\dv`s in kore.k's spelling
/// (`direct_answer::normal_end`, stage 2), as the Haskell and LLVM legs do, and each pinned mode's
/// end is end.toml's (`control_end_in`): c932 in both modes, c326 and the t142 pair in the
/// default mode (the pair's `[default_end]`). A strict run of c326 stops at the count of the
/// `c(..)` its rule wrote, at the points its end.toml opens that end on
/// ([`assert_stops_at_control_end_count`]; moved from t400's point alone when the pair's stop
/// became the joint set, cdf057eb9a, and e5-t400end opened c326 on {t397, t400}).
#[test]
fn float_controls_answer_their_values_in_kore_ks_spelling() {
    let both = [ReadingModeArg::Strict, ReadingModeArg::Default];
    let default = [ReadingModeArg::Default];
    let control = "c326-floatslice-host-values";
    assert_stops_at_control_end_count(
        &control_record(control, ReadingModeArg::Strict),
        &control_open_entries(control),
        control,
    );
    for (control, modes) in [
        (control, &default[..]),
        ("c932-kdnank-nan-spelling-map", &both[..]),
        ("c327-floatslice-t142-int2float-inexact", &default[..]),
        ("c1756-kdfollowa-t142-int2float-down", &default[..]),
    ] {
        for &mode in modes {
            let expected = control_end_in(control, mode)
                .unwrap_or_else(|| panic!("{control} {mode:?}: end.toml states no finals"));
            match control_record(control, mode).answer {
                DirectAnswer::Finals(finals) => {
                    assert_eq!(printed(&finals), expected, "{control} {mode:?}");
                }
                other => panic!("{control} {mode:?}: {other:?}"),
            }
        }
    }
}

/// c323-floatslice-host-format: `go => c(abs(1.5p20x8))`, a Float of the format p20x8, 20 bits
/// of precision and 8 of exponent (domains.md:1484-1490). 3/2 is `1.1` in binary, a datum of
/// every format of precision at least 2, so the literal's value is 3/2 and `absFloat` of it is
/// 3/2 (domains.md:1578), a number, which reads no Float open point: a default run ends in the
/// one final `c` of 3/2 in p20x8, written in kore.k's one spelling, reading only the pair of the
/// `c(..)` its rule wrote; a strict run stops at that count ([`assert_stops_at_end_count`]), no
/// Float point before it. krust computes the exact
/// operations at every format whose fields are at least 2, so this is the end end.toml's argument
/// names for a host that computes the format; end.toml's strict end is open on {t397, t400} and
/// its [default_end] is this final; kore.k's run answers the FLOAT-FORMAT ticket under FLOW's
/// expectation waiver, since kore.k calls its host at binary32 and binary64 alone
/// (`ticketFloatFormat`).
#[test]
fn a_float_of_a_format_other_than_binary32_and_binary64_reaches_its_value() {
    let control = "c323-floatslice-host-format";
    let expected = vec![compact(r#"Lblc{}(\dv{SortF{}}("1.5p20x8"))"#)];
    let record = control_record(control, ReadingModeArg::Default);
    match &record.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(printed(finals), expected, "{control}");
        }
        other => panic!("{control}: {other:?}"),
    }
    // absFloat's points (abs-zero, abs-infinity, abs-nan) are kk:t143-float-special-operands':
    // the run reads none of them.
    assert_eq!(record.readings, ONE_VALUE_PAIR, "{control}");
    assert_stops_at_end_pair(&control_record(control, ReadingModeArg::Strict), control);
}

/// `finals` of `control`, each Float `\dv` in krust's canonical text of the literal
/// (`llvm_wrap::normalize_llvm_end`), which keys an above-range literal by its format and exact
/// rational, the element it names under both readings of kk:t90-float-literal-forms's
/// out-of-range-literal: (2) reads a literal as its rational rounded into its format, so two
/// literals of one format and one rational name one datum, whichever it is.
fn control_finals_by_value(control: &str, finals: &[String]) -> Vec<String> {
    let document = catalogue().join(format!("native/controls/{control}/kore-k.toml"));
    let (text, _, _) = case_inputs(&document);
    let mut by_value: Vec<String> = finals
        .iter()
        .flat_map(|final_| {
            printed(
                &k_rust::llvm_wrap::normalize_llvm_end(&text, final_)
                    .unwrap()
                    .finals,
            )
        })
        .collect();
    by_value.sort();
    by_value
}

/// The KDFLOAT8 and KDFLOAT10 controls, whose finals hold a Float literal above range:
/// c831's `1.0e39f` and `-1.0e309`, c833's `1.0e39f` and c836's binary32 threshold T itself. Each
/// literal is one element, held as written (end.toml), and no hook reads it, so the end of a
/// default run is the c-term (d-term) of the literals, reading the pair of the term its rule
/// wrote. A strict run of c831 and c836 stops at that count, at the points their end.toml opens
/// it on ([`assert_stops_at_control_end_count`]: {t397, t400} since e5-t400end);
/// c833's stops before it, its strict end open on kk:t90-float-literal-forms (whether 1.0e39f is
/// 1.0f).
///
/// krust writes such a literal in kore.k's spelling of its rational (`direct_answer::normal_end`,
/// k-rust-a8's ruling of 2026-11-30): the exact decimal, unrounded, and `pNxM`, which every
/// reading of out-of-range-literal reads alike, since each is a function of the rational and the
/// format. The texts are KRS's measured strings of kore.k's writer (rule
/// `t90-out-of-range-canonical-spelling`, KRS lane kdfloatcanon). end.toml on main still writes
/// the literals as the text wrote them (`1.0e39f`), so the finals are pinned to those strings
/// here, and to end.toml by value (`control_finals_by_value`); once KRS's re-spelled ends land
/// on main, the first comparison becomes `control_end_in`'s text.
#[test]
fn above_range_float_controls_answer_their_ends_in_kore_ks_spelling() {
    let e39 = format!("1{}.0p24x8", "0".repeat(39));
    let e309 = format!("-1{}.0p53x11", "0".repeat(309));
    let threshold = "340282356779733661637539395458142568448.0p24x8";
    assert_eq!(e39, "1000000000000000000000000000000000000000.0p24x8");
    let c831 = compact(&format!(
        "Lblc{{}}(\\dv{{SortF{{}}}}(\"{e39}\"), \\dv{{SortF{{}}}}(\"{e309}\"))"
    ));
    let c836 = compact(&format!("Lblc{{}}(\\dv{{SortF{{}}}}(\"{threshold}\"))"));
    let c833 = compact(&format!("Lbld{{}}(\\dv{{SortF{{}}}}(\"{e39}\"))"));
    for (control, expected) in [
        ("c831-kdfloat8-range-one-value", &c831),
        ("c836-kdfloat10-threshold-one-value", &c836),
        ("c833-kdfloat8-range-match-number", &c833),
    ] {
        let mode = ReadingModeArg::Default;
        let stated = control_end_in(control, mode)
            .unwrap_or_else(|| panic!("{control} {mode:?}: end.toml states no finals"));
        match control_record(control, mode).answer {
            DirectAnswer::Finals(finals) => {
                let finals = printed(&finals);
                assert_eq!(finals, std::slice::from_ref(expected), "{control} {mode:?}");
                assert_eq!(
                    control_finals_by_value(control, &finals),
                    control_finals_by_value(control, &stated),
                    "{control} {mode:?}"
                );
            }
            other => panic!("{control} {mode:?}: {other:?}"),
        }
    }
    for control in [
        "c831-kdfloat8-range-one-value",
        "c836-kdfloat10-threshold-one-value",
    ] {
        assert_stops_at_control_end_count(
            &control_record(control, ReadingModeArg::Strict),
            &control_open_entries(control),
            control,
        );
    }
    match control_record("c833-kdfloat8-range-match-number", ReadingModeArg::Strict).answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(ticket, tickets::STRICT_STOP, "{cause}");
            assert!(cause.contains("float-literal-above-range"), "{cause}");
        }
        other => panic!("c833 strict: {other:?}"),
    }
}

/// The native controls whose end is `undetermined` (kk:t423-unstated-fact-conditional-end (7)):
/// c30, c32 and c44 in both modes (their one `[[end]]`), the FLOATSLICE ones under the decided
/// default of kk:t815-dv-outside-domain (`[default_end]`; strict, their end is open on t815).
/// Each holds a `\dv` that is no literal of its hooked sort.
const UNDETERMINED_CONTROLS: [&str; 12] = [
    "c30-h0-int-not-literal",
    "c32-h0b-int-empty",
    "c44-h1-bool-not-literal",
    "c460-floatslice-suffix-no-x",
    "c461-floatslice-suffix-x-first",
    "c462-floatslice-empty-body",
    "c463-floatslice-empty-exponent",
    "c464-floatslice-suffix-empty-exponent-width",
    "c465-floatslice-exponent-first",
    "c466-floatslice-point-alone",
    "c500-floatslice-empty-text",
    "c501-floatslice-signed-nan",
];

/// The entry the `undetermined` end of `control`'s `end.toml` names: its one `[[end]]`'s, else
/// its `[default_end]`'s.
fn control_undetermined_entry(control: &str) -> String {
    let end: toml::Table =
        fs::read_to_string(catalogue().join(format!("native/controls/{control}/end.toml")))
            .unwrap()
            .parse()
            .unwrap();
    end["end"].as_array().unwrap()[0]
        .get("undetermined")
        .or_else(|| {
            end.get("default_end")
                .and_then(|default| default.get("undetermined"))
        })
        .unwrap_or_else(|| panic!("{control}: end.toml states no undetermined end"))["entry"]
        .as_str()
        .unwrap()
        .to_owned()
}

/// The answer cell of an `undetermined` end is kore.k's `undetermined(String)` applied to the
/// entry with its part: the term krust builds ([`undetermined_term`] of [`UNDETERMINED_ENTRY`])
/// is the one c30's kink case states as its answer (`kore-k.toml`, `[expect] ends`, read as
/// textual KAST), and every control whose end is undetermined names that same entry.
#[test]
fn the_undetermined_answer_cell_is_the_one_the_controls_state() {
    let document: toml::Table =
        fs::read_to_string(catalogue().join("native/controls/c30-h0-int-not-literal/kore-k.toml"))
            .unwrap()
            .parse()
            .unwrap();
    let ends = document["expect"]["ends"].as_array().unwrap();
    assert_eq!(ends.len(), 1, "c30 states one end");
    let stated = parse_term(ends[0]["cells"]["answer"].as_str().unwrap())
        .expect("c30's answer reads as textual KAST");
    assert_eq!(undetermined_term(UNDETERMINED_ENTRY), stated);
    for control in UNDETERMINED_CONTROLS {
        assert_eq!(
            control_undetermined_entry(control),
            UNDETERMINED_ENTRY,
            "{control}"
        );
    }
}

/// Where kore.k answers `undetermined`, krust does not yet: its load refuses a `\dv` that is no
/// literal of its hooked sort (`Invalid domain value` at Int and Float, BOOL.Bool's literal check
/// at Bool), so the run never reaches the step whose result holds the `\dv`, and both modes
/// answer the load's ticket. Pinned so that a load that holds such a `\dv` moves it; the cause is
/// the load's refusal of the `\dv`, named.
#[test]
fn the_undetermined_controls_are_refused_at_load_until_a_held_dv_is_read() {
    for control in UNDETERMINED_CONTROLS {
        for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
            let record = control_record(control, mode);
            assert!(record.readings.is_empty(), "{control} {mode:?}");
            match record.answer {
                DirectAnswer::Unsupported { ticket, cause } => {
                    assert!(
                        cause.starts_with("the load refuses the text: "),
                        "{control} {mode:?}: {cause}"
                    );
                    if control == "c44-h1-bool-not-literal" {
                        assert_eq!(ticket, tickets::AXIOM, "{control} {mode:?}: {cause}");
                        assert!(
                            cause.contains("expecting \"false\" or \"true\", found \"True\""),
                            "{control} {mode:?}: {cause}"
                        );
                    } else {
                        assert_eq!(ticket, tickets::DECLARATION, "{control} {mode:?}: {cause}");
                        assert!(
                            cause.contains("Invalid domain value"),
                            "{control} {mode:?}: {cause}"
                        );
                    }
                }
                other => panic!("{control} {mode:?}: {other:?}"),
            }
        }
    }
}

/// The K text of a KAST term, by k-rust's KAST printer.
fn kast_text(term: &k_rust::kast::Term) -> String {
    k_rust::kast::printer::Printer::new()
        .try_print_term(term)
        .unwrap()
}

/// The ids a `nomodel(S)` answer term holds, read back through its structure: `S` is `SetItem`
/// of one K `String`, or `_Set_` of two sets; each id is decoded by k-rust's `String` reader.
fn nomodel_ids(term: &k_rust::kast::Term) -> Vec<String> {
    fn items(term: &k_rust::kast::Term, ids: &mut Vec<String>) {
        let k_rust::kast::Term::Apply { label, arguments } = term.unannotated() else {
            panic!("{term:?} is no Set");
        };
        match (label.name.as_str(), arguments.as_slice()) {
            ("SetItem", [id]) => ids.push(k_rust::kast::string_value(id).unwrap()),
            ("_Set_", [left, right]) => {
                items(left, ids);
                items(right, ids);
            }
            other => panic!("{other:?} is no Set"),
        }
    }
    let k_rust::kast::Term::Apply { label, arguments } = term.unannotated() else {
        panic!("{term:?} is no answer");
    };
    assert_eq!(label.name, "nomodel");
    let [set] = arguments.as_slice() else {
        panic!("nomodel of {} arguments", arguments.len());
    };
    let mut ids = Vec::new();
    items(set, &mut ids);
    ids
}

/// kore.k's nomodel answer cell holds a K `Set` of entry ids, a singleton included (a8's ruling
/// NOMODELSET): one id is `nomodel(SetItem(I))`, two are their `SetItem`s joined by `_Set_`. The
/// set's denotation is free of order and repetition, so the term is a function of the set: the
/// same ids in another order, or one twice, give the same term. An empty set is no nomodel
/// answer; its contrast, one id, is one.
#[test]
fn a_nomodel_answer_cell_is_the_set_of_its_entries() {
    let one = nomodel_term(["kk:t100-ctor-unit"]).unwrap();
    assert_eq!(nomodel_ids(&one), ["kk:t100-ctor-unit"]);
    assert_eq!(
        kast_text(&one),
        r#"nomodel(`SetItem`(#token("\"kk:t100-ctor-unit\"","String")))"#
    );
    let two = nomodel_term(["kk:t9-b", "kk:t12-a"]).unwrap();
    assert_eq!(nomodel_ids(&two), ["kk:t12-a", "kk:t9-b"]);
    assert_eq!(
        kast_text(&two),
        r#"nomodel(`_Set_`(`SetItem`(#token("\"kk:t12-a\"","String")),`SetItem`(#token("\"kk:t9-b\"","String"))))"#
    );
    // Each print reads back, by k-rust's KAST parser, as a term of the same print and ids.
    for term in [&one, &two] {
        let text = kast_text(term);
        let read = k_rust::kast::parser::parse_term(&text).unwrap();
        assert_eq!(kast_text(&read), text);
        assert_eq!(nomodel_ids(&read), nomodel_ids(term));
    }
    for same in [
        ["kk:t12-a", "kk:t9-b", "kk:t12-a"].as_slice(),
        ["kk:t9-b", "kk:t9-b", "kk:t12-a"].as_slice(),
    ] {
        assert_eq!(nomodel_term(same.iter().copied()), Ok(two.clone()));
    }
    assert!(nomodel_term(std::iter::empty()).is_err());
}

/// A nomodel record names its entries in `reasons`, each `{value, kast, text}` as a refusal's
/// `reason` is (the K `String` of the id), sorted by value whatever order the set was built in,
/// and no `reason`; the document reads back as written. The contrast, a refused record, names
/// its one entry in `reason` and has no `reasons`. A nomodel record of no entry is a defect.
#[test]
fn a_nomodel_record_names_its_entries_in_sorted_reasons() {
    let record = |entries: &[&'static str]| DirectRecord {
        answer: DirectAnswer::NoModel {
            entries: entries.iter().copied().collect(),
            cause: "c".to_owned(),
        },
        readings: Vec::new(),
        picks: Vec::new(),
    };
    let document = record(&["kk:t9-b", "kk:t12-a"]).document().unwrap();
    assert_eq!(
        document,
        record(&["kk:t12-a", "kk:t9-b"]).document().unwrap()
    );
    let json = serde_json::to_value(&document).unwrap();
    assert_eq!(json["answer"], "nomodel", "{json}");
    assert!(json.get("reason").is_none(), "{json}");
    let reasons = json["reasons"].as_array().unwrap();
    let values: Vec<&str> = reasons
        .iter()
        .map(|reason| reason["value"].as_str().unwrap())
        .collect();
    assert_eq!(values, ["kk:t12-a", "kk:t9-b"], "{json}");
    for (reason, value) in reasons.iter().zip(values) {
        let term = reason_term(value);
        assert_eq!(
            reason["kast"].as_str().unwrap(),
            k_rust::kast::json::to_string(&term).unwrap()
        );
        assert_eq!(reason["text"].as_str().unwrap(), kast_text(&term));
    }
    assert_eq!(
        RecordDocument::from_json(&json.to_string()).unwrap(),
        document
    );
    assert!(record(&[]).document().is_err());

    let refused = DirectRecord {
        answer: DirectAnswer::Refused {
            entry: "kk:t12-a",
            cause: "c".to_owned(),
        },
        readings: Vec::new(),
        picks: Vec::new(),
    }
    .document()
    .unwrap();
    let refused = serde_json::to_value(&refused).unwrap();
    assert_eq!(refused["reason"]["value"], "kk:t12-a", "{refused}");
    assert!(refused.get("reasons").is_none(), "{refused}");
}

/// c16-t214-nonexec: the non-executable n, f(a) = b, beside the owise e, f(X0) = c, and d =>
/// f(a). Under equation-nonexecutable-beside-owise's default `in-order` (kk:t214-eq-nonexec-owise)
/// n counts in the order and restricts e at a, and n is an equation of the theory whose
/// attribute states nothing there: f(a) = b, so the default end is {b}, recording the reading,
/// not the unevaluated f(a). A strict run stops at the point.
#[test]
fn a_nonexecutable_equation_in_order_gives_its_value_beside_owise() {
    let (text, start, module) =
        case_inputs(&catalogue().join("native/controls/c16-t214-nonexec/kore-k.toml"));
    let default = direct_record(&text, &module, &start, BUDGET, ReadingModeArg::Default).unwrap();
    match &default.answer {
        DirectAnswer::Finals(finals) => assert_eq!(printed(finals), [compact("Lblb{}()")]),
        other => panic!("{other:?}"),
    }
    assert_eq!(default.readings, ["kk:t214-eq-nonexec-owise#in-order"]);
    let strict = direct_record(&text, &module, &start, BUDGET, ReadingModeArg::Strict).unwrap();
    match &strict.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::STRICT_STOP, "{cause}");
            assert!(
                cause.contains("equation-nonexecutable-beside-owise"),
                "{cause}"
            );
        }
        other => panic!("{other:?}"),
    }
}

/// A text of constants a, b, c and d, each with `constructor{}()` and a written one-value
/// sentence, pairwise apart by written sentences, a function f whose two equations, marked by
/// `marks` (b's equation's, then c's), both apply at a with values b and c, and the rewrite
/// axiom d => f(a).
fn tie_text(marks: [&str; 2]) -> String {
    let constants = ["a", "b", "c", "d"];
    let mut text = String::from("[]\nmodule M\n  sort SortS{} []\n");
    for constant in constants {
        text += &format!(
            "  symbol Lbl{constant}{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]\n"
        );
    }
    text += "  symbol Lblf{}(SortS{}) : SortS{} [function{}()]\n";
    for constant in constants {
        text += &format!(
            "  axiom{{R}} \\exists{{R}} (Val:SortS{{}}, \\equals{{SortS{{}}, R}} (Val:SortS{{}}, \
             Lbl{constant}{{}}())) [functional{{}}()]\n"
        );
    }
    for (index, left) in constants.iter().enumerate() {
        for right in &constants[index + 1..] {
            text += &format!(
                "  axiom{{}} \\not{{SortS{{}}}} (\\and{{SortS{{}}}} (Lbl{left}{{}}(), \
                 Lbl{right}{{}}())) [constructor{{}}()]\n"
            );
        }
    }
    for (value, marks) in ["b", "c"].into_iter().zip(marks) {
        text += &format!(
            "  axiom{{R}} \\implies{{R}} (\\and{{R}} (\\top{{R}} (), \\and{{R}} (\\in{{SortS{{}}, \
             R}} (X0:SortS{{}}, Lbla{{}}()), \\top{{R}} ())), \\equals{{SortS{{}}, R}} \
             (Lblf{{}}(X0:SortS{{}}), \\and{{SortS{{}}}} (Lbl{value}{{}}(), \\top{{SortS{{}}}} \
             ()))) [{marks}]\n"
        );
    }
    text + "  axiom{} \\rewrites{SortS{}} (Lbld{}(), Lblf{}(Lbla{}())) []\nendmodule []\n"
}

/// Two equations of one priority that both apply at a and state b and c, written apart, leave
/// f(a) no allowed denotation: the answer is `nomodel` of the entries that rule the tie, in
/// either mode and with no reading, kk:t836-written-facts-no-denotation for unmarked equations
/// (its clause (a)), and for `owise` equations alone kk:t210-eq-several-owise beside it
/// (k-rust-a8's rulings of 2026-12-01 at c129 and SINGLESB3 of 2026-12-02: the owise tie of two
/// apart values is ruled by both; the whole-text check, `whole_text::equation_tie_sentences`,
/// names both). Contrast: the equations at two numbers (40 and 50) restrict one another, and the
/// run ends at the first one's value, b.
#[test]
fn a_tie_of_apart_values_answers_nomodel_of_its_entry() {
    for (marks, entries) in [
        ("", vec![k_rust::direct_answer::EQUATION_TIE]),
        (
            "owise{}()",
            vec![
                k_rust::direct_answer::OWISE_TIE,
                k_rust::direct_answer::EQUATION_TIE,
            ],
        ),
    ] {
        let text = tie_text([marks, marks]);
        for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
            let record = direct_record(&text, "M", "Lbld{}()", BUDGET, mode).unwrap();
            match &record.answer {
                DirectAnswer::NoModel {
                    entries: given,
                    cause,
                } => {
                    assert_eq!(
                        given,
                        &entries.iter().copied().collect::<BTreeSet<_>>(),
                        "{marks} {mode:?}: {cause}"
                    );
                }
                other => panic!("{marks} {mode:?}: {other:?}"),
            }
            assert!(
                record.readings.is_empty(),
                "{marks} {mode:?}: {:?}",
                record.readings
            );
        }
    }
    match answer(&tie_text(["priority{}(\"40\")", ""]), "M", "Lbld{}()") {
        DirectAnswer::Finals(finals) => assert_eq!(printed(&finals), ["Lblb{}()"]),
        other => panic!("{other:?}"),
    }
}

/// The texts of [`an_unclean_overload_family_never_answers_its_start_as_final`] and
/// [`a_clean_overload_familys_decomposition_rests_on_its_injectivity`]: the meet-closed family
/// {g, p}, `g(inj{Int,Exp}(X)) = p(X)`, with the rule `top(p(X)) => fin`, the symbols and
/// axioms `extra_symbols` and the equations `equations`, each `(arguments, left, right)`,
/// `arguments` the `\in` conjunct binding the left side's argument variable (`\top` for none).
///
/// The controls write the extra equations bare (`\equals(l, r)`) and headed by constructors,
/// forms the load refuses (KK-KRUST-L3-AXIOM). Here each is written in kompile's shape,
/// `\implies(\and(\top, \and(\in(X0, Y), \top)), \equals(l(X0), \and(r, \top)))`, which holds at
/// exactly the valuations the bare one does, and the members `g`, `p` (and c4956's `d`) are
/// declared `anywhere{}(), functional{}()` instead of `constructor{}(), functional{}()`: the
/// family is still ruled (no `function{}()` production), each application still one element,
/// and the arguments above do not read `constructor{}()` of a member.
///
/// Exp's constructor `succ : Exp -> Exp`, which no sentence applies, keeps Exp infinite under
/// kk:t396-ctor-attribute-alone's default no junk (Exp has no written no-junk sentence, and the
/// members, declared without `constructor{}()`, are no generators of it): without it the default
/// confines Exp to the elements of c, done, inj(one) and inj(key), and each member, no
/// generator, refuses there first (AUDIT396-5), which is incidental to these pins. The controls'
/// members, declared `constructor{}()`, are generators, so the controls' Exp is infinite as is.
fn g_p_overload_text(extra_symbols: &str, equations: &[(&str, &str, &str)]) -> String {
    let equations = equations
        .iter()
        .map(|(arguments, left, right)| {
            format!(
                "  axiom{{R}} \\implies{{R}}(\\and{{R}}(\\top{{R}}(), \\and{{R}}({arguments}, \\top{{R}}())), \\equals{{SortExp{{}}, R}}({left}, \\and{{SortExp{{}}}}({right}, \\top{{SortExp{{}}}}()))) [anywhere{{}}()]\n"
            )
        })
        .collect::<String>();
    format!(
        r#"[]
module M
  sort SortInt{{}} []
  sort SortKey{{}} []
  sort SortExp{{}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}(), injective{{}}()]
  symbol one{{}}() : SortInt{{}} [constructor{{}}(), functional{{}}()]
  symbol key{{}}() : SortKey{{}} [constructor{{}}(), functional{{}}()]
  symbol c{{}}() : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol done{{}}() : SortExp{{}} [constructor{{}}(), functional{{}}()]
  symbol succ{{}}(SortExp{{}}) : SortExp{{}} [constructor{{}}(), functional{{}}()]
{extra_symbols}  symbol g{{}}(SortExp{{}}) : SortExp{{}} [anywhere{{}}(), functional{{}}()]
  symbol p{{}}(SortInt{{}}) : SortExp{{}} [anywhere{{}}(), functional{{}}()]
  axiom{{R}} \exists{{R}}(V:SortExp{{}}, \equals{{SortExp{{}}, R}}(V:SortExp{{}}, inj{{SortInt{{}}, SortExp{{}}}}(F:SortInt{{}}))) [subsort{{SortInt{{}}, SortExp{{}}}}()]
  axiom{{R}} \exists{{R}}(V:SortExp{{}}, \equals{{SortExp{{}}, R}}(V:SortExp{{}}, inj{{SortKey{{}}, SortExp{{}}}}(F:SortKey{{}}))) [subsort{{SortKey{{}}, SortExp{{}}}}()]
  axiom{{R}} \exists{{R}}(Val:SortInt{{}}, \equals{{SortInt{{}}, R}}(Val:SortInt{{}}, one{{}}())) []
  axiom{{R}} \exists{{R}}(Val:SortKey{{}}, \equals{{SortKey{{}}, R}}(Val:SortKey{{}}, key{{}}())) []
  axiom{{R}} \exists{{R}}(Val:SortExp{{}}, \equals{{SortExp{{}}, R}}(Val:SortExp{{}}, c{{}}())) []
  axiom{{R}} \exists{{R}}(Val:SortExp{{}}, \equals{{SortExp{{}}, R}}(Val:SortExp{{}}, done{{}}())) []
  axiom{{R}} \exists{{R}}(Val:SortExp{{}}, \equals{{SortExp{{}}, R}}(Val:SortExp{{}}, g{{}}(K0:SortExp{{}}))) [functional{{}}()]
  axiom{{R}} \exists{{R}}(Val:SortExp{{}}, \equals{{SortExp{{}}, R}}(Val:SortExp{{}}, p{{}}(K0:SortInt{{}}))) [functional{{}}()]
  axiom{{R}} \equals{{SortExp{{}}, R}}(g{{}}(inj{{SortInt{{}}, SortExp{{}}}}(X:SortInt{{}})), p{{}}(X:SortInt{{}})) [symbol-overload{{}}(g{{}}(), p{{}}())]
{equations}  sort SortTop{{}} []
  symbol top{{}}(SortExp{{}}) : SortTop{{}} [constructor{{}}(), functional{{}}()]
  symbol fin{{}}() : SortTop{{}} [constructor{{}}(), functional{{}}()]
  axiom{{}} \not{{SortTop{{}}}}(\and{{SortTop{{}}}}(top{{}}(X0:SortExp{{}}), fin{{}}())) [constructor{{}}()]
  axiom{{}} \implies{{SortTop{{}}}}(\and{{SortTop{{}}}}(top{{}}(X0:SortExp{{}}), top{{}}(Y0:SortExp{{}})), top{{}}(\and{{SortExp{{}}}}(X0:SortExp{{}}, Y0:SortExp{{}}))) [constructor{{}}()]
  axiom{{}} \rewrites{{SortTop{{}}}}(top{{}}(p{{}}(X:SortInt{{}})), fin{{}}()) []
endmodule []
"#
    )
}

/// The native controls c4955, c4956 and c4958: a meet-closed overload family {g, p} that is not
/// clean, a written sentence other than the family's overload axiom equating a member's terms
/// with another term (c4955: `g(Y) = c()` at the general member; c4956: `d() = p(one())` beside
/// `d() = c()`, the member on a right side only; c4958: `p(Y) = g(inj{Key,Exp}(key()))`, at an
/// argument of g no overload covers). Each end.toml argues that in every model of the written
/// text the rule `top(p(X)) => fin` applies to the start, so the start is no final in any
/// reading: under kk:t407-overload-uncovered's `overload-equal` the text has no model, under
/// `overload-equal-covered-only` the end is `fin`. kk:t407's statement of a member apart from
/// another term is a reading only of a family no other sentence reaches; a separation of `p`
/// from the start's subterm on that row alone answers the start as a final, a value no reading
/// gives. The strict end is open on kk:t407-overload-uncovered; the default end is no model.
/// krust answers each in both modes undecided at kk:t407's point, recording no `overload-equal`:
/// the family is not clean (`SymbolAttributes::overload_family_clean`, k-rust-a8's criterion of
/// 2026-12-04), so no reading separates or decomposes its members. The contrast is the same
/// family with no other sentence equating a member's terms: clean, it separates `p(X)` from
/// `c()` by `overload-equal`, recorded in a default run, a stop in a strict one. The texts are
/// [`g_p_overload_text`]'s.
#[test]
fn an_unclean_overload_family_never_answers_its_start_as_final() {
    let text = g_p_overload_text;
    const T407_OVERLOAD_EQUAL: &str = "kk:t407-overload-uncovered#overload-equal";
    const D: &str = "  symbol d{}(): SortExp{} [anywhere{}(), functional{}()]\n  axiom{R} \\exists{R}(Val:SortExp{}, \\equals{SortExp{}, R}(Val:SortExp{}, d{}())) []\n";
    const KEY_G: &str = "top{}(g{}(inj{SortKey{}, SortExp{}}(key{}())))";
    let mut wrong = Vec::new();
    for (case, definition, start) in [
        (
            "c4955",
            text(
                "",
                &[(
                    r"\in{SortExp{}, R}(X0:SortExp{}, Y:SortExp{})",
                    "g{}(X0:SortExp{})",
                    "c{}()",
                )],
            ),
            "top{}(c{}())",
        ),
        (
            "c4956",
            text(
                D,
                &[
                    (r"\top{R}()", "d{}()", "p{}(one{}())"),
                    (r"\top{R}()", "d{}()", "c{}()"),
                ],
            ),
            "top{}(c{}())",
        ),
        (
            "c4958",
            text(
                "",
                &[(
                    r"\in{SortInt{}, R}(X0:SortInt{}, Y:SortInt{})",
                    "p{}(X0:SortInt{})",
                    "g{}(inj{SortKey{}, SortExp{}}(key{}()))",
                )],
            ),
            KEY_G,
        ),
    ] {
        let start_printed = compact(start);
        for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
            let record = direct_record(&definition, "M", start, BUDGET, mode).unwrap();
            if let DirectAnswer::Finals(finals) = &record.answer
                && printed(finals).contains(&start_printed)
            {
                wrong.push(format!(
                    "{case} {mode:?}: the start answered as a final, reading {:?}",
                    record.readings
                ));
            }
            // No final in either mode: the family is not clean, so kk:t407's point is asked with
            // no reading and the step stays undecided there, `overload-equal` never recorded.
            let undecided_at_t407 = matches!(
                &record.answer,
                DirectAnswer::Unsupported { ticket, cause }
                    if *ticket == tickets::STRICT_STOP
                        && cause.contains("strict stop at the parameter overload-uncovered-arguments)")
            );
            if !undecided_at_t407 || record.readings.iter().any(|r| r == T407_OVERLOAD_EQUAL) {
                wrong.push(format!(
                    "{case} {mode:?}: {:?}, reading {:?}",
                    record.answer, record.readings
                ));
            }
        }
    }
    // The cause: the same family with no sentence but its overload axiom equating a member's
    // terms is clean, and kk:t407 separates `p(X)` from `c()` by `overload-equal`'s distinctness
    // at the arguments no production covers. A default run takes the reading and answers the
    // start as the final; a strict run stops at the point.
    let clean = text("", &[]);
    let start = "top{}(c{}())";
    let record = direct_record(&clean, "M", start, BUDGET, ReadingModeArg::Default).unwrap();
    match &record.answer {
        DirectAnswer::Finals(finals)
            if printed(finals) == [compact(start)]
                && record.readings.iter().any(|r| r == T407_OVERLOAD_EQUAL) => {}
        other => wrong.push(format!(
            "clean Default: {other:?}, reading {:?}",
            record.readings
        )),
    }
    let record = direct_record(&clean, "M", start, BUDGET, ReadingModeArg::Strict).unwrap();
    match &record.answer {
        DirectAnswer::Unsupported { ticket, cause }
            if *ticket == tickets::STRICT_STOP
                && cause.contains("strict stop at the parameter overload-uncovered-arguments)")
                && record.readings.is_empty() => {}
        other => wrong.push(format!(
            "clean Strict: {other:?}, reading {:?}",
            record.readings
        )),
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// A clean family's decomposition rests on the production's injectivity, which no overload
/// equation states (k-rust-a8's ruling of 2026-12-04, OVLCLEAN-3). In [`g_p_overload_text`] with
/// no other equation the family {g, p} is clean. At the start `top(g(inj{Key,Exp}(key())))` the
/// rule `top(p(X)) => fin` lifts `p(X)` to `g(inj{Int,Exp}(X))` through the written overload
/// axiom, and the lifted pair is refuted only by decomposing `g`: `inj{Int,Exp}(X)` and
/// `inj{Key,Exp}(key())` are then apart by kk:t401-inj-ctor-distinct (2), settled. The overload
/// axiom is an equation and states no injectivity of `g`: in a model where `g` sends
/// `inj{Key,Exp}(key())` and `inj{Int,Exp}(one())` to one element, `g(inj{Key,Exp}(key()))` is
/// `p(one())` and the rule applies. So the start is a final only by a ground of `g`'s
/// injectivity:
/// - with none written, kk:t407-overload-uncovered's `overload-equal` (its injectivity at
///   arguments no production covers): a default run records it and answers the start as the
///   final, a strict run stops at overload-uncovered-arguments (before, a strict run answered
///   the start as a final reading nothing, a value `overload-equal-covered-only` does not give);
/// - with `g`'s injectivity written (form F3, as kompile writes it per production), the
///   sentence decides in every model: both modes answer the start as the final, the step
///   recording nothing (no kk:t407; a strict run lists no reading at all).
#[test]
fn a_clean_overload_familys_decomposition_rests_on_its_injectivity() {
    const T407_OVERLOAD_EQUAL: &str = "kk:t407-overload-uncovered#overload-equal";
    const G_ONE_WAY: &str = "  axiom{} \\implies{SortExp{}}(\\and{SortExp{}}(g{}(X0:SortExp{}), g{}(Y0:SortExp{})), g{}(\\and{SortExp{}}(X0:SortExp{}, Y0:SortExp{}))) [constructor{}()]\n";
    let start = "top{}(g{}(inj{SortKey{}, SortExp{}}(key{}())))";
    let final_start = |record: &DirectRecord| matches!(&record.answer, DirectAnswer::Finals(finals) if printed(finals) == [compact(start)]);
    let mut wrong = Vec::new();
    let unwritten = g_p_overload_text("", &[]);
    let record = direct_record(&unwritten, "M", start, BUDGET, ReadingModeArg::Default).unwrap();
    if !(final_start(&record) && record.readings.iter().any(|r| r == T407_OVERLOAD_EQUAL)) {
        wrong.push(format!(
            "unwritten Default: {:?}, reading {:?}",
            record.answer, record.readings
        ));
    }
    let record = direct_record(&unwritten, "M", start, BUDGET, ReadingModeArg::Strict).unwrap();
    let stops = matches!(
        &record.answer,
        DirectAnswer::Unsupported { ticket, cause }
            if *ticket == tickets::STRICT_STOP
                && cause.contains("strict stop at the parameter overload-uncovered-arguments)")
    );
    if !(stops && record.readings.is_empty()) {
        wrong.push(format!(
            "unwritten Strict: {:?}, reading {:?}",
            record.answer, record.readings
        ));
    }
    let written = g_p_overload_text(G_ONE_WAY, &[]);
    // A default run lists the load's `kk:t197-overload-ctor#overload-equal` at every definition
    // with a constructor-like greater production (`definition::load_readings`, interim), here
    // as in the unwritten text; the step itself records nothing, so kk:t407 is not listed, and a
    // strict run lists nothing.
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = direct_record(&written, "M", start, BUDGET, mode).unwrap();
        let step_records_nothing = match mode {
            ReadingModeArg::Strict => record.readings.is_empty(),
            _ => record.readings == ["kk:t197-overload-ctor#overload-equal"],
        };
        if !(final_start(&record) && step_records_nothing) {
            wrong.push(format!(
                "written F3 {mode:?}: {:?}, reading {:?}",
                record.answer, record.readings
            ));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// kompile's projection equation keeps an overload family clean (KCore's ruling, 2026-12-04,
/// OVLCLEAN-4): `\implies(X0 \in kseq(inj{Exp,KItem}(K), dotk), project:Exp(X0) = K)`, and for
/// `KItem` `kseq(K, dotk)` with no injection. Its right side `K` ranges over the members' terms,
/// but two of its instances agree on `project`'s argument only where `K` agrees too: `kseq` and
/// an injection at a licensed pair are injective in every reading, so the sentence is a left
/// inverse and states only `project`'s values, no equality of two members' terms. In
/// [`g_p_overload_text`] with such a sentence the family {g, p} stays clean: a default run at
/// `top(c())` separates `p(X)` from `c()` by `overload-equal` and answers the start as the final,
/// as with no sentence at all ([`an_unclean_overload_family_never_answers_its_start_as_final`]'s
/// contrast). So it does beside the projection's exact domain, `\ceil(project:Exp(I)) = \exists
/// K. I = kseq(inj{Exp,KItem}(K), dotk)`, which k-rust's kompile writes beside it: the inverse
/// defined on the image and nowhere else satisfies both. Under KCore's premise rule (OVLTOP-4d
/// item 1) the domain sentence stands beside `project:Exp`'s equation in the rule's condition (1)
/// because its domain is exact (a8's ruling 1 of 2026-12-05), so the equation's premise
/// membership `X0 \in kseq(inj(K), dotk)` is exempt and not read as a pair.
///
/// Each contrast differs in one cause and leaves the family unclean, so the run stays undecided
/// at kk:t407's point with no `overload-equal` recorded:
/// - a narrower domain, `I = kseq(inj{Exp,KItem}(c()), dotk)`: with the forward equation at
///   `K = p(one())`, `project:Exp` is defined at `p(one())`'s sequence, which must then be
///   `c()`'s, so `p(one()) = c()`;
/// - a function on the path from the argument to `K` (`kseq(h(K), dotk)`): `h` may send two
///   members' terms to one element, so the instances at one argument can differ on `K`;
/// - no membership premise: nothing ties `K` to the argument;
/// - a second sentence applying `project`, which with the first can give it two values at one
///   argument;
/// - k-rust-a8's `f(x + y) = p(x)`: instances at `1 + 2` and `2 + 1` agree on `f`'s argument and
///   equate `p(1)` with `p(2)`;
/// - KCore's guard: `fg(g(X)) = c()`, `fg(p(Y)) = c()`, `hh(fg(X)) = g(X)`, where `hh`'s
///   argument agrees at `g(X)` and `p(Y)` through `fg`'s equations and so equates a member's
///   terms with another's; `g` is read whole on the right of an `\equals`. Moved (cause:
///   OVLAP-2, a8 2026-12-05): the run is now refused earlier, at the load, by the
///   equated-argument refusal (`EQ_ARG_EQUATED`): `fg(g(X)) = c()`'s argument applies `g`, an
///   overload member, beside `fg(p(Y)) = c()` of the same number. Earlier it stayed undecided at
///   kk:t407's point; neither prints a value, so this case asserts the refusal instead.
#[test]
fn a_projection_is_a_left_inverse_and_keeps_its_family_clean() {
    const K_SORTS: &str = "  sort SortKItem{} []\n  sort SortK{} []\n  symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), functional{}(), injective{}()]\n  symbol dotk{}() : SortK{} [constructor{}(), functional{}(), injective{}()]\n  axiom{R} \\exists{R}(V:SortKItem{}, \\equals{SortKItem{}, R}(V:SortKItem{}, inj{SortExp{}, SortKItem{}}(F:SortExp{}))) [subsort{SortExp{}, SortKItem{}}()]\n  symbol projectExp{}(SortK{}) : SortExp{} [function{}()]\n  symbol projectKItem{}(SortK{}) : SortKItem{} [function{}()]\n";
    let projection = |sort: &str, premise: &str| {
        format!(
            "  axiom{{R}} \\implies{{R}}(\\and{{R}}(\\top{{R}}(), \\and{{R}}({premise}, \\top{{R}}())), \\equals{{Sort{sort}{{}}, R}}(project{sort}{{}}(X0:SortK{{}}), \\and{{Sort{sort}{{}}}}(K:Sort{sort}{{}}, \\top{{Sort{sort}{{}}}}()))) []\n"
        )
    };
    let exp_premise =
        r"\in{SortK{}, R}(X0:SortK{}, kseq{}(inj{SortExp{}, SortKItem{}}(K:SortExp{}), dotk{}()))";
    let kitem_premise = r"\in{SortK{}, R}(X0:SortK{}, kseq{}(K:SortKItem{}, dotk{}()))";
    let exp = projection("Exp", exp_premise);
    let kitem = projection("KItem", kitem_premise);
    // k-rust's kompile writes the projection's exact domain beside it (`selector-domain`).
    let domain = |image: &str| {
        format!(
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{R, R}}(\\ceil{{SortExp{{}}, R}}(projectExp{{}}(I:SortK{{}})), \\exists{{R}}(K:SortExp{{}}, \\equals{{SortK{{}}, R}}(I:SortK{{}}, {image})))) []\n"
        )
    };
    let with_domain = format!(
        "{exp}{}",
        domain(r"kseq{}(inj{SortExp{}, SortKItem{}}(K:SortExp{}), dotk{}())")
    );
    let with_narrower_domain = format!(
        "{exp}{}",
        domain(r"kseq{}(inj{SortExp{}, SortKItem{}}(c{}()), dotk{}())")
    );
    let through_function = format!(
        "  symbol h{{}}(SortExp{{}}) : SortKItem{{}} [function{{}}()]\n{}",
        projection(
            "Exp",
            r"\in{SortK{}, R}(X0:SortK{}, kseq{}(h{}(K:SortExp{}), dotk{}()))"
        )
    );
    let no_premise = projection("Exp", r"\top{R}()");
    let applied_twice = format!(
        "{exp}  axiom{{R}} \\implies{{R}}(\\and{{R}}(\\top{{R}}(), \\and{{R}}(\\in{{SortK{{}}, R}}(X0:SortK{{}}, dotk{{}}()), \\top{{R}}())), \\equals{{SortExp{{}}, R}}(projectExp{{}}(X0:SortK{{}}), \\and{{SortExp{{}}}}(c{{}}(), \\top{{SortExp{{}}}}()))) []\n"
    );
    // `succInt`, which no sentence applies, keeps Int infinite under kk:t396-ctor-attribute-alone's
    // default no junk, as the case's `1 + 2` and `2 + 1` ask: without it the default confines Int
    // to one's element, and plus, no generator, refuses there first (AUDIT396-5).
    let a8_sum = r"  symbol succInt{}(SortInt{}) : SortInt{} [constructor{}(), functional{}()]
  symbol plus{}(SortInt{}, SortInt{}) : SortInt{} [function{}()]
  symbol f{}(SortInt{}) : SortExp{} [function{}()]
  axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, plus{}(X:SortInt{}, Y:SortInt{})), \top{R}())), \equals{SortExp{}, R}(f{}(X0:SortInt{}), \and{SortExp{}}(p{}(X:SortInt{}), \top{SortExp{}}()))) []
";
    let kcore_guard = r"  symbol fg{}(SortExp{}) : SortExp{} [function{}()]
  symbol hh{}(SortExp{}) : SortExp{} [function{}()]
  axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortExp{}, R}(X0:SortExp{}, g{}(X:SortExp{})), \top{R}())), \equals{SortExp{}, R}(fg{}(X0:SortExp{}), \and{SortExp{}}(c{}(), \top{SortExp{}}()))) []
  axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortExp{}, R}(X0:SortExp{}, p{}(Y:SortInt{})), \top{R}())), \equals{SortExp{}, R}(fg{}(X0:SortExp{}), \and{SortExp{}}(c{}(), \top{SortExp{}}()))) []
  axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortExp{}, R}(X0:SortExp{}, fg{}(X:SortExp{})), \top{R}())), \equals{SortExp{}, R}(hh{}(X0:SortExp{}), \and{SortExp{}}(g{}(X:SortExp{}), \top{SortExp{}}()))) []
";
    let mut wrong = Vec::new();
    for (case, extra, clean) in [
        ("project:Exp", exp, true),
        ("project:KItem", kitem, true),
        ("project:Exp beside its exact domain", with_domain, true),
        (
            "project:Exp beside a narrower domain",
            with_narrower_domain,
            false,
        ),
        ("a function on the path", through_function, false),
        ("no premise", no_premise, false),
        ("project applied twice", applied_twice, false),
        ("a8's f(x + y) = p(x)", a8_sum.to_owned(), false),
        ("KCore's guard", kcore_guard.to_owned(), false),
    ] {
        let extra = if extra.contains("project") {
            format!("{K_SORTS}{extra}")
        } else {
            extra
        };
        if case == "KCore's guard" {
            let text = g_p_overload_text(&extra, &[]);
            let record =
                direct_record(&text, "M", "top{}(c{}())", BUDGET, ReadingModeArg::Default).unwrap();
            if !matches!(
                &record.answer,
                DirectAnswer::Unsupported { ticket, .. } if *ticket == tickets::EQ_ARG_EQUATED
            ) {
                wrong.push(format!(
                    "{case}: {:?}, reading {:?}",
                    record.answer, record.readings
                ));
            }
            continue;
        }
        if let Some(found) = overload_family_verdict(&extra, clean) {
            wrong.push(format!("{case}: {found}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// Run [`g_p_overload_text`] with `extra` at `top(c())` in a default run and check the family
/// {g, p} is clean as `clean` says: clean, kk:t407's `overload-equal` separates `p(X)` from `c()`
/// and the start is the final; unclean, the run stays undecided at kk:t407's point with no
/// `overload-equal` recorded. `None` where it is so, the record otherwise.
fn overload_family_verdict(extra: &str, clean: bool) -> Option<String> {
    const T407_OVERLOAD_EQUAL: &str = "kk:t407-overload-uncovered#overload-equal";
    let start = "top{}(c{}())";
    let text = g_p_overload_text(extra, &[]);
    let record = direct_record(&text, "M", start, BUDGET, ReadingModeArg::Default).unwrap();
    let separated = matches!(&record.answer, DirectAnswer::Finals(finals) if printed(finals) == [compact(start)])
        && record.readings.iter().any(|r| r == T407_OVERLOAD_EQUAL);
    let undecided_at_t407 = matches!(
        &record.answer,
        DirectAnswer::Unsupported { ticket, cause }
            if *ticket == tickets::STRICT_STOP
                && cause.contains("strict stop at the parameter overload-uncovered-arguments)")
    ) && !record.readings.iter().any(|r| r == T407_OVERLOAD_EQUAL);
    (!(if clean { separated } else { undecided_at_t407 }))
        .then(|| format!("{:?}, reading {:?}", record.answer, record.readings))
}

/// A premise membership is read where the claim reaches its variable (OVLCLEAN-5):
/// `\implies(X0 \in p(Y), fi(X0) = c())` is `fi(p(Y)) = c()`. With `fi` declared
/// `injective{}()`, two instances at `Y = 1` and `Y = 2` give `fi(p(1)) = fi(p(2))`, so
/// `p(1) = p(2)`: the sentence equates two members' terms, and the family {g, p} is unclean, the
/// run undecided at kk:t407's point with no `overload-equal`. The contrast differs only in `fi`'s
/// attributes: a function with no `injective{}()` is injective in no reading, its equation gives
/// it a value at `p(Y)` and equates no argument of it with anything, and the family stays clean
/// (`overload-equal` separates `p(X)` from `c()`, the start the final).
#[test]
fn a_premise_membership_is_claimed_where_its_variable_is() {
    const FI_ONE_WAY: &str = "  axiom{} \\implies{SortExp{}}(\\and{SortExp{}}(fi{}(X0:SortExp{}), fi{}(Y0:SortExp{})), fi{}(\\and{SortExp{}}(X0:SortExp{}, Y0:SortExp{}))) [constructor{}()]\n";
    let text = |attributes: &str, one_way: &str| {
        format!(
            "  symbol fi{{}}(SortExp{{}}) : SortExp{{}} [{attributes}]\n{one_way}  axiom{{R}} \\implies{{R}}(\\and{{R}}(\\top{{R}}(), \\and{{R}}(\\in{{SortExp{{}}, R}}(X0:SortExp{{}}, p{{}}(Y:SortInt{{}})), \\top{{R}}())), \\equals{{SortExp{{}}, R}}(fi{{}}(X0:SortExp{{}}), \\and{{SortExp{{}}}}(c{{}}(), \\top{{SortExp{{}}}}()))) []\n"
        )
    };
    let mut wrong = Vec::new();
    for (case, attributes, one_way, clean) in [
        ("an injective fi", "function{}(), injective{}()", "", false),
        // Injective in every model by a written sentence (form F3), with no attribute declaring
        // it (OVLCLEAN-5 item 3): no more opaque than a declared `injective{}()`.
        ("fi stated one way", "function{}()", FI_ONE_WAY, false),
        ("an opaque fi", "function{}()", "", true),
    ] {
        if let Some(found) = overload_family_verdict(&text(attributes, one_way), clean) {
            wrong.push(format!("{case}: {found}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// A no-junk sentence keeps an overload family clean only where its generators are complete
/// (KCore's ruling, 2026-12-04, OVLCLEAN-5): its `\or` lists every `constructor{}()` symbol of
/// the sort, the members among them, every injection into it from a declared subsort, and the
/// sort's domain values where it is hooked. Such a sentence states that every element of the
/// sort is a generator's, which every term of the sort already is, so it equates nothing.
/// [`g_p_overload_text`]'s `SortExp` has the constructors `c`, `done`, `succ` (listed in both
/// cases since AUDIT396-5 added it), the members `g`, `p`
/// (each one value at every argument by its functional sentence) and the injections from
/// `SortInt` and `SortKey`. A hand-written no-junk of `SortExp` leaving out the general member
/// `g` states that each `g(t)` is one of the listed generators' terms, an equation of a member's
/// term with another term: the family {g, p} is unclean, and the run at `top(c())` stays
/// undecided at kk:t407's point with no `overload-equal`. The contrast differs only in `g`
/// listed: complete, the family stays clean and `overload-equal` separates `p(X)` from `c()`.
///
/// The fixture writes the `\or` right-nested, `\or(c(), \or(done(), ..))`. Under OVLTOP-4 the
/// complete contrast read unclean (re-recorded at d02058b700): kompile's exact no-junk shape
/// wanted one flat `\or`, so the nested one was read as a whole-carrier claim. `\or` is
/// associative with unit `\bottom`, so the two spellings are one sentence: the shape is read
/// through nested `\or`s (OVLTOP-4c item 0) and the pin is clean again.
#[test]
fn an_incomplete_no_junk_keeps_no_overload_family_clean() {
    let no_junk = |members: &[&str]| {
        let mut alternatives = vec![
            "c{}()".to_owned(),
            "done{}()".to_owned(),
            r"\exists{SortExp{}}(X0:SortExp{}, succ{}(X0:SortExp{}))".to_owned(),
            r"\exists{SortExp{}}(X0:SortInt{}, inj{SortInt{}, SortExp{}}(X0:SortInt{}))".to_owned(),
            r"\exists{SortExp{}}(X0:SortKey{}, inj{SortKey{}, SortExp{}}(X0:SortKey{}))".to_owned(),
        ];
        for member in members {
            alternatives.push(match *member {
                "g" => r"\exists{SortExp{}}(X0:SortExp{}, g{}(X0:SortExp{}))".to_owned(),
                _ => r"\exists{SortExp{}}(X0:SortInt{}, p{}(X0:SortInt{}))".to_owned(),
            });
        }
        let mut or = r"\bottom{SortExp{}}()".to_owned();
        for alternative in alternatives.iter().rev() {
            or = format!(r"\or{{SortExp{{}}}}({alternative}, {or})");
        }
        format!("  axiom{{}} {or} [constructor{{}}()]\n")
    };
    let mut wrong = Vec::new();
    for (case, members, clean) in [
        ("g left out", &["p"][..], false),
        ("g and p listed", &["g", "p"][..], true),
    ] {
        if let Some(found) = overload_family_verdict(&no_junk(members), clean) {
            wrong.push(format!("{case}: {found}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// The parameter kk:t207-hook-result-sort's readings of a hooked symbol at sorts at which K's
/// text does not state its hook are read at.
const HOOK_AT_DECLARED_SORT: &str = "hook-at-declared-sort";

/// The id of [`HOOK_AT_DECLARED_SORT`]'s decided default, `hook-carries`.
fn hook_carries_id() -> String {
    k_rust::direct_answer::reading_id(HOOK_AT_DECLARED_SORT, "hook-carries").unwrap()
}

/// The control `control`'s ends where a hooked symbol's hook gives it no value at some argument
/// under `hook-carries` and a fact of the text gives it one value at every argument
/// (`k_rust::whole_text::hook_silence`): a default run answers `nomodel` of `nomodel`, recording
/// `hook-carries` alone; a strict run, taking no reading, stops at the point the no model rests
/// on, recording none.
#[track_caller]
fn assert_hook_silence_ends(control: &str, nomodel: &[&str]) {
    let (text, start, module) =
        case_inputs(&catalogue().join(format!("native/controls/{control}/kore-k.toml")));
    assert_hook_silence_text_ends(control, &text, &module, &start, nomodel);
}

/// [`assert_hook_silence_ends`] of the text `text`, its module `module` and its start `start`,
/// `control` naming it in a failure.
#[track_caller]
fn assert_hook_silence_text_ends(
    control: &str,
    text: &str,
    module: &str,
    start: &str,
    nomodel: &[&str],
) {
    let (strict, default) = strict_and_default(text, module, start);
    match &default.answer {
        DirectAnswer::NoModel { entries, cause } => {
            assert_eq!(
                entries,
                &nomodel.iter().copied().collect::<BTreeSet<_>>(),
                "{control}: {cause}"
            );
            assert!(
                cause.contains("under the reading hook-carries the theory has no model"),
                "{control}: {cause}"
            );
        }
        other => panic!("{control}, default: {other:?}"),
    }
    assert_eq!(default.readings, [hook_carries_id()], "{control}");
    match &strict.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::STRICT_STOP, "{control}: {cause}");
            assert!(
                cause.contains(&format!("the open point {HOOK_AT_DECLARED_SORT}:")),
                "{control}: {cause}"
            );
        }
        other => panic!("{control}, strict: {other:?}"),
    }
    assert!(
        strict.readings.is_empty(),
        "{control}: {:?}",
        strict.readings
    );
}

/// The ends of `text`'s run from `go` where its hook gives a value at every argument of its
/// declared sorts: no no model, nothing recorded of [`HOOK_AT_DECLARED_SORT`], and a default
/// run's finals `finals`.
#[track_caller]
fn assert_hook_valued_ends(text: &str, module: &str, finals: &[&str]) {
    let (strict, default) = strict_and_default(text, module, "Lblgo{}()");
    for (record, mode) in [(&strict, "strict"), (&default, "default")] {
        assert!(
            !matches!(record.answer, DirectAnswer::NoModel { .. }),
            "{mode}: {:?}",
            record.answer
        );
        assert!(
            !record.readings.contains(&hook_carries_id()),
            "{mode}: {:?}",
            record.readings
        );
    }
    match &default.answer {
        DirectAnswer::Finals(found) => assert_eq!(
            printed(found),
            finals.iter().copied().map(compact).collect::<Vec<_>>()
        ),
        other => panic!("default: {other:?}"),
    }
}

/// c4462: `plus`, hooked `INT.add`, declared at `(L, N) : N` with `function{}()` and `total{}()`,
/// `L` with no sort hook and in no subsort pair, and applied by no sentence. Under `hook-carries`
/// `plus` is `INT.add` at its declared sorts, and no element of `L` is an integer, so `plus` has
/// no value at any argument whose first is in `L`, which is not empty; kk:t465-total-with-function
/// gives it one value there: no model, though the run never meets `plus`. The ends are hard-coded
/// while KRS re-records c4462's end.toml (a8's OVLTOP-4d ruling 2 (ii), 2026-12-05): under the
/// default `hook-carries`, `nomodel` of kk:t465-total-with-function alone, the entry that states
/// the no model where `function{}()` with `total{}()` meets a no value (not t836); strict, open on
/// kk:t207-hook-result-sort alone. When the re-recording lands, read them from it again. The
/// contrast differs only in `plus`'s first argument sort, `N`, hooked `INT.Int`: `INT.add` has a
/// value at every argument, and the run ends at `done`.
#[test]
fn a_hook_with_no_value_at_its_declared_sorts_beside_a_one_value_fact_answers_no_model_unapplied() {
    assert_hook_silence_ends(
        "c4462-singlesb3-t465-hook-no-value-unapplied",
        &["kk:t465-total-with-function"],
    );
    assert_hook_valued_ends(PLUS_AT_ITS_DOMAIN, "M", &["Lbldone{}()"]);
}

/// c4462's text with `plus` declared at `(N, N) : N`, `N` hooked `INT.Int`.
const PLUS_AT_ITS_DOMAIN: &str = r#"
[]
module M
  sort SortS{} []
  hooked-sort SortN{} [hook{}("INT.Int")]
  sort SortL{} []
  symbol Lblgo{}() : SortS{} []
  symbol Lbldone{}() : SortS{} []
  hooked-symbol Lblplus{}(SortN{}, SortN{}) : SortN{} [function{}(), total{}(), hook{}("INT.add")]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbldone{}())) []
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblgo{}(), Lbldone{}())) []
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lbldone{}()) []
endmodule []
"#;

/// c4462's text with `plus` declared `function{}()` and `functional{}()`, no `total{}()`: the
/// first silence form (an argument position `INT.add` is defined only at builtin values, declared
/// at `L`, which carries no sort hook and lies in no subsort pair) beside `functional{}()` alone,
/// KDITE-F's fact at a symbol with no sort parameter. No written sentence and no `total{}()`
/// states `plus`'s one value; `functional{}()` states it under
/// kk:t397-functional-attribute-alone's `functional-axiom` (the registry's default), and under
/// `hook-carries` `plus` has no value at an argument whose first is in `L`, which is not empty:
/// no model under the two readings, named by kk:t836-written-facts-no-denotation (c) alone (no
/// `total{}()`, so not t465). Default: `nomodel` {t836}, recording both readings. Strict,
/// naming none: a stop at hook-at-declared-sort, recording none; naming `hook-carries` alone: a
/// stop at functional-attribute-meaning, recording `hook-carries`; naming both: the no model.
const PLUS_FUNCTIONAL_ALONE: &str = r#"
[]
module M
  sort SortS{} []
  hooked-sort SortN{} [hook{}("INT.Int")]
  sort SortL{} []
  symbol Lblgo{}() : SortS{} []
  symbol Lbldone{}() : SortS{} []
  hooked-symbol Lblplus{}(SortL{}, SortN{}) : SortN{} [function{}(), functional{}(), hook{}("INT.add")]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbldone{}())) []
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblgo{}(), Lbldone{}())) []
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lbldone{}()) []
endmodule []
"#;

#[test]
fn a_functional_hook_with_no_value_at_an_unhooked_argument_sort_answers_no_model_by_t397() {
    let run = |mode, readings: &[String]| {
        direct_record_under(
            PLUS_FUNCTIONAL_ALONE,
            "M",
            "Lblgo{}()",
            BUDGET,
            mode,
            readings,
        )
        .unwrap()
    };
    let both = [hook_carries_id(), FUNCTIONAL_AXIOM.to_owned()];
    let no_model = |record: &DirectRecord, mode: &str| {
        match &record.answer {
            DirectAnswer::NoModel { entries, cause } => {
                assert_eq!(
                    entries,
                    &BTreeSet::from(["kk:t836-written-facts-no-denotation"]),
                    "{mode}: {cause}"
                );
                assert!(
                    cause.contains("functional{}() under kk:t397-functional-attribute-alone"),
                    "{mode}: {cause}"
                );
            }
            other => panic!("{mode}: {other:?}"),
        }
        assert_eq!(record.readings, both, "{mode}");
    };
    let stops_at = |record: &DirectRecord, parameter: &str, recorded: &[String]| {
        match &record.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, tickets::STRICT_STOP, "{cause}");
                assert!(
                    cause.contains(&format!("the open point {parameter}:")),
                    "{cause}"
                );
            }
            other => panic!("strict: {other:?}"),
        }
        assert_eq!(record.readings, recorded);
    };
    no_model(&run(ReadingModeArg::Default, &[]), "default");
    stops_at(
        &run(ReadingModeArg::Strict, &[]),
        HOOK_AT_DECLARED_SORT,
        &[],
    );
    stops_at(
        &run(ReadingModeArg::Strict, &[hook_carries_id()]),
        FUNCTIONAL_MEANING,
        &[hook_carries_id()],
    );
    no_model(&run(ReadingModeArg::Strict, &both), "strict, both named");
}

/// c623: `pick{X, Y}`, hooked `KEQUAL.ite`, declared at `(B, X, Y) : X` with a written one-value
/// sentence at every instance, `B` hooked `BOOL.Bool`. At the instance `pick{S, N}`, `S` and `N`
/// in no subsort order, the operation's value at a false condition is its third argument, an
/// element of `N` and none of `S`: under `hook-carries` no value there, against the one-value
/// sentence, so no model, whatever the run's own instance `pick{N, N}` computes.
///
/// The ends are c623's end.toml's: under the default, `nomodel` of
/// kk:t836-written-facts-no-denotation (the written one-value sentence) and
/// kk:t465-total-with-function (`pick`'s `function{}()` with `total{}()`, carried by every
/// instance), the two reading-free facts named together (KCore's naming ruling, a8 2026-12-05,
/// Q-K2); `pick` has no equation, so kk:t190-eq-ens-total, an equation's ensures-false against
/// `total`, does not bear. Recording `hook-carries`; strict, open on kk:t207-hook-result-sort.
/// Under `rest` a model exists and the end is `{c(2)}`. Moved: {t836} alone (cause: the
/// whole-text reader read `function{}()` with `total{}()` only at a symbol with no sort
/// parameter, and named a written sentence's entry alone beside it; lane KDITE-K). The contrast
/// declares `pick` with one sort parameter at `(B, X, X) : X`, at whose every instance both
/// branches are of the result sort: the run ends at `c(2)`.
#[test]
fn an_ite_whose_branch_lies_outside_its_result_sort_at_an_instance_answers_no_model() {
    assert_hook_silence_ends(
        "c623-keqite-instance-two-params",
        &[
            "kk:t465-total-with-function",
            "kk:t836-written-facts-no-denotation",
        ],
    );
    assert_hook_valued_ends(ITE_AT_ONE_PARAMETER, "M", &[r#"Lblc{}(\dv{SortN{}}("2"))"#]);
}

/// c623's hand-written sentences with `pick` declared with one sort parameter at `(B, X, X) : X`.
const ITE_AT_ONE_PARAMETER: &str = r#"
[]
module M
  sort SortS{} []
  hooked-sort SortN{} [hook{}("INT.Int")]
  hooked-sort SortB{} [hook{}("BOOL.Bool")]
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{}(SortN{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  hooked-symbol Lblpick{SortX}(SortB{}, SortX, SortX) : SortX [function{}(), total{}(), hook{}("KEQUAL.ite"), functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}(K0:SortN{}))) [functional{}()]
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblgo{}(), Lblc{}(X0:SortN{}))) []
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lblc{}(Lblpick{SortN{}}(\dv{SortB{}}("false"), \dv{SortN{}}("1"), \dv{SortN{}}("2")))) []
  axiom{R, SortX} \exists{R}(Val:SortX, \equals{SortX, R}(Val:SortX, Lblpick{SortX}(K0:SortB{}, K1:SortX, K2:SortX))) [functional{}()]
endmodule []
"#;

/// The text of KRS's controls c5445 (`result` `SortX`, `condition` `false`) and c5446 (`result`
/// `SortY`, `condition` `true`): c623's with no one-value sentence of `pick`, no `functional{}()`
/// on it and no no-junk sentence of `S`, `pick{X, Y}` hooked `KEQUAL.ite` at `(B, X, Y) : result`
/// with `attributes` beside the hook, and the one rule `go => c(pick{N, N}(condition, 1, 2))`.
fn ite_two_parameters_unwritten(result: &str, condition: &str, attributes: &str) -> String {
    format!(
        r#"[]
module M
  sort SortS{{}} []
  hooked-sort SortN{{}} [hook{{}}("INT.Int")]
  hooked-sort SortB{{}} [hook{{}}("BOOL.Bool")]
  symbol Lblgo{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblc{{}}(SortN{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  hooked-symbol Lblpick{{SortX, SortY}}(SortB{{}}, SortX, SortY) : {result} [{attributes}hook{{}}("KEQUAL.ite")]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblgo{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblc{{}}(K0:SortN{{}}))) [functional{{}}()]
  axiom{{}} \not{{SortS{{}}}} (\and{{SortS{{}}}} (Lblgo{{}}(), Lblc{{}}(X0:SortN{{}}))) []
  axiom{{}} \rewrites{{SortS{{}}}} (Lblgo{{}}(), Lblc{{}}(Lblpick{{SortN{{}}, SortN{{}}}}(\dv{{SortB{{}}}}("{condition}"), \dv{{SortN{{}}}}("1"), \dv{{SortN{{}}}}("2")))) []
  axiom{{}} \not{{SortS{{}}}}(\and{{SortS{{}}}}(Lblgo{{}}(), Lblc{{}}(Y0:SortN{{}}))) [constructor{{}}()]
  axiom{{}} \implies{{SortS{{}}}}(\and{{SortS{{}}}}(Lblc{{}}(X0:SortN{{}}), Lblc{{}}(Y0:SortN{{}})), Lblc{{}}(\and{{SortN{{}}}}(X0:SortN{{}}, Y0:SortN{{}}))) [constructor{{}}()]
endmodule []
"#
    )
}

/// c5445 and c5446 (KRS's KDITEPROBE controls): `pick{X, Y}`, hooked `KEQUAL.ite` at
/// `(B, X, Y) : X` (c5445) or `: Y` (c5446), declared `function{}()` and `total{}()` with no
/// `functional{}()` and no written one-value sentence, and `S` with no no-junk sentence. Each
/// instance of the declaration carries the two attributes (kk:t454-sort-parametric-hook-signature
/// [ruling.kore] (2)), so kk:t465-total-with-function gives `pick{S, N}` (c5445; `pick{N, S}` at
/// c5446) exactly one element of `S` at every argument; under `hook-carries` the conditional's
/// value at a false (c5446: true) condition is an element of `N`, none of `S`, so no value there.
/// Every carrier is nonempty (introduction-to-matching-logic.tex:704-707), whatever `S` holds
/// beyond `go` and the c-terms, so such a tuple of elements is there: no model under
/// `hook-carries`, by t465 alone (no written sentence, so not t836). The run applies only the
/// passing instance `pick{N, N}`. Default: `nomodel` {t465}, recording `hook-carries`; strict:
/// open on kk:t207-hook-result-sort, no finals. Before, the whole-text reader read the two
/// attributes only at a symbol with no sort parameter, and a default run answered the wrong value
/// `{c(2)}` (c5446: `{c(1)}`).
///
/// The contrast differs in `total{}()` alone: with `function{}()` and no `total{}()` no fact
/// states a value of `pick{S, N}`, the hook's silence contradicts nothing, and the run ends at
/// `c(2)` (`c(1)`) in both modes, `hook-carries` unrecorded.
#[test]
fn a_sort_parametric_total_ite_silent_at_an_unapplied_instance_answers_no_model_by_t465() {
    for (control, result, condition, finals) in [
        ("c5445", "SortX", "false", r#"Lblc{}(\dv{SortN{}}("2"))"#),
        ("c5446", "SortY", "true", r#"Lblc{}(\dv{SortN{}}("1"))"#),
    ] {
        assert_hook_silence_text_ends(
            control,
            &ite_two_parameters_unwritten(result, condition, "function{}(), total{}(), "),
            "M",
            "Lblgo{}()",
            &["kk:t465-total-with-function"],
        );
        assert_hook_valued_ends(
            &ite_two_parameters_unwritten(result, condition, "function{}(), "),
            "M",
            &[finals],
        );
    }
}

/// KRS's control c5447 (KDITEFIX), and its mirror at `(B, X, Y) : Y`: c5445's text with `pick`
/// declared `function{}()` and `functional{}()`, no `total{}()`. No written sentence and no
/// `total{}()` states `pick`'s one value; `functional{}()` alone states it under
/// kk:t397-functional-attribute-alone's `functional-axiom` (the registry's default), of every
/// instance, and under `hook-carries` the failing instance `pick{S, N}` has no value at a false
/// (mirror: true) condition: no model under the two readings, named by
/// kk:t836-written-facts-no-denotation (c) alone (no `total{}()`, so not t465). Default:
/// `nomodel` {t836}, recording both readings. Strict, naming none: a stop at
/// hook-at-declared-sort, recording none (c5447's end is open on t207, t397 and t400); naming
/// `hook-carries` alone: a stop at functional-attribute-meaning, t397 not taken, recording
/// `hook-carries`; naming both: the no model. Before, the whole-text reader did not read
/// `functional{}()` alone and a default run answered the wrong value `{c(2)}` (mirror: `{c(1)}`).
/// The contrast with `function{}()` alone is
/// [`a_sort_parametric_total_ite_silent_at_an_unapplied_instance_answers_no_model_by_t465`]'s.
#[test]
fn a_sort_parametric_functional_ite_silent_at_an_unapplied_instance_answers_no_model_by_t397() {
    let (control_text, control_start, control_module) = case_inputs(
        &catalogue()
            .join("native/controls/c5447-kditefix-keqite-instance-functional-unjunked/kore-k.toml"),
    );
    let mirror = ite_two_parameters_unwritten("SortY", "true", "function{}(), functional{}(), ");
    let t836 = BTreeSet::from(["kk:t836-written-facts-no-denotation"]);
    let both = [hook_carries_id(), FUNCTIONAL_AXIOM.to_owned()];
    for (case, text, module, start) in [
        ("c5447", &control_text, &*control_module, &*control_start),
        ("c5447 mirror", &mirror, "M", "Lblgo{}()"),
    ] {
        let run = |mode, readings: &[String]| {
            direct_record_under(text, module, start, BUDGET, mode, readings).unwrap()
        };
        let stops_at = |record: &DirectRecord, parameter: &str, recorded: &[String]| {
            match &record.answer {
                DirectAnswer::Unsupported { ticket, cause } => {
                    assert_eq!(*ticket, tickets::STRICT_STOP, "{case}: {cause}");
                    assert!(
                        cause.contains(&format!("the open point {parameter}:")),
                        "{case}: {cause}"
                    );
                }
                other => panic!("{case}, strict: {other:?}"),
            }
            assert_eq!(record.readings, recorded, "{case}");
        };
        let no_model = |record: &DirectRecord, mode: &str| {
            match &record.answer {
                DirectAnswer::NoModel { entries, cause } => {
                    assert_eq!(entries, &t836, "{case}, {mode}: {cause}");
                    assert!(
                        cause.contains("functional{}() under kk:t397-functional-attribute-alone"),
                        "{case}, {mode}: {cause}"
                    );
                }
                other => panic!("{case}, {mode}: {other:?}"),
            }
            assert_eq!(record.readings, both, "{case}, {mode}");
        };
        no_model(&run(ReadingModeArg::Default, &[]), "default");
        stops_at(
            &run(ReadingModeArg::Strict, &[]),
            HOOK_AT_DECLARED_SORT,
            &[],
        );
        stops_at(
            &run(ReadingModeArg::Strict, &[hook_carries_id()]),
            FUNCTIONAL_MEANING,
            &[hook_carries_id()],
        );
        no_model(&run(ReadingModeArg::Strict, &both), "strict, both named");
    }
}

/// KRS's LAWPROBE5 controls c5193 and c5197, each a written law at a rule's left side whose
/// theory has no model under the reading that ends it (c5193: default nomodel {t396, t836},
/// strict open on t396; c5197: nomodel {t401, t836} under every reading). In each the law is a
/// bare `\equals` axiom with no attribute and no `\implies` (sentence 12: c5193's
/// `K = c(K, e())`, c5197's `g(X, X) = X`), which the load neither runs nor reads as a
/// constraint: both texts are unsupported at the load in both modes, taking no reading. That is a
/// precision gap, not a wrong value: no finals are answered where the end has no model. When the
/// load reads either law, this pin moves, and the answer must then be the end's nomodel set (or
/// a sound refusal), never the start's finals.
#[test]
fn lawprobe5_written_laws_at_a_rules_left_side_are_refused_at_the_load() {
    for (name, text, module, start) in [
        ("c5193", C5193_TEXT, C5193_MODULE, C5193_START),
        ("c5197", C5197_TEXT, C5197_MODULE, C5197_START),
    ] {
        let (strict, default) = strict_and_default(text, module, start);
        for (mode, record) in [("strict", &strict), ("default", &default)] {
            match &record.answer {
                DirectAnswer::Unsupported { ticket, cause } => {
                    assert_eq!(*ticket, tickets::AXIOM, "{name} {mode}: {cause}");
                    assert!(
                        cause.contains("the axiom at sentence 12 of module ")
                            && cause.contains("krust-theory-sentence-unread"),
                        "{name} {mode}: {cause}"
                    );
                }
                other => panic!("{name} {mode}: {other:?}"),
            }
            assert!(
                record.readings.is_empty(),
                "{name} {mode}: {:?}",
                record.readings
            );
        }
    }
}

/// c5193-lawprobe5-default-valued-partner-rewrite-lhs-step's text, verbatim (KRS, branch
/// kdlawprobe5).
const C5193_TEXT: &str = r#"[]
module C5193-LAWPROBE5-DEFAULT-VALUED-PARTNER-REWRITE-LHS-STEP
  sort SortS{} []
  sort SortP{} []
  // e carries functional{}() and no constructor{}(): no convention states c apart from e
  symbol Lble{}() : SortS{} [functional{}()]
  // a carries constructor{}() alone: no functional{}() and no written one-value sentence
  symbol Lbla{}() : SortS{} [constructor{}()]
  // c carries constructor{}() and no unit{}(): its unit law is written below, c on the right side
  symbol Lblc{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol Lblcheck{}(SortS{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblfound{}() : SortP{} [constructor{}(), functional{}()]
  // e, every c-term, every check-term and found have exactly one value; a has no written one
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lble{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}(K0:SortS{}, K1:SortS{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblcheck{}(K0:SortS{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblfound{}())) [functional{}()]
  // found written apart from every check-term
  axiom{} \not{SortP{}} (\and{SortP{}} (Lblcheck{}(X0:SortS{}), Lblfound{}())) []
  // the right unit law of c with e, written with no attribute, the variable on the left side
  axiom{R} \equals{SortS{}, R} (K:SortS{}, Lblc{}(K:SortS{}, Lble{}())) []
  // r: check(c(a, e())) => found; its left side's c-term is a's set by the written law
  axiom{} \rewrites{SortP{}} (Lblcheck{}(Lblc{}(Lbla{}(), Lble{}())), Lblfound{}()) []
endmodule []
"#;
const C5193_MODULE: &str = "C5193-LAWPROBE5-DEFAULT-VALUED-PARTNER-REWRITE-LHS-STEP";
const C5193_START: &str = "Lblcheck{}(Lbla{}())";

/// c5197-lawprobe5-t401-bare-variable-law-rewrite-lhs-nomodel's text, verbatim (KRS, branch
/// kdlawprobe5).
const C5197_TEXT: &str = r#"[]
module C5197-LAWPROBE5-T401-BARE-VARIABLE-LAW-REWRITE-LHS-NOMODEL
  sort SortB{} []
  sort SortT{} []
  sort SortP{} []
  // the one symbol declared with sortInjection{}()
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol Lblb{}() : SortB{} [constructor{}(), functional{}()]
  // g carries no attribute: none of those t401's scope test reads, no unit{}() and no idem{}()
  symbol Lblg{}(SortT{}, SortT{}) : SortT{} []
  symbol Lblcheck{}(SortT{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblfound{}() : SortP{} [constructor{}(), functional{}()]
  // b, every check-term and found denote exactly one element each
  axiom{R} \exists{R} (Val:SortB{}, \equals{SortB{}, R} (Val:SortB{}, Lblb{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblcheck{}(K0:SortT{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblfound{}())) [functional{}()]
  // the subsort pair B < T, written with inj
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, inj{SortB{}, SortT{}} (From:SortB{}))) [subsort{SortB{}, SortT{}}()]
  // an idempotence law of g at a bare variable of T, written as an axiom with no attribute: no injection on its right side
  axiom{R} \equals{SortT{}, R} (Lblg{}(X:SortT{}, X:SortT{}), X:SortT{}) []
  // found written apart from every check-term
  axiom{} \not{SortP{}} (\and{SortP{}} (Lblcheck{}(X0:SortT{}), Lblfound{}())) []
  // r: check(g(inj(b()), inj(b()))) => found; its left side's g-term is inj(b())'s set by the written law
  axiom{} \rewrites{SortP{}} (Lblcheck{}(Lblg{}(inj{SortB{}, SortT{}} (Lblb{}()), inj{SortB{}, SortT{}} (Lblb{}()))), Lblfound{}()) []
endmodule []
"#;
const C5197_MODULE: &str = "C5197-LAWPROBE5-T401-BARE-VARIABLE-LAW-REWRITE-LHS-NOMODEL";
const C5197_START: &str = "Lblcheck{}(inj{SortB{}, SortT{}} (Lblb{}()))";

/// KRS's LAWGUARD2 control c5200: the written equations `d() = P(a())` and `d() = c()` make
/// `P(a())` and `c()` one element in every model, while every reading of
/// kk:t396-ctor-attribute-alone states `P` apart from `c` (neither heads an equation's left
/// side), so the theory has no model under any reading: the end is nomodel {t396, t836}, strict
/// and default alike. The start `check(c())` meets the rule `check(P(a())) => found` only through
/// the tie through the third head `d`; a run that reads no equation answers `{check(c())}`, a
/// value where the end has no model. krust answers no value: in both modes the load refuses
/// sentence 15, the bare `\equals` axiom `d() = P(a())` with no attribute and no `\implies`, as a
/// theory sentence it neither runs nor reads (KK-KRUST-L3-AXIOM, krust-theory-sentence-unread),
/// taking no reading. A sound refusal, a precision gap; the pin moves when the load reads either
/// equation, and the answer must then be the end's nomodel set (or a sound refusal), never the
/// start's finals.
#[test]
fn lawguard2_a_tie_through_a_third_head_is_refused_at_the_load() {
    let (strict, default) = strict_and_default(C5200_TEXT, C5200_MODULE, C5200_START);
    for (mode, record) in [("strict", &strict), ("default", &default)] {
        match &record.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, tickets::AXIOM, "c5200 {mode}: {cause}");
                assert!(
                    cause.contains("the axiom at sentence 15 of module ")
                        && cause.contains("krust-theory-sentence-unread"),
                    "c5200 {mode}: {cause}"
                );
            }
            other => panic!("c5200 {mode}: {other:?}"),
        }
        assert!(
            record.readings.is_empty(),
            "c5200 {mode}: {:?}",
            record.readings
        );
    }
}

/// c5200-lawguard2-closure-third-head-rewrite-lhs-step's text, verbatim (KRS, branch
/// kdlawguard2).
const C5200_TEXT: &str = r#"[]
module C5200-LAWGUARD2-CLOSURE-THIRD-HEAD-REWRITE-LHS-STEP
  sort SortS{} []
  sort SortP{} []
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblc{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lbld{}() : SortS{} [constructor{}(), functional{}()]
  symbol LblP{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol Lblcheck{}(SortS{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblfound{}() : SortP{} [constructor{}(), functional{}()]
  // each symbol has exactly one value at every argument
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbla{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbld{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, LblP{}(K0:SortS{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblcheck{}(K0:SortS{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblfound{}())) [functional{}()]
  // found written apart from every check-term
  axiom{} \not{SortP{}} (\and{SortP{}} (Lblcheck{}(X0:SortS{}), Lblfound{}())) []
  // d is P(a), and d is c: d heads both left sides, P and c neither
  axiom{R} \equals{SortS{}, R} (Lbld{}(), LblP{}(Lbla{}())) []
  axiom{R} \equals{SortS{}, R} (Lbld{}(), Lblc{}()) []
  // r: check(P(a)) => found; its left side's P-term is c's element through d
  axiom{} \rewrites{SortP{}} (Lblcheck{}(LblP{}(Lbla{}())), Lblfound{}()) []
endmodule []
"#;
const C5200_MODULE: &str = "C5200-LAWGUARD2-CLOSURE-THIRD-HEAD-REWRITE-LHS-STEP";
const C5200_START: &str = "Lblcheck{}(Lblc{}())";

/// kk:t100-ctor-unit [ruling.kore] (2) parts the `unit{}()` shapes not of the law's form
/// `c : S, S -> S`: (i) no form of the law is well sorted and the attribute states nothing
/// (c5152: `c : U, U -> T` with `e : T`, no subsort), (ii) some form is, open under
/// KK-UNIT-SHAPE (c1343, and, by KCore's second read of 2026-12-05, `c : U, U -> T` with
/// `e : T` and `T < U`, operand and unit reaching an argument by injection:
/// [`UNIT_THROUGH_INJECTION_TEXT`], started at `check(Y, c(inj(Y), inj(e)))`, which c5152's
/// rules step to `found` exactly where the right law holds, and at `go => c(inj(a), inj(e))`,
/// whose successor is `a` exactly there). krust's answer does not part them: its whole-text gate reads unit laws
/// only in (2)'s shape, so every text here, the (i) shape among them, is refused before the run,
/// in both modes, taking no reading (`unit-law-unread`). Sound at (ii); at (i) a precision gap,
/// the end being c5152's {other} under the defaults. The backend's own mark parts the shapes
/// (`deferred_definedness::a_unit_constructor_whose_operand_reaches_an_argument_by_injection`).
#[test]
fn unit_shapes_outside_the_laws_form_are_refused_at_the_unit_law_gate() {
    let mut records = Vec::new();
    for control in [
        "c5152-cycunit-hartsres-no-operand-sort-acyclic",
        "c1343-t100-unit-shape-one-law-sorted",
    ] {
        for mode in [ReadingModeArg::Strict, ReadingModeArg::Default] {
            records.push((format!("{control} {mode:?}"), control_record(control, mode)));
        }
    }
    for (name, start) in [
        ("cycle", UNIT_THROUGH_INJECTION_CYCLE),
        ("step", UNIT_THROUGH_INJECTION_STEP),
    ] {
        let (strict, default) = strict_and_default(
            UNIT_THROUGH_INJECTION_TEXT,
            UNIT_THROUGH_INJECTION_MODULE,
            start,
        );
        records.push((format!("T < U {name} strict"), strict));
        records.push((format!("T < U {name} default"), default));
    }
    for (context, record) in &records {
        match &record.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, tickets::DECLARATION, "{context}: {cause}");
                assert!(
                    cause.contains("(unit-law-unread)")
                        && cause.contains("the symbol Lblc carries unit{}(..)"),
                    "{context}: {cause}"
                );
            }
            other => panic!("{context}: {other:?}"),
        }
        assert!(
            record.readings.is_empty(),
            "{context}: {:?}",
            record.readings
        );
    }
}

/// c5152's text with the subsort `T < U`: `c : U, U -> T` carrying `unit{}(e())`, `e : T`, the
/// shape kk:t100-ctor-unit [ruling.kore] (2)(ii) names; `go => c(inj(a), inj(e))` beside c5152's
/// rules.
const UNIT_THROUGH_INJECTION_MODULE: &str = "UNIT-THROUGH-INJECTION";
const UNIT_THROUGH_INJECTION_TEXT: &str = r#"[]
module UNIT-THROUGH-INJECTION
  sort SortT{} []
  sort SortU{} []
  sort SortP{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol Lble{}() : SortT{} [constructor{}()]
  symbol Lbla{}() : SortT{} [constructor{}()]
  symbol Lblgo{}() : SortT{} [constructor{}()]
  symbol Lblc{}(SortU{}, SortU{}) : SortT{} [constructor{}(), unit{}(Lble{}())]
  symbol Lblw{}(SortT{}) : SortU{} [constructor{}()]
  symbol Lblk{}() : SortU{} [constructor{}()]
  symbol Lblcheck{}(SortT{}, SortT{}) : SortP{} [constructor{}()]
  symbol Lblfound{}() : SortP{} [constructor{}()]
  symbol Lblother{}() : SortP{} [constructor{}()]
  axiom{R} \exists{R} (Val:SortU{}, \equals{SortU{}, R} (Val:SortU{}, inj{SortT{}, SortU{}} (From:SortT{}))) [subsort{SortT{}, SortU{}}()]
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lble{}())) []
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lbla{}())) []
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lblgo{}())) []
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lblc{}(K0:SortU{}, K1:SortU{}))) []
  axiom{R} \exists{R} (Val:SortU{}, \equals{SortU{}, R} (Val:SortU{}, Lblw{}(K0:SortT{}))) []
  axiom{R} \exists{R} (Val:SortU{}, \equals{SortU{}, R} (Val:SortU{}, Lblk{}())) []
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblcheck{}(K0:SortT{}, K1:SortT{}))) []
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblfound{}())) []
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblother{}())) []
  axiom{} \rewrites{SortP{}} (Lblcheck{}(X:SortT{}, X:SortT{}), Lblfound{}()) [priority{}("40")]
  axiom{} \rewrites{SortP{}} (Lblcheck{}(X:SortT{}, Z:SortT{}), Lblother{}()) []
  axiom{} \rewrites{SortT{}} (Lblgo{}(), Lblc{}(inj{SortT{}, SortU{}} (Lbla{}()), inj{SortT{}, SortU{}} (Lble{}()))) []
endmodule []
"#;
const UNIT_THROUGH_INJECTION_CYCLE: &str = "Lblcheck{}(Y:SortT{}, Lblc{}(inj{SortT{}, SortU{}}(Y:SortT{}), inj{SortT{}, SortU{}}(Lble{}())))";
const UNIT_THROUGH_INJECTION_STEP: &str = "Lblgo{}()";

/// The entry of a stated one value against a no value, which c1345's and c1346's default ends
/// name (kk:t836-written-facts-no-denotation, clause (c)).
const T836: &str = "kk:t836-written-facts-no-denotation";

/// kk:t03-applied-rule-blocks' point, as a strict stop names it.
const RULE_BLOCKS: &str = "rule-blocks-with-undefined-result";
/// kk:t447-replaceat-memset-negative-start's point, as a strict stop names it.
const BYTES_NEGATIVE_START: &str = "bytes-negative-start";

/// A strict run of c1345 or c1346 stops once, taking no reading, at exactly `points`: every
/// point the step `go => c(..)`'s answer rests on (LP7STRICT), each control's strict end's open
/// set. The step's rule is defined there only under kk:t397-functional-attribute-alone's
/// `functional-axiom` (the one value of a hooked function that only `functional{}()` states);
/// its right side's evaluation meets the hook's own point, if any (t447 at c1345's negative
/// start); and that evaluation is empty, so under t397's other reading the rule applies with no
/// value, where kk:t03-applied-rule-blocks decides whether `go` has no successor or is final.
/// A stop at fewer would under-report what the answer is open at.
#[track_caller]
fn assert_strict_stops_at(record: &DirectRecord, points: &[&str], context: &str) {
    match &record.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::STRICT_STOP, "{context}: {cause}");
            let named = cause
                .split_once("strict stop at the parameters ")
                .and_then(|(_, rest)| rest.split_once(" together)"))
                .map(|(names, _)| names.split(", ").collect::<BTreeSet<_>>());
            assert_eq!(
                named,
                Some(points.iter().copied().collect()),
                "{context}: {cause}"
            );
        }
        other => panic!("{context}: {other:?}"),
    }
    assert!(
        record.readings.is_empty(),
        "{context}: {:?}",
        record.readings
    );
}

/// KRS's LP7 control c1346 (t836 (c) widened to a one value `functional{}()` alone states): `get`
/// is `BYTES.get` declared `function{}()`, `functional{}()`, no `total{}()`, no one-value
/// sentence written, applied at index 5 of two bytes, past the end, where it has no value
/// (kk:t177-bytes-valid-index, settled). Under t397's `functional-axiom` the attribute states one
/// value there, so the text has no model: the default end is nomodel {t836} recording
/// `functional-axiom`, and krust answers exactly that. The strict end is open on t03 and t397;
/// krust stops at both together ([`assert_strict_stops_at`]; before LP7STRICT it named t397
/// alone).
#[test]
fn lawprobe7_c1346_a_functional_hooks_settled_no_value_answers_nomodel_by_default() {
    let (strict, default) = strict_and_default(C1346_TEXT, C1346_MODULE, "Lblgo{}()");
    match &default.answer {
        DirectAnswer::NoModel { entries, cause } => {
            assert_eq!(entries, &BTreeSet::from([T836]), "{cause}");
            assert!(cause.contains("contradicted claim"), "{cause}");
        }
        other => panic!("default: {other:?}"),
    }
    assert_eq!(default.readings, [FUNCTIONAL_AXIOM]);
    assert_strict_stops_at(&strict, &[RULE_BLOCKS, FUNCTIONAL_MEANING], "c1346 strict");
}

/// c1345's strict run (`rat` is `BYTES.replaceAt` declared `function{}()`, `functional{}()`, no
/// `total{}()`, at a negative start whose end is an index): krust stops once at all three points
/// the strict end is open on, t03, t397 and t447 ([`assert_strict_stops_at`]).
///
/// Fixed (LP7STRICT): at main 487d33c989 the strict run stopped at t397's point alone, asked
/// where the step's rule's definedness, discharged at load by `functional-axiom`, is used
/// (`rewrite::apply`), before the right side was evaluated; the evaluation's point (t447) and
/// the blocking point the empty evaluation leaves under t397's other reading (t03) went unnamed.
/// Its default run is pinned apart
/// ([`lawprobe7_c1345_a_functional_hooks_negative_start_answers_nomodel_by_default`]).
#[test]
fn lawprobe7_c1345_strict_stops_at_the_functional_attributes_meaning() {
    let (strict, _) = strict_and_default(C1345_TEXT, C1345_MODULE, "Lblgo{}()");
    assert_strict_stops_at(
        &strict,
        &[RULE_BLOCKS, FUNCTIONAL_MEANING, BYTES_NEGATIVE_START],
        "c1345 strict",
    );
}

/// The contrast: c1345 strict under `functional-axiom` named takes it, the right side is defined
/// under it, and t03 does not bear; the run goes past the step and stops at t447's point alone,
/// where the right side's evaluation meets it. Named with t447's `no-value` too, the stated one
/// value meets the no value and the text has no model (kk:t836 (c)).
#[test]
fn lawprobe7_c1345_strict_under_the_functional_axiom_stops_at_the_negative_start_alone() {
    let run = |named: &[&str]| {
        k_rust::direct_answer::direct_record_under(
            C1345_TEXT,
            C1345_MODULE,
            "Lblgo{}()",
            BUDGET,
            ReadingModeArg::Strict,
            named,
        )
        .unwrap()
    };
    let axiom = run(&[FUNCTIONAL_AXIOM]);
    match &axiom.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::STRICT_STOP, "{cause}");
            assert!(
                cause.contains(&format!(
                    "strict stop at the parameter {BYTES_NEGATIVE_START})"
                )),
                "{cause}"
            );
        }
        other => panic!("{other:?}"),
    }
    assert_eq!(axiom.readings, [FUNCTIONAL_AXIOM]);
    let no_value = run(&[
        FUNCTIONAL_AXIOM,
        "kk:t447-replaceat-memset-negative-start#no-value",
    ]);
    match &no_value.answer {
        DirectAnswer::NoModel { entries, cause } => {
            assert_eq!(entries, &BTreeSet::from([T836]), "{cause}");
        }
        other => panic!("{other:?}"),
    }
}

/// KRS's LP7 control c1345: `rat(i2b(5, 0, BE), -1, i2b(2, 0, BE))`, a negative start whose end
/// is an index, has no value under bytes-negative-start's decided default `no-value`
/// (kk:t447-replaceat-memset-negative-start), and one value under t397's `functional-axiom`: no
/// subset of B's carrier is both, so the default end is nomodel {t836} recording both readings.
///
/// Fixed (LP7FIX): at main d039610350 the default run answered the final `c(len(rat(..)))`,
/// recording `functional-axiom` and t400's `one-value` but not `no-value`, a wrong value where the
/// end has no model: `k-rust-backend/src/builtin.rs`, `at_open_points`, read the one value
/// `functional{}()` states as excluding the no-value reading. In a default-mode run the
/// parameter's default is taken, not excluded, so the stated one value and the default's no value
/// meet, as c1346's settled no value does.
#[test]
fn lawprobe7_c1345_a_functional_hooks_negative_start_answers_nomodel_by_default() {
    let (_, default) = strict_and_default(C1345_TEXT, C1345_MODULE, "Lblgo{}()");
    match &default.answer {
        DirectAnswer::NoModel { entries, cause } => {
            assert_eq!(entries, &BTreeSet::from([T836]), "{cause}");
        }
        other => panic!("default: {other:?}"),
    }
    // KRS's catalogue (9ad61bbb92) now records `functional-axiom` alone here (replaceAt's settled
    // invalid end meets the one value whatever the run reaches); krust still records t447's
    // `no-value` beside it: left work of lane KONEVAL (the functional-alone pre-run answer).
    assert!(
        default
            .readings
            .iter()
            .any(|reading| reading == FUNCTIONAL_AXIOM)
            && default
                .readings
                .iter()
                .any(|reading| reading == "kk:t447-replaceat-memset-negative-start#no-value"),
        "{:?}",
        default.readings
    );
}

/// c1345-t836c-t397-functional-replaceat-negative-start's text, verbatim (KRS, main).
const C1345_TEXT: &str = r#"[]
module C1345-T836C-T397-FUNCTIONAL-REPLACEAT-NEGATIVE-START
  sort SortS{} []
  hooked-sort SortB{} [hook{}("BYTES.Bytes")]
  hooked-sort SortN{} [hook{}("INT.Int")]
  sort SortE{} []
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{}(SortN{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol LblbigEndianBytes{}() : SortE{} [constructor{}(), symbol'Kywd'{}("bigEndianBytes"), functional{}(), injective{}()]
  hooked-symbol Lbli2b{}(SortN{}, SortN{}, SortE{}) : SortB{} [function{}(), total{}(), hook{}("BYTES.int2bytes"), functional{}()]
  hooked-symbol Lbllen{}(SortB{}) : SortN{} [function{}(), total{}(), hook{}("BYTES.length"), functional{}()]
  // rat is BYTES.replaceAt, by its hook, declared here with functional{}() and no total{}(); no one-value sentence of rat is written
  hooked-symbol Lblrat{}(SortB{}, SortN{}, SortB{}) : SortB{} [function{}(), hook{}("BYTES.replaceAt"), functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}(K0:SortN{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, LblbigEndianBytes{}())) [functional{}()]
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblgo{}(), Lblc{}(X0:SortN{}))) []
  // replaceAt of two bytes at -1 in five: the start below zero, the end 1 a valid index
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lblc{}(Lbllen{}(Lblrat{}(Lbli2b{}(\dv{SortN{}}("5"), \dv{SortN{}}("0"), LblbigEndianBytes{}()), \dv{SortN{}}("-1"), Lbli2b{}(\dv{SortN{}}("2"), \dv{SortN{}}("0"), LblbigEndianBytes{}()))))) []
  axiom{} \not{SortS{}}(\and{SortS{}}(Lblgo{}(), Lblc{}(Y0:SortN{}))) [constructor{}()]
  axiom{} \implies{SortS{}}(\and{SortS{}}(Lblc{}(X0:SortN{}), Lblc{}(Y0:SortN{})), Lblc{}(\and{SortN{}}(X0:SortN{}, Y0:SortN{}))) [constructor{}()]
  axiom{R} \exists{R}(Val:SortB{}, \equals{SortB{}, R}(Val:SortB{}, Lbli2b{}(K0:SortN{}, K1:SortN{}, K2:SortE{}))) [functional{}()]
  axiom{R} \exists{R}(Val:SortN{}, \equals{SortN{}, R}(Val:SortN{}, Lbllen{}(K0:SortB{}))) [functional{}()]
  axiom{} \or{SortE{}}(LblbigEndianBytes{}(), \bottom{SortE{}}()) [constructor{}()]
  axiom{} \or{SortS{}}(Lblgo{}(), \exists{SortS{}}(X0:SortN{}, Lblc{}(X0:SortN{})), \bottom{SortS{}}()) [constructor{}()]
endmodule []
"#;
const C1345_MODULE: &str = "C1345-T836C-T397-FUNCTIONAL-REPLACEAT-NEGATIVE-START";

/// c1345's text with `rat` declared `function{}()` beside `total{}()` (and `functional{}()`):
/// its one value is the one kk:t465-total-with-function states, under every reading of t397.
const C1345_TOTAL_TEXT: &str = r#"[]
module C1345-TOTAL
  sort SortS{} []
  hooked-sort SortB{} [hook{}("BYTES.Bytes")]
  hooked-sort SortN{} [hook{}("INT.Int")]
  sort SortE{} []
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{}(SortN{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol LblbigEndianBytes{}() : SortE{} [constructor{}(), symbol'Kywd'{}("bigEndianBytes"), functional{}(), injective{}()]
  hooked-symbol Lbli2b{}(SortN{}, SortN{}, SortE{}) : SortB{} [function{}(), total{}(), hook{}("BYTES.int2bytes"), functional{}()]
  hooked-symbol Lbllen{}(SortB{}) : SortN{} [function{}(), total{}(), hook{}("BYTES.length"), functional{}()]
  hooked-symbol Lblrat{}(SortB{}, SortN{}, SortB{}) : SortB{} [function{}(), total{}(), hook{}("BYTES.replaceAt"), functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}(K0:SortN{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, LblbigEndianBytes{}())) [functional{}()]
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblgo{}(), Lblc{}(X0:SortN{}))) []
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lblc{}(Lbllen{}(Lblrat{}(Lbli2b{}(\dv{SortN{}}("5"), \dv{SortN{}}("0"), LblbigEndianBytes{}()), \dv{SortN{}}("-1"), Lbli2b{}(\dv{SortN{}}("2"), \dv{SortN{}}("0"), LblbigEndianBytes{}()))))) []
  axiom{} \not{SortS{}}(\and{SortS{}}(Lblgo{}(), Lblc{}(Y0:SortN{}))) [constructor{}()]
  axiom{} \implies{SortS{}}(\and{SortS{}}(Lblc{}(X0:SortN{}), Lblc{}(Y0:SortN{})), Lblc{}(\and{SortN{}}(X0:SortN{}, Y0:SortN{}))) [constructor{}()]
  axiom{R} \exists{R}(Val:SortB{}, \equals{SortB{}, R}(Val:SortB{}, Lbli2b{}(K0:SortN{}, K1:SortN{}, K2:SortE{}))) [functional{}()]
  axiom{R} \exists{R}(Val:SortN{}, \equals{SortN{}, R}(Val:SortN{}, Lbllen{}(K0:SortB{}))) [functional{}()]
  axiom{} \or{SortE{}}(LblbigEndianBytes{}(), \bottom{SortE{}}()) [constructor{}()]
  axiom{} \or{SortS{}}(Lblgo{}(), \exists{SortS{}}(X0:SortN{}, Lblc{}(X0:SortN{})), \bottom{SortS{}}()) [constructor{}()]
endmodule []
"#;

/// c1345 with `rat` declared `total{}()` ([`C1345_TOTAL_TEXT`]): the one value t465 states meets
/// bytes-negative-start's decided `no-value`. By ruling REACH (KCore via a8, 2026-12-05) the
/// default end is no model naming {t465}, recording the row's `no-value`; a strict run stops at
/// the row. Moved: by a8's interim ruling krust withheld the application in both modes under
/// ticket KK-KRUST-L3-NO-VALUE-BESIDE-STATED-ONE-VALUE, recording nothing of the row; before
/// LP7FIX the declaration was read as excluding the no-value reading and the application was
/// left defined, a wrong value.
///
/// Moved (lane KONEVAL-REG step 0, 2026-12-05): replaceAt also has a settled no value, at an
/// invalid end (kk:t177-bytes-valid-index), which the one value t465 states at every argument
/// meets whatever the run reaches: the text has no model by t465 with no reading taken, so both
/// modes answer nomodel {t465} recording nothing, and the run's own no model, resting on the
/// row's `no-value`, is outranked (as KONEVAL-K moved c4247, its written-sentence form).
#[test]
fn lawprobe7_c1345_total_declared_answers_nomodel_by_t465() {
    let (strict, default) = strict_and_default(C1345_TOTAL_TEXT, "C1345-TOTAL", "Lblgo{}()");
    for (mode, record) in [("default", &default), ("strict", &strict)] {
        match &record.answer {
            DirectAnswer::NoModel { entries, cause } => {
                assert_eq!(entries, &BTreeSet::from([T465]), "{mode}: {cause}");
            }
            other => panic!("{mode}: {other:?}"),
        }
        assert!(record.readings.is_empty(), "{mode}: {:?}", record.readings);
    }
}

/// kk:t465-total-with-function.
const T465: &str = "kk:t465-total-with-function";

/// c5340-hooknv-t465-total-get-past-end's text, verbatim (KRS, main 538e7dac44; inline since this
/// branch predates it): `get`, `BYTES.get` declared `function{}()` and `total{}()`, no one-value
/// sentence written, at index 5 of two bytes, where kk:t177-bytes-valid-index (settled) states no
/// value.
const C5340_TEXT: &str = r#"[]
module C5340-HOOKNV-T465-TOTAL-GET-PAST-END
  sort SortS{} []
  hooked-sort SortB{} [hook{}("BYTES.Bytes")]
  hooked-sort SortN{} [hook{}("INT.Int")]
  sort SortE{} []
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{}(SortN{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol LblbigEndianBytes{}() : SortE{} [constructor{}(), symbol'Kywd'{}("bigEndianBytes"), functional{}(), injective{}()]
  hooked-symbol Lbli2b{}(SortN{}, SortN{}, SortE{}) : SortB{} [function{}(), total{}(), hook{}("BYTES.int2bytes"), functional{}()]
  // get is BYTES.get, by its hook, declared here with function{}() and total{}() and no functional{}(); no one-value sentence of get is written
  hooked-symbol Lblget{}(SortB{}, SortN{}) : SortN{} [function{}(), total{}(), hook{}("BYTES.get")]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}(K0:SortN{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, LblbigEndianBytes{}())) [functional{}()]
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblgo{}(), Lblc{}(X0:SortN{}))) []
  // get at index 5 of two bytes, past the end
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lblc{}(Lblget{}(Lbli2b{}(\dv{SortN{}}("2"), \dv{SortN{}}("0"), LblbigEndianBytes{}()), \dv{SortN{}}("5")))) []
  axiom{} \not{SortS{}}(\and{SortS{}}(Lblgo{}(), Lblc{}(Y0:SortN{}))) [constructor{}()]
  axiom{} \implies{SortS{}}(\and{SortS{}}(Lblc{}(X0:SortN{}), Lblc{}(Y0:SortN{})), Lblc{}(\and{SortN{}}(X0:SortN{}, Y0:SortN{}))) [constructor{}()]
  axiom{R} \exists{R}(Val:SortB{}, \equals{SortB{}, R}(Val:SortB{}, Lbli2b{}(K0:SortN{}, K1:SortN{}, K2:SortE{}))) [functional{}()]
  axiom{} \or{SortE{}}(LblbigEndianBytes{}(), \bottom{SortE{}}()) [constructor{}()]
  axiom{} \or{SortS{}}(Lblgo{}(), \exists{SortS{}}(X0:SortN{}, Lblc{}(X0:SortN{})), \bottom{SortS{}}()) [constructor{}()]
endmodule []
"#;

/// c5341-hooknv-t465-total-functional-get-past-end's text, verbatim (KRS, main 538e7dac44;
/// inline): c5340's with `get` also declared `functional{}()`.
const C5341_TEXT: &str = r#"[]
module C5341-HOOKNV-T465-TOTAL-FUNCTIONAL-GET-PAST-END
  sort SortS{} []
  hooked-sort SortB{} [hook{}("BYTES.Bytes")]
  hooked-sort SortN{} [hook{}("INT.Int")]
  sort SortE{} []
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{}(SortN{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol LblbigEndianBytes{}() : SortE{} [constructor{}(), symbol'Kywd'{}("bigEndianBytes"), functional{}(), injective{}()]
  hooked-symbol Lbli2b{}(SortN{}, SortN{}, SortE{}) : SortB{} [function{}(), total{}(), hook{}("BYTES.int2bytes"), functional{}()]
  // get is BYTES.get, by its hook, declared here with function{}(), total{}() and functional{}(); no one-value sentence of get is written
  hooked-symbol Lblget{}(SortB{}, SortN{}) : SortN{} [function{}(), total{}(), hook{}("BYTES.get"), functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}(K0:SortN{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, LblbigEndianBytes{}())) [functional{}()]
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblgo{}(), Lblc{}(X0:SortN{}))) []
  // get at index 5 of two bytes, past the end
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lblc{}(Lblget{}(Lbli2b{}(\dv{SortN{}}("2"), \dv{SortN{}}("0"), LblbigEndianBytes{}()), \dv{SortN{}}("5")))) []
  axiom{} \not{SortS{}}(\and{SortS{}}(Lblgo{}(), Lblc{}(Y0:SortN{}))) [constructor{}()]
  axiom{} \implies{SortS{}}(\and{SortS{}}(Lblc{}(X0:SortN{}), Lblc{}(Y0:SortN{})), Lblc{}(\and{SortN{}}(X0:SortN{}, Y0:SortN{}))) [constructor{}()]
  axiom{R} \exists{R}(Val:SortB{}, \equals{SortB{}, R}(Val:SortB{}, Lbli2b{}(K0:SortN{}, K1:SortN{}, K2:SortE{}))) [functional{}()]
  axiom{} \or{SortE{}}(LblbigEndianBytes{}(), \bottom{SortE{}}()) [constructor{}()]
  axiom{} \or{SortS{}}(Lblgo{}(), \exists{SortS{}}(X0:SortN{}, Lblc{}(X0:SortN{})), \bottom{SortS{}}()) [constructor{}()]
endmodule []
"#;

/// HOOKNV (KCore's ruling by role, via a8, 2026-12-05): a hook's settled no value at a symbol
/// declared `function{}()` beside `total{}()` is no model named by {t465} alone, whether or not
/// the declaration also carries `functional{}()`, which is then neither named nor recorded (the
/// no model holds under both of t397's readings), and the strict end is the same no model. The
/// contrast is c1346 (`functional{}()` alone, no `total{}()`), named {t836} recording t397
/// ([`lawprobe7_c1346_a_functional_hooks_settled_no_value_answers_nomodel_by_default`]).
#[test]
fn hooknv_c5340_c5341_a_total_hooks_settled_no_value_is_named_by_t465_alone() {
    for (text, module) in [
        (C5340_TEXT, "C5340-HOOKNV-T465-TOTAL-GET-PAST-END"),
        (
            C5341_TEXT,
            "C5341-HOOKNV-T465-TOTAL-FUNCTIONAL-GET-PAST-END",
        ),
    ] {
        let (strict, default) = strict_and_default(text, module, "Lblgo{}()");
        for (mode, record) in [("default", &default), ("strict", &strict)] {
            match &record.answer {
                DirectAnswer::NoModel { entries, cause } => {
                    assert_eq!(entries, &BTreeSet::from([T465]), "{module} {mode}: {cause}");
                }
                other => panic!("{module} {mode}: {other:?}"),
            }
            assert!(
                !record
                    .readings
                    .iter()
                    .any(|reading| reading.starts_with(FUNCTIONAL_MEANING_ENTRY)),
                "{module} {mode}: {:?}",
                record.readings
            );
        }
    }
}

/// REACH (KCore via a8, 2026-12-05): where a registry row's decided reading gives a hook
/// application no value and the text states it one value, the default end is no model, naming
/// kk:t836-written-facts-no-denotation (here, a written one-value sentence of the hooked symbol
/// at every argument; beside kk:t465-total-with-function at c4111, whose `chr` is declared
/// `total{}()` too) and recording the row's reading; the strict end is open on the row's
/// entry. Each control below: its row's recorded reading, and the parameter a strict run stops
/// at. Moved: c4111, c4216, c4217 and c4247 answered a ticket on this route, the application
/// withheld under KK-KRUST-L3-NO-VALUE-BESIDE-STATED-ONE-VALUE (a8's interim ruling, which REACH
/// replaces); c4245 and c4256 answered the unnamed value `c(dec(..))`, a wrong value, since
/// `decodeBytes` read no row at all (its `\bottom` was the scoped `outside-domain` one, which a
/// declared one value left unevaluated). Each `end.toml`'s `[default_end]` still states the
/// unnamed value (CHRTOTAL2's yield, which REACH reverses): stale, for KRS.
///
/// Moved (lane KONEVAL, KCore via a8, 2026-12-05; KRS's catalogue at 9ad61bbb92): where the
/// hook also has a settled no-value row at some argument, the written sentence at every argument
/// meets it whatever the run reaches, so the text has no model in both modes, recording nothing
/// ([`SETTLED_CONTROLS`]). Only c4216 keeps REACH's end: INT.pow's one no value is t202's open
/// point.
const REACH_CONTROLS: &[(&str, &str, &str)] = &[(
    "c4216-h2none-t202-pow-negative-written-one-value",
    "kk:t202-int-pow-negative#no-value",
    "int-pow-negative",
)];

/// The controls of REACH whose hook has a settled no-value row at some argument, beside the
/// entries of the no model: INT.powmod's zero modulus (kk:t203-int-powmod), decodeBytes' unlisted
/// encoding name (kk:t540-bytes-encoding-unlisted-name), replaceAt's invalid end
/// (kk:t177-bytes-valid-index), and STRING.chr off the code points (kk:t174-chr-off-range), whose
/// `chr` at c4111 is declared `total{}()` beside `function{}()` too, so that both reading-free
/// routes are named (KCore's naming ruling Q-K2). c4111 is not among KRS's listed moves; it is
/// the same shape by meaning.
const SETTLED_CONTROLS: &[(&str, &[&str])] = &[
    (
        "c4111-chrrec-t802-chr-surrogate-written-one-value",
        &[T465, T836],
    ),
    (
        "c4217-h2none-t208-powmod-negative-written-one-value",
        &[T836],
    ),
    (
        "c4245-h2none4-t541-decode-ill-formed-written-one-value",
        &[T836],
    ),
    (
        "c4247-h2none5-t447-replaceat-negative-start-written-one-value",
        &[T836],
    ),
    (
        "c4256-h2none5-t542-decode-partial-written-one-value",
        &[T836],
    ),
];

/// [`REACH_CONTROLS`] and [`SETTLED_CONTROLS`] on the direct route, in both modes.
#[test]
fn reach_a_decided_no_value_beside_a_written_one_value_answers_nomodel() {
    for (control, row, parameter) in REACH_CONTROLS {
        let default = control_record(control, ReadingModeArg::Default);
        match &default.answer {
            DirectAnswer::NoModel { entries, cause } => {
                assert_eq!(entries, &BTreeSet::from([T836]), "{control}: {cause}");
            }
            other => panic!("{control} default: {other:?}"),
        }
        assert!(
            default.readings.iter().any(|reading| reading == row),
            "{control} default: {:?}",
            default.readings
        );
        let strict = control_record(control, ReadingModeArg::Strict);
        assert_strict_stops_at_one(&strict, parameter, control);
    }
    for (control, expected) in SETTLED_CONTROLS {
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let record = control_record(control, mode);
            match &record.answer {
                DirectAnswer::NoModel { entries, cause } => assert_eq!(
                    entries,
                    &expected.iter().copied().collect::<BTreeSet<_>>(),
                    "{control} {mode:?}: {cause}"
                ),
                other => panic!("{control} {mode:?}: {other:?}"),
            }
            assert!(
                record.readings.is_empty(),
                "{control} {mode:?}: {:?}",
                record.readings
            );
        }
    }
}

/// A strict record that stops at the one parameter `parameter`, recording nothing.
#[track_caller]
fn assert_strict_stops_at_one(record: &DirectRecord, parameter: &str, context: &str) {
    match &record.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::STRICT_STOP, "{context} strict: {cause}");
            assert!(
                cause.contains(&format!("strict stop at the parameter {parameter})")),
                "{context} strict: {cause}"
            );
        }
        other => panic!("{context} strict: {other:?}"),
    }
    assert!(
        record.readings.is_empty(),
        "{context} strict: {:?}",
        record.readings
    );
}

/// REACH's scope guard: a value resting on a decided SOME-value row is kept. c1265's
/// `String2Token("abc")` at a sort hooked `INT.Int` is, under kk:t529-string2token-hooked-sort's
/// decided `unnamed-element`, one element no sentence names, so the final `c(s2n("abc"))` stands
/// in default mode, recording the row, as `end.toml` states.
#[test]
fn reach_keeps_the_unnamed_value_of_a_decided_some_value_row() {
    let control = "c1265-str2tok-t529-off-literal-unstated";
    let default = control_record(control, ReadingModeArg::Default);
    match &default.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(
                printed(finals),
                control_default_mode_finals(control),
                "{control}"
            );
        }
        other => panic!("{control} default: {other:?}"),
    }
    assert!(
        default
            .readings
            .iter()
            .any(|reading| reading == "kk:t529-string2token-hooked-sort#unnamed-element"),
        "{control}: {:?}",
        default.readings
    );
}

/// c1346-t836c-t397-functional-get-past-end's text, verbatim (KRS, main).
const C1346_TEXT: &str = r#"[]
module C1346-T836C-T397-FUNCTIONAL-GET-PAST-END
  sort SortS{} []
  hooked-sort SortB{} [hook{}("BYTES.Bytes")]
  hooked-sort SortN{} [hook{}("INT.Int")]
  sort SortE{} []
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{}(SortN{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol LblbigEndianBytes{}() : SortE{} [constructor{}(), symbol'Kywd'{}("bigEndianBytes"), functional{}(), injective{}()]
  hooked-symbol Lbli2b{}(SortN{}, SortN{}, SortE{}) : SortB{} [function{}(), total{}(), hook{}("BYTES.int2bytes"), functional{}()]
  // get is BYTES.get, by its hook, declared here with functional{}() and no total{}(); no one-value sentence of get is written
  hooked-symbol Lblget{}(SortB{}, SortN{}) : SortN{} [function{}(), hook{}("BYTES.get"), functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblgo{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}(K0:SortN{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortE{}, \equals{SortE{}, R} (Val:SortE{}, LblbigEndianBytes{}())) [functional{}()]
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblgo{}(), Lblc{}(X0:SortN{}))) []
  // get at index 5 of two bytes, past the end
  axiom{} \rewrites{SortS{}} (Lblgo{}(), Lblc{}(Lblget{}(Lbli2b{}(\dv{SortN{}}("2"), \dv{SortN{}}("0"), LblbigEndianBytes{}()), \dv{SortN{}}("5")))) []
  axiom{} \not{SortS{}}(\and{SortS{}}(Lblgo{}(), Lblc{}(Y0:SortN{}))) [constructor{}()]
  axiom{} \implies{SortS{}}(\and{SortS{}}(Lblc{}(X0:SortN{}), Lblc{}(Y0:SortN{})), Lblc{}(\and{SortN{}}(X0:SortN{}, Y0:SortN{}))) [constructor{}()]
  axiom{R} \exists{R}(Val:SortB{}, \equals{SortB{}, R}(Val:SortB{}, Lbli2b{}(K0:SortN{}, K1:SortN{}, K2:SortE{}))) [functional{}()]
  axiom{} \or{SortE{}}(LblbigEndianBytes{}(), \bottom{SortE{}}()) [constructor{}()]
  axiom{} \or{SortS{}}(Lblgo{}(), \exists{SortS{}}(X0:SortN{}, Lblc{}(X0:SortN{})), \bottom{SortS{}}()) [constructor{}()]
endmodule []
"#;
const C1346_MODULE: &str = "C1346-T836C-T397-FUNCTIONAL-GET-PAST-END";

/// The answer of a text the load refuses at a theory sentence it neither runs nor reads as a
/// constraint (ticket krust-theory-sentence-unread): no value, sound whatever the end.
fn assert_unread_sentence_refused(answer: &DirectAnswer, context: &str) {
    match answer {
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

/// The TIEPROBE probe A shape (native/controls/c5270-tieprobe-and-axiom-via-eq-nomodel) in a
/// form the load takes but for `meet`: `d` a function whose one equation, in kompile's form, is
/// `d() = g2()`, beside g1, g2 written apart where `apart`, and the sentence `meet` that makes
/// g1()'s and d()'s sets meet with no top-level `\equals` (empty: none). `extra` is one more
/// sentence.
fn tieprobe_meet_text(apart: bool, meet: &str, extra: &str) -> String {
    let apart = if apart {
        r"axiom{} \not{SortS{}} (\and{SortS{}} (Lblg1{}(), Lblg2{}())) []"
    } else {
        ""
    };
    format!(
        r"[]
module M
  sort SortS{{}} []
  sort SortP{{}} []
  symbol Lblg1{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblg2{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbld{{}}() : SortS{{}} [function{{}}(), functional{{}}()]
  symbol Lblh{{}}() : SortS{{}} [function{{}}(), functional{{}}()]
  symbol Lblcheck{{}}(SortS{{}}) : SortP{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblfound{{}}() : SortP{{}} [constructor{{}}(), functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblg1{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblg2{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lbld{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblh{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblcheck{{}}(K0:SortS{{}}))) [functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblfound{{}}())) [functional{{}}()]
  {apart}
  axiom{{}} \not{{SortP{{}}}} (\and{{SortP{{}}}} (Lblcheck{{}}(X0:SortS{{}}), Lblfound{{}}())) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \top{{R}} ()), \equals{{SortS{{}}, R}} (Lbld{{}}(), \and{{SortS{{}}}} (Lblg2{{}}(), \top{{SortS{{}}}} ()))) []
  {meet}
  {extra}
  axiom{{}} \rewrites{{SortP{{}}}} (Lblcheck{{}}(Lblg1{{}}()), Lblfound{{}}()) []
endmodule []
"
    )
}

/// The meet sentences of TIEPROBE probe A (native/controls/c5270 to c5275), each making g1()'s
/// and d()'s sets meet with no `\equals` at the top.
const TIEPROBE_MEETS: [&str; 6] = [
    r"axiom{} \and{SortS{}} (Lblg1{}(), Lbld{}()) []",
    r"axiom{R} \ceil{SortS{}, R} (\and{SortS{}} (Lblg1{}(), Lbld{}())) []",
    r"axiom{R} \in{SortS{}, R} (Lblg1{}(), Lbld{}()) []",
    r"axiom{R} \floor{SortS{}, R} (\and{SortS{}} (Lblg1{}(), Lbld{}())) []",
    r"axiom{R} \implies{R} (\top{R} (), \in{SortS{}, R} (Lblg1{}(), Lbld{}())) []",
    r"axiom{R} \implies{R} (\top{R} (), \ceil{SortS{}, R} (\and{SortS{}} (Lblg1{}(), Lbld{}()))) []",
];

/// KRS's KRSPROBE controls, where kore.k answered a wrong value (LINVLEFT c5230-c5232, ends
/// nomodel{kk:t407-overload-uncovered} by default; TIEPROBE c5270-c5276, ends
/// nomodel{kk:t836-written-facts-no-denotation}): krust gives no value at any of them in either
/// mode. Each text writes a sentence the load neither runs nor reads as a constraint (a bare
/// `\equals`: c5230/c5231's `f(X0) = K`, c5232's `X:T = Y:T`, c5270-c5275's `d() = g2()`, c5276's
/// `k() = g(k())`), and the load refuses it before any run. So does FCTICKET's
/// c5290-fcticket-unread-apart-pigeonhole-nomodel (end nomodel{kk:t842-carrier-bound-nomodel},
/// kore.k answered {a}): its `u() = b()` and `\or(\not(u()), \not(v()))` are unread, so no pair
/// left undecided by an unread sentence reaches a run's recorder. With `d() = g2()` in kompile's
/// equation form, so that the load reaches the meet sentence itself, each of TIEPROBE's six meet
/// forms is refused in its turn, with g1 and g2 written apart and without (the default-apart
/// variant): the load reads no meet, and so the tie class never meets one.
#[test]
fn krsprobe_controls_and_tieprobe_meets_give_no_value() {
    for control in [
        "c5230-linvleft-function-free-value-and-top-nomodel",
        "c5231-linvleft-function-free-value-bare-nomodel",
        "c5232-linvleft-unreached-sort-variables-one-way-nomodel",
        "c5270-tieprobe-and-axiom-via-eq-nomodel",
        "c5271-tieprobe-ceil-and-via-eq-nomodel",
        "c5272-tieprobe-in-via-eq-nomodel",
        "c5273-tieprobe-floor-and-via-eq-nomodel",
        "c5274-tieprobe-implies-in-via-eq-nomodel",
        "c5275-tieprobe-implies-ceil-via-eq-nomodel",
        "c5276-tieprobe-klop-nonlinear-tie-rewrite-nomodel",
        "c5290-fcticket-unread-apart-pigeonhole-nomodel",
    ] {
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let record = control_record(control, mode);
            assert_unread_sentence_refused(&record.answer, &format!("{control} {mode:?}"));
        }
    }
    for meet in TIEPROBE_MEETS {
        for apart in [true, false] {
            let text = tieprobe_meet_text(apart, meet, "");
            for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
                let record =
                    direct_record(&text, "M", "Lblcheck{}(Lblg2{}())", BUDGET, mode).unwrap();
                assert_unread_sentence_refused(
                    &record.answer,
                    &format!("{meet} apart={apart} {mode:?}"),
                );
            }
        }
    }
}

/// KRS's c5322 (PROBEC-2's WRONG VALUE, fixed by lane WTONTO-K): a plain sort S with
/// constructors `a` and `d`, each with a written one-value sentence, and the written no-junk
/// `\or{S}(a, \bottom{S}())`, which omits `d`. kk:t396-ctor-attribute-alone parts `a` and `d`
/// under every reading where no sentence equates their terms, so `d`'s element must be `a`'s and
/// cannot be: end.toml's end is nomodel{kk:t396-ctor-attribute-alone,
/// kk:t836-written-facts-no-denotation} in both modes. krust answered the start's final `{a}`;
/// it now refuses in both modes at the no-junk count (a8's ruling of 2026-12-05: refuse first,
/// deciding the no model with t396 is the later precision step), naming the form
/// `nojunk-unlisted-constructor` and recording no reading. Named as PROBEC-2's pin on
/// krust-probec, so the merge keeps one.
#[test]
fn c5322_unlisted_constructor_apart_by_t396_is_a_wrong_value() {
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = control_record("c5322-probec2-wtonto-ctor-omitted-apart-nomodel", mode);
        match &record.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, tickets::NOJUNK_COUNT, "{mode:?}: {cause}");
                assert!(
                    cause.contains("(nojunk-unlisted-constructor)"),
                    "{mode:?}: {cause}"
                );
            }
            other => panic!("{mode:?}: {other:?}"),
        }
        assert!(
            record.readings.is_empty(),
            "{mode:?}: {:?}",
            record.readings
        );
    }
}

/// KRS's WTONTO2 controls c5372-c5376 (kdwtonto2 79dd3c058e): a written no-junk `\or` beside an
/// unlisted constructor D, whose end.toml's end is nomodel{kk:t396-ctor-attribute-alone,
/// kk:t836-written-facts-no-denotation} in both modes (D with an argument, a listed generator with
/// an argument under `\exists`, D's element only from t396 (5), D's one-way fact merged, and two
/// unlisted constructors beside a generator without `constructor{}()`). krust does not decide the
/// no model, which rests on t396's apartness: each refuses in both modes at the no-junk count,
/// never `done({a})` or another value. c5376 is a8's NJMIXED ruling (1)'s case: before NJMIXED its
/// generator `a`, carrying no `constructor{}()`, left the measured broad form and the run's finals.
#[test]
fn wtonto2_unlisted_constructor_controls_refuse() {
    for control in [
        "c5372-wtonto2-ctor-args-omitted-apart-nomodel",
        "c5373-wtonto2-gen-args-ctor-omitted-apart-nomodel",
        "c5374-wtonto2-ctor-omitted-unvalued-apart-nomodel",
        "c5375-wtonto2-ctor-args-oneway-merged-nomodel",
        "c5376-wtonto2-two-ctors-omitted-one-gen-nomodel",
    ] {
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let record = control_record(control, mode);
            match &record.answer {
                DirectAnswer::Unsupported { ticket, cause } => {
                    assert_eq!(
                        *ticket,
                        tickets::NOJUNK_COUNT,
                        "{control} {mode:?}: {cause}"
                    );
                    assert!(
                        cause.contains("(nojunk-unlisted-constructor)"),
                        "{control} {mode:?}: {cause}"
                    );
                }
                other => panic!("{control} {mode:?}: {other:?}"),
            }
        }
    }
}

/// c5322's contrasts, which answer as before WTONTO-K: beside the same no-junk sentence of `a`,
/// `d` is a function whose equation gives it `a`'s value (no sentence leaves the text without a
/// model: `d`'s value is the generator's), or a symbol with neither `constructor{}()` nor
/// `function{}()`, of which kk:t396-ctor-attribute-alone states nothing ((6)), so its element may
/// be `a`'s under every reading (the broad no-junk form, measured, NMREFUSE (3)).
#[test]
fn c5322_contrasts_unlisted_function_and_plain_symbol_answer() {
    let text = |declaration: &str, sentence: &str| {
        format!(
            r"[]
module M
  sort SortS{{}} []
  symbol Lbla{{}}() : SortS{{}} [constructor{{}}()]
  symbol Lbld{{}}() : SortS{{}} [{declaration}]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lbla{{}}())) []
  {sentence}
  axiom{{}} \or{{SortS{{}}}} (Lbla{{}}(), \bottom{{SortS{{}}}}()) [constructor{{}}()]
endmodule []
"
        )
    };
    let function = text(
        r"function{}()",
        r"axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortS{}, R} (Lbld{}(), \and{SortS{}} (Lbla{}(), \top{SortS{}} ()))) []",
    );
    let plain = text(
        "",
        r"axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbld{}())) []",
    );
    for (name, text, start) in [
        ("function", &function, "Lbld{}()"),
        ("plain", &plain, "Lbla{}()"),
    ] {
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            let record = direct_record(text, "M", start, BUDGET, mode).unwrap();
            match &record.answer {
                DirectAnswer::Finals(finals) => {
                    assert_eq!(printed(finals), ["Lbla{}()"], "{name} {mode:?}")
                }
                other => panic!("{name} {mode:?}: {other:?}"),
            }
        }
    }
}

/// KRSPROBE: Klop's shape, native/controls/c5276-tieprobe-klop-nonlinear-tie-rewrite-nomodel,
/// with `k() = g(k())` written as kompile's equation of the function k. The end is
/// nomodel{kk:t836-written-facts-no-denotation} (c5276's end.toml: at k's element u both of f's
/// equations apply at (u, u), so a's set is b's, which the written apartness denies). krust
/// answered the start's finals check(b()) in either mode, a wrong value: `tied_generators` leaves
/// g free (its one occurrence is the right side of k's equation, whose other side is a
/// function's term), so no `EquationArgumentEquated` sentence was found. Now f's first equation,
/// whose argument patterns repeat `VarX` (not left-linear), beside its sibling of one number that
/// no free constructor's head separates from it, is refused in both modes
/// (`equation-non-left-linear`, KLOPREF, k-rust-a8's ruling of 2026-12-05): whether the two meet
/// turns on the unifier `X = g(X)`, which krust does not solve.
#[test]
fn krsprobe_klop_in_equation_form_gives_no_value() {
    let klop = r"[]
module M
  sort SortS{} []
  sort SortP{} []
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblb{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblk{}() : SortS{} [function{}()]
  symbol Lblg{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol Lblf{}(SortS{}, SortS{}) : SortS{} [function{}(), functional{}()]
  symbol Lblcheck{}(SortS{}) : SortP{} [constructor{}(), functional{}()]
  symbol Lblfound{}() : SortP{} [constructor{}(), functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbla{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblb{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblk{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblg{}(K0:SortS{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblf{}(K0:SortS{}, K1:SortS{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblcheck{}(K0:SortS{}))) [functional{}()]
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblfound{}())) [functional{}()]
  axiom{} \not{SortS{}} (\and{SortS{}} (Lbla{}(), Lblb{}())) []
  axiom{} \not{SortP{}} (\and{SortP{}} (Lblcheck{}(X0:SortS{}), Lblfound{}())) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, VarX:SortS{}), \and{R} (\in{SortS{}, R} (X1:SortS{}, VarX:SortS{}), \top{R} ()))), \equals{SortS{}, R} (Lblf{}(X0:SortS{}, X1:SortS{}), \and{SortS{}} (Lbla{}(), \top{SortS{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, VarX:SortS{}), \and{R} (\in{SortS{}, R} (X1:SortS{}, Lblg{}(VarX:SortS{})), \top{R} ()))), \equals{SortS{}, R} (Lblf{}(X0:SortS{}, X1:SortS{}), \and{SortS{}} (Lblb{}(), \top{SortS{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortS{}, R} (Lblk{}(), \and{SortS{}} (Lblg{}(Lblk{}()), \top{SortS{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblcheck{}(Lbla{}()), Lblfound{}()) []
endmodule []
";
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let record = direct_record(klop, "M", "Lblcheck{}(Lblb{}())", BUDGET, mode).unwrap();
        match &record.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(
                    *ticket,
                    tickets::EQ_NON_LEFT_LINEAR,
                    "Klop {mode:?}: {cause}"
                );
                assert!(
                    cause.contains("(equation-non-left-linear)"),
                    "Klop {mode:?}: {cause}"
                );
            }
            other => panic!("Klop {mode:?}: {other:?}"),
        }
    }
}

/// A text with two constructors `g1` and `g2`, the function `d` with the equation `d() = g2()`,
/// and the total function `h` with the equation `h() = g2()` whose `ensures` is
/// `\equals(g1(), d())`, all in kompile's equation form. `APART` is where a written sentence may
/// state `g1` and `g2` apart. `h()` has a value (`total{}()`, its one-value sentence), so the
/// equation states `g1() = d() = g2()`; the text has a model only where `g1` and `g2` may be one
/// element. The constructor `s : S -> S`, which no sentence applies, keeps `S` infinite under
/// kk:t396-ctor-attribute-alone's default no junk (no no-junk sentence is written): without it
/// the default confines `S` to the elements of `g1` and `g2`, and `h`, no generator, which the
/// start applies, refuses first in both modes (AUDIT396-5), which is incidental to these pins.
const ENSURES_AGAINST_CONSTRUCTORS: &str = r"[]
module M
  sort SortS{} []
  symbol Lblg1{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblg2{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lbls{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol Lbld{}() : SortS{} [function{}(), functional{}()]
  symbol Lblh{}() : SortS{} [function{}(), functional{}(), total{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblg1{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblg2{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbld{}())) [functional{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblh{}())) [functional{}()]
APART
  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortS{}, R} (Lbld{}(), \and{SortS{}} (Lblg2{}(), \top{SortS{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortS{}, R} (Lblh{}(), \and{SortS{}} (Lblg2{}(), \equals{SortS{}, SortS{}} (Lblg1{}(), Lbld{}())))) []
endmodule []
";

/// [`ENSURES_AGAINST_CONSTRUCTORS`] with no apartness written: the no model needs `g1` and `g2`
/// apart, which only `constructor{}()` states here, and the `ensures` itself equates `g1()` with
/// `d()`'s value. Under kk:t396-ctor-attribute-alone's `stated-laws-only` the sentences hold and
/// a one-element model satisfies them; under the default `constructors-unless-equated` (`g1` and
/// `g2` head no equation's left side) they are apart and the text has no model. So a default run
/// from `h()` answers nomodel of kk:t190-eq-ens-total and kk:t836-written-facts-no-denotation
/// recording that default, and a strict run stops at `constructor-attribute-meaning`
/// (`definition::ensures_side_heads`): the theory's no model, answered before the search
/// (`whole_text::existence_no_model_resting`). The contrast differs only in the cause: with
/// `\not(\and(g1(), g2()))` written, the apartness is the text's own, no reading, and both modes
/// answer the same nomodel recording nothing. That nomodel is the run's contradicted claim of
/// `h`'s one value, which `total{}()` beside `function{}()` and the written one-value sentence
/// both state, so it names kk:t465-total-with-function too (moved: {t190, t836}; cause: KCore's
/// naming ruling, adopted by a8 2026-12-05, Q-K2, the two reading-free routes named together).
#[test]
fn an_ensures_refuted_by_a_clash_only_the_attribute_states_rests_on_its_reading() {
    const T396: &str = "kk:t396-ctor-attribute-alone#constructors-unless-equated";
    let no_model = |record: &DirectRecord, context: &str, expected: &[&str]| match &record.answer {
        DirectAnswer::NoModel { entries, cause } => assert_eq!(
            entries,
            &expected.iter().copied().collect::<BTreeSet<_>>(),
            "{context}: {cause}"
        ),
        other => panic!("{context}: {other:?}"),
    };
    let unwritten = ENSURES_AGAINST_CONSTRUCTORS.replace("APART\n", "");
    let (strict, default) = strict_and_default(&unwritten, "M", "Lblh{}()");
    no_model(&default, "unwritten, default", &THEORY_ENTRIES);
    assert_eq!(default.readings, [T396]);
    match &strict.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::STRICT_STOP, "{cause}");
            assert!(
                cause.contains("stops at the open point constructor-attribute-meaning"),
                "{cause}"
            );
        }
        other => panic!("unwritten, strict: {other:?}"),
    }
    assert!(strict.readings.is_empty(), "{:?}", strict.readings);
    let written = ENSURES_AGAINST_CONSTRUCTORS.replace(
        "APART\n",
        "  axiom{} \\not{SortS{}} (\\and{SortS{}} (Lblg1{}(), Lblg2{}())) []\n",
    );
    let (strict, default) = strict_and_default(&written, "M", "Lblh{}()");
    for (record, mode) in [(&strict, "strict"), (&default, "default")] {
        no_model(record, &format!("written, {mode}"), &RUN_ENTRIES);
        assert!(record.readings.is_empty(), "{mode}: {:?}", record.readings);
    }
}

/// The entries of [`ENSURES_AGAINST_CONSTRUCTORS`]'s no model answered before the search, the
/// existence sentence decided false (`whole_text::existence_no_model_resting`).
const THEORY_ENTRIES: [&str; 2] = [
    "kk:t190-eq-ens-total",
    "kk:t836-written-facts-no-denotation",
];

/// The entries of [`ENSURES_AGAINST_CONSTRUCTORS`]'s no model a run answers, its contradicted
/// claim of `h`'s one value, which `total{}()` and the written sentence both state.
const RUN_ENTRIES: [&str; 3] = [
    "kk:t190-eq-ens-total",
    "kk:t465-total-with-function",
    "kk:t836-written-facts-no-denotation",
];

/// [`ENSURES_AGAINST_CONSTRUCTORS`] with no apartness written, from the start `g1()`, which
/// evaluates no `h()`: the no model is the theory's, not the run's, so it holds from every start.
/// Each run reads the existence check in its own mode before the search
/// (`whole_text::existence_no_model_resting`, `direct_answer::theory_no_model`): a default run
/// answers nomodel recording `constructors-unless-equated`, a strict run stops at
/// `constructor-attribute-meaning`, as from `h()`. Before, the check withheld the reading and both
/// modes answered the finals `g1()`: in default a wrong value, in strict a silent pick. With the
/// apartness written both modes answer the no model recording nothing.
#[test]
fn ensures_against_constructors_from_another_start_takes_the_reading() {
    let unwritten = ENSURES_AGAINST_CONSTRUCTORS.replace("APART\n", "");
    let (strict, default) = strict_and_default(&unwritten, "M", "Lblg1{}()");
    match &default.answer {
        DirectAnswer::NoModel { entries, .. } => assert_eq!(
            entries,
            &BTreeSet::from([
                "kk:t190-eq-ens-total",
                "kk:t836-written-facts-no-denotation"
            ])
        ),
        other => panic!("default: {other:?}"),
    }
    assert_eq!(
        default.readings,
        ["kk:t396-ctor-attribute-alone#constructors-unless-equated"]
    );
    match &strict.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::STRICT_STOP, "{cause}");
            assert!(
                cause.contains("stops at the open point constructor-attribute-meaning"),
                "{cause}"
            );
        }
        other => panic!("strict: {other:?}"),
    }
    assert!(strict.readings.is_empty(), "{:?}", strict.readings);
    let written = ENSURES_AGAINST_CONSTRUCTORS.replace(
        "APART\n",
        "  axiom{} \\not{SortS{}} (\\and{SortS{}} (Lblg1{}(), Lblg2{}())) []\n",
    );
    let (strict, default) = strict_and_default(&written, "M", "Lblg1{}()");
    for (record, mode) in [(&strict, "strict"), (&default, "default")] {
        assert!(
            matches!(record.answer, DirectAnswer::NoModel { .. }),
            "written, {mode}: {:?}",
            record.answer
        );
        assert!(record.readings.is_empty(), "{mode}: {:?}", record.readings);
    }
}

/// ENSURESNC-3: [`ENSURES_AGAINST_CONSTRUCTORS`]'s text with the `ensures` spelled
/// `\equals(d1(), d())`, `d1() = g1()`: the same meaning, but no constructor heads a side, so
/// `definition::ensures_side_heads` marks nothing. The refutation itself reads the clash of `g1`
/// and `g2` it rests on as a pair the `ensures` speaks of (`term::head::EnsuresEquality`, the
/// sides compared after their simplification): a default run answers nomodel of
/// kk:t190-eq-ens-total and kk:t836-written-facts-no-denotation recording
/// `constructors-unless-equated`, a strict run stops at `constructor-attribute-meaning`. Before,
/// both answered that nomodel recording nothing: in strict mode a silent pick of t396's point.
/// With `\not(\and(g1(), g2()))` written the apartness is the text's own, and both modes answer
/// the same nomodel recording nothing, the run's, naming kk:t465-total-with-function too
/// ([`RUN_ENTRIES`]; moved: {t190, t836}; cause: KCore's naming ruling, a8 2026-12-05, Q-K2).
#[test]
fn ensures_against_constructors_through_functions_takes_the_reading() {
    const T396: &str = "kk:t396-ctor-attribute-alone#constructors-unless-equated";
    let no_model = |record: &DirectRecord, context: &str, expected: &[&str]| match &record.answer {
        DirectAnswer::NoModel { entries, cause } => assert_eq!(
            entries,
            &expected.iter().copied().collect::<BTreeSet<_>>(),
            "{context}: {cause}"
        ),
        other => panic!("{context}: {other:?}"),
    };
    let through_d1 = |apart: &str| {
        ENSURES_AGAINST_CONSTRUCTORS
            .replace(
                "APART\n",
                &format!(
                    "{apart}  symbol Lbld1{{}}() : SortS{{}} [function{{}}(), functional{{}}()]\n  \
                     axiom{{R}} \\exists{{R}} (Val:SortS{{}}, \\equals{{SortS{{}}, R}} (Val:SortS{{}}, Lbld1{{}}())) [functional{{}}()]\n  \
                     axiom{{R}} \\implies{{R}} (\\and{{R}} (\\top{{R}} (), \\top{{R}} ()), \\equals{{SortS{{}}, R}} (Lbld1{{}}(), \\and{{SortS{{}}}} (Lblg1{{}}(), \\top{{SortS{{}}}} ()))) []\n"
                ),
            )
            .replace(
                "(Lblg1{}(), Lbld{}())))) []",
                "(Lbld1{}(), Lbld{}())))) []",
            )
    };
    let (strict, default) = strict_and_default(&through_d1(""), "M", "Lblh{}()");
    no_model(&default, "unwritten, default", &THEORY_ENTRIES);
    assert_eq!(default.readings, [T396]);
    match &strict.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::STRICT_STOP, "{cause}");
            assert!(
                cause.contains("stops at the open point constructor-attribute-meaning"),
                "{cause}"
            );
        }
        other => panic!("unwritten, strict: {other:?}"),
    }
    assert!(strict.readings.is_empty(), "{:?}", strict.readings);
    let written =
        through_d1("  axiom{} \\not{SortS{}} (\\and{SortS{}} (Lblg1{}(), Lblg2{}())) []\n");
    let (strict, default) = strict_and_default(&written, "M", "Lblh{}()");
    for (record, mode) in [(&strict, "strict"), (&default, "default")] {
        no_model(record, &format!("written, {mode}"), &RUN_ENTRIES);
        assert!(record.readings.is_empty(), "{mode}: {:?}", record.readings);
    }
}

/// KDIFF28's controls: those where kore.k's end was `nomodel` and krust answered a value at
/// base11 (e5's KDIFF-a9f8eb9fb8: the kind-difference group, c380's reading-difference group,
/// c180 and c5103).
const KDIFF28_CONTROLS: &[&str] = &[
    "c1616-kdt493ctl-t330-plusexp-overload",
    "c171-nomodel-t396-unit-near-miss",
    "c173-nomodel-unit-c-unvalued",
    "c1810-kdoverload-t330-capgas-overload",
    "c1811-kdoverload-t330-capn-not-redefined",
    "c1812-kdoverload-t330-capgas-uncovered",
    "c2198-finfollow-no-base-plain-sort",
    "c2251-finfollow-apart-cycle-bool",
    "c4180-nomodelset2-t836-tie-nonexec-axiom",
    "c4257-h2none6-t36-map-concat-shared-written-one-value",
    "c4462-singlesb3-t465-hook-no-value-unapplied",
    "c4464-singlesb2-t836-c-functional-attribute",
    "c4465-singlesb2-t210-owise-empty-tie",
    "c4511-t330fix-plusexp-injective-nomodel",
    "c4543-wholeinj-plusexp-injective-unreached-nomodel",
    "c4831-whole836-owise-unapplied-nomodel",
    "c4850-fnmeet-ctor-values-unapplied-nomodel",
    "c4882-njnest-cycle-no-joint-base",
    "c4895-t332ovl-zero-factor-unapplied-nomodel",
    "c5001-krustport-written-comm-meets-noconf-nomodel",
    "c5003-krustport-written-idem-meets-apart-nomodel",
    "c5042-convlaw3-written-idem-unvalued-t836-only",
    "c5080-soundprobe-onto-one-inj-apart",
    "c5101-probe2-onto-c-unvalued",
    "c5102-probe2-onto-c-functional",
    "c5105-probe2-no-base-mutual",
    "c5110-port2-c-equals-inj-apart-nomodel",
    "c623-keqite-instance-two-params",
    "c380-ovl-covered-lower",
    "c381-ovl-uncovered-ticket",
    "c4134-keysorder5-two-injections-overload",
    "c4135-keysorder6-inj2-term-inj-rule",
    "c4136-keysorder6-ovldown-inj2",
    "c4514-t330fix2-t197-written-noconf-nomodel",
    "c641-ovl-covered-down",
    "c180-tie-empty-beside-value",
    "c5103-probe2-onto-c-total",
];

/// The end end.toml states for `control` in `mode`, as one line: the `[[end]]`'s keys where it
/// is decided (or in strict mode), else `[default_end]`'s in default mode. Finals are counted,
/// never read.
fn kdiff28_end(control: &str, mode: ReadingModeArg) -> String {
    let end: toml::Table =
        fs::read_to_string(catalogue().join(format!("native/controls/{control}/end.toml")))
            .unwrap()
            .parse()
            .unwrap();
    let describe = |table: &toml::Value| {
        let mut parts = Vec::new();
        for (key, value) in table.as_table().unwrap() {
            match (key.as_str(), value) {
                ("finals", toml::Value::Array(finals)) => {
                    parts.push(format!("finals({})", finals.len()))
                }
                ("defaults" | "argument", _) => {}
                (key, value) => parts.push(format!("{key}={value}")),
            }
        }
        parts.join(" ")
    };
    let decided = &end["end"].as_array().unwrap()[0];
    let open = decided.get("open").is_some();
    match (mode, open, end.get("default_end")) {
        (ReadingModeArg::Default, true, Some(default)) => {
            format!("[default_end] {}", describe(default))
        }
        _ => format!("[[end]] {}", describe(decided)),
    }
}

/// KDIFF28's measurement (not a pin): for each control of [`KDIFF28_CONTROLS`] and each mode,
/// krust's direct answer kind, the readings it records, and end.toml's end in that mode. A row
/// marked `WRONG-VALUE` answers finals where the end is `nomodel`. Run with
/// `-- --ignored --nocapture kdiff28_measure`.
#[test]
#[ignore = "measurement for KDIFF28; prints, asserts nothing"]
fn kdiff28_measure() {
    let short = |cause: &str| {
        cause
            .chars()
            .take(240)
            .collect::<String>()
            .replace('\n', " ")
    };
    let mut wrong = [0usize; 2];
    for control in KDIFF28_CONTROLS {
        let document = catalogue().join(format!("native/controls/{control}/kore-k.toml"));
        let (text, start, module) = case_inputs(&document);
        for (index, mode) in [ReadingModeArg::Default, ReadingModeArg::Strict]
            .into_iter()
            .enumerate()
        {
            let end = kdiff28_end(control, mode);
            let (kind, readings) = match direct_record(&text, &module, &start, BUDGET, mode) {
                Err(failure) => (format!("FAILURE {}", short(&failure.0)), Vec::new()),
                Ok(record) => {
                    let kind = match &record.answer {
                        DirectAnswer::Finals(finals) => format!("finals({})", finals.len()),
                        DirectAnswer::NoModel { entries, cause } => {
                            format!("nomodel {entries:?} [{}]", short(cause))
                        }
                        DirectAnswer::Unsupported { ticket, cause } => {
                            let stop = if *ticket == tickets::STRICT_STOP {
                                "strict-stop "
                            } else {
                                ""
                            };
                            format!("{stop}unsupported {ticket} [{}]", short(cause))
                        }
                        DirectAnswer::Refused { entry, cause } => {
                            format!("refused {entry} [{}]", short(cause))
                        }
                        DirectAnswer::Exhausted { cause } => {
                            format!("exhausted [{}]", short(cause))
                        }
                        DirectAnswer::CouldNotApply { points, cause } => {
                            format!("could-not-apply {points:?} [{}]", short(cause))
                        }
                        DirectAnswer::Unwritable { entry, cause, .. } => {
                            format!("unwritable {entry} [{}]", short(cause))
                        }
                        DirectAnswer::Undetermined { entry, cause } => {
                            format!("undetermined {entry} [{}]", short(cause))
                        }
                    };
                    (kind, record.readings)
                }
            };
            let flag = if kind.starts_with("finals") && end.contains("nomodel=") {
                wrong[index] += 1;
                "WRONG-VALUE "
            } else {
                ""
            };
            println!(
                "KDIFF28 {flag}{control} {mode:?}: krust {kind}; readings {readings:?}; end {end}"
            );
        }
    }
    println!(
        "KDIFF28 wrong values: Default {}, Strict {}",
        wrong[0], wrong[1]
    );
}

/// KRS's REACH probes c5297 and c5298 and t842's probes c1342 and c5315, each with the sentence
/// the load refuses (its index in the module, counting sorts and symbols): c5297's and c5298's
/// membership `X:T \in Y:T`, c1342's bound `\forall X. X = a()`, c5315's
/// `\forall X. \forall Y. X \in Y`.
const REACH_PROBES: &[(&str, usize)] = &[
    ("c5297-reach-non-injective-map-value", 14),
    ("c5298-reach-membership-collapse-nomodel", 15),
    ("c1342-t842-term-bound-exists-apart-nomodel", 7),
    ("c5315-t842w-in-bound-not-forall-in-nomodel", 7),
];

/// REACHPROBE: krust's answer at KRS's REACH probes and t842 probes, pinned so a move shows. Each
/// text writes a sentence the load neither runs nor reads as a constraint (c5297's and c5298's
/// membership `X:T \in Y:T`, c1342's `\forall X. X = a()`, c5315's `\forall X. \forall Y. X \in Y`),
/// and the load refuses it before any run, in both modes, recording no reading: no value where
/// the ends are c5297's finals (default; strict open on kk:t407-overload-uncovered), c5298's
/// nomodel{kk:t407-overload-uncovered} (default; strict open on it), and c1342's and c5315's
/// nomodel{kk:t842-carrier-bound-nomodel} (both modes). Sound, imprecise: deciding them needs the
/// load to read a membership or quantified sentence at an element variable's sort as a carrier
/// constraint (a one-element carrier, t842's bound) rather than refuse it.
#[test]
fn reach_probes_answer_the_unread_sentence_refusal() {
    let mut records = Vec::new();
    for (control, sentence) in REACH_PROBES {
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            records.push((
                format!("{control} {mode:?}"),
                *sentence,
                control_record(control, mode),
            ));
        }
    }
    for (context, sentence, record) in records {
        assert_unread_sentence_refused(&record.answer, &context);
        let DirectAnswer::Unsupported { cause, .. } = &record.answer else {
            unreachable!()
        };
        assert!(
            cause.contains(&format!("the axiom at sentence {sentence} of module")),
            "{context}: {cause}"
        );
        assert!(
            record.readings.is_empty(),
            "{context}: {:?}",
            record.readings
        );
        assert!(record.picks.is_empty(), "{context}: {:?}", record.picks);
    }
}

/// KRS's PROBEC3 controls (c5323..c5327, KRS lane kdprobec3), krust's current answer on the
/// direct route in both modes, pinned as measured (2026-12-05), each with its classification
/// against end.toml.
///
/// - c5323, c5324 (end {go}, both modes): refused in both modes, at the bare `\top` axiom carrying
///   `symbol-overload{}(g, m)`, which the load neither runs nor reads
///   (krust-theory-sentence-unread). SOUND-IMPRECISE. krust's no-base reader
///   (`kore::no_base::no_base_sort`) now counts the members g and m among the generators
///   (kk:t396-ctor-attribute-alone [ruling.kore] (4)), so once the load reads such an axiom the
///   run does not answer nomodel(kk:t710-ctor-terms-finite) here.
/// - c5325 (strict open on t396; default nomodel{t396, t836}): was {go} in both modes, a WRONG
///   VALUE; NJAPART396 refuses it in both modes (`UndecidedForm::NoJunkDefaultApart`), pinned in
///   `njapart396_t396_default_no_junk_beside_an_apart_symbol_is_refused`.
/// - c5326 (nomodel{t396, t836}, both modes): was {a} in both modes, a WRONG VALUE (n carries
///   `constructor{}()` and has no `\bottom` operand, so the load set it aside unread); NJUNREAD
///   reads the set-aside axiom, so neither mode answers finals.
/// - c5327 (strict open on kk:t815-dv-outside-domain; default nomodel{t396, t836} under
///   no-sentence): refused in both modes by the load's validity check of the `\dv` at a sort
///   without `hasDomainValues{}()`. SOUND-IMPRECISE in the default mode; the strict refusal
///   stops where the end is open, naming no entry.
#[test]
fn probec3_controls_answer_as_measured() {
    let both = [ReadingModeArg::Default, ReadingModeArg::Strict];
    for (control, sentence) in [
        ("c5323-probec3-no-base-member-ground-value", 8),
        ("c5324-probec3-no-base-family-member-ground-value", 10),
    ] {
        for mode in both {
            let context = format!("{control} {mode:?}");
            let record = control_record(control, mode);
            assert_unread_sentence_refused(&record.answer, &context);
            let DirectAnswer::Unsupported { cause, .. } = &record.answer else {
                unreachable!()
            };
            assert!(
                cause.contains(&format!("the axiom at sentence {sentence} of module"))
                    && cause.contains("a \\top"),
                "{context}: {cause}"
            );
            assert!(
                record.readings.is_empty(),
                "{context}: {:?}",
                record.readings
            );
        }
    }
    // c5326, the former wrong value `{a}`: NJUNREAD reads the set-aside constructor axiom, so
    // the run gives no finals in either mode (end.toml's end is not in either mode).
    let control = "c5326-probec3-nojunk-diagonal-generator-nomodel";
    for mode in both {
        let context = format!("{control} {mode:?}");
        assert_eq!(control_end_in(control, mode), None, "{context}");
        let record = control_record(control, mode);
        assert!(
            !matches!(record.answer, DirectAnswer::Finals(_)),
            "{context}: {:?}",
            record.answer
        );
    }
    let control = "c5327-probec3-nojunk-bare-dv-kept-nomodel";
    for mode in both {
        let context = format!("{control} {mode:?}");
        let record = control_record(control, mode);
        match &record.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, tickets::AXIOM, "{context}: {cause}");
                assert!(
                    cause.contains("must have the hasDomainValues attribute"),
                    "{context}: {cause}"
                );
            }
            other => panic!("{context}: {other:?}"),
        }
        assert!(
            record.readings.is_empty(),
            "{context}: {:?}",
            record.readings
        );
    }
}

/// PROBEC-2: KRS's c5320 and c5321 start at `check(Y, s(Y))`, where r1 `check(X, X) => found`
/// holds exactly where `y = s(y)`, and an injection `inj{A, T}` of a subsort `A < T` is one of
/// T's generators. Nothing parts `s`'s terms from the injected elements: at c5320 the text
/// declares two `sortInjection{}()` symbols, so which of them kk:t401-inj-ctor-distinct's
/// convention is about is unstated, with no reading (kk:t841-several-sort-injections [ruling]
/// (4)), and the convention adds no sentence; at c5321 `s` carries `anywhere{}()`, which t401's
/// scope test leaves out. A model with an injected element its own `s`-value keeps every
/// sentence (end.toml's fixed point), so the cycle `y = s(y)` is not refuted: the default run
/// withholds, ending at the list of `found` under the cycle's condition and `other` under its
/// negation, recording t400's one-value only (end.toml's `[default_end]`, in its form), and a
/// strict run stops. Before the fix c5320 refuted the cycle by t401's convention and answered
/// `{other}` in the default run, an end the fixed point denies. The contrast, one injection and
/// `s` a plain constructor, is parted by the convention and still refutes to `{other}`.
#[test]
fn probec_cycles_beside_an_unparted_injection_are_withheld() {
    // A strict run stops before the end: c5320 at the cycle's points (as the CYCLEWITH unit pin
    // `a_cycle_beside_a_unit_constructor_of_its_sort_is_withheld` does), c5321 at t400's.
    for (control, stop) in [
        (
            "c5320-probec-cycle-several-inj-unstated-conditioned",
            "strict stop at the parameters constructor-attribute-meaning, \
             constructor-terms-finite together",
        ),
        (
            "c5321-probec-cycle-anywhere-ctor-inj-conditioned",
            "strict stop at the parameter constructor-term-value-count",
        ),
    ] {
        let record = control_record(control, ReadingModeArg::Default);
        match &record.answer {
            DirectAnswer::Finals(finals) => assert_eq!(
                printed(finals),
                [
                    r"\and{SortP{}}(Lblfound{}(), \ceil{SortP{}, SortP{}}(\and{SortP{}}(Lblcheck{}(Y:SortT{}, Y:SortT{}), Lblcheck{}(Y:SortT{}, Lbls{}(Y:SortT{})))))",
                    r"\and{SortP{}}(Lblother{}(), \not{SortP{}}(\equals{SortT{}, SortP{}}(Y:SortT{}, Lbls{}(Y:SortT{}))))",
                ],
                "{control}"
            ),
            other => panic!("{control}: {other:?}"),
        }
        assert_eq!(
            record.readings,
            ["kk:t400-ctor-functional#one-value"],
            "{control}"
        );
        let strict = control_record(control, ReadingModeArg::Strict);
        match &strict.answer {
            DirectAnswer::Unsupported { cause, .. } => {
                assert!(cause.contains(stop), "{control} strict: {cause}")
            }
            other => panic!("{control} strict: {other:?}"),
        }
    }

    let parted = |mode| {
        direct_record(
            PROBEC_PARTED_TEXT,
            PROBEC_PARTED_MODULE,
            PROBEC_START,
            BUDGET,
            mode,
        )
        .unwrap()
    };
    let record = parted(ReadingModeArg::Default);
    match &record.answer {
        DirectAnswer::Finals(finals) => assert_eq!(printed(finals), ["Lblother{}()"]),
        other => panic!("parted: {other:?}"),
    }
    assert_eq!(
        record.readings,
        [
            "kk:t396-ctor-attribute-alone#constructors-unless-equated",
            "kk:t400-ctor-functional#one-value",
            "kk:t710-ctor-terms-finite#generated",
        ]
    );
    let strict = parted(ReadingModeArg::Strict);
    assert!(
        matches!(strict.answer, DirectAnswer::Unsupported { .. }),
        "parted strict: {:?}",
        strict.answer
    );
}

/// c5325's text with its two edits marked: `{f}` is `f`'s attributes, `{one}` the sentence
/// stating `f`'s one value (or nothing), `{apart}` the sentence writing `f` apart from `c`, and
/// `{nojunk}` a written no-junk sentence at S (or nothing).
fn njapart396_text(f: &str, one: &str, apart: &str, nojunk: &str) -> String {
    format!(
        r#"[]
module NJAPART396
  sort SortS{{}} []
  sort SortP{{}} []
  symbol Lblc{{}}() : SortS{{}} [constructor{{}}()]
  symbol Lblf{{}}() : SortS{{}} [{f}]
  symbol Lblgo{{}}() : SortP{{}} [constructor{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblc{{}}())) []
  {one}
  {apart}
  {nojunk}
endmodule []
"#
    )
}

/// `f`'s written one-value sentence.
const NJAPART396_ONE: &str =
    r"axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblf{}())) []";
/// `\not(\and(c, f))`, c5325's apartness.
const NJAPART396_NOT_AND: &str = r"axiom{} \not{SortS{}} (\and{SortS{}} (Lblc{}(), Lblf{}())) []";

/// Whether `record` is the refusal at t396's default no junk beside a symbol written apart from
/// its generators (`UndecidedForm::NoJunkDefaultApart`), recording no reading.
fn refused_at_default_no_junk_apart(label: &str, record: &k_rust::direct_answer::DirectRecord) {
    match &record.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::NOJUNK_COUNT, "{label}: {cause}");
            assert!(cause.contains("(nojunk-default-apart)"), "{label}: {cause}");
        }
        other => panic!("{label}: {other:?}"),
    }
    assert!(record.readings.is_empty(), "{label}: {:?}", record.readings);
}

/// NJAPART396 (PROBEC3's c5325): a sort S with no hook, no domain values and nothing below it,
/// whose one `constructor{}()` symbol is `c`; `f` at S carries no attribute, each has a written
/// one-value sentence, and `\not(\and(c, f))` is written; no no-junk sentence is written. Under
/// kk:t396-ctor-attribute-alone's readings that state S's no junk (the default
/// `constructors-unless-equated`, c heading no equation), `f`'s element is `c`'s and is not: no
/// model (kk:t836-written-facts-no-denotation's construct); under `stated-laws-only` and
/// `no-confusion` S = {e1, e2} is a model, where `go` is final. KCore's ends: default
/// nomodel{t396, t836}, strict open on t396.
///
/// krust answered `{go}` in both modes (a WRONG VALUE: it read a no junk only from a written
/// sentence). It now finds the sentence in the form `NoJunkDefaultApart` and refuses in both
/// modes with the no-junk count's ticket, a sound answer short of those ends: the no model
/// rests on t396's reading, so it is no sentence decided false under every reading, and the
/// reading-resting no model (default nomodel recording `constructors-unless-equated`, strict
/// stop at t396) is not wired in either answer route yet.
///
/// The contrasts: `f` written `functional{}()` with no one-value sentence (its element is
/// kk:t400-ctor-functional's reader's), refused alike; a written no-junk sentence listing `c`
/// and `f`, where t396 states no no junk (a8's ruling (B)) and S = {e1, e2} is a model, answers
/// `{go}` as before; and `\not(\equals(c, f))` in place of `\not(\and(c, f))`, which the load
/// reads as no sentence it runs and refuses (`KK-KRUST-L3-AXIOM`) in both modes, before any
/// whole-text form (measured: sound; KCore's ends there are default nomodel{t396, t836}
/// recording t400's `one-value`, strict open on [t396, t400], left for a later lane).
#[test]
fn njapart396_t396_default_no_junk_beside_an_apart_symbol_is_refused() {
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        let control = "c5325-probec3-t396-nojunk-fn-apart-nomodel";
        refused_at_default_no_junk_apart(
            &format!("{control} {mode:?}"),
            &control_record(control, mode),
        );
        let functional = njapart396_text("functional{}()", "", NJAPART396_NOT_AND, "");
        refused_at_default_no_junk_apart(
            &format!("functional f {mode:?}"),
            &direct_record(&functional, "NJAPART396", "Lblgo{}()", BUDGET, mode).unwrap(),
        );
        let listed = njapart396_text(
            "",
            NJAPART396_ONE,
            NJAPART396_NOT_AND,
            r"axiom{} \or{SortS{}} (Lblc{}(), Lblf{}(), \bottom{SortS{}}()) [constructor{}()]",
        );
        let not_equals = njapart396_text(
            "",
            NJAPART396_ONE,
            r"axiom{R} \not{R} (\equals{SortS{}, R} (Lblc{}(), Lblf{}())) []",
            "",
        );
        match direct_record(&listed, "NJAPART396", "Lblgo{}()", BUDGET, mode)
            .unwrap()
            .answer
        {
            DirectAnswer::Finals(finals) => {
                assert_eq!(printed(&finals), ["Lblgo{}()"], "listed {mode:?}")
            }
            other => panic!("listed {mode:?}: {other:?}"),
        }
        match direct_record(&not_equals, "NJAPART396", "Lblgo{}()", BUDGET, mode)
            .unwrap()
            .answer
        {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(ticket, tickets::AXIOM, "not-equals {mode:?}: {cause}")
            }
            other => panic!("not-equals {mode:?}: {other:?}"),
        }
    }
}

/// c5416's text with its edits marked: `{h}` is `h`'s declaration and `{n}` the operands of the
/// written no-junk sentence n at S after `a`.
fn njinst_text(h: &str, n: &str) -> String {
    format!(
        r#"[]
module NJINST
  sort SortS{{}} []
  sort SortA{{}} []
  sort SortB{{}} []
  symbol Lbla{{}}() : SortS{{}} [constructor{{}}()]
  symbol Lblp{{}}() : SortA{{}} [constructor{{}}()]
  symbol Lblq{{}}() : SortB{{}} [constructor{{}}()]
  {h}
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lbla{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortA{{}}, \equals{{SortA{{}}, R}} (Val:SortA{{}}, Lblp{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortB{{}}, \equals{{SortB{{}}, R}} (Val:SortB{{}}, Lblq{{}}())) []
  axiom{{}} \or{{SortS{{}}}} (Lbla{{}}(), {n}) [constructor{{}}()]
endmodule []
"#
    )
}

/// `h` sort-parametric, its parameter its argument sort, as c5415 and c5416 declare it.
const NJINST_PARAMETRIC: &str = r"symbol Lblh{Q}(Q) : SortS{} [constructor{}()]";

/// Whether `record` is the refusal at a written no-junk sentence beside an unlisted constructor
/// (`UndecidedForm::NoJunkUnlistedConstructor`), naming `instance`, recording no reading.
fn refused_at_unlisted_instance(
    label: &str,
    record: &k_rust::direct_answer::DirectRecord,
    instance: &str,
) {
    match &record.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::NOJUNK_COUNT, "{label}: {cause}");
            assert!(
                cause.contains("(nojunk-unlisted-constructor)"),
                "{label}: {cause}"
            );
            assert!(cause.contains(instance), "{label}: {cause}");
        }
        other => panic!("{label}: {other:?}"),
    }
    assert!(record.readings.is_empty(), "{label}: {:?}", record.readings);
}

/// NJINST-K (PARPROBE's c5415, c5416): sorts S, A, B; constructors `a : S`, `p : A`, `q : B` and
/// the sort-parametric `h{Q}(Q) : S`; the written no-junk n, `\or{S}(a, \exists X:A. h{A}(X))`.
/// A sort-parametric symbol carrying `constructor{}()` is a generator at each of its instances
/// (kk:t396-ctor-attribute-alone (14)), so n lists the instance `h{A}` only: `h{B}(q)` has an
/// element (c5415 writes its one-value sentence; at c5416 every reading of t396 gives it one), n
/// puts it in `a`'s or `h{A}`'s image, and t396 parts it from both under every reading. KCore's
/// end: nomodel{t396, t836}, both modes. krust answered `{a}` in both modes (a WRONG VALUE): n has
/// no `\bottom` operand, so no no-junk reader read it, and the reader of an unlisted symbol
/// skipped every sort-parametric symbol. It now finds `h{B}` unlisted and refuses in both modes
/// at the no-junk count (WTONTO-K's form; a8's ruling of 2026-12-05, refuse first), as it does
/// with a `\bottom` written in n.
///
/// `h` listed at no instance (n is `\or{S}(a, \bottom)`) refuses alike: the reader used to pass
/// every sort-parametric symbol over. The contrasts, which answer `{a}`: n listing `h` at every
/// instance over the text's sorts (S, A, B), and `h` declared without sort parameters at the
/// argument sort A, listed whole by n.
#[test]
fn njinst_no_junk_listing_one_instance_of_a_parametric_constructor_is_refused() {
    let at = |text: &str, mode| direct_record(text, "NJINST", "Lbla{}()", BUDGET, mode).unwrap();
    for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
        for control in [
            "c5415-parprobe-nojunk-sort-arg-instance-valued-nomodel",
            "c5416-parprobe-nojunk-sort-arg-instance-nomodel",
        ] {
            let context = format!("{control} {mode:?}");
            assert_eq!(control_end_in(control, mode), None, "{context}");
            refused_at_unlisted_instance(&context, &control_record(control, mode), "SortB{}");
        }
        let bottom = njinst_text(
            NJINST_PARAMETRIC,
            r"\exists{SortS{}} (X:SortA{}, Lblh{SortA{}}(X:SortA{})), \bottom{SortS{}}()",
        );
        refused_at_unlisted_instance(&format!("bottom {mode:?}"), &at(&bottom, mode), "SortB{}");
        // Listed at no instance: the reader once passed every sort-parametric symbol over.
        let none = njinst_text(NJINST_PARAMETRIC, r"\bottom{SortS{}}()");
        refused_at_unlisted_instance(&format!("none {mode:?}"), &at(&none, mode), "SortA{}");
        // Listed at every instance over the text's sorts: no symbol beside n.
        let every = njinst_text(
            NJINST_PARAMETRIC,
            r"\exists{SortS{}} (X:SortS{}, Lblh{SortS{}}(X:SortS{})), \exists{SortS{}} (X:SortA{}, Lblh{SortA{}}(X:SortA{})), \exists{SortS{}} (X:SortB{}, Lblh{SortB{}}(X:SortB{})), \bottom{SortS{}}()",
        );
        match &at(&every, mode).answer {
            DirectAnswer::Finals(finals) => {
                assert_eq!(printed(finals), ["Lbla{}()"], "every {mode:?}")
            }
            other => panic!("every {mode:?}: {other:?}"),
        }
        let plain = njinst_text(
            r"symbol Lblh{}(SortA{}) : SortS{} [constructor{}()]",
            r"\exists{SortS{}} (X:SortA{}, Lblh{}(X:SortA{})), \bottom{SortS{}}()",
        );
        match &at(&plain, mode).answer {
            DirectAnswer::Finals(finals) => {
                assert_eq!(printed(finals), ["Lbla{}()"], "plain {mode:?}")
            }
            other => panic!("plain {mode:?}: {other:?}"),
        }
    }
}

/// The contrast of c5320 and c5321: one `sortInjection{}()` symbol and `s` a plain constructor
/// (no `anywhere{}()`), so kk:t401-inj-ctor-distinct's convention selects `s` at `A < T` and
/// states `s`'s terms apart from `inj{A, T}`'s.
const PROBEC_PARTED_TEXT: &str = r#"[]
module PROBEC-PARTED
  sort SortA{} []
  sort SortT{} []
  sort SortP{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol Lblz{}() : SortT{} [constructor{}()]
  symbol Lbls{}(SortT{}) : SortT{} [constructor{}()]
  symbol Lblcheck{}(SortT{}, SortT{}) : SortP{} [constructor{}()]
  symbol Lblfound{}() : SortP{} [constructor{}()]
  symbol Lblother{}() : SortP{} [constructor{}()]
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, inj{SortA{}, SortT{}} (From:SortA{}))) [subsort{SortA{}, SortT{}}()]
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lblz{}())) []
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lbls{}(K0:SortT{}))) []
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblcheck{}(K0:SortT{}, K1:SortT{}))) []
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblfound{}())) []
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblother{}())) []
  axiom{} \rewrites{SortP{}} (Lblcheck{}(X:SortT{}, X:SortT{}), Lblfound{}()) [priority{}("40")]
  axiom{} \rewrites{SortP{}} (Lblcheck{}(X:SortT{}, Z:SortT{}), Lblother{}()) []
endmodule []
"#;
const PROBEC_PARTED_MODULE: &str = "PROBEC-PARTED";
/// The start of c5320, c5321 and their contrast: `check(Y, s(Y))`.
const PROBEC_START: &str = "Lblcheck{}(Y:SortT{}, Lbls{}(Y:SortT{}))";

/// The readings a default run records where it refutes `y = s(y)` by the cycle: the no junk and
/// no confusion of `s` (kk:t396-ctor-attribute-alone's default), its terms finite
/// (kk:t710-ctor-terms-finite's `generated`), and t400's one value of the end's term.
const CYCLE_REFUTED_READINGS: [&str; 3] = [
    "kk:t396-ctor-attribute-alone#constructors-unless-equated",
    "kk:t400-ctor-functional#one-value",
    "kk:t710-ctor-terms-finite#generated",
];

/// CYCINJ-K's measure of KRS's CYCINJ and CYCMID controls (pinned so a move shows; no wrong
/// value found, so no fix). Each starts at `check(Y, t)` where r1 `check(X, X) => found` holds
/// exactly where `y = t`, a cycle through `s` or through `c(inj(..))`.
///
/// - c5362 (one injection, `s` a plain constructor, so kk:t401-inj-ctor-distinct parts `s` from
///   the injected elements): equal. The default run refutes the cycle, `{other}` under
///   end.toml's defaults; a strict run stops at the cycle's points, end.toml's end being open on
///   them.
/// - c5363 and c5364 (`y = c(inj{A, B}(y))`, with a generator `b` of B, or `d` of M between A
///   and B, carrying `anywhere{}()`, which t401's scope test leaves out): equal in denotation,
///   in krust's form. A path through an injection is no cycle (`rigid_occurrence`), so the run
///   splits on the unstated fact, `found` under the cycle's condition and `other` under its
///   negation, recording t400's one-value only; a strict run stops at t400, the end's open
///   point. c5364 is KRS's open probe (`e = c(inj{M, B}(d()))` with `d = inj{A, M}(e)` solves
///   the cycle finitely), so withholding there is required.
/// - c5365 (c5364 with `d` a plain constructor): sound-imprecise. end.toml's default end is
///   `{other}` (kk:t711-ctor-cycle-through-inj's `injection-inclusion`), but the reader never
///   reads t711 at a path through an injection: the default run gives c5364's conditioned pair
///   (whose condition the defaults make false), and a strict run stops at t400, not among the
///   end's open points {t396, t710, t711}. The contrast is c5362, whose cycle passes no
///   injection and is refuted.
/// - c5360 and c5361 (the cycle at a sort declared `hasDomainValues{}()`): sound-imprecise, the
///   load refusing a constructor at a sort with domain values in both modes, so the cycle reader
///   is never reached.
/// - A `\dv` at a plain sort (no hook, no `hasDomainValues{}()`), in a rule or in the start: the
///   text, or the start, is refused in both modes (kk:t815-dv-outside-domain case (b): such a
///   text is no valid definition). Its contrast, the same text and start with no `\dv`, loads and
///   refutes the cycle to `{other}`.
#[test]
fn cycinj_cycles_at_domain_value_and_injection_sorts_give_no_wrong_value() {
    let both = [ReadingModeArg::Default, ReadingModeArg::Strict];
    let strict_stop = |record: &DirectRecord, stop: &str, context: &str| match &record.answer {
        DirectAnswer::Unsupported { ticket, cause } => {
            assert_eq!(*ticket, tickets::STRICT_STOP, "{context}: {cause}");
            assert!(cause.contains(stop), "{context}: {cause}");
            assert!(
                record.readings.is_empty(),
                "{context}: {:?}",
                record.readings
            );
        }
        other => panic!("{context}: {other:?}"),
    };
    let refused =
        |record: &DirectRecord, refusal: &str, because: &str, context: &str| match &record.answer {
            DirectAnswer::Unsupported { ticket, cause } => {
                assert_eq!(*ticket, refusal, "{context}: {cause}");
                assert!(cause.contains(because), "{context}: {cause}");
            }
            other => panic!("{context}: {other:?}"),
        };
    const VALUE_COUNT_STOP: &str = "strict stop at the parameter constructor-term-value-count";

    // c5362: refuted by the cycle.
    let control = "c5362-cycinj-cycle-one-inj-t401-acyclic";
    let record = control_record(control, ReadingModeArg::Default);
    match &record.answer {
        DirectAnswer::Finals(finals) => {
            assert_eq!(
                printed(finals),
                control_default_finals(control),
                "{control}"
            )
        }
        other => panic!("{control}: {other:?}"),
    }
    assert_eq!(record.readings, CYCLE_REFUTED_READINGS, "{control}");
    strict_stop(
        &control_record(control, ReadingModeArg::Strict),
        "strict stop at the parameters constructor-attribute-meaning, \
         constructor-terms-finite together",
        control,
    );

    // c5363, c5364, c5365: the cycle through an injection is withheld.
    for control in [
        "c5363-cycinj-inj-target-anywhere-ctor-conditioned",
        "c5364-cycmid-mid-sort-anywhere-ctor-conditioned",
        "c5365-cycmid-mid-sort-t401-acyclic",
    ] {
        let record = control_record(control, ReadingModeArg::Default);
        match &record.answer {
            DirectAnswer::Finals(finals) => assert_eq!(
                printed(finals),
                [
                    r"\and{SortP{}}(Lblfound{}(), \ceil{SortP{}, SortP{}}(\and{SortP{}}(Lblcheck{}(Y:SortA{}, Y:SortA{}), Lblcheck{}(Y:SortA{}, Lblc{}(inj{SortA{}, SortB{}}(Y:SortA{}))))))",
                    r"\and{SortP{}}(Lblother{}(), \not{SortP{}}(\equals{SortA{}, SortP{}}(Y:SortA{}, Lblc{}(inj{SortA{}, SortB{}}(Y:SortA{})))))",
                ],
                "{control}"
            ),
            other => panic!("{control}: {other:?}"),
        }
        assert_eq!(record.readings, [ONE_VALUE], "{control}");
        strict_stop(
            &control_record(control, ReadingModeArg::Strict),
            VALUE_COUNT_STOP,
            control,
        );
    }

    // c5360, c5361: a constructor at a sort with domain values is refused at load.
    for control in [
        "c5360-cycinj-cycle-token-sort-conditioned",
        "c5361-cycinj-token-sort-one-ctor-conditioned",
    ] {
        for mode in both {
            refused(
                &control_record(control, mode),
                tickets::AXIOM,
                "Constructor result sort must not be hooked or have domain values.",
                &format!("{control} {mode:?}"),
            );
        }
    }

    // A `\dv` at a plain sort, in a rule or in the start, is refused; with none, the cycle is
    // refuted.
    let run =
        |text, start, mode| direct_record(text, "CYCINJ-PLAIN-DV", start, BUDGET, mode).unwrap();
    for mode in both {
        refused(
            &run(CYCINJ_PLAIN_DV_TEXT, PROBEC_START, mode),
            tickets::AXIOM,
            "Sorts used with domain value must have the hasDomainValues attribute.",
            &format!("dv in a rule {mode:?}"),
        );
        for start in [
            r#"Lblcheck{}(\dv{SortT{}}("a"), Lbls{}(\dv{SortT{}}("a")))"#,
            r#"Lblcheck{}(Y:SortT{}, Lbls{}(\dv{SortT{}}("a")))"#,
        ] {
            refused(
                &run(CYCINJ_PLAIN_TEXT, start, mode),
                tickets::START,
                "used with a domain value must have the hasDomainValues attribute.",
                &format!("dv in the start {start} {mode:?}"),
            );
        }
    }
    let record = run(CYCINJ_PLAIN_TEXT, PROBEC_START, ReadingModeArg::Default);
    match &record.answer {
        DirectAnswer::Finals(finals) => assert_eq!(printed(finals), ["Lblother{}()"]),
        other => panic!("no dv: {other:?}"),
    }
    assert_eq!(record.readings, CYCLE_REFUTED_READINGS);
    strict_stop(
        &run(CYCINJ_PLAIN_TEXT, PROBEC_START, ReadingModeArg::Strict),
        "strict stop at the parameters constructor-attribute-meaning, \
         constructor-terms-finite together",
        "no dv strict",
    );
}

/// [`CYCINJ_PLAIN_TEXT`] with a rule `check(\dv{SortT{}}("a"), z) => other` of priority 30: a
/// `\dv` at the plain sort T.
const CYCINJ_PLAIN_DV_TEXT: &str = r#"[]
module CYCINJ-PLAIN-DV
  sort SortT{} []
  sort SortP{} []
  symbol Lblz{}() : SortT{} [constructor{}()]
  symbol Lbls{}(SortT{}) : SortT{} [constructor{}()]
  symbol Lblcheck{}(SortT{}, SortT{}) : SortP{} [constructor{}()]
  symbol Lblfound{}() : SortP{} [constructor{}()]
  symbol Lblother{}() : SortP{} [constructor{}()]
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lblz{}())) []
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lbls{}(K0:SortT{}))) []
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblcheck{}(K0:SortT{}, K1:SortT{}))) []
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblfound{}())) []
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblother{}())) []
  axiom{} \rewrites{SortP{}} (Lblcheck{}(\dv{SortT{}}("a"), Lblz{}()), Lblother{}()) [priority{}("30")]
  axiom{} \rewrites{SortP{}} (Lblcheck{}(X:SortT{}, X:SortT{}), Lblfound{}()) [priority{}("40")]
  axiom{} \rewrites{SortP{}} (Lblcheck{}(X:SortT{}, Z:SortT{}), Lblother{}()) []
endmodule []
"#;

/// A hooked function `f` of `SIGNATURE`, hook `HOOK`, declared `DECLARED`, beside the rule
/// `go => c(APPLICATION)`; `ONE_VALUE` is `f`'s written one-value sentence, or nothing.
const HOOKED_ONE_VALUE: &str = r#"
[]
module M
  sort SortS{} []
  hooked-sort SortN{} [hasDomainValues{}(), hook{}("INT.Int")]
  hooked-sort SortB{} [hasDomainValues{}(), hook{}("BYTES.Bytes")]
  hooked-sort SortT{} [hasDomainValues{}(), hook{}("STRING.String")]
  symbol Lblgo{}() : SortS{} [constructor{}()]
  symbol Lblc{}(RESULT) : SortS{} [constructor{}()]
  hooked-symbol Lblf{}(SIGNATURE) : RESULT [DECLARED, hook{}("HOOK")]
  ONE_VALUE
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lblgo{}(), \top{SortS{}}()), Lblc{}(APPLICATION)) []
endmodule []
"#;

/// [`HOOKED_ONE_VALUE`] at `hook`, its arguments `signature` and result `result`, declared
/// `declared`, with `f`'s one-value sentence written at the variables `variables` where `written`.
fn hooked_one_value(
    (hook, signature, result): (&str, &str, &str),
    declared: &str,
    (written, variables): (bool, &str),
    application: &str,
) -> String {
    let one_value = if written {
        format!(
            r"axiom{{R}} \exists{{R}} (Val:{result}, \equals{{{result}, R}} (Val:{result}, Lblf{{}}({variables}))) []"
        )
    } else {
        String::new()
    };
    HOOKED_ONE_VALUE
        .replace("SIGNATURE", signature)
        .replace("RESULT", result)
        .replace("DECLARED", declared)
        .replace("HOOK", hook)
        .replace("ONE_VALUE", &one_value)
        .replace("APPLICATION", application)
}

const POWMOD: (&str, &str, &str) = ("INT.powmod", "SortN{}, SortN{}, SortN{}", "SortN{}");
const POWMOD_VARIABLES: &str = "K0:SortN{}, K1:SortN{}, K2:SortN{}";
const REPLACE_AT: (&str, &str, &str) = ("BYTES.replaceAt", "SortB{}, SortN{}, SortB{}", "SortB{}");
const REPLACE_AT_VARIABLES: &str = "K0:SortB{}, K1:SortN{}, K2:SortB{}";

/// `record` answers `nomodel` named by kk:t836-written-facts-no-denotation alone and records
/// exactly `readings` (each found as a substring of one id).
#[track_caller]
fn assert_t836_no_model(record: &DirectRecord, readings: &[&str], context: &str) {
    match &record.answer {
        DirectAnswer::NoModel { entries, cause } => assert_eq!(
            entries,
            &BTreeSet::from(["kk:t836-written-facts-no-denotation"]),
            "{context}: {cause}"
        ),
        other => panic!("{context}: {other:?}"),
    }
    assert_eq!(
        record.readings.len(),
        readings.len(),
        "{context}: {:?}",
        record.readings
    );
    for reading in readings {
        assert!(
            record.readings.iter().any(|id| id.contains(reading)),
            "{context}: {reading} not in {:?}",
            record.readings
        );
    }
}

/// A hooked function's written one-value sentence states one element at every argument; where
/// its hook's row at some argument is settled no value, no subset is both, and the text has no
/// model whatever a run reaches: `nomodel` named by kk:t836 (c) alone, recording nothing, in
/// both modes (KCore's ruling via a8, 2026-12-05, lane KONEVAL). INT.powmod has no value at a
/// zero modulus (kk:t203-int-powmod, settled): the run's point `pm(2, 3, 5)` has the value 3,
/// and `pm(2, -1, 5)` is kk:t208's open point, a decided `no-value`; neither changes the answer
/// (control c4217 and its unreached form). Before, the unreached run answered `{c(3)}` in default
/// mode, and the reached one recorded t208's reading.
#[test]
fn a_written_one_value_beside_a_settled_no_value_of_its_hook_answers_no_model() {
    for exponent in ["3", "-1"] {
        let text = hooked_one_value(
            POWMOD,
            "function{}()",
            (true, POWMOD_VARIABLES),
            &format!(
                r#"Lblf{{}}(\dv{{SortN{{}}}}("2"), \dv{{SortN{{}}}}("{exponent}"), \dv{{SortN{{}}}}("5"))"#
            ),
        );
        let (strict, default) = strict_and_default(&text, "M", "Lblgo{}()");
        assert_t836_no_model(
            &strict,
            &[],
            &format!("powmod, exponent {exponent}, strict"),
        );
        assert_t836_no_model(
            &default,
            &[],
            &format!("powmod, exponent {exponent}, default"),
        );
    }
}

/// [`a_written_one_value_beside_a_settled_no_value_of_its_hook_answers_no_model`] at
/// BYTES.replaceAt, whose `#False` at an invalid end is settled (kk:t177-bytes-valid-index): the
/// run's point, five zero bytes with two replaced from the index 1 (a value under every
/// reading) or -1 (kk:t447's open point), changes nothing (control c4247 and its unreached
/// form). BYTES.decodeBytes, whose value at an unlisted encoding name is settled none
/// (kk:t540-bytes-encoding-unlisted-name), the same, at the listed `UTF-8` on a byte that
/// decodes.
#[test]
fn a_written_one_value_beside_a_settled_invalid_end_answers_no_model() {
    for index in ["1", "-1"] {
        let text = hooked_one_value(
            REPLACE_AT,
            "function{}()",
            (true, REPLACE_AT_VARIABLES),
            &format!(
                r#"Lblf{{}}(\dv{{SortB{{}}}}("\x00\x00\x00\x00\x00"), \dv{{SortN{{}}}}("{index}"), \dv{{SortB{{}}}}("\x00\x00"))"#
            ),
        );
        let (strict, default) = strict_and_default(&text, "M", "Lblgo{}()");
        assert_t836_no_model(&strict, &[], &format!("replaceAt, index {index}, strict"));
        assert_t836_no_model(&default, &[], &format!("replaceAt, index {index}, default"));
    }
    let text = hooked_one_value(
        ("BYTES.decodeBytes", "SortT{}, SortB{}", "SortT{}"),
        "function{}()",
        (true, "K0:SortT{}, K1:SortB{}"),
        r#"Lblf{}(\dv{SortT{}}("UTF-8"), \dv{SortB{}}("A"))"#,
    );
    let (strict, default) = strict_and_default(&text, "M", "Lblgo{}()");
    assert_t836_no_model(&strict, &[], "decodeBytes, strict");
    assert_t836_no_model(&default, &[], "decodeBytes, default");
}

/// The contrast: INT.pow has no settled no value (its one, at a negative exponent, is
/// kk:t202-int-pow-negative's open point), so the written one-value sentence leaves the text its
/// models where the run reads no open point: `pw(2, 3)` answers its final by default. At
/// `pw(2, -1)` the open point stands as REACH reads it: a default run records t202's decided
/// `no-value` and answers no model, a strict run stops (control c4216).
#[test]
fn a_written_one_value_beside_an_open_no_value_only_stays_with_the_run() {
    let text = |exponent: &str| {
        hooked_one_value(
            ("INT.pow", "SortN{}, SortN{}", "SortN{}"),
            "function{}()",
            (true, "K0:SortN{}, K1:SortN{}"),
            &format!(r#"Lblf{{}}(\dv{{SortN{{}}}}("2"), \dv{{SortN{{}}}}("{exponent}"))"#),
        )
    };
    // The strict run stops at the count of its end `c(8)`, whose one value rests on t400 here
    // (no sentence of `c` is written): no model is no part of it.
    let (strict, default) = strict_and_default(&text("3"), "M", "Lblgo{}()");
    assert!(
        matches!(&default.answer, DirectAnswer::Finals(finals) if finals.len() == 1),
        "pow(2, 3), default: {:?}",
        default.answer
    );
    assert_stops_at_end_count(&strict, VALUE_COUNT, "pow(2, 3), strict");
    let (strict, default) = strict_and_default(&text("-1"), "M", "Lblgo{}()");
    assert_t836_no_model(&default, &["int-pow-negative"], "pow(2, -1), default");
    assert!(
        !matches!(
            strict.answer,
            DirectAnswer::NoModel { .. } | DirectAnswer::Finals(_)
        ),
        "pow(2, -1), strict: {:?}",
        strict.answer
    );
}

/// The t465 leg of [`a_written_one_value_beside_a_settled_no_value_of_its_hook_answers_no_model`]:
/// `function{}()` beside `total{}()` states one value at every argument with no sentence written
/// (kk:t465-total-with-function, its statement and reason (5)), so a settled no value of the hook
/// at some argument (INT.powmod's zero modulus, kk:t203-int-powmod; replaceAt's invalid end,
/// kk:t177-bytes-valid-index; decodeBytes' unlisted encoding name,
/// kk:t540-bytes-encoding-unlisted-name) meets it whatever the run reaches: `nomodel` named by
/// t465 alone, recording nothing, in both modes. At `pm(2, -1, 5)` the run reaches kk:t208's open
/// point too; its no model rests on that reading and is outranked.
///
/// Fixed (lane KONEVAL-REG step 0, 2026-12-05): at main cc3d59034c the runs that reach a value
/// answered it by default (`{c(3)}`, `{c(<5 zero bytes>)}`, `{c("A")}`, recording t400's
/// `one-value`), wrong values, and stopped strict at t400's point.
#[test]
fn a_total_function_beside_a_settled_no_value_of_its_hook_answers_no_model_by_t465() {
    let cases = [
        (
            POWMOD,
            r#"Lblf{}(\dv{SortN{}}("2"), \dv{SortN{}}("3"), \dv{SortN{}}("5"))"#,
        ),
        (
            POWMOD,
            r#"Lblf{}(\dv{SortN{}}("2"), \dv{SortN{}}("-1"), \dv{SortN{}}("5"))"#,
        ),
        (
            REPLACE_AT,
            r#"Lblf{}(\dv{SortB{}}("\x00\x00\x00\x00\x00"), \dv{SortN{}}("1"), \dv{SortB{}}("\x00\x00"))"#,
        ),
        (
            ("BYTES.decodeBytes", "SortT{}, SortB{}", "SortT{}"),
            r#"Lblf{}(\dv{SortT{}}("UTF-8"), \dv{SortB{}}("A"))"#,
        ),
    ];
    for (hook, application) in cases {
        let text = hooked_one_value(hook, "function{}(), total{}()", (false, ""), application);
        let (strict, default) = strict_and_default(&text, "M", "Lblgo{}()");
        for (mode, record) in [("default", &default), ("strict", &strict)] {
            let context = format!("{} at {application}, {mode}", hook.0);
            match &record.answer {
                DirectAnswer::NoModel { entries, cause } => {
                    assert_eq!(entries, &BTreeSet::from([T465]), "{context}: {cause}");
                }
                other => panic!("{context}: {other:?}"),
            }
            assert!(
                record.readings.is_empty(),
                "{context}: {:?}",
                record.readings
            );
        }
    }
}

/// A text whose `f`, hooked `MAP.lookup` over a sort hooked `MAP.Map` of Int keys and values,
/// is declared `DECLARED`, with `f`'s one-value sentence `ONE_VALUE`, and whose one rule rewrites
/// `go` to `c(f((1 |-> 2), 1))`.
const HOOKED_LOOKUP: &str = r#"
[]
module M
  sort SortS{} []
  hooked-sort SortN{} [hasDomainValues{}(), hook{}("INT.Int")]
  hooked-sort SortMap{} [hook{}("MAP.Map"), unit{}(Lblunit{}()), element{}(Lblitem{}()), concat{}(Lblcat{}())]
  hooked-symbol Lblunit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol Lblitem{}(SortN{}, SortN{}) : SortMap{} [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol Lblcat{}(SortMap{}, SortMap{}) : SortMap{} [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
  hooked-symbol Lblf{}(SortMap{}, SortN{}) : SortN{} [DECLARED, hook{}("MAP.lookup")]
  symbol Lblgo{}() : SortS{} [constructor{}()]
  symbol Lblc{}(SortN{}) : SortS{} [constructor{}()]
  ONE_VALUE
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lblgo{}(), \top{SortS{}}()), Lblc{}(Lblf{}(Lblitem{}(\dv{SortN{}}("1"), \dv{SortN{}}("2")), \dv{SortN{}}("1")))) []
endmodule []
"#;

/// `MAP.lookup` has no value at a key its map does not bind, `.Map [1]` among the points
/// (kk:t37-map-lookup-missing, settled), and the carrier of a sort hooked `MAP.Map` holds the
/// empty map (kk:t405-hook-attribute D): declared `function{}()` with `total{}()`, or with its
/// one-value sentence written, `f` states one value where its hook's row states none, and the
/// text has no model whatever the run reaches (nomodel {t465}, {t836} or both, in both modes,
/// recording nothing). The run's own point `(1 |-> 2) [1]` has the value 2. No sort of `f`'s
/// arguments has values the hook-law checker generates, so the bounded search never looked:
/// before (lane KONEVAL-REG step 1, 2026-12-05) the run answered `{c(2)}`, a wrong value. The
/// hook's registry row decides it, and the row's representative `.Map [0]` is the witness.
#[test]
fn a_one_value_beside_the_registry_row_of_a_collection_hook_answers_no_model() {
    let written = r"axiom{R} \exists{R} (Val:SortN{}, \equals{SortN{}, R} (Val:SortN{}, Lblf{}(K0:SortMap{}, K1:SortN{}))) []";
    for (declared, one_value, entries) in [
        ("function{}(), total{}()", "", vec![T465]),
        (
            "function{}()",
            written,
            vec!["kk:t836-written-facts-no-denotation"],
        ),
        (
            "function{}(), total{}()",
            written,
            vec![T465, "kk:t836-written-facts-no-denotation"],
        ),
    ] {
        let text = HOOKED_LOOKUP
            .replace("DECLARED", declared)
            .replace("ONE_VALUE", one_value);
        let (strict, default) = strict_and_default(&text, "M", "Lblgo{}()");
        for (mode, record) in [("default", &default), ("strict", &strict)] {
            let context = format!("{declared}, written {}, {mode}", !one_value.is_empty());
            match &record.answer {
                DirectAnswer::NoModel {
                    entries: found,
                    cause,
                } => {
                    assert_eq!(
                        found,
                        &entries.iter().copied().collect::<BTreeSet<_>>(),
                        "{context}: {cause}"
                    );
                    assert!(
                        cause.contains("kk:t37-map-lookup-missing"),
                        "{context}: {cause}"
                    );
                }
                other => panic!("{context}: {other:?}"),
            }
            assert!(
                record.readings.is_empty(),
                "{context}: {:?}",
                record.readings
            );
        }
    }
}

/// c2094's shape at a plain sort T (no hook, no `hasDomainValues{}()`): constructors `z` and `s`
/// of T, r1 `check(X, X) => found` of priority 40 and r2 `check(X, Z) => other`.
const CYCINJ_PLAIN_TEXT: &str = r#"[]
module CYCINJ-PLAIN-DV
  sort SortT{} []
  sort SortP{} []
  symbol Lblz{}() : SortT{} [constructor{}()]
  symbol Lbls{}(SortT{}) : SortT{} [constructor{}()]
  symbol Lblcheck{}(SortT{}, SortT{}) : SortP{} [constructor{}()]
  symbol Lblfound{}() : SortP{} [constructor{}()]
  symbol Lblother{}() : SortP{} [constructor{}()]
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lblz{}())) []
  axiom{R} \exists{R} (Val:SortT{}, \equals{SortT{}, R} (Val:SortT{}, Lbls{}(K0:SortT{}))) []
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblcheck{}(K0:SortT{}, K1:SortT{}))) []
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblfound{}())) []
  axiom{R} \exists{R} (Val:SortP{}, \equals{SortP{}, R} (Val:SortP{}, Lblother{}())) []
  axiom{} \rewrites{SortP{}} (Lblcheck{}(X:SortT{}, X:SortT{}), Lblfound{}()) [priority{}("40")]
  axiom{} \rewrites{SortP{}} (Lblcheck{}(X:SortT{}, Z:SortT{}), Lblother{}()) []
endmodule []
"#;

/// APARTSTEP's text: a sort A below T (written with `inj`), constructors `a` of A, `z` and
/// `s(T)` of T, and of P `get(T)`, `check(T, T)`, `yes`, `no`, `found` and `other`, each with a
/// written one-value sentence; r1 `get(inj{A, T}(a)) => yes` of priority 40, r2 `get(Z) => no`,
/// r3 `check(X, X) => found` of priority 40, r4 `check(X, Z) => other`. With `several`, the text
/// also declares `inj2` with `sortInjection{}()`.
fn apartstep_text(several: bool) -> String {
    let second = if several {
        "  symbol inj2{From, To}(From) : To [sortInjection{}()]\n"
    } else {
        ""
    };
    format!(
        r#"[]
module APARTSTEP
  sort SortA{{}} []
  sort SortT{{}} []
  sort SortP{{}} []
{second}  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  symbol Lbla{{}}() : SortA{{}} [constructor{{}}()]
  symbol Lblz{{}}() : SortT{{}} [constructor{{}}()]
  symbol Lbls{{}}(SortT{{}}) : SortT{{}} [constructor{{}}()]
  symbol Lblget{{}}(SortT{{}}) : SortP{{}} [constructor{{}}()]
  symbol Lblcheck{{}}(SortT{{}}, SortT{{}}) : SortP{{}} [constructor{{}}()]
  symbol Lblyes{{}}() : SortP{{}} [constructor{{}}()]
  symbol Lblno{{}}() : SortP{{}} [constructor{{}}()]
  symbol Lblfound{{}}() : SortP{{}} [constructor{{}}()]
  symbol Lblother{{}}() : SortP{{}} [constructor{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortT{{}}, \equals{{SortT{{}}, R}} (Val:SortT{{}}, inj{{SortA{{}}, SortT{{}}}} (From:SortA{{}}))) [subsort{{SortA{{}}, SortT{{}}}}()]
  axiom{{R}} \exists{{R}} (Val:SortA{{}}, \equals{{SortA{{}}, R}} (Val:SortA{{}}, Lbla{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortT{{}}, \equals{{SortT{{}}, R}} (Val:SortT{{}}, Lblz{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortT{{}}, \equals{{SortT{{}}, R}} (Val:SortT{{}}, Lbls{{}}(K0:SortT{{}}))) []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblget{{}}(K0:SortT{{}}))) []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblcheck{{}}(K0:SortT{{}}, K1:SortT{{}}))) []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblyes{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblno{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblfound{{}}())) []
  axiom{{R}} \exists{{R}} (Val:SortP{{}}, \equals{{SortP{{}}, R}} (Val:SortP{{}}, Lblother{{}}())) []
  axiom{{}} \rewrites{{SortP{{}}}} (Lblget{{}}(inj{{SortA{{}}, SortT{{}}}}(Lbla{{}}())), Lblyes{{}}()) [priority{{}}("40")]
  axiom{{}} \rewrites{{SortP{{}}}} (Lblget{{}}(Z:SortT{{}}), Lblno{{}}()) []
  axiom{{}} \rewrites{{SortP{{}}}} (Lblcheck{{}}(X:SortT{{}}, X:SortT{{}}), Lblfound{{}}()) [priority{{}}("40")]
  axiom{{}} \rewrites{{SortP{{}}}} (Lblcheck{{}}(X:SortT{{}}, Z:SortT{{}}), Lblother{{}}()) []
endmodule []
"#
    )
}

/// APARTSTEP's starts: `get(s(z))` (r1's injection against `s`'s application) and
/// `check(s(z), inj{A, T}(a))` (r3's two occurrences of X bound to the two).
const APARTSTEP_STARTS: [&str; 2] = [
    "Lblget{}(Lbls{}(Lblz{}()))",
    "Lblcheck{}(Lbls{}(Lblz{}()), inj{SortA{}, SortT{}}(Lbla{}()))",
];

/// APARTSTEP (soundness): an application and an injection are apart by their roots only where
/// kk:t401-inj-ctor-distinct's convention parts them. With two `sortInjection{}()` symbols the
/// convention adds no sentence (kk:t841-several-sort-injections (4)), and nothing else states
/// `s(z)` apart from `inj{A, T}(a)`: one interpretation has `s(z) = inj(a)`, so r1 and r3 may
/// apply. Before the fix both starts answered the lower rule's one final in default mode
/// (`{no}`, `{other}`, recording only t400's one-value): a WRONG VALUE, the matcher, the rule
/// index and the apartness search each parting the pair by its root kinds. Now neither answers
/// that one final, and a strict run stops. The contrast, one injection, is parted by the
/// convention (settled, recording nothing of its own) and keeps its answers.
#[test]
fn apartstep_application_against_injection_rests_on_the_convention() {
    let several = apartstep_text(true);
    for (start, parted) in APARTSTEP_STARTS
        .into_iter()
        .zip(["Lblno{}()", "Lblother{}()"])
    {
        let record = direct_record(
            &several,
            "APARTSTEP",
            start,
            BUDGET,
            ReadingModeArg::Default,
        )
        .unwrap();
        if let DirectAnswer::Finals(finals) = &record.answer {
            assert_ne!(
                printed(finals),
                [parted],
                "several {start}: {:?}",
                record.readings
            );
        }
        let strict =
            direct_record(&several, "APARTSTEP", start, BUDGET, ReadingModeArg::Strict).unwrap();
        assert!(
            matches!(strict.answer, DirectAnswer::Unsupported { .. }),
            "several {start} strict: {:?}",
            strict.answer
        );
    }
    let one = apartstep_text(false);
    for (start, parted) in APARTSTEP_STARTS
        .into_iter()
        .zip(["Lblno{}()", "Lblother{}()"])
    {
        let record =
            direct_record(&one, "APARTSTEP", start, BUDGET, ReadingModeArg::Default).unwrap();
        match &record.answer {
            DirectAnswer::Finals(finals) => assert_eq!(printed(finals), [parted], "{start}"),
            other => panic!("one {start}: {other:?}"),
        }
        assert_eq!(
            record.readings,
            ["kk:t400-ctor-functional#one-value"],
            "{start}"
        );
    }
}
