//! Executions mark every leaf whose path read a value the definition leaves open
//! (`docs/compatibility.md`, "Implementation-chosen hook values"): the leaf carries an
//! `implementation-chosen-value` diagnostic naming the hook and the class, and the result lists
//! every mark the run observed (`implementationChosenValues`), including the marks of work that
//! ended on no reported leaf. A mark never changes what the run explores: leaves, their order and
//! the work counts are those of an unmarked run.
//!
//! Every run goes through the facade (`Backend::execute_kore`, `Backend::execute_observed_kore`,
//! `Backend::search_kore`), which runs programs in `Execution` mode, in both result modalities
//! unless a test says otherwise. The marks are read from the JSON a consumer reads.

use std::collections::BTreeSet;

use k_rust::{
    backend::{
        Backend, BackendOptions, ExecuteRequest, ExecutionStrategy, ObservedRequest,
        ReadingModeArg, ResultModalityOutput, SearchPatternRequest, SearchRequest, SearchTypeArg,
    },
    builtin::embedded,
    kast::Sort,
    kompile::{
        CompilationBackend, CompileOptions, ConfigurationAssembler, ProgramGrammar,
        compile_loaded_definition,
    },
    kore::{ast::Pattern, codec, parser::parse_pattern, printer::Printer},
    outer::{LoadOptions, ResolvedSource, load_with_options},
};
use serde_json::Value;

const MODALITIES: [ResultModalityOutput; 2] = [
    ResultModalityOutput::PathSet,
    ResultModalityOutput::StateSet,
];

/// One mark: the hook and the class.
type Mark = (String, String);

fn mark(hook: &str, class: &str) -> Mark {
    (hook.to_owned(), class.to_owned())
}

/// Compile `source` (main and syntax module `MAIN`) with the prelude and assemble the initial
/// configuration whose `$PGM` is `program` at sort `Pgm`.
fn compile(source: &str, program: &str) -> (String, Pattern) {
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
    (
        artifacts.definition_kore,
        assembler.finish().unwrap().pattern,
    )
}

fn backend(kore: &str) -> Backend {
    Backend::new(kore, "MAIN", BackendOptions::DEFAULT).unwrap()
}

fn request(
    initial: &Pattern,
    modality: ResultModalityOutput,
    strategy: ExecutionStrategy,
) -> ExecuteRequest {
    ExecuteRequest {
        result_modality: modality,
        strategy,
        ..ExecuteRequest::new(initial.clone())
    }
}

/// The result of `execute_kore` as JSON, checked equal to `execute_observed_kore`'s in every
/// field the marks are part of: each leaf's state, reason and diagnostics, and the result's list.
fn execute_with(
    kore: &str,
    initial: &Pattern,
    modality: ResultModalityOutput,
    strategy: ExecutionStrategy,
) -> Value {
    execute_edited(kore, initial, modality, strategy, |_| {})
}

/// [`execute_with`] of the request `edit` changes.
fn execute_edited(
    kore: &str,
    initial: &Pattern,
    modality: ResultModalityOutput,
    strategy: ExecutionStrategy,
    edit: impl Fn(&mut ExecuteRequest),
) -> Value {
    let edited = || {
        let mut request = request(initial, modality, strategy);
        edit(&mut request);
        request
    };
    let plain = backend(kore).execute_kore(edited()).unwrap();
    let observed = backend(kore)
        .execute_observed_kore(ObservedRequest {
            request: edited(),
            rules: None,
        })
        .unwrap();
    let plain = serde_json::to_value(&plain).unwrap();
    let observed = serde_json::to_value(&observed).unwrap();
    let essence = |result: &Value| {
        let leaves = result["leaves"]
            .as_array()
            .unwrap()
            .iter()
            .map(|leaf| (leaf["state"].clone(), leaf["reason"].clone(), marks(leaf)))
            .collect::<Vec<_>>();
        (leaves, run_marks(result))
    };
    assert_eq!(
        essence(&plain),
        essence(&observed),
        "observed and unobserved runs mark alike"
    );
    plain
}

fn execute(kore: &str, initial: &Pattern, modality: ResultModalityOutput) -> Value {
    execute_with(kore, initial, modality, ExecutionStrategy::All)
}

/// The marks among a leaf's (or a search state's) diagnostics.
fn marks(leaf: &Value) -> BTreeSet<Mark> {
    leaf["diagnostics"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|diagnostic| diagnostic["kind"] == "implementation-chosen-value")
        .map(|diagnostic| {
            mark(
                diagnostic["hook"].as_str().unwrap(),
                diagnostic["class"].as_str().unwrap(),
            )
        })
        .collect()
}

/// The result's list of every mark the run observed, in order.
fn run_marks(result: &Value) -> Vec<Mark> {
    result["implementationChosenValues"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|entry| {
            mark(
                entry["hook"].as_str().unwrap(),
                entry["class"].as_str().unwrap(),
            )
        })
        .collect()
}

fn leaves(result: &Value) -> &Vec<Value> {
    result["leaves"].as_array().unwrap()
}

/// A leaf's state, printed.
fn printed(leaf: &Value) -> String {
    Printer::compact().print_pattern(&codec::from_value(&leaf["state"]).unwrap())
}

/// The one leaf whose printed state contains `needle`.
fn leaf_with<'a>(result: &'a Value, needle: &str) -> &'a Value {
    let found = leaves(result)
        .iter()
        .filter(|leaf| printed(leaf).contains(needle))
        .collect::<Vec<_>>();
    assert_eq!(found.len(), 1, "one leaf holds {needle}: {result:#}");
    found[0]
}

/// Every leaf of a run of `program` carries exactly `expected`, and so does the result's list,
/// in both modalities; with `expected` empty the result has no `implementationChosenValues` key.
fn assert_marked(source: &str, program: &str, expected: &[Mark]) {
    let (kore, initial) = compile(source, program);
    for modality in MODALITIES {
        let result = execute(&kore, &initial, modality);
        let context = format!("{program} under {modality:?}: {result:#}");
        assert!(!leaves(&result).is_empty(), "{context}");
        for leaf in leaves(&result) {
            assert_eq!(
                marks(leaf),
                expected.iter().cloned().collect::<BTreeSet<_>>(),
                "{context}"
            );
        }
        assert_eq!(run_marks(&result), expected, "{context}");
        if expected.is_empty() {
            assert!(
                result.get("implementationChosenValues").is_none(),
                "{context}"
            );
        }
    }
}

const COLLECTIONS: &str = r#"
module MAIN
  imports INT
  imports MAP
  imports SET
  imports LIST
  imports COLLECTIONS
  syntax Pgm ::= choiceMap(Int) | choiceOne(Int) | keys(Int) | vals(Int) | s2l(Int)
               | choiceSet(Int) | valsSame(Int) | done(KItem)
  configuration <k> $PGM:Pgm </k>
  rule choiceMap(N) => done(choice((N |-> 0) (N +Int 1 |-> 0)))
  rule choiceOne(N) => done(choice(N |-> 0))
  rule keys(N) => done(keys_list((N |-> 0) (N +Int 1 |-> 0)))
  rule vals(N) => done(values((N |-> 0) (N +Int 1 |-> 1)))
  rule valsSame(N) => done(values((N |-> 5) (N +Int 1 |-> 5)))
  rule s2l(N) => done(Set2List(SetItem(N) SetItem(N +Int 1)))
  rule choiceSet(N) => done(choice(SetItem(N) SetItem(N +Int 1)))
endmodule
"#;

/// One leaf of an execution as [`mode_leaves`] gives it: its printed state, reason, cause,
/// readings (as parameter and reading names) and marks.
type ModeLeaf = (String, Value, Value, Vec<(String, String)>, BTreeSet<Mark>);

/// `strict`, the leaves of a strict run, are those of `default`, a default run that recorded
/// [`end_pair`] alone at each, each halted at its count ([`assert_stops_at_end_count`]): the same
/// states, `indeterminate`, an `open-point` cause at [`end_pair`]'s two points as alternatives at
/// `end` ([`assert_end_pair_cause`]), and no reading or mark.
#[track_caller]
fn assert_strict_halts_at_end_counts(default: &[ModeLeaf], strict: &[ModeLeaf], program: &str) {
    assert_eq!(strict.len(), default.len(), "{program}: {strict:?}");
    for ((state, reason, cause, read, marked), (expected, _, _, default_read, _)) in
        strict.iter().zip(default)
    {
        assert_eq!(state, expected, "{program}");
        assert_eq!(*default_read, end_pair(), "{program}: {default:?}");
        assert_eq!(reason, "indeterminate", "{program}: {strict:?}");
        assert_end_pair_cause(cause, &format!("{program}: {strict:?}"));
        assert!(read.is_empty(), "{program}: {strict:?}");
        assert!(marked.is_empty(), "{program}: {strict:?}");
    }
}

/// Each leaf of an execution of `program` in `mode`: its printed state, reason, cause, readings
/// and marks.
fn mode_leaves(kore: &str, initial: &Pattern, mode: ReadingModeArg) -> Vec<ModeLeaf> {
    let result = execute_edited(
        kore,
        initial,
        ResultModalityOutput::PathSet,
        ExecutionStrategy::All,
        |request| request.reading_mode = mode,
    );
    assert!(run_marks(&result).is_empty(), "{result:#}");
    leaves(&result)
        .iter()
        .map(|leaf| {
            (
                printed(leaf),
                leaf["reason"].clone(),
                leaf["cause"].clone(),
                readings(leaf),
                marks(leaf),
            )
        })
        .collect()
}

/// kk:t451-collection-member-order (kk:t206-collection-order-choice (3) and (5)): `choice` of a
/// two-item `Map` and `Set`, `keys_list` and `Set2List` of two items, and `values` of two
/// bindings of distinct values each have exactly one value, which no text names and which differs
/// between the models of every reading of the point; the application itself denotes the right
/// value in each (ruling a8, 2026-11-30). So a run in either reading mode ends with the
/// application unevaluated in the end state, taking and recording no reading of the point, with
/// no mark and no stop there. Where every model gives one value it is computed in both modes:
/// `choice` of one binding, and `values` of bindings that share one value (5, once per binding).
/// (Moved: a default-mode run took `value-order`, 10 first, and recorded it; a strict run stopped
/// at the point.)
///
/// Each run ends at the `done(..)` its rule wrote: a default run records [`end_pair`] there, and
/// a strict run reaches the same state and halts at its count
/// ([`assert_strict_halts_at_end_counts`]). (Moved: the two modes gave equal, unrecorded leaves.)
#[test]
fn a_collection_member_or_order_is_left_unevaluated_in_every_reading_mode() {
    for (program, application) in [
        ("choiceMap(9)", "LblMap'Coln'choice"),
        ("choiceSet(9)", "LblSet'Coln'choice"),
        ("keys(9)", "Lblkeys'Unds'list"),
        ("vals(9)", "Lblvalues"),
        ("s2l(9)", "LblSet2List"),
    ] {
        let (kore, initial) = compile(COLLECTIONS, program);
        let default = mode_leaves(&kore, &initial, ReadingModeArg::Default);
        let [(state, reason, _, read, marked)] = default.as_slice() else {
            panic!("{program}: one leaf: {default:?}");
        };
        assert!(state.contains(application), "{program}: {state}");
        assert_ne!(reason, "indeterminate", "{program}: {default:?}");
        assert_eq!(*read, end_pair(), "{program}: {default:?}");
        assert!(marked.is_empty(), "{program}: {default:?}");
        assert_strict_halts_at_end_counts(
            &default,
            &mode_leaves(&kore, &initial, ReadingModeArg::Strict),
            program,
        );
    }
    for (program, application, value) in [
        (
            "choiceOne(1)",
            "LblMap'Coln'choice",
            r#"\dv{SortInt{}}("1")"#,
        ),
        (
            "valsSame(9)",
            "Lblvalues",
            r#"LblListItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("5")))"#,
        ),
    ] {
        let (kore, initial) = compile(COLLECTIONS, program);
        let default = mode_leaves(&kore, &initial, ReadingModeArg::Default);
        let [(state, _, _, read, marked)] = default.as_slice() else {
            panic!("{program}: one leaf: {default:?}");
        };
        assert!(state.contains(value), "{program}: {state}");
        assert!(!state.contains(application), "{program}: {state}");
        assert_eq!(*read, end_pair(), "{program}: {default:?}");
        assert!(marked.is_empty(), "{program}: {default:?}");
        assert_strict_halts_at_end_counts(
            &default,
            &mode_leaves(&kore, &initial, ReadingModeArg::Strict),
            program,
        );
    }
}

const NORMALISED_OPEN_POINTS: &str = r#"
module MAIN
  imports INT
  imports BYTES
  syntax Pgm ::= b2i() | rpl(Int) | done(KItem)
  configuration <k> $PGM:Pgm </k>
  rule b2i() => done(Bytes2Int(.Bytes, BE, Unsigned))
  rule rpl(I) => done(replaceAtBytes(b"\x01\x02\x03", I, b"\x00\x00"))
endmodule
"#;

/// A strict run that stops at an open point while normalising a state, not inside a rule's
/// attempt, gives the same answer as a stop in a rule's attempt: it took no reading of the
/// parameter, so what lies past the step is open. Each such leaf is the indeterminate open-point
/// halt (`reason` `indeterminate`, `cause` `open-point` naming the parameter), with no rule named
/// and the term the step depends on; a strict search lists the state as an `indeterminate` entry
/// with that reason. Three places a point is met:
///
/// - the starting state, whose `Bytes2Int` of `.Bytes` (bytes-to-int-empty,
///   kk:t445-bytes2int-empty) is evaluated when the state is normalised, before any rule is
///   tried;
/// - a successor's own normalisation: `b2i`'s right-hand side is that `total` `Bytes2Int`,
///   defined in every reading, so the step applies and the stop is met when the successor is
///   simplified;
/// - a rule's attempt: `rpl`'s right-hand side holds the partial `replaceAtBytes` whose end is the
///   length (replaceat-end-bound, kk:t178-replaceat-end-bound), whose definedness the attempt
///   reads, so the stop names the rule.
///
/// The default-mode run of each takes the point's default (`zero`, `description`), records it
/// and does not stop; a run that steps also records [`end_pair`] at the state its rule wrote. (Moved: the point was collection-member-order, at `keys_list` and
/// `Set2List` of two items, which no run now reads, kk:t451-collection-member-order.)
#[test]
fn a_strict_stop_in_a_states_normalisation_is_the_indeterminate_open_point_halt() {
    // Each program, the point and its default, whether the stop names a rule, and the depth of
    // the stopped state: the starting state (0), the successor of `b2i`'s step (1), the state
    // `rpl` was tried on (0).
    let empty = ("bytes-to-int-empty", "zero");
    for (program, (parameter, reading), names_rule, depth) in [
        ("done(Bytes2Int(.Bytes, BE, Unsigned))", empty, false, 0),
        ("b2i()", empty, false, 1),
        ("rpl(1)", ("replaceat-end-bound", "description"), true, 0),
    ] {
        let (kore, initial) = compile(NORMALISED_OPEN_POINTS, program);
        let strict = execute_edited(
            &kore,
            &initial,
            ResultModalityOutput::PathSet,
            ExecutionStrategy::All,
            |request| request.reading_mode = ReadingModeArg::Strict,
        );
        let [leaf] = leaves(&strict).as_slice() else {
            panic!("{program}: one leaf: {strict:#}");
        };
        assert_eq!(leaf["reason"], "indeterminate", "{program}: {strict:#}");
        assert_eq!(leaf["depth"], depth, "{program}: {strict:#}");
        let cause = &leaf["cause"];
        assert_eq!(cause["kind"], "open-point", "{program}: {strict:#}");
        assert_eq!(cause["parameter"], parameter, "{program}: {strict:#}");
        assert_eq!(
            cause["rule"].is_string(),
            names_rule,
            "{program}: {strict:#}"
        );
        assert_eq!(
            !cause["term"].is_null(),
            !names_rule,
            "{program}: {strict:#}"
        );
        // A stop met while a state is simplified leaves that state simplified everywhere but at
        // the open application: the configuration's `<k>` cell holds the application the cause
        // names, unevaluated. (Moved at the starting state: its leaf was the start as written,
        // `initGeneratedTopCell` of the program, with no `<k>` cell.)
        if !names_rule {
            let state = codec::from_value(&leaf["state"]).unwrap();
            let open = codec::from_value(&cause["term"]).unwrap();
            assert!(
                holds_in_k_cell(&state, &open, false),
                "{program}: {strict:#}"
            );
        }
        assert!(readings(leaf).is_empty(), "{program}: {strict:#}");

        let default = execute(&kore, &initial, ResultModalityOutput::PathSet);
        assert!(!leaves(&default).is_empty(), "{program}: {default:#}");
        // A run that steps ends at the state its rule wrote, and records [`end_pair`] there; the
        // starting state `done(..)` is written by no rule.
        let read = [(parameter.to_owned(), reading.to_owned())];
        let expected = if program.starts_with("done(") {
            read.to_vec()
        } else {
            with_end_pair(&read)
        };
        for leaf in leaves(&default) {
            assert_ne!(leaf["reason"], "indeterminate", "{program}: {default:#}");
            assert!(leaf.get("cause").is_none(), "{program}: {default:#}");
            assert_eq!(readings(leaf), expected, "{program}: {default:#}");
        }

        let search = serde_json::to_value(
            backend(&kore)
                .search_kore(SearchRequest {
                    search_type: SearchTypeArg::All,
                    reading_mode: ReadingModeArg::Strict,
                    ..SearchRequest::new(initial.clone())
                })
                .unwrap(),
        )
        .unwrap();
        let incomplete = search["incomplete"].as_array().unwrap();
        let [entry] = incomplete.as_slice() else {
            panic!("{program}: one incomplete entry: {search:#}");
        };
        assert_eq!(entry["kind"], "indeterminate", "{program}: {search:#}");
        assert_eq!(
            entry["reason"]["kind"], "open-point",
            "{program}: {search:#}"
        );
        assert_eq!(
            entry["reason"]["parameter"], parameter,
            "{program}: {search:#}"
        );
        assert_eq!(
            entry["reason"]["rule"].is_string(),
            names_rule,
            "{program}: {search:#}"
        );
    }
}

/// Whether `pattern` holds `needle` as a subpattern of an application of the `<k>` cell
/// (`inside` says whether `pattern` is already within one).
fn holds_in_k_cell(pattern: &Pattern, needle: &Pattern, inside: bool) -> bool {
    if inside && pattern == needle {
        return true;
    }
    match pattern {
        Pattern::Application { symbol, arguments } => {
            let inside = inside || symbol.name == "Lbl'-LT-'k'-GT-'";
            arguments
                .iter()
                .any(|argument| holds_in_k_cell(argument, needle, inside))
        }
        Pattern::And { arguments, .. } | Pattern::Or { arguments, .. } => arguments
            .iter()
            .any(|argument| holds_in_k_cell(argument, needle, inside)),
        _ => false,
    }
}

const VALUES: &str = r#"
requires "substitution.md"
module MAIN
  imports INT
  imports FLOAT
  imports STRING
  imports SUBSTITUTION
  syntax Exp ::= KVar | lam(KVar, Exp) [binder] | app(Exp, Exp) | Int
  syntax Pgm ::= mixed(Float) | nan(Float) | b2s(Int) | mz(Float) | sub(Exp, Exp, KVar)
               | f2i(Float) | done(KItem)
  configuration <k> $PGM:Pgm </k>
  rule mixed(F) => done(minFloat(F, 2.0))
  rule nan(F) => done(signFloat(F /Float F))
  rule b2s(I) => done(Base2String(I, 16))
  rule mz(F) => done(minFloat(F, --Float F))
  rule sub(T, V, X) => done(T[V / X])
  rule f2i(F) => done(Float2Int(F))
endmodule
"#;

/// Values an execution computes at run time from operands the rule binds, and marks.
///
/// `sub(..)` (class fresh-name) is the run-time mark. `minFloat` marks nothing:
/// `mz(0.0)`, `minFloat(0.0, -0.0)`, the format's two zeros, is a zero whose sign the text does
/// not state, one datum of the two and no open point (kk:t814-float-max-min-zero (4)), left
/// unevaluated, no pick (moved: class signed-zero, k-rust's `-0.0`, a class since removed);
/// over two formats (kk:t821-float-max-min-formats) `mixed(0.1f)`, `minFloat(0.1f, 2.0)`, is
/// `0.1f`, the operand itself (t821 (3)), and `mixed(2.0f)`, `minFloat(2.0f, 2.0)`, two data of
/// one value, is one of the two, which the text does not name (t821 (4)), left unevaluated, no
/// pick. (Moved: `mixed(2.0f)` was marked float-destination, k-rust's binary64 operand, a class
/// since removed.)
#[test]
fn float_and_substitution_values_computed_at_run_time_are_marked() {
    assert_marked(VALUES, "mixed(2.0f)", &[]);
    assert_marked(VALUES, "mixed(0.1f)", &[]);
    assert_marked(VALUES, "mz(0.0)", &[]);
    // `0.0 /Float 0.0` is t143 float-zero-divisor, whose per-case pick at a zero dividend,
    // nan-and-negative-zero, gives a NaN no datum of which it names, a recorded reading, no
    // mark; `signFloat` of that NaN reads no literal's sign (KCore's ruling 2026-12-04), so it
    // stays unevaluated, no mark either.
    assert_marked(VALUES, "nan(0.0)", &[]);
    assert_marked(
        VALUES,
        "sub(lam(y, app(x, y)), 1, x)",
        &[mark("SUBSTITUTION.substOne", "fresh-name")],
    );
}

/// kk:t466-string-int-conversions-off-syntax, point base2string-letter-case: the case of the
/// letters `Base2String` writes is an open point, read where the result holds a digit from 10
/// up. A default-mode run takes `lowercase` (`ff` of 255 in radix 16) and records it on every
/// leaf, with no mark; a strict run stops there, taking no reading. A result of the digits 0 to
/// 9 alone (9 in radix 16) reads the same in either case: no reading of the point, no mark. Each
/// default leaf also records [`end_pair`], at the `done(..)` its rule wrote. (Moved: 255 was the
/// mark `letter-case`, a class no longer.)
#[test]
fn base2string_letter_case_is_a_recorded_reading_not_a_mark() {
    let (kore, initial) = compile(VALUES, "b2s(255)");
    for modality in MODALITIES {
        let default = execute(&kore, &initial, modality);
        assert!(!leaves(&default).is_empty(), "{modality:?}: {default:#}");
        for leaf in leaves(&default) {
            assert!(
                printed(leaf).contains(r#""ff""#),
                "{modality:?}: {default:#}"
            );
            assert_eq!(
                readings(leaf),
                with_end_pair(&[("base2string-letter-case".to_owned(), "lowercase".to_owned())]),
                "{modality:?}: {default:#}"
            );
            assert!(marks(leaf).is_empty(), "{modality:?}: {default:#}");
        }
        assert!(run_marks(&default).is_empty(), "{modality:?}: {default:#}");
    }
    let strict = execute_edited(
        &kore,
        &initial,
        ResultModalityOutput::PathSet,
        ExecutionStrategy::All,
        |request| request.reading_mode = ReadingModeArg::Strict,
    );
    let [leaf] = leaves(&strict).as_slice() else {
        panic!("one leaf: {strict:#}");
    };
    assert_eq!(leaf["reason"], "indeterminate", "{strict:#}");
    assert_eq!(leaf["cause"]["kind"], "open-point", "{strict:#}");
    assert_eq!(
        leaf["cause"]["parameter"], "base2string-letter-case",
        "{strict:#}"
    );
    assert!(readings(leaf).is_empty(), "{strict:#}");
    let (kore, initial) = compile(VALUES, "b2s(9)");
    for modality in MODALITIES {
        let result = execute(&kore, &initial, modality);
        assert!(!leaves(&result).is_empty(), "{modality:?}: {result:#}");
        for leaf in leaves(&result) {
            assert_eq!(readings(leaf), end_pair(), "{modality:?}: {result:#}");
            assert!(marks(leaf).is_empty(), "{modality:?}: {result:#}");
        }
    }
}

/// A mark names its registry row on the wire (`registry_rows::chosen_row`): each leaf's
/// `implementation-chosen-value` diagnostic and each entry of the result's list carry `row`
/// beside `hook` and `class`. The contrast, a run that reads no open value, carries no mark and
/// so no row.
#[test]
fn a_mark_names_its_registry_row_and_an_unmarked_run_names_none() {
    let rows = |entries: Vec<&Value>| {
        entries
            .into_iter()
            .map(|entry| entry["row"].clone())
            .collect::<Vec<_>>()
    };
    for (program, row) in [
        // `Float2Int` at a tie, "rounds to the nearest integer" naming two there and no tie
        // rule, is the class float-rounding, whose row is float-rounding (pending). (Moved from
        // `mz(0.0)`, class signed-zero, since removed: kk:t814-float-max-min-zero (4) leaves
        // no point there.)
        ("f2i(2.5)", "float-rounding"),
        // `substOne` under a binder is the class fresh-name, whose row is fresh-name. (Moved
        // from `mixed(2.0f)`, class float-destination, since removed: kk:t821-float-max-min-
        // formats (4) leaves no point there.)
        ("sub(lam(y, app(x, y)), 1, x)", "fresh-name"),
    ] {
        let (kore, initial) = compile(VALUES, program);
        let result = execute(&kore, &initial, ResultModalityOutput::PathSet);
        let leaf_marks = leaves(&result)
            .iter()
            .flat_map(|leaf| leaf["diagnostics"].as_array().into_iter().flatten())
            .filter(|diagnostic| diagnostic["kind"] == "implementation-chosen-value")
            .collect::<Vec<_>>();
        assert!(!leaf_marks.is_empty(), "{program}: {result:#}");
        assert!(
            rows(leaf_marks).iter().all(|found| *found == row),
            "{program}: {result:#}"
        );
        let listed = result["implementationChosenValues"]
            .as_array()
            .unwrap()
            .iter()
            .collect::<Vec<_>>();
        assert_eq!(rows(listed), [row], "{program}: {result:#}");
    }
    let (kore, initial) = compile(VALUES, "b2s(9)");
    let unmarked = execute(&kore, &initial, ResultModalityOutput::PathSet);
    assert!(!leaves(&unmarked).is_empty(), "{unmarked:#}");
    for leaf in leaves(&unmarked) {
        assert!(
            leaf["diagnostics"]
                .as_array()
                .into_iter()
                .flatten()
                .all(|diagnostic| diagnostic.get("row").is_none()),
            "{unmarked:#}"
        );
    }
    assert!(
        unmarked.get("implementationChosenValues").is_none(),
        "{unmarked:#}"
    );
}

/// GAP K1: the values `domains.md` and `krypto.md` leave open beyond the classes above, each
/// beside a determined neighbour. A Float conversion or root the text names no rounding for
/// (`float-rounding`: an inexact `Int2Float`, `Int2Float` of 0, an inexact `roundFloat`,
/// `Float2Int` at a tie, an inexact root of a positive value), a value outside a described domain
/// (`outside-domain`: a root of a negative value, `floorFloat` of a non-integer rounding to a
/// zero, the ECDSA failure values, a BN128 sum of a non-point). A hex output and a BN128 value on
/// points are determined (AM-2 and AM-3 of `docs/amendments.md`) and unmarked; a byte conversion
/// is the value the settled kk:t461-bytes-string-char-map states (latin1), and unmarked too.
///
/// GAP A2: the inexact and zero `Int2Float`, the inexact `roundFloat` and root and `floorFloat`
/// to a zero are IEEE 754's (`docs/amendments.md`, AM-4 to AM-6), so they are unmarked; the
/// `Float2Int` tie and the root of a negative value stay marked.
///
/// GAP A3: in a positive degree, the root of a NaN, of a zero or an infinity but `-0.0` and
/// `-Infinity` in an even degree, and an odd root of a negative value are IEEE 754's `rootn`
/// (`docs/amendments.md`, AM-11), so they are unmarked; an even root of a negative value or of
/// `-0.0`, and a degree of 0 or below, stay marked.
const GAP_VALUES: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  imports STRING
  imports BYTES
  syntax G1Point ::= g1(Int, Int)
  syntax String ::= Keccak256(Bytes) [function, hook(KRYPTO.keccak256)]
                  | ECDSAPubKey(Bytes) [function, hook(KRYPTO.ecdsaPubKey)]
  syntax Bytes ::= Keccak256raw(Bytes) [function, hook(KRYPTO.keccak256raw)]
                 | ECDSARecover(Bytes, Int, Bytes, Bytes) [function, hook(KRYPTO.ecdsaRecover)]
  syntax G1Point ::= BN128Add(G1Point, G1Point) [function, hook(KRYPTO.bn128add)]
  syntax Bool ::= isValidPoint(G1Point) [function, hook(KRYPTO.bn128valid)]
  syntax Pgm ::= i2f(Int) | rnd(Float) | f2i(Float) | rt(Float, Int) | fl(Float) | s2b(String)
               | b2s(Bytes) | kec(Bytes) | kraw(Bytes) | pub(Bytes) | rec(Int) | add(Int, Int)
               | valid(Int, Int) | done(KItem)
  configuration <k> $PGM:Pgm </k>
  rule i2f(I) => done(Int2Float(I, 24, 8))
  rule rnd(F) => done(roundFloat(F, 24, 8))
  rule f2i(F) => done(Float2Int(F))
  rule rt(F, N) => done(rootFloat(F, N))
  rule fl(F) => done(floorFloat(F))
  rule s2b(S) => done(String2Bytes(S))
  rule b2s(B) => done(Bytes2String(B))
  rule kec(B) => done(Keccak256(B))
  rule kraw(B) => done(Keccak256raw(B))
  rule pub(B) => done(ECDSAPubKey(B))
  rule rec(V) => done(ECDSARecover(b"", V, b"", b""))
  rule add(X, Y) => done(BN128Add(g1(0, 0), g1(X, Y)))
  rule valid(X, Y) => done(isValidPoint(g1(X, Y)))
endmodule
"#;

/// The settled kk:t461-bytes-string-char-map states `String2Bytes` of a string whose code points
/// are each at most U+00FF and `Bytes2String` of every `Bytes` (latin1), so a run of either
/// reading mode, in both modalities, gives those values (the state of the run that writes the
/// value itself), records no reading of the row, carries no mark and does not stop there. Of a
/// string holding a code point above U+00FF the entry names no value: in both modes the
/// application is left unevaluated, the hook is on the result's `unsupportedHooks`, and no
/// reading of the row is recorded. Every run ends at the `done(..)` its rule wrote: a default run
/// records [`end_pair`] there and a strict run halts at its count ([`assert_stops_at_end_count`];
/// moved: both modes ended there unrecorded).
/// (Moved: while the entry was open a default run took and recorded the reading `latin1` of
/// KCore's row bytes-string-char-map, and a strict run stopped there.)
#[test]
fn the_byte_conversions_are_the_settled_map_in_every_mode() {
    let run = |program: &str, modality, mode| {
        let (kore, initial) = compile(GAP_VALUES, program);
        execute_edited(
            &kore,
            &initial,
            modality,
            ExecutionStrategy::All,
            |request| request.reading_mode = mode,
        )
    };
    let states = |result: &Value| {
        leaves(result)
            .iter()
            .map(|leaf| leaf["state"].clone())
            .collect::<Vec<_>>()
    };
    let unsupported = |result: &Value| {
        result["unsupportedHooks"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|entry| entry["hook"].as_str().unwrap().to_owned())
            .collect::<Vec<_>>()
    };
    // Each run ends at the `done(..)` its rule wrote: a default run records [`end_pair`] alone
    // there, a strict run halts at its count.
    let assert_end = |leaf: &Value, mode: ReadingModeArg, context: &str| match mode {
        ReadingModeArg::Default => {
            assert_ne!(leaf["reason"], "indeterminate", "{context}");
            assert_eq!(readings(leaf), end_pair(), "{context}");
        }
        ReadingModeArg::Strict => assert_stops_at_end_count(leaf, context),
    };
    for modality in MODALITIES {
        for mode in [ReadingModeArg::Default, ReadingModeArg::Strict] {
            for (program, value) in [
                (r#"s2b("a\xe9\xff")"#, r#"done(b"a\xe9\xff")"#),
                (r#"b2s(b"a\xc3\xa9\xff")"#, r#"done("a\xc3\xa9\xff")"#),
            ] {
                let result = run(program, modality, mode);
                let context = format!("{program} {modality:?} {mode:?}: {result:#}");
                assert!(!leaves(&result).is_empty(), "{context}");
                assert_eq!(
                    states(&result),
                    states(&run(value, modality, mode)),
                    "{context}"
                );
                for leaf in leaves(&result) {
                    assert_end(leaf, mode, &context);
                    assert!(marks(leaf).is_empty(), "{context}");
                }
                assert!(unsupported(&result).is_empty(), "{context}");
            }
            let result = run(r#"s2b("aĀ")"#, modality, mode);
            let context = format!("{modality:?} {mode:?}: {result:#}");
            assert!(!leaves(&result).is_empty(), "{context}");
            for leaf in leaves(&result) {
                assert_end(leaf, mode, &context);
            }
            assert_eq!(unsupported(&result), ["BYTES.string2bytes"], "{context}");
        }
    }
}

#[test]
fn only_open_conversion_root_and_crypto_values_are_marked_at_run_time() {
    let rounding = |hook: &str| [mark(hook, "float-rounding")];
    let outside = |hook: &str| [mark(hook, "outside-domain")];
    assert_marked(GAP_VALUES, "i2f(16777217)", &[]);
    assert_marked(GAP_VALUES, "i2f(0)", &[]);
    assert_marked(GAP_VALUES, "i2f(3)", &[]);
    assert_marked(GAP_VALUES, "rnd(0.1)", &[]);
    assert_marked(GAP_VALUES, "rnd(0.5)", &[]);
    assert_marked(GAP_VALUES, "f2i(2.5)", &rounding("FLOAT.float2int"));
    assert_marked(GAP_VALUES, "f2i(2.4)", &[]);
    assert_marked(GAP_VALUES, "rt(2.0, 2)", &[]);
    assert_marked(GAP_VALUES, "rt(4.0, 2)", &[]);
    // Moved: `rt(-4.0, 2)` and `rt(4.0, 0)` were marked `outside-domain`, rootn's NaN taken as
    // a chosen value. kk:t819-float-root-off-domain (4), (6) states no value there, so the
    // evaluator gives none (withheld, nothing recorded) and no chosen value is taken, no mark.
    // `rt(-0.0, 2)`, an even root of a zero, still gives the zero path's value and its mark.
    assert_marked(GAP_VALUES, "rt(-4.0, 2)", &[]);
    assert_marked(GAP_VALUES, "rt(-0.0, 2)", &outside("FLOAT.root"));
    assert_marked(GAP_VALUES, "rt(4.0, 0)", &[]);
    assert_marked(GAP_VALUES, "rt(-8.0, 3)", &[]);
    assert_marked(GAP_VALUES, "rt(0.0, 2)", &[]);
    assert_marked(GAP_VALUES, "rt(NaN, 2)", &[]);
    assert_marked(GAP_VALUES, "rt(-Infinity, 3)", &[]);
    assert_marked(GAP_VALUES, "fl(0.5)", &[]);
    assert_marked(GAP_VALUES, "fl(-0.5)", &[]);
    assert_marked(GAP_VALUES, "fl(1.5)", &[]);
    assert_marked(GAP_VALUES, r#"s2b("a\xe9")"#, &[]);
    assert_marked(GAP_VALUES, r#"b2s(b"a\xe9")"#, &[]);
    assert_marked(GAP_VALUES, r#"kec(b"")"#, &[]);
    assert_marked(GAP_VALUES, r#"kraw(b"")"#, &[]);
    assert_marked(GAP_VALUES, r#"pub(b"")"#, &outside("KRYPTO.ecdsaPubKey"));
    assert_marked(
        GAP_VALUES,
        r#"pub(b"0123456789abcdef0123456789abcdef")"#,
        &[],
    );
    assert_marked(GAP_VALUES, "rec(29)", &outside("KRYPTO.ecdsaRecover"));
    assert_marked(GAP_VALUES, "add(1, 2)", &[]);
    // A non-point, which the description of the sum does not cover: k-rust's `\bottom` marks the
    // undefined step.
    assert_marked(GAP_VALUES, "add(1, 3)", &outside("KRYPTO.bn128add"));
    assert_marked(GAP_VALUES, "valid(1, 3)", &[]);
    assert_marked(GAP_VALUES, "valid(1, 2)", &[]);
}

const DISCARDED_GAP: &str = r#"
module MAIN
  imports INT
  imports BOOL
  imports STRING
  imports BYTES
  imports K-EQUAL
  syntax G1Point ::= g1(Int, Int)
  syntax Bytes ::= ECDSARecover(Bytes, Int, Bytes, Bytes) [function, hook(KRYPTO.ecdsaRecover)]
  syntax G1Point ::= BN128Add(G1Point, G1Point) [function, hook(KRYPTO.bn128add)]
  syntax Pgm ::= zr(Int) | zb(Int, Int) | zs(String) | done(KItem)
  configuration <k> $PGM:Pgm </k>
  rule zr(V) => done(#if true #then 1 #else lengthBytes(ECDSARecover(b"", V, b"", b"")) #fi)
  rule zb(X, Y) => done(#if true #then g1(0, 0) #else BN128Add(g1(0, 0), g1(X, Y)) #fi)
  rule zs(S) => done(#if true #then 1 #else lengthBytes(String2Bytes(S)) #fi)
endmodule
"#;

/// The operand a decided `#if` discards is only checked for definedness (a `suspend`ed
/// evaluation). At a partial symbol the definedness of an `outside-domain` outcome is itself
/// k-rust's pick: `\bottom` and every value of the sort are models of the failed recovery
/// (k-rust's value is the empty `Bytes`) and of a BN128 sum of a non-point (k-rust's `\bottom`).
/// Where k-rust's outcome is a value, the leaf's result rests on the pick that the operand is
/// defined, so it is marked (`zr(29)`); where it is `\bottom` (`zb(1, 3)`), the `#if` is
/// undefined, the step is undefined and its leaf, the unstepped state, is marked. The controls
/// are determined: a BN128 sum of points (`zb(1, 2)`, AM-3) and the `total` `String2Bytes`
/// (a value at every string, its declaration's), whose operands are defined in every
/// model, so the leaf is unmarked.
#[test]
fn a_discarded_operand_whose_definedness_is_an_outcome_k_rust_picks_is_marked() {
    assert_marked(
        DISCARDED_GAP,
        "zr(29)",
        &[mark("KRYPTO.ecdsaRecover", "outside-domain")],
    );
    assert_marked(DISCARDED_GAP, "zb(1, 2)", &[]);
    assert_marked(
        DISCARDED_GAP,
        "zb(1, 3)",
        &[mark("KRYPTO.bn128add", "outside-domain")],
    );
    assert_marked(DISCARDED_GAP, r#"zs("a")"#, &[]);
}

const OUTSIDE_BOTTOM: &str = r#"
module MAIN
  imports INT
  imports BOOL
  imports STRING
  imports BYTES
  imports LIST
  imports MAP
  imports K-EQUAL
  syntax Int ::= String2PInt(String) [function, hook(STRING.string2token)]
  syntax Pgm ::= upd(Int) | rng(Int) | ul(Int) | ord(String) | s2i(String) | s2b(String, Int)
               | b2s(Int, Int) | dec(Bytes) | tok(String) | get(Int) | make(Int) | chr(Int)
               | pow(Int) | "cho" | div(Int) | skip(Int) | st(Int, Int, List) | rpl(Int)
               | "b2i" | done(KItem)
  configuration <k> $PGM:Pgm </k>
  rule upd(I) => done(ListItem(1) [ I <- 0 ])
  rule rng(I) => done(range(ListItem(1), I, 0))
  rule ul(I) => done(updateList(ListItem(1), I, ListItem(0)))
  rule ord(S) => done(ordChar(S))
  rule s2i(S) => done(String2Int(S))
  rule s2b(S, B) => done(String2Base(S, B))
  rule b2s(I, B) => done(Base2String(I, B))
  rule dec(B) => done(decodeBytes("UTF-8", B))
  rule tok(S) => done(String2PInt(S))
  rule get(I) => done(ListItem(1) [ I ])
  rule make(N) => done(makeList(N, 0))
  rule chr(N) => done(chrChar(N))
  rule pow(E) => done(2 ^Int E)
  rule cho => done(choice(.Map))
  rule div(N) => done(1 /Int N)
  rule skip(I) => done(#if true #then 1 #else size(ListItem(1) [ I <- 0 ]) #fi)
  rule st(I, V, _ [ I <- V ]) => done(0)
  rule rpl(I) => done(replaceAtBytes(b"\x01\x02\x03", I, b"\x00\x00"))
  rule b2i => done(Bytes2Int(.Bytes, BE, Unsigned))
endmodule
"#;

/// A partial hook outside the inputs its description covers has no value the text gives and
/// does not exclude one: `\bottom` and every value of its sort are models (class
/// `outside-domain`). k-rust's answer there is `\bottom`, which an execution takes and marks, so
/// the step that writes it is undefined and its leaf, the unstepped state, carries the mark; an
/// operand a decided `#if` discards is checked for definedness only, which is the pick itself, so
/// it marks too (`skip(5)`). In range every hook is determined and unmarked. Where the text
/// states the undefinedness (`/Int` by zero), `\bottom` is determined and unmarked, and so are
/// the open points a default-mode run reads (`chrChar` of a non-code-point, `ordChar` off one
/// code point, `choice` of the empty map, a negative power of 2, `L[I]` past the end, `makeList`
/// of a negative length), which record a reading instead. A rule
/// whose left-hand side matches a list update (`st`) applies to a list that holds the value at
/// the index (`st(0, 1, ListItem(1))`, unmarked); its match against any other list fails only
/// because k-rust's update outside the indices of a shorter base list is `\bottom`, a pick
/// (`st(0, 2, ..)`, `st(5, 0, ..)`, marked): the update of no base list at one of its indices is
/// that list.
///
/// The `LIST` operations off their range (`upd`, `rng`, `ul`, `skip`, `st` and `get` past the
/// end, `make` of a negative length) and a negative power are no class: they are the open points
/// list-off-range (kk:t356-list-off-range) and int-pow-negative (kk:t202-int-pow-negative),
/// whose policy's `no-value` a default-mode run takes and records as a reading, never as a mark
/// (`the_list_and_power_points_are_readings_not_marks`). Moved: `decodeBytes` off its encoding
/// (`dec(b"\xff")`) was this definition's marked `outside-domain` case; it is the point of
/// kk:t541-decodebytes-ill-formed at every declaration, a reading (cause: DECPART), so no
/// program here is marked now (`DISCARDED_GAP`'s `BN128Add` keeps a marked `outside-domain`
/// case).
#[test]
fn a_bottom_outside_a_described_domain_is_marked_and_a_determined_one_is_not() {
    for read in ["upd(5)", "upd(-1)", "rng(2)", "rng(-1)", "ul(1)", "ul(-1)"] {
        assert_marked(OUTSIDE_BOTTOM, read, &[]);
    }
    assert_marked(OUTSIDE_BOTTOM, "upd(0)", &[]);
    assert_marked(OUTSIDE_BOTTOM, "rng(1)", &[]);
    assert_marked(OUTSIDE_BOTTOM, "ul(0)", &[]);
    // Moved: `ordChar("ab")` has no value (kk:t174-chr-off-range, settled), no longer an
    // `outside-domain` mark, and since CHRROWS no reading of a row either
    // (`the_registered_hook_points_are_readings_not_marks`).
    assert_marked(OUTSIDE_BOTTOM, r#"ord("ab")"#, &[]);
    assert_marked(OUTSIDE_BOTTOM, r#"ord("a")"#, &[]);
    // Moved: `String2Int("x")`, `String2Base("12", 2)`, `String2Base("1", 37)` and
    // `Base2String(1, 1)` were `outside-domain` marks; off the domains their sentences state
    // they have no value in every model (kk:t466-string-int-conversions-off-syntax,
    // kk:t173-string2base-sign, settled), a determined `\bottom`, unmarked as `div(0)` is.
    // `Base2String(-5, 2)` is the signed numeral (t466 (7)), unmarked.
    for settled in [
        r#"s2i("x")"#,
        r#"s2b("12", 2)"#,
        r#"s2b("1", 37)"#,
        "b2s(1, 1)",
    ] {
        assert_marked(OUTSIDE_BOTTOM, settled, &[]);
    }
    assert_marked(OUTSIDE_BOTTOM, r#"s2i("-7")"#, &[]);
    assert_marked(OUTSIDE_BOTTOM, r#"s2b("ff", 16)"#, &[]);
    assert_marked(OUTSIDE_BOTTOM, "b2s(9, 10)", &[]);
    assert_marked(OUTSIDE_BOTTOM, "b2s(-5, 2)", &[]);
    // Moved: `decodeBytes("UTF-8", b"\xff")` was an `outside-domain` mark; at this partial
    // `decodeBytes` too it is the point of kk:t541-decodebytes-ill-formed, a reading, no mark
    // (`the_registered_hook_points_are_readings_not_marks`; cause: DECPART).
    assert_marked(OUTSIDE_BOTTOM, r#"dec(b"\xff")"#, &[]);
    assert_marked(OUTSIDE_BOTTOM, r#"dec(b"a")"#, &[]);
    // Moved: a partial `String2Token` of a text naming no element of its hooked sort is the open
    // point string-to-token-no-element (kk:t529-string2token-hooked-sort), a reading, no longer
    // an `outside-domain` mark (`a_string_to_token_of_no_element_is_a_reading_not_a_mark`).
    assert_marked(OUTSIDE_BOTTOM, r#"tok("x")"#, &[]);
    assert_marked(OUTSIDE_BOTTOM, r#"tok("7")"#, &[]);
    assert_marked(OUTSIDE_BOTTOM, "skip(5)", &[]);
    assert_marked(OUTSIDE_BOTTOM, "skip(0)", &[]);
    assert_marked(OUTSIDE_BOTTOM, "st(0, 1, ListItem(1))", &[]);
    assert_marked(OUTSIDE_BOTTOM, "st(0, 2, ListItem(1))", &[]);
    assert_marked(OUTSIDE_BOTTOM, "st(5, 0, ListItem(1))", &[]);
    // `replaceAtBytes(B, I, S)` is `#False` where `I + lengthBytes(S)` "is not a valid index".
    // Moved: a negative `I` whose end is an index (`rpl(-1)`) is the open point
    // bytes-negative-start (kk:t447-replaceat-memset-negative-start), whose default `no-value` a
    // default-mode run records as a parameter reading, no implementation-chosen mark, no longer
    // an `outside-domain` `\bottom` (moved again: it was refused as unsupported while the entry
    // had no registry row, then stopped in both modes while undecided); where `I + lengthBytes(S)` is the
    // length of `B` (`rpl(1)`) it is the open point replaceat-end-bound
    // (kk:t178-replaceat-end-bound), a reading, no longer AM-7's determined value. Neither is
    // marked. Below 0 or above the length the `#False` is stated (`rpl(-3)`, `rpl(2)`).
    assert_marked(OUTSIDE_BOTTOM, "rpl(-1)", &[]);
    assert_marked(OUTSIDE_BOTTOM, "rpl(1)", &[]);
    assert_marked(OUTSIDE_BOTTOM, "rpl(0)", &[]);
    for determined in [
        "get(5)", "make(-1)", "chr(-1)", "pow(-1)", "cho", "div(0)", "rpl(2)", "rpl(-3)",
    ] {
        assert_marked(OUTSIDE_BOTTOM, determined, &[]);
    }
}

const OUTSIDE_STRING: &str = r#"
module MAIN
  imports INT
  imports STRING
  syntax Pgm ::= sub(Int, Int) | fnd(String, Int) | rfnd(String, Int) | fch(String, Int)
               | done(KItem)
  configuration <k> $PGM:Pgm </k>
  rule sub(I, J) => done(substrString("abc", I, J))
  rule fnd(N, I) => done(findString("abc", N, I))
  rule rfnd(N, I) => done(rfindString("abc", N, I))
  rule fch(N, I) => done(findChar("abc", N, I))
endmodule
"#;

/// No `STRING` search or substring value is marked: each edge is determined or an open point of
/// KCore's registry, read and recorded, no class. `rfindString` from a negative start is
/// rfind-below-zero, of default `bound-at-or-before`, recorded (`rfnd("a", -1)`); past the end,
/// and wherever the last occurrence at or before the start and the last at or after it differ,
/// it is rfind-direction, whose default `at-or-before` gives the former, recorded
/// (`rfnd("a", 4)`); `""` at the end is search-at-length, of default `occurs-at-length`
/// (`rfnd("", 3)`, `fnd("", 3)`).
/// None of `substrString`'s pairs is marked: the empty ranges at 0 and at the length are fixed
/// by `domains.md`'s own `replaceFirst` rule (STRING-COMMON) (`sub(0, 0)`, `sub(3, 3)`), a
/// nonempty range inside the string is described (`sub(1, 2)`), and every other pair is an open
/// point of KCore's registry, read and recorded, no class (`sub(1, 1)`, `sub(2, 2)`, `sub(2,
/// 1)`, `sub(-1, 2)`, `sub(0, 5)`). Nor is `findString` off the haystack: past the end it is -1
/// with no reading, since no occurrence starts there (`fnd("a", 4)`), and below 0 it searches
/// from 0, with no reading either (kk:t184-find-negative-index, settled) (`fnd("a", -1)`).
/// `findChar` has no evaluator: its prelude equations search
/// each needle with `findString` from the same start, so a negative start reaches
/// that search there (`fch("a", -1)`), and go on with `substrString(NEEDLES, 1,
/// lengthString(NEEDLES))`, the empty range at the length for the last needle, which is fixed
/// (`fch("a", 0)`).
///
/// Moved: `sub(1, 1)` and `sub(2, 2)` were k-rust's `""`, marked `outside-domain` (cause: KCore's
/// row substr-empty-range-inside, kk:t171-substr-empty-range, default `empty-range`, a reading
/// recorded); `fnd("a", 4)` was marked (cause: KCore's row find-past-end,
/// kk:t172-find-out-of-range, a reading recorded; its default, `rest` for a while, is
/// `not-found` again, which marks nothing either); `fnd("a", -1)` and `fch("a", -1)` were marked at
/// `STRING.find` (cause: KCore's row find-negative-index, kk:t184-find-negative-index, default
/// `rest`); `rfnd("a", -1)` and `rfnd("a", 4)` were marked `outside-domain` at `STRING.rfind`
/// (causes: KCore's rows rfind-below-zero, kk:t494-rfind-out-of-range, a departure decided
/// `rest`, and rfind-direction, kk:t245-rfind-direction, default `at-or-before`, recorded).
/// Moved again (cause: KCore's rel51): find-negative-index is no row, its entry settled at the
/// search from 0, and rfind-below-zero's and search-at-length's defaults are the values krust
/// gave as its picks; none marks anything.
#[test]
fn a_string_value_outside_its_description_is_marked() {
    for unmarked in [
        r#"rfnd("a", -1)"#,
        r#"rfnd("a", 4)"#,
        "sub(0, 0)",
        "sub(3, 3)",
        r#"fch("a", 0)"#,
        "sub(1, 2)",
        "sub(2, 1)",
        "sub(1, 1)",
        "sub(2, 2)",
        "sub(-1, 2)",
        "sub(0, 5)",
        r#"fnd("", 3)"#,
        r#"fnd("c", 1)"#,
        r#"fnd("a", 4)"#,
        r#"fnd("a", -1)"#,
        r#"fch("a", -1)"#,
        r#"rfnd("", 3)"#,
        r#"rfnd("a", 2)"#,
    ] {
        assert_marked(OUTSIDE_STRING, unmarked, &[]);
    }
}

/// The mark the tests of the mark machinery below read: `Float2Int` of a tie, which the text
/// rounds to no named integer (`float-rounding`) and k-rust rounds to the even one, 2.5 to 2 and
/// 3.5 to 4. (Moved: they read the letter case of `Base2String`, the mark `letter-case`, now the
/// open point base2string-letter-case, and before that the listing order of `keys_list`, the
/// mark `order`, now the open point collection-member-order; both are recorded readings and mark
/// nothing.)
fn tie() -> Mark {
    mark("FLOAT.float2int", "float-rounding")
}

const CONDITIONS: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  syntax Int ::= f(Float) [function]
  rule f(F) => Float2Int(F)
  syntax Pgm ::= r(Float) | q(Float) | a(Int) | b(Int)
  configuration <k> $PGM:Pgm </k>
  rule r(F) => a(1) requires Float2Int(F) ==Int 2
  rule r(_) => b(2) [owise]
  rule q(F) => a(1) requires f(F) >Int 0
  rule q(_) => b(2) [owise]
endmodule
"#;

/// The attempt of `r`'s first rule reads the tie's rounding whether or not it applies: when its
/// condition is false the owise rule fires, and in another model the condition may hold.
#[test]
fn a_condition_that_read_an_open_value_marks_the_leaf_whether_or_not_the_rule_applied() {
    let case = [tie()];
    // k-rust rounds 2.5 to 2: the condition holds, `a`.
    assert_marked(CONDITIONS, "r(2.5)", &case);
    // 3.5 is 4: the condition is false and the owise rule gives `b`; rounded down it holds.
    assert_marked(CONDITIONS, "r(3.5)", &case);
    let (kore, initial) = compile(CONDITIONS, "r(3.5)");
    let result = execute(&kore, &initial, ResultModalityOutput::PathSet);
    leaf_with(&result, "Lblb'LPar");
    // An equation reached only inside a `requires` marks too.
    assert_marked(CONDITIONS, "q(2.5)", &case);
}

const CANDIDATES: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  syntax Int ::= t(Float) [function, total]
  rule t(F) => 1 /Int (Float2Int(F) -Int 2)
  syntax Pgm ::= s(Float) | v(Float) | w(Float) | x(KItem) | y(Int)
  configuration <k> $PGM:Pgm </k>
  rule s(F) => x(Float2Int(F))
  rule s(_) => y(1)
  // The right-hand side reads Float2Int and is undefined where k-rust rounds the tie 2.5 to 2;
  // the sibling is defined everywhere, so the candidate leaves no leaf.
  rule v(F) => x(1 /Int (Float2Int(F) -Int 2))
  rule v(_) => y(1)
  // The same through a function declared total, which only the successor's normalization shows
  // undefined.
  rule w(F) => x(t(F))
  rule w(_) => y(1)
endmodule
"#;

/// Under `path-set` the leaf of the candidate whose right-hand side read the tie's rounding
/// carries the mark and its sibling's does not: the sibling's leaf is a leaf in every model.
#[test]
fn only_the_candidate_whose_right_hand_side_read_an_open_value_is_marked() {
    let (kore, initial) = compile(CANDIDATES, "s(2.5)");
    for modality in MODALITIES {
        let result = execute(&kore, &initial, modality);
        assert_eq!(leaves(&result).len(), 2, "{result:#}");
        assert_eq!(
            marks(leaf_with(&result, "Lblx'LPar")),
            BTreeSet::from([tie()]),
            "{modality:?}: {result:#}"
        );
        assert_eq!(
            marks(leaf_with(&result, "Lbly'LPar")),
            BTreeSet::new(),
            "{modality:?}: {result:#}"
        );
        assert_eq!(run_marks(&result), [tie()]);
    }
}

/// Under the sequential strategy the instances on which a candidate is undefined go to the
/// candidates after it, so whether `y` is taken rests on the first candidate's own work: the
/// step notes the facts of an undefined alternative (`v`, in `apply`) and of a candidate it
/// rejects after normalizing it (`w`, a function trusted as total) again on the state's path,
/// and the `y` leaf carries the mark.
#[test]
fn under_the_sequential_strategy_a_rejected_candidates_mark_is_on_the_leaf_taken_after_it() {
    for program in ["v(2.5)", "w(2.5)"] {
        let (kore, initial) = compile(CANDIDATES, program);
        for modality in MODALITIES {
            let result = execute_with(&kore, &initial, modality, ExecutionStrategy::Any);
            let context = format!("{program}, {modality:?}: {result:#}");
            assert_eq!(leaves(&result).len(), 1, "{context}");
            assert_eq!(
                marks(leaf_with(&result, "Lbly'LPar")),
                BTreeSet::from([tie()]),
                "{context}"
            );
            assert_eq!(run_marks(&result), [tie()], "{context}");
        }
    }
}

/// A candidate that read an open value and vanished (its instances are its defined sibling's)
/// leaves no leaf, but in another model it may give one: the result's list names its mark.
#[test]
fn a_vanished_candidates_mark_is_on_the_result_list_and_on_no_leaf() {
    for program in ["v(2.5)", "w(2.5)"] {
        let (kore, initial) = compile(CANDIDATES, program);
        for modality in MODALITIES {
            let result = execute(&kore, &initial, modality);
            let context = format!("{program}, {modality:?}: {result:#}");
            assert_eq!(leaves(&result).len(), 1, "{context}");
            leaf_with(&result, "Lbly'LPar");
            assert_eq!(marks(&leaves(&result)[0]), BTreeSet::new(), "{context}");
            assert_eq!(run_marks(&result), [tie()], "{context}");
        }
    }
}

const DIAMOND: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  syntax Pgm ::= a(Float) | b(Float) | c(Float) | d(Float) | e(Int)
  configuration <k> $PGM:Pgm </k>
  rule [ab]: a(F) => b(F)
  rule [ac]: a(F) => c(F)
  rule [bd]: b(F) => d(F)
  rule [cd]: c(F) => d(F) requires Float2Int(F) >Int 0
  rule [de]: d(_) => e(1 /Int 0)
endmodule
"#;

/// The diamond `a -> b -> d`, `a -> c -> d` whose `d` step is undefined, with only the `c` path
/// reading an open value. Under `state-set` the `d` reached through `c` is merged into the one
/// reached through `b` as in an unmarked run (a mark never blocks a merge): one `trivial` leaf,
/// the same work, and the mark on the result's list. Under `path-set` exactly the leaf of the `c`
/// path is marked.
#[test]
fn a_mark_never_blocks_a_state_set_merge_and_reaches_the_result_list() {
    let (kore, initial) = compile(DIAMOND, "a(2.5)");
    let case = tie();
    let state_set = execute(&kore, &initial, ResultModalityOutput::StateSet);
    // The result of main 9906372f8, where nothing marks: one leaf, five states visited and four expanded (the merged arrival is visited, not expanded).
    assert_eq!(leaves(&state_set).len(), 1, "{state_set:#}");
    assert_eq!(leaves(&state_set)[0]["reason"], "trivial", "{state_set:#}");
    assert_eq!(state_set["work"], 5, "{state_set:#}");
    assert_eq!(state_set["expanded"], 4, "{state_set:#}");
    assert_eq!(run_marks(&state_set), std::slice::from_ref(&case));
    let path_set = execute(&kore, &initial, ResultModalityOutput::PathSet);
    assert_eq!(leaves(&path_set).len(), 2, "{path_set:#}");
    for leaf in leaves(&path_set) {
        let through_c = leaf["trace"]
            .as_array()
            .unwrap()
            .iter()
            .any(|entry| entry["label"] == "MAIN.cd");
        let expected = if through_c {
            BTreeSet::from([case.clone()])
        } else {
            BTreeSet::new()
        };
        assert_eq!(marks(leaf), expected, "{leaf:#}");
    }
    assert_eq!(run_marks(&path_set), [case]);
}

const DISCARDED: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  imports BOOL
  imports K-EQUAL
  syntax G1Point ::= g1(Int, Int)
  syntax G1Point ::= BN128Add(G1Point, G1Point) [function, hook(KRYPTO.bn128add)]
  syntax Int ::= px(G1Point) [function]
  rule px(g1(X, _)) => X
  syntax Pgm ::= s(G1Point) | p(Int, G1Point) | tie2(Float) | done(Int)
  configuration <k> $PGM:Pgm </k>
  rule s(P) => p(1, P)
  rule s(P) => p(2, P)
  rule s(P) => p(3, P)
  rule p(N, P) => done(#if true #then N #else px(BN128Add(g1(0, 0), P)) #fi)
  rule tie2(F) => done(#if true #then 1 #else Float2Int(F) +Int 1 #fi)
endmodule
"#;

/// The operand a decided `#if` discards is only checked for definedness. `Float2Int` of a tie
/// has a value however the tie rounds, so the definedness of `Float2Int(2.5)` is the same in
/// every model: no mark. (Moved: the operand was `lengthString(Base2String(10, 16))`, of a
/// class no longer, and before that `size(keys_list(M))`.)
#[test]
fn a_discarded_operand_whose_definedness_cannot_depend_on_the_value_is_not_marked() {
    assert_marked(DISCARDED, "tie2(2.5)", &[]);
}

/// Here the discarded operand's definedness depends on the outcome k-rust picks: the BN128 sum
/// of a point and `g1(1, 3)`, which is no curve point, is `\bottom` in k-rust's model
/// (`outside-domain`, a partial symbol), so the `#if` is undefined and no `p` step applies, while
/// a model giving the sum a value takes the step to `done(N)`. Three paths read the same
/// application, whose argument is the same point node, the later ones through the deferred hook
/// memo, and every leaf (each path's `p`) is marked. (Moved: the operand read the listing of
/// `keys_list`, the mark `order`, now the open point collection-member-order,
/// kk:t451-collection-member-order; a hook of domain-value arguments such as `Base2String` is
/// never kept by the memo.)
#[test]
fn a_discarded_operand_whose_definedness_depends_on_the_value_marks_every_path_through_the_memo() {
    let (kore, initial) = compile(DISCARDED, "s(g1(1, 3))");
    for modality in MODALITIES {
        let result = execute(&kore, &initial, modality);
        assert_eq!(leaves(&result).len(), 3, "{result:#}");
        for leaf in leaves(&result) {
            assert_eq!(
                marks(leaf),
                BTreeSet::from([mark("KRYPTO.bn128add", "outside-domain")]),
                "{modality:?}: {result:#}"
            );
        }
    }
}

const DISCARDED_MEMBER: &str = r#"
module MAIN
  imports INT
  imports MAP
  imports LIST
  imports BOOL
  imports K-EQUAL
  syntax Pgm ::= s(Map) | p(Int, Map) | done(Int)
  configuration <k> $PGM:Pgm </k>
  rule s(M) => p(1, M)
  rule s(M) => p(2, M)
  rule s(M) => p(3, M)
  rule p(N, M) => done(#if true #then N #else 10 /Int (#if keys_list(M)[0] ==K 10 #then 1 #else 0 #fi) #fi)
endmodule
"#;

/// kk:t451-collection-member-order: the discarded operand's definedness depends on the first
/// key `keys_list` lists: `10 /Int 1` is defined in the models that list 10 first, and
/// `10 /Int 0` is not in those that list 9 first. Both are models, and `keys_list` of the two
/// keys stays unevaluated, so each `p` step is split on the operand's definedness: under it the
/// step reaches `done(N)` (depth 2, `stuck`), under its negation the rule applies with an
/// undefined result and `p` is kept (depth 1, `trivial`, taking rule-blocks-with-undefined-
/// result's `applied-blocks`). That is two leaves on each of the three paths, each holding the
/// unevaluated `keys_list` in its condition, with no mark and no collection-member-order
/// reading; a strict run takes no reading. (Moved: `value-order` listed 10 first, so each path
/// reached `done(N)` alone, three leaves recording the reading, and a strict run stopped at each
/// `p` step. This was the `order` mark's case of [`DISCARDED`].)
#[test]
fn a_discarded_operand_whose_definedness_depends_on_the_member_splits_each_path() {
    let (kore, initial) = compile(DISCARDED_MEMBER, "s(9 |-> 0 10 |-> 0)");
    let point = |leaf: &Value| {
        readings(leaf)
            .iter()
            .any(|(parameter, _)| parameter == "collection-member-order")
    };
    for modality in MODALITIES {
        let result = execute(&kore, &initial, modality);
        let mut ends = leaves(&result)
            .iter()
            .map(|leaf| {
                let state = printed(leaf);
                assert!(state.contains("Lblkeys'Unds'list"), "{result:#}");
                assert!(!point(leaf), "{modality:?}: {result:#}");
                assert!(marks(leaf).is_empty(), "{modality:?}: {result:#}");
                (
                    leaf["depth"].clone(),
                    leaf["reason"].clone(),
                    state.contains("Lbldone'LPar"),
                    readings(leaf).contains(&applied_blocks()),
                )
            })
            .collect::<Vec<_>>();
        ends.sort_by_key(|end| format!("{end:?}"));
        let stepped = (Value::from(2), Value::from("stuck"), true, true);
        let kept = (Value::from(1), Value::from("trivial"), false, true);
        assert_eq!(
            ends,
            [
                kept.clone(),
                kept.clone(),
                kept,
                stepped.clone(),
                stepped.clone(),
                stepped
            ],
            "{modality:?}: {result:#}"
        );
    }
    let strict = execute_edited(
        &kore,
        &initial,
        ResultModalityOutput::PathSet,
        ExecutionStrategy::All,
        |request| request.reading_mode = ReadingModeArg::Strict,
    );
    assert!(!leaves(&strict).is_empty(), "{strict:#}");
    for leaf in leaves(&strict) {
        assert!(readings(leaf).is_empty(), "{strict:#}");
    }
}

const SEARCH: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  syntax Pgm ::= s(Float) | a(Float) | b(Float) | c(Int)
  configuration <k> $PGM:Pgm </k>
  rule s(F) => b(F)
  rule s(F) => a(F)
  rule b(_) => c(2)
  rule a(F) => c(Float2Int(F))
endmodule
"#;

/// Both paths reach `c(2)` at depth 2; the search keeps the first (through `b`, unmarked) and
/// drops the second (through `a`, which read the rounding of the tie 2.5). The kept state
/// carries the dropped one's mark.
#[test]
fn a_search_duplicate_that_carries_a_mark_gives_it_to_the_kept_state() {
    let (kore, initial) = compile(SEARCH, "s(2.5)");
    let response = backend(&kore)
        .search_kore(SearchRequest {
            search_type: SearchTypeArg::All,
            ..SearchRequest::new(initial)
        })
        .unwrap();
    let response = serde_json::to_value(&response).unwrap();
    let states = response["states"].as_array().unwrap();
    let c = states
        .iter()
        .filter(|state| printed(state).contains("Lblc'LPar"))
        .collect::<Vec<_>>();
    assert_eq!(c.len(), 1, "{response:#}");
    assert_eq!(marks(c[0]), BTreeSet::from([tie()]), "{response:#}");
}

const SURVIVORS: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  imports BOOL
  imports K-EQUAL
  syntax Pgm ::= w(Float) | x(Int) | z(Int) | h(Int)
  configuration <k> $PGM:Pgm </k>
  rule [wx]: w(F) => x(1 /Int (#if Float2Int(F) ==Int 2 #then 0 #else 1 #fi))
  rule [wz]: w(_) => z(3)
  rule [zz]: z(N) => z(N -Int 1) requires N >Int 0
  rule [zh]: z(0) => h(0)
endmodule
"#;

/// Whether `wx` is defined rests on the tie's rounding. k-rust rounds 2.5 to 2, so the divisor
/// is 0 and `wx` is undefined: `wz` is the state's one successor. At 3.5, 4 or 3, the divisor is
/// 1 and `wx` gives `x(1)`, which is what 2.5 gives in the model that rounds it to 3: `w` has
/// two successors. (Moved: the programs were `w(10)` and `w(11)`, whose `Base2String` letter
/// case decided the divisor, the mark `letter-case`, now the open point
/// base2string-letter-case; before that maps whose `keys_list` order decided it, the mark
/// `order`, now the open point collection-member-order, kk:t451-collection-member-order.)
const SURVIVOR_PROGRAMS: [&str; 2] = ["w(2.5)", "w(3.5)"];

/// A named change to a request.
type RequestEdit = (&'static str, fn(&mut ExecuteRequest));

/// The requests whose halts rest on how many candidates of a step survive.
const COUNT_OPTIONS: [RequestEdit; 3] = [
    ("terminal-rules", |request| {
        request.terminal_rules = vec!["MAIN.wz".to_owned()];
    }),
    ("cut-point-rules", |request| {
        request.cut_point_rules = vec!["MAIN.wz".to_owned()];
    }),
    ("stop-at-branch", |request| request.stop_at_branch = true),
];

/// With no such option, `h(0)` is reached through `wz` whatever `wx` gives, and it is unmarked;
/// `x(1)` is marked. A terminal or cut-point rule, or a stop at a branch, ends the run at `w` or
/// `z(3)` only where `wz` is `w`'s one successor, which rests on `wx`'s undefinedness: in the other
/// model the run of `w(2.5)` ends with `x(1)` and `h(0)` instead. So under each of them every
/// leaf carries `wx`'s mark (the halting state's path takes every candidate's marks).
#[test]
fn a_halt_that_rests_on_how_many_candidates_survive_carries_every_candidates_marks() {
    let case = BTreeSet::from([tie()]);
    for program in SURVIVOR_PROGRAMS {
        let (kore, initial) = compile(SURVIVORS, program);
        for modality in MODALITIES {
            let plain = execute(&kore, &initial, modality);
            assert_eq!(
                marks(leaf_with(&plain, "Lblh'LPar")),
                BTreeSet::new(),
                "{program}, {modality:?}: {plain:#}"
            );
            for leaf in leaves(&plain) {
                if printed(leaf).contains("Lblx'LPar") {
                    assert_eq!(marks(leaf), case, "{program}, {modality:?}: {plain:#}");
                }
            }
            for (option, edit) in COUNT_OPTIONS {
                let result =
                    execute_edited(&kore, &initial, modality, ExecutionStrategy::All, edit);
                let context = format!("{program}, {option}, {modality:?}: {result:#}");
                assert!(!leaves(&result).is_empty(), "{context}");
                for leaf in leaves(&result) {
                    assert_eq!(marks(leaf), case, "{context}");
                }
                assert_eq!(run_marks(&result), [tie()], "{context}");
            }
        }
    }
}

/// `maxWork` and `maxBreadth` count the states of every path, so where they cut a run rests on
/// the paths off a leaf's own: on `w(3.5)`, with `maxWork` 3, `z(3)` is a `work-bound` leaf
/// because `x(1)` took a state, and in the other model the run of `w(2.5)` cuts at `z(1)`;
/// with `maxBreadth` 1, `x(1)` and `z(3)` are `breadth-bound` leaves only because `w` has two
/// successors. Every leaf of such a run carries every mark of the run's list.
#[test]
fn a_run_bounded_by_work_or_breadth_marks_every_leaf_with_its_list() {
    let bounds: [RequestEdit; 2] = [
        ("max-work", |request| request.max_work = Some(3)),
        ("max-breadth", |request| request.max_breadth = Some(1)),
    ];
    for program in SURVIVOR_PROGRAMS {
        let (kore, initial) = compile(SURVIVORS, program);
        for modality in MODALITIES {
            for (bound, edit) in bounds {
                let result =
                    execute_edited(&kore, &initial, modality, ExecutionStrategy::All, edit);
                let context = format!("{program}, {bound}, {modality:?}: {result:#}");
                let list = run_marks(&result);
                assert_eq!(list, [tie()], "{context}");
                assert!(!leaves(&result).is_empty(), "{context}");
                for leaf in leaves(&result) {
                    assert_eq!(
                        marks(leaf),
                        list.iter().cloned().collect::<BTreeSet<_>>(),
                        "{context}"
                    );
                }
            }
        }
    }
}

/// Without a stop rule among `w`'s candidates, `w` cannot halt by one, whatever survives:
/// `wx`'s mark stays on its own paths. Under `path-set` the `h(0)` that `wz` leads to is
/// unmarked with `zh` as the terminal or the cut-point rule (the leaf is `h(0)` or `z(0)`).
/// Where a candidate of the state is a stop rule, its marks are on the state's path even when it
/// vanished: with `wx` as the terminal rule, `wx` is undefined on `w(2.5)` and `wz` is `w`'s one
/// successor, while in the other model `wx` survives too, so every leaf carries the mark.
#[test]
fn a_state_whose_candidates_use_no_stop_rule_keeps_their_marks_on_their_own_paths() {
    let case = BTreeSet::from([tie()]);
    let unselected: [(RequestEdit, &str); 2] = [
        (
            ("terminal-zh", |request| {
                request.terminal_rules = vec!["MAIN.zh".to_owned()];
            }),
            "Lblh'LPar",
        ),
        (
            ("cut-point-zh", |request| {
                request.cut_point_rules = vec!["MAIN.zh".to_owned()];
            }),
            "Lblz'LPar",
        ),
    ];
    let modality = ResultModalityOutput::PathSet;
    for program in SURVIVOR_PROGRAMS {
        let (kore, initial) = compile(SURVIVORS, program);
        for ((option, edit), reached) in unselected {
            let result = execute_edited(&kore, &initial, modality, ExecutionStrategy::All, edit);
            let context = format!("{program}, {option}: {result:#}");
            assert_eq!(
                marks(leaf_with(&result, reached)),
                BTreeSet::new(),
                "{context}"
            );
            for leaf in leaves(&result) {
                if printed(leaf).contains("Lblx'LPar") {
                    assert_eq!(marks(leaf), case, "{context}");
                }
            }
        }
        for strategy in [ExecutionStrategy::All, ExecutionStrategy::Any] {
            let result = execute_edited(&kore, &initial, modality, strategy, |request| {
                request.terminal_rules = vec!["MAIN.wx".to_owned()];
            });
            let context = format!("{program}, terminal-wx, {strategy:?}: {result:#}");
            assert!(!leaves(&result).is_empty(), "{context}");
            for leaf in leaves(&result) {
                assert_eq!(marks(leaf), case, "{context}");
            }
        }
    }
}

const MERGE: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  syntax Pgm ::= a(Float) | b(Int) | c(Float) | x(Int)
  configuration <k> $PGM:Pgm </k>
  rule [ac]: a(F) => c(F)
  rule [ab]: a(_) => b(3)
  rule [cx]: c(F) => x(0) requires Float2Int(F) ==Int 3
  rule [bb]: b(N) => b(N -Int 1) requires N >Int 0
  rule [bx]: b(0) => x(0)
endmodule
"#;

/// [`MERGE`] with `ab` first, so that the `b` chain is explored first.
const MERGE_AB_FIRST: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  syntax Pgm ::= a(Float) | b(Int) | c(Float) | x(Int)
  configuration <k> $PGM:Pgm </k>
  rule [ab]: a(_) => b(3)
  rule [ac]: a(F) => c(F)
  rule [cx]: c(F) => x(0) requires Float2Int(F) ==Int 3
  rule [bb]: b(N) => b(N -Int 1) requires N >Int 0
  rule [bx]: b(0) => x(0)
endmodule
"#;

/// `x(0)` is reached through the `b` chain at depth 5 in every model and, in the model that
/// rounds the tie 2.5 up, also through `c` at depth 2 (`cx`'s condition reads the rounding of
/// 2.5, which k-rust rounds to 2). A `state-set` result keeps the
/// first `x(0)` leaf it meets, which may stand for a later one of another halt: in that model,
/// with `maxDepth` 5 the depth-2 `stuck` leaf stands for the depth-5 `depth-bound` one, and with
/// `cx` as the terminal rule the `terminal` leaf stands for the `stuck` one. k-rust's unmarked
/// `x(0)` leaf is then absent there, so under `state-set` it carries the run's list, in either
/// rule order. A halt that only a leaf of its own class can stand for (`stuck` without terminal
/// rules, beside `cut-point`) keeps its configuration and halt in every model, and only its witness
/// (depth and trace) may change, so it stays unmarked; a `path-set` result merges nothing and is
/// unchanged.
#[test]
fn under_state_set_a_leaf_another_halt_can_stand_for_carries_the_list() {
    let case = BTreeSet::from([tie()]);
    let cases: [(RequestEdit, bool); 4] = [
        (("plain", |_| {}), false),
        (("max-depth-5", |request| request.max_depth = Some(5)), true),
        (
            ("terminal-cx", |request| {
                request.terminal_rules = vec!["MAIN.cx".to_owned()];
            }),
            true,
        ),
        (
            ("cut-point-cx", |request| {
                request.cut_point_rules = vec!["MAIN.cx".to_owned()];
            }),
            false,
        ),
    ];
    for source in [MERGE, MERGE_AB_FIRST] {
        let (kore, initial) = compile(source, "a(2.5)");
        for modality in MODALITIES {
            for ((option, edit), replaceable) in cases {
                let result =
                    execute_edited(&kore, &initial, modality, ExecutionStrategy::All, edit);
                let context = format!("{option}, {modality:?}: {result:#}");
                assert_eq!(run_marks(&result), [tie()], "{context}");
                let expected = if replaceable && modality == ResultModalityOutput::StateSet {
                    case.clone()
                } else {
                    BTreeSet::new()
                };
                assert_eq!(
                    marks(leaf_with(&result, "Lblx'LPar")),
                    expected,
                    "{context}"
                );
                assert_eq!(marks(leaf_with(&result, "Lblc'LPar")), case, "{context}");
            }
        }
    }
}

const SEARCH_ON: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  syntax Pgm ::= s(Float) | a(Float) | b(Float) | c(Int) | e(Int)
  configuration <k> $PGM:Pgm </k>
  rule s(F) => b(F)
  rule s(F) => a(F)
  rule b(_) => c(2)
  rule a(F) => c(Float2Int(F))
  rule c(N) => e(N)
endmodule
"#;

/// The marks among a search response's states (or witnesses, or matches' states), by printed
/// head.
fn state_marks(states: &[Value], head: &str) -> Vec<BTreeSet<Mark>> {
    states
        .iter()
        .filter(|state| printed(state).contains(head))
        .map(marks)
        .collect()
}

/// The `c(2)` reached through `a`, which read the rounding of the tie 2.5, is dropped as a
/// duplicate of the one reached through `b`. The kept state carries its mark, and so does every
/// state derived from it (`e(2)`): the dropped state's successors are the kept one's. Every
/// search response lists the mark.
#[test]
fn a_search_duplicates_marks_reach_the_kept_states_descendants_and_every_search_lists_them() {
    let (kore, initial) = compile(SEARCH_ON, "s(2.5)");
    let case = BTreeSet::from([tie()]);
    let search = SearchRequest {
        search_type: SearchTypeArg::All,
        ..SearchRequest::new(initial.clone())
    };
    let response =
        serde_json::to_value(backend(&kore).search_kore(search.clone()).unwrap()).unwrap();
    let states = response["states"].as_array().unwrap();
    assert_eq!(
        state_marks(states, "Lblc'LPar"),
        std::slice::from_ref(&case),
        "{response:#}"
    );
    assert_eq!(
        state_marks(states, "Lble'LPar"),
        std::slice::from_ref(&case),
        "{response:#}"
    );
    assert_eq!(run_marks(&response), [tie()], "{response:#}");
    // A path search keeps both paths: only those through `a` are marked.
    let paths = serde_json::to_value(backend(&kore).search_paths_kore(search).unwrap()).unwrap();
    let witnesses = paths["witnesses"].as_array().unwrap();
    let mut e = state_marks(witnesses, "Lble'LPar");
    e.sort();
    assert_eq!(e, [BTreeSet::new(), case.clone()], "{paths:#}");
    assert_eq!(run_marks(&paths), [tie()], "{paths:#}");
    let target = parse_pattern("VarResult:SortGeneratedTopCell{}").unwrap();
    let pattern = SearchPatternRequest {
        search_type: SearchTypeArg::All,
        ..SearchPatternRequest::new(initial, target)
    };
    let matched =
        serde_json::to_value(backend(&kore).search_pattern_kore(pattern.clone()).unwrap()).unwrap();
    assert_eq!(run_marks(&matched), [tie()], "{matched:#}");
    // The match of the kept `c(2)` was taken before the duplicate was dropped; it takes the marks
    // its result received since, and so does the match of `e(2)`.
    let matched_states = matched["matches"]
        .as_array()
        .unwrap()
        .iter()
        .map(|found| found["state"].clone())
        .collect::<Vec<_>>();
    for head in ["Lblc'LPar", "Lble'LPar"] {
        assert_eq!(
            state_marks(&matched_states, head),
            std::slice::from_ref(&case),
            "{matched:#}"
        );
    }
    let matched_paths =
        serde_json::to_value(backend(&kore).search_pattern_paths_kore(pattern).unwrap()).unwrap();
    assert_eq!(run_marks(&matched_paths), [tie()], "{matched_paths:#}");
}

const PATTERN_EXISTENTIAL: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  syntax Pgm ::= go(Float) | c(Int) | t(Int)
  configuration <k> $PGM:Pgm </k>
  rule [g1]: go(F) => t(Float2Int(F))
  rule [t]: t(N) => c(N)
  rule [g2]: go(_) => c(?X) ensures ?X ==Int 2
endmodule
"#;

/// Two distinct search states can have one solution: `g2` gives `c(?X)` with `?X` equal to 2,
/// whose state differs from the `c(2)` that `g1` and `t` give by its constraint on the minted
/// variable, and a target that names only the term matches both with the same bindings. The
/// graph search keeps both, the unmarked one at depth 1 and the one that read the rounding of
/// the tie 2.5 at depth 2. The pattern search keeps the first match for the solution, and it
/// carries the mark of the dropped one.
#[test]
fn a_pattern_match_dropped_as_the_same_solution_gives_its_marks_to_the_kept_match() {
    let (kore, initial) = compile(PATTERN_EXISTENTIAL, "go(2.5)");
    let case = BTreeSet::from([tie()]);
    let search = SearchRequest {
        search_type: SearchTypeArg::All,
        ..SearchRequest::new(initial.clone())
    };
    let response = serde_json::to_value(backend(&kore).search_kore(search).unwrap()).unwrap();
    let mut found = response["states"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|state| {
            printed(state)
                .contains(r#"Lblc'LParUndsRParUnds'MAIN'Unds'Pgm'Unds'Int{}(\dv{SortInt{}}("2"))"#)
        })
        .map(|state| (state["depth"].as_u64().unwrap(), marks(state)))
        .collect::<Vec<_>>();
    found.sort();
    assert_eq!(
        found,
        [(1, BTreeSet::new()), (2, case.clone())],
        "{response:#}"
    );
    let target = parse_pattern(
        r"Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortPgm{}, SortKItem{}}(Lblc'LParUndsRParUnds'MAIN'Unds'Pgm'Unds'Int{}(VarN:SortInt{})), dotk{}())), VarG:SortGeneratedCounterCell{})",
    )
    .unwrap();
    let pattern = SearchPatternRequest {
        search_type: SearchTypeArg::All,
        ..SearchPatternRequest::new(initial, target)
    };
    let matched =
        serde_json::to_value(backend(&kore).search_pattern_kore(pattern).unwrap()).unwrap();
    let matches = matched["matches"].as_array().unwrap();
    assert_eq!(matches.len(), 1, "{matched:#}");
    assert_eq!(matches[0]["state"]["depth"], 1, "{matched:#}");
    assert_eq!(marks(&matches[0]["state"]), case, "{matched:#}");
}

const SEARCH_END: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  syntax Pgm ::= go(Float) | c(Int)
  configuration <k> $PGM:Pgm </k>
  rule go(F) => c(0) requires Float2Int(F) ==Int 2
endmodule
"#;

/// With one result allowed, the search stops at the initial state, and whether it ends
/// `exhausted` or at its result bound rests on that state's step, which reads the tie's
/// rounding: k-rust rounds 2.5 to 2 and the step applies, while in the model that rounds it to 3
/// the state has no successor. The result is unmarked (its path read nothing), and the search's
/// list names the mark. (`Float2Int` is `total`, so the step's existence must rest on a
/// condition: a right-hand side `c(Float2Int(F))` is defined in every model and reads nothing
/// there.)
#[test]
fn the_end_of_a_bounded_search_rests_on_its_list() {
    let (kore, initial) = compile(SEARCH_END, "go(2.5)");
    let response = serde_json::to_value(
        backend(&kore)
            .search_kore(SearchRequest {
                search_type: SearchTypeArg::All,
                max_results: Some(1),
                ..SearchRequest::new(initial)
            })
            .unwrap(),
    )
    .unwrap();
    let states = response["states"].as_array().unwrap();
    assert_eq!(
        state_marks(states, "Lblgo'LPar"),
        [BTreeSet::new()],
        "{response:#}"
    );
    assert_eq!(run_marks(&response), [tie()], "{response:#}");
}

const PLAIN: &str = r#"
module MAIN
  imports INT
  imports STRING
  syntax Pgm ::= s(String) | done(String)
  configuration <k> $PGM:Pgm </k>
  rule s(S) => done(directionalityChar(S))
endmodule
"#;

/// A run that evaluates no open value is as on main: no mark and no
/// `implementationChosenValues` key, its other diagnostics unchanged.
///
/// Re-pinned (cause: `Float2String` is evaluated, its string the class `float-spelling`,
/// kk:t471-float2string-spelling): the run applied `Float2String(1.0)`, which now reads an open
/// value (`float_to_string_is_marked_float_spelling_only_in_default_mode`). It applies
/// `directionalityChar`, which the backend does not evaluate, so the diagnostics are main's with
/// that hook named in place of `STRING.float2string`.
#[test]
fn a_run_without_open_values_has_main_s_diagnostics_and_no_list() {
    let (kore, initial) = compile(PLAIN, r#"s("a")"#);
    for modality in MODALITIES {
        let result = backend(&kore)
            .execute_kore(request(&initial, modality, ExecutionStrategy::All))
            .unwrap();
        let result = serde_json::to_value(&result).unwrap();
        assert!(
            result.get("implementationChosenValues").is_none(),
            "{result:#}"
        );
        let diagnostics = leaves(&result)
            .iter()
            .map(|leaf| leaf["diagnostics"].clone())
            .collect::<Vec<_>>();
        // The diagnostics of main 9906372f8.
        assert_eq!(
            serde_json::to_string(&diagnostics).unwrap(),
            r#"[[{"hook":"STRING.directionality","kind":"unsupported-hook-unevaluated","reason":"no evaluator in this backend, and no equation of the definition applies"}]]"#,
            "{modality:?}: {result:#}"
        );
    }
}

const SPELLING: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  imports STRING
  syntax Pgm ::= s(Float) | done(String)
  configuration <k> $PGM:Pgm </k>
  rule s(F) => done(Float2String(F))
endmodule
"#;

/// `Float2String(1.0)` is one string of Float's syntax that reads back as 1.0, which K's text
/// does not name (kk:t471-float2string-spelling): a default-mode execution takes krust's
/// canonical text and lists the mark `float-spelling`, which names no row; a strict one leaves
/// the application unevaluated and lists nothing.
#[test]
fn float_to_string_is_marked_float_spelling_only_in_default_mode() {
    let (kore, initial) = compile(SPELLING, "s(1.0)");
    for modality in MODALITIES {
        let run = |mode| {
            let result = backend(&kore)
                .execute_kore(ExecuteRequest {
                    reading_mode: mode,
                    ..request(&initial, modality, ExecutionStrategy::All)
                })
                .unwrap();
            serde_json::to_value(&result).unwrap()
        };
        let default = run(ReadingModeArg::Default);
        assert_eq!(
            run_marks(&default),
            [mark("STRING.float2string", "float-spelling")],
            "{modality:?}: {default:#}"
        );
        assert!(
            default["implementationChosenValues"][0]
                .get("row")
                .is_none(),
            "{default:#}"
        );
        assert!(
            leaves(&default)
                .iter()
                .any(|leaf| printed(leaf).contains("1.0000000000000000e+00p53x11")),
            "{modality:?}: {default:#}"
        );
        let strict = run(ReadingModeArg::Strict);
        assert!(
            strict.get("implementationChosenValues").is_none(),
            "{modality:?}: {strict:#}"
        );
    }
}

/// The capability is advertised.
#[test]
fn the_capability_is_advertised() {
    let (kore, _) = compile(PLAIN, r#"s("a")"#);
    let capabilities = serde_json::to_value(backend(&kore).capabilities()).unwrap();
    assert_eq!(capabilities["implementationChosenValues"], true);
}

/// A rule with two `!` names (`mk`), whose association of names to counter offsets the
/// definition leaves open (`fresh-association`); two rules with one name each, applied on two
/// steps (`one`, then `again`); and, for `go`, a two-name rule whose right-hand side is
/// undefined where `!A` is 0, beside a plain sibling (FZ-FRESH design, probe P-RB).
const FRESH: &str = r#"
module MAIN
  imports INT
  imports BOOL
  syntax Pgm ::= mk(Int) | one(Int) | go(Int)
  syntax KItem ::= "again"
  configuration <T> <k> $PGM:Pgm </k> <a> 7 </a> <b> 7 </b> <r> 7 </r> </T>
  rule [mk]: <k> mk(_) => .K ... </k> <a> _ => !_A:Int </a> <b> _ => !_B:Int </b>
  rule <k> one(_) => again ... </k> <a> _ => !_A:Int </a>
  rule <k> again => .K ... </k> <b> _ => !_B:Int </b>
  rule [div]: <k> go(_) => .K ... </k> <r> _ => 10 /Int !_A:Int </r> <b> _ => !_B:Int </b>
  rule <k> go(_) => .K ... </k>
endmodule
"#;

/// The attributes of the axiom of `kore` labelled `label`.
fn axiom_attributes(kore: &str, label: &str) -> Vec<Pattern> {
    let definition = k_rust::kore::parser::parse_definition(kore).unwrap();
    let labelled = |attributes: &[Pattern]| {
        attributes
            .iter()
            .any(|attribute| attribute_string(attribute, "label").as_deref() == Some(label))
    };
    let axioms = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            k_rust::kore::ast::Sentence::Axiom { attributes, .. } if labelled(&attributes.0) => {
                Some(attributes.0.clone())
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let [attributes] = &axioms[..] else {
        panic!("one axiom is labelled {label}: {axioms:?}");
    };
    attributes.clone()
}

/// The string argument of `attribute` when it is an application of `name` to one string.
fn attribute_string(attribute: &Pattern, name: &str) -> Option<String> {
    match attribute {
        Pattern::Application { symbol, arguments } if symbol.name == name => match &arguments[..] {
            [Pattern::String(value)] => {
                Some(String::from_utf8_lossy(value.as_bytes()).into_owned())
            }
            _ => None,
        },
        _ => None,
    }
}

/// The `UNIQUE_ID` of the rewrite axiom of `kore` labelled `label`, the hook a
/// `fresh-association` mark of that rule names.
fn unique_id(kore: &str, label: &str) -> String {
    axiom_attributes(kore, label)
        .iter()
        .find_map(|attribute| attribute_string(attribute, "UNIQUE'Unds'ID"))
        .expect("the axiom has a UNIQUE_ID")
}

/// KR-MARK (FZ-FRESH): a step that builds a candidate of a rule with two `!` names takes k-rust's
/// association of the names to counter offsets, which the definition leaves open
/// (`docs/compatibility.md`, "Compiler-resolved fresh constants"): the leaf and the run's list
/// carry the mark `fresh-association`, whose hook is the rule's `UNIQUE_ID`.
#[test]
fn a_step_of_a_rule_with_two_fresh_names_is_marked_with_the_rule() {
    let (kore, _) = compile(FRESH, "mk(3)");
    let rule = unique_id(&kore, "MAIN.mk");
    assert_marked(FRESH, "mk(3)", &[mark(&rule, "fresh-association")]);
}

/// G-ONE-NAME (FZ-FRESH): a rule with one `!` name has one association, so a run that applies
/// two such rules (each mints one value, two values in all) is unmarked.
#[test]
fn rules_with_one_fresh_name_each_are_not_marked() {
    assert_marked(FRESH, "one(3)", &[]);
}

/// KR-ROLLBACK (FZ-FRESH): `go`'s two-name candidate is undefined under k-rust's association
/// (`!A` is 0, `10 /Int 0`) and vanishes beside its plain sibling, so the one leaf (`<r> 7`) is
/// a leaf under every association and unmarked; under the other association the candidate gives
/// a second end, so the run's list names the mark.
#[test]
fn a_vanished_two_name_candidates_mark_is_on_the_result_list_and_on_no_leaf() {
    let (kore, initial) = compile(FRESH, "go(3)");
    let rule = unique_id(&kore, "MAIN.div");
    for modality in MODALITIES {
        let result = execute(&kore, &initial, modality);
        let context = format!("{modality:?}: {result:#}");
        assert_eq!(leaves(&result).len(), 1, "{context}");
        assert_eq!(marks(&leaves(&result)[0]), BTreeSet::new(), "{context}");
        assert_eq!(
            run_marks(&result),
            [mark(&rule, "fresh-association")],
            "{context}"
        );
    }
}

/// Rules whose left-hand side holds the token of their counter advance, so that
/// term-construction minimization, which runs after the fresh names are numbered, compiles the
/// advance as a variable bound on the left-hand side to that literal (FZ-FRESH review B1): a
/// two-name rule matching the literal `2` in a cell (`mk`) and as an argument (`foo`), and a
/// one-name rule matching the literal `1` (`one`).
const FRESH_ALIASED: &str = r#"
module MAIN
  imports INT
  imports BOOL
  syntax Pgm ::= mk(Int) | foo(Int) | one(Int)
  syntax KItem ::= bar(Int, Int)
  configuration <T> <k> $PGM:Pgm </k> <c> 2 </c> <a> 7 </a> <b> 7 </b> </T>
  rule [mk]: <k> mk(_) => .K ... </k> <c> 2 </c> <a> _ => !_A:Int </a> <b> _ => !_B:Int </b>
  rule [foo]: foo(2) => bar(!_I:Int, !_J:Int)
  rule [one]: <k> one(1) => .K ... </k> <a> _ => !_A:Int </a>
endmodule
"#;

/// Asserts that the rewrite axiom of `kore` labelled `label` sets `<generatedCounter>` to the
/// counter plus a variable, not a literal: the compiled form these tests are about.
fn assert_advance_is_a_variable(kore: &str, label: &str) {
    let at = kore
        .find(&format!("label{{}}(\"{label}\")"))
        .unwrap_or_else(|| panic!("an axiom is labelled {label}"));
    let axiom = &kore[kore[..at].rfind("axiom{").unwrap()..at];
    let axiom = axiom.split_whitespace().collect::<String>();
    assert!(
        axiom.contains(
            "Lbl'-LT-'generatedCounter'-GT-'{}(Lbl'UndsPlus'Int'Unds'{}(Var'Hash'Fresh:SortInt{},Var'Unds'Gen"
        ),
        "{label}'s advance is a variable: {axiom}"
    );
}

/// B1 (FZ-FRESH fix round): a two-name rule whose left-hand side holds the literal 2 in a cell
/// advances the counter by a variable bound to it there; the advance is 2 all the same, so the
/// rule is association-open and its step is marked.
#[test]
fn a_two_name_rule_whose_left_hand_side_holds_its_advance_is_marked() {
    let (kore, _) = compile(FRESH_ALIASED, "mk(3)");
    assert_advance_is_a_variable(&kore, "MAIN.mk");
    let rule = unique_id(&kore, "MAIN.mk");
    assert_marked(FRESH_ALIASED, "mk(3)", &[mark(&rule, "fresh-association")]);
}

/// B1 (FZ-FRESH fix round): `rule foo(2) => bar(!I, !J)`, the literal as an argument.
#[test]
fn a_two_name_rule_matching_its_advance_as_an_argument_is_marked() {
    let (kore, _) = compile(FRESH_ALIASED, "foo(2)");
    assert_advance_is_a_variable(&kore, "MAIN.foo");
    let rule = unique_id(&kore, "MAIN.foo");
    assert_marked(FRESH_ALIASED, "foo(2)", &[mark(&rule, "fresh-association")]);
}

/// The precision of reading the advance through the left-hand side (FZ-FRESH fix round): a
/// one-name rule whose left-hand side holds the literal 1 advances the counter by a variable
/// bound to 1 there, an advance by one, and is not marked.
#[test]
fn a_one_name_rule_whose_left_hand_side_holds_its_advance_is_not_marked() {
    let (kore, _) = compile(FRESH_ALIASED, "one(1)");
    assert_advance_is_a_variable(&kore, "MAIN.one");
    assert_marked(FRESH_ALIASED, "one(1)", &[]);
}

/// G-NO-DIGEST (FZ-FRESH): a two-name rule is classified when the definition is loaded, from the
/// compiled counter, so compilation records nothing of it. This checks the attribute list only:
/// the axiom carries its id, its label and its source location and no attribute for the
/// association. That the compiled definition, and with it the execution digest, did not move
/// follows from FZ-FRESH changing no compiler code; this test does not compare digests.
#[test]
fn a_two_name_rule_compiles_without_an_attribute_for_its_association() {
    let (kore, _) = compile(FRESH, "mk(3)");
    let attributes = axiom_attributes(&kore, "MAIN.mk");
    let names = attributes
        .iter()
        .map(|attribute| match attribute {
            Pattern::Application { symbol, .. } => symbol.name.as_str(),
            other => panic!("an attribute that is no application: {other:?}"),
        })
        .collect::<Vec<_>>();
    assert_eq!(
        names,
        [
            "UNIQUE'Unds'ID",
            "label",
            "org'Stop'kframework'Stop'attributes'Stop'Location",
            "org'Stop'kframework'Stop'attributes'Stop'Source",
        ]
    );
}

/// GAP K3: literals whose element the literal rule leaves open (class `literal`): a
/// machine-integer literal its width cannot hold (`wide`, `256p8`), in a rewrite rule, in a
/// function equation (`lim`), and in a left-hand side whose match fails (`miss` on `2p8`).
///
/// GAP A2: every Float literal names one element (`docs/amendments.md`, AM-8), so the Float
/// literals K3 marked are determined beside the others (but `big`, `1.0e400`, past half an ulp
/// beyond the largest finite value: since float-literal-above-range it is that open point, decided
/// `rest`, whose literal is a term of its own, which a rewrite moves without reading it), at a tie of "nearest" (`tie`, 2^53 + 1, to the even
/// 2^53), a nonzero literal rounding to a zero (`tiny`, the zero of its sign) and an `Infinity`
/// lexeme (`inf`), beside a unique nearest value (`plain`), a zero's written sign (`negzero`), the
/// one NaN (`nan`), a value between the largest finite one and the overflow threshold (`near`,
/// the largest finite value), and an in-range machine integer (`narrow`, `255p8`).
const LITERALS: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  imports MINT
  syntax Float ::= flim() [function]
  syntax MInt{8} ::= lim() [function]
  syntax Pgm ::= big(Int) | tie(Int) | tiny(Int) | inf(Int) | plain(Int) | negzero(Int)
               | nan(Int) | near(Int) | fmiss(Float) | feq(Int) | wide(Int) | narrow(Int)
               | miss(MInt{8}) | eq(Int) | id(Float) | mid(MInt{8}) | done(KItem)
  configuration <k> $PGM:Pgm </k>
  rule [big]: big(_) => done(1.0e400)
  rule [tie]: tie(_) => done(9007199254740993.0)
  rule [tiny]: tiny(_) => done(-1.0e-400)
  rule [inf]: inf(_) => done(Infinity)
  rule [plain]: plain(_) => done(0.1)
  rule [negzero]: negzero(_) => done(-0.0)
  rule [nan]: nan(_) => done(NaN)
  rule [near]: near(_) => done(1.7976931348623158e308)
  rule [fmiss]: fmiss(1.0e400) => done(0)
  rule [fmiss-owise]: fmiss(_) => done(1) [owise]
  rule [flim]: flim() => 1.0e400
  rule [feq]: feq(_) => done(flim())
  rule [wide]: wide(_) => done(256p8)
  rule [narrow]: narrow(_) => done(255p8)
  rule [miss]: miss(256p8) => done(0)
  rule [miss-owise]: miss(_) => done(1) [owise]
  rule [lim]: lim() => 256p8
  rule [eq]: eq(_) => done(lim())
  rule [id]: id(F) => done(F)
  rule [mid]: mid(M) => done(M)
endmodule
"#;

/// The readings a leaf (or a search state) lists, as (parameter, reading).
fn readings(leaf: &Value) -> Vec<(String, String)> {
    leaf["readings"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|reading| {
            (
                reading["parameter"].as_str().unwrap().to_owned(),
                reading["reading"].as_str().unwrap().to_owned(),
            )
        })
        .collect()
}

/// The (parameter, reading) of rule-blocks-with-undefined-result's default `applied-blocks`,
/// which a default run takes at a step whose rule applies with no value on its right-hand side.
fn applied_blocks() -> (String, String) {
    (
        "rule-blocks-with-undefined-result".to_owned(),
        "applied-blocks".to_owned(),
    )
}

/// The reading a default-mode run takes of a machine-integer literal its width cannot hold.
fn residue() -> Vec<(String, String)> {
    vec![("mint-literal-out-of-range".to_owned(), "residue".to_owned())]
}

/// The parameter kk:t400-ctor-functional's count of a constructor term is read at.
const VALUE_COUNT: &str = "constructor-term-value-count";

/// What a default run records at an end its rule wrote (end site C1, ruling a8, 2026-12-02): the
/// leaf claims that its state is a reached element, which rests on how many elements the
/// constructor term the rule wrote denotes, kk:t400-ctor-functional's count. Every such
/// constructor here is K-compiled, so declared `functional{}()`, and the count's at most one
/// rests on the pair, t400's `one-value` or kk:t397-functional-attribute-alone's
/// `functional-axiom`, either sufficing (ruling a8, 2026-12-02: the pair at every site asking
/// t400's at-most part).
fn end_pair() -> [(String, String); 2] {
    [
        (VALUE_COUNT.to_owned(), "one-value".to_owned()),
        (FUNCTIONAL_MEANING.to_owned(), "functional-axiom".to_owned()),
    ]
}

/// `read` with [`end_pair`], in the order a leaf lists its readings (by parameter).
fn with_end_pair(read: &[(String, String)]) -> Vec<(String, String)> {
    let mut all = read.to_vec();
    all.extend(end_pair());
    all.sort();
    all
}

/// `cause`, a strict run's at an end its rule wrote, is an `open-point` at `end` naming
/// [`end_pair`]'s two points, [`FUNCTIONAL_MEANING`] and [`VALUE_COUNT`], as alternatives: either
/// reading sufficing for the count's at most one, the end parts only where both points take
/// another reading, so the stop rests on the set, and a reading of either one answers it (end site
/// C1, ruling a8, 2026-12-02; the wire's `pointsKind`, a8 Q61, 2026-12-04). (Moved: the cause
/// named [`VALUE_COUNT`] alone; cause: cdf057eb9a, the pair's strict stop names the set, whose
/// re-pins reached direct_answer's `assert_stops_at_end_pair` but not this binary; 6cc142efe4
/// then wrote the set's kind.)
#[track_caller]
fn assert_end_pair_cause(cause: &Value, context: &str) {
    assert_eq!(cause["kind"], "open-point", "{context}");
    assert!(cause.get("parameter").is_none(), "{context}");
    assert_eq!(
        cause["parameters"],
        serde_json::json!([FUNCTIONAL_MEANING, VALUE_COUNT]),
        "{context}"
    );
    assert_eq!(cause["pointsKind"], "alternatives", "{context}");
    assert_eq!(cause["at"], "end", "{context}");
}

/// The parameter kk:t397-functional-attribute-alone's reading of `functional{}()` is read at.
const FUNCTIONAL_MEANING: &str = "functional-attribute-meaning";

/// `leaf`, a strict run's leaf at a final state its rule wrote, halts there at its count: the
/// strict run takes neither reading of [`end_pair`], so it cannot claim that the state it reached
/// is one element; the state is kept and the leaf is `indeterminate`, its cause an `open-point` at
/// `end` at the pair ([`assert_end_pair_cause`]), taking no reading (end site C1, ruling a8,
/// 2026-12-02). A default run reads [`end_pair`] there.
#[track_caller]
fn assert_stops_at_end_count(leaf: &Value, context: &str) {
    assert_eq!(leaf["reason"], "indeterminate", "{context}");
    assert_end_pair_cause(&leaf["cause"], context);
    assert!(readings(leaf).is_empty(), "{context}");
}

/// Every leaf of a run of `program`, in both modalities, lists the reading of
/// mint-literal-out-of-range exactly when `read`, and no run marks anything: an open literal is
/// a parameter's reading, not a chosen value. Each run ends at a state its rule wrote, so every
/// leaf also lists [`end_pair`].
fn assert_read(source: &str, program: &str, read: bool) {
    let (kore, initial) = compile(source, program);
    for modality in MODALITIES {
        let result = execute(&kore, &initial, modality);
        let context = format!("{program} under {modality:?}: {result:#}");
        assert!(!leaves(&result).is_empty(), "{context}");
        for leaf in leaves(&result) {
            assert_eq!(
                readings(leaf),
                with_end_pair(&if read { residue() } else { Vec::new() }),
                "{context}"
            );
            assert!(marks(leaf).is_empty(), "{context}");
        }
        assert!(run_marks(&result).is_empty(), "{context}");
    }
}

/// GAP K3, kk:t427-mint-literal-width: the literal's element is fixed when the definition is
/// loaded; the load records it per sentence, and a default-mode run applies a rule or an
/// equation holding one with the residue and records the reading on the path, a failed match of
/// a left-hand side that may match included. In strict mode the rule's step answers
/// open(mint-literal-out-of-range).
#[test]
fn every_attempt_of_a_sentence_holding_an_open_literal_records_the_reading() {
    assert_read(LITERALS, "wide(1)", true);
    for label in [
        "big", "tie", "tiny", "inf", "plain", "negzero", "nan", "near", "narrow",
    ] {
        assert_read(LITERALS, &format!("{label}(1)"), false);
    }
    assert_read(LITERALS, "eq(1)", true);
    assert_read(LITERALS, "miss(2p8)", true);
    assert_read(LITERALS, "feq(1)", false);
    // float-literal-above-range re-pin (krust's pick): `1.0e400` is above range (IEEE 754
    // overflows there), the open point float-literal-above-range, decided `rest`. Whether
    // `fmiss(1.0e400)` matches `fmiss(2.0)` rests on it; a default-mode run takes krust's pick
    // `overflow-to-infinity`, under which the literal is +Infinity, apart from 2.0, and records it:
    // the match fails and the `owise` rule applies (`done(1)`).
    assert_above_range_pick(LITERALS, "fmiss(2.0)", "\\dv{SortInt{}}(\"1\")");
    let (kore, initial) = compile(LITERALS, "wide(1)");
    let strict = execute_edited(
        &kore,
        &initial,
        ResultModalityOutput::PathSet,
        ExecutionStrategy::All,
        |request| request.reading_mode = ReadingModeArg::Strict,
    );
    let leaf = &leaves(&strict)[0];
    assert_eq!(leaf["reason"], "indeterminate", "{strict:#}");
    assert_eq!(leaf["cause"]["kind"], "open-point", "{strict:#}");
    assert_eq!(
        leaf["cause"]["parameter"], "mint-literal-out-of-range",
        "{strict:#}"
    );
    assert!(readings(leaf).is_empty(), "{strict:#}");
}

/// krust's pick at float-literal-above-range: every leaf of a default-mode run of `program`, in
/// both modalities, records `overflow-to-infinity` and, at the end its rule wrote, [`end_pair`],
/// holds `needle` and is unmarked; a strict run stops at the row.
fn assert_above_range_pick(source: &str, program: &str, needle: &str) {
    assert_above_range_pick_beside(source, program, needle, &[]);
}

/// [`assert_above_range_pick`], where the hook applied at the overflowed infinity reads the rows
/// `beside` too (each a parameter and its reading), recorded beside the pick.
fn assert_above_range_pick_beside(
    source: &str,
    program: &str,
    needle: &str,
    beside: &[(&str, &str)],
) {
    let (kore, initial) = compile(source, program);
    let mut expected = vec![(
        "float-literal-above-range".to_owned(),
        "overflow-to-infinity".to_owned(),
    )];
    expected.extend(
        beside
            .iter()
            .map(|(parameter, reading)| ((*parameter).to_owned(), (*reading).to_owned())),
    );
    for modality in MODALITIES {
        let result = execute(&kore, &initial, modality);
        let context = format!("{program} under {modality:?}: {result:#}");
        assert!(!leaves(&result).is_empty(), "{context}");
        for leaf in leaves(&result) {
            assert_eq!(readings(leaf), with_end_pair(&expected), "{context}");
            assert!(printed(leaf).contains(needle), "{context}");
            assert_ne!(leaf["reason"], "indeterminate", "{context}");
            assert!(marks(leaf).is_empty(), "{context}");
        }
        assert!(run_marks(&result).is_empty(), "{context}");
        let strict = execute_edited(
            &kore,
            &initial,
            modality,
            ExecutionStrategy::All,
            |request| request.reading_mode = ReadingModeArg::Strict,
        );
        let context = format!("{program} strict under {modality:?}: {strict:#}");
        assert!(!leaves(&strict).is_empty(), "{context}");
        for leaf in leaves(&strict) {
            assert_eq!(leaf["cause"]["kind"], "open-point", "{context}");
            assert_eq!(
                leaf["cause"]["parameter"], "float-literal-above-range",
                "{context}"
            );
            assert!(readings(leaf).is_empty(), "{context}");
        }
    }
}

/// krust's pick at float-literal-above-range at a run's start: the initial configuration's
/// `1.0e400 *Float 0.5` is evaluated in the run's reading scope, which takes the pick, gives
/// +Infinity and records it on every leaf; a strict run stops at the row there. `Infinity *Float
/// 0.5` is kk:t849-float-arith-infinite-operand's point infinite-operand, so the run records its
/// default `infinity-limit` and its premise float-infinity-token-order's `ends` beside the pick
/// (re-pinned, FLOATINF: the product was IEEE 754's, resting on no row).
#[test]
fn the_start_takes_and_records_krusts_pick_at_an_above_range_literal() {
    assert_above_range_pick_beside(
        LITERALS,
        "id(1.0e400 *Float 0.5)",
        "Infinity",
        &[
            ("float-arith-infinite-operand", "infinity-limit"),
            ("float-infinity-token-order", "ends"),
        ],
    );
}

/// Two Float literals of one stored text are one term and read nothing: `fmiss(1.0e400)` matches
/// `fmiss(1.0e400)` (and `10.0e399`, the same exact rational) in every mode. A subject that
/// krust's pick reads as the same infinity, `Infinity`, is no separate value under the pick,
/// which the term layer does not identify with the literal, so that step stays undecided.
///
/// The match takes no reading: the default run records only [`end_pair`] at the `done(0)` its
/// rule wrote, and a strict run reaches that state and halts there at its count
/// ([`assert_stops_at_end_count`]), not at float-literal-above-range. (Moved: both modes ended at
/// `done(0)` recording nothing.)
#[test]
fn an_above_range_left_hand_side_matches_its_own_literal_without_a_reading() {
    for program in ["fmiss(1.0e400)", "fmiss(10.0e399)"] {
        let (kore, initial) = compile(LITERALS, program);
        for strict in [false, true] {
            let result = execute_edited(
                &kore,
                &initial,
                ResultModalityOutput::PathSet,
                ExecutionStrategy::All,
                |request| {
                    if strict {
                        request.reading_mode = ReadingModeArg::Strict;
                    }
                },
            );
            let context = format!("{program} strict={strict}: {result:#}");
            assert!(!leaves(&result).is_empty(), "{context}");
            for leaf in leaves(&result) {
                if strict {
                    assert_stops_at_end_count(leaf, &context);
                } else {
                    assert_eq!(readings(leaf), end_pair(), "{context}");
                }
                assert!(
                    printed(leaf).contains("\\dv{SortInt{}}(\"0\")"),
                    "{context}"
                );
            }
        }
    }
    let (kore, initial) = compile(LITERALS, "fmiss(Infinity)");
    let result = execute(&kore, &initial, ResultModalityOutput::PathSet);
    assert!(!leaves(&result).is_empty(), "{result:#}");
    for leaf in leaves(&result) {
        assert_eq!(leaf["reason"], "indeterminate", "{result:#}");
    }
}

/// The ceil equations of `^Int` and `^%Int` the backend reads as k-rust's own, a reading of an
/// open point (AM-12), are those its loaded rules name by their `Source`, the embedded
/// `domains.md`: exactly its sentences at :3082 and :3083, one per hook.
#[test]
fn k_rusts_own_power_ceil_equations_are_known_by_their_source() {
    let (kore, _) = compile(OUTSIDE_BOTTOM, "upd(0)");
    let definition = k_rust_backend::definition::BackendDefinition::internalize(
        &k_rust::kore::parser::parse_definition(&kore).unwrap(),
        "MAIN",
    )
    .unwrap();
    let mut found = Vec::new();
    for rule in definition
        .ceil_theory()
        .values()
        .flat_map(|groups| groups.values().flatten())
    {
        let k_rust_backend::term::TermKind::Application { symbol, .. } = rule.lhs.kind() else {
            continue;
        };
        let Some(hook @ ("INT.pow" | "INT.powmod")) = symbol.attributes.hook.as_deref() else {
            continue;
        };
        for origin in &rule.attributes.origins {
            if origin.source.as_deref() == Some("Source(krust-builtin://domains.md)") {
                let line = origin
                    .location
                    .as_deref()
                    .and_then(|location| location.strip_prefix("Location("))
                    .and_then(|location| location.split(',').next())
                    .unwrap_or_default()
                    .to_owned();
                found.push((hook.to_owned(), line));
            }
        }
    }
    found.sort();
    assert_eq!(
        found,
        [
            ("INT.pow".to_owned(), "3082".to_owned()),
            ("INT.powmod".to_owned(), "3083".to_owned())
        ]
    );
}

/// kk:t356-list-off-range and kk:t202-int-pow-negative: a `LIST` operation off its range and a
/// negative power are open points, whose policy's reading a default-mode run takes and records on
/// every leaf (no mark): `no-value` off the list (`upd(5)`, the from-end band `upd(-1)`, `rng`,
/// `ul`, `get(5)`, `make(-1)`, `st(5, 0, ..)` whose match rests on it, and `skip(5)`, an operand
/// the decided `#if` discards, whose definedness is its value's) and at `2 ^Int -1`;
/// `integer-power` at `1 ^Int -3` (`one(-3)`). A strict run stops at each, `open(<parameter>)`,
/// taking no reading.
///
/// Where the reading is `no-value` and it is the right-hand side that has no value (all but
/// `st(5, 0, ..)`, whose left-hand side then does not match, and `one(-3)`, whose power is 1), the
/// rule applies with an undefined result, so the step also takes rule-blocks-with-undefined-
/// result's default `applied-blocks` (kk:t03-applied-rule-blocks): the start has no successor
/// and is not final, where under `undefined-rhs-does-not-block` it would be final. Each such
/// leaf records it beside the point's reading. `one(-3)`'s step is taken: its leaf ends at the
/// state its rule wrote and records [`end_pair`] too; `st(5, 0, ..)` stays at its start, which no
/// rule wrote. A strict run stops at the point before any end.
#[test]
fn the_list_and_power_points_are_readings_not_marks() {
    let source = OUTSIDE_BOTTOM
        .replace("| done(KItem)", "| one(Int) | done(KItem)")
        .replace(
            "  rule upd(I)",
            "  rule one(E) => done(1 ^Int E)\n  rule upd(I)",
        );
    let list = ("list-off-range", "no-value");
    let power = ("int-pow-negative", "no-value");
    // Each program, its point and reading, whether the step applies with an undefined result,
    // and whether it is taken to a state the rule wrote.
    for (program, (parameter, reading), blocks, wrote) in [
        ("upd(5)", list, true, false),
        ("upd(-1)", list, true, false),
        ("rng(2)", list, true, false),
        ("rng(-1)", list, true, false),
        ("ul(1)", list, true, false),
        ("ul(-1)", list, true, false),
        ("get(5)", list, true, false),
        ("make(-1)", list, true, false),
        ("skip(5)", list, true, false),
        ("st(5, 0, ListItem(1))", list, false, false),
        ("pow(-1)", power, true, false),
        (
            "one(-3)",
            ("int-pow-negative", "integer-power"),
            false,
            true,
        ),
    ] {
        let (kore, initial) = compile(&source, program);
        let default = execute(&kore, &initial, ResultModalityOutput::PathSet);
        let mut expected = vec![(parameter.to_owned(), reading.to_owned())];
        if blocks {
            expected.push(applied_blocks());
        }
        if wrote {
            expected = with_end_pair(&expected);
        }
        for leaf in leaves(&default) {
            assert_eq!(readings(leaf), expected, "{program}: {default:#}");
            assert!(marks(leaf).is_empty(), "{program}: {default:#}");
        }
        let strict = execute_edited(
            &kore,
            &initial,
            ResultModalityOutput::PathSet,
            ExecutionStrategy::All,
            |request| request.reading_mode = ReadingModeArg::Strict,
        );
        let [leaf] = leaves(&strict).as_slice() else {
            panic!("{program}: one leaf: {strict:#}");
        };
        assert_eq!(leaf["reason"], "indeterminate", "{program}: {strict:#}");
        assert_eq!(leaf["cause"]["kind"], "open-point", "{program}: {strict:#}");
        assert_eq!(
            leaf["cause"]["parameter"], parameter,
            "{program}: {strict:#}"
        );
        assert!(readings(leaf).is_empty(), "{program}: {strict:#}");
    }
    // Within range every operation is determined and takes no reading, a list that is its own
    // update matched by value included: each leaf records only [`end_pair`], at the state its
    // rule wrote.
    for program in [
        "upd(0)",
        "rng(1)",
        "ul(0)",
        "get(0)",
        "st(0, 1, ListItem(1))",
        "one(3)",
    ] {
        let (kore, initial) = compile(&source, program);
        let default = execute(&kore, &initial, ResultModalityOutput::PathSet);
        for leaf in leaves(&default) {
            assert_eq!(readings(leaf), end_pair(), "{program}: {default:#}");
        }
    }
}

/// kk:t174-chr-off-range, kk:t206-collection-order-choice, kk:t178-replaceat-end-bound and
/// kk:t445-bytes2int-empty: `choice(.Map)` (collection-order-and-choice, `empty-no-value`), `replaceAtBytes` whose end is
/// the length (replaceat-end-bound, `description`, the replaced `Bytes`) and
/// `Bytes2Int(.Bytes, BE, Unsigned)` (bytes-to-int-empty, `zero`) and the partial
/// `decodeBytes("UTF-8", b"\xff")` (decodebytes-ill-formed-input, `no-value`,
/// kk:t541-decodebytes-ill-formed; moved: an `outside-domain` mark, cause: DECPART) are open
/// points whose default a
/// default-mode run takes and records on every leaf, with no mark. A strict run stops at each,
/// taking no reading: before the step at a partial hook, and, at the `total` `Bytes2Int`, when it
/// simplifies the step's result. (Moved: each was a silent `\bottom`, an `outside-domain` mark,
/// AM-7's value, or a silent 0.)
///
/// Where the reading gives no value (`ord`, `chr`, `cho`, `dec`), the rule applies with an undefined
/// result, so the step also takes rule-blocks-with-undefined-result's default `applied-blocks`
/// (kk:t03-applied-rule-blocks): the start has no successor and is not final, where under
/// `undefined-rhs-does-not-block` it would be final. Each such leaf records it beside the
/// point's reading; `rpl(1)` and `b2i` step to a value and take no such reading, and their leaf,
/// at the state the rule wrote, records [`end_pair`].
///
/// `ordChar("ab")` and `chrChar(-1)` have no value (kk:t174-chr-off-range, settled), no point of
/// the hook: their step reads rule-blocks-with-undefined-result alone, recording its
/// `applied-blocks` with no mark, and a strict run stops there, at that row. Moved: they were
/// kk:t174's registry row, `no-value` recorded beside `applied-blocks`, and a strict run stopped
/// at that row (cause: CHRROWS).
#[test]
fn the_registered_hook_points_are_readings_not_marks() {
    let source = OUTSIDE_BOTTOM;
    let (blocking, applied) = ("rule-blocks-with-undefined-result", "applied-blocks");
    for (program, parameter, reading, total, blocks) in [
        (r#"ord("ab")"#, blocking, applied, false, false),
        ("chr(-1)", blocking, applied, false, false),
        (
            "cho",
            "collection-order-and-choice",
            "empty-no-value",
            false,
            true,
        ),
        ("rpl(1)", "replaceat-end-bound", "description", false, false),
        ("b2i", "bytes-to-int-empty", "zero", true, false),
        (
            r#"dec(b"\xff")"#,
            "decodebytes-ill-formed-input",
            "no-value",
            false,
            true,
        ),
    ] {
        let (kore, initial) = compile(source, program);
        let default = execute(&kore, &initial, ResultModalityOutput::PathSet);
        assert!(!leaves(&default).is_empty(), "{program}: {default:#}");
        let mut expected = vec![(parameter.to_owned(), reading.to_owned())];
        if blocks {
            expected.push(applied_blocks());
        }
        // A step to a value (`rpl(1)`, `b2i`) ends at the state its rule wrote.
        if !blocks && parameter != blocking {
            expected = with_end_pair(&expected);
        }
        for leaf in leaves(&default) {
            assert_eq!(readings(leaf), expected, "{program}: {default:#}");
            assert!(marks(leaf).is_empty(), "{program}: {default:#}");
        }
        let strict = execute_edited(
            &kore,
            &initial,
            ResultModalityOutput::PathSet,
            ExecutionStrategy::All,
            |request| request.reading_mode = ReadingModeArg::Strict,
        );
        let [leaf] = leaves(&strict).as_slice() else {
            panic!("{program}: one leaf: {strict:#}");
        };
        if !total {
            assert_eq!(leaf["reason"], "indeterminate", "{program}: {strict:#}");
            assert_eq!(leaf["cause"]["kind"], "open-point", "{program}: {strict:#}");
        }
        assert!(
            leaf.to_string().contains(parameter),
            "{program}: {strict:#}"
        );
        assert!(readings(leaf).is_empty(), "{program}: {strict:#}");
    }
}

/// kk:t529-string2token-hooked-sort: `String2PInt("x")`, a partial function hooked
/// `STRING.string2token` at `Int`, of a text naming no integer, is the open point
/// string-to-token-no-element. A default-mode run takes its default `unnamed-element` and records
/// it on every leaf, with no mark; the reading rests on a `total` declaration, so at this partial
/// one the application is left unevaluated with its definedness unknown, and the step splits on
/// it. A strict run stops
/// there, taking no reading. `tok("7")` names 7 and reads nothing of the point; its leaf records
/// only [`end_pair`], at the `done(7)` its rule wrote. (Moved: an `outside-domain` mark on
/// k-rust's `\bottom`.)
#[test]
fn a_string_to_token_of_no_element_is_a_reading_not_a_mark() {
    let parameter = "string-to-token-no-element";
    let (kore, initial) = compile(OUTSIDE_BOTTOM, r#"tok("x")"#);
    let default = execute(&kore, &initial, ResultModalityOutput::PathSet);
    // Two leaves: the step under the application's definedness, stuck at `done(String2PInt("x"))`,
    // and the start kept under its negation (`trivial`), where the rule applies with an undefined
    // result, which takes rule-blocks-with-undefined-result's `applied-blocks`. The stepped leaf,
    // at the state its rule wrote, also records [`end_pair`]; the start, which no rule wrote,
    // does not.
    assert_eq!(leaves(&default).len(), 2, "{default:#}");
    for leaf in leaves(&default) {
        let read = [
            applied_blocks(),
            (parameter.to_owned(), "unnamed-element".to_owned()),
        ];
        let expected = if leaf["depth"] == 0 {
            read.to_vec()
        } else {
            with_end_pair(&read)
        };
        assert_eq!(readings(leaf), expected, "{default:#}");
        assert!(marks(leaf).is_empty(), "{default:#}");
    }
    let strict = execute_edited(
        &kore,
        &initial,
        ResultModalityOutput::PathSet,
        ExecutionStrategy::All,
        |request| request.reading_mode = ReadingModeArg::Strict,
    );
    let [leaf] = leaves(&strict).as_slice() else {
        panic!("one leaf: {strict:#}");
    };
    assert!(leaf.to_string().contains(parameter), "{strict:#}");
    assert!(readings(leaf).is_empty(), "{strict:#}");
    let (kore, initial) = compile(OUTSIDE_BOTTOM, r#"tok("7")"#);
    let default = execute(&kore, &initial, ResultModalityOutput::PathSet);
    assert!(!leaves(&default).is_empty(), "{default:#}");
    for leaf in leaves(&default) {
        assert_eq!(readings(leaf), end_pair(), "{default:#}");
        assert!(marks(leaf).is_empty(), "{default:#}");
    }
}

/// One backend serves default, strict and default runs in turn, of a rule holding an open
/// literal (`wide`) and of an equation holding one (`eq`): nothing a run stores lets the reading
/// one mode took reach a run in the other.
#[test]
fn one_backend_keeps_the_reading_modes_apart() {
    for program in ["wide(1)", "eq(1)"] {
        let (kore, initial) = compile(LITERALS, program);
        let mut backend = backend(&kore);
        let mut run = |mode| {
            let result = backend
                .execute_kore(ExecuteRequest {
                    reading_mode: mode,
                    result_modality: ResultModalityOutput::PathSet,
                    ..ExecuteRequest::new(initial.clone())
                })
                .unwrap();
            let result = serde_json::to_value(&result).unwrap();
            leaves(&result)
                .iter()
                .map(|leaf| (printed(leaf), leaf["reason"].clone(), readings(leaf)))
                .collect::<Vec<_>>()
        };
        let default = run(ReadingModeArg::Default);
        let strict = run(ReadingModeArg::Strict);
        assert!(
            default
                .iter()
                .all(|(_, _, read)| *read == with_end_pair(&residue())),
            "{program}: {default:?}"
        );
        assert!(
            strict.iter().all(|(_, _, read)| read.is_empty()),
            "{program}: {strict:?}"
        );
        assert_ne!(default, strict, "{program}");
        assert_eq!(run(ReadingModeArg::Default), default, "{program}");
        assert_eq!(run(ReadingModeArg::Strict), strict, "{program}");
    }
}

/// kk:t451-collection-member-order: one backend serves default, strict, default and strict
/// executions of `choice` at two items, of `keys_list` and of `Set2List`. Each leaves the
/// application unevaluated, taking no reading of the point, with no mark and no stop there, and
/// every run of a mode gives the same leaves, so nothing one run of the backend keeps changes
/// another's answer. Each run ends at the `done(..)` its rule wrote: a default run records
/// [`end_pair`] there, and a strict run reaches the same state and halts at its count
/// ([`assert_stops_at_end_count`]; moved: both modes gave equal, unrecorded leaves). (Moved: a
/// default one took `value-order` and recorded it, and a strict one stopped at
/// `open(collection-member-order)` also after a default run had taken the member; before that a
/// default `choice` took the first stored member marked `item`.)
#[test]
fn one_backend_leaves_a_choice_unevaluated_in_every_run() {
    for program in ["choiceMap(1)", "choiceSet(1)", "keys(1)", "s2l(1)"] {
        let (kore, initial) = compile(COLLECTIONS, program);
        let mut backend = backend(&kore);
        let mut run = |mode| {
            let result = backend
                .execute_kore(ExecuteRequest {
                    reading_mode: mode,
                    result_modality: ResultModalityOutput::PathSet,
                    ..ExecuteRequest::new(initial.clone())
                })
                .unwrap();
            let result = serde_json::to_value(&result).unwrap();
            leaves(&result)
                .iter()
                .map(|leaf| {
                    (
                        printed(leaf),
                        leaf["reason"].clone(),
                        leaf.to_string().contains("collection-member-order"),
                        leaf["cause"].clone(),
                        readings(leaf),
                        marks(leaf),
                    )
                })
                .collect::<Vec<_>>()
        };
        let default = run(ReadingModeArg::Default);
        let strict = run(ReadingModeArg::Strict);
        assert!(!default.is_empty(), "{program}: {default:?}");
        for (_, reason, member, _, read, marked) in &default {
            assert_ne!(reason, "indeterminate", "{program}: {default:?}");
            assert!(!member, "{program}: {default:?}");
            assert_eq!(*read, end_pair(), "{program}: {default:?}");
            assert!(marked.is_empty(), "{program}: {default:?}");
        }
        // The strict run reaches the same states and halts at their count, nowhere at the member.
        assert_eq!(strict.len(), default.len(), "{program}: {strict:?}");
        for ((state, reason, member, stopped, read, marked), (expected, ..)) in
            strict.iter().zip(&default)
        {
            assert_eq!(state, expected, "{program}");
            assert_eq!(reason, "indeterminate", "{program}: {strict:?}");
            assert!(!member, "{program}: {strict:?}");
            assert_end_pair_cause(stopped, &format!("{program}: {strict:?}"));
            assert!(read.is_empty(), "{program}: {strict:?}");
            assert!(marked.is_empty(), "{program}: {strict:?}");
        }
        assert_eq!(run(ReadingModeArg::Default), default, "{program}");
        assert_eq!(run(ReadingModeArg::Strict), strict, "{program}");
    }
}

/// GAP K3: a request's own out-of-range literal (here the program's) is read by every path: in
/// default mode every leaf of an execution and every state of a search records the reading; in
/// strict mode the request is refused, naming open(mint-literal-out-of-range). GAP A2: a Float
/// request literal is determined (AM-8), `1.0e400` and `Infinity` among them. Each leaf and the
/// search state at the `done(..)` its rule wrote also record [`end_pair`]; the search's start,
/// which no rule wrote, does not.
#[test]
fn an_open_literal_of_the_request_records_the_reading() {
    assert_read(LITERALS, "mid(256p8)", true);
    assert_read(LITERALS, "mid(255p8)", false);
    assert_read(LITERALS, "id(1.0e400)", false);
    assert_read(LITERALS, "id(Infinity)", false);
    assert_read(LITERALS, "id(0.5)", false);
    let (kore, initial) = compile(LITERALS, "mid(256p8)");
    let search = SearchRequest {
        search_type: SearchTypeArg::All,
        ..SearchRequest::new(initial.clone())
    };
    let response = serde_json::to_value(backend(&kore).search_kore(search).unwrap()).unwrap();
    let states = response["states"].as_array().unwrap();
    assert!(!states.is_empty(), "{response:#}");
    // The start, which no rule wrote, records the residue alone; the `done(..)` its rule wrote
    // records [`end_pair`] beside it, and so does the search's list.
    for state in states {
        let expected = if state["depth"] == 0 {
            residue()
        } else {
            with_end_pair(&residue())
        };
        assert_eq!(readings(state), expected, "{response:#}");
    }
    assert!(run_marks(&response).is_empty(), "{response:#}");
    assert_eq!(
        readings_list(&response["readings"]),
        with_end_pair(&residue()),
        "{response:#}"
    );
    // A strict search stops at its initial state, taking no reading, and does not explore it.
    let strict = serde_json::to_value(
        backend(&kore)
            .search_kore(SearchRequest {
                search_type: SearchTypeArg::All,
                reading_mode: ReadingModeArg::Strict,
                ..SearchRequest::new(initial)
            })
            .unwrap(),
    )
    .unwrap();
    assert!(
        strict["states"].as_array().is_none_or(Vec::is_empty),
        "{strict:#}"
    );
    assert!(
        strict.to_string().contains("mint-literal-out-of-range"),
        "{strict:#}"
    );
}

/// A list of `{parameter, reading}`, as (parameter, reading).
fn readings_list(list: &Value) -> Vec<(String, String)> {
    readings(&serde_json::json!({ "readings": list }))
}

/// A search's completeness verdict that rests on a reading records it: `m(257p8)` may match
/// `m(0p8)` under some reading, so deciding that no further result exists took the reading
/// `residue` (under it `257p8` is `1p8`, apart from `0p8`). In strict mode further results may
/// exist.
#[test]
fn a_search_completeness_verdict_records_its_reading() {
    const SOURCE: &str = r#"
module MAIN
  imports INT
  imports MINT
  syntax MInt{8}
  syntax Pgm ::= m(MInt{8}) | n()
  configuration <k> $PGM:Pgm </k>
  rule m(257p8) => n()
endmodule
"#;
    let (kore, initial) = compile(SOURCE, "m(0p8)");
    let search = |mode| {
        serde_json::to_value(
            backend(&kore)
                .search_kore(SearchRequest {
                    search_type: SearchTypeArg::All,
                    max_results: Some(1),
                    reading_mode: mode,
                    ..SearchRequest::new(initial.clone())
                })
                .unwrap(),
        )
        .unwrap()
    };
    let default = search(ReadingModeArg::Default);
    assert_eq!(
        readings_list(&default["readings"]),
        residue(),
        "{default:#}"
    );
    let strict = search(ReadingModeArg::Strict);
    assert!(readings_list(&strict["readings"]).is_empty(), "{strict:#}");
    assert_ne!(
        default["incomplete"], strict["incomplete"],
        "{default:#}\n{strict:#}"
    );
}

/// GAP K3: the `<k>` cell key of a rule holding an open literal does not read the literal's
/// value, so the rule is attempted on a configuration whose head is `255p8`, which the literal
/// `256p8` names in another model, and the stuck leaf records the reading `residue`. GAP A2:
/// `1.0e400` is above range (float-literal-above-range, decided `rest`), so a rule holding it
/// (`KEYED_FLOAT`, the definition K3 wrote here) keys no value and is attempted on the largest
/// finite value too; a default-mode run's match reads the literal as +Infinity, krust's pick,
/// apart from that value, so the leaf is stuck at it, records the pick, and is unmarked.
const KEYED_LITERAL: &str = r#"
module MAIN
  imports INT
  imports MINT
  syntax MInt{8} ::= m8() [function]
  syntax Pgm ::= go(Int)
  configuration <k> $PGM:Pgm </k>
  rule [m8]: m8() => 1p8
  rule [top]: <k> 256p8 => 0 ... </k>
  rule [go]: <k> go(_) => 255p8 ... </k>
endmodule
"#;

const KEYED_FLOAT: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  syntax Pgm ::= go(Int)
  configuration <k> $PGM:Pgm </k>
  rule [top]: <k> 1.0e400 => 0 ... </k>
  rule [go]: <k> go(_) => 1.7976931348623157e308 ... </k>
endmodule
"#;

#[test]
fn a_rule_keyed_by_an_open_literal_is_attempted_whatever_the_head() {
    assert_read(KEYED_LITERAL, "go(1)", true);
    assert_marked(KEYED_FLOAT, "go(1)", &[]);
    assert_above_range_pick(KEYED_FLOAT, "go(1)", "1.7976931348623157e+308");
}

/// Every leaf of a strict run of `program` stopped at a step depending on
/// mint-literal-out-of-range, taking no reading of it (an `open-point` cause): none is a
/// final configuration, in either modality.
fn assert_strict_open(source: &str, program: &str) {
    let (kore, initial) = compile(source, program);
    for modality in MODALITIES {
        let strict = execute_edited(
            &kore,
            &initial,
            modality,
            ExecutionStrategy::All,
            |request| request.reading_mode = ReadingModeArg::Strict,
        );
        let context = format!("{program} under {modality:?}: {strict:#}");
        assert!(!leaves(&strict).is_empty(), "{context}");
        for leaf in leaves(&strict) {
            assert_eq!(leaf["cause"]["kind"], "open-point", "{context}");
            assert_eq!(
                leaf["cause"]["parameter"], "mint-literal-out-of-range",
                "{context}"
            );
            assert!(readings(leaf).is_empty(), "{context}");
        }
    }
}

/// A rule whose condition reads an equation holding an out-of-range literal on its left-hand
/// side, with an owise sibling: `isz(256p8)` is `isz(0p8)` under the reading `residue`, another
/// element under another reading.
const LITERAL_CONDITION: &str = r#"
module MAIN
  imports INT
  imports MINT
  imports BOOL
  syntax Bool ::= isz(MInt{8}) [function]
  syntax MInt{8} ::= f(Int) [function]
  syntax Pgm ::= g(MInt{8}) | go(Int) | yes() | no() | done(KItem)
  configuration <k> $PGM:Pgm </k>
  rule isz(256p8) => true
  rule isz(_) => false [owise]
  rule f(0) => 256p8
  rule f(1) => 1p8
  rule g(X) => yes() requires isz(X)
  rule g(_) => no() [owise]
  rule go(I) => done(f(I))
endmodule
"#;

/// A strict run whose only route passes an equation holding an out-of-range literal that may
/// apply stops at a step depending on the parameter, taking no reading of it, never with a
/// final leaf: the literal in the equation's result (`eq(1)`
/// through `lim() => 256p8`) and in its left-hand side read by a rule's condition (`g(0p8)`
/// through `isz(256p8) => true`). In default mode both take the residue and record the reading.
/// An equation whose left-hand side matches the subject under no reading takes none (`go(1)`:
/// `f(0) => 256p8` does not match `f(1)`).
#[test]
fn a_strict_run_through_an_equation_holding_an_open_literal_ends_open() {
    assert_strict_open(LITERALS, "eq(1)");
    assert_strict_open(LITERAL_CONDITION, "g(0p8)");
    assert_read(LITERAL_CONDITION, "g(0p8)", true);
    let (kore, initial) = compile(LITERAL_CONDITION, "g(0p8)");
    let default = execute(&kore, &initial, ResultModalityOutput::PathSet);
    assert_eq!(leaves(&default).len(), 1, "{default:#}");
    assert!(printed(&leaves(&default)[0]).contains("yes"), "{default:#}");
    assert_read(LITERAL_CONDITION, "go(1)", false);
}

/// A strict run's own out-of-range literal stops it at its initial state, taking no reading, a leaf, not a
/// refusal of the request.
#[test]
fn a_strict_run_of_a_request_holding_an_open_literal_ends_open() {
    assert_strict_open(LITERALS, "mid(256p8)");
}

/// A rule whose result needs the definedness of `h(1p8)`, beside `claim`, a ceil sentence of `h`
/// (or nothing).
fn literal_ceil(claim: &str) -> String {
    format!(
        r#"
module MAIN
  imports INT
  imports MINT
  imports BOOL
  syntax MInt{{8}}
  syntax MInt{{8}} ::= h(MInt{{8}}) [function]
  syntax Pgm ::= a(MInt{{8}}) | b(MInt{{8}})
  configuration <k> $PGM:Pgm </k>
  rule a(X) => b(h(X))
  {claim}
endmodule
"#
    )
}

/// A ceil sentence K source writes is a `simplification` claim, and at the unhooked `h` it is
/// withheld in every mode (kk:t217-simp-ens, ruling a8 Q-M3): no sentence of the theory, so no
/// site reads anything of it, the out-of-range literal `256p8` it holds included. The step to
/// `b(h(1p8))` reads `h` as without the claim: `h` has no equation, so the step's undefined part is
/// not shown empty, and kk:t03-applied-rule-blocks decides it. With the claim and without it
/// alike, every leaf of a strict run stops at rule-blocks-with-undefined-result taking no reading,
/// never at mint-literal-out-of-range, and a default run takes `applied-blocks` and no `residue`.
/// (Moved: the claim was read, a strict run stopped at its literal and a default run took
/// `residue`; cause: 65e48f94df and 8a85744178 (MAINFIX-2, MAINFIX-4), which withhold the claim
/// and read none of its literals. Re-aimed as the CLI's
/// `kprove_withholds_a_ceil_claim_holding_an_open_literal_and_reads_no_literal` was, fc445a98e8;
/// the mechanism of an open literal in a sentence a step reads stays pinned by the strict runs of
/// `LITERAL_CONDITION` and `LITERALS` here.)
#[test]
fn a_ceil_claim_holding_an_open_literal_is_withheld_and_its_literal_never_read() {
    for claim in [
        "rule #Ceil(h(X)) => {X ==MInt 256p8 #Equals false} [simplification]",
        "",
    ] {
        let (kore, initial) = compile(&literal_ceil(claim), "a(1p8)");
        for modality in MODALITIES {
            let strict = execute_edited(
                &kore,
                &initial,
                modality,
                ExecutionStrategy::All,
                |request| request.reading_mode = ReadingModeArg::Strict,
            );
            let context = format!("{claim:?} strict {modality:?}: {strict:#}");
            assert!(!leaves(&strict).is_empty(), "{context}");
            for leaf in leaves(&strict) {
                assert_eq!(leaf["reason"], "indeterminate", "{context}");
                assert_eq!(leaf["cause"]["kind"], "open-point", "{context}");
                assert_eq!(
                    leaf["cause"]["parameter"], "rule-blocks-with-undefined-result",
                    "{context}"
                );
                assert!(readings(leaf).is_empty(), "{context}");
            }
            // A default run takes `applied-blocks` at the step: the part where `h(1p8)` has no
            // value gives no successor (a `trivial` leaf), the rest reaches `b(h(1p8))`, which
            // also records the end pair. No leaf reads the literal, and none is marked.
            let default = execute(&kore, &initial, modality);
            let context = format!("{claim:?} default {modality:?}: {default:#}");
            let applied = vec![(
                "rule-blocks-with-undefined-result".to_owned(),
                "applied-blocks".to_owned(),
            )];
            let mut found = leaves(&default)
                .iter()
                .map(|leaf| {
                    assert!(marks(leaf).is_empty(), "{context}");
                    (leaf["reason"].as_str().unwrap().to_owned(), readings(leaf))
                })
                .collect::<Vec<_>>();
            found.sort();
            assert_eq!(
                found,
                [
                    ("stuck".to_owned(), with_end_pair(&applied)),
                    ("trivial".to_owned(), applied.clone()),
                ],
                "{context}"
            );
            assert!(run_marks(&default).is_empty(), "{context}");
        }
    }
}

/// The backend's own executions, for what the facade does not reach: several initial patterns
/// sharing one run, and a console.
mod backend_runs {
    use super::*;
    use k_rust_backend::{
        evaluation::EvaluationMode,
        rewrite::{
            ExecutionMode, ExecutionOptions, ExecutionResult, Pattern as BackendPattern,
            execute_disjunction_with_solver_and_observer, execute_with_io_state,
        },
        search::ResultModality,
        smt::NoSolver,
        transition::ExecutionIoState,
    };

    fn internal(kore: &str, initial: &Pattern) -> (Backend, BackendPattern) {
        let mut backend = backend(kore);
        let definition = backend.select_definition(None).unwrap();
        let pattern = definition
            .admit_unverified(initial, &[])
            .internalize_pattern()
            .unwrap();
        (backend, pattern)
    }

    /// The marks on each leaf, read through the diagnostics' debug form (`hook` and `class`).
    fn leaf_marks(result: &ExecutionResult) -> Vec<usize> {
        result
            .leaves
            .iter()
            .map(|leaf| {
                format!("{:?}", leaf.diagnostics)
                    .matches("ImplementationChosenValue")
                    .count()
            })
            .collect()
    }

    const LOOP: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  syntax Pgm ::= loop(Int, Float) | done(Int)
  configuration <k> $PGM:Pgm </k>
  rule [hit]: loop(N, F) => done(N) requires Float2Int(F) ==Int 3
  rule loop(N, F) => loop(N -Int 1, F) requires N >Int 0 [priority(60)]
  rule loop(0, _) => done(0) [priority(60)]
endmodule
"#;

    /// The sequential step keeps one refutation memo for the run, shared by its initial
    /// patterns. `hit`'s condition is refuted through the rounding of the tie 2.5 (k-rust's 2)
    /// on the first pattern; a memo that stored that refutation would answer the second
    /// pattern's attempt without reading the rounding, and that path's leaf would carry no mark.
    /// A refutation that read an open value is not stored, so every leaf is marked. (Moved: the
    /// condition read the letter case of `Base2String`, the mark `letter-case`, now the open
    /// point base2string-letter-case, and before that the listing of `keys_list`, the mark
    /// `order`, now the open point collection-member-order, kk:t451-collection-member-order.)
    #[test]
    fn a_refutation_that_read_an_open_value_is_not_reused_without_its_mark() {
        let (kore, initial) = compile(LOOP, "loop(2, 2.5)");
        let (mut backend, pattern) = internal(&kore, &initial);
        let definition = backend.select_definition(None).unwrap();
        let result = execute_disjunction_with_solver_and_observer(
            &definition,
            vec![pattern.clone(), pattern],
            ExecutionOptions {
                mode: ExecutionMode::Any,
                result_modality: ResultModality::PathSet,
                evaluation: EvaluationMode::Execution,
                ..ExecutionOptions::default()
            },
            &NoSolver,
            |_| {},
        );
        assert_eq!(result.leaves.len(), 2, "{result:#?}");
        assert!(
            leaf_marks(&result).iter().all(|count| *count == 1),
            "{:?}: {result:#?}",
            leaf_marks(&result)
        );
    }

    const READ: &str = r#"
module MAIN
  imports INT
  imports STRING
  imports K-IO
  syntax Pgm ::= rd(Int) | done(IOString)
  configuration <k> $PGM:Pgm </k>
  rule rd(N) => done(#read(0, N))
endmodule
"#;

    /// How many characters a `#read` returns is the file's, as its characters are: the read
    /// touches only the environment, whose console contract gives every character that remains up
    /// to the length (docs/compatibility.md, "Strings and their literals"). So no read is marked,
    /// of two characters or one, in an execution and in the backend's executions with default
    /// options, which run in `Proof`.
    #[test]
    fn no_read_is_marked_whatever_its_count() {
        for program in ["rd(2)", "rd(1)"] {
            let (kore, initial) = compile(READ, program);
            let (mut backend, pattern) = internal(&kore, &initial);
            let definition = backend.select_definition(None).unwrap();
            for evaluation in [EvaluationMode::Execution, EvaluationMode::Proof] {
                let result = execute_with_io_state(
                    &definition,
                    pattern.clone(),
                    ExecutionOptions {
                        evaluation,
                        ..ExecutionOptions::default()
                    },
                    ExecutionIoState::new(b"AB".to_vec()),
                );
                assert_eq!(
                    leaf_marks(&result),
                    [0],
                    "{program}, {evaluation:?}: {result:#?}"
                );
            }
        }
    }

    const CONSOLE: &str = r#"
module MAIN
  imports INT
  imports STRING
  imports K-IO
  syntax Pgm ::= echo(Int) | wr(String) | pc(Int)
  configuration <k> $PGM:Pgm </k>
  rule echo(N) => #write(1, {#read(0, N)}:>String)
  rule wr(S) => #write(1, S)
  rule pc(I) => #putc(1, I)
endmodule
"#;

    /// k-rust's console contract (docs/compatibility.md, "Strings and their literals"): the file
    /// behind descriptor 0 holds one character per input byte, the code point of its value, and
    /// the files behind descriptors 1 and 2 are written one byte per character, its code point,
    /// so writing back what a run read reproduces its bytes, and no value is marked. A character
    /// above U+00FF has no place in that presentation, where the text's files hold any
    /// character: `#write` of one, and `#putc` of a value above 255, are refused and write
    /// nothing (a k-rust deviation; no file is both written and read in one run, so a run
    /// cannot read back what it wrote).
    #[test]
    fn the_console_presents_each_byte_as_one_character_up_to_u00ff() {
        let input = vec![0xff, 0x80, 0x00, b'A', 0xe9];
        for (program, written) in [
            ("echo(5)", Some(input.clone())),
            (r#"wr("aé")"#, Some(vec![b'a', 0xe9])),
            ("pc(233)", Some(vec![0xe9])),
            (r#"wr("aā")"#, None),
            ("pc(257)", None),
        ] {
            let (kore, initial) = compile(CONSOLE, program);
            let (mut backend, pattern) = internal(&kore, &initial);
            let definition = backend.select_definition(None).unwrap();
            let result = execute_with_io_state(
                &definition,
                pattern,
                ExecutionOptions {
                    evaluation: EvaluationMode::Execution,
                    ..ExecutionOptions::default()
                },
                ExecutionIoState::new(input.clone()),
            );
            let [leaf] = result.leaves.as_slice() else {
                panic!("{program}: one leaf expected: {result:#?}");
            };
            let bytes = leaf
                .io
                .transcript()
                .iter()
                .filter(|entry| entry.descriptor == 1)
                .flat_map(|entry| entry.bytes.iter().copied())
                .collect::<Vec<_>>();
            match written {
                Some(written) => {
                    assert_eq!(bytes, written, "{program}: {result:#?}");
                    assert!(
                        !format!("{:?}", leaf.halt_reason).contains("UnsupportedHook"),
                        "{program}: {result:#?}"
                    );
                }
                None => {
                    assert!(bytes.is_empty(), "{program}: {result:#?}");
                    assert!(
                        format!("{:?}", leaf.halt_reason).contains("UnsupportedHook"),
                        "{program}: {result:#?}"
                    );
                }
            }
            // `#read(0, 5)` takes the five characters the file holds, which the console contract
            // gives; neither it nor the presentation is marked.
            assert_eq!(leaf_marks(&result), [0], "{program}: {result:#?}");
        }
    }

    const EFFECTS: &str = r#"
module MAIN
  imports INT
  imports BOOL
  imports K-EQUAL
  imports K-IO
  imports STRING
  imports SET
  imports MAP
  imports LIST
  syntax Pgm ::= "pAnd" | "pOr" | "pAndThen" | "pImplies" | "pImpliesWrite" | "pRelevant"
               | "pPure" | "pEmpty" | "pIte" | "pNest" | "pFun" | "pWrite" | "pCondAnd"
               | "pCondIte" | "pAnyIte" | "pAnyFunIte" | "pAnyCond" | "pAnyCondIte"
               | "pIteOnly" | "pSet" | "pSetRev" | "pMap" | "pMapRev" | "pList" | "pListRev"
  syntax KItem ::= res(K)
  configuration <k> $PGM:Pgm </k>
  rule pAnd => (false andBool (#getc(0) ==K 65)) ~> #getc(0)
  rule pOr => (true orBool (#getc(0) ==K 65)) ~> #getc(0)
  rule pAndThen => (false andThenBool (#getc(0) ==K 65)) ~> #getc(0)
  rule pImplies => (false impliesBool (#getc(0) ==K 65)) ~> #getc(0)
  rule pImpliesWrite => (false impliesBool wrote(#write(1, "y"))) ~> #getc(0)
  rule pRelevant => (true andBool (#getc(0) ==K 65)) ~> #getc(0)
  rule pPure => (false andBool (1 ==Int 1)) ~> #getc(0)
  rule pEmpty => (false andBool wrote(#write(1, substrString("a", 0, 0)))) ~> #getc(0)
  syntax Bool ::= wrote(K) [function, total]
  rule wrote(_) => true
  rule pIte => #if true #then .K #else #write(1, "x") #fi ~> #getc(0)
  rule pNest => (false andBool (true orBool (#getc(0) ==K 65))) ~> #getc(0)
  syntax Bool ::= rd() [function]
  rule rd() => #getc(0) ==K 65
  rule pFun => (false andBool rd()) ~> #getc(0)
  rule pWrite => (false andBool wrote(#write(1, "x"))) ~> #getc(0)
  syntax Int ::= g() [function] | g3() [function]
  rule g() => 1 requires false andBool (#getc(0) ==K 65)
  rule g() => 2 [owise]
  rule pCondAnd => res(g()) ~> #getc(0)
  rule g3() => 1 requires #if true #then true #else wrote(#write(1, "x")) #fi
  rule g3() => 2 [owise]
  rule pCondIte => res(g3()) ~> #getc(0)
  syntax KItem ::= viaAny(Int)
  rule viaAny(N) => #getc(N) [anywhere]
  syntax K ::= fa() [function, total]
  rule fa() => viaAny(0)
  rule pAnyIte => #if true #then .K #else viaAny(0) #fi ~> #getc(0)
  rule pAnyFunIte => #if true #then .K #else fa() #fi ~> #getc(0)
  syntax Int ::= g4() [function] | g5() [function]
  rule g4() => 1 requires false andBool wrote(fa())
  rule g4() => 2 [owise]
  rule pAnyCond => res(g4()) ~> #getc(0)
  rule g5() => 1 requires #if true #then true #else wrote(fa()) #fi
  rule g5() => 2 [owise]
  rule pAnyCondIte => res(g5()) ~> #getc(0)
  rule pIteOnly => #if true #then .K #else #write(1, "x") #fi
  syntax KItem ::= zz(Int) | aa(Int)
  syntax Int ::= aOfSet(Set) [function] | aOfMap(Map) [function] | aOfList(List) [function]
  rule aOfSet(SetItem(aa(I)) _) => I
  rule aOfMap((aa(I) |-> _) _) => I
  rule aOfList(ListItem(aa(I)) ListItem(zz(_))) => I
  rule aOfList(ListItem(zz(_)) ListItem(aa(I))) => I
  rule pSet => aOfSet(SetItem(zz({#getc(0)}:>Int)) SetItem(aa({#getc(0)}:>Int)))
  rule pSetRev => aOfSet(SetItem(aa({#getc(0)}:>Int)) SetItem(zz({#getc(0)}:>Int)))
  rule pMap => aOfMap((zz({#getc(0)}:>Int) |-> 1) (aa({#getc(0)}:>Int) |-> 2))
  rule pMapRev => aOfMap((aa({#getc(0)}:>Int) |-> 1) (zz({#getc(0)}:>Int) |-> 2))
  rule pList => aOfList(ListItem(zz({#getc(0)}:>Int)) ListItem(aa({#getc(0)}:>Int)))
  rule pListRev => aOfList(ListItem(aa({#getc(0)}:>Int)) ListItem(zz({#getc(0)}:>Int)))
endmodule
"#;

    /// The marks of the run's one leaf and the run's list, by hook, and the code its last
    /// `#getc(0)` read; with Z3 when `z3` holds, without a solver otherwise.
    fn effect_run(program: &str, z3: bool) -> (Vec<String>, Vec<String>, Option<&'static str>) {
        effect_run_with(program, z3, true)
    }

    /// [`effect_run`], with a console (input `AB`) only when `console` holds.
    fn effect_run_with(
        program: &str,
        z3: bool,
        console: bool,
    ) -> (Vec<String>, Vec<String>, Option<&'static str>) {
        let (kore, initial) = compile(EFFECTS, program);
        let (mut backend, pattern) = internal(&kore, &initial);
        let definition = backend.select_definition(None).unwrap();
        let options = ExecutionOptions {
            evaluation: EvaluationMode::Execution,
            ..ExecutionOptions::default()
        };
        let io = ExecutionIoState::new(b"AB".to_vec());
        let result = if z3 {
            #[cfg(feature = "z3-inference")]
            {
                let solver = k_rust_backend::smt::Z3Solver::new(&definition).unwrap();
                k_rust_backend::rewrite::execute_disjunction_with_solver_and_io_state_and_observer_with_initial_status(
                    &definition,
                    vec![pattern],
                    options,
                    &solver,
                    io,
                    |_| {},
                )
                .0
            }
            #[cfg(not(feature = "z3-inference"))]
            unreachable!("no Z3 in this build")
        } else if console {
            execute_with_io_state(&definition, pattern, options, io)
        } else {
            k_rust_backend::rewrite::execute(&definition, pattern, options)
        };
        assert_eq!(result.leaves.len(), 1, "{program}: {result:#?}");
        let leaf = format!("{:?}", result.leaves[0].pattern);
        let read = ["65", "66"]
            .into_iter()
            .find(|code| leaf.contains(&format!("\"{code}\"")));
        let mut marks: Vec<String> = result.leaves[0]
            .diagnostics
            .iter()
            .filter_map(|diagnostic| {
                if let k_rust_backend::diagnostic::BackendDiagnostic::ImplementationChosenValue {
                    hook,
                    class,
                } = diagnostic
                {
                    Some(format!("{hook}/{}", class.name()))
                } else {
                    None
                }
            })
            .collect();
        marks.sort();
        let mut listed: Vec<String> = result
            .implementation_chosen_values
            .iter()
            .map(|chosen| format!("{}/{}", chosen.hook, chosen.class.name()))
            .collect();
        listed.sort();
        (marks, listed, read)
    }

    /// Whether an operand a decided connective makes irrelevant performs its console effects is
    /// the backend's choice for `andBool`, `orBool`, `impliesBool` (`notBool P orBool Q`) and
    /// `#if`, so a leaf whose console rests on the choice is marked `effect-order`, and so is the
    /// run's list. k-rust performs the right operand of `andBool`, `orBool` and `impliesBool`
    /// (the second `#getc` reads `B`, 66; `pImpliesWrite` writes `y`) and skips `#if`'s discarded
    /// one. A nested connective marks both, an operand that reaches the read through a function
    /// equation marks, and so does a non-empty `#write`. `andThenBool` skips its right operand
    /// (65), which is specified, and is unmarked. A right operand the left one does not make
    /// irrelevant, one without effects, and one whose only effect writes nothing (the console is
    /// observably unchanged) are unmarked.
    /// In a function equation's condition, which k-rust simplifies without the console, a decided
    /// `#if` leaves its discarded operand's effect unperformed (`pCondIte` writes nothing); the run
    /// has a console, so another backend may perform the effect, and the leaf is marked
    /// (`pCondAnd`, which needs the solver to decide its condition, is
    /// `a_decided_connective_in_an_equation_condition_is_marked`).
    /// An operand that reaches the read through an anywhere rule (`viaAny(0)`, and `fa()`, whose
    /// equation gives `viaAny(0)`) holds a console effect too, in a discarded `#if` branch and in
    /// a condition (`pAnyCondIte`). `viaAny` is therefore `impure`. It is a production with no
    /// `function` attribute heading an anywhere rule, so its application at a value has exactly
    /// one value by its declaration (kk:t491-anywhere-production-value#is-value, exactly one by
    /// kk:t400-ctor-functional#one-value): kompile writes `functional{}()` and its functional
    /// axiom for it, so the discarded `viaAny(0)` (`pAnyIte`) is defined without performing the
    /// read its equation reaches, and the run goes on and reads, as `pAnyFunIte` does through the
    /// `total` `fa()`. (Moved: `pAnyIte` stopped at the unsupported hook, marked and with nothing
    /// read, its definedness resting on the unperformed read; cause: 93a00a142f, VPROD-B, which
    /// gives such a head `functional{}()` and its axiom instead of `value-production{}()`.)
    /// The operands compare the read with `==K`, which is defined whatever is read, so that the
    /// discarded `andThenBool` operand's definedness does not rest on a read that is not
    /// performed (that is the unsupported-hook outcome).
    #[test]
    fn a_console_effect_a_decided_connective_made_irrelevant_is_marked() {
        let effect_order = |hooks: &[&str]| {
            hooks
                .iter()
                .map(|hook| format!("{hook}/effect-order"))
                .collect()
        };
        let expected: [(&str, Vec<String>, Option<&str>); 16] = [
            ("pAnd", effect_order(&["BOOL.and"]), Some("66")),
            ("pOr", effect_order(&["BOOL.or"]), Some("66")),
            ("pAndThen", Vec::new(), Some("65")),
            ("pImplies", effect_order(&["BOOL.implies"]), Some("66")),
            ("pImpliesWrite", effect_order(&["BOOL.implies"]), Some("65")),
            ("pRelevant", Vec::new(), Some("66")),
            ("pPure", Vec::new(), Some("65")),
            ("pEmpty", Vec::new(), Some("65")),
            ("pIte", effect_order(&["KEQUAL.ite"]), Some("65")),
            ("pNest", effect_order(&["BOOL.and", "BOOL.or"]), Some("66")),
            ("pFun", effect_order(&["BOOL.and"]), Some("66")),
            ("pWrite", effect_order(&["BOOL.and"]), Some("65")),
            ("pCondIte", effect_order(&["KEQUAL.ite"]), Some("65")),
            ("pAnyIte", effect_order(&["KEQUAL.ite"]), Some("65")),
            ("pAnyFunIte", effect_order(&["KEQUAL.ite"]), Some("65")),
            ("pAnyCondIte", effect_order(&["KEQUAL.ite"]), Some("65")),
        ];
        // A run with one leaf lists exactly that leaf's marks.
        let expected = expected.map(|(program, marks, read)| (program, marks.clone(), marks, read));
        let found = expected.clone().map(|(program, _, _, _)| {
            let (marks, listed, read) = effect_run(program, false);
            (program, marks, listed, read)
        });
        assert_eq!(found, expected);
    }

    /// `g()` with `rule g() => 1 requires false andBool (#getc(0) ==K 65)` and
    /// `rule g() => 2 [owise]`: the condition is simplified without the console, so k-rust leaves
    /// the read unperformed, and the solver decides the condition false from the left operand
    /// (`res(2)`, and the last `#getc` reads `A`, 65). A backend that evaluates `andBool`'s right
    /// operand with its effects reads `A` there, and the last read gives 66, so the leaf is marked.
    #[cfg(feature = "z3-inference")]
    #[test]
    fn a_decided_connective_in_an_equation_condition_is_marked() {
        let marks = vec!["BOOL.and/effect-order".to_owned()];
        assert_eq!(
            effect_run("pCondAnd", true),
            (marks.clone(), marks, Some("65"))
        );
    }

    /// The anywhere form of `a_decided_connective_in_an_equation_condition_is_marked`:
    /// `g4()` with `rule g4() => 1 requires false andBool wrote(fa())`, where `fa()` reaches the
    /// read through the anywhere rule of `viaAny`, takes the `owise` equation and reads nothing.
    #[cfg(feature = "z3-inference")]
    #[test]
    fn a_decided_connective_over_an_anywhere_reached_effect_in_a_condition_is_marked() {
        let marks = vec!["BOOL.and/effect-order".to_owned()];
        assert_eq!(
            effect_run("pAnyCond", true),
            (marks.clone(), marks, Some("65"))
        );
    }

    /// Labels that reach an effect through an anywhere rule (`viaAny`, and `fa` through it), an
    /// `ensures` (`viaEns`), a macro's right side (`usesM` through `m`), a console hook not
    /// declared `impure` (`fu` through `myGetc`), and a simplification whose right side copies a
    /// matched application (`_+Int_`, through `eff(N) +Int 0 => eff(N)`); `lhsS` applies `eff`
    /// only on a simplification's left side and `clean` reaches nothing.
    const REACH: &str = r#"
module MAIN
  imports INT
  imports BOOL
  imports K-EQUAL
  imports K-IO
  syntax Pgm ::= "p"
  configuration <k> $PGM:Pgm </k>
  rule p => .K
  syntax Int ::= fa() [function] | viaEns(Int) [function] | myGetc(Int) [function, hook(IO.getc)]
               | fu() [function] | eff(Int) [function, impure] | lhsS(Int) [function]
  syntax Num ::= Int | viaAny(Int) | m(Int) [macro] | usesM() [function] | clean(Int)
  rule viaAny(N) => {#getc(N)}:>Int [anywhere]
  rule fa() => {viaAny(0)}:>Int
  rule viaEns(N) => N ensures {#getc(0)}:>Int ==Int 65
  rule m(N) => {#getc(N)}:>Int
  rule usesM() => m(0)
  rule clean(N) => N [anywhere]
  rule fu() => myGetc(0)
  rule eff(N) => N
  rule lhsS(N) => N
  rule lhsS(eff(N)) => N [simplification]
  rule eff(N) +Int 0 => eff(N) [simplification]
endmodule
"#;

    /// The frontend's `impure` attribute and the backend's load-time console-effect set are one
    /// closure from the same seeds over the same rules and rule parts, so on the compiled KORE of
    /// the FU-27 and KINK-17/4 fixtures the symbols the KORE declares `impure` are exactly the
    /// symbols the load finds.
    #[test]
    fn the_emitted_impure_attribute_equals_the_load_time_effect_set() {
        for (name, source, program) in [("REACH", REACH, "p"), ("EFFECTS", EFFECTS, "pAnd")] {
            let (kore, _) = compile(source, program);
            let parsed = k_rust::kore::parser::parse_definition(&kore).unwrap();
            let declared: BTreeSet<String> = parsed
                .modules
                .iter()
                .flat_map(|module| module.sentences.iter())
                .filter_map(|sentence| match sentence {
                    k_rust::kore::ast::Sentence::SymbolDeclaration {
                        symbol, attributes, ..
                    } if attributes.0.iter().any(|attribute| {
                        matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == "impure")
                    }) =>
                    {
                        Some(symbol.name.clone())
                    }
                    _ => None,
                })
                .collect();
            let mut backend = backend(&kore);
            let loaded = backend
                .select_definition(None)
                .unwrap()
                .console_effect_symbols()
                .expect("every effectful equation has a root symbol");
            assert_eq!(declared, loaded, "{name}");
            if name == "REACH" {
                for symbol in [
                    "Lblfa'LParRParUnds'MAIN'Unds'Int",
                    "LblviaEns'LParUndsRParUnds'MAIN'Unds'Int'Unds'Int",
                    "LblmyGetc'LParUndsRParUnds'MAIN'Unds'Int'Unds'Int",
                    "Lblfu'LParRParUnds'MAIN'Unds'Int",
                    "LblviaAny'LParUndsRParUnds'MAIN'Unds'Num'Unds'Int",
                    "LblusesM'LParRParUnds'MAIN'Unds'Num",
                    "Lbl'UndsPlus'Int'Unds'",
                ] {
                    assert!(declared.contains(symbol), "{symbol}: {declared:?}");
                }
                for symbol in [
                    "LbllhsS'LParUndsRParUnds'MAIN'Unds'Int'Unds'Int",
                    "Lblclean'LParUndsRParUnds'MAIN'Unds'Num'Unds'Int",
                ] {
                    assert!(!declared.contains(symbol), "{symbol}: {declared:?}");
                }
            }
        }
    }

    /// A run without a console performs no effect, so a decided `#if` over a discarded `#write`
    /// marks nothing, on the leaf or on the run's list; with a console it is marked.
    #[test]
    fn a_run_without_a_console_marks_no_effect_order() {
        assert_eq!(
            effect_run_with("pIteOnly", false, false),
            (Vec::new(), Vec::new(), None)
        );
        let marks = vec!["KEQUAL.ite/effect-order".to_owned()];
        assert_eq!(
            effect_run_with("pIteOnly", false, true),
            (marks.clone(), marks, None)
        );
    }

    /// The items of a `Set` or `Map` literal perform their effects in k-rust's order of the item
    /// terms, whatever their source order (`aa(..)` before `zz(..)`, so `aa` reads `A`, 65);
    /// `List` items, like the arguments of an application, left to right (the second item reads
    /// `B`, 66). Nothing is marked: the order is not a value but k-rust's order of console effects,
    /// which no evaluation withholds (`docs/compatibility.md`, "Conditionals and Boolean
    /// connectives are strict").
    #[test]
    fn collection_items_perform_their_effects_in_the_documented_order() {
        let found = ["pSet", "pSetRev", "pMap", "pMapRev", "pList", "pListRev"]
            .map(|program| (program, effect_run(program, false)));
        let unmarked = |read| (Vec::new(), Vec::new(), Some(read));
        assert_eq!(
            found,
            [
                ("pSet", unmarked("65")),
                ("pSetRev", unmarked("65")),
                ("pMap", unmarked("65")),
                ("pMapRev", unmarked("65")),
                ("pList", unmarked("66")),
                ("pListRev", unmarked("65")),
            ]
        );
    }
}

/// A text importing `JSON` and extending its sort with nothing: `String2JSON` and `JSON2String`
/// build and read their terms through the symbols krust's own kompile writes for `json.md`.
const JSON_SOURCE: &str = r#"
requires "json.md"
module MAIN
  imports INT
  imports FLOAT
  imports STRING
  imports JSON
  syntax Pgm ::= rt(String) | s2j(String) | inf() | entry() | nested() | suffixed()
               | misplaced() | single() | done(KItem)
  configuration <k> $PGM:Pgm </k>
  rule rt(S) => done(JSON2String(String2JSON(S)))
  rule single() => done(JSON2String([ 1.0f ]))
  rule s2j(S) => done(String2JSON(S))
  rule inf() => done(JSON2String(Infinity))
  rule entry() => done(JSON2String("k" : true))
  rule nested() => done(JSON2String([ Infinity ]))
  rule suffixed() => done(JSON2String(Infinityf))
  rule misplaced() => done(JSON2String([ "k" : true ]))
endmodule
"#;

/// A text whose only addition to the JSON sort is a subsort production of its own sort `Foo`,
/// which has a constructor (kk:t803-json-sort-subsort-only (1)).
const JSON_SUBSORT_SOURCE: &str = r#"
requires "json.md"
module MAIN
  imports STRING
  imports JSON
  syntax Foo ::= foo()
  syntax JSON ::= Foo
  syntax Pgm ::= ext() | lib() | s2j(String) | done(KItem)
  configuration <k> $PGM:Pgm </k>
  rule ext() => done(JSON2String(foo()))
  rule lib() => done(JSON2String(null))
  rule s2j(S) => done(String2JSON(S))
endmodule
"#;

/// The `String` domain values within a `<k>` cell of `pattern`, decoded.
fn strings_in_k_cell(pattern: &Pattern, inside: bool, found: &mut Vec<String>) {
    match pattern {
        Pattern::DomainValue { sort, value } if inside => {
            if let k_rust::kore::ast::Sort::Application { name, arguments } = sort
                && name == "SortString"
                && arguments.is_empty()
            {
                found.push(value.as_utf8().unwrap().to_owned());
            }
        }
        Pattern::Application { symbol, arguments } => {
            let inside = inside || symbol.name == "Lbl'-LT-'k'-GT-'";
            for argument in arguments {
                strings_in_k_cell(argument, inside, found);
            }
        }
        Pattern::And { arguments, .. } | Pattern::Or { arguments, .. } => {
            for argument in arguments {
                strings_in_k_cell(argument, inside, found);
            }
        }
        _ => {}
    }
}

/// The run of `program` in `mode` under `modality`.
fn json_run(
    kore: &str,
    initial: &Pattern,
    modality: ResultModalityOutput,
    mode: ReadingModeArg,
) -> Value {
    execute_edited(kore, initial, modality, ExecutionStrategy::All, |request| {
        request.reading_mode = mode;
    })
}

/// The `(hook, reason)` of each entry of a result's `unsupportedHooks`.
fn unsupported(result: &Value) -> Vec<(String, String)> {
    result["unsupportedHooks"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|entry| {
            (
                entry["hook"].as_str().unwrap().to_owned(),
                entry["reason"].as_str().unwrap().to_owned(),
            )
        })
        .collect()
}

/// The one leaf of a default-mode run of `program` in both modalities: it holds `value` as the
/// string in its `<k>` cell, carries the marks `marked` (also the run's list, in order), takes
/// the readings `taken` and, at the `done(..)` its rule wrote, [`end_pair`], and meets no
/// unsupported hook.
fn assert_json_default(
    kore: &str,
    initial: &Pattern,
    program: &str,
    value: &str,
    marked: &[Mark],
    taken: &[(&str, &str)],
) {
    for modality in MODALITIES {
        let result = json_run(kore, initial, modality, ReadingModeArg::Default);
        let context = format!("{program} default {modality:?}: {result:#}");
        let [leaf] = leaves(&result).as_slice() else {
            panic!("one leaf: {context}");
        };
        assert_eq!(leaf["reason"], "stuck", "{context}");
        let mut strings = Vec::new();
        strings_in_k_cell(
            &codec::from_value(&leaf["state"]).unwrap(),
            false,
            &mut strings,
        );
        assert_eq!(strings, [value], "{context}");
        assert_eq!(marks(leaf), marked.iter().cloned().collect(), "{context}");
        assert_eq!(
            run_marks(&result).into_iter().collect::<BTreeSet<_>>(),
            marked.iter().cloned().collect(),
            "{context}"
        );
        assert_eq!(
            readings(leaf),
            with_end_pair(
                &taken
                    .iter()
                    .map(|(parameter, reading)| ((*parameter).to_owned(), (*reading).to_owned()))
                    .collect::<Vec<_>>()
            ),
            "{context}"
        );
        assert!(unsupported(&result).is_empty(), "{context}");
    }
}

/// A strict run of `program` stops at the open point `parameter`, taking no reading, marking
/// nothing and meeting no unsupported hook.
fn assert_json_strict_stop(kore: &str, initial: &Pattern, program: &str, parameter: &str) {
    for modality in MODALITIES {
        let result = json_run(kore, initial, modality, ReadingModeArg::Strict);
        let context = format!("{program} strict {modality:?}: {result:#}");
        let [leaf] = leaves(&result).as_slice() else {
            panic!("one leaf: {context}");
        };
        assert_eq!(leaf["reason"], "indeterminate", "{context}");
        assert_eq!(leaf["cause"]["kind"], "open-point", "{context}");
        assert_eq!(leaf["cause"]["parameter"], parameter, "{context}");
        assert!(readings(leaf).is_empty(), "{context}");
        assert!(marks(leaf).is_empty(), "{context}");
        assert!(run_marks(&result).is_empty(), "{context}");
        assert!(unsupported(&result).is_empty(), "{context}");
    }
}

/// `String2JSON` and `JSON2String` run through a definition krust's own kompile wrote, which
/// finds `json.md`'s symbols by their `symbol'Kywd'` labels:
///
/// - At a string written in valid JSON a default-mode run gives the round trip's JSON text and
///   marks both values, `json-term` and `json-text` (kk:t475-json-string-conversions, no
///   registry row). A strict run takes neither: `String2JSON` alone stays unevaluated, defined,
///   marking nothing (its leaf, its `<k>` cell holding only the argument's string, is the
///   `done(..)` its rule wrote, where it halts at the count, [`assert_stops_at_end_count`]). The
///   run's result names t475 nowhere: the withheld application's detail does not reach it.
///   Pinned gap, not the intended outcome: `JSON2String` over that unevaluated application stops
///   at rule-blocks-with-undefined-result. By t475 the composite is defined at a valid text, but
///   the strict run cannot read that off a term it did not build (ticket
///   krust-json-strict-names-t475, not blocking).
/// - At `""` and `"NaN"`, not written in valid JSON, `String2JSON` has no value, the text's
///   answer (t475 (6)), which no registry row reads: no pick is recorded, and the rule applies
///   with no value (`applied-blocks`), which a strict run stops at.
/// - At the edges of valid JSON (kk:t805-json-valid-text-edges: a repeated name, a lone
///   surrogate escape, `1e400`) the default run marks `json-edge-term`: every member kept, U+FFFD,
///   and the infinity, which `JSON2String` then writes under t795's `converted`. A strict run
///   withholds `String2JSON` as at every valid text.
/// - kk:t795-json2string-non-json-term's terms, `Infinity`, an entry standing alone, `[ Infinity ]`
///   (a term holding such a Float as a part), `Infinityf` (whatever its precision suffix) and
///   `[ "k" : true ]` (an array holding an entry), take `converted` and are marked `json-text`
///   in default mode; a strict run stops at the point.
/// - `[ 1.0f ]` is written with the number of `1.0f`'s `Float2String` text, marked `json-text`.
#[test]
fn json_conversions_run_through_the_kompiled_definition() {
    let term = mark("JSON.string2json", "json-term");
    let text = mark("JSON.json2string", "json-text");
    let compiled = |program: &str| compile(JSON_SOURCE, program);

    let program = r#"rt("[1,{\"k\":true}]")"#;
    let (kore, initial) = compiled(program);
    assert_json_default(
        &kore,
        &initial,
        program,
        r#"[1,{"k":true}]"#,
        &[term.clone(), text.clone()],
        &[],
    );
    assert_json_strict_stop(
        &kore,
        &initial,
        program,
        "rule-blocks-with-undefined-result",
    );
    let program = r#"s2j("[1,{\"k\":true}]")"#;
    let (kore, initial) = compiled(program);
    for modality in MODALITIES {
        let result = json_run(&kore, &initial, modality, ReadingModeArg::Strict);
        let context = format!("{program} strict {modality:?}: {result:#}");
        let [leaf] = leaves(&result).as_slice() else {
            panic!("one leaf: {context}");
        };
        // It reaches the `done(..)` its rule wrote and halts at its count there. (Moved: the leaf
        // was `stuck`, with no cause.)
        assert_stops_at_end_count(leaf, &context);
        let mut strings = Vec::new();
        strings_in_k_cell(
            &codec::from_value(&leaf["state"]).unwrap(),
            false,
            &mut strings,
        );
        // Only the argument's string: `String2JSON` stays unevaluated, no term built.
        assert_eq!(strings, [r#"[1,{"k":true}]"#], "{context}");
        assert!(readings(leaf).is_empty(), "{context}");
        assert!(marks(leaf).is_empty(), "{context}");
        assert!(run_marks(&result).is_empty(), "{context}");
        assert!(unsupported(&result).is_empty(), "{context}");
    }

    for argument in ["", "NaN"] {
        let program = format!("rt({argument:?})");
        let (kore, initial) = compiled(&program);
        for modality in MODALITIES {
            let result = json_run(&kore, &initial, modality, ReadingModeArg::Default);
            let context = format!("{program} default {modality:?}: {result:#}");
            let [leaf] = leaves(&result).as_slice() else {
                panic!("one leaf: {context}");
            };
            assert_eq!(readings(leaf), [applied_blocks()], "{context}");
            assert!(
                leaf["picks"].as_array().is_none_or(Vec::is_empty),
                "{context}"
            );
            assert!(marks(leaf).is_empty(), "{context}");
            assert!(run_marks(&result).is_empty(), "{context}");
            assert!(unsupported(&result).is_empty(), "{context}");
        }
        assert_json_strict_stop(
            &kore,
            &initial,
            &program,
            "rule-blocks-with-undefined-result",
        );
    }

    let edge = mark("JSON.string2json", "json-edge-term");
    let converted = [("json2string-non-json-term", "converted")];
    for (program, value, taken) in [
        (r#"rt("{\"a\":1,\"a\":2}")"#, r#"{"a":1,"a":2}"#, &[][..]),
        (r#"rt("\"\\ud800\"")"#, "\"\u{fffd}\"", &[][..]),
        (r#"rt("1e400")"#, "Infinity", &converted[..]),
    ] {
        let (kore, initial) = compiled(program);
        assert_json_default(
            &kore,
            &initial,
            program,
            value,
            &[edge.clone(), text.clone()],
            taken,
        );
        assert_json_strict_stop(
            &kore,
            &initial,
            program,
            "rule-blocks-with-undefined-result",
        );
    }

    let (kore, initial) = compiled("single()");
    assert_json_default(
        &kore,
        &initial,
        "single()",
        "[1.00000000e+00]",
        std::slice::from_ref(&text),
        &[],
    );

    for (program, value) in [
        ("inf()", "Infinity"),
        ("entry()", r#""k":true"#),
        ("nested()", "[Infinity]"),
        ("suffixed()", "Infinity"),
        ("misplaced()", r#"["k":true]"#),
    ] {
        let (kore, initial) = compiled(program);
        assert_json_default(
            &kore,
            &initial,
            program,
            value,
            std::slice::from_ref(&text),
            &converted,
        );
        assert_json_strict_stop(&kore, &initial, program, "json2string-non-json-term");
    }
}

/// A text whose JSON sort a subsort production of its own extends is unextended
/// (kk:t803-json-sort-subsort-only, row json-subsort-extension decided `own-sort-productions`):
///
/// - `JSON2String(null)` reads the point: the default run records `own-sort-productions` and
///   writes `null`, marked `json-text`; a strict run stops at the point.
/// - `JSON2String(foo())` is also t795's `converted` case: both readings are recorded and krust
///   writes `foo()`'s compact KORE text; a strict run stops.
/// - `String2JSON` reads no such point (json.md:34-35 carries no assumption): `null`'s term,
///   marked `json-term`, no reading of it.
///
/// Every default leaf also records [`end_pair`], at the `done(..)` its rule wrote.
#[test]
fn a_json_sort_extended_by_a_subsort_production_records_json_subsort_extension() {
    let text = mark("JSON.json2string", "json-text");
    let own = ("json-subsort-extension", "own-sort-productions");
    let (kore, initial) = compile(JSON_SUBSORT_SOURCE, "lib()");
    assert_json_default(
        &kore,
        &initial,
        "lib()",
        "null",
        std::slice::from_ref(&text),
        &[own],
    );
    assert_json_strict_stop(&kore, &initial, "lib()", "json-subsort-extension");

    let (kore, initial) = compile(JSON_SUBSORT_SOURCE, "ext()");
    for modality in MODALITIES {
        let result = json_run(&kore, &initial, modality, ReadingModeArg::Default);
        let context = format!("ext() default {modality:?}: {result:#}");
        let [leaf] = leaves(&result).as_slice() else {
            panic!("one leaf: {context}");
        };
        let mut strings = Vec::new();
        strings_in_k_cell(
            &codec::from_value(&leaf["state"]).unwrap(),
            false,
            &mut strings,
        );
        let [written] = strings.as_slice() else {
            panic!("one string: {context}");
        };
        assert!(written.starts_with("Lblfoo"), "{context}");
        assert_eq!(
            readings(leaf),
            with_end_pair(&[
                (own.0.to_owned(), own.1.to_owned()),
                (
                    "json2string-non-json-term".to_owned(),
                    "converted".to_owned()
                ),
            ]),
            "{context}"
        );
        assert_eq!(
            marks(leaf),
            [text.clone()].into_iter().collect(),
            "{context}"
        );
        assert!(unsupported(&result).is_empty(), "{context}");
    }
    for modality in MODALITIES {
        let result = json_run(&kore, &initial, modality, ReadingModeArg::Strict);
        let context = format!("ext() strict {modality:?}: {result:#}");
        let [leaf] = leaves(&result).as_slice() else {
            panic!("one leaf: {context}");
        };
        assert_eq!(leaf["reason"], "indeterminate", "{context}");
        assert_eq!(leaf["cause"]["kind"], "open-point", "{context}");
        assert!(marks(leaf).is_empty(), "{context}");
    }

    let (kore, initial) = compile(JSON_SUBSORT_SOURCE, r#"s2j("null")"#);
    for modality in MODALITIES {
        let result = json_run(&kore, &initial, modality, ReadingModeArg::Default);
        let context = format!("s2j default {modality:?}: {result:#}");
        let [leaf] = leaves(&result).as_slice() else {
            panic!("one leaf: {context}");
        };
        assert_eq!(readings(leaf), end_pair(), "{context}");
        assert_eq!(
            marks(leaf),
            [mark("JSON.string2json", "json-term")]
                .into_iter()
                .collect(),
            "{context}"
        );
        assert!(unsupported(&result).is_empty(), "{context}");
    }
}
