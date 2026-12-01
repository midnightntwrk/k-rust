//! A program's start carries the readings its assembly took from assembly to its runs: a program
//! a macro expands rests on the reading the macro rule's parse took
//! (`literal-own-prec-in-rule-view`, `testdata/corpus/macroread.k`), so a default-mode run of it
//! records that reading on every leaf, a strict run stops at its start taking no reading, and the
//! control program, whose macro rule's parse took none, records none.

use std::{path::PathBuf, time::Duration};

use k_rust::{
    backend::{Backend, BackendOptions, ReadingModeArg},
    kompile::{CompileOptions, KompiledStart},
    kore::parser::parse_definition,
};
use kink_corpus::{
    CorpusSource, InputError, LoadedSource, ProgramSource, TestInputSpec,
    assemble_input_start_with, assemble_input_with, load_source,
};
use kink_native::{
    NativeValidator, ValidatedDefinition,
    execution::{
        AdaptedLeaf, ExecutionAdapter, ExecutionBudget, HaltClass, RunStart, SolverProfile,
    },
};

const PARAMETER: &str = "literal-own-prec-in-rule-view";

fn load() -> LoadedSource {
    load_source(&CorpusSource {
        root: PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../testdata/corpus"),
        entry: "macroread.k".into(),
        include_dirs: vec![],
        main_module: "MACROREAD".into(),
        syntax_module: Some("MACROREAD".into()),
        md_selector: None,
    })
    .unwrap()
}

fn spec(program: &str) -> TestInputSpec {
    TestInputSpec {
        program: Some(ProgramSource::Text(program.into())),
        start_sort: Some("KItem".into()),
        variables: vec![],
    }
}

fn backend(loaded: &LoadedSource, compiled: &ValidatedDefinition) -> Backend {
    let module = k_rust::kast::identifier::encode(&loaded.baseline.definition().main_module);
    Backend::from_definition(
        parse_definition(&compiled.artifacts().definition_kore).unwrap(),
        module,
        BackendOptions::default(),
    )
    .unwrap()
}

fn leaves(
    loaded: &LoadedSource,
    compiled: &ValidatedDefinition,
    start: &KompiledStart,
    mode: ReadingModeArg,
) -> Vec<AdaptedLeaf> {
    let budget = ExecutionBudget {
        time: Duration::from_secs(60),
        max_simplification_iterations: 10_000,
        max_depth: Some(100),
        max_breadth: None,
    };
    ExecutionAdapter::with_profile(SolverProfile::BUILD)
        .with_reading_mode(mode)
        .execute(
            &mut backend(loaded, compiled),
            RunStart::new(&start.pattern, &start.content_readings),
            budget,
        )
        .unwrap()
        .leaves()
        .to_vec()
}

/// Whether the leaf names the macro rule's reading, among its readings or in why it stopped.
fn names_reading(leaf: &AdaptedLeaf) -> bool {
    leaf.readings
        .iter()
        .any(|reading| reading.contains("t435-literal-rule-view"))
        || format!("{:?}", leaf.cause).contains(PARAMETER)
}

#[test]
fn a_program_a_macro_expands_carries_the_macro_rules_reading_into_its_runs() {
    let loaded = load();
    let compiled = NativeValidator::bind(loaded.baseline.clone(), CompileOptions::default())
        .compile_baseline()
        .unwrap();
    let start = |program: &str| {
        assemble_input_start_with(&loaded, Some(&compiled), &spec(program)).unwrap()
    };
    let lit = start("lit()");
    let plain = start("plain()");
    assert!(
        lit.content_readings
            .iter()
            .any(|reading| reading.parameter == PARAMETER),
        "{:?}",
        lit.content_readings
    );
    assert!(
        plain.content_readings.is_empty(),
        "{:?}",
        plain.content_readings
    );
    // An assembly that gives the pattern alone refuses the start resting on the reading.
    assert!(matches!(
        assemble_input_with(&loaded, Some(&compiled), &spec("lit()")),
        Err(InputError::Assemble(detail)) if detail.contains(PARAMETER)
    ));
    assert!(assemble_input_with(&loaded, Some(&compiled), &spec("plain()")).is_ok());

    // Default mode: every leaf of the program's run records the reading; the control's none.
    let default = leaves(&loaded, &compiled, &lit, ReadingModeArg::Default);
    assert!(!default.is_empty());
    // The reading is decided (its row's default), so the run takes it and goes on: its leaves
    // record it beside the start counter's, and none is an open point.
    assert!(
        default
            .iter()
            .all(|leaf| leaf.halt != HaltClass::Indeterminate
                && leaf
                    .readings
                    .iter()
                    .any(|reading| reading.contains("t435-literal-rule-view"))
                && leaf
                    .readings
                    .iter()
                    .any(|reading| reading.contains("t439-kompiled-start"))),
        "{default:#?}"
    );
    let control = leaves(&loaded, &compiled, &plain, ReadingModeArg::Default);
    assert!(!control.is_empty());
    assert!(!control.iter().any(names_reading), "{control:#?}");

    // Strict mode: the run stops at its start, taking no reading of it. It stops at the first
    // start reading it asks, the start counter's (`start-counter`), which kink grants none of,
    // so its leaf names that point; it records the macro rule's reading nowhere.
    let strict = leaves(&loaded, &compiled, &lit, ReadingModeArg::Strict);
    assert!(!strict.is_empty());
    assert!(
        strict
            .iter()
            .all(|leaf| leaf.halt == HaltClass::Indeterminate
                && leaf.branch.depth == 0
                && !leaf
                    .readings
                    .iter()
                    .any(|reading| reading.contains("t435-literal-rule-view"))),
        "{strict:#?}"
    );
    let control = leaves(&loaded, &compiled, &plain, ReadingModeArg::Strict);
    assert!(!control.iter().any(names_reading), "{control:#?}");
}
