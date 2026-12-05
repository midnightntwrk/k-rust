use std::collections::{BTreeMap, BTreeSet};

use k_rust::{
    backend::{
        Backend, BackendOptions, EffectOutput, ExecuteRequest, ExecutionStrategy, HaltReasonOutput,
        KoreExecutionLeaf,
    },
    kast::Sort as KastSort,
    kore::parser::parse_pattern,
    names::BuiltinSort,
};

use super::{
    ConfigVariable, EndKast, ExecError, Halt, OnePath, PathError, RunOptions, SearchMode,
    SearchOptions, StopIds, check_final_state, config_variables, console, cut_point_candidate,
    end_term, log_lines, one_path, read_proposal, result_sort_hooks, run_request, search_backend,
    term, valueless,
};

/// A raw KORE definition with one initial state and two rules leaving it.
fn branching_backend() -> Backend {
    let definition = r#"[]
        module MAIN
            sort SortState{} []
            symbol initial{}() : SortState{} [constructor{}()]
            symbol left{}() : SortState{} [constructor{}()]
            symbol right{}() : SortState{} [constructor{}()]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(initial{}(), \top{SortState{}}()), left{}()
            ) [label{}("left")]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(initial{}(), \top{SortState{}}()), right{}()
            ) [label{}("right")]
        endmodule []"#;
    Backend::new(definition, "MAIN", BackendOptions::default()).unwrap()
}

#[test]
fn search_returns_both_final_states() {
    let mut backend = branching_backend();
    let hooks = result_sort_hooks(&mut backend).unwrap();
    let response = search_backend(
        &mut backend,
        parse_pattern("initial{}()").unwrap(),
        SearchOptions::default(),
    )
    .unwrap();
    assert!(response.incomplete.is_empty());
    let mut states = response
        .states
        .iter()
        .map(|state| {
            term(state.state.clone(), &hooks)
                .unwrap()
                .kore()
                .to_string()
        })
        .collect::<Vec<_>>();
    states.sort();
    assert_eq!(states, ["left{}()", "right{}()"]);
}

#[test]
fn search_bounds_solutions_and_depth() {
    let mut backend = branching_backend();
    for (max_solutions, count) in [(Some(0), 0), (Some(1), 1), (None, 2)] {
        let response = search_backend(
            &mut backend,
            parse_pattern("initial{}()").unwrap(),
            SearchOptions {
                max_solutions,
                ..SearchOptions::default()
            },
        )
        .unwrap();
        assert_eq!(response.states.len(), count, "{max_solutions:?}");
    }
    let one_step = search_backend(
        &mut backend,
        parse_pattern("initial{}()").unwrap(),
        SearchOptions {
            mode: SearchMode::OneStep,
            ..SearchOptions::default()
        },
    )
    .unwrap();
    assert_eq!(one_step.states.len(), 2);
    let depth_zero = search_backend(
        &mut backend,
        parse_pattern("initial{}()").unwrap(),
        SearchOptions {
            mode: SearchMode::All,
            depth: Some(0),
            ..SearchOptions::default()
        },
    )
    .unwrap();
    assert_eq!(depth_zero.states.len(), 1);
    assert_eq!(
        term(
            depth_zero.states[0].state.clone(),
            &result_sort_hooks(&mut backend).unwrap()
        )
        .unwrap()
        .kore()
        .to_string(),
        "initial{}()"
    );
}

/// `KRS_CHECK_ENDS`'s check: a state reported stuck where no rule applies passes (`left`, an end
/// of the branching run); one a rule leaves (`initial`, the start the rules rewrite) fails,
/// naming the steps taken from it.
#[test]
fn a_stuck_end_holds_only_where_no_rule_applies() {
    let mut backend = branching_backend();
    let mut request = ExecuteRequest::new(parse_pattern("initial{}()").unwrap());
    request.strategy = ExecutionStrategy::Any;
    let end = one_path(
        backend.execute_kore(request).unwrap().leaves,
        &Named::default(),
    )
    .unwrap()
    .leaf;
    assert_eq!(end.reason, HaltReasonOutput::Stuck);
    check_final_state(
        &mut backend,
        &Named::default(),
        &end.state,
        "the run ended stuck",
    )
    .unwrap();

    let mut request = ExecuteRequest::new(parse_pattern("initial{}()").unwrap());
    request.max_depth = Some(0);
    let start = one_path(
        backend.execute_kore(request).unwrap().leaves,
        &Named::default(),
    )
    .unwrap()
    .leaf;
    let reported = KoreExecutionLeaf {
        reason: HaltReasonOutput::Stuck,
        ..start
    };
    let Err(ExecError::Result(message)) = check_final_state(
        &mut backend,
        &Named::default(),
        &reported.state,
        "the run ended stuck",
    ) else {
        panic!("a state two rules leave is no stuck end");
    };
    assert!(
        message.starts_with("KRS_CHECK_ENDS: the run ended stuck at a state")
            && message.contains("after 1 step(s)"),
        "{message}"
    );
}

/// A run asks the backend for its trace only when it reports one: k-rust keeps a trace entry
/// for every rewrite and simplification of the path unless asked not to (CF-32).
#[test]
fn a_run_requests_the_backend_trace_only_when_it_reports_one() {
    let state = parse_pattern("initial{}()").unwrap();
    let untraced = run_request(&state, &RunOptions::default(), &StopIds::default());
    assert!(!untraced.trace);
    assert!(matches!(untraced.strategy, ExecutionStrategy::Any));
    let traced = run_request(
        &state,
        &RunOptions {
            trace: true,
            depth: Some(3),
            ..RunOptions::default()
        },
        &StopIds::default(),
    );
    assert!(traced.trace);
    assert_eq!(traced.max_depth, Some(3));
    let mut backend = branching_backend();
    let leaves = backend.execute_kore(untraced).unwrap().leaves;
    assert!(leaves.iter().all(|leaf| leaf.trace.is_empty()));
    let leaves = backend.execute_kore(traced).unwrap().leaves;
    assert!(leaves.iter().any(|leaf| !leaf.trace.is_empty()));
}

/// A raw KORE definition of one path, `a => b => c`, by the rules `ab` and `bc`; an axiom without
/// `UNIQUE_ID` is identified by its label.
fn linear_backend() -> Backend {
    let definition = r#"[]
        module MAIN
            sort SortState{} []
            symbol a{}() : SortState{} [constructor{}()]
            symbol b{}() : SortState{} [constructor{}()]
            symbol c{}() : SortState{} [constructor{}()]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(a{}(), \top{SortState{}}()), b{}()
            ) [label{}("ab")]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(b{}(), \top{SortState{}}()), c{}()
            ) [label{}("bc")]
        endmodule []"#;
    Backend::new(definition, "MAIN", BackendOptions::default()).unwrap()
}

/// The backend's stop rules as a run asks for them (CF-22): a stop before `bc` ends at `b`, the
/// state `bc` would rewrite, after one step, and proposes `c`, the successor a later run goes on
/// from; a stop after `ab` ends at `b` after one step, the step by `ab` counted.
#[test]
fn stop_rules_end_a_run_before_or_after_the_rule_s_step() {
    let state = parse_pattern("a{}()").unwrap();
    let mut backend = linear_backend();
    let before = StopIds {
        before: vec!["bc".to_owned()],
        after: Vec::new(),
        ..StopIds::default()
    };
    let leaves = backend
        .execute_kore(run_request(&state, &RunOptions::default(), &before))
        .unwrap()
        .leaves;
    let [leaf] = leaves.as_slice() else {
        panic!("{leaves:?}")
    };
    assert_eq!(leaf.reason, HaltReasonOutput::CutPoint);
    assert_eq!(Halt::from_backend(leaf.reason), Halt::Stopped);
    assert_eq!(leaf.depth, 1);
    assert_eq!(pattern_text(&leaf.state), "b{}()");
    assert_eq!(proposed(leaf), "c{}()");
    assert_eq!(leaf.candidates.as_ref().unwrap()[0].unique_id, "bc");

    let after = StopIds {
        before: Vec::new(),
        after: vec!["ab".to_owned()],
        ..StopIds::default()
    };
    let leaves = backend
        .execute_kore(run_request(&state, &RunOptions::default(), &after))
        .unwrap()
        .leaves;
    let [leaf] = leaves.as_slice() else {
        panic!("{leaves:?}")
    };
    assert_eq!(leaf.reason, HaltReasonOutput::Terminal);
    assert_eq!(leaf.depth, 1);
    assert_eq!(pattern_text(&leaf.state), "b{}()");
    // A stop before the first step a run takes ends it where it starts.
    let first = StopIds {
        before: vec!["ab".to_owned()],
        after: Vec::new(),
        ..StopIds::default()
    };
    let leaves = backend
        .execute_kore(run_request(&state, &RunOptions::default(), &first))
        .unwrap()
        .leaves;
    assert_eq!(leaves[0].reason, HaltReasonOutput::CutPoint);
    assert_eq!(leaves[0].depth, 0);
    assert_eq!(proposed(&leaves[0]), "b{}()");
}

fn proposed(leaf: &KoreExecutionLeaf) -> String {
    cut_point_candidate(leaf).unwrap().state.to_string()
}

fn pattern_text(state: &k_rust::kore::ast::Pattern) -> String {
    state.to_string()
}

#[test]
fn strategy_any_follows_one_path_and_depth_zero_stays_put() {
    let mut backend = branching_backend();
    let mut request = ExecuteRequest::new(parse_pattern("initial{}()").unwrap());
    request.strategy = ExecutionStrategy::Any;
    let result = backend.execute_kore(request).unwrap();
    assert_eq!(result.leaves.len(), 1);
    assert_eq!(result.leaves[0].depth, 1);
    assert_eq!(Halt::from_backend(result.leaves[0].reason), Halt::Stuck);

    let mut request = ExecuteRequest::new(parse_pattern("initial{}()").unwrap());
    request.strategy = ExecutionStrategy::Any;
    request.max_depth = Some(0);
    let result = backend.execute_kore(request).unwrap();
    assert_eq!(result.leaves.len(), 1);
    assert_eq!(
        Halt::from_backend(result.leaves[0].reason),
        Halt::DepthBound
    );
    assert_eq!(
        term(
            result.leaves[0].state.clone(),
            &result_sort_hooks(&mut backend).unwrap()
        )
        .unwrap()
        .kore()
        .to_string(),
        "initial{}()"
    );
}

/// A result's domain values are rendered by their sorts' hooks in the definition: a Bytes value
/// is a byte string, whether or not its bytes are UTF-8, and a String value is quoted.
#[test]
fn results_render_domain_values_with_the_definitions_sort_hooks() {
    let definition = r#"[]
        module MAIN
            hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
            hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
            sort SortState{} []
            symbol initial{}() : SortState{} [constructor{}()]
            symbol done{}(SortBytes{}, SortString{}) : SortState{} [constructor{}()]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(initial{}(), \top{SortState{}}()),
                done{}(\dv{SortBytes{}}("\x80\xff"), \dv{SortString{}}("a"))
            ) [label{}("done")]
        endmodule []"#;
    let mut backend = Backend::new(definition, "MAIN", BackendOptions::default()).unwrap();
    let hooks = result_sort_hooks(&mut backend).unwrap();
    let result = backend
        .execute_kore(ExecuteRequest::new(parse_pattern("initial{}()").unwrap()))
        .unwrap();
    let state = term(result.leaves[0].state.clone(), &hooks).unwrap();
    assert_eq!(
        k_rust::kast::printer::Printer::new().print_term(state.kast().unwrap()),
        r#"done(#token("b\"\\x80\\xff\"","Bytes"),#token("\"a\"","String"))"#
    );
}

/// A run's end built without its KAST ([`EndKast::WhenRead`]) is its pattern alone: what a run
/// that prints no state reads of it (the head of its main cell, its cells, its `stdout` buffer)
/// reads the pattern and converts nothing. Its KAST, once read, is the term the run would have
/// converted.
#[test]
fn an_end_built_without_its_kast_converts_it_only_when_it_is_read() {
    let end = parse_pattern(
        r#"Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("3")), dotk{}())), Lbl'-LT-'log'-GT-'{}(\dv{SortBytes{}}("\x80\xff")))"#,
    )
    .unwrap();
    let hooks = std::sync::Arc::new(std::collections::HashMap::from([(
        "Bytes".to_owned(),
        "BYTES.Bytes".to_owned(),
    )]));
    let converted = end_term(end.clone(), &hooks, EndKast::Converted).unwrap();
    assert!(converted.holds_kast());
    let unconverted = end_term(end, &hooks, EndKast::WhenRead).unwrap();
    assert!(!unconverted.holds_kast());
    assert_eq!(
        unconverted
            .computation_head_kore("k")
            .map(|head| head.map(ToString::to_string)),
        Some(Some(
            r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("3"))"#.to_owned()
        ))
    );
    assert_eq!(unconverted.leaf_cells().len(), 2);
    assert_eq!(console::stdout_buffer(unconverted.kore()), None);
    assert!(
        !unconverted.holds_kast(),
        "reading the pattern converts nothing"
    );
    // The KAST read is the one a run converts, the Bytes value rendered by its sort's hook.
    let print =
        |term: &super::Term| k_rust::kast::printer::Printer::new().print_term(term.kast().unwrap());
    assert_eq!(print(&unconverted), print(&converted));
    assert!(print(&unconverted).contains(r#"#token("b\"\\x80\\xff\"","Bytes")"#));
    assert!(unconverted.holds_kast());
}

/// An end with no KAST form fails the run that converts it, and only the reading of its KAST
/// where the run does not.
#[test]
fn an_end_with_no_kast_form_fails_where_its_kast_is_converted() {
    let end = parse_pattern(r"\mu{}(@X:SortState{}, @X:SortState{})").unwrap();
    let hooks = std::sync::Arc::new(std::collections::HashMap::new());
    let Err(ExecError::Result(refused)) = end_term(end.clone(), &hooks, EndKast::Converted) else {
        panic!("a fixpoint has no KAST form");
    };
    let unconverted = end_term(end, &hooks, EndKast::WhenRead).unwrap();
    let Err(ExecError::Result(read)) = unconverted.kast() else {
        panic!("a fixpoint has no KAST form");
    };
    assert_eq!(read, refused);
    assert!(!unconverted.holds_kast());
}

#[test]
fn halt_reasons_split_into_complete_and_inconclusive() {
    for reason in HaltReasonOutput::ALL {
        let halt = Halt::from_backend(reason);
        let complete = matches!(
            reason,
            HaltReasonOutput::Stuck
                | HaltReasonOutput::DepthBound
                | HaltReasonOutput::Trivial
                | HaltReasonOutput::Vacuous
                | HaltReasonOutput::CutPoint
                | HaltReasonOutput::Terminal
        );
        assert_eq!(halt.is_complete(), complete, "{reason:?}");
    }
    assert_eq!(
        Halt::from_backend(HaltReasonOutput::Trivial).as_str(),
        "undefined"
    );
    assert_eq!(
        serde_json::to_value(Halt::DepthBound).unwrap(),
        serde_json::json!("depth-bound")
    );
}

#[test]
fn configuration_variables_list_the_main_parameter_first_with_its_rust_names() {
    let declared = BTreeMap::from([
        ("ENV".to_owned(), KastSort::builtin(BuiltinSort::Map)),
        ("PGM".to_owned(), KastSort::new("Pgm")),
        ("COUNTER".to_owned(), KastSort::builtin(BuiltinSort::Int)),
        ("ENTRY".to_owned(), KastSort::new("Op")),
        ("STDIN".to_owned(), KastSort::builtin(BuiltinSort::String)),
    ]);
    let parameter = |name: &str, variable: &str, main: bool| crate::Parameter {
        name: name.to_owned(),
        variable: variable.to_owned(),
        ty: crate::InputType::untyped(),
        main,
        has_default: false,
    };
    // The main parameter is the IR's, whatever its K name, and a parameter's name is its Rust
    // binding, not a case of its K name.
    let parameters = [
        parameter("env", "ENV", false),
        parameter("pgm", "PGM", false),
        parameter("count", "COUNTER", false),
        parameter("entry", "ENTRY", true),
    ];
    let variables = config_variables(&declared, &parameters);
    assert_eq!(
        variables
            .iter()
            .map(|variable| (
                variable.name.as_str(),
                variable.parameter.as_str(),
                variable.is_main
            ))
            .collect::<Vec<_>>(),
        [
            ("ENTRY", "entry", true),
            ("COUNTER", "count", false),
            ("ENV", "env", false),
            ("PGM", "pgm", false),
            ("STDIN", "stdin", false)
        ]
    );
    assert_eq!(variables[2].to_string(), "$ENV (init parameter env): Map");
}

#[test]
fn unknown_variable_errors_list_every_variable() {
    let variables = vec![
        ConfigVariable {
            name: "PGM".to_owned(),
            parameter: "pgm".to_owned(),
            sort: "Pgm".to_owned(),
            is_main: true,
        },
        ConfigVariable {
            name: "ENV".to_owned(),
            parameter: "env".to_owned(),
            sort: "Map".to_owned(),
            is_main: false,
        },
    ];
    let error = ExecError::UnknownVariable {
        name: "store".to_owned(),
        variables,
    };
    assert_eq!(
        error.to_string(),
        "unknown configuration variable `store`; the definition declares:\n  $PGM (init parameter pgm): Pgm\n  $ENV (init parameter env): Map"
    );
}

#[test]
fn terms_serialize_as_the_kast_json_envelope() {
    let value = term(
        parse_pattern("left{}()").unwrap(),
        &std::collections::HashMap::new(),
    )
    .unwrap();
    let json = serde_json::to_value(&value).unwrap();
    assert_eq!(json["format"], "KAST");
    assert!(json["term"].is_object(), "{json}");
}

#[test]
fn the_computation_head_prints_the_first_item_or_reports_an_empty_cell() {
    use k_rust::kast::Term as KastTerm;
    let configuration = |content| {
        super::Term::new(
            parse_pattern("dotk{}()").unwrap(),
            KastTerm::apply(
                "<generatedTop>",
                vec![KastTerm::apply("<k>", vec![content])],
            ),
        )
    };
    let head = configuration(KastTerm::Sequence(vec![KastTerm::apply("bar", vec![])]))
        .computation_head("k");
    assert!(
        matches!(&head, Ok(Some(Some(text))) if text.starts_with("bar")),
        "{head:?}"
    );
    assert_eq!(
        configuration(KastTerm::Sequence(Vec::new()))
            .computation_head("k")
            .unwrap(),
        Some(None)
    );
    assert_eq!(
        super::Term::new(
            parse_pattern("dotk{}()").unwrap(),
            KastTerm::apply("other", vec![])
        )
        .computation_head("k")
        .unwrap(),
        None
    );
}

#[test]
fn the_computation_head_kore_is_the_first_item_of_the_flattened_sequence() {
    use k_rust::kast::Term as KastTerm;
    let head = |content: &str| {
        let state = super::Term::new(
            parse_pattern(&format!(
                "Lbl'-LT-'generatedTop'-GT-'{{}}(Lbl'-LT-'k'-GT-'{{}}({content}))"
            ))
            .unwrap(),
            KastTerm::Sequence(Vec::new()),
        );
        state
            .computation_head_kore("k")
            .map(|item| item.map(ToString::to_string))
    };
    let wrap = r#"inj{SortObject{}, SortKItem{}}(Lblwrap{}(Lblbar{}(), \dv{SortInt{}}("3")))"#;
    assert_eq!(
        head(&format!("kseq{{}}({wrap}, dotk{{}}())")),
        Some(Some(parse_pattern(wrap).unwrap().to_string()))
    );
    assert_eq!(
        head(&format!(
            "append{{}}(dotk{{}}(), kseq{{}}({wrap}, Rest:SortK{{}}))"
        )),
        Some(Some(parse_pattern(wrap).unwrap().to_string()))
    );
    assert_eq!(
        head("Rest:SortK{}"),
        Some(Some(parse_pattern("Rest:SortK{}").unwrap().to_string()))
    );
    assert_eq!(head("dotk{}()"), Some(None));
    assert_eq!(
        super::Term::new(
            parse_pattern("dotk{}()").unwrap(),
            KastTerm::Sequence(Vec::new())
        )
        .computation_head_kore("k"),
        None
    );
    // The main cell is read by its name, whatever it is: `<prog>` holds the computation and no
    // `<k>` exists.
    let prog = super::Term::new(
        parse_pattern(&format!(
            "Lbl'-LT-'generatedTop'-GT-'{{}}(Lbl'-LT-'prog'-GT-'{{}}(kseq{{}}({wrap}, dotk{{}}())))"
        ))
        .unwrap(),
        KastTerm::Sequence(Vec::new()),
    );
    assert_eq!(
        prog.computation_head_kore("prog")
            .map(|item| item.map(ToString::to_string)),
        Some(Some(parse_pattern(wrap).unwrap().to_string()))
    );
    assert_eq!(prog.computation_head_kore("k"), None);
}

#[test]
fn parse_positions_name_the_line_and_column() {
    assert_eq!(
        super::located("prog.imp", "int x;\nfooo", Some(10)),
        "prog.imp:2:4"
    );
    assert_eq!(super::located("prog.imp", "foo", None), "prog.imp");
    assert_eq!(super::located("prog.imp", "foo", Some(99)), "prog.imp");
}

/// A variable's text that neither grammar of the reading rule parses is reported with both
/// failures, located where the text stops being readable under the rule: `word0` at `Word` is the
/// `Word` `word` and then a stray `0` under the syntax module's grammar, while the main module's
/// scanner reads `word` as a `Name` and fails at its start.
#[test]
fn a_variable_neither_grammar_reads_reports_both_failures_at_the_later_one() {
    use k_rust::{
        builtin::embedded,
        kompile::{CompilationBackend, CompileOptions, compile_loaded_definition},
        outer::{LoadOptions, ResolvedSource, load_with_options},
    };

    use super::configuration::{AssemblyError, Binding, Configuration};

    let source = r#"
module TOKENS-SYNTAX
  syntax Word ::= r"w[a-z]*" [token]
  syntax Pgm ::= "run" [symbol(run)]
endmodule
module TOKENS
  imports TOKENS-SYNTAX
  imports BASIC-K
  syntax Name ::= r"wor[a-z]*" [token, prec(2)]
  configuration <k> $PGM:Pgm </k> <w> $W:Word </w>
endmodule
"#;
    let mut resolver =
        |_: &str, path: &str| embedded(path).ok_or_else(|| format!("missing builtin {path}"));
    let loaded = load_with_options(
        ResolvedSource::new("tokens.k", source),
        "TOKENS",
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            ..CompilationBackend::Rust.load_options()
        },
    )
    .unwrap();
    let compiled = compile_loaded_definition(
        &loaded,
        CompileOptions {
            backend: CompilationBackend::Rust,
            ..CompileOptions::default()
        },
    )
    .unwrap();
    let mut configuration =
        Configuration::new(&loaded.into_definition(), compiled.configuration_variables).unwrap();
    let variables = BTreeMap::from([("W".to_owned(), Binding::Text("word0".to_owned()))]);
    let Err(AssemblyError::Configuration(error)) =
        configuration.assemble_pattern(Some(&Binding::Text("run".to_owned())), &variables, None)
    else {
        panic!("`word0` at Word should not parse");
    };
    let sources = BTreeMap::from([(
        "W".to_owned(),
        super::Source {
            label: "w.txt".to_owned(),
            text: Some("word0".to_owned()),
        },
    )]);
    let ExecError::Parse {
        input,
        sort,
        message,
    } = super::configuration_error(&error, &sources, &[])
    else {
        panic!("{error}");
    };
    assert_eq!(
        (input.as_str(), sort.as_str()),
        ("w.txt:1:5", "Word"),
        "{message}"
    );
    assert!(
        message.starts_with("syntax module attempt: ")
            && message.contains("TOKENS-SYNTAX")
            && message.contains("; main module attempt: "),
        "{message}"
    );
}

/// An initial configuration whose program a macro expands rests on the readings the macro
/// rule's parse took, and a run or search from it records them. The macro rule
/// `lit() => kw(abc)` lexes `abc` as `Kw`'s literal by literal-own-prec-in-rule-view's decided
/// reading literal-first, so the program `lit()` is `kw(abc)` only under that reading; no rule
/// writes `abc`, so the expansion is the only work that rests on it. The assembled start lists
/// the reading (both [`Configuration::assemble_pattern`], the start of a run, and the JSON a tool
/// is handed, [`Configuration::configure`]); a default run from it ([`start_request`], the
/// request [`super::Semantics::run`] sends) records it on its leaf, the readings its report
/// lists, and a strict one stops at the start at the reading's open point, taking none. The
/// search sends it as well (`search_resting_on`). The control `plain()`, through
/// `plain() => done()`, whose parse takes no reading, records none. The assertion is on the
/// backend's leaves because no krs definition writes a macro rule, so no [`super::Semantics`]
/// reaches this start; the leaves are what `run_from` reads `RunReport::readings` and
/// `RunReport::open_point` from.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "One start read end to end: the assembled start, the configured JSON, a default and a strict run, the search, and the control without a reading."
)]
fn a_start_a_macro_expands_carries_the_macro_rules_readings_into_the_run() {
    use k_rust::{
        backend::ReadingModeArg,
        builtin::embedded,
        kompile::{CompilationBackend, CompileOptions, compile_loaded_definition},
        outer::{LoadOptions, ResolvedSource, load_with_options},
    };

    use super::configuration::{Binding, Configuration};
    use super::{search_resting_on, start_request};

    const PARAMETER: &str = "literal-own-prec-in-rule-view";
    const READING: &str = "literal-first";
    let source = "module PGMMACRO\n  imports BOOL\n  syntax Kw ::= \"abc\" [token, prec(1)]\n  \
                  syntax KItem ::= kw(Kw) | done() | lit() [macro] | plain() [macro]\n  \
                  rule lit() => kw(abc)\n  rule plain() => done()\n  \
                  configuration <k> $PGM:KItem </k>\n  rule <k> kw(_) => done() </k>\nendmodule\n";
    let mut resolver =
        |_: &str, path: &str| embedded(path).ok_or_else(|| format!("missing builtin {path}"));
    let loaded = load_with_options(
        ResolvedSource::new("pgmmacro.k", source),
        "PGMMACRO",
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            ..CompilationBackend::Rust.load_options()
        },
    )
    .unwrap();
    let compiled = compile_loaded_definition(
        &loaded,
        CompileOptions {
            backend: CompilationBackend::Rust,
            ..CompileOptions::default()
        },
    )
    .unwrap();
    let mut backend = Backend::new(
        &compiled.definition_kore,
        "PGMMACRO",
        BackendOptions::default(),
    )
    .unwrap();
    let mut configuration =
        Configuration::new(&loaded.into_definition(), compiled.configuration_variables).unwrap();
    let rests = |parameter: &str, reading: &str| parameter == PARAMETER && reading == READING;

    for (program, resting) in [("lit()", true), ("plain()", false)] {
        let (start, readings) = configuration
            .assemble_pattern(
                Some(&Binding::Text(program.to_owned())),
                &BTreeMap::new(),
                None,
            )
            .unwrap();
        assert_eq!(
            readings
                .iter()
                .any(|reading| rests(&reading.parameter, &reading.reading)),
            resting,
            "{program}: {readings:?}"
        );
        let configured = configuration
            .configure(serde_json::json!({"PGM": program}).as_object().unwrap())
            .unwrap();
        let listed = configured["readings"].as_array().unwrap();
        assert_eq!(
            listed.iter().any(|reading| rests(
                reading["parameter"].as_str().unwrap(),
                reading["reading"].as_str().unwrap()
            )),
            resting,
            "{program}: {configured}"
        );

        let leaves = backend
            .execute_kore(start_request(
                &start,
                &readings,
                &RunOptions::default(),
                &StopIds::default(),
            ))
            .unwrap()
            .leaves;
        assert!(!leaves.is_empty(), "{program}");
        for leaf in &leaves {
            assert_eq!(
                leaf.readings
                    .iter()
                    .any(|reading| rests(&reading.parameter, &reading.reading)),
                resting,
                "{program}: {:?}",
                leaf.readings
            );
        }

        let found = search_resting_on(
            &mut backend,
            start.clone(),
            &readings,
            SearchOptions::default(),
        )
        .unwrap();
        assert!(!found.states.is_empty(), "{program}");
        assert_eq!(
            found
                .readings
                .iter()
                .any(|reading| rests(&reading.parameter, &reading.reading)),
            resting,
            "{program}: {:?}",
            found.readings
        );

        if resting {
            let strict = RunOptions {
                reading_mode: ReadingModeArg::Strict,
                ..RunOptions::default()
            };
            let leaves = backend
                .execute_kore(start_request(
                    &start,
                    &readings,
                    &strict,
                    &StopIds::default(),
                ))
                .unwrap()
                .leaves;
            assert!(!leaves.is_empty(), "{program}");
            for leaf in &leaves {
                assert_eq!(leaf.depth, 0, "{program}: {leaf:?}");
                assert!(
                    matches!(
                        &leaf.cause,
                        Some(k_rust::backend::SearchFailureOutput::OpenPoint {
                            parameter,
                            parameters,
                            ..
                        }) if k_rust::backend::OpenPointNames::read(
                            parameter.as_ref(),
                            parameters.as_ref(),
                        ) == [PARAMETER]
                    ),
                    "{program}: {:?}",
                    leaf.cause
                );
                assert!(
                    !leaf
                        .readings
                        .iter()
                        .any(|reading| rests(&reading.parameter, &reading.reading)),
                    "{program}: {:?}",
                    leaf.readings
                );
            }
        }
    }
}

#[test]
fn log_lines_keep_each_user_log_message_in_order() {
    let effects = ["first", "second"].map(|message| EffectOutput::UserLog {
        message: message.into(),
    });
    assert_eq!(log_lines(&effects), ["first", "second"]);
    assert!(log_lines(&[]).is_empty());
}

/// A raw KORE definition whose one rule rewrites to an application of a partial function with
/// no equations, so the backend splits on whether the result is defined.
fn partial_backend() -> Backend {
    let definition = r#"[]
        module MAIN
            sort SortState{} []
            symbol initial{}() : SortState{} [constructor{}()]
            symbol wrap{}(SortState{}) : SortState{} [constructor{}()]
            symbol undef{}() : SortState{} [function{}()]
            symbol empty{}() : SortState{} [constructor{}()]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(initial{}(), \top{SortState{}}()), wrap{}(undef{}())
            ) [label{}("wrap")]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(empty{}(), \top{SortState{}}()), \bottom{SortState{}}()
            ) [label{}("empty")]
        endmodule []"#;
    Backend::new(definition, "MAIN", BackendOptions::default()).unwrap()
}

fn leaves(
    backend: &mut Backend,
    state: &str,
    strategy: ExecutionStrategy,
) -> Vec<KoreExecutionLeaf> {
    let mut request = ExecuteRequest::new(parse_pattern(state).unwrap());
    request.strategy = strategy;
    backend.execute_kore(request).unwrap().leaves
}

#[test]
fn a_run_follows_the_defined_leaf_of_a_definedness_split() {
    let mut backend = partial_backend();
    let hooks = result_sort_hooks(&mut backend).unwrap();
    let split = leaves(&mut backend, "initial{}()", ExecutionStrategy::Any);
    let mut reasons = split.iter().map(|leaf| leaf.reason).collect::<Vec<_>>();
    reasons.sort_by_key(|reason| format!("{reason:?}"));
    assert_eq!(
        reasons,
        [HaltReasonOutput::Stuck, HaltReasonOutput::Trivial]
    );

    let path = one_path(split.clone(), &Named::default()).unwrap();
    assert_eq!(Halt::from_backend(path.leaf.reason), Halt::Stuck);
    assert_eq!(path.leaf.depth, 1);
    assert_eq!(
        term(path.leaf.state.clone(), &hooks)
            .unwrap()
            .kore()
            .to_string(),
        "wrap{}(undef{}())"
    );
    assert!(path.valueless.is_empty());

    // `undef` is partial and has no equation, so `undef()` has no value, and neither has the
    // state that holds it: the run is undefined there, and names the term.
    let path = one_path(split, &Named::partial(&["undef"])).unwrap();
    assert_eq!(Halt::from_backend(path.leaf.reason), Halt::Undefined);
    assert_eq!(path.leaf.depth, 1);
    assert_eq!(path.valueless, [pattern("undef{}()")]);
}

/// `partial_backend`'s `wrap` rule, declared to preserve definedness: the backend takes its
/// successor `wrap(undef())` as defined, so it does not split on `undef()`'s definedness.
fn preserving_backend() -> Backend {
    let definition = r#"[]
        module MAIN
            sort SortState{} []
            symbol initial{}() : SortState{} [constructor{}()]
            symbol wrap{}(SortState{}) : SortState{} [constructor{}()]
            symbol undef{}() : SortState{} [function{}()]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(initial{}(), \top{SortState{}}()), wrap{}(undef{}())
            ) [label{}("wrap"), preserves-definedness{}()]
        endmodule []"#;
    Backend::new(definition, "MAIN", BackendOptions::default()).unwrap()
}

/// A stop before a rule proposes the rule's successor, which is read as a run's end is (CF-22).
/// `wrap`'s successor holds `undef()`, which has no value where `undef` is partial and has no
/// equation. Where the backend split the step on `undef()`'s definedness, the stopped leaf's
/// condition reads it and the leaf is already undefined; where it did not (`wrap` preserves
/// definedness), the proposal's reading finds the term: the step reaches no state, and the run
/// ends undefined where it would have stopped, after no step. Where `undef` may have a value,
/// the stop stands and proposes the successor.
#[test]
fn a_stop_before_a_rule_whose_successor_has_no_value_is_an_undefined_step() {
    let stops = StopIds {
        before: vec!["wrap".to_owned()],
        after: Vec::new(),
        ..StopIds::default()
    };
    let start = pattern("initial{}()");
    let partial = Named::partial(&["undef"]);
    let stopped = |backend: &mut Backend, heads: &Named| {
        let leaves = backend
            .execute_kore(run_request(&start, &RunOptions::default(), &stops))
            .unwrap()
            .leaves;
        one_path(leaves, heads).unwrap()
    };

    let split = stopped(&mut partial_backend(), &partial);
    assert!(split.held);
    assert_eq!(Halt::from_backend(split.leaf.reason), Halt::Undefined);
    assert_eq!(split.leaf.depth, 0);

    let mut backend = preserving_backend();
    let path = stopped(&mut backend, &partial);
    assert!(!path.held);
    assert_eq!(path.leaf.reason, HaltReasonOutput::CutPoint);
    let (leaf, proposed) = read_proposal(path.leaf, &partial).unwrap();
    assert_eq!(Halt::from_backend(leaf.reason), Halt::Undefined);
    assert_eq!(leaf.depth, 0);
    assert_eq!(pattern_text(&leaf.state), "initial{}()");
    assert_eq!(proposed.err().unwrap(), [pattern("undef{}()")]);

    let path = stopped(&mut backend, &Named::default());
    let (leaf, proposed) = read_proposal(path.leaf, &Named::default()).unwrap();
    assert_eq!(Halt::from_backend(leaf.reason), Halt::Stopped);
    assert_eq!(pattern_text(&leaf.state), "initial{}()");
    let proposed = proposed.ok().unwrap();
    assert_eq!(proposed.rule_id, "wrap");
    assert_eq!(proposed.successor.to_string(), "wrap{}(undef{}())");
}

#[test]
fn a_run_is_undefined_only_when_every_leaf_is() {
    let mut backend = partial_backend();
    let leaf = one_path(
        leaves(&mut backend, "empty{}()", ExecutionStrategy::Any),
        &Named::default(),
    )
    .unwrap()
    .leaf;
    assert_eq!(Halt::from_backend(leaf.reason), Halt::Undefined);

    // Two leaves under no condition break a run's contract: the internal error stays.
    let mut backend = branching_backend();
    let error = one_path(
        leaves(&mut backend, "initial{}()", ExecutionStrategy::All),
        &Named::default(),
    );
    assert!(matches!(error, Err(PathError::Several(2))), "{error:?}");
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "One proof report read end to end: its verdicts, its evidence and what it omits for a timeout."
)]
fn proof_reports_keep_empty_success_and_render_its_contradiction_terms_as_kast() {
    use k_rust::{
        builtin::embedded,
        definition::CheckMode,
        kompile::{CompilationBackend, CompileOptions, compile_loaded_definition},
        outer::{LoadOptions, ResolvedSource, load_with_options},
    };
    let source = r"
module EMPTY-EVIDENCE
  imports INT
  syntax Int ::= bad(Int) [function, total]
  configuration <k> $PGM:K </k> <n> 0 </n>
  rule [bad-equation]: bad(X:Int) => X /Int 0
endmodule
module EMPTY-EVIDENCE-SPEC
  imports EMPTY-EVIDENCE
  claim [empty]: <k> .K </k> <n> bad(0) => 0 </n>
endmodule
";
    let mut resolver =
        |_: &str, path: &str| embedded(path).ok_or_else(|| format!("missing builtin {path}"));
    let loaded = load_with_options(
        ResolvedSource::new("empty.k", source),
        "EMPTY-EVIDENCE-SPEC",
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            configuration_module: Some("EMPTY-EVIDENCE".into()),
            ..CompilationBackend::Rust.load_options()
        },
    )
    .unwrap();
    let compiled = compile_loaded_definition(
        &loaded,
        CompileOptions {
            backend: CompilationBackend::Rust,
            default_claims_to_all_path: true,
            check_mode: CheckMode::Proof {
                definition_module: "EMPTY-EVIDENCE".into(),
            },
            ..CompileOptions::default()
        },
    )
    .unwrap();
    let mut backend = Backend::new(
        &compiled.definition_kore,
        "EMPTY-EVIDENCE-SPEC",
        BackendOptions::default(),
    )
    .unwrap();
    let hooks = result_sort_hooks(&mut backend).unwrap();
    let claim = super::ClaimInfo {
        label: "EMPTY-EVIDENCE-SPEC.empty".into(),
        module: "EMPTY-EVIDENCE-SPEC".into(),
        modality: super::Modality::AllPath,
        origin: None,
        trusted: false,
        backend_label: "EMPTY-EVIDENCE-SPEC.empty".into(),
    };
    // The default table's provided hooks, which the backend was loaded with.
    let provided = k_rust::backend::proving::provided_hooks(
        &k_rust::k_rust_backend::hook_table::default_table(),
        &|_| None,
    );
    // A claim timeout of zero cancels the proof before it starts: the claim times out, with no
    // leaves, and the backend proves it as before afterwards (the token was the proof's own).
    // What the cancelled proof evaluated is unknown, so its report lists no provided hook.
    let cancelled = super::prove_claim(
        &mut backend,
        &hooks,
        &provided,
        &claim,
        super::ProofBounds {
            depth: None,
            reading_mode: super::ReadingModeArg::Default,
        },
        Some(std::time::Duration::ZERO),
    )
    .unwrap();
    assert_eq!(cancelled.verdict, super::Verdict::Timeout);
    assert!(cancelled.leaves.is_empty());
    assert_eq!(cancelled.provided_hooks, None);
    assert!(!cancelled.depends_on_provided_hooks());
    let reports = [super::prove_claim(
        &mut backend,
        &hooks,
        &provided,
        &claim,
        super::ProofBounds {
            depth: None,
            reading_mode: super::ReadingModeArg::Default,
        },
        None,
    )
    .unwrap()];
    assert_eq!(reports[0].verdict, super::Verdict::Proven);
    // A proof that read no provided hook lists each of the table's, none evaluated.
    let listed = reports[0].provided_hooks.as_deref().unwrap();
    assert_eq!(listed.len(), provided.len());
    assert!(listed.iter().all(|hook| !hook.evaluated));
    assert!(!reports[0].depends_on_provided_hooks());
    // A wall the proof does not reach changes nothing.
    let walled = super::prove_claim(
        &mut backend,
        &hooks,
        &provided,
        &claim,
        super::ProofBounds {
            depth: None,
            reading_mode: super::ReadingModeArg::Default,
        },
        Some(std::time::Duration::from_secs(600)),
    )
    .unwrap();
    assert_eq!(walled.verdict, super::Verdict::Proven);
    assert!(reports[0].trusted_claims.is_empty());
    assert!(reports[0].leaves[0].vacuous);
    assert!(!reports[0].leaves[0].certified);
    let json = serde_json::to_value(&reports[0]).unwrap();
    assert_eq!(
        json["leaves"][0]["contradicted_total"]["application"]["format"],
        "KAST"
    );
    assert_eq!(
        json["leaves"][0]["contradicted_total"]["undefined"]["format"],
        "KAST"
    );
}

/// Heads named by hand: the partial functions defined by their equations alone, and the data.
#[derive(Default)]
struct Named {
    partial: Vec<&'static str>,
}

impl Named {
    fn partial(partial: &[&'static str]) -> Self {
        Self {
            partial: partial.to_vec(),
        }
    }
}

impl valueless::Heads for Named {
    fn is_equational_partial(&self, symbol: &str) -> bool {
        self.partial.contains(&symbol)
    }

    fn is_data(&self, symbol: &str) -> bool {
        matches!(
            symbol,
            "inj" | "flag" | "done" | "test" | "acc" | "state" | "go"
        )
    }
}

fn pattern(text: &str) -> k_rust::kore::ast::Pattern {
    parse_pattern(text).unwrap()
}

/// A defined leaf at `depth` holding `state`, from a run of the partial backend.
fn leaf(state: &str, depth: u64) -> KoreExecutionLeaf {
    let mut backend = partial_backend();
    let mut leaf = leaves(&mut backend, "initial{}()", ExecutionStrategy::Any)
        .into_iter()
        .find(|leaf| leaf.reason == HaltReasonOutput::Stuck)
        .expect("a stuck leaf");
    leaf.state = pattern(state);
    leaf.depth = depth;
    leaf.trace.clear();
    leaf
}

fn state(path: &OnePath) -> String {
    path.leaf.state.to_string()
}

const F_TRUE: &str = r#"f{}(\dv{SortBool{}}("true"))"#;

/// The two leaves the backend returns where a rule's condition reads `f(true)`, the application
/// of a partial function defined by its equations alone, none of which applies at `true`
/// (finding NT-37-2): the rule applied where `f(true)` is defined and `true`, and the state left
/// where it is not `true`.
fn split_over(term: &str, held: &str) -> Vec<KoreExecutionLeaf> {
    vec![
        leaf(
            &format!(
                r#"\and{{SortState{{}}}}(done{{}}(), \ceil{{SortBool{{}}, SortState{{}}}}({term}), \equals{{SortBool{{}}, SortState{{}}}}(\dv{{SortBool{{}}}}("true"), {term}))"#
            ),
            1,
        ),
        leaf(
            &format!(
                r#"\and{{SortState{{}}}}({held}, \not{{SortState{{}}}}(\equals{{SortBool{{}}, SortState{{}}}}(\dv{{SortBool{{}}}}("true"), {term})))"#
            ),
            0,
        ),
    ]
}

/// A condition over a term with no value does not hold: the leaf where it holds is no state, and
/// the state the other leaf is holds the term, so it has none; the run is undefined there, with
/// any number of leaves (finding NT-42-2: one leaf).
#[test]
fn a_state_holding_a_term_with_no_value_has_none() {
    let heads = Named::partial(&["f"]);
    let held = format!("flag{{}}({F_TRUE})");
    let path = one_path(split_over(F_TRUE, &held), &heads).unwrap();
    assert_eq!(Halt::from_backend(path.leaf.reason), Halt::Undefined);
    assert_eq!(path.leaf.depth, 0);
    assert_eq!(path.valueless, [pattern(F_TRUE)]);
    // The condition the reading decided holds: the state is its configuration.
    assert_eq!(state(&path), held);

    let path = one_path(vec![leaf(&held, 0)], &heads).unwrap();
    assert_eq!(Halt::from_backend(path.leaf.reason), Halt::Undefined);
    assert_eq!(path.valueless, [pattern(F_TRUE)]);

    // A state whose condition gives the term a value is no state: alone, the run is undefined.
    let applied = split_over(F_TRUE, &held).remove(0);
    let path = one_path(vec![applied], &heads).unwrap();
    assert_eq!(Halt::from_backend(path.leaf.reason), Halt::Undefined);
    assert_eq!(path.valueless, [pattern(F_TRUE)]);
}

/// Where the condition built the term with no value and the state does not hold it, the rule
/// whose condition read it did not apply: the run ends as the other leaf does, naming the term.
#[test]
fn a_condition_over_a_term_with_no_value_does_not_hold() {
    let heads = Named::partial(&["f"]);
    let path = one_path(split_over(F_TRUE, "go{}()"), &heads).unwrap();
    assert_eq!(Halt::from_backend(path.leaf.reason), Halt::Stuck);
    assert_eq!(path.leaf.depth, 0);
    assert_eq!(path.valueless, [pattern(F_TRUE)]);
    assert_eq!(state(&path), "go{}()");
}

/// A term the backend left unevaluated that may have a value is no witness: a symbolic value
/// (an existential's `?V`), or a function that is not partial (`total`) or is hooked. A split
/// over it is the definition's, and the run names it rather than choosing a state.
#[test]
fn a_split_over_a_term_that_may_have_a_value_is_undecided() {
    let symbolic = r"VarV:SortInt{}";
    for (term, heads) in [
        (symbolic, Named::partial(&["f"])),
        (r#"opaque{}(\dv{SortInt{}}("1"))"#, Named::partial(&["f"])),
        // `f` applied to a symbolic argument: its equations' matching is not decided.
        (r"f{}(VarV:SortInt{})", Named::partial(&["f"])),
    ] {
        let held = format!("test{{}}({term})");
        let Err(PathError::Undecided { states, over }) = one_path(split_over(term, &held), &heads)
        else {
            panic!("a split over `{term}` is no one path");
        };
        assert_eq!(states, 2);
        assert_eq!(over, [pattern(term)]);
    }
    let error = one_path(split_over(symbolic, "test{}()"), &Named::default());
    assert!(matches!(error, Err(PathError::Undecided { .. })));
}

/// Where the leaves that are no state leave one whose condition the reading does not decide,
/// that leaf is the path, and its state keeps its condition.
#[test]
fn a_kept_leaf_keeps_the_condition_the_reading_does_not_decide() {
    let heads = Named::partial(&["f"]);
    let mut leaves = split_over(F_TRUE, "go{}()");
    let open = format!(
        r#"\and{{SortState{{}}}}(go{{}}(), \not{{SortState{{}}}}(\equals{{SortBool{{}}, SortState{{}}}}(\dv{{SortBool{{}}}}("true"), {F_TRUE})), \equals{{SortInt{{}}, SortState{{}}}}(VarV:SortInt{{}}, \dv{{SortInt{{}}}}("1")))"#
    );
    leaves[1] = leaf(&open, 0);
    let path = one_path(leaves, &heads).unwrap();
    assert_eq!(Halt::from_backend(path.leaf.reason), Halt::Stuck);
    assert_eq!(state(&path), pattern(&open).to_string());
    assert_eq!(path.valueless, [pattern(F_TRUE)]);

    // One leaf whose condition reads a term with a value the backend left (`#Ceil(b ; c)` under
    // a withdrawn equation head) is printed as it is.
    let residual =
        r"\and{SortState{}}(go{}(), \ceil{SortState{}, SortState{}}(seq{}(go{}(), go{}())))";
    let path = one_path(vec![leaf(residual, 1)], &heads).unwrap();
    assert_eq!(Halt::from_backend(path.leaf.reason), Halt::Stuck);
    assert_eq!(state(&path), pattern(residual).to_string());
    assert!(path.valueless.is_empty());
}

/// The backend states a projection's definedness as `#Exists V . {t #Equals V}`, a predicate: a
/// term with no value has no value `V` is equal to, so the condition does not hold where `t`
/// holds one, and the state is its configuration. Read so, the state's configuration is read
/// too, so a term with no value beside a projection whose operand may have one (`opaque(1)`) is
/// found there (`prj(noval(red))`, `duo(prj(opq(1)), size(red))`, `alias_clauses`).
#[test]
fn a_projection_s_definedness_is_a_condition_read_as_any_other() {
    let heads = Named::partial(&["f"]);
    let defined = |term: &str| {
        format!(
            r"\exists{{SortState{{}}}}(VarK:SortInt{{}}, \equals{{SortInt{{}}, SortState{{}}}}({term}, VarK:SortInt{{}}))"
        )
    };
    let projected = format!("test{{}}(project{{}}({F_TRUE}))");
    let path = one_path(
        vec![leaf(
            &format!(r"\and{{SortState{{}}}}({projected}, {})", defined(F_TRUE)),
            0,
        )],
        &heads,
    )
    .unwrap();
    assert_eq!(Halt::from_backend(path.leaf.reason), Halt::Undefined);
    assert_eq!(path.valueless, [pattern(F_TRUE)]);
    assert_eq!(state(&path), projected);

    let opaque = r#"opaque{}(\dv{SortInt{}}("1"))"#;
    let beside = format!(
        r"\and{{SortState{{}}}}(test{{}}(project{{}}({opaque}), {F_TRUE}), {})",
        defined(opaque)
    );
    let path = one_path(vec![leaf(&beside, 0)], &heads).unwrap();
    assert_eq!(Halt::from_backend(path.leaf.reason), Halt::Undefined);
    assert_eq!(path.valueless, [pattern(F_TRUE)]);

    // Alone, the projection of a term that may have a value is a state, its condition printed.
    let open = format!(
        r"\and{{SortState{{}}}}(test{{}}(project{{}}({opaque})), {})",
        defined(opaque)
    );
    let path = one_path(vec![leaf(&open, 0)], &heads).unwrap();
    assert_eq!(Halt::from_backend(path.leaf.reason), Halt::Stuck);
    assert_eq!(state(&path), pattern(&open).to_string());
    assert!(path.valueless.is_empty());
    // Two such leaves are undecided over the operand, not over the bound `V`.
    let Err(PathError::Undecided { over, .. }) = one_path(
        vec![leaf(&open, 0), leaf(&open.replace("test{}(", "go{}("), 0)],
        &heads,
    ) else {
        panic!("two leaves over `opaque(1)` are no one path");
    };
    assert_eq!(over, [pattern(opaque)]);
}

/// The entries of the deep states below: a log of a million entries, which a state holds as a
/// chain one level per entry.
const LOG_ENTRIES: usize = 1_000_000;

/// Run `work` on a thread of 8 MiB, a main thread's default on Linux: a walk that recursed once
/// per level of a state overflowed it at a few thousand levels.
fn on_an_8_mib_thread(work: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(work)
        .expect("the worker spawns")
        .join()
        .expect("the worker finishes");
}

/// Heads of a state that logs `acc` entries in a builtin list: the list's symbols and `acc`
/// build values, and `f` is a partial function defined by its equations alone.
struct LogHeads;

impl valueless::Heads for LogHeads {
    fn is_equational_partial(&self, symbol: &str) -> bool {
        symbol == "f"
    }

    fn is_data(&self, symbol: &str) -> bool {
        matches!(
            symbol,
            "Lbl'Unds'List'Unds'" | "LblListItem" | "Lbl'Stop'List" | "acc" | "state"
        )
    }
}

fn apply(name: &str, arguments: Vec<k_rust::kore::ast::Pattern>) -> k_rust::kore::ast::Pattern {
    k_rust::kore::ast::Pattern::Application {
        symbol: k_rust::kore::ast::Symbol {
            name: name.to_owned(),
            sort_parameters: Vec::new(),
        },
        arguments,
    }
}

/// How a log's `_List_` chain nests: each entry concatenated after the entries before it (`Left`),
/// as a step that appends to a log builds it, or before the entries after it (`Right`).
#[derive(Clone, Copy, Debug)]
enum Nesting {
    Left,
    Right,
}

/// `state(log)`, `log` a `_List_` chain of [`LOG_ENTRIES`] `acc` entries nested as `nesting`
/// says, over `first`, the chain's innermost part.
fn logged(first: k_rust::kore::ast::Pattern, nesting: Nesting) -> k_rust::kore::ast::Pattern {
    let mut log = first;
    for entry in 0..LOG_ENTRIES {
        let value = k_rust::kore::ast::Pattern::DomainValue {
            sort: k_rust::kore::ast::Sort::Application {
                name: "SortInt".to_owned(),
                arguments: Vec::new(),
            },
            value: k_rust::kore::ast::KoreString::from_bytes(entry.to_string().into_bytes()),
        };
        let item = apply("LblListItem", vec![apply("acc", vec![value])]);
        let arguments = match nesting {
            Nesting::Left => vec![log, item],
            Nesting::Right => vec![item, log],
        };
        log = apply("Lbl'Unds'List'Unds'", arguments);
    }
    apply("state", vec![log])
}

fn state_sort() -> k_rust::kore::ast::Sort {
    k_rust::kore::ast::Sort::Application {
        name: "SortState".to_owned(),
        arguments: Vec::new(),
    }
}

/// A state that holds a million-entry log, nested either way, is read on an 8 MiB thread: whether
/// it is a value, the witnesses it holds, whether it holds a variable, and a `#Ceil` of it.
#[test]
fn a_million_entry_log_is_read_for_witnesses_on_an_8_mib_thread() {
    on_an_8_mib_thread(|| {
        for nesting in [Nesting::Left, Nesting::Right] {
            let heads = LogHeads;
            let empty = logged(apply("Lbl'Stop'List", Vec::new()), nesting);
            assert!(valueless::is_value(&empty, &heads));
            assert!(!valueless::is_symbolic(&empty));
            let mut held = Vec::new();
            valueless::witnesses(&empty, &heads, &mut held);
            assert!(held.is_empty());
            let ceil = k_rust::kore::ast::Pattern::Ceil {
                operand_sort: Box::new(state_sort()),
                result_sort: state_sort(),
                argument: Box::new(empty),
            };
            let mut read = Vec::new();
            assert_eq!(
                valueless::read(&[&ceil], &heads, &mut read),
                valueless::Reading::Holds
            );
            drop(ceil);

            // The witness is the log's innermost part, a million levels down.
            let witness = pattern(F_TRUE);
            let over_witness = logged(witness.clone(), nesting);
            assert!(!valueless::is_value(&over_witness, &heads));
            let mut held = Vec::new();
            valueless::witnesses(&over_witness, &heads, &mut held);
            assert_eq!(held, [&witness]);
            let ceil = k_rust::kore::ast::Pattern::Ceil {
                operand_sort: Box::new(state_sort()),
                result_sort: state_sort(),
                argument: Box::new(over_witness),
            };
            let mut read = Vec::new();
            assert_eq!(
                valueless::read(&[&ceil], &heads, &mut read),
                valueless::Reading::Fails
            );
            assert_eq!(read, [&witness]);
            drop(ceil);

            // A variable a million levels down is found, and a quantifier's own variable there is
            // not the run's.
            let variable = k_rust::kore::ast::Variable {
                kind: k_rust::kore::ast::VariableKind::Element,
                name: "VarV".to_owned(),
                sort: state_sort(),
            };
            let over_variable = logged(
                k_rust::kore::ast::Pattern::Variable(variable.clone()),
                nesting,
            );
            assert!(valueless::is_symbolic(&over_variable));
            let bound = k_rust::kore::ast::Pattern::Exists {
                sort: state_sort(),
                variable: Box::new(variable.clone()),
                body: Box::new(k_rust::kore::ast::Pattern::Equals {
                    operand_sort: Box::new(state_sort()),
                    result_sort: state_sort(),
                    left: Box::new(k_rust::kore::ast::Pattern::Variable(variable)),
                    right: Box::new(over_variable),
                }),
            };
            let mut read = Vec::new();
            assert_eq!(
                valueless::read(&[&bound], &heads, &mut read),
                valueless::Reading::Open { over: vec![&bound] }
            );
            assert!(read.is_empty());
        }
    });
}

/// A state whose path condition is a million conjuncts, nested one `#And` per conjunct, splits
/// on an 8 MiB thread into its configuration and its conjuncts in order.
#[test]
fn a_million_nested_conjuncts_split_on_an_8_mib_thread() {
    on_an_8_mib_thread(|| {
        let configuration = apply("go", Vec::new());
        let conjunct = |index: usize| k_rust::kore::ast::Pattern::Equals {
            operand_sort: Box::new(state_sort()),
            result_sort: state_sort(),
            left: Box::new(apply("acc", vec![apply(&format!("c{index}"), Vec::new())])),
            right: Box::new(apply("acc", vec![apply(&format!("c{index}"), Vec::new())])),
        };
        let mut condition = conjunct(LOG_ENTRIES - 1);
        for index in (0..LOG_ENTRIES - 1).rev() {
            condition = k_rust::kore::ast::Pattern::And {
                sort: state_sort(),
                arguments: vec![conjunct(index), condition],
            };
        }
        let state = k_rust::kore::ast::Pattern::And {
            sort: state_sort(),
            arguments: vec![configuration.clone(), condition],
        };
        let split = valueless::split(&state);
        assert_eq!(split.configuration, Some(&configuration));
        assert_eq!(split.predicates.len(), LOG_ENTRIES);
        for index in [0, 1, LOG_ENTRIES - 1] {
            assert_eq!(
                split.predicates[index],
                &conjunct(index),
                "conjunct {index}"
            );
        }
    });
}

/// A timeout replaces an undecided or bounded part of a claim, never a refutation: a
/// counterexample or a failure refutes the claim whatever the parts not yet proven give.
#[test]
fn a_timeout_is_weaker_than_an_undecided_part_and_stronger_than_a_refutation() {
    use super::Verdict::{
        BreadthBound, DepthBound, Disproved, Failed, Indeterminate, Proven, Timeout,
    };
    for refuted in [Disproved, Failed] {
        assert_eq!(refuted.weakest(Timeout), refuted);
        assert_eq!(Timeout.weakest(refuted), refuted);
    }
    for open in [Indeterminate, DepthBound, BreadthBound, Proven] {
        assert_eq!(open.weakest(Timeout), Timeout);
        assert_eq!(Timeout.weakest(open), Timeout);
    }
    assert_eq!(Timeout.as_str(), "timeout");
    assert_eq!(serde_json::to_value(Timeout).unwrap(), "timeout");
}

/// HM-40b: a claim's report lists every provided hook of the definition with its provider,
/// marked evaluated when a proof evaluated it; a hook module is named by its identity and a
/// built-in provider by its name alone. A name the record holds that the table does not serve is
/// an error rather than a report that leaves it out.
#[test]
fn a_proof_report_names_each_provided_hook_and_whether_it_was_evaluated() {
    use k_rust::backend::proving::{ProvidedHook, ProviderIdentity};
    let identity = "ab".repeat(32);
    let provided = [
        ProvidedHook {
            hook: "KRYPTO.keccak256".into(),
            provider: ProviderIdentity {
                provider: "k-rust-hooks-krypto".into(),
                module: None,
            },
        },
        ProvidedHook {
            hook: "TOY.triple".into(),
            provider: ProviderIdentity {
                provider: "toy".into(),
                module: Some(identity.clone()),
            },
        },
    ];
    let evaluated = BTreeSet::from(["KRYPTO.keccak256".to_owned()]);
    let hooks = super::provided_hook_reports(&provided, &evaluated).unwrap();
    let report = super::ProofReport {
        claim: "SPEC.hashed".into(),
        modality: super::Modality::AllPath,
        origin: None,
        verdict: super::Verdict::Proven,
        trusted_claims: Vec::new(),
        provided_hooks: Some(hooks),
        readings: Vec::new(),
        leaves: Vec::new(),
        crash: None,
        open_points: Vec::new(),
        open_together: Vec::new(),
        reading_mode: None,
    };
    assert!(report.depends_on_provided_hooks());
    assert_eq!(
        report
            .evaluated_hooks()
            .map(|hook| hook.hook.as_str())
            .collect::<Vec<_>>(),
        ["KRYPTO.keccak256"]
    );
    assert_eq!(
        serde_json::to_value(&report).unwrap()["provided_hooks"],
        serde_json::json!([
            {"hook": "KRYPTO.keccak256", "provider": "k-rust-hooks-krypto", "evaluated": true},
            {"hook": "TOY.triple", "provider": "toy", "module": identity, "evaluated": false},
        ])
    );
    let independent = super::provided_hook_reports(&provided, &BTreeSet::new()).unwrap();
    assert!(independent.iter().all(|hook| !hook.evaluated));
    assert!(
        super::provided_hook_reports(&provided, &BTreeSet::from(["OTHER.f".to_owned()])).is_err()
    );
}

/// A result that took readings of parameters of `KCore`'s registry says so, labelling each
/// `parameter = reading`; one that took none has no such reason.
#[test]
fn a_result_resting_on_readings_labels_each_reading() {
    assert_eq!(super::open_readings(&[]), None);
    let readings = [
        super::ReadingOutput {
            parameter: "mint-literal-out-of-range".to_owned(),
            reading: "residue".to_owned(),
        },
        super::ReadingOutput {
            parameter: "rule-with-two-priorities".to_owned(),
            reading: "priority-smaller".to_owned(),
        },
    ];
    let reason = super::open_readings(&readings).unwrap();
    assert!(
        reason.contains(
            "(mint-literal-out-of-range = residue, rule-with-two-priorities = priority-smaller)"
        ),
        "{reason}"
    );
}

/// A reading is decided where the registry krust is built with decides its parameter and gives
/// it there (t410's default `rule-with-two-priorities = priority-smaller`); another reading of a
/// decided parameter, a reading at a pending row, and an unknown name are not. A pick a policy row
/// takes is decided too, since the policy fixes one answer per case. Only the undecided
/// ones give a reason a result may end otherwise, and only the decided ones are listed as such.
#[test]
fn only_readings_the_registry_does_not_decide_leave_a_result_open() {
    let reading = |parameter: &str, reading: &str| super::ReadingOutput {
        parameter: parameter.to_owned(),
        reading: reading.to_owned(),
    };
    let two =
        k_rust::k_rust_backend::open_point::Parameter::named("rule-with-two-priorities").unwrap();
    assert!(matches!(
        two.choice,
        k_rust::k_rust_backend::open_point::Choice::Default("priority-smaller")
    ));
    let decided = reading(two.name, "priority-smaller");
    let other = reading(two.name, "priority-larger");
    // A row the registry does not carry yet (one of `PENDING_ROWS`), so it decides no reading.
    // (Moved: it was string-to-int-off-syntax, which left `PENDING_ROWS` when
    // kk:t466-string-int-conversions-off-syntax settled its point, then
    // decode-bytes-undecodable, which leaves them when t540 settles its point.)
    let pending_row = k_rust::k_rust_backend::registry_rows::FLOAT_ROUNDING;
    assert!(k_rust::k_rust_backend::registry_rows::pending(pending_row).is_some());
    let pending = reading(pending_row, "some-reading");
    let unknown = reading("no-such-row", "some-reading");
    assert!(super::decided_reading(&decided));
    for undecided in [&other, &pending, &unknown] {
        assert!(!super::decided_reading(undecided), "{undecided:?}");
    }
    assert_eq!(super::undecided_readings(&[]), None);
    assert_eq!(
        super::undecided_readings(std::slice::from_ref(&decided)),
        None
    );
    assert_eq!(
        super::decided_readings(std::slice::from_ref(&decided)),
        ["rule-with-two-priorities = priority-smaller"]
    );
    // A policy fixes one answer per case: each pick it takes is decided, and listed as one.
    let policy =
        k_rust::k_rust_backend::open_point::Parameter::named("rule-owise-beside-priority").unwrap();
    assert!(matches!(
        policy.choice,
        k_rust::k_rust_backend::open_point::Choice::Policy { .. }
    ));
    let pick = reading(policy.name, "priority-owise");
    assert!(super::decided_reading(&pick));
    let readings = [decided, pick, other, pending];
    let reason = super::undecided_readings(&readings).unwrap();
    assert!(
        reason.contains(&format!(
            "(rule-with-two-priorities = priority-larger, {pending_row} = some-reading)"
        )),
        "{reason}"
    );
    assert_eq!(
        super::decided_readings(&readings),
        [
            "rule-with-two-priorities = priority-smaller",
            "rule-owise-beside-priority = priority-owise"
        ]
    );
}

/// A search or proof document that took no reading and stopped at no step depending on a
/// parameter keeps its version and its keys (no `readings`, `open_points` or `reading_mode`); one
/// that took a reading, or stopped at such a step in strict mode, is of its readings version and
/// names its mode and registry.
#[test]
fn report_versions_follow_readings_and_open_points() {
    use super::ReadingModeArg::{Default, Strict};
    let reading = vec![super::ReadingOutput {
        parameter: "mint-literal-out-of-range".to_owned(),
        reading: "residue".to_owned(),
    }];
    assert_eq!(super::ReadingModeReport::of(Default, &[], false), None);
    let read = super::ReadingModeReport::of(Default, &reading, false).unwrap();
    assert_eq!(read.mode, "default");
    assert_eq!(
        read.registry_sha256,
        k_rust::k_rust_backend::open_point::registry_sha256()
    );
    assert_eq!(read.registry_sha256.len(), 64);
    let open = super::ReadingModeReport::of(Strict, &[], true).unwrap();
    assert_eq!(open.mode, "strict");

    let search = |readings: Vec<super::ReadingOutput>, open_points: Vec<String>| {
        let reading_mode = super::ReadingModeReport::of(
            if open_points.is_empty() {
                Default
            } else {
                Strict
            },
            &readings,
            !open_points.is_empty(),
        );
        super::SearchReport {
            complete: open_points.is_empty(),
            solutions: Vec::new(),
            log: Vec::new(),
            implementation_chosen_values: Vec::new(),
            readings,
            open_points,
            open_together: Vec::new(),
            reading_mode,
        }
    };
    let plain = search(Vec::new(), Vec::new());
    assert_eq!(plain.schema(), super::SEARCH_REPORT_SCHEMA);
    assert_eq!(
        serde_json::to_string(&plain).unwrap(),
        r#"{"complete":true,"solutions":[]}"#
    );
    assert_eq!(
        search(reading.clone(), Vec::new()).schema(),
        super::SEARCH_REPORT_SCHEMA_READINGS
    );
    let open_search = search(
        Vec::new(),
        vec![
            "mint-literal-out-of-range".to_owned(),
            "rule-with-two-priorities".to_owned(),
        ],
    );
    assert_eq!(open_search.schema(), super::SEARCH_REPORT_SCHEMA_READINGS);
    let document = serde_json::to_value(&open_search).unwrap();
    assert_eq!(
        document["open_points"],
        serde_json::json!(["mint-literal-out-of-range", "rule-with-two-priorities"])
    );
    assert_eq!(document["reading_mode"]["mode"], "strict");

    let proof = |readings: Vec<super::ReadingOutput>| super::ProofReport {
        claim: "SPEC.c".into(),
        modality: super::Modality::AllPath,
        origin: None,
        verdict: super::Verdict::Proven,
        trusted_claims: Vec::new(),
        provided_hooks: None,
        reading_mode: super::ReadingModeReport::of(Default, &readings, false),
        readings,
        leaves: Vec::new(),
        crash: None,
        open_points: Vec::new(),
        open_together: Vec::new(),
    };
    let unread = proof(Vec::new());
    assert_eq!(
        serde_json::to_string(&unread).unwrap(),
        r#"{"claim":"SPEC.c","modality":"all-path","origin":null,"verdict":"proven","leaves":[]}"#
    );
    assert_eq!(
        super::prove_report_schema([&unread]),
        super::PROVE_REPORT_SCHEMA
    );
    let read = proof(reading);
    assert_eq!(
        super::prove_report_schema([&unread, &read]),
        super::PROVE_REPORT_SCHEMA_READINGS
    );
}

/// A search or proof stopped at a step open at several parameters together (built here: no run
/// stops so yet) keeps the set whole and is of a version of its own; one each of whose stops is
/// at one parameter keeps the readings version and its bytes. A search lists each set under
/// `open_together` (the list sorted by name and each set once, each set's members in the
/// registry's row order) and its one-point stops alone under `open_points`; a proof leaf names
/// its set under `open_together`, with no `open_point`, and the claim's keys mean what the
/// search's do.
#[test]
fn a_stop_at_several_parameters_together_keeps_its_set_and_takes_its_version() {
    use super::ReadingModeArg::Strict;
    let (p, q) = ("overload-uncovered-arguments", "int-pow-negative");
    let search = |open_points: Vec<String>, open_together: Vec<Vec<String>>| super::SearchReport {
        complete: false,
        solutions: Vec::new(),
        log: Vec::new(),
        implementation_chosen_values: Vec::new(),
        readings: Vec::new(),
        open_points,
        open_together,
        reading_mode: super::ReadingModeReport::of(Strict, &[], true),
    };
    let alone = search(vec![p.to_owned(), q.to_owned()], Vec::new());
    assert_eq!(alone.schema(), super::SEARCH_REPORT_SCHEMA_READINGS);
    assert!(
        serde_json::to_value(&alone)
            .unwrap()
            .get("open_together")
            .is_none()
    );
    let together = search(Vec::new(), vec![vec![p.to_owned(), q.to_owned()]]);
    assert_eq!(together.schema(), super::SEARCH_REPORT_SCHEMA_OPEN_TOGETHER);
    let document = serde_json::to_value(&together).unwrap();
    assert!(document.get("open_points").is_none(), "{document}");
    assert_eq!(document["open_together"], serde_json::json!([[p, q]]));

    let (leaf, proof) = (open_leaf, stopped_proof);
    let one = proof(vec![leaf(Some(p), None)]);
    assert!(!one.stops_open_together());
    assert_eq!(
        super::prove_report_schema([&one]),
        super::PROVE_REPORT_SCHEMA_READINGS
    );
    let joint = proof(vec![
        leaf(Some(q), None),
        leaf(None, Some(vec![p.to_owned(), q.to_owned()])),
        leaf(None, Some(vec![p.to_owned(), q.to_owned()])),
    ]);
    assert!(joint.stops_open_together());
    assert_eq!(
        super::prove_report_schema([&one, &joint]),
        super::PROVE_REPORT_SCHEMA_OPEN_TOGETHER
    );
    assert_eq!(
        super::ProofVersion::of(&one)
            .join(super::ProofVersion::of(&joint))
            .schema(),
        super::PROVE_REPORT_SCHEMA_OPEN_TOGETHER
    );
    let document = serde_json::to_value(&joint).unwrap();
    // One meaning per key: the claim's `open_points` names the parameters a leaf stopped at
    // alone, and its `open_together` the sets leaves stopped at together, each set once, its
    // members in the registry's row order; a set is not spread into `open_points`.
    assert_eq!(document["open_points"], serde_json::json!([q]));
    assert_eq!(document["open_together"], serde_json::json!([[p, q]]));
    assert_eq!(document["leaves"][0]["open_point"], q);
    assert!(document["leaves"][0].get("open_together").is_none());
    assert!(document["leaves"][1].get("open_point").is_none());
    assert_eq!(
        document["leaves"][1]["open_together"],
        serde_json::json!([p, q])
    );
}

/// An `indeterminate` leaf of a proof that stopped at `open_point` alone or at the parameters
/// of `open_together` together (or at neither).
fn open_leaf(open_point: Option<&str>, open_together: Option<Vec<String>>) -> super::ProofLeaf {
    super::ProofLeaf {
        state: super::Term::new(
            k_rust::kore::ast::Pattern::Top {
                sort: k_rust::kore::ast::Sort::Application {
                    name: "SortS".into(),
                    arguments: Vec::new(),
                },
            },
            k_rust::kast::Term::Sequence(Vec::new()),
        ),
        depth: 1,
        outcome: "indeterminate".to_owned(),
        certified: false,
        vacuous: false,
        claim_steps: Vec::new(),
        contradicted_total: None,
        detail: None,
        open_point: open_point.map(str::to_owned),
        open_together,
    }
}

/// The strict, readingless claim `SPEC.c` whose proof ended at `leaves`, with the stops and
/// reading mode the proof derives from them ([`super::proof_stops`]).
fn stopped_proof(leaves: Vec<super::ProofLeaf>) -> super::ProofReport {
    let (open_points, open_together, reading_mode) =
        super::proof_stops(super::ReadingModeArg::Strict, &[], &leaves);
    super::ProofReport {
        claim: "SPEC.c".into(),
        modality: super::Modality::AllPath,
        origin: None,
        verdict: super::Verdict::Indeterminate,
        trusted_claims: Vec::new(),
        provided_hooks: None,
        reading_mode,
        readings: Vec::new(),
        leaves,
        crash: None,
        open_points,
        open_together,
    }
}

/// A claim whose only stop is at several parameters together stopped as much as a one-point
/// one: it names its reading mode, and its document is of `krs-exec/19`. A claim with no stop
/// and no reading names none (the contrast: only the stop differs). A one-point claim keeps the
/// bytes of its readings version: `open_points` just before `reading_mode`, and no
/// `open_together`.
#[test]
fn a_claim_stopped_only_together_names_its_reading_mode() {
    let (p, q) = ("overload-uncovered-arguments", "int-pow-negative");
    let joint_only = stopped_proof(vec![open_leaf(
        None,
        Some(vec![p.to_owned(), q.to_owned()]),
    )]);
    assert!(joint_only.open_points.is_empty());
    assert_eq!(joint_only.open_together, [[p, q]]);
    assert_eq!(
        joint_only.reading_mode.as_ref().map(|mode| mode.mode),
        Some("strict")
    );
    assert_eq!(
        super::prove_report_schema([&joint_only]),
        super::PROVE_REPORT_SCHEMA_OPEN_TOGETHER
    );
    let unstopped = stopped_proof(vec![open_leaf(None, None)]);
    assert_eq!(unstopped.reading_mode, None);
    assert_eq!(
        super::prove_report_schema([&unstopped]),
        super::PROVE_REPORT_SCHEMA
    );
    let one = stopped_proof(vec![open_leaf(Some(p), None)]);
    assert_eq!(
        serde_json::to_string(&super::ProofReport {
            leaves: Vec::new(),
            ..one
        })
        .unwrap(),
        format!(
            r#"{{"claim":"SPEC.c","modality":"all-path","origin":null,"verdict":"indeterminate","leaves":[],"open_points":["{p}"],"reading_mode":{{"mode":"strict","registry_sha256":"{}"}}}}"#,
            k_rust::k_rust_backend::open_point::registry_sha256()
        )
    );
}

/// A run whose path stopped at one parameter keeps its readings version (`krs-exec/10`, or
/// `/11` with declared ends) and its bytes: its document holds `open_point` just before
/// `reading_mode`, and no `open_together` or `open_points`. Its contrast, the same run stopped
/// at that parameter together with another, is of `krs-exec/16` (`/17`) and differs in the
/// stop's member only.
#[test]
fn a_one_point_run_keeps_its_bytes() {
    let (p, q) = ("overload-uncovered-arguments", "int-pow-negative");
    let state = super::Term::new(
        k_rust::kore::ast::Pattern::Top {
            sort: k_rust::kore::ast::Sort::Application {
                name: "SortS".into(),
                arguments: Vec::new(),
            },
        },
        k_rust::kast::Term::Sequence(Vec::new()),
    );
    let kast = serde_json::to_string(&state).unwrap();
    let (open_point, open_together, reading_mode) = super::run_stop(
        super::ReadingModeArg::Strict,
        &[],
        Some(
            &k_rust::backend::SearchFailureOutput::<k_rust::kore::ast::Pattern>::OpenPoint {
                parameter: Some(p.to_owned()),
                parameters: None,
                points_kind: None,
                rule: None,
                term: None,
                at: None,
            },
        ),
    );
    let mut run = super::RunReport {
        halt: super::Halt::Indeterminate,
        steps: 2,
        state,
        trace: Vec::new(),
        stdout: None,
        exit_code: None,
        log: Vec::new(),
        implementation_chosen_values: Vec::new(),
        readings: Vec::new(),
        open_point,
        open_together,
        reading_mode,
        valueless: Vec::new(),
        coverage: None,
        stop: None,
        stops: 0,
        stops_reported: None,
        arrivals: None,
        undecided: None,
        passed_stops: Vec::new(),
        observations: None,
        end: None,
        refusals: Vec::new(),
        end_undecided: None,
        resume: None,
        start_readings: Vec::new(),
    };
    let sha = k_rust::k_rust_backend::open_point::registry_sha256();
    assert_eq!(
        (run.schema(false), run.schema(true)),
        ("krs-exec/10", "krs-exec/11")
    );
    assert_eq!(
        serde_json::to_string(&run).unwrap(),
        format!(
            r#"{{"halt":"indeterminate","steps":2,"state":{kast},"trace":[],"stdout":null,"exit_code":null,"open_point":"{p}","reading_mode":{{"mode":"strict","registry_sha256":"{sha}"}}}}"#
        )
    );
    run.open_point = None;
    run.open_together = Some(vec![p.to_owned(), q.to_owned()]);
    assert_eq!(
        (run.schema(false), run.schema(true)),
        ("krs-exec/16", "krs-exec/17")
    );
    assert_eq!(
        serde_json::to_string(&run).unwrap(),
        format!(
            r#"{{"halt":"indeterminate","steps":2,"state":{kast},"trace":[],"stdout":null,"exit_code":null,"open_together":["{p}","{q}"],"reading_mode":{{"mode":"strict","registry_sha256":"{sha}"}}}}"#
        )
    );
}

/// A search whose states stopped at steps depending on two parameters on different branches,
/// one of them on two states, reports both, sorted and each once; other incomplete entries
/// name none.
#[test]
fn a_search_reports_every_parameter_its_states_stopped_at() {
    use k_rust::backend::{IncompleteSearchOutput, SearchFailureOutput, SearchStateOutput};
    let state = || SearchStateOutput {
        state: k_rust::kore::ast::Pattern::Top {
            sort: k_rust::kore::ast::Sort::Application {
                name: "SortS".into(),
                arguments: Vec::new(),
            },
        },
        diagnostics: Vec::new(),
        readings: Vec::new(),
        depth: 1,
        trace: Vec::new(),
        branch: Vec::new(),
        observations: Vec::new(),
        unwritable: None,
    };
    let open = |parameter: &str| SearchFailureOutput::OpenPoint {
        parameter: Some(parameter.to_owned()),
        parameters: None,
        points_kind: None,
        rule: None,
        term: None,
        at: None,
    };
    let incomplete = vec![
        IncompleteSearchOutput::Indeterminate {
            state: state(),
            reason: open("rule-with-two-priorities"),
        },
        IncompleteSearchOutput::Simplification {
            state: state(),
            error: open("mint-literal-out-of-range"),
        },
        IncompleteSearchOutput::Indeterminate {
            state: state(),
            reason: open("rule-with-two-priorities"),
        },
        IncompleteSearchOutput::DepthBound {
            state: state(),
            open: None,
        },
        IncompleteSearchOutput::ResultBound,
    ];
    assert_eq!(
        super::search_open_points(&incomplete),
        (
            vec![
                "mint-literal-out-of-range".to_owned(),
                "rule-with-two-priorities".to_owned()
            ],
            Vec::<Vec<String>>::new()
        )
    );
    assert_eq!(
        super::search_open_points(&[IncompleteSearchOutput::ResultBound]),
        (Vec::new(), Vec::new())
    );
    // A state stopped at several parameters together keeps its set whole, beside the one-point
    // stops: a stop at P and Q together is no stop at P and none at Q. Each set is as the stop
    // names it, in the registry's row order; the list is sorted by name and each set is once.
    let together = |parameters: &[&str]| SearchFailureOutput::OpenPoint {
        parameter: None,
        parameters: Some(parameters.iter().map(|&name| name.to_owned()).collect()),
        points_kind: Some(k_rust::backend::OpenPointsKindOutput::Joint),
        rule: None,
        term: None,
        at: None,
    };
    let (p, q) = ("overload-uncovered-arguments", "int-pow-negative");
    let joint = vec![
        IncompleteSearchOutput::Indeterminate {
            state: state(),
            reason: together(&[p, q]),
        },
        IncompleteSearchOutput::Simplification {
            state: state(),
            error: open("rule-with-two-priorities"),
        },
        IncompleteSearchOutput::Indeterminate {
            state: state(),
            reason: together(&[p, q]),
        },
    ];
    assert_eq!(
        super::search_open_points(&joint),
        (
            vec!["rule-with-two-priorities".to_owned()],
            vec![vec![p.to_owned(), q.to_owned()]]
        )
    );
    // Only joint stops: no one-point stop, and the set (which makes the search's document name
    // its reading mode, as a one-point stop does).
    let (alone, sets) = super::search_open_points(&joint[..1]);
    assert!(alone.is_empty());
    assert_eq!(sets, [[p, q]]);
}

/// A state of a search, at depth 1, of the pattern `\top{SortS}`.
fn search_state() -> k_rust::backend::SearchStateOutput<k_rust::kore::ast::Pattern> {
    k_rust::backend::SearchStateOutput {
        state: k_rust::kore::ast::Pattern::Top {
            sort: k_rust::kore::ast::Sort::Application {
                name: "SortS".into(),
                arguments: Vec::new(),
            },
        },
        diagnostics: Vec::new(),
        readings: Vec::new(),
        depth: 1,
        trace: Vec::new(),
        branch: Vec::new(),
        observations: Vec::new(),
        unwritable: None,
    }
}

/// The cause of a stop at `parameter` alone or at `parameters` together.
fn open_cause(
    parameter: Option<&str>,
    parameters: Option<&[&str]>,
) -> k_rust::backend::SearchFailureOutput<k_rust::kore::ast::Pattern> {
    k_rust::backend::SearchFailureOutput::OpenPoint {
        parameter: parameter.map(str::to_owned),
        parameters: parameters.map(|names| names.iter().map(|&name| name.to_owned()).collect()),
        points_kind: parameters.map(|_| k_rust::backend::OpenPointsKindOutput::Joint),
        rule: None,
        term: None,
        at: None,
    }
}

/// A search every stop of which is at several points together stopped as much as one with a
/// one-point stop: the search names its reading mode ([`super::search_stops`]), and its document
/// is of `krs-exec/18` with `open_together` and no `open_points`. The contrast, a search with no
/// stop and no reading, differs only in the stop and names none. The list of sets is sorted by
/// name, each set's members as the stop names them.
#[test]
fn a_search_stopped_only_together_names_its_reading_mode() {
    use k_rust::backend::IncompleteSearchOutput;
    let (p, q) = ("overload-uncovered-arguments", "int-pow-negative");
    let joint = [IncompleteSearchOutput::Indeterminate {
        state: search_state(),
        reason: open_cause(None, Some(&[p, q])),
    }];
    let strict = super::ReadingModeArg::Strict;
    let search = |incomplete: &[IncompleteSearchOutput<k_rust::kore::ast::Pattern>]| {
        let (open_points, open_together, reading_mode) =
            super::search_stops(strict, &[], incomplete);
        super::SearchReport {
            complete: incomplete.is_empty(),
            solutions: Vec::new(),
            log: Vec::new(),
            implementation_chosen_values: Vec::new(),
            readings: Vec::new(),
            open_points,
            open_together,
            reading_mode,
        }
    };
    let joint_only = search(&joint);
    assert_eq!(
        joint_only.reading_mode.as_ref().map(|mode| mode.mode),
        Some("strict")
    );
    assert_eq!(joint_only.schema(), "krs-exec/18");
    let document = serde_json::to_value(&joint_only).unwrap();
    assert!(document.get("open_points").is_none(), "{document}");
    assert_eq!(document["open_together"], serde_json::json!([[p, q]]));
    assert_eq!(document["reading_mode"]["mode"], "strict");
    let unstopped = search(&[]);
    assert_eq!(unstopped.reading_mode, None);
    assert_eq!(unstopped.schema(), super::SEARCH_REPORT_SCHEMA);
    let (m, r) = ("mint-literal-out-of-range", "rule-with-two-priorities");
    let (_, sets) = super::search_open_points(&[
        IncompleteSearchOutput::Indeterminate {
            state: search_state(),
            reason: open_cause(None, Some(&[p, q])),
        },
        IncompleteSearchOutput::Indeterminate {
            state: search_state(),
            reason: open_cause(None, Some(&[m, r])),
        },
    ]);
    assert_eq!(sets, [[m, r], [p, q]]);
}

/// A run's path stopped at several points together names its reading mode as a one-point stop
/// does ([`super::run_stop`]), with `open_together` and no `open_point`; one stopped at one point
/// names it with `open_point`; one that stopped at none and read nothing names none.
#[test]
fn a_run_stopped_only_together_names_its_reading_mode() {
    let (p, q) = ("overload-uncovered-arguments", "int-pow-negative");
    let strict = super::ReadingModeArg::Strict;
    let (open_point, open_together, reading_mode) =
        super::run_stop(strict, &[], Some(&open_cause(None, Some(&[p, q]))));
    assert_eq!(open_point, None);
    assert_eq!(open_together, Some(vec![p.to_owned(), q.to_owned()]));
    assert_eq!(reading_mode.map(|mode| mode.mode), Some("strict"));
    let (open_point, open_together, reading_mode) =
        super::run_stop(strict, &[], Some(&open_cause(Some(p), None)));
    assert_eq!((open_point.as_deref(), open_together), (Some(p), None));
    assert!(reading_mode.is_some());
    let (open_point, open_together, reading_mode) =
        super::run_stop::<k_rust::kore::ast::Pattern>(strict, &[], None);
    assert_eq!(
        (open_point, open_together, reading_mode),
        (None, None, None)
    );
}

/// A builtin domain is the sort its hook names (`kk:t405-hook-attribute`, [ruling.kore] (3)):
/// krs-exec reads `SortBool`'s and `SortInt`'s values as the domains' only where those sorts
/// carry `BOOL.Bool` and `INT.Int`, so a definition that gives such a name no hook, or another
/// hook, is refused by name and hook; one with the prelude's hooks, or without the names, passes.
#[test]
fn a_builtin_domain_name_without_its_hook_is_refused() {
    use super::{BUILTIN_SORT_HOOK_TICKET, BUILTIN_SORT_HOOKS, check_builtin_sort_hooks};
    assert!(
        check_builtin_sort_hooks(BUILTIN_SORT_HOOKS.map(|(name, hook)| (name, Some(hook)))).is_ok()
    );
    assert!(check_builtin_sort_hooks([("SortState", None), ("SortMInt", None)]).is_ok());
    for (sorts, sort, hook) in [
        (vec![("SortBool", None)], "SortBool", None),
        (
            vec![("SortInt", Some("INT.Int")), ("SortBool", Some("INT.Int"))],
            "SortBool",
            Some("INT.Int"),
        ),
        (
            vec![("SortInt", Some("STRING.String"))],
            "SortInt",
            Some("STRING.String"),
        ),
    ] {
        let error = check_builtin_sort_hooks(sorts).unwrap_err();
        let ExecError::BuiltinSortHook {
            sort: refused,
            hook: carried,
            ..
        } = &error
        else {
            panic!("{error}");
        };
        assert_eq!((refused.as_str(), carried.as_deref()), (sort, hook));
        let message = error.to_string();
        assert!(
            message.contains(sort) && message.contains(BUILTIN_SORT_HOOK_TICKET),
            "{message}"
        );
    }
}

/// A text of its own that declares `SortInt` without a hook loads into the backend, and
/// krs-exec refuses it before reading a value: `\dv{SortInt{}}("1")` there is no integer that
/// K's text states, so reading it as `1` would be an answer the text does not give.
#[test]
fn a_hookless_int_sort_is_refused_at_load() {
    let definition = r#"[]
        module MAIN
            sort SortInt{} [hasDomainValues{}()]
            sort SortState{} []
            symbol initial{}() : SortState{} [constructor{}()]
            symbol done{}(SortInt{}) : SortState{} [constructor{}()]
            axiom{} \rewrites{SortState{}}(
                \and{SortState{}}(initial{}(), \top{SortState{}}()),
                done{}(\dv{SortInt{}}("1"))
            ) [label{}("done")]
        endmodule []"#;
    let mut backend = Backend::new(definition, "MAIN", BackendOptions::default()).unwrap();
    let error = result_sort_hooks(&mut backend).unwrap_err();
    assert!(
        matches!(&error, ExecError::BuiltinSortHook { sort, hook: None, expected: "INT.Int" } if sort == "SortInt"),
        "{error}"
    );
}
