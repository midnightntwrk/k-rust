//! Execution semantics on the KORE krust compiles, checked in-process.
//!
//! What a run of a compiled definition ends in is the backend's contract: the leaves the backend
//! returns for an initial configuration. `cli.rs` checks how `krust krun` reports these runs
//! (printed KORE, exit status); the tests here compile the definition, assemble the initial
//! configuration from the program text as `krun` does, and ask the backend for the run directly.
//! A test whose result rests on a condition the solver decides needs the backend's Z3 solver
//! (`z3-inference`): without it the step is indeterminate.

#[path = "../support/execution_sources.rs"]
#[cfg_attr(not(feature = "z3-inference"), allow(dead_code))]
mod execution_sources;
#[cfg(feature = "z3-inference")]
use execution_sources::{NO_EVALUATOR, SEARCH_BOUND, SIZE_BOUND};
use execution_sources::{PINNED_PLUGIN_BN128, SEARCH_EXISTS};

use k_rust::k_rust_backend::definition::Admission;
use k_rust::{
    backend::{
        Backend, BackendDiagnosticOutput, BackendOptions, ExecuteRequest, HaltReasonOutput,
        IncompleteSearchOutput, KoreExecutionResult, SearchFailureOutput, SearchPatternRequest,
        SearchRequest, SearchTypeArg,
    },
    builtin::embedded,
    definition::ResolvedDefinition,
    kast::Sort,
    kompile::{
        CompilationBackend, CompileOptions, CompiledKoreArtifacts, ConfigurationAssembler,
        ProgramGrammar, compile_loaded_definition, compile_search_pattern,
    },
    kore::{ast::Pattern, codec, parser::parse_pattern, printer::Printer},
    outer::{LoadOptions, LoadedDefinition, ResolvedSource, load_with_options},
};

/// A definition compiled for the Rust backend with the prelude, and the initial configuration
/// of a program for it. Only the solver-dependent search test reads a target.
#[cfg_attr(not(feature = "z3-inference"), allow(dead_code))]
struct Compiled {
    kore: String,
    initial: Pattern,
    /// The parsing and execution contexts of the compilation, as `krun` reads a `--pattern`.
    grammar: ProgramGrammar,
    execution: ResolvedDefinition,
}

#[cfg_attr(not(feature = "z3-inference"), allow(dead_code))]
impl Compiled {
    /// The search target `contents` (a rule body, `<k> f(X) </k> requires X >Int 0`) compiled in
    /// `module` as `krun --pattern` compiles it.
    fn target(&self, module: &str, contents: &str) -> Pattern {
        compile_search_pattern(
            self.grammar.resolved(),
            &self.execution,
            module,
            contents,
            Default::default(),
        )
        .unwrap()
        .pattern
    }
}

/// Compile `source` (main module `main`, programs parsed with `syntax`) and assemble the initial
/// configuration whose `$PGM` is `program` parsed at `sort`.
fn compile(source: &str, main: &str, syntax: &str, sort: &str, program: &str) -> Compiled {
    compile_bound(source, main, syntax, sort, program, &[])
}

/// [`compile`], with the other configuration variables bound to the given texts.
fn compile_bound(
    source: &str,
    main: &str,
    syntax: &str,
    sort: &str,
    program: &str,
    bindings: &[(&str, &str)],
) -> Compiled {
    let mut resolver = |_: &str, required: &str| {
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = load_with_options(
        ResolvedSource::new("test.k", source),
        main,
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
        ConfigurationAssembler::new(&grammar, main, syntax, &artifacts.configuration_variables);
    assembler.program(&Sort::new(sort), program).unwrap();
    for (name, text) in bindings {
        assembler.bind(name, text).unwrap();
    }
    let initial = assembler.finish().unwrap().pattern;
    Compiled {
        kore: artifacts.definition_kore,
        initial,
        execution: ResolvedDefinition::resolve(&artifacts.execution_definition).unwrap(),
        grammar,
    }
}

fn execute(compiled: &Compiled, main: &str, max_depth: Option<u64>) -> KoreExecutionResult {
    let mut backend = Backend::new(&compiled.kore, main, BackendOptions::DEFAULT).unwrap();
    backend
        .execute_kore(ExecuteRequest {
            max_depth,
            ..ExecuteRequest::new(compiled.initial.clone())
        })
        .unwrap()
}

fn text(result: &KoreExecutionResult) -> Vec<String> {
    result
        .leaves
        .iter()
        .map(|leaf| Printer::compact().print_pattern(&leaf.state.clone()))
        .collect()
}

/// A search match denotes `state ∧ condition`, and the condition states each fact of the
/// state's knowledge (the definedness of its term) that the match leaves undecided. So a match
/// whose condition and diagnostics are empty has an instance: `g(f(3))` (`f` partial, no
/// equation for `3`) is matched under `\ceil(f(3))`, while `g(7)`, a total application, and a
/// map whose keys k-rust shows apart are matched under no condition. A symbolic state whose
/// definedness rests on its variables is matched under a condition mentioning them. The stated
/// condition reads back: the state conjoined with it, final itself, is matched under the same
/// condition.
#[test]
fn a_search_match_has_an_empty_condition_only_when_its_state_has_an_instance() {
    let compiled = compile(SEARCH_EXISTS, "EXISTS", "EXISTS-SYNTAX", "Pgm", "p(3)");
    let mut backend = Backend::new(&compiled.kore, "EXISTS", BackendOptions::DEFAULT).unwrap();
    let printer = Printer::compact();
    let compiled_initial = printer.print_pattern(&compiled.initial);
    let compiled_program = r#"Lblp{}(\dv{SortInt{}}("3"))"#;
    assert!(
        compiled_initial.contains(compiled_program),
        "{compiled_initial}"
    );
    let initial = |program: &str| {
        parse_pattern(&compiled_initial.replace(compiled_program, program)).unwrap()
    };
    let print = |pattern: &Pattern| Printer::compact().print_pattern(pattern);
    // Each final match's state and printed condition.
    let mut search = |initial: Pattern| {
        let response = backend
            .search_pattern_kore(SearchPatternRequest {
                search_type: SearchTypeArg::Final,
                ..SearchPatternRequest::new(
                    initial,
                    parse_pattern("VarResult:SortGeneratedTopCell{}").unwrap(),
                )
            })
            .unwrap();
        assert!(response.incomplete.is_empty(), "{:?}", response.incomplete);
        assert!(!response.matches.is_empty());
        response
            .matches
            .iter()
            .map(|found| {
                assert!(found.diagnostics.is_empty(), "{:?}", found.diagnostics);
                (
                    print(&found.state.state),
                    found.constraints.iter().map(print).collect::<Vec<_>>(),
                )
            })
            .collect::<Vec<_>>()
    };
    let conditions = |matches: &[(String, Vec<String>)]| {
        matches
            .iter()
            .map(|(_, condition)| condition.clone())
            .collect::<Vec<_>>()
    };

    let undefined = search(initial(compiled_program));
    assert_eq!(
        conditions(&undefined),
        [[r#"\ceil{SortInt{}, SortGeneratedTopCell{}}(Lblf{}(\dv{SortInt{}}("3")))"#]],
        "{undefined:?}"
    );

    for program in [
        r#"Lblp{}(\dv{SortInt{}}("0"))"#,
        r#"Lblt{}(\dv{SortInt{}}("3"))"#,
        r#"Lblm{}(\dv{SortInt{}}("3"))"#,
        "Lblt{}(VarX:SortInt{})",
        "Lblm{}(VarX:SortInt{})",
    ] {
        let found = search(initial(program));
        assert!(
            conditions(&found).iter().all(Vec::is_empty),
            "{program}: {found:?}"
        );
    }

    for (program, variables) in [
        ("Lblp{}(VarX:SortInt{})", &["Lblf{}(VarX:SortInt{})"][..]),
        (
            "Lbln{}(VarX:SortInt{}, VarY:SortInt{})",
            &["VarX:SortInt{}", "VarY:SortInt{}"][..],
        ),
    ] {
        let found = search(initial(program));
        for (_, condition) in &found {
            assert!(!condition.is_empty(), "{program}: {found:?}");
            for variable in variables {
                assert!(
                    condition.iter().any(|conjunct| conjunct.contains(variable)),
                    "{program}: {found:?}"
                );
            }
        }
    }

    let [(state, condition)] = undefined.as_slice() else {
        panic!("expected one match, found {undefined:?}");
    };
    let stated = parse_pattern(&format!(
        "\\and{{SortGeneratedTopCell{{}}}}({state}, {})",
        condition[0]
    ))
    .unwrap();
    let read_back = search(stated);
    assert_eq!(
        conditions(&read_back),
        std::slice::from_ref(condition),
        "{read_back:?}"
    );
}

/// A function the initial configuration applies that equals `#Bottom` makes the initial
/// configuration itself `\bottom`: the run ends there, before any step, in one vacuous leaf
/// whose state is `\bottom` of the configuration's sort.
#[test]
fn an_initial_configuration_that_simplifies_to_bottom_is_one_vacuous_leaf() {
    const SOURCE: &str = r#"
module MAIN
  imports INT
  syntax KItem ::= fail(Int) [function, symbol(fail)]
  rule fail(_:Int) => #Bottom
  configuration <k> fail($PGM:Int) </k> <exit exit=""> 0 </exit>
endmodule
"#;
    let compiled = compile(SOURCE, "MAIN", "MAIN", "Int", "7");
    let result = execute(&compiled, "MAIN", Some(0));
    assert_eq!(
        result
            .leaves
            .iter()
            .map(|leaf| (leaf.reason, leaf.depth))
            .collect::<Vec<_>>(),
        [(HaltReasonOutput::Vacuous, 0)],
        "{result:?}"
    );
    assert_eq!(text(&result), [r"\bottom{SortGeneratedTopCell{}}()"]);
}

/// A step whose result needs an integer above the size bound (`2 ^Int 2^24`, `1 <<Int (2^24 +
/// 1)`) is not computed, and the run neither ends in a configuration holding the application
/// nor branches on a condition over it (`<<Int` has no interpreted SMT encoding, so the solver
/// would otherwise take both `pos` and the unreachable `nonpos`): it halts on the step with the
/// unsupported-hook reason naming the bound. An application above the bound that the run
/// never needs is left unevaluated and the run goes on, in one leaf: it is dropped by a
/// short-circuit (`unusedshl`, with no definedness condition left), in a condition another
/// conjunct already decides (`guard`) or the solver decides (`decided`), or after a step that
/// carries it (`dropped`). A result within the bound is computed
/// (`computed`, 2^20 + 1 bits). `i` hides the constants from the constant folder.
#[cfg(feature = "z3-inference")]
#[test]
fn a_run_halts_on_a_result_above_the_size_bound() {
    for (program, hook) in [("used", "INT.pow"), ("shl", "INT.shl")] {
        let compiled = compile(SIZE_BOUND, "BOUND", "BOUND", "Pgm", program);
        let result = execute(&compiled, "BOUND", Some(10));
        let [leaf] = result.leaves.as_slice() else {
            panic!("{program}: {result:?}");
        };
        assert_eq!(
            (leaf.reason, leaf.depth),
            (HaltReasonOutput::UnsupportedHook, 1),
            "{program}"
        );
        let detail = leaf.detail.as_deref().unwrap_or_default();
        assert!(
            detail.contains(&format!("unsupported hook '{hook}'"))
                && detail.contains("needs more than 16777216 bits"),
            "{program}: {detail}"
        );
        let [state] = text(&result).try_into().unwrap();
        assert!(
            !state.contains("nonpos") && !state.contains("Lblpos"),
            "{program}: {state}"
        );
    }
    let item = |sort: &str, value: &str| {
        format!(r#"inj{{Sort{sort}{{}}, SortKItem{{}}}}(\dv{{Sort{sort}{{}}}}("{value}"))"#)
    };
    for (program, sort, value) in [
        ("unusedshl", "Bool", "false"),
        ("guard", "Int", "4"),
        ("decided", "Int", "1"),
        ("dropped", "Int", "9"),
        ("computed", "Bool", "true"),
    ] {
        let compiled = compile(SIZE_BOUND, "BOUND", "BOUND", "Pgm", program);
        let result = execute(&compiled, "BOUND", Some(10));
        let [state] = text(&result)
            .try_into()
            .unwrap_or_else(|leaves| panic!("{program}: {leaves:?}"));
        assert!(
            state.contains(&item(sort, value)) && !state.contains("\\ceil"),
            "{program}: {state}"
        );
    }
}

/// A definition each of whose steps adds a fresh key by any of three equal rules.
const RENAMINGS: &str = r#"
module T
  imports INT
  imports MAP
  imports LIST
  configuration <k> $PGM:KItem </k>
  syntax KItem ::= go(Map, List, Int)
  rule [ra]: <k> go(M, L, N) => go(M (?K:Int |-> 0), L ListItem(?K), N -Int 1) </k> requires N >Int 0
  rule [rb]: <k> go(M, L, N) => go(M (?K:Int |-> 0), L ListItem(?K), N -Int 1) </k> requires N >Int 0
  rule [rc]: <k> go(M, L, N) => go(M (?K:Int |-> 0), L ListItem(?K), N -Int 1) </k> requires N >Int 0
endmodule
"#;

/// Each step of `go(M, L, N)` adds a new variable `?K` to the map and the list, by any of three
/// equal rules, so the states at one depth are renamings of each other: their map entries differ
/// only in the names of their keys (which order differently once the counter reaches two digits,
/// `!10` before `!3`, and so do the sides of the equalities that keep two keys apart), while the
/// list fixes which entry is which. So each depth is one state: the search for every state (a
/// target that is one variable of the configuration's sort, as `krun` searches) finds the five
/// counters once each, and the final state once, and so does the search for states without a
/// target.
#[test]
fn a_search_finds_the_renamings_of_one_state_once() {
    let compiled = compile(RENAMINGS, "T", "T", "KItem", "go(.Map, .List, 4)");
    let counter = regex::Regex::new(r#"\("([0-9]+)"\)\), dotk\{\}\(\)"#).unwrap();
    let search = |search_type| {
        let mut backend = Backend::new(&compiled.kore, "T", BackendOptions::DEFAULT).unwrap();
        let target = parse_pattern("VarResult:SortGeneratedTopCell{}").unwrap();
        let response = backend
            .search_pattern_kore(SearchPatternRequest {
                search_type,
                ..SearchPatternRequest::new(compiled.initial.clone(), target)
            })
            .unwrap();
        assert!(response.incomplete.is_empty(), "{:?}", response.incomplete);
        let mut counters = response
            .matches
            .iter()
            .map(|found| {
                let text = Printer::compact().print_pattern(&found.state.state.clone());
                let [counter] = counter
                    .captures_iter(&text)
                    .map(|found| found[1].to_owned())
                    .collect::<Vec<_>>()
                    .try_into()
                    .unwrap_or_else(|found| panic!("{found:?} in {text}"));
                counter
            })
            .collect::<Vec<_>>();
        counters.sort();
        counters
    };
    assert_eq!(search(SearchTypeArg::Final), ["0"]);
    assert_eq!(search(SearchTypeArg::All), ["0", "1", "2", "3", "4"]);
    let states = |search_type| {
        let mut backend = Backend::new(&compiled.kore, "T", BackendOptions::DEFAULT).unwrap();
        let response = backend
            .search_kore(SearchRequest {
                search_type,
                ..SearchRequest::new(compiled.initial.clone())
            })
            .unwrap();
        assert!(response.incomplete.is_empty(), "{:?}", response.incomplete);
        let mut counters = response
            .states
            .iter()
            .map(|found| {
                let text = Printer::compact().print_pattern(&found.state.clone());
                let [counter] = counter
                    .captures_iter(&text)
                    .map(|found| found[1].to_owned())
                    .collect::<Vec<_>>()
                    .try_into()
                    .unwrap_or_else(|found| panic!("{found:?} in {text}"));
                counter
            })
            .collect::<Vec<_>>();
        counters.sort();
        counters
    };
    assert_eq!(states(SearchTypeArg::Final), ["0"]);
    assert_eq!(states(SearchTypeArg::All), ["0", "1", "2", "3", "4"]);
}

/// Whether a String holds a surrogate code point is the registry row
/// string-surrogate-code-points (kk:t802-string-surrogate-characters), whose default is
/// `scalar-values-only` (K's string syntax writes one, KORE's literals cannot). Under it no
/// character has a surrogate's number, so krust, as an executor, gives `chrChar(55296)` no value
/// (`STRING.chr` is not declared total) and records the reading: the rule whose right side is
/// `chrChar(55296)` has no successor, so the default-mode run stays at its start, with no
/// `\bottom` state, and its leaf records (string-surrogate-code-points, scalar-values-only).
/// Before the owner's rest-row ruling the run kept the application unevaluated with an
/// unsupported-hook diagnostic. Moved: `no-value` was krust's pick at kk:t712's row decided
/// `rest`, listed under `picks`; then that row's default, the same value (cause: KCore's
/// rel51); now t712's readings are t802's, and the reading recorded is t802's row's default,
/// the same value (cause: CHRROWS).
#[test]
fn chr_of_a_surrogate_takes_the_default_scalar_values_only() {
    let fixtures =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/reference/hooks");
    let source = std::fs::read_to_string(fixtures.join("hook-boundaries.k")).unwrap();
    let program = std::fs::read_to_string(fixtures.join("surrogate.hooks")).unwrap();
    let compiled = compile(
        &source,
        "HOOK-BOUNDARIES",
        "HOOK-BOUNDARIES-SYNTAX",
        "Pgm",
        &program,
    );
    let result = execute(&compiled, "HOOK-BOUNDARIES", Some(10));
    let states = text(&result).join("\n");
    assert!(
        states.contains("Lblsurrogate'Unds'HOOK-BOUNDARIES-SYNTAX'Unds'Pgm{}()")
            && !states
                .contains("LblchrChar'LParUndsRParUnds'STRING-COMMON'Unds'String'Unds'Int{}(")
            && !states.contains("\\bottom"),
        "{states}"
    );
    assert!(
        result
            .leaves
            .iter()
            .all(|leaf| leaf.readings.iter().any(|taken| {
                taken.parameter == "string-surrogate-code-points"
                    && taken.reading == "scalar-values-only"
            })),
        "{:?}",
        result
            .leaves
            .iter()
            .map(|leaf| &leaf.readings)
            .collect::<Vec<_>>()
    );
    // The reading is the row's default, no pick of krust's (`picks` is empty).
    assert!(
        result.leaves.iter().all(|leaf| leaf.picks.is_empty()),
        "{:?}",
        result
            .leaves
            .iter()
            .map(|leaf| &leaf.picks)
            .collect::<Vec<_>>()
    );
}

/// A rule that writes to the `stdout` stream cell appends to its list, and with I/O off the
/// stream buffers the concatenation of what was written: each run ends with what its rules wrote
/// in the buffer, in order, whether literals or a value read from another cell; two rules that
/// both apply write in two leaves, one item each.
#[test]
fn rules_append_their_output_to_the_stream_buffer() {
    let source = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/captured-output/test.k"),
    )
    .unwrap();
    let buffered = |program: &str| {
        let compiled = compile_bound(
            &source,
            "CAPTURED-OUTPUT",
            "CAPTURED-OUTPUT-SYNTAX",
            "Pgm",
            program,
            &[("STDIN", "\"text\""), ("IO", "\"off\"")],
        );
        let result = execute(&compiled, "CAPTURED-OUTPUT", None);
        let mut buffers = text(&result)
            .into_iter()
            .map(|state| {
                let (_, buffer) = state
                    .split_once("Lbl'Hash'buffer")
                    .unwrap_or_else(|| panic!("{program}: no stream buffer in {state}"));
                let string = regex::Regex::new(r#"\\dv\{SortString\{\}\}\("([^"]*)"\)"#).unwrap();
                string
                    .captures_iter(buffer)
                    .map(|found| found[1].to_owned())
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        buffers.sort();
        buffers
    };
    assert_eq!(buffered("literal"), [["literal output"]]);
    assert_eq!(buffered("stdin"), [["textoutput"]]);
    assert_eq!(buffered("branch"), [["first"], ["second"]]);
}

/// The BN128 hooks evaluate on the point productions of the pinned plugin, whose KORE labels are
/// generated from the production: membership is `true` on the generator of each group and `false`
/// off the curve or on another constructor of `G1Point`, adding the generator to itself and
/// multiplying it by two give the same point, and the pairing check holds. Each run ends in one
/// `result` with the hook's value, no application left.
#[test]
fn the_bn128_hooks_evaluate_on_the_pinned_plugin_point_productions() {
    let doubled = concat!(
        r#"Lbl'LParUndsCommUndsRParUnds'KRYPTO'Unds'G1Point'Unds'Int'Unds'Int{}("#,
        r#"\dv{SortInt{}}("1368015179489954701390400359078579693043519447331113978918064868415326638035"), "#,
        r#"\dv{SortInt{}}("9918110051302171585080402603319702774565515993150576347155970296011118125764"))"#,
    );
    let boolean = |value: &str| format!(r#"\dv{{SortBool{{}}}}("{value}")"#);
    for (check, expected) in [
        ("valid", boolean("true")),
        ("off-curve", boolean("false")),
        ("other-constructor", boolean("false")),
        ("g2-valid", boolean("true")),
        ("add", doubled.to_owned()),
        ("mul", doubled.to_owned()),
        ("pairing", boolean("true")),
    ] {
        let compiled = compile(PINNED_PLUGIN_BN128, "MAIN", "MAIN", "Check", check);
        let result = execute(&compiled, "MAIN", Some(10));
        let [state] = text(&result)
            .try_into()
            .unwrap_or_else(|leaves| panic!("{check}: {leaves:?}"));
        assert!(
            state.contains("Lblresult") && state.contains(&expected),
            "{check}: {state}"
        );
        assert!(
            !state.contains("BN128") && !state.contains("isValid"),
            "{check}: {state}"
        );
    }
}

/// An application of a `total` hook without an evaluator (`exponentFloat`) is left unevaluated with a
/// diagnostic, so a run whose result does not depend on it ends with that result (in the operand
/// a decided `#if` discards, `branch`, it is never evaluated, so there is no diagnostic); a run that
/// decides a condition over it, or ends on a configuration holding it, halts on the
/// unsupported-hook reason, as does one whose step rests on the definedness of a partial hook's
/// application without an evaluator (`logFloat`), which is unknown even where the application is
/// discarded (`false andBool B` leaves `\ceil(B)` as the step's obligation; moved cause, same
/// outcome: the simplifier was the error at once).
#[cfg(feature = "z3-inference")]
#[test]
fn an_application_without_an_evaluator_halts_a_run_only_where_it_is_needed() {
    let item = |sort: &str, value: &str| {
        format!(r#"inj{{Sort{sort}{{}}, SortKItem{{}}}}(\dv{{Sort{sort}{{}}}}("{value}"))"#)
    };
    for (program, value) in [
        ("unused", item("Bool", "false")),
        ("branch", item("Int", "7")),
    ] {
        let compiled = compile(NO_EVALUATOR, "NOEVAL", "NOEVAL", "Pgm", program);
        let result = execute(&compiled, "NOEVAL", Some(10));
        let [leaf] = result.leaves.as_slice() else {
            panic!("{program}: {result:?}");
        };
        assert_eq!(
            leaf.reason,
            HaltReasonOutput::Stuck,
            "{program}: {result:?}"
        );
        let [state] = text(&result).try_into().unwrap();
        assert!(state.contains(&value), "{program}: {state}");
        let diagnostics = format!("{:?}", leaf.diagnostics);
        assert_eq!(
            diagnostics.contains("UnsupportedHookUnevaluated")
                && diagnostics.contains("FLOAT.exponent"),
            program == "unused",
            "{program}: {diagnostics}"
        );
    }
    for (program, hook) in [
        ("used", "FLOAT.exponent"),
        ("decide", "FLOAT.exponent"),
        ("partial", "FLOAT.log"),
    ] {
        let compiled = compile(NO_EVALUATOR, "NOEVAL", "NOEVAL", "Pgm", program);
        let result = execute(&compiled, "NOEVAL", Some(10));
        let [leaf] = result.leaves.as_slice() else {
            panic!("{program}: {result:?}");
        };
        assert_eq!(leaf.reason, HaltReasonOutput::UnsupportedHook, "{program}");
        let detail = leaf.detail.as_deref().unwrap_or_default();
        assert!(
            detail.contains(&format!(
                "unsupported hook '{hook}' on constructor-like arguments"
            )),
            "{program}: {detail}"
        );
        let [state] = text(&result).try_into().unwrap();
        assert!(
            !state.contains("Lblpos") && !state.contains("Lblnonpos"),
            "{program}: {state}"
        );
    }
}

/// A search target's condition over a `^Int` result above the size bound is decided by the
/// solver, which reads `^Int` as the interpreted power: the final `f(X)` of `power` is a solution
/// of `X >Int 0` and not of `X <=Int 0`. Neither decision needs a value of the power: the linked
/// Z3 5.3.3 refutes `X <=Int 0`, and builds no model of `X >Int 0` ("power is too large to
/// compute") but refutes its negation. One over a `<<Int` result above the bound (no
/// interpreted encoding) is not decided either way: the search reports the state as incomplete
/// with the unsupported-hook reason and finds no solution.
#[cfg(feature = "z3-inference")]
#[test]
fn a_search_condition_on_a_result_above_the_size_bound_is_decided_only_by_an_interpreted_hook() {
    let search = |program: &str, condition: &str| {
        let compiled = compile(SEARCH_BOUND, "SEARCH-BOUND", "SEARCH-BOUND", "Pgm", program);
        let target = compiled.target(
            "SEARCH-BOUND",
            &format!("<k> f(X) </k> requires {condition}"),
        );
        let mut backend =
            Backend::new(&compiled.kore, "SEARCH-BOUND", BackendOptions::DEFAULT).unwrap();
        backend
            .search_pattern_kore(SearchPatternRequest {
                search_type: SearchTypeArg::All,
                ..SearchPatternRequest::new(compiled.initial, target)
            })
            .unwrap()
    };
    for (condition, solutions) in [("X >Int 0", 1), ("X <=Int 0", 0)] {
        let response = search("power", condition);
        assert!(
            response.incomplete.is_empty(),
            "{condition}: {:?}",
            response.incomplete
        );
        assert_eq!(
            response.matches.len(),
            solutions,
            "{condition}: {:?}",
            response.matches
        );
    }
    for condition in ["X <=Int 0", "X >Int 0"] {
        let response = search("go", condition);
        assert!(
            response.matches.is_empty(),
            "{condition}: {:?}",
            response.matches
        );
        let incomplete = format!("{:?}", response.incomplete);
        assert!(
            incomplete.contains("INT.shl") && incomplete.contains("16777217"),
            "{condition}: {incomplete}"
        );
    }
}

/// An initial configuration whose constraint is unsatisfiable (`N ==Int 0` and `N =/=Int 0`) but
/// not simplified to `\bottom` takes the rule step, whose path constraint is then refuted: the
/// run ends in one vacuous leaf at depth 1 whose state is `\bottom`.
#[test]
fn a_step_under_a_refuted_path_constraint_is_a_vacuous_leaf() {
    const SOURCE: &str = r#"
module MAIN
  imports INT
  syntax State ::= "a" | "b"
  configuration <k> $PGM:State </k>
  rule a => b [label(step)]
endmodule
"#;
    let compiled = compile(SOURCE, "MAIN", "MAIN", "State", "a");
    let condition = |operator: &str| {
        format!(
            r#"\equals{{SortBool{{}}, SortGeneratedTopCell{{}}}}({operator}{{}}(N:SortInt{{}}, \dv{{SortInt{{}}}}("0")), \dv{{SortBool{{}}}}("true"))"#
        )
    };
    let constrained = parse_pattern(&format!(
        r#"\and{{SortGeneratedTopCell{{}}}}({}, \and{{SortGeneratedTopCell{{}}}}({}, {}))"#,
        Printer::compact().print_pattern(&compiled.initial),
        condition("Lbl'UndsEqlsEqls'Int'Unds'"),
        condition("Lbl'UndsEqlsSlshEqls'Int'Unds'"),
    ))
    .unwrap();
    let mut backend = Backend::new(&compiled.kore, "MAIN", BackendOptions::DEFAULT).unwrap();
    let result = backend
        .execute_kore(ExecuteRequest::new(constrained))
        .unwrap();
    let [leaf] = result.leaves.as_slice() else {
        panic!("{result:?}");
    };
    assert_eq!((leaf.reason, leaf.depth), (HaltReasonOutput::Vacuous, 1));
    assert_eq!(text(&result), [r"\bottom{SortGeneratedTopCell{}}()"]);
}

/// Narrowing the symbolic map of `<m>` against the `mapsel` rule's `(_K |-> _V) REST` binds the
/// frame and the entry to fresh variables, which the result names with KORE identifiers.
#[cfg(feature = "z3-inference")]
#[test]
fn fresh_remainder_variables_are_kore_identifiers() {
    let compiled = compile(
        include_str!("../fixtures/reference/matching/map/test.k"),
        "TEST",
        "TEST",
        "Pgm",
        "go",
    );
    let initial = parse_pattern(include_str!(
        "../fixtures/reference/matching/map/pgm-map.kore"
    ))
    .unwrap();
    let mut backend = Backend::new(&compiled.kore, "TEST", BackendOptions::DEFAULT).unwrap();
    let result = backend
        .execute_kore(ExecuteRequest {
            max_depth: Some(1),
            ..ExecuteRequest::new(initial)
        })
        .unwrap();
    let variable = regex::Regex::new(r"([^\s(),{}]+):Sort").unwrap();
    let mut names = text(&result)
        .iter()
        .flat_map(|state| {
            variable
                .captures_iter(state)
                .map(|found| found[1].to_owned())
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    names.sort();
    names.dedup();
    let kore_identifier = |name: &str| {
        let mut characters = name.chars();
        characters
            .next()
            .is_some_and(|first| first.is_ascii_alphabetic())
            && characters
                .all(|character| character.is_ascii_alphanumeric() || "'-".contains(character))
    };
    assert!(names.iter().all(|name| kore_identifier(name)), "{names:?}");
    assert!(names.contains(&"Ex-hFrame-b0".to_owned()), "{names:?}");
    assert!(names.contains(&"VarM".to_owned()), "{names:?}");
}

/// The solver prelude of a definition holding two `smt-lemma` equations of one function with
/// different results is inconsistent, so a run that needs the solver reports that failure as its
/// result, though a rule could rewrite without end.
#[cfg(feature = "z3-inference")]
#[test]
fn a_run_reports_an_inconsistent_solver_prelude() {
    let compiled = compile(
        include_str!("../fixtures/inconsistent-smt-prelude-loop.k"),
        "LIVENESS-KRUN",
        "LIVENESS-KRUN",
        "State",
        "start(f(0))",
    );
    let mut backend =
        Backend::new(&compiled.kore, "LIVENESS-KRUN", BackendOptions::DEFAULT).unwrap();
    let error = backend
        .execute_kore(ExecuteRequest {
            max_depth: Some(10),
            ..ExecuteRequest::new(compiled.initial)
        })
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "could not initialize Z3: the SMT prelude (the definition's SMT axioms and any user prelude) is unsatisfiable"
    );
}

/// A search whose solver prelude is unsatisfiable answers with an error that keeps the
/// `SolverPrelude` cause, so a host can tell it from any other failure without reading its text.
#[cfg(feature = "z3-inference")]
#[test]
fn a_search_under_an_unsatisfiable_prelude_reports_the_prelude_cause() {
    use k_rust::backend::StopCause;
    use k_rust::kore::parser::parse_definition;

    let compiled = compile(
        r#"
module PRELUDE-SEARCH
  imports INT
  syntax State ::= start(Int) | probe(Int) | done()
  syntax Int ::= f(Int) [function, smtlib("f")]
  configuration <k> $PGM:State </k>
  rule <k> start(X) => probe(X) </k>
  rule <k> probe(X) => done() </k> requires X ==Int 0
endmodule
"#,
        "PRELUDE-SEARCH",
        "PRELUDE-SEARCH",
        "State",
        "start(f(0))",
    );
    let mut backend = Backend::from_definition_with_prelude(
        parse_definition(&compiled.kore).unwrap(),
        "PRELUDE-SEARCH",
        BackendOptions::DEFAULT,
        "(assert false)".to_owned(),
    )
    .unwrap();
    let error = backend
        .search_kore(SearchRequest {
            max_depth: Some(10),
            ..SearchRequest::new(compiled.initial)
        })
        .unwrap_err();
    assert!(
        matches!(error.stop_cause(), Some(StopCause::SolverPrelude(_))),
        "{error}"
    );
}

/// The result of `krun`'s run driver (`Backend::run_cli`) on the internalized initial
/// configuration, with `krun`'s defaults (strategy `any`), the depth bound `depth` and the
/// search `search` (`None` runs).
#[cfg(feature = "z3-inference")]
fn run_driver(
    compiled: &Compiled,
    main: &str,
    depth: u64,
    search: Option<k_rust::backend::execution::SearchRunOptions>,
) -> Result<k_rust::backend::execution::BackendRunOutput, Box<dyn std::error::Error>> {
    use k_rust::backend::execution::BackendRunOptions;
    use k_rust_backend::{rewrite::ExecutionMode, simplify::DEFAULT_MAX_SIMPLIFICATION_ITERATIONS};

    let mut backend = Backend::new(&compiled.kore, main, BackendOptions::DEFAULT).unwrap();
    let (initial, request_literals) = backend
        .internalize_executable(None, &compiled.initial)
        .unwrap();
    let function_symbols = backend
        .select_definition(None)
        .unwrap()
        .function_symbol_names();
    backend.run_cli(
        None,
        initial,
        BackendRunOptions {
            depth,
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

/// `krun`'s run driver on results above the size bound. `2 ^Int 2^24` is defined (its exponent is
/// not negative) but not computed, so a step whose result discards it by the short-circuit of
/// `false andBool` (`unused`) ends in the one result that does not hold it, with no definedness
/// condition over it. The branch of a decided `#if` (`branch`) is never evaluated, and its
/// definedness `\ceil(2 ^Int i(2^24))` is discharged by `INT-SYMBOLIC-KORE`'s ceil equation of
/// `^Int` (AM-12: defined at a nonnegative exponent, here `i(2^24)`, whose value is 2^24), so the
/// one result carries no condition (GAP AM-12 re-pin: before AM-12 the module stated no domain of
/// `^Int` and the obligation stayed open, one `\ceil`). A step whose result holds such a value (`used`), or whose rules
/// branch on a condition over a `<<Int` one the solver cannot decide (`shl`), halts the run at
/// that step with the unsupported-hook reason naming the bound.
#[cfg(feature = "z3-inference")]
#[test]
fn the_run_driver_neither_branches_nor_ends_on_a_result_above_the_size_bound() {
    for (program, value, ceils) in [
        (
            "unused",
            r#"inj{SortBool{}, SortKItem{}}(\dv{SortBool{}}("false"))"#,
            0,
        ),
        (
            "branch",
            r#"inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("7"))"#,
            0,
        ),
    ] {
        let compiled = compile(SIZE_BOUND, "BOUND", "BOUND", "Pgm", program);
        let output = run_driver(&compiled, "BOUND", 10, None).unwrap();
        assert_eq!(output.exit_code, 0, "{program}");
        let result = Printer::compact().print_pattern(&output.pattern.to_pattern());
        assert!(
            result.contains(value)
                && result.matches(r"\ceil").count() == ceils
                && !result.contains(r"\or"),
            "{program}: {result}"
        );
    }
    for (program, hook) in [("used", "INT.pow"), ("shl", "INT.shl")] {
        let compiled = compile(SIZE_BOUND, "BOUND", "BOUND", "Pgm", program);
        let error = run_driver(&compiled, "BOUND", 10, None)
            .map(|output| Printer::compact().print_pattern(&output.pattern.to_pattern()))
            .unwrap_err()
            .to_string();
        assert!(
            error.contains("halted at depth 1")
                && error.contains(&format!(
                    "unsupported hook '{hook}' on constructor-like arguments"
                ))
                && error.contains("needs more than 16777216 bits"),
            "{program}: {error}"
        );
    }
}

/// `krun`'s run driver searches the states of [`a_search_finds_the_renamings_of_one_state_once`]
/// with no bound on depth: the final state once, and each of the five counters once.
#[cfg(feature = "z3-inference")]
#[test]
fn the_run_driver_searches_the_renamings_of_one_state_once() {
    use k_rust::backend::execution::SearchRunOptions;
    use k_rust_backend::search::SearchType;

    let compiled = compile(RENAMINGS, "T", "T", "KItem", "go(.Map, .List, 4)");
    let counter = regex::Regex::new(r#"\("([0-9]+)"\)\), dotk\{\}\(\)"#).unwrap();
    let search = |search_type| {
        let output = run_driver(
            &compiled,
            "T",
            u64::MAX,
            Some(SearchRunOptions {
                search_type,
                pattern: None,
                bound: None,
            }),
        )
        .unwrap();
        let result = Printer::compact().print_pattern(&output.pattern.to_pattern());
        let mut counters = counter
            .captures_iter(&result)
            .map(|found| found[1].to_owned())
            .collect::<Vec<_>>();
        counters.sort();
        counters
    };
    assert_eq!(search(SearchType::Final), ["0"]);
    assert_eq!(search(SearchType::Star), ["0", "1", "2", "3", "4"]);
}

/// A rule `residual => done(?N)` with `ensures ?N >Int 0` has a result for every instance it
/// applies to, since some `?N` is positive: the instances it leaves without one (`not exists ?N.
/// ?N >Int 0`) are none, so neither strategy reports a leaf for them. The run ends in the one
/// stuck `done(?N)`, under `?N >Int 0` and with what the rule wrote in the stream buffer, which
/// is also the one result of `krun`'s run driver.
#[cfg(feature = "z3-inference")]
#[test]
fn an_ensures_some_value_satisfies_leaves_no_undefined_instances() {
    use k_rust::backend::ExecutionStrategy;

    let source = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/captured-output/test.k"),
    )
    .unwrap();
    let compiled = compile_bound(
        &source,
        "CAPTURED-OUTPUT",
        "CAPTURED-OUTPUT-SYNTAX",
        "Pgm",
        "residual",
        &[("STDIN", "\"\""), ("IO", "\"off\"")],
    );
    let stuck = regex::Regex::new(
        r#"Lbldone'[^(]*\(Ex-hVar'Ques'N-b0:SortInt\{\}\).*\\dv\{SortString\{\}\}\("residual"\).*Lbl'Unds-GT-'Int'Unds'\{\}\(Ex-hVar'Ques'N-b0:SortInt\{\}, \\dv\{SortInt\{\}\}\("0"\)\)"#,
    )
    .unwrap();
    for strategy in [ExecutionStrategy::All, ExecutionStrategy::Any] {
        let mut backend =
            Backend::new(&compiled.kore, "CAPTURED-OUTPUT", BackendOptions::DEFAULT).unwrap();
        let result = backend
            .execute_kore(ExecuteRequest {
                strategy,
                ..ExecuteRequest::new(compiled.initial.clone())
            })
            .unwrap();
        let leaves = result
            .leaves
            .iter()
            .map(|leaf| (leaf.depth, leaf.reason))
            .collect::<Vec<_>>();
        assert_eq!(leaves, [(2, HaltReasonOutput::Stuck)], "{strategy:?}");
        let [state] = text(&result).try_into().unwrap();
        assert!(stuck.is_match(&state), "{strategy:?}: {state}");
    }
    let output = run_driver(&compiled, "CAPTURED-OUTPUT", u64::MAX, None).unwrap();
    let result = Printer::compact().print_pattern(&output.pattern.to_pattern());
    assert!(
        stuck.is_match(&result) && !result.contains(r"\or"),
        "{result}"
    );
}

/// A definition with a `multiplicity="*"` cell `<r>` of collection type `COLLECTION`, and pairs
/// of commands that read one instance written as a cell (`get`, `anyP`) and as an alias of that
/// cell (`getA`, `anyPA`), or that read or remove one instance written as a cell (`rd`, `drop`)
/// and as a left-side variable of the cell sort in `<rs>` (`rdV`, `dropV`), or that look for a
/// given instance held by a variable as itself (`has`) and as the variable of an alias
/// (`hasA`). `mk` adds an instance written as a cell, `put` one held by a variable.
const ALIASED_INSTANCES: &str = r#"
module TEST-SYNTAX
  imports INT-SYNTAX
  syntax Cmd ::= mk(Int, Int) | put(Int, Int) | get(Int) | getA(Int) | getK(Int) | anyP() | anyPA()
               | rd() | rdV() | drop() | dropV() | has(Int, Int) | hasA(Int, Int)
  syntax Pgm ::= Cmd | Cmd ";" Pgm
endmodule

module TEST
  imports TEST-SYNTAX
  imports INT
  imports LIST
  configuration <T> <k> $PGM:Pgm </k> <rs> <r multiplicity="*" type="COLLECTION"> <rid> 0 </rid> <v> 0 </v> </r> </rs> <out> .List </out> </T>

  rule <k> C:Cmd ; P:Pgm => C ~> P ... </k>
  rule <k> mk(I, V) => .K ... </k> <rs> (.Bag => <r> <rid> I </rid> <v> V </v> </r>) ... </rs>
  syntax KItem ::= putR(RCell)
  rule <k> put(I, V) => putR(<r> <rid> I </rid> <v> V </v> </r>) ... </k>
  rule <k> putR(R) => .K ... </k> <rs> (.Bag => R) ... </rs>

  rule <k> get(I) => .K ... </k> <r> <rid> I </rid> <v> V </v> </r> <out> ... .List => ListItem(V) </out>
  rule <k> getA(I) => .K ... </k> (<r> <rid> I </rid> <v> V </v> </r> #as _R) <out> ... .List => ListItem(V) </out>
  rule <k> getK(I) => .K ... </k> (<r> (<rid> I </rid> #as _K) <v> V </v> </r> #as _R) <out> ... .List => ListItem(V) </out>
  rule <k> anyP() => .K ... </k> <r> <rid> I </rid> ... </r> <out> ... .List => ListItem(I) </out>
  rule <k> anyPA() => .K ... </k> (<r> <rid> I </rid> ... </r> #as _R) <out> ... .List => ListItem(I) </out>

  syntax Int ::= ridOf(RCell) [function] | vOf(RCell) [function]
  rule ridOf(<r> <rid> I </rid> ... </r>) => I
  rule vOf(<r> <v> V </v> ... </r>) => V
  rule <k> rd() => .K ... </k> <rs> <r> <rid> I </rid> <v> V </v> </r> ... </rs> <out> ... .List => ListItem(I) ListItem(V) </out>
  rule <k> rdV() => .K ... </k> <rs> R:RCell ... </rs> <out> ... .List => ListItem(ridOf(R)) ListItem(vOf(R)) </out>
  rule <k> drop() => .K ... </k> <rs> (<r> <rid> _ </rid> <v> _ </v> </r> => .Bag) ... </rs>
  rule <k> dropV() => .K ... </k> <rs> (_R:RCell => .Bag) ... </rs>

  syntax KItem ::= hasR(RCell) | hasAR(RCell)
  rule <k> has(I, V) => hasR(<r> <rid> I </rid> <v> V </v> </r>) ... </k>
  rule <k> hasA(I, V) => hasAR(<r> <rid> I </rid> <v> V </v> </r>) ... </k>
  rule <k> hasR(R) => .K ... </k> <rs> R ... </rs> <out> ... .List => ListItem(ridOf(R)) </out>
  rule <k> hasAR(R) => .K ... </k> (<r> <rid> I </rid> ... </r> #as R) <out> ... .List => ListItem(I) </out>
endmodule
"#;

/// [`ALIASED_INSTANCES`] with `collection` as its instances' `type`, loaded and compiled.
fn compile_aliased_instances(collection: &str) -> (LoadedDefinition, CompiledKoreArtifacts) {
    let source = ALIASED_INSTANCES.replace("COLLECTION", collection);
    let mut resolver = |_: &str, required: &str| {
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = load_with_options(
        ResolvedSource::new("test.k", &source),
        "TEST",
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            ..CompilationBackend::Rust.load_options()
        },
    )
    .unwrap();
    let artifacts = compile_loaded_definition(&loaded, CompileOptions::default()).unwrap();
    (loaded, artifacts)
}

/// What a program ends in on [`ALIASED_INSTANCES`] for `collection`: the leaves (or the error)
/// of its run and the final states of its search, each with the aliased and variable commands
/// renamed to their written-cell partners.
fn aliased_instance_outcomes(collection: &str, programs: &[&str]) -> Vec<(String, Vec<String>)> {
    let (loaded, artifacts) = compile_aliased_instances(collection);
    let frontend = loaded.into_definition();
    let grammar = ProgramGrammar::new(&frontend).unwrap();
    let rename = |text: String| {
        text.replace("LblgetA'", "Lblget'")
            .replace("LblgetK'", "Lblget'")
            .replace("LblanyPA'", "LblanyP'")
            .replace("LblrdV'", "Lblrd'")
            .replace("LbldropV'", "Lbldrop'")
            .replace("LblhasA'", "Lblhas'")
            .replace("LblhasAR'", "LblhasR'")
    };
    let print = |pattern: &Pattern| rename(Printer::compact().print_pattern(pattern));
    programs
        .iter()
        .map(|program| {
            let mut assembler = ConfigurationAssembler::new(
                &grammar,
                "TEST",
                "TEST-SYNTAX",
                &artifacts.configuration_variables,
            );
            assembler.program(&Sort::new("Pgm"), program).unwrap();
            let initial = assembler.finish().unwrap().pattern;
            let mut backend =
                Backend::new(&artifacts.definition_kore, "TEST", BackendOptions::DEFAULT).unwrap();
            let run = match backend.execute_kore(ExecuteRequest::new(initial.clone())) {
                Ok(result) => result
                    .leaves
                    .iter()
                    .map(|leaf| format!("{:?} {}", leaf.reason, print(&leaf.state)))
                    .collect::<Vec<_>>()
                    .join("\n"),
                Err(error) => format!("error: {error:?}"),
            };
            let target = parse_pattern("VarResult:SortGeneratedTopCell{}").unwrap();
            let mut finals = match backend.search_pattern_kore(SearchPatternRequest {
                search_type: SearchTypeArg::Final,
                ..SearchPatternRequest::new(initial, target)
            }) {
                Ok(response) => response
                    .matches
                    .iter()
                    .map(|found| print(&found.state.state))
                    .collect(),
                Err(error) => vec![format!("error: {error:?}")],
            };
            finals.sort();
            (rename(run), finals)
        })
        .collect()
}

/// `P #as V` matches what `P` matches and binds `V` to it, so a rule that reads an instance of
/// a `multiplicity="*"` cell through an alias applies exactly where the rule that writes the
/// instance alone applies, and ends in the same configuration: on no instance (stuck), on one,
/// and on several (each instance once in a search), for a key that is written or a variable.
#[test]
fn an_alias_of_a_collection_cell_instance_matches_what_the_instance_matches() {
    let three = "mk(1,10) ; mk(2,20) ; mk(3,30) ; ";
    let pairs = [
        ("get(1)", "getA(1)"),
        ("anyP()", "anyPA()"),
        ("mk(1,10) ; get(1)", "mk(1,10) ; getA(1)"),
        ("mk(1,10) ; get(2)", "mk(1,10) ; getA(2)"),
        ("mk(1,10) ; anyP()", "mk(1,10) ; anyPA()"),
        (
            &format!("{three}get(2) ; get(3) ; get(2)"),
            &format!("{three}getA(2) ; getA(3) ; getA(2)"),
        ),
        (
            &format!("{three}get(3) ; get(3)"),
            &format!("{three}getA(3) ; getA(3)"),
        ),
        (&format!("{three}get(4)"), &format!("{three}getA(4)")),
        ("mk(1,10) ; has(1,10)", "mk(1,10) ; hasA(1,10)"),
        (&format!("{three}has(2,20)"), &format!("{three}hasA(2,20)")),
        (&format!("{three}has(2,30)"), &format!("{three}hasA(2,30)")),
        (&format!("{three}anyP()"), &format!("{three}anyPA()")),
    ];
    let programs = pairs
        .iter()
        .flat_map(|(cell, alias)| [*cell, *alias])
        .collect::<Vec<_>>();
    for collection in ["Map", "Set", "List"] {
        let outcomes = aliased_instance_outcomes(collection, &programs);
        for ((cell, alias), outcome) in pairs.iter().zip(outcomes.chunks(2)) {
            assert_eq!(outcome[0], outcome[1], "{collection}: {cell} / {alias}");
        }
        // Not vacuous: two reads of the instance added last complete, and a search finds an
        // instance (each of the three in a Map or a Set, the first in a List).
        let (run, _) = &outcomes[12];
        assert!(
            run.contains("Lbl'-LT-'k'-GT-'{}(dotk{}())") && !run.contains("error"),
            "{collection}: {run}"
        );
        let (_, finals) = &outcomes[outcomes.len() - 1];
        assert!(
            !finals.is_empty() && finals.iter().all(|state| !state.contains("error")),
            "{collection}: {finals:?}"
        );
        let instances = if collection == "List" { 1 } else { 3 };
        assert_eq!(finals.len(), instances, "{collection}: {finals:?}");
        // A right-side variable of the cell sort in its collection is the item holding its
        // value, as the cell written there is: the instance `put` adds is read as `mk`'s is.
        let added = aliased_instance_outcomes(
            collection,
            &[
                "mk(1,10) ; mk(2,20) ; get(2)",
                "put(1,10) ; put(2,20) ; get(2)",
            ],
        );
        assert_eq!(added[0], added[1], "{collection}");
        assert!(
            added[0].0.contains("Lbl'-LT-'k'-GT-'{}(dotk{}())"),
            "{collection}: {}",
            added[0].0
        );
    }
}

/// An alias inside an instance's pattern, `(<rid> I </rid> #as _K)` in `getK`'s aliased
/// instance, denotes the key cell its pattern matches, so `getK` applies exactly where `get`
/// applies and ends in the same configuration: on no instance (stuck), on one, and on three
/// (each read completes, and a search finds the one final state). In a Map that key cell is the
/// key of the instance's item, which the match seeks as the pattern it aliases.
#[test]
fn an_alias_inside_a_collection_cell_instance_matches_what_its_pattern_matches() {
    let three = "mk(1,10) ; mk(2,20) ; mk(3,30) ; ";
    let pairs = [
        ("get(1)", "getK(1)"),
        ("mk(1,10) ; get(1)", "mk(1,10) ; getK(1)"),
        ("mk(1,10) ; get(2)", "mk(1,10) ; getK(2)"),
        (
            &format!("{three}get(2) ; get(3) ; get(2)"),
            &format!("{three}getK(2) ; getK(3) ; getK(2)"),
        ),
        (&format!("{three}get(1)"), &format!("{three}getK(1)")),
        (&format!("{three}get(4)"), &format!("{three}getK(4)")),
        (
            &format!("{three}get(3) ; get(3)"),
            &format!("{three}getK(3) ; getK(3)"),
        ),
    ];
    let programs = pairs
        .iter()
        .flat_map(|(cell, alias)| [*cell, *alias])
        .collect::<Vec<_>>();
    for collection in ["Map", "Set", "List"] {
        let outcomes = aliased_instance_outcomes(collection, &programs);
        for ((cell, alias), outcome) in pairs.iter().zip(outcomes.chunks(2)) {
            assert_eq!(outcome[0], outcome[1], "{collection}: {cell} / {alias}");
        }
        // Not vacuous: among three instances the reads complete (in a List, where `get` reads the
        // instance at the front, the one `mk` added last), `<out>` holds a value read, and the
        // search ends in that one state.
        let index = if collection == "List" { 13 } else { 7 };
        let (run, finals) = &outcomes[index];
        assert!(
            run.contains("Lbl'-LT-'k'-GT-'{}(dotk{}())") && !run.contains("error"),
            "{collection}: {run}"
        );
        let read = r#"LblListItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("30")))"#;
        assert!(run.contains(read), "{collection}: {run}");
        assert_eq!(finals.len(), 1, "{collection}: {finals:?}");
        assert!(
            outcomes.iter().all(|(run, _)| !run.contains(r"\and{")),
            "{collection}: an alias left in a configuration"
        );
    }
}

/// A variable of a cell's sort stands for one instance of the cell, so a rule that reads or
/// removes an instance through a left-side variable `R:RCell` in `<rs>` applies exactly where
/// the rule that writes the instance's cells applies, and ends in the same configuration: on no
/// instance (stuck), on one, and on three (in a search, every instance a written cell matches:
/// any of them in a Map or a Set, the first in a List).
#[test]
fn a_left_side_variable_of_a_collection_cell_sort_matches_one_instance() {
    let three = "mk(1,10) ; mk(2,20) ; mk(3,30) ; ";
    let pairs = [
        ("rd()", "rdV()"),
        ("drop()", "dropV()"),
        ("mk(1,10) ; rd()", "mk(1,10) ; rdV()"),
        ("mk(1,10) ; drop()", "mk(1,10) ; dropV()"),
        (&format!("{three}rd()"), &format!("{three}rdV()")),
        (&format!("{three}drop()"), &format!("{three}dropV()")),
        (
            &format!("{three}drop() ; drop() ; rd()"),
            &format!("{three}dropV() ; dropV() ; rdV()"),
        ),
    ];
    let programs = pairs
        .iter()
        .flat_map(|(cell, variable)| [*cell, *variable])
        .collect::<Vec<_>>();
    let done = "Lbl'-LT-'k'-GT-'{}(dotk{}())";
    for collection in ["Map", "Set", "List"] {
        let outcomes = aliased_instance_outcomes(collection, &programs);
        for ((cell, variable), outcome) in pairs.iter().zip(outcomes.chunks(2)) {
            assert_eq!(outcome[0], outcome[1], "{collection}: {cell} / {variable}");
        }
        // Not vacuous: with no instance both are stuck, with one or three both complete, and a
        // search over three instances finds one final state per instance the rule can take.
        for (index, (run, finals)) in outcomes.iter().enumerate() {
            assert!(
                !run.contains("error") && finals.iter().all(|state| !state.contains("error")),
                "{collection}: {}: {run} {finals:?}",
                programs[index]
            );
            assert_eq!(
                run.contains(done),
                index >= 4,
                "{collection}: {}: {run}",
                programs[index]
            );
        }
        let instances = if collection == "List" { 1 } else { 3 };
        for index in [8, 10, 12] {
            assert_eq!(
                outcomes[index].1.len(),
                instances,
                "{collection}: {}: {:?}",
                programs[index],
                outcomes[index].1
            );
        }
    }
}

/// A search pattern is matched against states, so a variable of a `multiplicity="*"` cell's sort
/// written in its collection (`<rs> R:RCell ... </rs>`) stands there for one instance as on a
/// rule's left side: the pattern of one item, keyed in a `Map` by a minted variable. The pattern
/// then matches where the pattern that writes the instance's cells matches, in a `Map`, a `Set`
/// and a `List`, on one instance and on three, with `R` bound to the instance whose cells the
/// written pattern binds.
#[test]
fn a_search_pattern_variable_of_a_collection_cell_sort_matches_one_instance() {
    let written = "<r> <rid> I </rid> <v> V </v> </r>";
    let pairs = [
        (
            "<rs> R:RCell ... </rs>",
            format!("<rs> {written} ... </rs>"),
        ),
        ("<rs> R:RCell </rs>", format!("<rs> {written} </rs>")),
    ];
    let print = |value: &Pattern| Printer::compact().print_pattern(value);
    for collection in ["Map", "Set", "List"] {
        let source = ALIASED_INSTANCES.replace("COLLECTION", collection);
        for (instances, program) in [(1, "mk(1,10)"), (3, "mk(1,10) ; mk(2,20) ; mk(3,30)")] {
            let compiled = compile(&source, "TEST", "TEST-SYNTAX", "Pgm", program);
            // Each match's state and bindings by variable, and whether the search is complete.
            let search = |contents: &str| {
                let target = compiled.target("TEST", contents);
                let printed = Printer::compact().print_pattern(&target);
                assert!(!printed.contains("RCellMapKey"), "{contents}: {printed}");
                let mut backend =
                    Backend::new(&compiled.kore, "TEST", BackendOptions::DEFAULT).unwrap();
                let response = backend
                    .search_pattern_kore(SearchPatternRequest {
                        search_type: SearchTypeArg::Final,
                        ..SearchPatternRequest::new(compiled.initial.clone(), target)
                    })
                    .unwrap();
                let matches = response
                    .matches
                    .iter()
                    .map(|found| {
                        let bindings = found
                            .bindings
                            .iter()
                            .map(|binding| (print(&binding.variable), print(&binding.value)))
                            .collect::<std::collections::BTreeMap<_, _>>();
                        (print(&found.state.state), bindings)
                    })
                    .collect::<Vec<_>>();
                (matches, response.incomplete.is_empty())
            };
            for (variable, cells) in &pairs {
                let context = format!("{collection}, {instances}: {variable}");
                let (by_variable, variable_complete) = search(variable);
                let (by_cells, cells_complete) = search(cells);
                assert_eq!(variable_complete, cells_complete, "{context}");
                assert_eq!(by_variable.len(), by_cells.len(), "{context}");
                for ((state, bindings), (cells_state, cells_bindings)) in
                    by_variable.iter().zip(&by_cells)
                {
                    assert_eq!(state, cells_state, "{context}");
                    let [rid, v] = ["VarI:SortInt{}", "VarV:SortInt{}"]
                        .map(|name| cells_bindings[name].as_str());
                    let instance = format!(
                        "Lbl'-LT-'r'-GT-'{{}}(Lbl'-LT-'rid'-GT-'{{}}({rid}), Lbl'-LT-'v'-GT-'{{}}({v}))"
                    );
                    assert_eq!(bindings["VarR:SortRCell{}"], instance, "{context}");
                }
                // Not vacuous: one instance is matched by both patterns; among three the open
                // pattern matches the front instance of a `List` and each instance of a `Map` or
                // a `Set`, and the closed one nothing.
                let count = match (instances, variable.contains("..."), collection) {
                    (1, _, _) => 1,
                    (3, false, _) => 0,
                    (3, true, "List") => 1,
                    _ => 3,
                };
                assert!(variable_complete, "{context}");
                assert_eq!(by_variable.len(), count, "{context}");
            }
        }
    }
}

/// A search pattern that matches one state in several ways denotes the disjunction of those
/// ways: an instance of the state is an instance of the pattern under any one of the
/// substitutions. With a cell-map or cell-set pattern whose instance cells nothing fixes, each
/// way is a solution of its own, of the one final state: one per instance for one written
/// instance, one per ordered pair of distinct instances for two, and none where no instance
/// fits (a closed pattern of one instance among three, a value no instance holds).
#[test]
fn a_search_pattern_that_matches_a_state_in_several_ways_reports_each_way() {
    let one = "<r> <rid> I </rid> <v> V </v> </r>";
    let two = "<r> <rid> J </rid> <v> W </v> </r>";
    let print = |value: &Pattern| Printer::compact().print_pattern(value);
    let int = |value: u32| format!("\\dv{{SortInt{{}}}}(\"{value}\")");
    for collection in ["Map", "Set"] {
        let source = ALIASED_INSTANCES.replace("COLLECTION", collection);
        for (instances, program) in [(1, "mk(1,10)"), (3, "mk(1,10) ; mk(2,20) ; mk(3,30)")] {
            let compiled = compile(&source, "TEST", "TEST-SYNTAX", "Pgm", program);
            // Each solution's bindings of `names`, in order, and the final states matched.
            let search = |contents: &str, names: &[&str], max_results: Option<usize>| {
                let target = compiled.target("TEST", contents);
                let mut backend =
                    Backend::new(&compiled.kore, "TEST", BackendOptions::DEFAULT).unwrap();
                let response = backend
                    .search_pattern_kore(SearchPatternRequest {
                        search_type: SearchTypeArg::Final,
                        max_results,
                        ..SearchPatternRequest::new(compiled.initial.clone(), target)
                    })
                    .unwrap();
                assert!(
                    response.incomplete.is_empty(),
                    "{collection}, {instances}: {contents}: {:?}",
                    response.incomplete
                );
                let mut solutions = response
                    .matches
                    .iter()
                    .map(|found| {
                        let bindings = found
                            .bindings
                            .iter()
                            .map(|binding| (print(&binding.variable), print(&binding.value)))
                            .collect::<std::collections::BTreeMap<_, _>>();
                        names
                            .iter()
                            .map(|name| bindings[&format!("Var{name}:SortInt{{}}")].clone())
                            .collect::<Vec<_>>()
                    })
                    .collect::<Vec<_>>();
                solutions.sort();
                let states = response
                    .matches
                    .iter()
                    .map(|found| print(&found.state.state))
                    .collect::<std::collections::BTreeSet<_>>();
                (solutions, states)
            };
            let context = format!("{collection}, {instances}");
            let ids = if instances == 1 {
                vec![1]
            } else {
                vec![1, 2, 3]
            };
            // Every instance, as its `I` and `V`.
            let each = ids
                .iter()
                .map(|&id| vec![int(id), int(10 * id)])
                .collect::<Vec<_>>();
            let (open, states) = search(&format!("<rs> {one} ... </rs>"), &["I", "V"], None);
            assert_eq!(open, each, "{context}: open");
            assert_eq!(states.len(), 1, "{context}: {states:?}");
            let (closed, _) = search(&format!("<rs> {one} </rs>"), &["I", "V"], None);
            let expected_closed = if instances == 1 {
                each.clone()
            } else {
                Vec::new()
            };
            assert_eq!(closed, expected_closed, "{context}: closed");
            let (valued, _) = search(
                "<rs> <r> <rid> I </rid> <v> 20 </v> </r> ... </rs>",
                &["I"],
                None,
            );
            let expected_valued = if instances == 1 {
                Vec::new()
            } else {
                vec![vec![int(2)]]
            };
            assert_eq!(valued, expected_valued, "{context}: valued");
            let (pairs, states) = search(&format!("<rs> {one} {two} ... </rs>"), &["I", "J"], None);
            let expected_pairs = ids
                .iter()
                .flat_map(|&left| {
                    ids.iter()
                        .filter(move |&&right| right != left)
                        .map(move |&right| vec![int(left), int(right)])
                })
                .collect::<Vec<_>>();
            assert_eq!(pairs, expected_pairs, "{context}: pairs");
            assert_eq!(
                states.len(),
                usize::from(instances == 3),
                "{context}: {states:?}"
            );
            // A result bound counts solutions, so it selects that many of the ways.
            let (bounded, _) = search(&format!("<rs> {one} ... </rs>"), &["I", "V"], Some(2));
            assert_eq!(bounded.len(), each.len().min(2), "{context}: bounded");
            assert!(
                bounded.iter().all(|way| each.contains(way)),
                "{context}: {bounded:?}"
            );
        }
    }
}

/// A rule that reads an instance through `P #as V` and leaves it in place has `V` on its right
/// side, and in a cell map that item is keyed by its instance's key. `V` is the instance `P`
/// matched, whose key is `P`'s key cell as matched, so the compiled right side holds that key
/// and applies no key function to `V`, which would be evaluated at every application of the
/// rule; an alias inside that key cell (`getK`'s `_K`) stands there for the key cell it matched.
/// A right-side variable that no left-side alias binds (`putR`'s) still needs the key function.
/// That the aliased rules' results are unchanged is
/// `an_alias_of_a_collection_cell_instance_matches_what_the_instance_matches`.
#[test]
fn a_right_side_alias_of_a_map_cell_instance_is_keyed_by_the_key_its_pattern_matched() {
    let (_, artifacts) = compile_aliased_instances("Map");
    let kore = &artifacts.definition_kore;
    // The right side of the one rewrite rule whose left side applies `symbol`.
    let rewrite_of = |symbol: &str| {
        let applied = format!("Lbl{symbol}'LPar");
        let rules = kore
            .split("\n  axiom")
            .filter(|axiom| axiom.contains("\\rewrites{"))
            .map(|axiom| {
                axiom
                    .split_once(",\n      \\and{SortGeneratedTopCell{}}(")
                    .expect("a rewrite rule's right side")
            })
            .filter(|(left, _)| left.contains(&applied))
            .collect::<Vec<_>>();
        assert_eq!(rules.len(), 1, "one rewrite rule for {symbol}");
        rules[0].1.to_owned()
    };
    for symbol in ["getA", "getK", "anyPA", "hasAR"] {
        let right = rewrite_of(symbol);
        assert!(right.contains("LblRCellMapItem{}("), "{symbol}: {right}");
        assert!(!right.contains("LblRCellMapKey{}("), "{symbol}: {right}");
    }
    let right = rewrite_of("getK");
    assert!(
        right.contains("LblRCellMapItem{}(Var'Unds'K:SortRidCell{}, Var'Unds'R:SortRCell{})"),
        "getK: {right}"
    );
    let right = rewrite_of("putR");
    assert!(right.contains("LblRCellMapKey{}("), "putR: {right}");
}

/// The instances of a `type="List"` cell collection keep their order, and a rule states the
/// position of an instance it writes among the items written side by side in one cell body and
/// the rest of the list that the cell's `...` stands for, placed where that `...` is written
/// (`docs/compatibility.md#cells-written-inside-another-cell`). After three `mk` commands, each
/// adding an instance at the front, the list is `3 2 1`:
/// - `get(I)` writes one instance without its parent, which completion builds with the rest after
///   the instance, so it reads the front instance: `get(3)` rewrites, `get(2)` and `get(1)` are
///   stuck;
/// - `last()` writes `<rs> ... <r> .. </r> </rs>` and `dropLast()` writes
///   `<rs> ... (<r> .. </r> => .Bag) </rs>`: the leading `...` is the part of the list before the
///   instance, so they read and remove the back instance, and `mkLast` adds at the back.
///
/// Each program is run, and searched for its final states, which are the run's one leaf. The
/// reference execution differential case `list-cell-positions`
/// (`scripts/reference-differential.toml`) runs the same programs on this fixture; the pinned
/// reference acts at the front for the leading `...`, a recorded divergence.
#[test]
fn a_list_cell_frame_stands_for_the_rest_of_the_list_where_it_is_written() {
    const SOURCE: &str = include_str!("../fixtures/reference/execution/list-cell-positions/test.k");
    const MAIN: &str = "LIST-CELL-POSITIONS";
    let run = |program: &str| {
        let compiled = compile(SOURCE, MAIN, "LIST-CELL-POSITIONS-SYNTAX", "Pgm", program);
        let result = execute(&compiled, MAIN, None);
        let states = text(&result);
        assert_eq!(states.len(), 1, "{program}: {states:?}");
        let mut backend = Backend::new(&compiled.kore, MAIN, BackendOptions::DEFAULT).unwrap();
        let target = parse_pattern("VarResult:SortGeneratedTopCell{}").unwrap();
        let finals = backend
            .search_pattern_kore(SearchPatternRequest {
                search_type: SearchTypeArg::Final,
                ..SearchPatternRequest::new(compiled.initial.clone(), target)
            })
            .unwrap()
            .matches
            .iter()
            .map(|found| Printer::compact().print_pattern(&found.state.state.clone()))
            .collect::<Vec<_>>();
        assert_eq!(finals, states, "{program}: search-final");
        (
            (result.leaves[0].reason, result.leaves[0].depth),
            states.into_iter().next().unwrap(),
        )
    };
    let three = "mk(1,10) ; mk(2,20) ; mk(3,30) ; ";
    let empty_k = "Lbl'-LT-'k'-GT-'{}(dotk{}())";
    let int = |value: u32| format!("\\dv{{SortInt{{}}}}(\"{value}\")");
    let item = |value: u32| {
        format!(
            "LblListItem{{}}(inj{{SortInt{{}}, SortKItem{{}}}}({}))",
            int(value)
        )
    };
    let rid = |value: u32| format!("Lbl'-LT-'rid'-GT-'{{}}({})", int(value));
    // The `<out>` cell holds exactly `values`, in order.
    let out = |state: &str, values: &[u32]| {
        let start = state.find("Lbl'-LT-'out'-GT-'").unwrap();
        let cell = &state[start..];
        let positions = values
            .iter()
            .map(|value| cell.find(&item(*value)))
            .collect::<Option<Vec<_>>>();
        positions.is_some_and(|positions| positions.is_sorted())
            && cell.matches("LblListItem{}").count() == values.len()
    };
    // The instances in the `<rs>` cell, front first.
    let ids = |state: &str| {
        let start = state.find("Lbl'-LT-'rs'-GT-'").unwrap();
        let end = state.find("Lbl'-LT-'out'-GT-'").unwrap();
        let mut positions = (0..10)
            .filter_map(|value| state[start..end].find(&rid(value)).map(|at| (at, value)))
            .collect::<Vec<_>>();
        positions.sort();
        positions
            .into_iter()
            .map(|(_, value)| value)
            .collect::<Vec<_>>()
    };

    // Three sequencing steps and three mk steps, then the read.
    let (leaf, front) = run(&format!("{three}get(3)"));
    assert_eq!(leaf, (HaltReasonOutput::Stuck, 7), "{front}");
    assert!(front.contains(empty_k) && out(&front, &[30]), "{front}");
    assert_eq!(ids(&front), [3, 2, 1], "{front}");

    for key in [2, 1] {
        let (leaf, state) = run(&format!("{three}get({key})"));
        assert_eq!(leaf, (HaltReasonOutput::Stuck, 6), "get({key}): {state}");
        assert!(
            !state.contains(empty_k) && state.contains("Lblget'") && out(&state, &[]),
            "get({key}): {state}"
        );
    }

    let (leaf, last) = run(&format!("{three}last()"));
    assert_eq!(leaf, (HaltReasonOutput::Stuck, 7), "{last}");
    assert!(last.contains(empty_k) && out(&last, &[1]), "{last}");
    assert_eq!(ids(&last), [3, 2, 1], "{last}");

    let (leaf, dropped) = run(&format!("{three}dropLast() ; dropLast()"));
    assert_eq!(leaf, (HaltReasonOutput::Stuck, 9), "{dropped}");
    assert!(
        dropped.contains(empty_k) && out(&dropped, &[1, 2]),
        "{dropped}"
    );
    assert_eq!(ids(&dropped), [3], "{dropped}");

    // `mkLast(2,20)` puts `2` behind `1`, so `get(2)`, which reads the front, is stuck on it.
    let (leaf, added) = run("mk(1,10) ; mkLast(2,20) ; get(2)");
    assert_eq!(leaf, (HaltReasonOutput::Stuck, 4), "{added}");
    assert!(
        !added.contains(empty_k) && added.contains("Lblget'") && out(&added, &[]),
        "{added}"
    );
    assert_eq!(ids(&added), [1, 2], "{added}");
    let (leaf, added) = run("mk(1,10) ; mkLast(2,20) ; last()");
    assert_eq!(leaf, (HaltReasonOutput::Stuck, 5), "{added}");
    assert!(added.contains(empty_k) && out(&added, &[2]), "{added}");
}

/// A cell written with `...` on both sides of items of its `type="List"` collection would match
/// them anywhere in the list, between two parts of it the rule does not divide; the rule is
/// rejected with a located error naming the cell, while the same items with the `...` on one side,
/// and `...` on both sides of a cell holding no item of the list, compile.
#[test]
fn a_list_cell_frame_written_on_both_sides_of_its_items_is_rejected() {
    const SOURCE: &str = include_str!("../fixtures/reference/execution/list-cell-positions/test.k");
    // The rule, added to the main module (the source's last).
    let with_rule = |rule: &str| {
        let end = SOURCE.rfind("endmodule").unwrap();
        format!("{}  {rule}\n{}", &SOURCE[..end], &SOURCE[end..])
    };
    let compile_rule = |rule: &str| {
        let mut resolver = |_: &str, required: &str| {
            embedded(required).ok_or_else(|| format!("unexpected require {required}"))
        };
        let source = with_rule(rule);
        let loaded = load_with_options(
            ResolvedSource::new("test.k", &source),
            "LIST-CELL-POSITIONS",
            &mut resolver,
            &LoadOptions {
                implicit_sources: vec![embedded("prelude.md").unwrap()],
                ..CompilationBackend::Rust.load_options()
            },
        )
        .unwrap();
        compile_loaded_definition(&loaded, CompileOptions::default()).map(|_| ())
    };
    let rule_line =
        u32::try_from(SOURCE[..SOURCE.rfind("endmodule").unwrap()].lines().count()).unwrap() + 1;
    for rule in [
        "rule <k> last() => .K ... </k> <rs> ... <r> <rid> I </rid> ... </r> ... </rs>",
        "rule <k> mkLast(I, V) => .K ... </k> <rs> ... (.Bag => <r> <rid> I </rid> <v> V </v> </r>) ... </rs>",
    ] {
        let error = compile_rule(rule).expect_err(rule);
        let [diagnostic] = error.diagnostics.as_slice() else {
            panic!("{rule}: {error}");
        };
        assert_eq!(
            diagnostic.code,
            k_rust::diagnostic::DiagnosticCode::InvalidCellConcretization,
            "{rule}"
        );
        assert_eq!(diagnostic.source.as_deref(), Some("test.k"), "{rule}");
        assert_eq!(
            diagnostic.location.map(|location| location.start_line),
            Some(rule_line),
            "{rule}"
        );
        assert!(
            diagnostic
                .message
                .contains("<rs> is written with ... on both sides")
                && diagnostic.message.contains("<r> cells")
                && diagnostic.message.contains("one of its ends"),
            "{rule}: {}",
            diagnostic.message
        );
    }
    for rule in [
        "rule <k> last() => .K ... </k> <rs> <r> <rid> I </rid> ... </r> ... </rs>",
        "rule <T> ... <k> last() => .K ... </k> ... </T>",
    ] {
        compile_rule(rule).unwrap_or_else(|error| panic!("{rule}: {error}"));
    }
}

/// A definition whose rules write a variable beside the instances of a `type="List"` cell
/// collection: `mk` adds an instance at the front, and every other command writes `B` where the
/// part of the list it stands for is.
const LIST_CELL_VARIABLES: &str = r#"
module LIST-CELL-VARIABLES-SYNTAX
  imports INT-SYNTAX
  syntax Cmd ::= mk(Int) | last() | first() | lastUntyped() | dropLast() | mkLast(Int) | ends()
               | rotate() | probe()
  syntax Pgm ::= Cmd | Cmd ";" Pgm
endmodule

module LIST-CELL-VARIABLES
  imports LIST-CELL-VARIABLES-SYNTAX
  imports INT
  imports LIST
  configuration
    <T>
      <k> $PGM:Pgm </k>
      <rs> <r multiplicity="*" type="List"> <rid> 0 </rid> </r> </rs>
      <out> .List </out>
    </T>

  rule <k> C:Cmd ; P:Pgm => C ~> P ... </k>
  rule <k> mk(I) => .K ... </k> <rs> (.Bag => <r> <rid> I </rid> </r>) ... </rs>
  rule <k> last() => .K ... </k> <rs> B:Bag <r> <rid> I </rid> </r> </rs> <out> ... .List => ListItem(I) </out>
  rule <k> first() => .K ... </k> <rs> <r> <rid> I </rid> </r> B:Bag </rs> <out> ... .List => ListItem(I) </out>
  rule <k> lastUntyped() => .K ... </k> <rs> B <r> <rid> I </rid> </r> </rs> <out> ... .List => ListItem(I) </out>
  rule <k> dropLast() => .K ... </k> <rs> B:Bag (<r> <rid> I </rid> </r> => .Bag) </rs> <out> ... .List => ListItem(I) </out>
  rule <k> mkLast(I) => .K ... </k> <rs> B:Bag (.Bag => <r> <rid> I </rid> </r>) </rs>
  rule <k> ends() => .K ... </k> <rs> <r> <rid> I </rid> </r> B:Bag <r> <rid> J </rid> </r> </rs> <out> ... .List => ListItem(I) ListItem(J) </out>
  rule <k> rotate() => .K ... </k> <rs> (<r> <rid> I </rid> </r> B:Bag => B:Bag <r> <rid> I </rid> </r>) </rs>
endmodule
"#;

/// A variable written in a cell body beside instances of a `type="List"` collection (of `Bag`,
/// or of no sort) stands for the part of the list between the items written before it and those
/// written after it (`docs/compatibility.md#cells-written-inside-another-cell`). After three `mk`
/// commands the list is `3 2 1`: `last`, `lastUntyped` and `dropLast` write the variable before
/// the instance, so they read and remove the back; `first` writes it after, and reads the front;
/// `mkLast` adds at the back; `ends` writes it between two instances, which are the front and
/// the back; `rotate` moves the front instance behind the rest. Each program is run, and searched
/// for its final states, which are the run's one leaf.
#[test]
fn a_list_cell_variable_stands_for_the_part_of_the_list_where_it_is_written() {
    const MAIN: &str = "LIST-CELL-VARIABLES";
    let run = |program: &str| {
        let compiled = compile(
            LIST_CELL_VARIABLES,
            MAIN,
            "LIST-CELL-VARIABLES-SYNTAX",
            "Pgm",
            program,
        );
        let result = execute(&compiled, MAIN, None);
        let states = text(&result);
        assert_eq!(states.len(), 1, "{program}: {states:?}");
        assert_eq!(
            result.leaves[0].reason,
            HaltReasonOutput::Stuck,
            "{program}: {states:?}"
        );
        let mut backend = Backend::new(&compiled.kore, MAIN, BackendOptions::DEFAULT).unwrap();
        let target = parse_pattern("VarResult:SortGeneratedTopCell{}").unwrap();
        let finals = backend
            .search_pattern_kore(SearchPatternRequest {
                search_type: SearchTypeArg::Final,
                ..SearchPatternRequest::new(compiled.initial.clone(), target)
            })
            .unwrap()
            .matches
            .iter()
            .map(|found| Printer::compact().print_pattern(&found.state.state.clone()))
            .collect::<Vec<_>>();
        assert_eq!(finals, states, "{program}: search-final");
        let state = states.into_iter().next().unwrap();
        assert!(
            state.contains("Lbl'-LT-'k'-GT-'{}(dotk{}())"),
            "{program}: {state}"
        );
        state
    };
    let int = |value: u32| format!("\\dv{{SortInt{{}}}}(\"{value}\")");
    // The values in the `<out>` cell, in order.
    let out = |state: &str| {
        let cell = &state[state.find("Lbl'-LT-'out'-GT-'").unwrap()..];
        let mut positions = (0..10)
            .flat_map(|value| {
                let item = format!(
                    "LblListItem{{}}(inj{{SortInt{{}}, SortKItem{{}}}}({}))",
                    int(value)
                );
                cell.match_indices(&item)
                    .map(|(at, _)| (at, value))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        positions.sort_unstable();
        positions
            .into_iter()
            .map(|(_, value)| value)
            .collect::<Vec<_>>()
    };
    // The instances in the `<rs>` cell, front first.
    let ids = |state: &str| {
        let start = state.find("Lbl'-LT-'rs'-GT-'").unwrap();
        let end = state.find("Lbl'-LT-'out'-GT-'").unwrap();
        let mut positions = (0..10)
            .flat_map(|value| {
                state[start..end]
                    .match_indices(&format!("Lbl'-LT-'rid'-GT-'{{}}({})", int(value)))
                    .map(|(at, _)| (at, value))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        positions.sort_unstable();
        positions
            .into_iter()
            .map(|(_, value)| value)
            .collect::<Vec<_>>()
    };

    let three = "mk(1) ; mk(2) ; mk(3) ; ";
    for (program, read, left) in [
        ("last()", vec![1], vec![3, 2, 1]),
        ("lastUntyped()", vec![1], vec![3, 2, 1]),
        ("first()", vec![3], vec![3, 2, 1]),
        ("dropLast() ; dropLast()", vec![1, 2], vec![3]),
        ("mkLast(4) ; last()", vec![4], vec![3, 2, 1, 4]),
        ("ends()", vec![3, 1], vec![3, 2, 1]),
        ("rotate() ; last()", vec![3], vec![2, 1, 3]),
    ] {
        let state = run(&format!("{three}{program}"));
        assert_eq!(out(&state), read, "{program}: {state}");
        assert_eq!(ids(&state), left, "{program}: {state}");
    }
}

/// The list a rule matches is divided by the items written in it around at most one part that a
/// term stands for; a variable beside another variable or beside the frame `...` (on either side
/// of the items, or with none) would divide the rest of the list between two parts in a way the
/// rule does not state. Such a rule is rejected with a located error naming the cell and both
/// terms; the same variables on the right side of a rewrite, which builds the list, compile.
#[test]
fn a_list_cell_variable_beside_another_part_of_the_list_is_rejected() {
    let with_rule = |rule: &str| {
        let end = LIST_CELL_VARIABLES.rfind("endmodule").unwrap();
        format!(
            "{}  {rule}\n{}",
            &LIST_CELL_VARIABLES[..end],
            &LIST_CELL_VARIABLES[end..]
        )
    };
    let compile_rule = |rule: &str| {
        let mut resolver = |_: &str, required: &str| {
            embedded(required).ok_or_else(|| format!("unexpected require {required}"))
        };
        let source = with_rule(rule);
        let loaded = load_with_options(
            ResolvedSource::new("test.k", &source),
            "LIST-CELL-VARIABLES",
            &mut resolver,
            &LoadOptions {
                implicit_sources: vec![embedded("prelude.md").unwrap()],
                ..CompilationBackend::Rust.load_options()
            },
        )
        .unwrap();
        compile_loaded_definition(&loaded, CompileOptions::default()).map(|_| ())
    };
    let rule_line = u32::try_from(
        LIST_CELL_VARIABLES[..LIST_CELL_VARIABLES.rfind("endmodule").unwrap()]
            .lines()
            .count(),
    )
    .unwrap()
        + 1;
    for (rule, parts) in [
        (
            "rule <k> probe() => .K ... </k> <rs> B:Bag (<r> <rid> I </rid> </r> => .Bag) C:Bag </rs>",
            "`B` and `C`",
        ),
        (
            "rule <k> probe() => .K ... </k> <rs> B:Bag C:Bag </rs>",
            "`B` and `C`",
        ),
        (
            "rule <k> probe() => .K ... </k> <rs> B:Bag <r> <rid> I </rid> </r> ... </rs>",
            "`B` and `...`",
        ),
        (
            "rule <k> probe() => .K ... </k> <rs> ... <r> <rid> I </rid> </r> B:Bag </rs>",
            "`...` and `B`",
        ),
        (
            "rule <k> probe() => .K ... </k> <rs> B:Bag ... </rs>",
            "`B` and `...`",
        ),
    ] {
        let error = compile_rule(rule).expect_err(rule);
        let [diagnostic] = error.diagnostics.as_slice() else {
            panic!("{rule}: {error}");
        };
        assert_eq!(
            diagnostic.code,
            k_rust::diagnostic::DiagnosticCode::InvalidCellConcretization,
            "{rule}"
        );
        assert_eq!(diagnostic.source.as_deref(), Some("test.k"), "{rule}");
        assert_eq!(
            diagnostic.location.map(|location| location.start_line),
            Some(rule_line),
            "{rule}"
        );
        assert!(
            diagnostic
                .message
                .starts_with(&format!("The cell <rs> is written with {parts} among the items of its type=\"List\" collection of <r> cells")),
            "{rule}: {}",
            diagnostic.message
        );
    }
    compile_rule(
        "rule <k> probe() => .K ... </k> <rs> (<r> <rid> I </rid> </r> B:Bag => B:Bag <r> <rid> I </rid> </r> B:Bag) </rs>",
    )
    .unwrap_or_else(|error| panic!("{error}"));
}

/// A definition whose configurations hold a map with a symbolic rest or a partial `Int`
/// operation, so that some instances of a symbolic initial configuration are undefined, and one
/// rule whose `requires` is partial on a defined configuration.
#[cfg(feature = "z3-inference")]
const UNDEFINED_INSTANCES: &str = r#"
module UD-SYNTAX
  imports INT-SYNTAX
  imports STRING-SYNTAX
  imports MAP
  syntax Pgm ::= stm(Map) [symbol(stm)] | stl(Map) [symbol(stl)] | sti(Int) [symbol(sti)]
               | stz(Int) [symbol(stz)] | stc(Int, Int) [symbol(stc)]
               | donem(Int) [symbol(donem)] | donei(Int) [symbol(donei)] | zero() [symbol(zero)]
               | pos() [symbol(pos)] | other() [symbol(other)]
endmodule

module UD
  imports UD-SYNTAX
  imports INT
  imports MAP
  imports STRING
  configuration <k> $PGM:Pgm </k>
  rule <k> stm(("a" |-> V:Int) _M) => donem(V) ... </k>
  rule <k> stl(("a" |-> V:Int) _M) => donem(V) ... </k>
  rule <k> stl(_) => other() ... </k> [owise]
  rule <k> sti(I:Int) => donei(I) ... </k>
  rule <k> stz(0) => zero() ... </k>
  rule <k> stc(X, Y) => pos() ... </k> requires X /Int Y >Int 0
endmodule
"#;

/// The initial configuration `<k> PROGRAM </k>` of [`UNDEFINED_INSTANCES`], `program` in KORE.
#[cfg(feature = "z3-inference")]
fn undefined_instances_initial(program: &str) -> Pattern {
    parse_pattern(&format!(
        "Lbl'-LT-'generatedTop'-GT-'{{}}(Lbl'-LT-'k'-GT-'{{}}(kseq{{}}(inj{{SortPgm{{}}, SortKItem{{}}}}({program}), dotk{{}}())), Lbl'-LT-'generatedCounter'-GT-'{{}}(\\dv{{SortInt{{}}}}(\"0\")))"
    ))
    .unwrap()
}

/// A configuration `t ∧ φ` denotes only its defined instances, so where a subterm of the
/// initial configuration is undefined there is no configuration: no rule is stuck on it and no
/// result reports it. `("a" |-> 0) R` is undefined where `"a"` is a key of `R`, and
/// `X /Int Y` where `Y` is 0. Execution (both strategies), a search and `krun`'s run driver
/// report only the defined instances' results, each restricted where the step leaves it over:
/// `stm` has the one result `donem(0)`, with no stuck leaf for the duplicated key; `stl`'s
/// `owise` rule is not given those instances, so no `other()` appears; `sti` has `donei` only,
/// and `stz`'s stuck remainder states `Y` is not 0. Each run names the condition in an
/// `UndefinedInitialInstances` diagnostic. A `requires` undefined on a defined configuration is
/// the rule's own condition: `stc(X, Y)` keeps its stuck remainder, which includes `Y` = 0,
/// and has no such diagnostic.
#[cfg(feature = "z3-inference")]
#[test]
fn an_undefined_instance_of_the_initial_configuration_has_no_result() {
    use k_rust::backend::{BackendDiagnosticOutput, ExecutionStrategy};

    let map = r#"Lbl'Unds'Map'Unds'{}(Lbl'UndsPipe'-'-GT-Unds'{}(inj{SortString{}, SortKItem{}}(\dv{SortString{}}("a")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("0"))), VarR:SortMap{})"#;
    let quotient = r#"Lbl'UndsSlsh'Int'Unds'{}(VarX:SortInt{}, VarY:SortInt{})"#;
    let y_is_not_zero = r#"\not{SortGeneratedTopCell{}}(\equals{SortInt{}, SortGeneratedTopCell{}}(VarY:SortInt{}, \dv{SortInt{}}("0")))"#;
    let cases = [
        // (program, the term heads of its results, a constraint every result states, whether
        // the initial configuration has undefined instances)
        (
            format!("Lblstm{{}}({map})"),
            vec!["Lbldonem"],
            "in'Unds'keys",
            true,
        ),
        (
            format!("Lblstl{{}}({map})"),
            vec!["Lbldonem"],
            "in'Unds'keys",
            true,
        ),
        (
            format!("Lblsti{{}}({quotient})"),
            vec!["Lbldonei"],
            y_is_not_zero,
            true,
        ),
        (
            format!("Lblstz{{}}({quotient})"),
            vec!["Lblstz", "Lblzero"],
            "",
            true,
        ),
        (
            "Lblstc{}(VarX:SortInt{}, VarY:SortInt{})".to_owned(),
            vec!["Lblpos", "Lblstc"],
            "",
            false,
        ),
    ];
    let mut compiled = compile(UNDEFINED_INSTANCES, "UD", "UD-SYNTAX", "Pgm", "zero()");
    let heads = |state: &str| {
        let mut heads = [
            "Lbldonem", "Lbldonei", "Lblstm", "Lblstl", "Lblsti", "Lblstz", "Lblstc",
        ]
        .into_iter()
        .chain(["Lblzero", "Lblpos", "Lblother"])
        .filter(|head| state.contains(&format!("{head}{{}}(")))
        .collect::<Vec<_>>();
        heads.sort();
        heads
    };
    for (program, results, stated, undefined) in &cases {
        let initial = undefined_instances_initial(program);
        for strategy in [ExecutionStrategy::All, ExecutionStrategy::Any] {
            let mut backend = Backend::new(&compiled.kore, "UD", BackendOptions::DEFAULT).unwrap();
            let result = backend
                .execute_kore(ExecuteRequest {
                    strategy,
                    ..ExecuteRequest::new(initial.clone())
                })
                .unwrap();
            let states = text(&result);
            let mut found = states
                .iter()
                .flat_map(|state| heads(state))
                .collect::<Vec<_>>();
            found.sort();
            assert_eq!(&found, results, "{program} {strategy:?}: {states:#?}");
            assert!(
                states.iter().all(|state| state.contains(stated)),
                "{program} {strategy:?}: {states:#?}"
            );
            assert!(
                result
                    .leaves
                    .iter()
                    .all(|leaf| leaf.reason == HaltReasonOutput::Stuck),
                "{program} {strategy:?}"
            );
            for leaf in &result.leaves {
                assert_eq!(
                    leaf.diagnostics.iter().any(|diagnostic| matches!(
                        diagnostic,
                        BackendDiagnosticOutput::UndefinedInitialInstances { .. }
                    )),
                    *undefined,
                    "{program} {strategy:?}: {:?}",
                    leaf.diagnostics
                );
            }
        }
        if *program == format!("Lblstz{{}}({quotient})") {
            let mut backend = Backend::new(&compiled.kore, "UD", BackendOptions::DEFAULT).unwrap();
            let result = backend
                .execute_kore(ExecuteRequest::new(initial.clone()))
                .unwrap();
            let stuck = text(&result)
                .into_iter()
                .find(|state| state.contains("Lblstz{}("))
                .unwrap();
            assert!(stuck.contains(y_is_not_zero), "{stuck}");
        }
        let mut backend = Backend::new(&compiled.kore, "UD", BackendOptions::DEFAULT).unwrap();
        let response = backend
            .search_kore(SearchRequest {
                search_type: SearchTypeArg::Final,
                ..SearchRequest::new(initial.clone())
            })
            .unwrap();
        assert!(response.incomplete.is_empty(), "{:?}", response.incomplete);
        // The heads of each final's state, its term operand: a final's condition may hold the
        // left side a rule matched it against (the writing convention's W1 and W2,
        // `k_rust_backend::end_writer`), whose heads are no result's.
        let state_term = |pattern: &Pattern| match pattern {
            Pattern::And { arguments, .. } => arguments
                .iter()
                .find(|argument| matches!(argument, Pattern::Application { .. }))
                .cloned()
                .unwrap_or_else(|| pattern.clone()),
            other => other.clone(),
        };
        let mut found = response
            .states
            .iter()
            .flat_map(|found| heads(&Printer::compact().print_pattern(&state_term(&found.state))))
            .collect::<Vec<_>>();
        found.sort();
        assert_eq!(&found, results, "{program} search");
        compiled.initial = initial;
        let output = run_driver(&compiled, "UD", u64::MAX, None).unwrap();
        let result = Printer::compact().print_pattern(&output.pattern.to_pattern());
        let mut found = heads(&result);
        found.sort();
        // `krun`'s `any` strategy follows one of `stz`'s and `stc`'s two branches.
        assert!(
            !found.is_empty() && found.iter().all(|head| results.contains(head)),
            "{program} krun: {result}"
        );
        assert!(result.contains(stated), "{program} krun: {result}");
    }
}

/// A definition whose first step consumes a partial Boolean of the configuration by a literal
/// pattern position (`stb(false, I)`, `stn(true, I)`), and whose next step distinguishes the
/// instances where that Boolean was undefined (`chk(0)`).
#[cfg(feature = "z3-inference")]
const CONSUMED_PARTIAL_BOOLEAN: &str = r#"
module CB-SYNTAX
  imports INT-SYNTAX
  imports BOOL-SYNTAX
  syntax Pgm ::= stb(Bool, Int) [symbol(stb)] | stn(Bool, Int) [symbol(stn)]
               | chk(Int) [symbol(chk)] | bad() [symbol(bad)] | good() [symbol(good)]
endmodule

module CB
  imports CB-SYNTAX
  imports INT
  imports BOOL
  configuration <k> $PGM:Pgm </k>
  rule <k> stb(false, I) => chk(I) ... </k>
  rule <k> stn(true, I) => chk(I) ... </k>
  rule <k> chk(0) => bad() ... </k>
  rule <k> chk(I) => good() ... </k> requires I =/=Int 0
endmodule
"#;

/// `stb(X /Int Y >Int 0, Y)` is undefined where `Y` is 0, so it has no instance there and
/// nothing is reached from it there. Its first step consumes `X /Int Y >Int 0` by the literal
/// `false` and leaves `chk(Y)`, whose term no longer holds the quotient, so only the successor's
/// constraints can keep `Y = 0` out: `\not(X /Int Y >Int 0)` alone holds there (the solver reads
/// `/Int` as a total operation), and `chk(0) => bad()` would then apply. So no run reaches
/// `bad()`, by execution (both strategies) or search, and every `good()` it reaches states that
/// `Y` is not 0. The same holds where the step consumes `notBool (X /Int Y >Int 0)` by `true`.
#[cfg(feature = "z3-inference")]
#[test]
fn a_first_step_that_consumes_a_partial_boolean_reaches_nothing_from_its_undefined_instances() {
    use k_rust::backend::ExecutionStrategy;

    let compiled = compile(CONSUMED_PARTIAL_BOOLEAN, "CB", "CB-SYNTAX", "Pgm", "good()");
    let comparison = r#"Lbl'Unds-GT-'Int'Unds'{}(Lbl'UndsSlsh'Int'Unds'{}(VarX:SortInt{}, VarY:SortInt{}), \dv{SortInt{}}("0"))"#;
    let y_is_not_zero = r#"\not{SortGeneratedTopCell{}}(\equals{SortInt{}, SortGeneratedTopCell{}}(VarY:SortInt{}, \dv{SortInt{}}("0")))"#;
    for program in [
        format!("Lblstb{{}}({comparison}, VarY:SortInt{{}})"),
        format!("Lblstn{{}}(LblnotBool'Unds'{{}}({comparison}), VarY:SortInt{{}})"),
    ] {
        let initial = undefined_instances_initial(&program);
        for strategy in [ExecutionStrategy::All, ExecutionStrategy::Any] {
            let mut backend = Backend::new(&compiled.kore, "CB", BackendOptions::DEFAULT).unwrap();
            let result = backend
                .execute_kore(ExecuteRequest {
                    strategy,
                    ..ExecuteRequest::new(initial.clone())
                })
                .unwrap();
            let states = text(&result);
            assert!(
                states.iter().all(|state| !state.contains("Lblbad{}(")),
                "{program} {strategy:?}: {states:#?}"
            );
            let good = states
                .iter()
                .filter(|state| state.contains("Lblgood{}("))
                .collect::<Vec<_>>();
            assert!(
                !good.is_empty() && good.iter().all(|state| state.contains(y_is_not_zero)),
                "{program} {strategy:?}: {states:#?}"
            );
        }
        let mut backend = Backend::new(&compiled.kore, "CB", BackendOptions::DEFAULT).unwrap();
        let response = backend
            .search_kore(SearchRequest {
                search_type: SearchTypeArg::Final,
                ..SearchRequest::new(initial.clone())
            })
            .unwrap();
        assert!(response.incomplete.is_empty(), "{:?}", response.incomplete);
        let found = response
            .states
            .iter()
            .map(|found| Printer::compact().print_pattern(&found.state.clone()))
            .collect::<Vec<_>>();
        assert!(
            found.iter().all(|state| !state.contains("Lblbad{}("))
                && found.iter().any(|state| state.contains("Lblgood{}(")),
            "{program} search: {found:#?}"
        );
    }
}

/// The definedness of `sti(X /Int Y)` is `Y` not 0. When the initial constraints establish it
/// (`Y >Int 0`), the configuration has no undefined instance, so nothing is restricted or named;
/// when they refute it together (`Y *Int Y ==Int 0`, which no single obligation's simplification
/// decides), the configuration has no instance at all: the run ends as one simplified to
/// `\bottom` and a search reports that it started from no configuration, neither naming a
/// condition under which it would be defined.
#[cfg(feature = "z3-inference")]
#[test]
fn constraints_that_settle_the_initial_definedness_leave_no_undefined_instance_to_name() {
    use k_rust::backend::{BackendDiagnosticOutput, ExecutionStrategy};

    let compiled = compile(UNDEFINED_INSTANCES, "UD", "UD-SYNTAX", "Pgm", "zero()");
    let program = r#"Lblsti{}(Lbl'UndsSlsh'Int'Unds'{}(VarX:SortInt{}, VarY:SortInt{}))"#;
    let initial = |condition: &str| {
        parse_pattern(&format!(
            r#"\and{{SortGeneratedTopCell{{}}}}({}, \equals{{SortBool{{}}, SortGeneratedTopCell{{}}}}(\dv{{SortBool{{}}}}("true"), {condition}))"#,
            Printer::compact().print_pattern(&undefined_instances_initial(program))
        ))
        .unwrap()
    };
    let positive = r#"Lbl'Unds-GT-'Int'Unds'{}(VarY:SortInt{}, \dv{SortInt{}}("0"))"#;
    let square_zero = r#"Lbl'UndsEqlsEqls'Int'Unds'{}(Lbl'UndsStar'Int'Unds'{}(VarY:SortInt{}, VarY:SortInt{}), \dv{SortInt{}}("0"))"#;
    for (condition, heads) in [(positive, vec!["Lbldonei{}("]), (square_zero, vec![])] {
        for strategy in [ExecutionStrategy::All, ExecutionStrategy::Any] {
            let mut backend = Backend::new(&compiled.kore, "UD", BackendOptions::DEFAULT).unwrap();
            let result = backend
                .execute_kore(ExecuteRequest {
                    strategy,
                    ..ExecuteRequest::new(initial(condition))
                })
                .unwrap();
            let states = text(&result);
            assert!(
                heads
                    .iter()
                    .all(|head| states.iter().any(|state| state.contains(head)))
                    && (heads.is_empty()
                        == result
                            .leaves
                            .iter()
                            .all(|leaf| leaf.reason == HaltReasonOutput::Vacuous)),
                "{condition} {strategy:?}: {states:#?}"
            );
            assert!(
                result
                    .leaves
                    .iter()
                    .all(|leaf| !leaf.diagnostics.iter().any(|diagnostic| matches!(
                        diagnostic,
                        BackendDiagnosticOutput::UndefinedInitialInstances { .. }
                    ))),
                "{condition} {strategy:?}: {:#?}",
                result.leaves
            );
        }
        // A search from no configuration says so, as its empty result alone cannot.
        let mut backend = Backend::new(&compiled.kore, "UD", BackendOptions::DEFAULT).unwrap();
        let request = SearchRequest {
            search_type: SearchTypeArg::Final,
            ..SearchRequest::new(initial(condition))
        };
        let states = backend.search_kore(request.clone()).unwrap();
        let paths = backend.search_paths_kore(request).unwrap();
        assert_eq!(
            (
                states.states.is_empty(),
                states.initial_bottom,
                paths.witnesses.is_empty(),
                paths.initial_bottom
            ),
            (
                heads.is_empty(),
                heads.is_empty(),
                heads.is_empty(),
                heads.is_empty()
            ),
            "{condition} search: {states:#?} {paths:#?}"
        );
    }
}

/// The order `keys_list` lists a map's keys in, reached through a rule `requires` (on 1) and a
/// function equation's `requires` (on 2).
const KEYS_LIST_ORDER_IN_CONDITIONS: &str = r#"
module ORDREQ
  imports DOMAINS
  imports COLLECTIONS
  syntax KItem ::= res(List) | cond(Bool) | fres(Int)
  syntax Int ::= f(Map) [function]
  rule f(M) => 1 requires keys_list(M) ==K ListItem(-1) ListItem(10) ListItem(2)
  rule f(_) => 0 [owise]
  configuration <k> $PGM:Int </k>
  rule 0 => res(keys_list(10 |-> 1 2 |-> 2 -1 |-> 3))
  rule 1 => cond(true) requires keys_list(10 |-> 1 2 |-> 2 -1 |-> 3) ==K ListItem(-1) ListItem(10) ListItem(2)
  rule 2 => fres(f(10 |-> 1 2 |-> 2 -1 |-> 3))
endmodule
"#;

/// kk:t451-collection-member-order through the facade's `execute_kore` and
/// `search_pattern_kore`: `keys_list` of a map of three keys has one value that differs between
/// models of the definition, so the application stays unevaluated and neither execution decides a
/// condition on it. A rule `requires` (on 1) splits the run: the rule's result under the
/// condition (`cond(true)`) and the start kept under its negation, the application in both. A
/// function equation's `requires` (on 2), beside an `owise` equation, is undecided at a ground
/// application, so the run stops there (`undecided-premise`), taking no reading, and no `fres` is
/// reached. (Moved by T451RESID: both executions decided the conditions in k-rust's listing
/// order, giving `cond(true)` and `fres(1)`; this test was
/// `backend_execute_and_search_keep_the_order_in_conditions`, the facade twin of cli.rs's
/// `krun_decides_no_condition_on_an_open_member_or_order`.)
#[test]
fn backend_execute_and_search_decide_no_condition_on_an_open_order() {
    fn undecided<K>(cause: &SearchFailureOutput<K>) -> bool {
        matches!(cause, SearchFailureOutput::UndecidedPremise { .. })
    }
    for program in ["1", "2"] {
        let compiled = compile(
            KEYS_LIST_ORDER_IN_CONDITIONS,
            "ORDREQ",
            "ORDREQ",
            "Int",
            program,
        );
        let result = execute(&compiled, "ORDREQ", None);
        let executed = text(&result);
        let mut backend = Backend::new(&compiled.kore, "ORDREQ", BackendOptions::DEFAULT).unwrap();
        let target = parse_pattern("VarResult:SortGeneratedTopCell{}").unwrap();
        let response = backend
            .search_pattern_kore(SearchPatternRequest {
                search_type: SearchTypeArg::Final,
                ..SearchPatternRequest::new(compiled.initial.clone(), target)
            })
            .unwrap();
        let found = response
            .matches
            .iter()
            .map(|found| Printer::compact().print_pattern(&found.state.state.clone()))
            .collect::<Vec<_>>();
        if program == "1" {
            for (route, states) in [("execute", &executed), ("search_pattern_kore", &found)] {
                assert!(
                    states.len() == 2
                        && states
                            .iter()
                            .all(|state| state.contains("Lblkeys'Unds'list"))
                        && states.iter().any(|state| state.contains("Lblcond"))
                        && states
                            .iter()
                            .any(|state| !state.contains("Lblcond") && state.contains(r"\not{")),
                    "{route}: {states:?}"
                );
            }
        } else {
            assert!(
                !result.leaves.is_empty()
                    && result
                        .leaves
                        .iter()
                        .all(|leaf| leaf.cause.as_ref().is_some_and(undecided))
                    && executed.iter().all(|state| !state.contains("Lblfres")),
                "execute: {result:?}"
            );
            assert!(
                response.matches.is_empty()
                    && !response.incomplete.is_empty()
                    && response.incomplete.iter().all(|stop| match stop {
                        IncompleteSearchOutput::Indeterminate { reason, .. } => undecided(reason),
                        IncompleteSearchOutput::Simplification { error, .. } => undecided(error),
                        _ => false,
                    }),
                "search_pattern_kore: {found:?} {:?}",
                response.incomplete
            );
        }
    }
}

/// Float operations over a binary32 and a binary64 operand, as a result (`div`) and in
/// complementary rule conditions (`pick`).
const MIXED_FLOAT_FORMATS: &str = r#"
module MIXED
  imports DOMAINS
  imports FLOAT
  syntax Pgm ::= div(Float, Float) | pick(Float, Float) | root(Float, Int)
  configuration <k> $PGM:Pgm </k>
  rule div(X, Y) => X /Float Y
  rule root(X, N) => rootFloat(X, N)
  rule pick(X, Y) => true requires X /Float Y >Float 0.0
  rule pick(X, Y) => false requires notBool (X /Float Y >Float 0.0)
endmodule
"#;

/// `/Float` as the printed KORE names it.
const FLOAT_DIV_SYMBOL: &str = "Lbl'UndsSlsh'Float'UndsUnds'FLOAT'Unds'Float'Unds'Float'Unds'Float";

/// The facade's `execute_kore`, the route KRS runs programs through, is an execution: `/Float`
/// over operands of two formats is the open point float-arith-mixed-formats
/// (kk:t145-float-arith-two-formats), whose decided reading some-value gives the application a
/// value of a format no text names. The run takes that reading, records it, and leaves the
/// quotient unevaluated: it computes no binary64 quotient of a binary32 and a binary64 operand,
/// and it does not read whether the backend computes p113x15 either (no reading needs a value
/// computed), so an operation over binary64 and p113x15 is no unsupported hook. Either run ends
/// stuck at the quotient as written. (Moved: the execution rounded the first to binary64.)
#[test]
fn backend_execute_leaves_float_arithmetic_over_two_formats_unevaluated() {
    for program in ["div(0.1f, 2.0)", "div(1.0, 3.0p113x15)"] {
        let compiled = compile(MIXED_FLOAT_FORMATS, "MIXED", "MIXED", "Pgm", program);
        let result = execute(&compiled, "MIXED", None);
        let [leaf] = result.leaves.as_slice() else {
            panic!("{program}: {result:?}");
        };
        let state = Printer::compact().print_pattern(&leaf.state.clone());
        assert!(
            state.contains(FLOAT_DIV_SYMBOL)
                && !state.contains(r#"\dv{SortFloat{}}("5.0000000745058060e-02p53x11")"#),
            "{program}: {state}"
        );
        assert_eq!(
            leaf.reason,
            HaltReasonOutput::Stuck,
            "{program}: {result:?}"
        );
        assert!(
            leaf.readings.iter().any(|taken| {
                taken.parameter == "float-arith-mixed-formats" && taken.reading == "some-value"
            }),
            "{program}: {:?}",
            leaf.readings
        );
    }
}

/// The facade's `execute_kore` reports a Float operation of a format the backend does not compute
/// (p113x15) as the capability gap it is, the unsupported-hook halt naming the hook and the
/// format, not as a simplification error.
///
/// Re-pinned (cause: `+Float`, `-Float`, `*Float` and `/Float` are computed at every format whose
/// fields are at least 2): the operation was `div(1.0p113x15, 3.0p113x15)`, whose quotient is now
/// the exact one rounded to nearest under float-inexact-arithmetic-rounding's default; its place
/// is taken by `rootFloat`, which is not computed at such a format.
#[test]
fn backend_execute_reports_a_float_format_it_does_not_compute_as_an_unsupported_hook() {
    let program = "root(2.0p113x15, 3)";
    let compiled = compile(MIXED_FLOAT_FORMATS, "MIXED", "MIXED", "Pgm", program);
    let result = execute(&compiled, "MIXED", Some(10));
    let [leaf] = result.leaves.as_slice() else {
        panic!("{program}: {result:?}");
    };
    assert_eq!(
        leaf.reason,
        HaltReasonOutput::UnsupportedHook,
        "{program}: {result:?}"
    );
    let detail = leaf.detail.as_deref().unwrap_or_default();
    assert!(
        detail.contains("unsupported hook 'FLOAT.root'") && detail.contains("p113x15"),
        "{program}: {detail}"
    );
}

/// The facade's `search_pattern_kore` is an execution too: the quotient a rule condition reads,
/// `/Float` over a binary32 and a binary64 operand, is float-arith-mixed-formats, whose reading
/// some-value every path takes and records, so every final state keeps the quotient unevaluated
/// and none holds a binary64 quotient. Which branches remain under conditions over that quotient
/// is not pinned here. (Moved: the condition was decided over the quotient rounded to binary64,
/// and the search reached `true` alone.)
#[test]
fn backend_search_leaves_float_arithmetic_over_two_formats_unevaluated() {
    let compiled = compile(
        MIXED_FLOAT_FORMATS,
        "MIXED",
        "MIXED",
        "Pgm",
        "pick(1.0f, 2.0)",
    );
    let mut backend = Backend::new(&compiled.kore, "MIXED", BackendOptions::DEFAULT).unwrap();
    let target = parse_pattern("VarResult:SortGeneratedTopCell{}").unwrap();
    let response = backend
        .search_pattern_kore(SearchPatternRequest {
            search_type: SearchTypeArg::Final,
            ..SearchPatternRequest::new(compiled.initial.clone(), target)
        })
        .unwrap();
    assert!(!response.matches.is_empty(), "no final state");
    for found in &response.matches {
        let state = Printer::compact().print_pattern(&found.state.state.clone());
        assert!(
            state.contains(FLOAT_DIV_SYMBOL)
                && !state.contains(r#"\dv{SortFloat{}}("5.0000000000000000e-01p53x11")"#),
            "{state}"
        );
        assert!(
            found
                .state
                .readings
                .iter()
                .chain(&found.readings)
                .any(|taken| {
                    taken.parameter == "float-arith-mixed-formats" && taken.reading == "some-value"
                }),
            "{state}: state {:?}, match {:?}",
            found.state.readings,
            found.readings
        );
    }
}

/// The facade's proof routes evaluate only consequences of the definition, also when the caller
/// runs them inside an `Execution` scope: `simplify_kore` leaves `keys_list` of a map of three
/// keys unevaluated there. So does `execute_kore` in the same definition, the listing being
/// `kk:t451-collection-member-order`'s open value that no evaluation takes (moved by T451RESID:
/// the execution listed the keys in k-rust's order, the contrast this test drew; the execution
/// side of an implementation choice is pinned by
/// `backend_execute_rounds_float_arithmetic_over_two_formats`).
#[test]
fn backend_simplify_stays_a_proof_route_inside_an_execution_scope() {
    use k_rust_backend::evaluation::{EvaluationMode, with_evaluation};
    let compiled = compile(
        KEYS_LIST_ORDER_IN_CONDITIONS,
        "ORDREQ",
        "ORDREQ",
        "Int",
        "0",
    );
    let item = |key: i64, value: i64| {
        format!(
            r#"Lbl'UndsPipe'-'-GT-Unds'{{}}(inj{{SortInt{{}}, SortKItem{{}}}}(\dv{{SortInt{{}}}}("{key}")), inj{{SortInt{{}}, SortKItem{{}}}}(\dv{{SortInt{{}}}}("{value}")))"#
        )
    };
    let listing = parse_pattern(&format!(
        "Lblkeys'Unds'list'LParUndsRParUnds'MAP'Unds'List'Unds'Map{{}}(Lbl'Unds'Map'Unds'{{}}({}, Lbl'Unds'Map'Unds'{{}}({}, {})))",
        item(10, 1),
        item(2, 2),
        item(-1, 3)
    ))
    .unwrap();
    let mut backend = Backend::new(&compiled.kore, "ORDREQ", BackendOptions::DEFAULT).unwrap();
    let simplified = with_evaluation(EvaluationMode::Execution, || {
        backend
            .simplify_kore(None, &listing, Admission::Unverified)
            .unwrap()
            .value
    });
    assert!(simplified.to_string().contains("Lblkeys"), "{simplified}");
    let executed = text(&execute(&compiled, "ORDREQ", None));
    assert!(
        matches!(executed.as_slice(), [state] if state.contains("Lblkeys'Unds'list")),
        "{executed:?}"
    );
}

/// `kore-match-disjunction`'s `Backend::match_patterns` is a proof route: a target whose condition
/// states that `keys_list` of a map lists `-1 10 2` is not decided by k-rust's order, also inside
/// a caller's `Execution` scope, so matching it against `0` keeps that condition as a constraint.
#[test]
fn backend_match_patterns_stays_a_proof_route_inside_an_execution_scope() {
    use k_rust_backend::evaluation::{EvaluationMode, with_evaluation};
    let compiled = compile(
        KEYS_LIST_ORDER_IN_CONDITIONS,
        "ORDREQ",
        "ORDREQ",
        "Int",
        "0",
    );
    let int =
        |value: i64| format!(r#"inj{{SortInt{{}}, SortKItem{{}}}}(\dv{{SortInt{{}}}}("{value}"))"#);
    let item = |key: i64, value: i64| {
        format!("Lbl'UndsPipe'-'-GT-Unds'{{}}({}, {})", int(key), int(value))
    };
    let listing = parse_pattern(&format!(
        "Lblkeys'Unds'list'LParUndsRParUnds'MAP'Unds'List'Unds'Map{{}}(Lbl'Unds'Map'Unds'{{}}({}, Lbl'Unds'Map'Unds'{{}}({}, {})))",
        item(10, 1),
        item(2, 2),
        item(-1, 3)
    ))
    .unwrap();
    let list = parse_pattern(&format!(
        "Lbl'Unds'List'Unds'{{}}(LblListItem{{}}({}), Lbl'Unds'List'Unds'{{}}(LblListItem{{}}({}), LblListItem{{}}({})))",
        int(-1),
        int(10),
        int(2)
    ))
    .unwrap();
    let mut backend = Backend::new(&compiled.kore, "ORDREQ", BackendOptions::DEFAULT).unwrap();
    let internalize = |backend: &mut Backend, pattern: &Pattern| {
        backend
            .with_solver(None, |definition, _| {
                definition
                    .verify_standalone_pattern(pattern, &[])
                    .and_then(|admitted| admitted.internalize_pattern())
                    .map_err(|error| k_rust::backend::BackendError::new(error.to_string()))
            })
            .unwrap()
    };
    // `X` where `keys_list` of the map lists `-1 10 2`: the condition the match decides.
    let condition = parse_pattern(&format!(
        r#"\and{{SortInt{{}}}}(X:SortInt{{}}, \equals{{SortList{{}}, SortInt{{}}}}({}, {}))"#,
        Printer::compact().print_pattern(&listing),
        Printer::compact().print_pattern(&list)
    ))
    .unwrap();
    let target = internalize(&mut backend, &condition);
    let subject = internalize(
        &mut backend,
        &parse_pattern(r#"\dv{SortInt{}}("0")"#).unwrap(),
    );
    let matched = with_evaluation(EvaluationMode::Execution, || {
        backend.match_patterns(None, &target, std::slice::from_ref(&subject))
    });
    let proof = backend.match_patterns(None, &target, std::slice::from_ref(&subject));
    // The condition stays a constraint of the match: its order is not read.
    let matched = matched.unwrap();
    assert!(
        matches!(matched.as_slice(), [found] if !found.constraints.is_empty()),
        "{matched:?}"
    );
    assert_eq!(matched, proof.unwrap());
}

/// Whether the one leaf of a run of `program` ends normally (stuck) at depth 1 with `<k>` holding
/// `okb(expected)`, and no leaf left a `KEQUAL.eq` application unevaluated.
fn assert_ends_in_okb(source: &str, main: &str, program: &str, expected: bool) {
    let compiled = compile(source, main, &format!("{main}-SYNTAX"), "Stmt", program);
    let result = execute(&compiled, main, Some(3));
    let [leaf] = result.leaves.as_slice() else {
        panic!("{program}: {result:#?}");
    };
    assert_eq!(
        (&leaf.reason, leaf.depth),
        (&HaltReasonOutput::Stuck, 1),
        "{program}: {leaf:#?}"
    );
    let [state] = text(&result).try_into().unwrap();
    assert!(
        state.contains(&format!(r#"Lblokb{{}}(\dv{{SortBool{{}}}}("{expected}"))"#)),
        "{program}: {state}"
    );
    assert_no_unevaluated_kequal(program, &result);
}

fn assert_no_unevaluated_kequal(program: &str, result: &KoreExecutionResult) {
    for leaf in &result.leaves {
        assert!(
            !leaf.diagnostics.iter().any(|diagnostic| matches!(
                diagnostic,
                BackendDiagnosticOutput::UnsupportedHookUnevaluated { hook, .. }
                    if hook == "KEQUAL.eq"
            )),
            "{program}: {:#?}",
            leaf.diagnostics
        );
    }
}

const K_EQUALITY: &str = r#"
module KEQ-SYNTAX
  syntax Stmt ::= "dotdot" | "fundot" | "abab" | "aseqa" | "kitem" | "ite"
                | "dota" | "adot" | "dotmap" | "ab" | "kitemne" | "injkitem" | "abac" | "dotdotne"
                | "req" | "reqab"
endmodule
module KEQ
  imports KEQ-SYNTAX
  imports K-EQUAL
  imports BOOL
  imports INT
  imports MAP
  configuration <k> $PGM:Stmt </k>
  syntax KItem ::= okb(Bool) [symbol(okb)] | a() | b() | c() | foo(Int) | rq() [symbol(rq)]
  syntax K ::= e() [function, total]
  rule e() => .K
  syntax Foo ::= x()
  rule <k> dotdot => okb(.K ==K .K) ...</k>
  rule <k> fundot => okb(e() ==K .K) ...</k>
  rule <k> abab => okb((a() ~> b()) ==K (a() ~> b())) ...</k>
  rule <k> aseqa => okb((a() ~> .K) ==K a()) ...</k>
  rule <k> kitem => okb(foo(1) ==K foo(1)) ...</k>
  rule <k> ite => okb(#if .K ==K .K #then true #else false #fi) ...</k>
  rule <k> dota => okb(.K ==K a()) ...</k>
  rule <k> adot => okb(a() ==K .K) ...</k>
  rule <k> dotmap => okb(.K ==K .Map) ...</k>
  rule <k> ab => okb(a() ==K b()) ...</k>
  rule <k> kitemne => okb(foo(1) ==K foo(2)) ...</k>
  rule <k> injkitem => okb(x() ==K a()) ...</k>
  rule <k> abac => okb((a() ~> b()) ==K (a() ~> c())) ...</k>
  rule <k> dotdotne => okb(.K =/=K .K) ...</k>
  rule <k> req => rq() ...</k> requires .K ==K .K
  rule <k> reqab => rq() ...</k> requires a() ==K b()
endmodule
"#;

/// `K` is generated by the free constructors `.K` and `~>` over `KItem`, so `==K` and `=/=K`
/// have a value on every pair of constructor-like `K` operands, not only on two one-item
/// sequences of injected items: the empty sequence, sequences of several items and items of
/// sort `KItem` itself are compared as whole values, wherever the hook is evaluated (a rule's
/// right-hand side, a function result, an `#if` condition).
#[test]
fn k_equality_gives_a_value_on_every_k_sequence_shape() {
    for (program, expected) in [
        ("dotdot", true),
        ("fundot", true),
        ("abab", true),
        ("aseqa", true),
        ("kitem", true),
        ("ite", true),
        ("dota", false),
        ("adot", false),
        ("dotmap", false),
        ("ab", false),
        ("kitemne", false),
        ("injkitem", false),
        ("abac", false),
        ("dotdotne", false),
    ] {
        assert_ends_in_okb(K_EQUALITY, "KEQ", program, expected);
    }
}

/// A rule condition built from `==K` is decided by the hook itself: `.K ==K .K` applies the
/// rule, `a() ==K b()` leaves it unapplied, and neither leaves the hook unevaluated.
#[test]
fn k_equality_in_a_rule_condition_is_decided_by_the_hook() {
    for (program, applies) in [("req", true), ("reqab", false)] {
        let compiled = compile(K_EQUALITY, "KEQ", "KEQ-SYNTAX", "Stmt", program);
        let result = execute(&compiled, "KEQ", Some(3));
        let [leaf] = result.leaves.as_slice() else {
            panic!("{program}: {result:#?}");
        };
        assert_eq!(
            (&leaf.reason, leaf.depth),
            (&HaltReasonOutput::Stuck, u64::from(applies)),
            "{program}: {leaf:#?}"
        );
        let [state] = text(&result).try_into().unwrap();
        assert_eq!(state.contains("Lblrq{}()"), applies, "{program}: {state}");
        assert_no_unevaluated_kequal(program, &result);
    }
}

/// Two one-item sequences whose items are injected from sorts that may share values (`S1` and
/// `S2` both above `S3`) are compared by their items: `g1(1)` and `g2(1)` are distinct normal
/// forms, so they differ, while `g1(0)` and `g2(0)` both reduce to `c()`.
#[test]
fn k_equality_of_items_from_sorts_sharing_a_subsort_is_kept() {
    const SOURCE: &str = r#"
module KEQ-ANYW-SYNTAX
  syntax Stmt ::= "anyw" | "anywsame"
endmodule
module KEQ-ANYW
  imports KEQ-ANYW-SYNTAX
  imports K-EQUAL
  imports BOOL
  imports INT
  configuration <k> $PGM:Stmt </k>
  syntax KItem ::= okb(Bool) [symbol(okb)]
  syntax S3 ::= c()
  syntax S1 ::= S3 | g1(Int)
  syntax S2 ::= S3 | g2(Int)
  rule g1(0) => c() [anywhere]
  rule g2(0) => c() [anywhere]
  rule <k> anyw => okb(g1(1) ==K g2(1)) ...</k>
  rule <k> anywsame => okb(g1(0) ==K g2(0)) ...</k>
endmodule
"#;
    assert_ends_in_okb(SOURCE, "KEQ-ANYW", "anyw", false);
    assert_ends_in_okb(SOURCE, "KEQ-ANYW", "anywsame", true);
}

/// A user function hooked `KEQUAL.eq` on a sort other than `K` compares its operands as values
/// of that sort: constructor terms by freeness and injection, `Int` operands as numbers.
#[test]
fn a_user_symbol_hooked_kequal_is_decided_on_its_own_sort() {
    const SOURCE: &str = r#"
module KEQ-USER-SYNTAX
  imports INT-SYNTAX
  syntax Stmt ::= "usame" | "udiff" | "usub" | "uint" | "uone"
endmodule
module KEQ-USER
  imports KEQ-USER-SYNTAX
  imports K-EQUAL
  imports BOOL
  imports INT
  configuration <k> $PGM:Stmt </k>
  syntax KItem ::= okb(Bool) [symbol(okb)]
  syntax Bar ::= z()
  syntax Foo ::= Bar | x() | y(Int)
  syntax Bool ::= Foo "eqf" Foo [function, total, hook(KEQUAL.eq)]
  syntax Bool ::= Int "eqi" Int [function, total, hook(KEQUAL.eq)]
  rule <k> usame => okb(y(1) eqf y(1)) ...</k>
  rule <k> udiff => okb(x() eqf y(1)) ...</k>
  rule <k> usub => okb(z() eqf x()) ...</k>
  rule <k> uint => okb(01 eqi 1) ...</k>
  rule <k> uone => okb(1 eqi 1) ...</k>
endmodule
"#;
    for (program, expected) in [
        ("usame", true),
        ("udiff", false),
        ("usub", false),
        ("uint", true),
        ("uone", true),
    ] {
        assert_ends_in_okb(SOURCE, "KEQ-USER", program, expected);
    }
}

/// A user function hooked `KEQUAL.eq` or `KEQUAL.ne` whose two operands have different sorts is
/// not decided: `z() eqfb z()` compares `inj{Bar, Foo}(z())` with `z()`, two spellings of one
/// value, so a comparison of the terms would give a wrong `false`. Each run halts on the
/// unevaluated hook, as for any constructor-like application without a value.
#[test]
fn a_user_symbol_hooked_kequal_on_two_sorts_is_left_unevaluated() {
    const SOURCE: &str = r#"
module KEQ-MIX-SYNTAX
  syntax Stmt ::= "mixsub" | "mixsubne" | "mixkitem" | "mixdiff"
endmodule
module KEQ-MIX
  imports KEQ-MIX-SYNTAX
  imports K-EQUAL
  imports BOOL
  configuration <k> $PGM:Stmt </k>
  syntax KItem ::= okb(Bool) [symbol(okb)] | a()
  syntax Bar ::= z()
  syntax Foo ::= Bar | x()
  syntax Bool ::= Foo "eqfb" Bar [function, total, hook(KEQUAL.eq)]
  syntax Bool ::= Foo "nefb" Bar [function, total, hook(KEQUAL.ne)]
  syntax Bool ::= KItem "eqik" K [function, total, hook(KEQUAL.eq)]
  rule <k> mixsub => okb(z() eqfb z()) ...</k>
  rule <k> mixsubne => okb(z() nefb z()) ...</k>
  rule <k> mixkitem => okb(a() eqik a()) ...</k>
  rule <k> mixdiff => okb(x() eqfb z()) ...</k>
endmodule
"#;
    for (program, hook) in [
        ("mixsub", "KEQUAL.eq"),
        ("mixsubne", "KEQUAL.ne"),
        ("mixkitem", "KEQUAL.eq"),
        ("mixdiff", "KEQUAL.eq"),
    ] {
        let compiled = compile(SOURCE, "KEQ-MIX", "KEQ-MIX-SYNTAX", "Stmt", program);
        let result = execute(&compiled, "KEQ-MIX", Some(3));
        let [leaf] = result.leaves.as_slice() else {
            panic!("{program}: {result:#?}");
        };
        assert_eq!(leaf.reason, HaltReasonOutput::UnsupportedHook, "{program}");
        let detail = leaf.detail.as_deref().unwrap_or_default();
        assert!(
            detail.contains(&format!(
                "unsupported hook '{hook}' on constructor-like arguments"
            )),
            "{program}: {detail}"
        );
        let [state] = text(&result).try_into().unwrap();
        assert!(!state.contains(r#"\dv{SortBool{}}"#), "{program}: {state}");
    }
}

/// Two paths of a state-set run end in the one configuration `c`: `start => c`, and
/// `start => norm(a)`, where `norm(a)` evaluates to `c` on a condition whose simplification
/// exhausts the request's budget of 3 (`g(X) => g(g(X))` never ends), so only that path reports
/// the exhaustion and the rule decided on its unsimplified condition. The state-set result reports
/// `c` once, carrying both diagnostics in either rule declaration order, so it is
/// diagnostic-free exactly when the path-set run of the same request is.
#[test]
fn a_state_set_leaf_lists_the_diagnostics_of_every_path_merged_into_it() {
    use k_rust::backend::{BudgetSubjectOutput, ResultModalityOutput};

    for rules in [
        ["rule start => c", "rule start => norm(a)"],
        ["rule start => norm(a)", "rule start => c"],
    ] {
        let source = format!(
            r#"
module MERGE-DIAGNOSTICS
  imports INT
  imports K-EQUAL
  syntax Pgm ::= "start" | "c" | "a" | norm(Pgm) [function]
  syntax Int ::= g(Int) [function, total]
  rule g(X) => g(g(X)) [simplification]
  rule norm(_) => c requires {{g(0) #Equals g(0)}}
  {}
  {}
endmodule
"#,
            rules[0], rules[1]
        );
        let compiled = compile(
            &source,
            "MERGE-DIAGNOSTICS",
            "MERGE-DIAGNOSTICS",
            "Pgm",
            "start",
        );
        let mut backend =
            Backend::new(&compiled.kore, "MERGE-DIAGNOSTICS", BackendOptions::DEFAULT).unwrap();
        let mut run = |result_modality| {
            backend
                .execute_kore(ExecuteRequest {
                    max_simplification_iterations: 3,
                    result_modality,
                    ..ExecuteRequest::new(compiled.initial.clone())
                })
                .unwrap()
        };
        let exhausted = |leaf: &k_rust::backend::KoreExecutionLeaf| {
            let budget = leaf.diagnostics.iter().any(|diagnostic| {
                matches!(
                    diagnostic,
                    BackendDiagnosticOutput::SimplificationBudgetExhausted {
                        limit: 3,
                        subject: BudgetSubjectOutput::Predicates,
                    }
                )
            });
            let condition = leaf.diagnostics.iter().any(|diagnostic| {
                matches!(
                    diagnostic,
                    BackendDiagnosticOutput::RuleConditionUnsimplified { limit: 3, .. }
                )
            });
            assert_eq!(
                leaf.diagnostics.len(),
                usize::from(budget) + usize::from(condition)
            );
            budget && condition
        };

        let state_set = run(ResultModalityOutput::StateSet);
        let [leaf] = state_set.leaves.as_slice() else {
            panic!("{rules:?}: expected one state-set leaf: {state_set:#?}");
        };
        assert_eq!(leaf.reason, HaltReasonOutput::Stuck, "{rules:?}");
        assert!(text(&state_set)[0].contains("Lblc'"), "{rules:?}");
        assert!(exhausted(leaf), "{rules:?}: {:?}", leaf.diagnostics);

        let path_set = run(ResultModalityOutput::PathSet);
        let [state] = text(&state_set).try_into().unwrap();
        assert_eq!(text(&path_set), [state.clone(), state], "{rules:?}");
        let mut diagnosed = path_set.leaves.iter().map(exhausted).collect::<Vec<_>>();
        diagnosed.sort();
        assert_eq!(diagnosed, [false, true], "{rules:?}");
    }
}

/// The work budget through the facade: `maxWork` is read from a JSON request, every result
/// reports `work`, and a budgeted run that has not ended stops after that many states with one
/// `work-bound` leaf, its last.
#[test]
fn a_work_budget_stops_a_run_after_that_many_states_with_one_work_bound_leaf() {
    const SOURCE: &str = r#"
module LOOP
  imports INT
  syntax Pgm ::= loop(Int) | done(Int)
  rule loop(N) => loop(N +Int 1)
endmodule
"#;
    let compiled = compile(SOURCE, "LOOP", "LOOP", "Pgm", "loop(0)");
    let mut backend = Backend::new(&compiled.kore, "LOOP", BackendOptions::DEFAULT).unwrap();

    let budgeted = backend
        .execute_kore(ExecuteRequest {
            max_work: Some(5),
            ..ExecuteRequest::new(compiled.initial.clone())
        })
        .unwrap();
    assert_eq!(budgeted.work, 5);
    // Every visited `loop` state is stepped; the state the budget stopped at is not.
    assert_eq!(budgeted.expanded, 5);
    let reasons = budgeted
        .leaves
        .iter()
        .map(|leaf| leaf.reason)
        .collect::<Vec<_>>();
    assert_eq!(reasons, vec![HaltReasonOutput::WorkBound]);

    let request = serde_json::from_value::<ExecuteRequest>(serde_json::json!({
        "state": codec::to_value(&compiled.initial).unwrap(),
        "maxWork": 5,
    }))
    .unwrap();
    assert_eq!(request.max_work, Some(5));
    let output: serde_json::Value =
        serde_json::from_str(&backend.execute_json(request).unwrap()).unwrap();
    assert_eq!(output["work"], 5);
    assert_eq!(output["expanded"], 5);
    assert_eq!(output["leaves"][0]["reason"], "work-bound");

    let finished = compile(SOURCE, "LOOP", "LOOP", "Pgm", "done(0)");
    let mut backend = Backend::new(&finished.kore, "LOOP", BackendOptions::DEFAULT).unwrap();
    let unbounded = backend
        .execute_kore(ExecuteRequest::new(finished.initial.clone()))
        .unwrap();
    assert_eq!(unbounded.work, 1);
    assert_eq!(unbounded.expanded, 1, "the stuck state's step answered");
    assert_eq!(unbounded.leaves[0].reason, HaltReasonOutput::Stuck);
}

/// A branching pair (`start(I)` steps to `left()` and to `right()`) and an undefined step
/// (`half(0)` divides by zero), whose `trivial` leaf names the rule of the step that is
/// undefined. And a two-step chain (`gf(0)` to `gd(0)` to `wrap(dv(0))`) whose last rule
/// `preserves-definedness`: only the successor's normalization finds its result undefined, so
/// the step is undefined on `gd(0)`, whose `trivial` leaf at depth 1 names the rule that step
/// applied.
const TRACES: &str = r#"
module TRACES
  imports INT
  syntax KItem ::= start(Int) | half(Int) | val(Int) | left() | right() | done()
                 | gf(Int) | gd(Int) | wrap(Int)
  syntax Int ::= dv(Int) [function]
  configuration <k> $PGM:KItem </k>
  rule [to-left]:  <k> start(I) => left() </k> requires I >Int 0
  rule [to-right]: <k> start(I) => right() </k> requires I >Int 0
  rule [to-half]:  <k> left() => half(0) </k>
  rule [half]:     <k> half(I) => val(10 /Int I) </k>
  rule [to-done]:  <k> right() => done() </k>
  rule dv(I) => 10 /Int I
  rule [gf]:       <k> gf(I) => gd(I) </k>
  rule [gd]:       <k> gd(I) => wrap(dv(I)) </k> [preserves-definedness]
endmodule
"#;

/// The leaves of `result` as JSON, each without its `trace`, and whether every trace is empty.
fn leaves_without_traces(result: &KoreExecutionResult) -> (Vec<serde_json::Value>, bool) {
    let mut all_empty = true;
    let leaves = result
        .leaves
        .iter()
        .map(|leaf| {
            let mut leaf = serde_json::to_value(leaf).unwrap();
            let trace = leaf.as_object_mut().unwrap().remove("trace").unwrap();
            all_empty &= trace.as_array().unwrap().is_empty();
            leaf
        })
        .collect();
    (leaves, all_empty)
}

/// A request that asks for no traces gets the same leaves, with every field but `trace` equal
/// (each `trivial` leaf still names its rule, also one found undefined only after its step), and
/// empty traces; so does an observed run, whose branch identities and observations are fields
/// of its leaves.
#[test]
fn an_execution_without_traces_keeps_the_halt_metadata() {
    use k_rust::backend::{ObservedRequest, ResultModalityOutput};

    for (program, rule, depth) in [("start(1)", "TRACES.half", 2), ("gf(0)", "TRACES.gd", 1)] {
        let compiled = compile(TRACES, "TRACES", "TRACES", "KItem", program);
        let mut backend = Backend::new(&compiled.kore, "TRACES", BackendOptions::DEFAULT).unwrap();
        for modality in [
            ResultModalityOutput::StateSet,
            ResultModalityOutput::PathSet,
        ] {
            for observed in [false, true] {
                let mut run = |trace: bool| {
                    let request = ExecuteRequest {
                        result_modality: modality,
                        trace,
                        ..ExecuteRequest::new(compiled.initial.clone())
                    };
                    if observed {
                        backend.execute_observed_kore(ObservedRequest {
                            request,
                            rules: None,
                        })
                    } else {
                        backend.execute_kore(request)
                    }
                    .unwrap()
                };
                let with = run(true);
                let without = run(false);
                let (with_leaves, with_empty) = leaves_without_traces(&with);
                let (without_leaves, without_empty) = leaves_without_traces(&without);
                assert!(!with_empty, "{modality:?}, observed {observed}");
                assert!(without_empty, "{modality:?}, observed {observed}");
                assert_eq!(
                    with_leaves, without_leaves,
                    "{modality:?}, observed {observed}"
                );
                let trivial = |result: &KoreExecutionResult| {
                    let leaf = result
                        .leaves
                        .iter()
                        .find(|leaf| leaf.reason == HaltReasonOutput::Trivial)
                        .expect("the undefined step is a trivial leaf");
                    (leaf.depth, leaf.rule_label.clone(), leaf.rule_id.clone())
                };
                let (leaf_depth, label, id) = trivial(&without);
                assert_eq!(leaf_depth, depth, "{program}");
                assert_eq!(label.as_deref(), Some(rule), "{program}");
                assert!(id.is_some(), "{program}");
                assert_eq!(trivial(&with), (leaf_depth, label, id), "{program}");
            }
        }
    }
}

/// A request without `trace` asks for traces; `"trace": false` asks for none.
#[test]
fn an_execute_request_asks_for_traces_unless_it_says_otherwise() {
    let state = k_rust::kore::json::to_value(&parse_pattern("a{}()").unwrap()).unwrap();
    let request: ExecuteRequest =
        serde_json::from_value(serde_json::json!({ "state": state })).unwrap();
    assert!(request.trace);
    let request: ExecuteRequest =
        serde_json::from_value(serde_json::json!({ "state": state, "trace": false })).unwrap();
    assert!(!request.trace);
    assert!(ExecuteRequest::new(parse_pattern("a{}()").unwrap()).trace);
}

/// A rule's defining symbol is the root of its left-hand pattern, and `P #as V` denotes what `P`
/// denotes while naming the matched term, so a root alias changes no rule's role:
///
/// - `f(X) #as _V => X +Int 1` is an equation of the function `f`, so `f(1) +Int 2` evaluates
///   to 4 (a rewrite of the computation cell would leave `f(1)` unevaluated below `+Int`);
/// - `m(X) #as _T => X` is a rule of the macro production `m`, so `m` is expanded where `h`'s
///   right side applies it and where a program writes it;
/// - `pair(X, Y) #as _P => pair(Y, X) requires X >Int Y [anywhere]` is an equation of the
///   constructor `pair`, so `pair(3, 1)` becomes `pair(1, 3)`;
/// - `pair(X, Y) #as P => done(P) requires X >Int Y` is an ordinary rewrite rule, a transition
///   from the matched `pair(X, Y)`, so its right side may use the alias: `pair(3, 1)` steps to
///   `done(pair(3, 1))`.
///
/// An equation whose right side or condition uses its root alias would mention its own redex,
/// and is refused by the definition checks (`definition_checks`), so every equation here leaves
/// its alias unused.
#[test]
fn a_root_alias_leaves_a_rule_of_its_head() {
    const FUNCTION: &str = r#"
module MAIN
  imports INT
  syntax Int ::= f(Int) [function, symbol(f)]
  rule f(X) #as _V => X +Int 1
  configuration <k> f($PGM:Int) +Int 2 </k>
endmodule
"#;
    let leaves = text(&execute(
        &compile(FUNCTION, "MAIN", "MAIN", "Int", "1"),
        "MAIN",
        None,
    ));
    assert_eq!(leaves.len(), 1, "{leaves:?}");
    assert!(
        leaves[0].contains(r#"\dv{SortInt{}}("4")"#) && !leaves[0].contains("Lblf{}"),
        "{leaves:?}"
    );

    const MACRO: &str = r#"
module MAIN
  imports INT
  syntax Int ::= m(Int) [macro, symbol(m)]
  syntax Int ::= h(Int) [function, symbol(h)]
  rule h(X) => m(X) +Int 1
  rule m(X) #as _T => X
  configuration <k> $PGM:Int </k>
endmodule
"#;
    for (program, value) in [("h(1)", "2"), ("m(5)", "5")] {
        let leaves = text(&execute(
            &compile(MACRO, "MAIN", "MAIN", "Int", program),
            "MAIN",
            None,
        ));
        assert_eq!(leaves.len(), 1, "{program}: {leaves:?}");
        assert!(
            leaves[0].contains(&format!(r#"\dv{{SortInt{{}}}}("{value}")"#))
                && !leaves[0].contains("Lblm{}")
                && !leaves[0].contains("Lblh{}"),
            "{program}: {leaves:?}"
        );
    }

    const ANYWHERE_RUN: &str = r#"
module MAIN
  imports INT
  imports BOOL
  syntax Pair ::= pair(Int, Int) [symbol(pair)]
  rule pair(X, Y) #as _P => pair(Y, X) requires X >Int Y [anywhere]
  configuration <k> $PGM:Pair </k>
endmodule
"#;
    let leaves = text(&execute(
        &compile(ANYWHERE_RUN, "MAIN", "MAIN", "Pair", "pair(3, 1)"),
        "MAIN",
        None,
    ));
    assert_eq!(leaves.len(), 1, "{leaves:?}");
    assert!(
        leaves[0].contains(r#"Lblpair{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("3"))"#),
        "{leaves:?}"
    );

    const REWRITE: &str = r#"
module MAIN
  imports INT
  imports BOOL
  syntax Pair ::= pair(Int, Int) [symbol(pair)]
  syntax KItem ::= done(Pair) [symbol(done)]
  rule pair(X, Y) #as P => done(P) requires X >Int Y
  configuration <k> $PGM:Pair </k>
endmodule
"#;
    let leaves = text(&execute(
        &compile(REWRITE, "MAIN", "MAIN", "Pair", "pair(3, 1)"),
        "MAIN",
        None,
    ));
    assert_eq!(leaves.len(), 1, "{leaves:?}");
    assert!(
        leaves[0].contains(r#"Lbldone{}(Lblpair{}(\dv{SortInt{}}("3"), \dv{SortInt{}}("1")))"#),
        "{leaves:?}"
    );
}

/// A local function whose body tests a sort: `#let Y = X #in isInt(Y)` lowers to a lambda over
/// the sort predicate `isInt`, so `h(1)` rewrites to `m(true)`.
#[test]
fn a_local_function_may_test_a_sort() {
    const SOURCE: &str = r#"
module MAIN
  imports INT
  imports BOOL
  syntax KItem ::= h(K) [symbol(h)] | m(Bool) [symbol(m)]
  rule h(X) => m(#let Y = X #in isInt(Y))
  configuration <k> h($PGM:Int) </k>
endmodule
"#;
    let compiled = compile(SOURCE, "MAIN", "MAIN", "Int", "1");
    let result = execute(&compiled, "MAIN", None);
    let leaves = text(&result);
    assert_eq!(leaves.len(), 1, "{leaves:?}");
    assert!(
        leaves[0].contains(r#"Lblm{}(\dv{SortBool{}}("true"))"#),
        "{leaves:?}"
    );
}

/// A sort predicate in a local function's pattern (`isInt(X) :=K true`, `:/=K`,
/// `#let isInt(_) = X #in true`) lands on the generated equation's left-hand side below its root,
/// as `f(isInt(_)) => true` does outside a local function: the definition compiles, the backend
/// warns that the equation applies only where its argument spells the application, and the
/// lambda's application to the value the predicate computes is never evaluated.
#[test]
fn a_sort_predicate_in_a_local_function_pattern_matches_only_its_spelling() {
    const SOURCE: &str = r#"
module MAIN
  imports INT
  imports BOOL
  imports K-EQUAL
  syntax KItem ::= m2(Bool) [symbol(m2)] | wL(K) | wN(K) | wP(K) | run(Int)
  rule wL(X) => m2(isInt(X) :=K true)
  rule wN(X) => m2(isInt(X) :/=K true)
  rule wP(X) => m2(#let isInt(_) = X #in true)
  rule run(0) => wL(1)
  rule run(1) => wN(1)
  rule run(2) => wP(true)
  configuration <k> run($PGM:Int) </k>
endmodule
"#;
    for program in ["0", "1", "2"] {
        let compiled = compile(SOURCE, "MAIN", "MAIN", "Int", program);
        let syntax = k_rust::kore::parser::parse_definition(&compiled.kore).unwrap();
        let definition =
            k_rust_backend::definition::BackendDefinition::internalize(&syntax, "MAIN").unwrap();
        let warnings = k_rust::backend::execution::value_claim_warnings(&definition);
        assert_eq!(
            warnings
                .iter()
                .filter(|warning| warning
                    .contains("is applied only where its argument spells the application"))
                .count(),
            3,
            "{warnings:?}"
        );
        // The lambda is never evaluated: no leaf holds `m2` of a Boolean value. Its equation's
        // matching is undecided at the lambda's ground application, so the premise of the
        // lambda's `owise` equation (`\bottom` elsewhere) is undecided there too: the run stops
        // at that application (`undecided-premise`) instead of keeping it as a value.
        let result = execute(&compiled, "MAIN", None);
        let leaves = text(&result);
        assert!(
            leaves
                .iter()
                .all(|leaf| !leaf.contains(r"Lblm2{}(\dv{SortBool{}}")),
            "{program}: {leaves:?}"
        );
        assert!(
            !result.leaves.is_empty()
                && result.leaves.iter().all(|leaf| matches!(
                    leaf.cause,
                    Some(k_rust::backend::SearchFailureOutput::UndecidedPremise { .. })
                )),
            "{program}: {result:?}"
        );
    }
}

/// IMP lesson 4 of the K tutorial (`pl-tutorial/1_k/2_imp/lesson_4/imp.k`), with
/// `requires "domains.md"`: `+` and `/` are `strict`, so each evaluates its two arguments in either
/// order, and the two orders meet on one configuration at one depth.
const STRICT_IMP: &str = r#"requires "domains.md"

module IMP-SYNTAX
  imports DOMAINS-SYNTAX
  syntax AExp  ::= Int | Id
                 | "-" Int
                 | AExp "/" AExp              [left, strict]
                 | "(" AExp ")"               [bracket]
                 > AExp "+" AExp              [left, strict]
  syntax BExp  ::= Bool
                 | AExp "<=" AExp             [seqstrict]
                 | "!" BExp                   [strict]
                 | "(" BExp ")"               [bracket]
                 > BExp "&&" BExp             [left, strict(1)]
  syntax Block ::= "{" "}"
                 | "{" Stmt "}"
  syntax Stmt  ::= Block
                 | Id "=" AExp ";"            [strict(2)]
                 | "if" "(" BExp ")"
                   Block "else" Block         [strict(1)]
                 | "while" "(" BExp ")" Block
                 > Stmt Stmt                  [left]
  syntax Pgm ::= "int" Ids ";" Stmt
  syntax Ids ::= List{Id,","}
endmodule


module IMP
  imports IMP-SYNTAX
  imports DOMAINS
  syntax KResult ::= Int | Bool

  configuration <T color="yellow">
                  <k color="green"> $PGM:Pgm </k>
                  <state color="red"> .Map </state>
                </T>

// AExp
  rule <k> X:Id => I ...</k> <state>... X |-> I ...</state>
  rule I1 / I2 => I1 /Int I2  requires I2 =/=Int 0
  rule I1 + I2 => I1 +Int I2
  rule - I1 => 0 -Int I1
// BExp
  rule I1 <= I2 => I1 <=Int I2
  rule ! T => notBool T
  rule true && B => B
  rule false && _ => false
// Block
  rule {} => .K
  rule {S} => S
// Stmt
  rule <k> X = I:Int; => .K ...</k> <state>... X |-> (_ => I) ...</state>
  rule S1:Stmt S2:Stmt => S1 ~> S2
  rule if (true)  S else _ => S
  rule if (false) _ else S => S
  rule while (B) S => if (B) {S while (B) S} else {}
// Pgm
  rule <k> int (X,Xs => Xs);_ </k> <state> Rho:Map (.Map => X|->0) </state>
    requires notBool (X in keys(Rho))
  rule int .Ids; S => S

// verification ids
  syntax Id ::= "n"     [token]
              | "sum"   [token]
endmodule
"#;

/// `sum` of the tutorial: `n` iterations, each evaluating `sum + n` and `n + -1`.
fn strict_imp_sum(n: u64) -> String {
    format!(
        "int n, sum;\nn = {n};\nsum = 0;\nwhile (!(n <= 0)) {{\n  sum = sum + n;\n  n = n + -1;\n}}\n"
    )
}

/// A state-set run expands each distinct state of a depth once. On the strict IMP loop each
/// iteration has two strict diamonds (`sum + n`, `n + -1`), whose two evaluation orders meet on
/// one configuration at one depth: the run merges one arrival per diamond, so its steps grow by
/// a constant per iteration, where exploring both orders to the end quadruples them. The
/// constant itself depends on the compilation and is not pinned. Under `PathSet` every order is
/// still a path of its own.
#[test]
fn a_state_set_run_of_a_strict_loop_is_linear_in_its_iterations() {
    use k_rust::backend::ResultModalityOutput;
    use k_rust_kore::measure::{Counter, snapshot};

    let run = |n: u64, result_modality| {
        let compiled = compile(STRICT_IMP, "IMP", "IMP-SYNTAX", "Pgm", &strict_imp_sum(n));
        let mut backend = Backend::new(&compiled.kore, "IMP", BackendOptions::DEFAULT).unwrap();
        let before = snapshot();
        let result = backend
            .execute_kore(ExecuteRequest {
                result_modality,
                ..ExecuteRequest::new(compiled.initial.clone())
            })
            .unwrap();
        let delta = snapshot().delta(&before);
        (
            result,
            delta.get(Counter::RewriteSteps),
            delta.get(Counter::ExecutionStatesMerged),
        )
    };

    let mut steps = Vec::new();
    for n in 1..=10 {
        let (result, rewrite_steps, merged) = run(n, ResultModalityOutput::StateSet);
        let [leaf] = result.leaves.as_slice() else {
            panic!("n = {n}: expected one leaf: {result:#?}");
        };
        assert_eq!(leaf.reason, HaltReasonOutput::Stuck, "n = {n}");
        assert_eq!(
            merged,
            2 * n,
            "n = {n}: one merged arrival per strict diamond"
        );
        steps.push(rewrite_steps);
    }
    let per_iteration = steps[1] - steps[0];
    assert!(
        steps
            .windows(2)
            .all(|pair| pair[1] - pair[0] == per_iteration),
        "steps for n = 1..10: {steps:?}"
    );
    assert!(steps[9] < 10 * steps[0], "steps for n = 1..10: {steps:?}");

    let (result, _, merged) = run(100, ResultModalityOutput::StateSet);
    assert_eq!(merged, 200);
    let [state] = text(&result).try_into().unwrap();
    // `n |-> 0` and `sum |-> 5050` are the only integers of the final configuration.
    let integers = state
        .split(r#"\dv{SortInt{}}(""#)
        .skip(1)
        .map(|rest| rest.split('"').next().unwrap())
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(integers, ["0", "5050"].into(), "{state}");

    for (n, paths) in [(1, 4), (2, 16), (3, 64)] {
        let (result, _, merged) = run(n, ResultModalityOutput::PathSet);
        assert_eq!(merged, 0, "n = {n}");
        assert_eq!(result.leaves.len(), paths, "n = {n}");
        assert!(
            result
                .leaves
                .iter()
                .all(|leaf| leaf.reason == HaltReasonOutput::Stuck),
            "n = {n}"
        );
    }
}

/// The undecided-answer count: `go` steps to `try(?X, ?Y, ?Z)` over symbolic integers, and
/// `try` to `found` where `X^3 + Y^3 + Z^3 = 33` with `X > 0`, a nonlinear condition no solver
/// decides in practice (its least solution has 16-digit integers); `sign` steps to `pos` or
/// `nonpos` on the sign of a symbolic integer, which a solver decides; `done` takes no step.
const SMT_UNKNOWNS: &str = r#"
module SMT-UNKNOWNS
  imports INT
  imports BOOL
  syntax Pgm ::= "go" | try(Int, Int, Int) | "found" | "sign" | at(Int) | "pos" | "nonpos" | "done"
  rule go => try(?_X:Int, ?_Y:Int, ?_Z:Int)
  rule try(X, Y, Z) => found
    requires X *Int X *Int X +Int Y *Int Y *Int Y +Int Z *Int Z *Int Z ==Int 33
     andBool X >Int 0
  rule sign => at(?_N:Int)
  rule at(N) => pos requires N >Int 0
  rule at(N) => nonpos requires N <=Int 0
endmodule
"#;

fn smt_unknowns_run(
    backend: &mut Backend,
    initial: &Pattern,
) -> (KoreExecutionResult, serde_json::Value) {
    let result = backend
        .execute_kore(ExecuteRequest::new(initial.clone()))
        .unwrap();
    let json = serde_json::from_str(
        &backend
            .execute_json(ExecuteRequest::new(initial.clone()))
            .unwrap(),
    )
    .unwrap();
    (result, json)
}

/// A run that never asks the solver counts no undecided answer, and its JSON has no
/// `smtUnknowns` member; in the portable build, which runs no solver, the nonlinear request
/// counts none either (its step is indeterminate there, whatever the time).
#[test]
fn a_run_that_receives_no_undecided_answer_reports_no_smt_unknowns() {
    let concrete = compile(SMT_UNKNOWNS, "SMT-UNKNOWNS", "SMT-UNKNOWNS", "Pgm", "done");
    let mut backend =
        Backend::new(&concrete.kore, "SMT-UNKNOWNS", BackendOptions::DEFAULT).unwrap();
    assert!(backend.capabilities().smt_unknowns);
    let (result, json) = smt_unknowns_run(&mut backend, &concrete.initial);
    assert_eq!(result.smt_unknowns, 0);
    assert!(json.get("smtUnknowns").is_none(), "{json}");

    #[cfg(not(feature = "z3-inference"))]
    {
        let nonlinear = compile(SMT_UNKNOWNS, "SMT-UNKNOWNS", "SMT-UNKNOWNS", "Pgm", "go");
        let (result, json) = smt_unknowns_run(&mut backend, &nonlinear.initial);
        assert_eq!(result.smt_unknowns, 0);
        assert!(json.get("smtUnknowns").is_none(), "{json}");
    }
}

/// With 150,000 resource units and no retry, Z3 leaves the nonlinear condition undecided, and the
/// run counts it. The prelude check runs only the first time a query answers `unsat`; no query of
/// this run does, and the backend is built for this test alone, so an undecided prelude check (a
/// `SolverPrelude` error) cannot reach it from another request.
#[cfg(feature = "z3-inference")]
#[test]
fn a_run_that_receives_an_undecided_answer_counts_it() {
    let compiled = compile(SMT_UNKNOWNS, "SMT-UNKNOWNS", "SMT-UNKNOWNS", "Pgm", "go");
    let mut backend = Backend::new(
        &compiled.kore,
        "SMT-UNKNOWNS",
        BackendOptions {
            smt_budget: k_rust::backend::SmtBudget::Units(
                std::num::NonZeroU32::new(150_000).unwrap(),
            ),
            smt_retry_limit: 0,
        },
    )
    .unwrap();
    let (result, json) = smt_unknowns_run(&mut backend, &compiled.initial);
    // The two counts come from two runs, and no clock bounds their queries, so they are equal.
    assert!(result.smt_unknowns > 0, "{json}");
    assert_eq!(
        json["smtUnknowns"].as_u64(),
        u64::try_from(result.smt_unknowns).ok(),
        "{json}"
    );
}

/// A run whose every solver answer is decided counts none, and it gives one result: twice on one
/// `Backend`, whose cache then answers the second run, and once on a fresh one.
#[cfg(feature = "z3-inference")]
#[test]
fn a_run_whose_answers_are_all_decided_gives_one_result_on_any_backend() {
    let compiled = compile(SMT_UNKNOWNS, "SMT-UNKNOWNS", "SMT-UNKNOWNS", "Pgm", "sign");
    let mut reused = Backend::new(&compiled.kore, "SMT-UNKNOWNS", BackendOptions::DEFAULT).unwrap();
    let mut fresh = Backend::new(&compiled.kore, "SMT-UNKNOWNS", BackendOptions::DEFAULT).unwrap();
    let request = || ExecuteRequest::new(compiled.initial.clone());
    let texts = [
        reused.execute_json(request()).unwrap(),
        reused.execute_json(request()).unwrap(),
        fresh.execute_json(request()).unwrap(),
    ];
    for text in &texts {
        let json: serde_json::Value = serde_json::from_str(text).unwrap();
        assert!(json.get("smtUnknowns").is_none(), "{json}");
        assert_eq!(json["leaves"].as_array().unwrap().len(), 2, "{json}");
    }
    assert_eq!(texts[0], texts[1]);
    assert_eq!(texts[0], texts[2]);
    assert_eq!(reused.execute_kore(request()).unwrap().smt_unknowns, 0);
}

/// A context alias's variables are its own. Strictness resolution places the production's
/// arguments (`K0`, `K1`, ...) beside the alias's variables, so an alias variable spelled like
/// one of them must stay a variable of its own: `<s> K0 </s>` matches any store, as `<s> S </s>`
/// does, and `1 + (2 + 3)` heats both sides and gives 6 whatever the alias calls its variable.
#[test]
fn a_context_alias_variable_spelled_like_a_strictness_variable_is_its_own() {
    let run = |variable: &str| {
        let source = format!(
            "module CTXK0\n  imports INT\n  imports BOOL\n  syntax Exp ::= Int | \"(\" Exp \")\" [bracket] | Exp \"+\" Exp [seqstrict(c)]\n  syntax KResult ::= Int\n  configuration <k> $PGM:Exp </k> <s> 0 </s>\n  context alias [c]: <k> HERE ... </k> <s> {variable} </s>\n  rule <k> I1:Int + I2:Int => I1 +Int I2 ... </k>\nendmodule\n"
        );
        let compiled = compile(&source, "CTXK0", "CTXK0", "Exp", "1 + (2 + 3)");
        let result = execute(&compiled, "CTXK0", Some(40));
        (
            result
                .leaves
                .iter()
                .map(|leaf| leaf.reason)
                .collect::<Vec<_>>(),
            text(&result),
        )
    };
    let (reasons, states) = run("S");
    assert_eq!(reasons, [HaltReasonOutput::Stuck], "{states:?}");
    let [state] = states.as_slice() else {
        panic!("one leaf: {states:?}")
    };
    assert!(
        state.contains(r#"kseq{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("6")), dotk{}())"#),
        "{state}"
    );
    for variable in ["K0", "K1", "K2", "HOLE0"] {
        assert_eq!(
            run(variable),
            (reasons.clone(), states.clone()),
            "{variable}"
        );
    }
}

/// The leaves of running `program` on `rules` over `go`/`done` (module `BOUND`), as printed
/// states.
fn bound_name_run(header: &str, rules: &str, program: &str) -> Vec<String> {
    let source = format!(
        "module BOUND\n  imports INT\n  imports BOOL\n{header}  configuration <k> $PGM:KItem </k>\n{rules}endmodule\n"
    );
    let compiled = compile(&source, "BOUND", "BOUND", "KItem", program);
    text(&execute(&compiled, "BOUND", Some(20)))
}

/// Whether the one leaf of `leaves` has a `<k>` cell holding `label(value)` alone, for a
/// constructor `label` of the module and an integer `value` (printed KORE).
fn ends_in(leaves: &[String], label: &str, value: &str) -> bool {
    matches!(leaves, [leaf] if leaf.contains(&format!("kseq{{}}(Lbl{label}'"))
        && leaf.contains(&format!("(\\dv{{SortInt{{}}}}(\"{value}\")), dotk{{}}())")))
}

/// Run `program` on the rules `rules(binder)` for the binder spelled `shadowing` (a name of the
/// rule's other variables) and spelled `apart`: both spellings give the same leaves, and, where
/// the build decides the condition's quantifier (Z3), the one leaf holds `label(value)`. The
/// portable build decides no SMT query, so its run stops undecided at the first step, alike for
/// both spellings.
fn assert_bound_name_runs(
    header: &str,
    rules: impl Fn(&str) -> String,
    [shadowing, apart]: [&str; 2],
    program: &str,
    (label, value): (&str, &str),
) {
    let leaves = bound_name_run(header, &rules(shadowing), program);
    let renamed = bound_name_run(header, &rules(apart), program);
    assert_eq!(leaves, renamed, "{program}: {shadowing} against {apart}");
    if cfg!(feature = "z3-inference") {
        assert!(ends_in(&leaves, label, value), "{program}: {leaves:?}");
    }
}

/// A macro is textual substitution of its arguments for its parameters, and a quantifier in a
/// macro's right side binds its own variable: `m(N, M) => #Exists M . ({N #Equals M} #And {M
/// #Equals 0})` states, at `m(X, X)`, that some value equals both X and 0, which holds at X = 0
/// only. So `go(3)` is stuck and `go(0)` gives `done(0)`, as with the binder spelled `B`; and
/// `m(X, 5)`, where the parameter `M` receives a value, still binds a variable.
#[test]
fn a_macro_binder_spelled_like_a_parameter_binds_its_own_variable() {
    let header = "  syntax KItem ::= go(Int) | done(Int)\n  syntax Bool ::= m(Int, Int) [macro]\n";
    let twice = |binder: &str| {
        format!(
            "  rule m(N, M) => #Exists {binder}:Int . ({{N #Equals {binder}}} #And {{{binder} #Equals 0}})\n  rule <k> go(X) => done(X) ... </k> requires m(X, X)\n"
        )
    };
    assert_bound_name_runs(header, twice, ["M", "B"], "go(3)", ("go", "3"));
    assert_bound_name_runs(header, twice, ["M", "B"], "go(0)", ("done", "0"));
    let literal = |binder: &str| {
        format!(
            "  rule m(N, M) => #Exists {binder}:Int . {{N #Equals {binder}}}\n  rule <k> go(X) => done(X) ... </k> requires m(X, 5)\n"
        )
    };
    assert_bound_name_runs(header, literal, ["M", "B"], "go(3)", ("done", "3"));
}

/// A macro is textual substitution: a `?` variable of a macro's right side that no parameter
/// receives is an existential variable of the macro's text, so at each use it is a fresh
/// existential variable of the using sentence, with its sigil. The three macros below are each
/// used in a rule's condition, where a `?` variable occurs in the condition alone and so is
/// quantified existentially inside it, and each runs alike whatever the existential is called.
/// - `m(N) => (#Exists ?B . {?B #Equals N}) #And {?Y #Equals N}`, the BIND/A4 rebase's probe:
///   some value equals X, so `go(3)` gives `done(3)`.
/// - `s(N) => {?Y #Equals N +Int 1}` used twice, `requires s(X) #And s(X +Int 1)`: each use has
///   its own existential (one variable for both would equal X + 1 and X + 2 at once), so `go(3)`
///   gives `done(3)`.
/// - `b(N) => #Exists ?Y . {?Y #Equals N}`, whose `?Y` its own quantifier binds: `go(3)` gives
///   `done(3)`.
#[test]
fn a_macro_existential_is_a_fresh_existential_at_each_use() {
    let header = |name: &str| {
        format!("  syntax KItem ::= go(Int) | done(Int)\n  syntax Bool ::= {name}(Int) [macro]\n")
    };
    let probe = |name: &str| {
        format!(
            "  rule m(N) => (#Exists ?B:Int . {{?B #Equals N}}) #And {{{name} #Equals N}}\n  rule <k> go(X) => done(X) ... </k> requires m(X)\n"
        )
    };
    assert_bound_name_runs(&header("m"), probe, ["?Y", "?W"], "go(3)", ("done", "3"));
    let twice = |name: &str| {
        format!(
            "  rule s(N) => {{{name} #Equals N +Int 1}}\n  rule <k> go(X) => done(X) ... </k> requires s(X) #And s(X +Int 1)\n"
        )
    };
    assert_bound_name_runs(&header("s"), twice, ["?Y", "?W"], "go(3)", ("done", "3"));
    let bound = |name: &str| {
        format!(
            "  rule b(N) => #Exists {name}:Int . {{{name} #Equals N}}\n  rule <k> go(X) => done(X) ... </k> requires b(X)\n"
        )
    };
    assert_bound_name_runs(&header("b"), bound, ["?Y", "?W"], "go(3)", ("done", "3"));
}

/// A quantifier in a condition binds its variable in its body only, so `#Exists X . {s(X)
/// #Equals s(2)}` holds whatever the left side's `X` is: `go(s(3))` gives `done(3)`, as with the
/// bound variable spelled `Z`. The left side's `s(X)` and the condition's `s(X)` are different
/// terms, so no compilation step may share one for the other.
#[test]
fn a_condition_binder_spelled_like_a_left_side_variable_binds_its_own_variable() {
    let header = "  syntax Wrap ::= s(Int)\n  syntax KItem ::= go(Wrap) | done(Int)\n";
    let rules = |binder: &str| {
        format!(
            "  rule <k> go(s(X)) => done(X) ... </k> requires #Exists {binder}:Int . {{s({binder}) #Equals s(2)}}\n"
        )
    };
    assert_bound_name_runs(header, rules, ["X", "Z"], "go(s(3))", ("done", "3"));
}

/// A binder spelled like a left-side variable of another sort is a variable of its own, with its
/// own sort: `go(X:Int) ... requires #Exists X:Bool . {X #Equals true}` compiles, and `go(3)`
/// gives `done(3)`, as with the binder spelled `B`.
#[test]
fn a_binder_spelled_like_a_variable_of_another_sort_has_its_own_sort() {
    let header = "  syntax KItem ::= go(Int) | done(Int)\n";
    let rules = |binder: &str| {
        format!(
            "  rule <k> go(X:Int) => done(X) ... </k> requires #Exists {binder}:Bool . {{{binder} #Equals true}}\n"
        )
    };
    assert_bound_name_runs(header, rules, ["X", "B"], "go(3)", ("done", "3"));
}

/// The `UNIQUE_ID` of the axiom labelled `label` in `kore`.
fn unique_id_of(kore: &str, label: &str) -> String {
    let needle = format!("label{{}}(\"{label}\")");
    let axiom = kore
        .split("axiom{")
        .find(|axiom| axiom.contains(&needle))
        .unwrap_or_else(|| panic!("no axiom labelled {label}"));
    let start = axiom
        .find("UNIQUE'Unds'ID{}(\"")
        .unwrap_or_else(|| panic!("axiom {label} has no UNIQUE_ID"))
        + "UNIQUE'Unds'ID{}(\"".len();
    axiom[start..start + 64].to_owned()
}

/// A rule's `UNIQUE_ID` names the rule up to the renaming of its variables: a condition binder
/// that shadows the left side's variable is a variable of its own, so the rule and its
/// alpha-variant with the binder renamed apart have one identifier.
#[test]
fn a_shadowing_binder_leaves_the_rule_identifier_alpha_invariant() {
    let id = |binder: &str| {
        let source = format!(
            "module BOUND\n  imports INT\n  imports BOOL\n  syntax KItem ::= go(Int) | done(Int)\n  configuration <k> $PGM:KItem </k>\n  rule [p]: <k> go(Y) => done(Y) ... </k> requires #Exists {binder}:Int . {{{binder} #Equals 5}}\nendmodule\n"
        );
        unique_id_of(
            &compile(&source, "BOUND", "BOUND", "KItem", "go(3)").kore,
            "BOUND.p",
        )
    };
    assert_eq!(id("Y"), id("Z"));
}

/// INT8 (the claims' reading of sorts with no normal form): the simplifier's normal-form
/// certificate also marks an application of an overloaded declared partial function, `g(a)`
/// here (`g` partial with no equation, in `Sub`, which only `g` produces, so `Sub` has no normal
/// form), and the anywhere head `h` above it is then certified, so `h(g(a)) ==K d` is decided.
/// The mark is no claim that `g(a)` is a normal form: `g(a)` is not ceil-free, so the step splits
/// on its definedness, and the decision, which erases `g(a)`, holds only under the constraint
/// `\ceil(g(a))`, which the normal-form model, where the stuck partial application is
/// `\bottom`, makes vacuous. Without the overload `g(a)` is unmarked and the equality stays
/// undecided.
#[test]
fn a_marked_overloaded_partial_argument_leaves_its_definedness_on_the_decision() {
    const SOURCE: &str = r#"
module OV-SYNTAX
  imports INT-SYNTAX
  syntax A ::= "a"
  syntax A2 ::= A | "a2"
  syntax Sub ::= g(A) [function, overload(g)]
  syntax Sup ::= Sub | "c"
  syntax Sup ::= g(A2) [function, overload(g)]
  syntax H ::= h(Sup) | "d"
  syntax Pgm ::= go(Int)
endmodule
module OV
  imports OV-SYNTAX
  imports INT
  imports BOOL
  imports K-EQUAL
  rule h(c) => d [anywhere]
  configuration <k> $PGM:Pgm </k> <s> .K </s>
  rule <k> go(_) => .K </k> <s> _ => h(g(a)) ==K d </s>
endmodule
"#;
    let overloaded = compile(SOURCE, "OV", "OV-SYNTAX", "Pgm", "go(0)");
    // The step splits on the definedness of `g(a)`: where it is defined the equality is
    // `false`, where it is not the configuration takes no step.
    let leaves = text(&execute(&overloaded, "OV", None));
    let decided = |leaf: &String| leaf.contains(r#"\dv{SortBool{}}("false")"#);
    assert_eq!(leaves.len(), 2, "{leaves:?}");
    assert!(
        leaves.iter().all(|leaf| leaf.contains(r"\ceil{SortSub{}")),
        "{leaves:?}"
    );
    assert!(
        leaves
            .iter()
            .all(|leaf| decided(leaf) != leaf.contains(r"\not{SortGeneratedTopCell{}}(\ceil")),
        "{leaves:?}"
    );
    assert_eq!(leaves.iter().filter(|leaf| decided(leaf)).count(), 1);
    let plain_source = SOURCE
        .replace(" [function, overload(g)]", " [function]")
        .replace("syntax Sup ::= g(A2)", "syntax Sup ::= g2(A2)");
    let plain = compile(&plain_source, "OV", "OV-SYNTAX", "Pgm", "go(0)");
    let leaves = text(&execute(&plain, "OV", None));
    assert!(
        leaves
            .iter()
            .any(|leaf| leaf.contains("Lbl'UndsEqlsEqls'K'Unds'"))
            && !leaves.iter().any(decided),
        "{leaves:?}"
    );
}
