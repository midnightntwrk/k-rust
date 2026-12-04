//! The library contract of `k_rust::krun`, the portable front half of `krust krun`: a
//! configuration assembled through it is the one krun builds for the same definition and inputs,
//! and prepared through it on the backend it builds, it runs as krun runs it.

use std::{collections::BTreeMap, sync::Arc};

use k_rust::{
    builtin::embedded,
    definition::Definition,
    k_rust_backend::open_point::ReadingMode,
    kast::{Sort, parser::parse_sort},
    kompile::{
        CompilationBackend, CompileOptions, ConfigurationAssembler, ConfigurationError,
        KompiledStart, ProgramGrammar, compile_loaded_definition,
    },
    kore::printer::Printer,
    krun::{
        KrunAssembler, KrunDefinition, KrunInputs, ProgramText, with_initial_term,
        with_initial_term_on,
    },
    outer::{LoadOptions, ResolvedSource, load_with_options},
};

#[path = "../support/shared.rs"]
mod shared;

/// IMP of the K tutorial (`tests/fixtures/kink/imp-lesson-4.k`).
const IMP: &str = include_str!("../fixtures/kink/imp-lesson-4.k");

/// A definition that declares, besides `$PGM`, an ordinary configuration variable and both
/// stream variables, so that the binding order and the stream defaults show in its configuration.
const STREAMS: &str = r#"
module STREAMS-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= "go" Int
endmodule

module STREAMS
  imports STREAMS-SYNTAX
  imports DOMAINS
  configuration <T>
                  <k> $PGM:Pgm </k>
                  <n> $N:Int </n>
                  <in> $STDIN:String </in>
                  <io> $IO:String </io>
                </T>
  rule <k> go I => I +Int N ...</k> <n> N </n>
endmodule
"#;

/// A token sort of the syntax module (`Word`) and one of the main module (`Name`) whose regex the
/// main module's scanner prefers for `word`: under the main module's grammar `word` is a `Name`
/// wherever it stands, and at `Word` it does not parse.
const TOKENS: &str = r#"
module TOKENS-SYNTAX
  syntax Word ::= r"w[a-z]*" [token]
  syntax Pgm ::= "run" [symbol(run)]
endmodule

module TOKENS
  imports TOKENS-SYNTAX
  imports BASIC-K
  syntax Name ::= r"wor[a-z]*" [token, prec(2)]
  configuration <k> $PGM:Pgm </k> <w> $W:Word </w> <n> $N:Name </n> <v> $V:K </v>
endmodule
"#;

const IMP_SUM: &str =
    "int n, sum; n = 10; sum = 0; while (!(n <= 0)) { sum = sum + n; n = n + -1; }";
const IMP_SHORT: &str = "int x; x = 3 + 4;";

struct Compiled {
    main_module: String,
    /// `<MAIN>-SYNTAX`, the module krun parses programs with when it declares no other.
    syntax_module: String,
    frontend: Definition,
    variables: BTreeMap<String, Sort>,
    rewrite_order: Vec<String>,
    kore: String,
}

impl Compiled {
    fn new(source: &str, main_module: &str) -> Self {
        let mut resolver = |_: &str, required: &str| {
            embedded(required).ok_or_else(|| format!("unexpected require {required}"))
        };
        let loaded = load_with_options(
            ResolvedSource::new("test.k", source),
            main_module,
            &mut resolver,
            &LoadOptions {
                implicit_sources: vec![embedded("prelude.md").unwrap()],
                ..CompilationBackend::Rust.load_options()
            },
        )
        .expect("definition should load");
        let artifacts = compile_loaded_definition(
            &loaded,
            CompileOptions {
                backend: CompilationBackend::Rust,
                ..CompileOptions::default()
            },
        )
        .expect("definition should compile");
        Self {
            main_module: main_module.to_owned(),
            syntax_module: format!("{main_module}-SYNTAX"),
            frontend: loaded.into_definition(),
            variables: artifacts.configuration_variables,
            rewrite_order: artifacts.execution_rewrite_order,
            kore: artifacts.definition_kore,
        }
    }

    fn definition(&self) -> KrunDefinition<'_> {
        KrunDefinition {
            main_module: &self.main_module,
            syntax_module: &self.syntax_module,
            frontend_definition: &self.frontend,
            configuration_variables: &self.variables,
            execution_rewrite_order: &self.rewrite_order,
            definition_kore: &self.kore,
        }
    }
}

fn imp() -> Arc<Compiled> {
    static COMPILED: shared::Shared<Compiled> = shared::Shared::new();
    COMPILED.get(|| Compiled::new(IMP, "IMP"))
}

fn streams() -> Arc<Compiled> {
    static COMPILED: shared::Shared<Compiled> = shared::Shared::new();
    COMPILED.get(|| Compiled::new(STREAMS, "STREAMS"))
}

fn tokens() -> Arc<Compiled> {
    static COMPILED: shared::Shared<Compiled> = shared::Shared::new();
    COMPILED.get(|| Compiled::new(TOKENS, "TOKENS"))
}

fn print(start: &KompiledStart) -> String {
    Printer::compact().print_pattern(&start.pattern)
}

fn pgm() -> Sort {
    parse_sort("Pgm").unwrap()
}

fn no_input() -> Result<Vec<u8>, ConfigurationError> {
    Ok(Vec::new())
}

/// The configuration krun's steps build, written out against `ConfigurationAssembler`: the
/// program, the `-c` values in order, the stream defaults, the assembly. `buffered_input` is the
/// `$STDIN` text krun derives from standard input (its trailing newlines replaced by one).
fn assembled_by_steps(
    grammar: &ProgramGrammar,
    compiled: &Compiled,
    program: &str,
    variables: &[(&str, &str)],
    (io, program_uses_input): (bool, bool),
    buffered_input: &[u8],
) -> KompiledStart {
    let mut assembler = ConfigurationAssembler::new(
        grammar,
        &compiled.main_module,
        &compiled.syntax_module,
        &compiled.variables,
    );
    assembler.program(&pgm(), program).unwrap();
    for (name, text) in variables {
        assembler.bind(name, text).unwrap();
    }
    assembler
        .bind_stream_defaults(io, program_uses_input, || {
            Ok::<_, ConfigurationError>(buffered_input.to_vec())
        })
        .unwrap();
    assembler.finish().unwrap()
}

#[test]
fn assemble_takes_krun_steps_in_order() {
    let compiled = streams();
    let definition = compiled.definition();
    let grammar = definition.program_grammar().unwrap();
    let mut assembler = definition.assembler(&grammar);
    let sort = pgm();
    for io in [false, true] {
        let assembled = assembler
            .assemble(
                &KrunInputs {
                    start_sort: &sort,
                    program: Some(ProgramText::unnamed("go 4")),
                    configuration_variables: &[("N", "3")],
                    io,
                },
                || Ok::<_, ConfigurationError>(b"abc\n\n".to_vec()),
            )
            .unwrap();
        let expected = assembled_by_steps(
            &grammar,
            &compiled,
            "go 4",
            &[("N", "3")],
            (io, false),
            b"abc\n",
        );
        assert_eq!(print(&assembled), print(&expected), "io = {io}");
        let text = print(&assembled);
        if io {
            assert!(text.contains(r#""on""#) && !text.contains("abc"), "{text}");
        } else {
            assert!(
                text.contains(r#""off""#) && text.contains(r#""abc\n""#),
                "{text}"
            );
        }
    }
}

#[test]
fn a_program_read_from_standard_input_leaves_stdin_empty() {
    let compiled = streams();
    let definition = compiled.definition();
    let grammar = definition.program_grammar().unwrap();
    let mut assembler = definition.assembler(&grammar);
    let sort = pgm();
    let program = ProgramText {
        text: "go 4",
        file: k_rust::inner::UNNAMED_PROGRAM,
        from_standard_input: true,
    };
    let assembled = assembler
        .assemble(
            &KrunInputs {
                start_sort: &sort,
                program: Some(program),
                configuration_variables: &[("$N", "3")],
                io: false,
            },
            || -> Result<Vec<u8>, ConfigurationError> {
                panic!("standard input is the program and holds nothing for $STDIN")
            },
        )
        .unwrap();
    assert_eq!(
        print(&assembled),
        print(&assembled_by_steps(
            &grammar,
            &compiled,
            "go 4",
            &[("N", "3")],
            (false, true),
            b"unread",
        ))
    );
    assert!(print(&assembled).contains(r#""off""#));
}

#[test]
fn one_assembler_serves_many_programs_and_recovers_from_errors() {
    let compiled = imp();
    let definition = compiled.definition();
    let grammar = definition.program_grammar().unwrap();
    let mut assembler = definition.assembler(&grammar);
    let sort = pgm();
    let mut assemble = |program: &str| {
        assembler
            .assemble(
                &KrunInputs {
                    start_sort: &sort,
                    program: Some(ProgramText::unnamed(program)),
                    configuration_variables: &[],
                    io: false,
                },
                no_input,
            )
            .map(|pattern| print(&pattern))
    };
    let sum = assemble(IMP_SUM).unwrap();
    let short = assemble(IMP_SHORT).unwrap();
    assert_ne!(sum, short);
    assert!(matches!(
        assemble("int x; x = ;"),
        Err(ConfigurationError::Program(_))
    ));
    assert_eq!(assemble(IMP_SUM).unwrap(), sum);
    assert_eq!(
        sum,
        print(&assembled_by_steps(
            &grammar,
            &compiled,
            IMP_SUM,
            &[],
            (false, false),
            b"\n"
        ))
    );
    // A caller of the step methods that does not clear after a failed step leaves `$PGM` bound;
    // `assemble` clears before it starts, so the next configuration is not refused for it.
    assembler
        .program(&sort, &ProgramText::unnamed(IMP_SHORT))
        .unwrap();
    assert!(matches!(
        assembler.bind("UNDECLARED", "1"),
        Err(ConfigurationError::UnknownVariable { .. })
    ));
    let after_failed_step = assembler
        .assemble(
            &KrunInputs {
                start_sort: &sort,
                program: Some(ProgramText::unnamed(IMP_SUM)),
                configuration_variables: &[],
                io: false,
            },
            no_input,
        )
        .map(|pattern| print(&pattern));
    assert_eq!(after_failed_step.unwrap(), sum);
    // A missing program is reported, and leaves the assembler empty.
    let missing = assembler.assemble(
        &KrunInputs {
            start_sort: &sort,
            program: None,
            configuration_variables: &[],
            io: false,
        },
        no_input,
    );
    assert!(matches!(missing, Err(ConfigurationError::Missing { .. })));
    assert!(assembler.binds_program(false), "IMP declares $PGM");
}

#[test]
fn the_backend_is_built_on_the_rewrite_order_route() {
    let compiled = imp();
    let definition = compiled.definition();
    let syntax = definition.parse_kore().unwrap();
    // The route that takes the rewrite order is the one krun takes.
    definition.internalize(&syntax).unwrap();
    definition
        .backend(k_rust::backend::BackendOptions::DEFAULT)
        .unwrap();
}

/// The initial term krun prepares from a definition it then builds its backend from is the term
/// prepared against a backend built once and reused.
#[test]
fn the_initial_term_is_the_same_on_a_reused_backend() {
    let compiled = imp();
    let definition = compiled.definition();
    let grammar = definition.program_grammar().unwrap();
    let mut assembler = definition.assembler(&grammar);
    let sort = pgm();
    let mut backend = definition
        .backend(k_rust::backend::BackendOptions::DEFAULT)
        .unwrap();
    for program in [IMP_SUM, IMP_SHORT] {
        let initial = assembler
            .assemble(
                &KrunInputs {
                    start_sort: &sort,
                    program: Some(ProgramText::unnamed(program)),
                    configuration_variables: &[],
                    io: false,
                },
                no_input,
            )
            .unwrap();
        let syntax = definition.parse_kore().unwrap();
        let fresh = with_initial_term(
            definition.internalize(&syntax).unwrap(),
            &initial,
            ReadingMode::Default,
            |_, term| Ok(term),
        )
        .unwrap();
        let reused =
            with_initial_term_on(&mut backend, &initial, ReadingMode::Default, |_, term| {
                Ok(term)
            })
            .unwrap();
        assert_eq!(fresh, reused);
        assert!(!fresh.function_symbols.is_empty());
    }
}

/// The constructor from the parts assembly reads builds the assembler of the definition.
#[test]
fn an_assembler_from_its_parts_is_the_definitions() {
    let compiled = streams();
    let definition = compiled.definition();
    let grammar = definition.program_grammar().unwrap();
    let sort = pgm();
    let inputs = KrunInputs {
        start_sort: &sort,
        program: Some(ProgramText::unnamed("go 4")),
        configuration_variables: &[("N", "3")],
        io: false,
    };
    let read = || Ok::<_, ConfigurationError>(b"abc".to_vec());
    let from_definition = definition
        .assembler(&grammar)
        .assemble(&inputs, read)
        .unwrap();
    let from_parts = KrunAssembler::new(
        &grammar,
        &compiled.main_module,
        &compiled.syntax_module,
        &compiled.variables,
    )
    .assemble(&inputs, read)
    .unwrap();
    assert_eq!(print(&from_parts), print(&from_definition));
}

/// krun reads a `-c` value as every tool reads a configuration variable's text
/// (`variable_reading_modules`): with the syntax module's grammar first wherever that module has
/// the variable's sort, and for a `K` variable, then with the main module's. So `word` given for
/// the `Word` variable `$W` is that `Word`, and for the `K` variable `$V` too, while for `$N`,
/// whose sort `Name` only the main module has, it is a `Name`. Read with the main module's grammar
/// alone, `word` at `Word` would not parse, and at `K` it would be a `Name`.
#[test]
fn krun_reads_a_variable_of_a_program_sort_as_a_program_is_read() {
    let compiled = tokens();
    let definition = compiled.definition();
    let grammar = definition.program_grammar().unwrap();
    let mut assembler = definition.assembler(&grammar);
    let sort = parse_sort("Pgm").unwrap();
    let initial = assembler
        .assemble(
            &KrunInputs {
                start_sort: &sort,
                program: Some(ProgramText::unnamed("run")),
                configuration_variables: &[("W", "word"), ("N", "word"), ("V", "word")],
                io: false,
            },
            no_input,
        )
        .unwrap();
    let printed = print(&initial);
    let entry = |name: &str, value: &str| {
        format!(
            r#"\dv{{SortKConfigVar{{}}}}("${name}")), Lbl'Hash'KConfigValue{{}}(kseq{{}}({value}, dotk{{}}()))"#
        )
    };
    for expected in [
        entry(
            "W",
            r#"inj{SortWord{}, SortKItem{}}(\dv{SortWord{}}("word"))"#,
        ),
        entry(
            "N",
            r#"inj{SortName{}, SortKItem{}}(\dv{SortName{}}("word"))"#,
        ),
        entry(
            "V",
            r#"inj{SortWord{}, SortKItem{}}(\dv{SortWord{}}("word"))"#,
        ),
    ] {
        assert!(printed.contains(&expected), "{expected}: {printed}");
    }
}

/// A text neither grammar of the reading rule parses is no value of the variable under either,
/// so the error gives both failures: `w0rd` at `Word` fails in the syntax module's grammar and in
/// the main module's, and the syntax module's failure, a program's reading of the text, is not
/// hidden behind the main module's.
#[test]
fn krun_reports_both_grammars_failures_for_a_variable_neither_reads() {
    let compiled = tokens();
    let definition = compiled.definition();
    let grammar = definition.program_grammar().unwrap();
    let mut assembler = definition.assembler(&grammar);
    let sort = parse_sort("Pgm").unwrap();
    let error = assembler
        .assemble(
            &KrunInputs {
                start_sort: &sort,
                program: Some(ProgramText::unnamed("run")),
                configuration_variables: &[("W", "w0rd"), ("N", "word"), ("V", "word")],
                io: false,
            },
            no_input,
        )
        .unwrap_err();
    let ConfigurationError::Parse {
        variable,
        error: main,
        syntax_attempt: Some(syntax),
        ..
    } = &error
    else {
        panic!("{error:?}");
    };
    assert_eq!(
        (
            variable.as_str(),
            syntax.module.as_str(),
            main.module.as_str()
        ),
        ("W", "TOKENS-SYNTAX", "TOKENS"),
        "{error}"
    );
    let message = error.to_string();
    assert!(
        message.starts_with(
            "could not parse configuration variable `$W` at sort Word: syntax module attempt: "
        ) && message.contains("; main module attempt: "),
        "{message}"
    );
}

#[test]
fn a_grammar_belongs_to_the_definition_it_was_built_from() {
    let imp = imp();
    let streams = streams();
    let imp_grammar = imp.definition().program_grammar().unwrap();
    let streams_grammar = streams.definition().program_grammar().unwrap();
    assert!(imp.definition().grammar_matches(&imp_grammar));
    assert!(streams.definition().grammar_matches(&streams_grammar));
    assert!(!imp.definition().grammar_matches(&streams_grammar));
    assert!(!streams.definition().grammar_matches(&imp_grammar));
}

#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "the program grammar was not built from this definition")]
fn an_assembler_with_another_definitions_grammar_is_refused_in_debug_builds() {
    let imp = imp();
    let streams = streams();
    let streams_grammar = streams.definition().program_grammar().unwrap();
    let _ = imp.definition().assembler(&streams_grammar);
}

/// krun's output, at depth 0 (the initial configuration) and after the run, for compiled
/// definitions and inputs, equals the output of `Backend::run_cli` with krun's default run
/// options on the library's configuration, prepared on krun's route: on a backend built from the
/// definition after the term is prepared, as krun does ([`with_initial_term`]), and on one backend
/// built once and reused for every case ([`with_initial_term_on`]).
#[cfg(feature = "cli")]
mod cli {
    use std::{
        fs,
        path::{Path, PathBuf},
        process::{Command, Stdio},
    };

    use k_rust::{
        backend::{
            Backend, BackendOptions,
            execution::{BackendRunOptions, BackendRunOutput},
        },
        inner::{UNNAMED_PROGRAM, program_file_name},
        k_rust_backend::{rewrite::ExecutionMode, simplify::DEFAULT_MAX_SIMPLIFICATION_ITERATIONS},
        kore::printer::Printer,
        krun::{
            InitialTerm, KrunDefinition, KrunInputs, ProgramText, with_initial_term,
            with_initial_term_on,
        },
        native::load_runnable_artifact,
    };

    use super::{IMP, IMP_SHORT, IMP_SUM, ReadingMode, STREAMS, pgm};

    struct Case {
        program: &'static str,
        /// Whether the program is passed on standard input instead of in a file.
        program_on_stdin: bool,
        variables: &'static [(&'static str, &'static str)],
        stdin: &'static [u8],
    }

    fn directory(name: &str) -> PathBuf {
        let directory = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("krun-front-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&directory);
        fs::create_dir_all(&directory).unwrap();
        directory
    }

    fn krun(compiled: &Path, root: &Path, case: &Case, depth: Option<u64>) -> Vec<u8> {
        let mut command = Command::new(env!("CARGO_BIN_EXE_krust"));
        command
            .arg("krun")
            .arg("--definition")
            .arg(compiled)
            .args(["--sort", "Pgm", "--io", "off", "--output", "kore"]);
        if let Some(depth) = depth {
            command.args(["--depth", &depth.to_string()]);
        }
        for (name, value) in case.variables {
            command.arg(format!("-c{name}={value}"));
        }
        let input = root.join("stdin");
        if case.program_on_stdin {
            fs::write(&input, case.program).unwrap();
        } else {
            let program = root.join("program.pgm");
            fs::write(&program, case.program).unwrap();
            command.arg(&program);
            fs::write(&input, case.stdin).unwrap();
        }
        command.stdin(Stdio::from(fs::File::open(&input).unwrap()));
        let output = command.output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        output.stdout
    }

    /// krun's run of a prepared term with its default options and `--io off`.
    fn run(
        backend: &mut Backend,
        term: InitialTerm,
        depth: Option<u64>,
    ) -> Result<BackendRunOutput, Box<dyn std::error::Error>> {
        let start_readings = term.start_readings();
        backend.run_cli(
            None,
            vec![term.pattern],
            BackendRunOptions {
                depth: depth.unwrap_or(u64::MAX),
                max_simplification_iterations: DEFAULT_MAX_SIMPLIFICATION_ITERATIONS,
                breadth_limit: None,
                execute_to_branch: false,
                cut_point_rules: Default::default(),
                terminal_rules: Default::default(),
                strategy: ExecutionMode::Any,
                search: None,
                match_target: None,
                function_symbols: term.function_symbols,
                stop_leaves: None,
                step_timeout: None,
                moving_average_timeout: false,
                capture_stdout: false,
                execution_input: None,
                start_readings,
                request_literals: term.request_literals,
                reading_mode: Default::default(),
                named_readings: Default::default(),
                text: Default::default(),
            },
        )
    }

    fn printed(output: &BackendRunOutput) -> Vec<u8> {
        let mut printed = Vec::new();
        output
            .pattern
            .with_source(|source| Printer::pretty(100).write_source(source, &mut printed))
            .unwrap();
        printed.push(b'\n');
        printed
    }

    /// The library's output for `case`: on a fresh backend as krun builds it, and on `reused`.
    fn library(
        definition: KrunDefinition<'_>,
        reused: &mut Backend,
        root: &Path,
        case: &Case,
        depth: Option<u64>,
    ) -> (Vec<u8>, Vec<u8>) {
        let grammar = definition.program_grammar().unwrap();
        let mut assembler = definition.assembler(&grammar);
        let file = program_file_name(&root.join("program.pgm"));
        let program = if case.program_on_stdin {
            ProgramText {
                text: case.program,
                file: UNNAMED_PROGRAM,
                from_standard_input: true,
            }
        } else {
            ProgramText {
                text: case.program,
                file: &file,
                from_standard_input: false,
            }
        };
        let sort = pgm();
        let initial = assembler
            .assemble(
                &KrunInputs {
                    start_sort: &sort,
                    program: Some(program),
                    configuration_variables: case.variables,
                    io: false,
                },
                || Ok::<_, k_rust::kompile::ConfigurationError>(case.stdin.to_vec()),
            )
            .unwrap();
        let syntax = definition.parse_kore().unwrap();
        let fresh = with_initial_term(
            definition.internalize(&syntax).unwrap(),
            &initial,
            ReadingMode::Default,
            |definition, term| {
                let mut backend = Backend::from_internalized(definition, BackendOptions::DEFAULT)?;
                run(&mut backend, term, depth)
            },
        )
        .unwrap();
        let reused =
            with_initial_term_on(reused, &initial, ReadingMode::Default, |backend, term| {
                run(backend, term, depth)
            })
            .unwrap();
        (printed(&fresh), printed(&reused))
    }

    fn assert_library_equals_krun(source: &str, main_module: &str, cases: &[Case]) {
        let root = directory(main_module);
        let definition_file = root.join("definition.k");
        fs::write(&definition_file, source).unwrap();
        let compiled = root.join("compiled");
        let output = Command::new(env!("CARGO_BIN_EXE_krust"))
            .arg("kcompile")
            .arg(&definition_file)
            .args(["--main-module", main_module])
            .arg("--output-directory")
            .arg(&compiled)
            .stdin(Stdio::null())
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let artifact = load_runnable_artifact(&compiled).unwrap();
        let definition = KrunDefinition {
            main_module: &artifact.main_module,
            syntax_module: &artifact.syntax_module,
            frontend_definition: &artifact.frontend_definition,
            configuration_variables: &artifact.configuration_variables,
            execution_rewrite_order: &artifact.execution_rewrite_order,
            definition_kore: &artifact.definition_kore,
        };
        let mut reused = definition.backend(BackendOptions::DEFAULT).unwrap();
        for case in cases {
            for depth in [Some(0), None] {
                let krun = krun(&compiled, &root, case, depth);
                let (fresh, reused) = library(definition, &mut reused, &root, case, depth);
                for (route, library) in [("fresh", fresh), ("reused", reused)] {
                    assert_eq!(
                        String::from_utf8_lossy(&library),
                        String::from_utf8_lossy(&krun),
                        "{main_module}: program {:?}, depth {depth:?}, {route} backend",
                        case.program
                    );
                }
            }
        }
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn library_configuration_and_backend_equal_krun_on_imp() {
        assert_library_equals_krun(
            IMP,
            "IMP",
            &[
                Case {
                    program: IMP_SUM,
                    program_on_stdin: false,
                    variables: &[],
                    stdin: b"",
                },
                Case {
                    program: IMP_SHORT,
                    program_on_stdin: true,
                    variables: &[],
                    stdin: b"",
                },
            ],
        );
    }

    #[test]
    fn library_configuration_and_backend_equal_krun_with_variables_and_streams() {
        assert_library_equals_krun(
            STREAMS,
            "STREAMS",
            &[
                Case {
                    program: "go 4",
                    program_on_stdin: false,
                    variables: &[("N", "3")],
                    stdin: b"abc\n\n",
                },
                Case {
                    program: "go 4",
                    program_on_stdin: true,
                    variables: &[("N", "-2")],
                    stdin: b"",
                },
            ],
        );
    }
}

/// The final configurations and readings of a depth-0 run of `pattern`, an internalized start,
/// in reading mode `mode`: each leaf's term and readings, and the parameters of the open points
/// it stopped at as the set writes them (one point's name alone, where it stopped at one), before
/// a step or in the simplification of its state.
fn depth_zero(
    definition: &k_rust::k_rust_backend::definition::BackendDefinition,
    pattern: k_rust::k_rust_backend::rewrite::Pattern,
    mode: ReadingMode,
) -> Vec<(String, Vec<&'static str>, Option<String>)> {
    depth_zero_named(definition, pattern, mode, &[])
}

/// [`depth_zero`] under the named readings `named` (reading ids).
fn depth_zero_named(
    definition: &k_rust::k_rust_backend::definition::BackendDefinition,
    pattern: k_rust::k_rust_backend::rewrite::Pattern,
    mode: ReadingMode,
    named: &[&str],
) -> Vec<(String, Vec<&'static str>, Option<String>)> {
    use k_rust::k_rust_backend::open_point::NamedReadings;
    use k_rust::k_rust_backend::rewrite::{
        ExecutionOptions, HaltReason, IndeterminateReason, execute,
    };
    use k_rust::k_rust_backend::simplify::SimplificationError;
    execute(
        definition,
        pattern,
        ExecutionOptions {
            max_depth: 0,
            reading_mode: mode,
            named_readings: NamedReadings::from_ids(named).unwrap(),
            ..ExecutionOptions::default()
        },
    )
    .leaves
    .iter()
    .map(|leaf| {
        (
            format!("{:?}", leaf.pattern.term),
            leaf.readings()
                .iter()
                .map(|reading| reading.parameter)
                .collect(),
            match &leaf.halt_reason {
                HaltReason::Indeterminate(IndeterminateReason::OpenPoint { points, .. })
                | HaltReason::Simplification(SimplificationError::OpenPoint { points, .. }) => {
                    Some(points.to_string())
                }
                _ => None,
            },
        )
    })
    .collect()
}

/// Route B (kk:t439-kompiled-start [ruling.kore] (4), (7)): krun's start of a definition with
/// four configuration variables is the admitted constructor start, which evaluates to exactly
/// the state the assembled `initGeneratedTopCell` application evaluates to, and holds no
/// `KConfigVar` key: its strict depth-0 run stops nowhere and records nothing. The contrast is
/// the application run as an ordinary pattern, whose evaluation compares the map's keys,
/// hookless literals of `KConfigVar` (kk:t440-hookless-token-dv), and uses a bound K sequence
/// (`kseq`, whose one value no sentence states) twice or in a predicate
/// (kk:t400-ctor-functional): a default-mode run records `hookless-token-literal`,
/// `constructor-term-value-count` and, as `kseq` is declared `functional{}()`,
/// `functional-attribute-meaning`, and a strict run stops at the first point it meets: the keys'
/// `hookless-token-literal`, met while the application is evaluated. The count of the bound
/// `kseq` is owed at the end, which a run stopped at a step does not reach (end site C1, ruling
/// a8, 2026-12-02; moved: the count was asked at the step, before the keys, and the strict run
/// stopped at `constructor-term-value-count`).
///
/// That first point is `hookless-token-literal`, at `initTCell(Init)`: its equation writes `Init`,
/// bound to the map of `KConfigVar` keys, four times, and those four copies are that instance
/// only where each key denotes one element (kk:t440-hookless-token-dv, sentence (b)). The
/// literal is asked before the instance is decided, the constructor counts the instance owes only
/// on its verdict (ruling a8, the equation-instance site of kk:t400-ctor-functional), and with the
/// literal unread the instance is used in no reading of the counts. Moved from
/// `constructor-term-value-count` by the T400 step land (7c1849b94d), which moved the counts'
/// ask from the instance's classification to its verdict. Where the instance owes a count too,
/// both points are open at this one instance, and a stop that names every point open at a place
/// names both.
#[test]
fn the_admitted_start_is_the_evaluated_application_and_reads_no_key() {
    let compiled = streams();
    let definition = compiled.definition();
    let grammar = definition.program_grammar().unwrap();
    let start = assembled_by_steps(
        &grammar,
        &compiled,
        "go 4",
        &[("N", "3")],
        (false, true),
        b"",
    );
    let syntax = definition.parse_kore().unwrap();
    let backend = definition.internalize(&syntax).unwrap();
    let admitted = |mode| {
        let backend = definition.internalize(&syntax).unwrap();
        with_initial_term(backend, &start, mode, |backend, term| {
            assert_eq!(
                term.content_readings.len(),
                1,
                "the counter's content reading"
            );
            Ok(depth_zero(&backend, term.pattern, mode))
        })
        .unwrap()
    };
    let literals = k_rust::k_rust_backend::definition::RequestLiterals::new();
    let application = |mode| {
        let term = backend
            .admit_unverified(&start.pattern, &[])
            .for_execution(&literals)
            .internalize_term()
            .unwrap();
        depth_zero(
            &backend,
            k_rust::k_rust_backend::rewrite::Pattern {
                term,
                constraints: Vec::new(),
            },
            mode,
        )
    };
    let strict = admitted(ReadingMode::Strict);
    let default = admitted(ReadingMode::Default);
    assert_eq!(strict, default);
    let [(state, readings, stopped)] = strict.as_slice() else {
        panic!("{strict:#?}")
    };
    assert!(readings.is_empty() && stopped.is_none(), "{strict:#?}");
    let evaluated = application(ReadingMode::Default);
    let [(evaluated_state, evaluated_readings, _)] = evaluated.as_slice() else {
        panic!("{evaluated:#?}")
    };
    assert_eq!(state, evaluated_state);
    assert_eq!(
        evaluated_readings,
        &[
            "constructor-term-value-count",
            "functional-attribute-meaning",
            "hookless-token-literal"
        ]
    );
    let strict_application = application(ReadingMode::Strict);
    assert!(
        !strict_application.is_empty()
            && strict_application.iter().all(|(_, readings, stopped)| {
                readings.is_empty() && stopped.as_deref() == Some("hookless-token-literal")
            }),
        "{strict_application:#?}"
    );
}

/// The application of [`the_admitted_start_is_the_evaluated_application_and_reads_no_key`] run
/// strictly with `hookless-token-literal`'s distinct-elements reading granted by name
/// (kk:t440-hookless-token-dv, sentence (b)): the run takes that reading where the four copies
/// of `Init` meet it, records it, and halts at the next point open in the start's
/// simplification, the constructor counts that equation instance owes on its verdict: the
/// instance uses `Init` four times, so it rests on the one value of the constructors `Init` is
/// built from. The first of them asked is written both `constructor{}()` and `functional{}()`,
/// so its at most one value holds under kk:t400-ctor-functional's `one-value` and under
/// kk:t397-functional-attribute-alone's `functional-axiom` alike, either sufficing (ruling a8,
/// 2026-12-02). The answer is open only where both fail, so the strict run, which names
/// neither, stops at the two points together, not at one of them. The state
/// the halted leaf reports is the start simplified in work that holds in every reading and
/// decides nothing in the run, the test of its conditions included: it takes no reading, and
/// the leaf's readings are those the run's own simplification took. The contrast is the
/// ungranted strict run of the same application, which stops at `hookless-token-literal` itself.
#[test]
fn a_strict_run_granted_the_literal_reading_halts_at_the_next_point() {
    let compiled = streams();
    let definition = compiled.definition();
    let grammar = definition.program_grammar().unwrap();
    let start = assembled_by_steps(
        &grammar,
        &compiled,
        "go 4",
        &[("N", "3")],
        (false, true),
        b"",
    );
    let syntax = definition.parse_kore().unwrap();
    let backend = definition.internalize(&syntax).unwrap();
    let literals = k_rust::k_rust_backend::definition::RequestLiterals::new();
    let application = |named: &[&str]| {
        let term = backend
            .admit_unverified(&start.pattern, &[])
            .for_execution(&literals)
            .internalize_term()
            .unwrap();
        depth_zero_named(
            &backend,
            k_rust::k_rust_backend::rewrite::Pattern {
                term,
                constraints: Vec::new(),
            },
            ReadingMode::Strict,
            named,
        )
    };
    let ungranted = application(&[]);
    assert!(
        !ungranted.is_empty()
            && ungranted
                .iter()
                .all(|(_, _, stopped)| stopped.as_deref() == Some("hookless-token-literal")),
        "{ungranted:#?}"
    );
    let granted = application(&["kk:t440-hookless-token-dv#distinct-elements"]);
    let [(_, readings, stopped)] = granted.as_slice() else {
        panic!("{granted:#?}")
    };
    assert_eq!(readings, &["hookless-token-literal"], "{granted:#?}");
    assert_eq!(
        stopped.as_deref(),
        Some("functional-attribute-meaning, constructor-term-value-count"),
        "{granted:#?}"
    );
}
