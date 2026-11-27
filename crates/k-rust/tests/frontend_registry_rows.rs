//! What krust's K frontend does at the registry rows it answers
//! (`k_rust_backend::registry_rows::FRONTEND_ROWS`), on the catalogue's committed texts, each
//! beside a contrast that shows the cause, and the disposition krust states there; and at a
//! settled frontend text that has no row.
//!
//! - `literal-equal-prec-regex` (`kk:t434-literal-equal-prec-regex`, default literal-first): a
//!   literal token production and a regex matching it at its whole length, both at `prec(2)`.
//!   The program parser stops lexing at `abc`, citing the entry, in `kw(abc)` and `name(abc)`
//!   alike: no reading's outcome, so krust takes neither the default nor another reading there,
//!   and answers fewer programs than literal-first does (`weaker`). The frontend has no channel
//!   that records a reading, and taking literal-first unrecorded would be a silent decision.
//! - `kk:t112-prio-owise-written-rejected`, settled at sentences-as-written, so no registry row:
//!   krust loads and compiles the text kompile rejects (the control that kills the evidence
//!   mutant `t112-not-a-definition-evidence`), and its run reads the rule's two marks as
//!   rule-owise-beside-priority's pick, which it records, or, strict, stops at
//!   `open(rule-owise-beside-priority)`.

use k_rust::{
    backend::{Backend, BackendOptions, ExecuteRequest, KoreExecutionResult, ReadingModeArg},
    builtin::embedded,
    definition::ResolvedDefinition,
    inner::{ParseError, ProgramParser},
    k_rust_backend::{
        open_point::Parameter,
        registry_rows::{Disposition, FRONTEND_ROWS, LITERAL_EQUAL_PREC_REGEX, disposition},
    },
    kast::Sort,
    kompile::{
        CompilationBackend, CompileOptions, ConfigurationAssembler, ProgramGrammar,
        compile_loaded_definition,
    },
    kore::printer::Printer,
    outer::{LoadOptions, LoadedDefinition, ResolvedSource, load_with_options},
};

const T434_TEXT: &str = include_str!(
    "../../../krs/semantics/kore/texts/t434-literal-equal-prec-regex/t434-literal-equal-prec-regex.k"
);
const T434_MODULE: &str = "T434-LITERAL-EQUAL-PREC-REGEX";
const T434_ENTRY: &str = "kk:t434-literal-equal-prec-regex";

const T112_TEXT: &str = include_str!(
    "../../../krs/semantics/kore/texts/t112-prio-owise-written-rejected/t112-prio-owise-written-rejected.k"
);
const T112_MODULE: &str = "T112-PRIO-OWISE-WRITTEN-REJECTED";

/// `source` loaded as krust loads a definition for the Rust backend, with the builtin prelude.
fn load(file: &str, source: &str, module: &str) -> LoadedDefinition {
    let mut resolver =
        |_: &str, path: &str| embedded(path).ok_or_else(|| format!("missing builtin {path}"));
    load_with_options(
        ResolvedSource::new(file, source),
        module,
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").expect("the embedded prelude")],
            ..CompilationBackend::Rust.load_options()
        },
    )
    .unwrap_or_else(|error| panic!("{file}: the text loads: {error}"))
}

/// The disposition krust states at a frontend row.
fn frontend_disposition(row: &str) -> Disposition {
    assert!(
        FRONTEND_ROWS.iter().any(|frontend| frontend.name == row),
        "{row} is a frontend row"
    );
    let stated = disposition(row).unwrap_or_else(|| panic!("{row} has a disposition"));
    Disposition::parse(stated.krust).expect("a disposition token")
}

/// What the program parser does at a program of a lexer point's inputs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Outcome {
    Parses,
    NoParse,
    /// Lexing stops at `abc`, citing `kk:t434-literal-equal-prec-regex`.
    Halt,
}

/// The outcomes of `programs` at `Pgm` under the main module's program parser of `source`.
fn outcomes(source: &str, module: &str, programs: &[&str]) -> Vec<Outcome> {
    let definition = load("t434.k", source, module).into_definition();
    let resolved = ResolvedDefinition::resolve(&definition).expect("the definition resolves");
    let parser = ProgramParser::from_resolved(&resolved, module).expect("the program grammar");
    let pgm = Sort::new("Pgm");
    programs
        .iter()
        .map(|program| match parser.parse(&pgm, program) {
            Ok(_) => Outcome::Parses,
            Err(error) => match &*error.error {
                ParseError::LexingHalt(halt) => {
                    assert_eq!(halt.token, "abc", "{program}: {error}");
                    assert!(error.to_string().contains(T434_ENTRY), "{program}: {error}");
                    Outcome::Halt
                }
                _ => Outcome::NoParse,
            },
        })
        .collect()
}

/// The inputs KRS's frontend test of the point reads (`frontend_readings.rs`, `T434`): the two
/// programs where the readings part, and the control `name(cab)`, a `Name` under both.
const T434_PROGRAMS: [&str; 3] = ["kw(abc)", "name(abc)", "name(cab)"];

/// At `kk:t434-literal-equal-prec-regex`'s text krust's program parser stops at `abc` in both
/// programs that write it, citing the entry, and parses the control: the outcome of no reading
/// (literal-first parses `kw(abc)`; prec-order parses exactly one of the two), so it takes no
/// reading, the default literal-first included, and its disposition is `weaker`. The contrast,
/// the same grammar with the literal's `prec(2)` not written, is `kk:t432-literal-before-regex`'s
/// settled case: `kw(abc)` parses and `name(abc)` does not, with no halt, so the halt's cause is
/// the precedence the literal token production writes, level with the regex's.
#[test]
fn a_literal_level_with_a_regex_halts_and_takes_no_reading_of_literal_equal_prec_regex() {
    use Outcome::{Halt, NoParse, Parses};
    let row = Parameter::named(LITERAL_EQUAL_PREC_REGEX);
    assert!(row.is_none(), "a frontend row is no backend parameter");
    assert_eq!(
        outcomes(T434_TEXT, T434_MODULE, &T434_PROGRAMS),
        [Halt, Halt, Parses]
    );
    // The readings' outcomes at kw(abc) and name(abc) (the entry's [[reading]] answers).
    let literal_first = [Parses, NoParse];
    let prec_order = [[Parses, NoParse], [NoParse, Parses]];
    let krust = [Halt, Halt];
    assert_ne!(krust, literal_first);
    assert!(!prec_order.contains(&krust));
    assert_eq!(
        frontend_disposition(LITERAL_EQUAL_PREC_REGEX),
        Disposition::Weaker
    );

    let unwritten = "module T434-LITERAL-EQUAL-PREC-REGEX\n  syntax Name ::= r\"[a-c]+\" \
                     [token, prec(2)]\n  syntax Kw ::= \"abc\" [token]\n  syntax Pgm ::= kw(Kw) \
                     | name(Name)\n  configuration <k> $PGM:Pgm </k>\nendmodule\n";
    assert_eq!(
        outcomes(unwritten, T434_MODULE, &T434_PROGRAMS),
        [Parses, NoParse, Parses]
    );
}

/// `source` compiled for the Rust backend and run from the program `a(1)` at `Cmd`, in the
/// default reading mode.
fn run_a_of_one(source: &str) -> KoreExecutionResult {
    run_a_of_one_in(source, ReadingModeArg::Default)
}

/// `source` compiled for the Rust backend and run from the program `a(1)` at `Cmd`, in `mode`.
fn run_a_of_one_in(source: &str, mode: ReadingModeArg) -> KoreExecutionResult {
    let loaded = load("t112.k", source, T112_MODULE);
    let artifacts = compile_loaded_definition(&loaded, CompileOptions::default())
        .unwrap_or_else(|error| panic!("krust compiles the text: {error:?}"));
    let frontend = loaded.into_definition();
    let grammar = ProgramGrammar::new(&frontend).expect("the program grammar");
    let mut assembler = ConfigurationAssembler::new(
        &grammar,
        T112_MODULE,
        T112_MODULE,
        &artifacts.configuration_variables,
    );
    assembler
        .program(&Sort::new("Cmd"), "a(1)")
        .expect("a(1) parses");
    let initial = assembler.finish().expect("the initial configuration");
    let mut backend = Backend::new(
        &artifacts.definition_kore,
        T112_MODULE,
        BackendOptions::DEFAULT,
    )
    .expect("the backend loads krust's KORE");
    backend
        .execute_kore(ExecuteRequest {
            reading_mode: mode,
            ..ExecuteRequest::new(initial)
        })
        .expect("the run")
}

/// The run's one leaf, printed, and its readings as `parameter#reading`.
fn leaf(result: &KoreExecutionResult) -> (String, Vec<String>) {
    let [leaf] = result.leaves.as_slice() else {
        panic!("one leaf: {:?}", result.leaves.len());
    };
    (
        Printer::compact().print_pattern(&leaf.state.clone()),
        leaf.readings
            .iter()
            .map(|reading| format!("{}#{}", reading.parameter, reading.reading))
            .collect(),
    )
}

/// `kk:t112-prio-owise-written-rejected`'s text, which kompile writes and then rejects (exit
/// 113), is loaded and compiled by krust, which consults no validation of kompile's, and run as
/// its sentences state: `a(1)` steps by the rule marked `[owise, priority(40)]` ahead of the
/// unmarked one (priority 50), the reading rule-owise-beside-priority's policy picks at 40
/// (priority-attribute), which the leaf records. That is sentences-as-written's consequence (a
/// consumer reads the text and names the reading of the two marks it takes); the entry is settled
/// there, so it has no registry row and krust states no disposition at it, and no frontend row
/// or backend parameter names it. Compiling the text is the control that kills the evidence mutant
/// `t112-not-a-definition-evidence` (a consumer that refuses the text, as kompile does). A
/// strict run takes no reading of the two marks and stops at the step, the open-point halt
/// naming rule-owise-beside-priority, since the unmarked rule's 50 lies between 40 and 200. The
/// contrasts: the first rule alone, which kompile accepts, where krust reaches `b(1)` too,
/// recording no reading, as no other rule's order depends on the marks, so the recorded reading
/// is the competition's and krust's acceptance of the text does not depend on the second rule,
/// where kompile's refusal does; and the text with `owise` alone on the first rule, one mark,
/// where the unmarked rule (50) steps first to `c()`, recording no reading.
#[test]
fn a_definition_kompile_rejects_is_read_as_written() {
    assert!(
        FRONTEND_ROWS
            .iter()
            .all(|row| row.entry != "kk:t112-prio-owise-written-rejected")
    );
    let b_of_one = r#"Lblb{}(\dv{SortInt{}}("1"))"#;
    let (state, readings) = leaf(&run_a_of_one(T112_TEXT));
    assert!(state.contains(b_of_one), "{state}");
    assert_eq!(
        readings,
        ["rule-owise-beside-priority#priority-attribute"],
        "{state}"
    );
    let strict = run_a_of_one_in(T112_TEXT, ReadingModeArg::Strict);
    let (state, readings) = leaf(&strict);
    assert!(!state.contains(b_of_one), "{state}");
    assert_eq!(readings, Vec::<String>::new(), "{state}");
    let strict = serde_json::to_string(&strict).expect("the result serializes");
    assert!(
        strict.contains("open-point") && strict.contains("rule-owise-beside-priority"),
        "{strict}"
    );

    let owise_alone = "module T112-PRIO-OWISE-WRITTEN-REJECTED\n  imports INT\n  imports \
                       BOOL\n  syntax Cmd ::= a(Int) [symbol(a)] | b(Int) [symbol(b)] | c() \
                       [symbol(c)]\n  configuration <k> $PGM:Cmd </k>\n  rule <k> a(X) => b(X) \
                       </k> [owise]\n  rule <k> a(_) => c() </k>\nendmodule\n";
    let (state, readings) = leaf(&run_a_of_one(owise_alone));
    assert!(state.contains("Lblc{}()"), "{state}");
    assert_eq!(readings, Vec::<String>::new(), "{state}");

    let first_rule_alone = "module T112-PRIO-OWISE-WRITTEN-REJECTED\n  imports INT\n  imports \
                            BOOL\n  syntax Cmd ::= a(Int) [symbol(a)] | b(Int) [symbol(b)] | c() \
                            [symbol(c)]\n  configuration <k> $PGM:Cmd </k>\n  rule <k> a(X) => \
                            b(X) </k> [owise, priority(40)]\nendmodule\n";
    let (state, readings) = leaf(&run_a_of_one(first_rule_alone));
    assert!(state.contains(b_of_one), "{state}");
    assert_eq!(readings, Vec::<String>::new(), "{state}");
}
