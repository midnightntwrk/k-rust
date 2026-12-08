//! Goldens recorded from Java K 7.1.337.
//!
//! Each definition under `tests/data` is compiled here through k-rust's own frontend (the pinned
//! k-rust checkout, with its embedded prelude) and executed by its backend. The printed result must
//! equal, byte for byte, what K 7.1.337 printed for the same definition compiled with
//! `kompile --backend llvm`: `krun --output pretty` (`<name>.run.out`, `<name>.depth1.out`),
//! `krun --color on` (`<name>.color.out`), and `kast --module <MAIN> --output program`
//! (`<name>.program.out`). The expected files are those Java outputs, unedited.

use std::collections::BTreeMap;

use k_rust::{
    backend::{Backend, BackendOptions, ExecuteRequest, ExecutionStrategy},
    builtin,
    inner::ProgramParser,
    kast::Sort as KastSort,
    kompile::{
        CompilationBackend, CompileOptions, ConfigurationAssembler, ProgramGrammar, SortInjector,
        compile_loaded_definition, program_start_position,
        term_to_kore_from_resolved_with_token_module,
    },
    kore::ast::Pattern,
    outer::{LoadOptions, ResolvedSource, load_for_compilation},
};

use super::*;

/// One compiled test definition.
struct Fixture {
    unparser: Unparser,
    backend: Backend,
    initial: Pattern,
    /// The program as `kast` parses it, macros unexpanded, lowered to KORE.
    program: Pattern,
}

fn data(name: &str) -> String {
    let path = format!("{}/tests/data/{name}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{path}: {error}"))
}

impl Fixture {
    fn compile(name: &str) -> Self {
        let main = name.to_ascii_uppercase();
        let source = data(&format!("{name}.k"));
        let mut resolver = |_: &str, required: &str| {
            builtin::embedded(required).ok_or_else(|| format!("no embedded source `{required}`"))
        };
        let options = LoadOptions {
            implicit_sources: vec![builtin::embedded("prelude.md").expect("prelude")],
            excluded_module_attributes: vec![
                CompilationBackend::Rust
                    .excluded_module_attribute()
                    .to_owned(),
            ],
            ..LoadOptions::default()
        };
        let (loaded, syntax) = load_for_compilation(
            ResolvedSource::new(format!("{name}.k"), source),
            main.clone(),
            Some(&format!("{main}-SYNTAX")),
            &mut resolver,
            &options,
        )
        .unwrap_or_else(|error| panic!("{name}.k does not load: {error:?}"));
        let artifacts = compile_loaded_definition(
            &loaded,
            CompileOptions {
                backend: CompilationBackend::Rust,
                ..CompileOptions::default()
            },
        )
        .unwrap_or_else(|error| panic!("{name}.k does not compile: {error}"));
        let unparser =
            Unparser::from_kore(&artifacts.syntax_definition_kore, &artifacts.macros_kore)
                .expect("the compiled artifacts are KORE")
                .with_program_grammar(loaded.definition());
        let grammar = ProgramGrammar::new(loaded.definition()).expect("program grammar");
        let variables: BTreeMap<String, KastSort> = artifacts.configuration_variables.clone();
        let mut assembler = ConfigurationAssembler::new(&grammar, main.clone(), syntax, &variables);
        let start = program_start_position(&variables["PGM"]);
        assembler
            .program(&start, &data(&format!("{name}.pgm")))
            .expect("the program parses");
        let initial = assembler
            .finish()
            .expect("the configuration assembles")
            .pattern;
        let grammar_definition = grammar.resolved();
        let parser = ProgramParser::from_resolved(grammar_definition, &format!("{main}-SYNTAX"))
            .expect("program parser");
        let presented = parser
            .parse_for_presentation(&start, &data(&format!("{name}.pgm")))
            .expect("the program parses");
        let injector = SortInjector::new(grammar_definition, &main).expect("sort injector");
        let sort = injector
            .term_sort(presented.term(), Some(&start))
            .expect("the program has a sort");
        let injected = injector
            .inject(presented.term(), &sort)
            .expect("the program injects");
        let program = term_to_kore_from_resolved_with_token_module(
            grammar_definition,
            &main,
            &format!("{main}-SYNTAX"),
            &injected,
        )
        .expect("the program lowers to KORE");
        let backend = Backend::new(&artifacts.definition_kore, main, BackendOptions::default())
            .expect("the backend loads");
        Self {
            unparser,
            backend,
            initial,
            program,
        }
    }

    fn run(&mut self, depth: Option<u64>) -> Pattern {
        let mut request = ExecuteRequest::new(self.initial.clone());
        request.strategy = ExecutionStrategy::Any;
        request.max_depth = depth;
        let result = self
            .backend
            .execute_kore(request)
            .expect("the run succeeds");
        let [leaf] = <[_; 1]>::try_from(result.leaves).expect("one leaf");
        leaf.state
    }

    fn print(&self, pattern: &Pattern, options: Options) -> String {
        let printed = self.unparser.print_kore(pattern, &options);
        // A golden is K's text, which groups a child in its default bracket where the definition
        // declares none; that a value's print says so is
        // `program_mode_prints_a_bracketless_sort_bare`'s.
        assert!(
            printed
                .warnings
                .iter()
                .all(|warning| matches!(warning, Warning::Grouped(_))),
            "no warnings: {:?}",
            printed.warnings
        );
        format!("{}\n", printed.text)
    }
}

fn golden(name: &str, kind: &str) -> String {
    data(&format!("expected/{name}.{kind}.out"))
}

/// Compile and run on a thread with the stack the CLI and gate session give k-rust (64 MiB).
fn on_large_stack(body: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(body)
        .expect("spawn")
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
}

fn check_definition(name: &str) {
    let mut fixture = Fixture::compile(name);
    let pretty = Options::new(Mode::Pretty);
    // `kast --output program` prints an authored format's colour codes `%c` and `%r` as the
    // letters `c` and `r`, which no grammar reads as the program; KRS prints nothing for them.
    assert_eq!(
        fixture.print(&fixture.program, Options::new(Mode::Program)),
        golden(name, "program").replace("c//noter", "//note"),
        "{name}: kast --output program"
    );
    let final_state = fixture.run(None);
    assert_eq!(
        fixture.print(&final_state, pretty),
        golden(name, "run"),
        "{name}: krun --output pretty"
    );
    assert_eq!(
        fixture.print(&final_state, pretty.with_color(true)),
        golden(name, "color"),
        "{name}: krun --color on"
    );
    let first_step = fixture.run(Some(1));
    assert_eq!(
        fixture.print(&first_step, pretty),
        golden(name, "depth1"),
        "{name}: krun --depth 1"
    );
}

#[test]
fn probe_matches_java() {
    on_large_stack(|| {
        check_definition("probe");
        let mut fixture = Fixture::compile("probe");
        let state = fixture.run(Some(2));
        assert_eq!(
            fixture.print(&state, Options::new(Mode::Pretty)),
            golden("probe", "depth2"),
            "probe: krun --depth 2"
        );
    });
}

#[test]
fn formats_match_java() {
    on_large_stack(|| check_definition("formats"));
}

#[test]
fn brackets_match_java() {
    on_large_stack(|| check_definition("brackets"));
}

#[test]
fn aliases_match_java() {
    on_large_stack(|| check_definition("aliases"));
}

#[test]
fn sorted_collections_match_java() {
    on_large_stack(|| check_definition("sorted"));
}

#[test]
fn program_mode_prints_a_bracketless_sort_bare() {
    on_large_stack(|| {
        let mut fixture = Fixture::compile("brackets");
        let state = fixture.run(None);
        let pretty = fixture
            .unparser
            .print_kore(&state, &Options::new(Mode::Pretty));
        assert!(
            pretty.text.contains("tm ( 1 | 2 ) & 3 ;"),
            "{}",
            pretty.text
        );
        // `Tm` has no bracket production, so `1 | 2` below `&` is grouped in K's default
        // bracket, which the print reports: no program grammar reads it, and a configuration
        // value's print says so.
        assert_eq!(pretty.grouped, ["Tm"]);
        assert_eq!(pretty.warnings, [Warning::Grouped(vec!["Tm".to_owned()])]);
        // `kast --output program` adds no parentheses where the sort has no bracket production,
        // and says that the text is no program for the term.
        let printed = fixture
            .unparser
            .print_kore(&state, &Options::new(Mode::Program));
        assert!(printed.text.contains("tm 1 | 2 & 3 ;"), "{}", printed.text);
        assert_eq!(printed.grouped, Vec::<String>::new());
        assert_eq!(
            printed.warnings,
            [Warning::Ungrouped(vec!["Tm".to_owned()])]
        );
    });
}

/// A hand-written syntax definition for the reversal and diagnostic rules no K tutorial definition exercises.
const SYNTHETIC: &str = r#"[]
module SYNTHETIC
  sort SortExp{} []
  symbol Lbla{}() : SortExp{} [format{}("a"), terminals{}("1")]
  symbol Lblf{}(SortExp{}) : SortExp{} [format{}("f ( %1 )"), terminals{}("1101")]
  symbol Lblg{}(SortExp{}) : SortExp{} [format{}("g ( %1 )"), terminals{}("1101")]
  symbol Lblh{}(SortExp{}) : SortExp{} []
  symbol Lblc{}() : SortExp{} [colors{}("red"), format{}("%cc%r%c!%r"), terminals{}("1")]
  symbol Lblbad{}(SortExp{}) : SortExp{} [format{}("bad %2"), terminals{}("10")]
  symbol Lblp{}(SortExp{}, SortExp{}) : SortExp{} [format{}("p ( %1 , %2 )"), terminals{}("110101")]
  symbol Lblk{}(SortExp{}) : SortExp{} [format{}("k ( %1 )"), terminals{}("1101")]
  sort SortOther{} []
  symbol Lblo{}() : SortOther{} [format{}("o"), terminals{}("1")]
endmodule []
"#;

fn synthetic(rule: &str, attribute: &str) -> Unparser {
    let macros = format!("axiom{{R}} \\equals{{SortExp{{}}, R}}({rule}) [{attribute}]");
    Unparser::from_kore(SYNTHETIC, &macros).expect("synthetic KORE")
}

fn pattern(text: &str) -> Pattern {
    k_rust::kore::parser::parse_pattern(text).expect("pattern")
}

const F_OF_X: &str = "Lblf{}(VarX:SortExp{})";
const F_OF_G_OF_X: &str = "Lblf{}(Lblg{}(VarX:SortExp{}))";
const F_G_G_A: &str = "Lblf{}(Lblg{}(Lblg{}(Lbla{}())))";

#[test]
fn a_non_recursive_alias_reverses_once_per_chain() {
    let unparser = synthetic(&format!("{F_OF_X}, {F_OF_G_OF_X}"), "alias'Kywd'{}()");
    let printed = unparser.print_kore(&pattern(F_G_G_A), &Options::default());
    assert_eq!(printed.text, "f ( g ( a ) )");
    assert_eq!(printed.warnings, Vec::new());
}

#[test]
fn a_recursive_alias_reverses_repeatedly() {
    let unparser = synthetic(&format!("{F_OF_X}, {F_OF_G_OF_X}"), "alias-rec{}()");
    let printed = unparser.print_kore(&pattern(F_G_G_A), &Options::default());
    assert_eq!(printed.text, "f ( a )");
}

#[test]
fn macros_are_never_reversed() {
    for attribute in ["macro{}()", "macro-rec{}()"] {
        let unparser = synthetic(&format!("{F_OF_X}, {F_OF_G_OF_X}"), attribute);
        let printed = unparser.print_kore(&pattern(F_G_G_A), &Options::default());
        assert_eq!(printed.text, "f ( g ( g ( a ) ) )", "{attribute}");
    }
}

#[test]
fn reversal_can_be_disabled() {
    let unparser = synthetic(&format!("{F_OF_X}, {F_OF_G_OF_X}"), "alias-rec{}()");
    let options = Options {
        reverse_aliases: false,
        ..Options::default()
    };
    let printed = unparser.print_kore(&pattern(F_G_G_A), &options);
    assert_eq!(printed.text, "f ( g ( g ( a ) ) )");
}

/// The macro axioms of `alias` clauses `f(LITERAL) => g(LITERAL)`, one per literal, as KRS
/// emits a subterm the subject shares with the result: the subject's literal conjoined with the
/// variable the result names it by.
fn literal_clauses(literals: &[&str]) -> Unparser {
    let macros = literals
        .iter()
        .map(|literal| {
            format!(
                "axiom{{R}} \\equals{{SortExp{{}}, R}}(Lblf{{}}(\\and{{SortExp{{}}}}(\\dv{{SortExp{{}}}}(\"{literal}\"), VarX:SortExp{{}})), Lblg{{}}(VarX:SortExp{{}})) [alias'Kywd'{{}}()]"
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    Unparser::from_kore(SYNTHETIC, &macros).expect("synthetic KORE")
}

/// A reversal fires only where the term at a conjunction matches every conjunct: `g(1)` and
/// `g(2)` each print as their own clause's subject, and `g(3)` and `g(a)`, which no clause's
/// result matches with its literal, print as they are, never as `f(1 #And 3)`.
#[test]
fn a_reversal_fires_only_where_the_clause_matches_with_its_literals() {
    let unparser = literal_clauses(&["1", "2"]);
    let print = |term: &str| {
        unparser
            .print_kore(&pattern(term), &Options::default())
            .text
    };
    let value = |literal: &str| format!("Lblg{{}}(\\dv{{SortExp{{}}}}(\"{literal}\"))");
    assert_eq!(print(&value("1")), "f ( 1 )");
    assert_eq!(print(&value("2")), "f ( 2 )");
    assert_eq!(print(&value("3")), "g ( 3 )");
    assert_eq!(print("Lblg{}(Lbla{}())"), "g ( a )");
}

/// A domain value is its value, not its text (NT-24-2): an alias whose result holds the float
/// `1.5` reverses on a state that spells the same binary64 in k-rust's canonical form or the
/// LLVM runtime's, and on no other value: not the binary32 `1.5f`, and `-0.0` is not `0.0`. An
/// integer result likewise matches `01` as `1`, and a machine integer is its residue at its width
/// (`-1p8` is `255p8`, `-1p16` is not `255p16`). A token sort's values are their texts, so `07`
/// there is not `7`.
#[test]
fn a_reversal_matches_a_domain_value_by_its_value_whatever_its_spelling() {
    const FLOATS: &str = r#"[]
module FLOATS
  sort SortExp{} []
  sort SortFloat{} [hasDomainValues{}(), hook{}("FLOAT.Float")]
  sort SortInt{} [hasDomainValues{}(), hook{}("INT.Int")]
  sort SortTok{} [hasDomainValues{}(), token{}()]
  sort SortMInt{W} [hasDomainValues{}(), hook{}("MINT.MInt")]
  symbol Lblhalf{}() : SortExp{} [format{}("half"), terminals{}("1")]
  symbol Lblnil{}() : SortExp{} [format{}("nil"), terminals{}("1")]
  symbol Lblff{}() : SortExp{} [format{}("ff"), terminals{}("1")]
  symbol Lblwide{}() : SortExp{} [format{}("wide"), terminals{}("1")]
  symbol Lblbyte{}(SortMInt{Sort8{}}) : SortExp{} [format{}("byte ( %1 )"), terminals{}("1101")]
  symbol Lblhalfword{}(SortMInt{Sort16{}}) : SortExp{} [format{}("halfword ( %1 )"), terminals{}("1101")]
  symbol Lblseven{}() : SortExp{} [format{}("seven"), terminals{}("1")]
  symbol Lbltok{}() : SortExp{} [format{}("tok"), terminals{}("1")]
  symbol Lblnum{}(SortFloat{}) : SortExp{} [format{}("num ( %1 )"), terminals{}("1101")]
  symbol Lblint{}(SortInt{}) : SortExp{} [format{}("int ( %1 )"), terminals{}("1101")]
  symbol Lblword{}(SortTok{}) : SortExp{} [format{}("word ( %1 )"), terminals{}("1101")]
endmodule []
"#;
    let macros = [
        r#"axiom{R} \equals{SortExp{}, R}(Lblhalf{}(), Lblnum{}(\dv{SortFloat{}}("1.5"))) [alias'Kywd'{}()]"#,
        r#"axiom{R} \equals{SortExp{}, R}(Lblseven{}(), Lblint{}(\dv{SortInt{}}("7"))) [alias'Kywd'{}()]"#,
        r#"axiom{R} \equals{SortExp{}, R}(Lbltok{}(), Lblword{}(\dv{SortTok{}}("7"))) [alias'Kywd'{}()]"#,
        r#"axiom{R} \equals{SortExp{}, R}(Lblnil{}(), Lblnum{}(\dv{SortFloat{}}("0.0"))) [alias'Kywd'{}()]"#,
        r#"axiom{R} \equals{SortExp{}, R}(Lblff{}(), Lblbyte{}(\dv{SortMInt{Sort8{}}}("255p8"))) [alias'Kywd'{}()]"#,
        r#"axiom{R} \equals{SortExp{}, R}(Lblwide{}(), Lblhalfword{}(\dv{SortMInt{Sort16{}}}("255p16"))) [alias'Kywd'{}()]"#,
    ]
    .join("\n");
    let unparser = Unparser::from_kore(FLOATS, &macros).expect("synthetic KORE");
    let print = |term: &str| {
        unparser
            .print_kore(&pattern(term), &Options::default())
            .text
    };
    let float = |text: &str| format!("Lblnum{{}}(\\dv{{SortFloat{{}}}}(\"{text}\"))");
    assert_eq!(print(&float("1.5")), "half");
    assert_eq!(print(&float("1.5000000000000000e+00p53x11")), "half");
    assert_eq!(print(&float("0.15000000000000000e1")), "half");
    assert_ne!(print(&float("2.5")), "half");
    // A binary32 `1.5` is another value than the binary64 `1.5`, and `-0.0` another than `0.0`.
    assert_ne!(print(&float("1.5f")), "half");
    assert_eq!(print(&float("0.0")), "nil");
    assert_ne!(print(&float("-0.0")), "nil");
    // A machine integer is its residue at its width: `-1p8` is `255p8`, `-1p16` is not `255p16`.
    let mint = |symbol: &str, width: &str, text: &str| {
        format!("{symbol}{{}}(\\dv{{SortMInt{{Sort{width}{{}}}}}}(\"{text}\"))")
    };
    assert_eq!(print(&mint("Lblbyte", "8", "-1p8")), "ff");
    assert_ne!(print(&mint("Lblbyte", "8", "254p8")), "ff");
    assert_eq!(print(&mint("Lblhalfword", "16", "255p16")), "wide");
    assert_ne!(print(&mint("Lblhalfword", "16", "-1p16")), "wide");
    assert_eq!(print("Lblint{}(\\dv{SortInt{}}(\"07\"))"), "seven");
    assert_ne!(print("Lblint{}(\\dv{SortInt{}}(\"8\"))"), "seven");
    assert_ne!(print("Lblword{}(\\dv{SortTok{}}(\"07\"))"), "tok");
    assert_eq!(print("Lblword{}(\\dv{SortTok{}}(\"7\"))"), "tok");
}

/// The printer lists each alias clause it reverses with its label and the tokens its subject
/// writes, each at the position it stands at, printed. Told which clauses to reverse, it reverses
/// only those: a clause whose label it is not given, or an axiom with no label, prints nothing
/// backwards; reversing every alias again restores them.
#[test]
fn only_the_clauses_named_reversed_print_backwards() {
    let macros = [("1", " label{}(\"clause1\")"), ("2", " label{}(\"clause2\")"), ("3", "")]
        .iter()
        .map(|(literal, label)| {
            let label = if label.is_empty() {
                String::new()
            } else {
                format!(",{label}")
            };
            format!(
                "axiom{{R}} \\equals{{SortExp{{}}, R}}(Lblf{{}}(\\and{{SortExp{{}}}}(\\dv{{SortExp{{}}}}(\"{literal}\"), VarX:SortExp{{}})), Lblg{{}}(VarX:SortExp{{}})) [alias'Kywd'{{}}(){label}]"
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    let unparser = Unparser::from_kore(SYNTHETIC, &macros).expect("synthetic KORE");
    let listed = |unparser: &Unparser| {
        unparser
            .reversed_clauses()
            .iter()
            .map(|clause| {
                let tokens = clause
                    .tokens
                    .iter()
                    .map(|token| format!("{} at {}", token.printed, token.position))
                    .collect::<Vec<_>>();
                format!("{:?}: {}", clause.label, tokens.join(", "))
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        listed(&unparser),
        [
            "Some(\"clause1\"): 1 at SortExp{}",
            "Some(\"clause2\"): 2 at SortExp{}",
            "None: 3 at SortExp{}"
        ]
    );
    assert_eq!(
        unparser.clause_labels().into_iter().collect::<Vec<_>>(),
        ["clause1", "clause2"]
    );
    let printed = |printer: &Unparser| {
        ["1", "2", "3"].map(|literal| {
            printer
                .print_kore(
                    &pattern(&format!("Lblg{{}}(\\dv{{SortExp{{}}}}(\"{literal}\"))")),
                    &Options::default(),
                )
                .text
        })
    };
    assert_eq!(printed(&unparser), ["f ( 1 )", "f ( 2 )", "f ( 3 )"]);
    let reversing = unparser.reversing_only(|label| label == "clause2" || label == "unknown");
    assert_eq!(printed(&reversing), ["g ( 1 )", "f ( 2 )", "g ( 3 )"]);
    assert_eq!(listed(&reversing), ["Some(\"clause2\"): 2 at SortExp{}"]);
    assert_eq!(
        printed(&reversing.reversing_every_alias()),
        ["f ( 1 )", "f ( 2 )", "f ( 3 )"]
    );
}

/// A conjunct whose variable the result's match leaves unbound takes the term the bound
/// conjuncts determine, so the printed application expands back to the matched term.
#[test]
fn a_conjunct_the_result_does_not_bind_takes_the_bound_conjuncts_term() {
    let unparser = synthetic(
        "Lblf{}(\\and{SortExp{}}(VarY:SortExp{}, VarX:SortExp{})), Lblg{}(VarX:SortExp{})",
        "alias'Kywd'{}()",
    );
    let printed = unparser.print_kore(&pattern("Lblg{}(Lbla{}())"), &Options::default());
    assert_eq!(printed.text, "f ( a )");
}

/// An alias whose subject holds its whole result, `f(g(x)) => g(x)`, reaches `macros.kore` with
/// the result a variable conjoined in the subject, `f(\and(g(X), V)) = V`; that right side matches
/// every term, and the term reversed holds the term again, so it is not reversed: printing ends,
/// and prints the term as it is.
#[test]
fn an_alias_whose_result_is_a_variable_is_not_reversed() {
    on_large_stack(|| {
        // The second axiom makes `g` a head that reversal tries.
        let macros = format!(
            "axiom{{R}} \\equals{{SortExp{{}}, R}}(Lblf{{}}(\\and{{SortExp{{}}}}(Lblg{{}}(VarX:SortExp{{}}), VarV:SortExp{{}})), VarV:SortExp{{}}) [alias'Kywd'{{}}()]\naxiom{{R}} \\equals{{SortExp{{}}, R}}({F_OF_X}, Lblg{{}}(Lblg{{}}(VarX:SortExp{{}}))) [alias'Kywd'{{}}()]"
        );
        let unparser = Unparser::from_kore(SYNTHETIC, &macros).expect("synthetic KORE");
        let printed = unparser.print_kore(&pattern("Lblg{}(Lbla{}())"), &Options::default());
        assert_eq!(printed.text, "g ( a )");
    });
}

/// An unparser of `axioms`, each `LEFT, RIGHT` of an `alias` axiom.
fn aliases(axioms: &[&str]) -> Unparser {
    let macros = axioms
        .iter()
        .map(|axiom| format!("axiom{{R}} \\equals{{SortExp{{}}, R}}({axiom}) [alias'Kywd'{{}}()]"))
        .collect::<Vec<_>>()
        .join("\n");
    Unparser::from_kore(SYNTHETIC, &macros).expect("synthetic KORE")
}

fn printed(unparser: &Unparser, term: &str) -> String {
    unparser
        .print_kore(&pattern(term), &Options::default())
        .text
}

/// A variable that only a later conjunction binds (`p(x, g(x)) => k(g(x))`, emitted as
/// `p(X, \and(g(X), V)) = k(V)`) takes its value before the left side is printed, in either
/// order of the subject's arguments.
#[test]
fn a_variable_a_later_conjunction_binds_prints_its_value() {
    let unparser = aliases(&[
        "Lblp{}(VarX:SortExp{}, \\and{SortExp{}}(Lblg{}(VarX:SortExp{}), VarV:SortExp{})), Lblk{}(VarV:SortExp{})",
        "Lblp{}(\\and{SortExp{}}(Lblg{}(VarX:SortExp{}), VarV:SortExp{}), VarX:SortExp{}), Lblf{}(VarV:SortExp{})",
    ]);
    assert_eq!(
        printed(&unparser, "Lblk{}(Lblg{}(Lbla{}()))"),
        "p ( a , g ( a ) )"
    );
    assert_eq!(
        printed(&unparser, "Lblf{}(Lblg{}(Lbla{}()))"),
        "p ( g ( a ) , a )"
    );
}

/// A conjunction inside a conjunct is resolved once the outer one gives it a value, and its
/// conjuncts must agree too: `p(g(1) #as V, ..)`-like nesting reverses `k(g(1))` and not
/// `k(g(5))`.
#[test]
fn a_nested_conjunction_resolves_and_must_agree() {
    let unparser = aliases(&[
        "Lblp{}(\\and{SortExp{}}(Lblg{}(\\and{SortExp{}}(\\dv{SortExp{}}(\"1\"), VarY:SortExp{})), VarV:SortExp{}), VarY:SortExp{}), Lblk{}(VarV:SortExp{})",
    ]);
    assert_eq!(
        printed(&unparser, "Lblk{}(Lblg{}(\\dv{SortExp{}}(\"1\")))"),
        "p ( g ( 1 ) , 1 )"
    );
    assert_eq!(
        printed(&unparser, "Lblk{}(Lblg{}(\\dv{SortExp{}}(\"5\")))"),
        "k ( g ( 5 ) )"
    );
}

/// A clause whose subject writes a term its own result matches (`fc(kk(1), x) => kk(x)`) prints
/// `k(5)` once: the term it writes is reversed again only on the chain that applied it, where a
/// non-recursive alias applies once, and the value the match bound is not reversed again.
#[test]
fn a_subject_writing_its_result_head_reverses_once() {
    on_large_stack(|| {
        let unparser = aliases(&[
            "Lblp{}(Lblk{}(\\dv{SortExp{}}(\"1\")), VarX:SortExp{}), Lblk{}(VarX:SortExp{})",
        ]);
        assert_eq!(
            printed(&unparser, "Lblk{}(\\dv{SortExp{}}(\"5\"))"),
            "p ( k ( 1 ) , 5 )"
        );
    });
}

/// Two clauses whose subjects write each other's result heads (`pa(kk(1), x) => tv(x)`,
/// `pb(tv(1), x) => kk(x)`) end too: each applies once on the chain.
#[test]
fn two_aliases_writing_each_others_heads_end() {
    on_large_stack(|| {
        let unparser = aliases(&[
            "Lblp{}(Lblk{}(\\dv{SortExp{}}(\"1\")), VarX:SortExp{}), Lblg{}(VarX:SortExp{})",
            "Lblp{}(Lblg{}(\\dv{SortExp{}}(\"1\")), VarX:SortExp{}), Lblk{}(VarX:SortExp{})",
        ]);
        assert_eq!(
            printed(&unparser, "Lblk{}(\\dv{SortExp{}}(\"5\"))"),
            "p ( p ( k ( 1 ) , 1 ) , 5 )"
        );
    });
}

/// A variable binds only a term of its sort or a subsort, as expansion binds it: `f(X:Other) =
/// g(X)` reverses `g(o)` and not `g(a)`, an `Exp`.
#[test]
fn a_variable_binds_only_a_term_of_its_sort() {
    let unparser = aliases(&["Lblf{}(VarX:SortOther{}), Lblg{}(VarX:SortOther{})"]);
    assert_eq!(printed(&unparser, "Lblg{}(Lblo{}())"), "f ( o )");
    assert_eq!(printed(&unparser, "Lblg{}(Lbla{}())"), "g ( a )");
}

/// A left side holding a connective other than a conjunction or a domain value has no one term
/// to print, so it is not reversed.
#[test]
fn a_left_side_with_another_connective_is_not_reversed() {
    let unparser = aliases(&["Lblf{}(\\not{SortExp{}}(VarX:SortExp{})), Lblg{}(VarX:SortExp{})"]);
    assert_eq!(printed(&unparser, "Lblg{}(Lbla{}())"), "g ( a )");
}

#[test]
fn an_unbounded_recursive_reversal_is_reported_not_looped() {
    on_large_stack(|| {
        let unparser = synthetic(&format!("{F_OF_X}, {F_OF_X}"), "alias-rec{}()");
        let printed = unparser.print_kore(&pattern("Lblf{}(Lbla{}())"), &Options::default());
        assert_eq!(printed.text, "f ( a )");
        assert_eq!(
            printed.warnings,
            vec![Warning::ReversalBound("Lblf".to_owned())]
        );
        assert_eq!(
            printed.warnings[0].to_string(),
            format!(
                "reversing the aliases of `f` did not finish within {REVERSAL_BOUND} applications; printed unreversed"
            )
        );
    });
}

#[test]
fn a_symbol_without_a_format_prints_as_kast_with_a_warning() {
    let unparser = synthetic(&format!("{F_OF_X}, {F_OF_G_OF_X}"), "alias'Kywd'{}()");
    let printed = unparser.print_kore(&pattern("Lblf{}(Lblh{}(Lbla{}()))"), &Options::default());
    assert_eq!(printed.text, "f ( h(a(.KList)) )");
    assert_eq!(
        printed.warnings,
        vec![Warning::Unprintable(vec!["Lblh".to_owned()])]
    );
    assert_eq!(
        printed.warnings[0].to_string(),
        "no production can print `h`; printed as KAST"
    );
}

#[test]
fn colours_follow_the_colors_list_and_report_a_short_list() {
    let unparser = synthetic(&format!("{F_OF_X}, {F_OF_G_OF_X}"), "alias'Kywd'{}()");
    let plain = unparser.print_kore(&pattern("Lblc{}()"), &Options::default());
    assert_eq!(plain.text, "c!");
    let colored = unparser.print_kore(&pattern("Lblc{}()"), &Options::default().with_color(true));
    assert_eq!(colored.text, "\x1b[38;5;196mc\x1b[0m!\x1b[0m");
    assert_eq!(
        colored.warnings,
        vec![Warning::ShortColors(vec!["Lblc".to_owned()])]
    );
}

#[test]
fn a_format_index_beyond_the_arguments_is_reported() {
    let unparser = synthetic(&format!("{F_OF_X}, {F_OF_G_OF_X}"), "alias'Kywd'{}()");
    let printed = unparser.print_kore(&pattern("Lblbad{}(Lbla{}())"), &Options::default());
    assert_eq!(printed.text, "bad ");
    assert_eq!(
        printed.warnings,
        vec![Warning::InvalidFormat(vec!["Lblbad".to_owned()])]
    );
}

#[test]
fn alphanumeric_order_compares_digit_runs_by_value() {
    use crate::abstract_term::alphanumeric;
    use std::cmp::Ordering::{Equal, Greater, Less};
    assert_eq!(alphanumeric("x2", "x10"), Less);
    assert_eq!(alphanumeric("x10", "x9"), Greater);
    assert_eq!(alphanumeric("b", "a1"), Greater);
    assert_eq!(alphanumeric("a", "a1"), Less);
    assert_eq!(alphanumeric("SetItem ( 100 )", "SetItem ( 9 )"), Greater);
    assert_eq!(alphanumeric("x", "x"), Equal);
}

#[test]
fn kore_names_decode_as_kprint_decodes_them() {
    assert_eq!(decode_kore("'Unds'Map'Unds'"), "_Map_");
    assert_eq!(decode_kore("'-LT-'k'-GT-'"), "<k>");
    assert_eq!(label_name("Lbl'Unds'Map'Unds'"), "_Map_");
    // kprint decodes `SCln` as `l`.
    assert_eq!(decode_kore("'SCln'"), "l");
    assert_eq!(
        enquote(b"a\"\\\n\t\x01\xc3"),
        "\"a\\\"\\\\\\n\\t\\x01\\xc3\""
    );
}

#[test]
fn string_values_quote_each_code_point_as_its_latin1_byte() {
    // k-rust stores `chr(193)` as the UTF-8 encoding of U+00C1; krun prints its byte.
    assert_eq!(enquote_string("A\u{c1}\n".as_bytes()), "\"A\\xc1\\n\"");
    assert_eq!(
        enquote_string("\u{c1}\u{100}\u{1f600}".as_bytes()),
        "\"\\xc1\\u0100\\U0001f600\""
    );
    assert_eq!(enquote_string(b"\xc1"), "\"\\xc1\"");
}

#[test]
fn result_floats_take_the_llvm_runtime_form_in_every_output() {
    let unparser = Unparser::from_kore(
        r#"[]
module FLOATS
  hooked-sort SortFloat{} [hook{}("FLOAT.Float")]
  sort SortText{} []
  sort SortExp{} []
  symbol Lblpair{}(SortFloat{}, SortText{}) : SortExp{} [format{}("pair ( %1 , %3 )"), terminals{}("110101")]
endmodule []
"#,
        "",
    )
    .expect("synthetic KORE");
    let native = pattern(
        r#"Lblpair{}(\dv{SortFloat{}}("-1.5000000000000000e+00p53x11"), \dv{SortText{}}("1.5p53x11"))"#,
    );
    let rewritten = unparser.llvm_floats(&native).expect("a Float to rewrite");
    // Only the domain value of the hooked Float sort changes.
    assert_eq!(
        rewritten.to_string(),
        r#"Lblpair{}(\dv{SortFloat{}}("-0.15000000000000000e1"), \dv{SortText{}}("1.5p53x11"))"#
    );
    // A result already in the LLVM form, or without a Float, is left as it is.
    assert!(unparser.llvm_floats(&rewritten).is_none());
    let printed = unparser.print_kore(&native, &Options::new(Mode::Pretty));
    assert!(
        printed.text.starts_with("pair ( -0.15000000000000000e1 ,"),
        "{}",
        printed.text
    );
}

const PARAMETRIC: &str = r#"[]
module PARAMETRIC
  sort SortInt{} []
  sort SortKItem{} []
  sort SortExp{} []
  sort SortString{} []
  sort SortWidth8{} []
  sort SortBox{S} []
  sort SortMInt{W} []
  symbol Lblwrap{S}(S) : S [format{}("wrap ( %1 )"), terminals{}("1101")]
  symbol Lblbox{S}(S) : SortBox{S} [format{}("box ( %1 )"), terminals{}("1101")]
  symbol Lblunbox{S}(SortBox{S}) : S [format{}("unbox ( %1 )"), terminals{}("1101")]
  symbol Lblholder{}(SortBox{SortKItem{}}) : SortExp{} [format{}("holder ( %1 )"), terminals{}("1101")]
  symbol Lblitem{}(SortKItem{}) : SortExp{} [format{}("item ( %1 )"), terminals{}("1101")]
  symbol Lblf{S}(S) : SortExp{} [format{}("f ( %1 )"), terminals{}("1101")]
  symbol Lblholder2{}(SortExp{}) : SortExp{} [format{}("holder2 ( %1 )"), terminals{}("1101")]
  symbol LblunparseKORE{S}(S) : SortString{} [format{}("unparseKORE ( %1 )"), terminals{}("1101")]
  symbol Lblbitwidth{W}(SortMInt{W}) : SortInt{} [format{}("bitwidth ( %1 )"), terminals{}("1101")]
  symbol Lblmint{W}(SortInt{}) : SortMInt{W} [format{}("mint ( %1 )"), terminals{}("1101")]
  symbol Lblh{}(SortKItem{}) : SortExp{} [format{}("h ( %1 )"), terminals{}("1101")]
endmodule []
"#;

/// A parametric application prints as its production's text only where that text fixes its
/// instance, by an argument read at exactly its declared sort's instance or by a position of
/// exactly its parametric result sort; elsewhere, where the text would read back at another
/// instance, it prints as its KORE pattern, with a warning.
#[test]
fn an_instance_no_text_fixes_prints_as_kore() {
    let unparser = Unparser::from_kore(PARAMETRIC, "").expect("parametric KORE");
    let one = r#"\dv{SortInt{}}("1")"#;
    let one_as_item = format!("inj{{SortInt{{}}, SortKItem{{}}}}({one})");
    let print = |term: &str| unparser.print_kore(&pattern(term), &Options::default());
    let readable = |term: &str, text: &str| {
        let printed = print(term);
        assert_eq!(
            (printed.text.as_str(), printed.warnings),
            (text, Vec::new()),
            "{term}"
        );
    };
    readable(&format!("Lblwrap{{SortInt{{}}}}({one})"), "wrap ( 1 )");
    let raised = format!("Lblwrap{{SortKItem{{}}}}({one_as_item})");
    let printed = print(&raised);
    assert_eq!(printed.text, pattern(&raised).to_string());
    assert_eq!(
        printed.warnings,
        vec![Warning::Instance(vec!["Lblwrap".to_owned()])]
    );
    assert_eq!(
        printed.warnings[0].to_string(),
        "no program text fixes the instance of `wrap`, which would read back at another; printed as KORE"
    );
    // Below the root, at a position of exactly `KItem` (a `<k>` item's): the bare parameter `S`
    // is below `KItem` at every instance, so the position fixes nothing.
    let item = print(&format!("Lblitem{{}}({raised})"));
    assert_eq!(
        (item.text.clone(), item.warnings),
        (
            format!("item ( {} )", pattern(&raised)),
            vec![Warning::Instance(vec!["Lblwrap".to_owned()])]
        )
    );
    // A result sort that does not mention the parameter fixes nothing at any position: `f(1)`
    // reads back as `f{Int}(1)`.
    let f = format!("Lblf{{SortKItem{{}}}}({one_as_item})");
    let held = print(&format!("Lblholder2{{}}({f})"));
    assert_eq!(
        (held.text.clone(), held.warnings),
        (
            format!("holder2 ( {} )", pattern(&f)),
            vec![Warning::Instance(vec!["Lblf".to_owned()])]
        )
    );
    readable(
        &format!("Lblholder2{{}}(Lblf{{SortInt{{}}}}({one}))"),
        "holder2 ( f ( 1 ) )",
    );
    // The prelude's shapes: `{S} String ::= #unparseKORE(S)` is fixed only by its argument;
    // `{W} Int ::= bitwidthMInt(MInt{W})` by an argument of exactly `MInt{W}`'s instance.
    let unparsed = format!("LblunparseKORE{{SortKItem{{}}}}({one_as_item})");
    assert_eq!(print(&unparsed).text, pattern(&unparsed).to_string());
    readable(
        &format!("LblunparseKORE{{SortInt{{}}}}({one})"),
        "unparseKORE ( 1 )",
    );
    readable(
        &format!("Lblbitwidth{{SortWidth8{{}}}}(Lblmint{{SortWidth8{{}}}}({one}))"),
        "bitwidth ( mint ( 1 ) )",
    );
    // An argument of a parametric sort met exactly fixes the parameter it mentions: `Box{Int}`
    // is below `Box{S}` only at `S = Int`.
    readable(
        &format!("Lblunbox{{SortInt{{}}}}(Lblbox{{SortInt{{}}}}({one}))"),
        "unbox ( box ( 1 ) )",
    );
    let boxed = format!("Lblbox{{SortKItem{{}}}}({one_as_item})");
    readable(&format!("Lblholder{{}}({boxed})"), "holder ( box ( 1 ) )");
    let injected = format!("inj{{SortBox{{SortKItem{{}}}}, SortKItem{{}}}}({boxed})");
    assert_eq!(print(&injected).text, pattern(&boxed).to_string());
}

/// An instance is judged where the application stands in the printed tree, after alias
/// reversal: the alias `h(X:KItem) => holder(X)` moves `box{KItem}(1)` from `holder`'s exact
/// `Box{KItem}` argument to `h`'s `KItem` one, under an injection, where `h(box(1))` would read
/// back at `box{Int}`.
#[test]
fn an_instance_is_judged_where_reversal_prints_it() {
    let macros = r"axiom{R} \equals{SortExp{}, R}(Lblh{}(inj{SortBox{SortKItem{}}, SortKItem{}}(VarX:SortBox{SortKItem{}})), Lblholder{}(VarX:SortBox{SortKItem{}})) [alias'Kywd'{}()]";
    let unparser = Unparser::from_kore(PARAMETRIC, macros).expect("parametric KORE");
    let boxed = r#"Lblbox{SortKItem{}}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")))"#;
    let printed = unparser.print_kore(
        &pattern(&format!("Lblholder{{}}({boxed})")),
        &Options::default(),
    );
    assert_eq!(
        (printed.text.as_str(), printed.warnings.as_slice()),
        (
            format!("h ( {} )", pattern(boxed)).as_str(),
            [Warning::Instance(vec!["Lblbox".to_owned()])].as_slice()
        )
    );
}

/// How `term`, a KORE pattern over `lists.k`, prints in [`Mode::Pretty`] (`spelled` lists or
/// K's spelling), its spaces collapsed, beside the sorts of the empty lists it says no text
/// writes where they stand.
fn spelled_list(unparser: &Unparser, term: &str, spelled: bool) -> (String, Vec<String>) {
    let printed = unparser.print_kore(
        &pattern(term),
        &Options {
            list_spelling: if spelled {
                ListSpelling::Program
            } else {
                ListSpelling::K
            },
            ..Options::new(Mode::Pretty)
        },
    );
    let mut unwritten = Vec::new();
    for warning in printed.warnings {
        match warning {
            Warning::EmptyList(sorts) => unwritten = sorts,
            other => panic!("{term}: {other}"),
        }
    }
    (
        printed
            .text
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" "),
        unwritten,
    )
}

const ONE: &str = r#"\dv{SortInt{}}("1")"#;
const TWO: &str = r#"\dv{SortInt{}}("2")"#;
const THREE: &str = r#"\dv{SortInt{}}("3")"#;
const INTS_NIL: &str = "LblintsNil{}()";

/// The `Ints` list of `items`, in KORE.
fn ints(items: &[&str]) -> String {
    items.iter().rev().fold(INTS_NIL.to_owned(), |tail, item| {
        format!("LblintsCons{{}}({item}, {tail})")
    })
}

/// The `Gaps` list of `items`, in KORE.
fn gaps(items: &[&str]) -> String {
    items
        .iter()
        .rev()
        .fold("LblgapsNil{}()".to_owned(), |tail, item| {
            format!("LblgapsCons{{}}({item}, {tail})")
        })
}

/// Each `(term, text, sorts)`: `term`, over `lists.k`, prints as `text` (spaces collapsed), and
/// says no text writes the empty lists of `sorts` where they stand.
fn check_spellings(cases: Vec<(String, &'static str, Vec<String>)>) {
    on_large_stack(move || {
        let fixture = Fixture::compile("lists");
        for (term, text, unwritten) in cases {
            assert_eq!(
                spelled_list(&fixture.unparser, &term, true),
                (text.to_owned(), unwritten),
                "{term}"
            );
        }
        // K's spelling, as a caller whose print did not read back asks for it, stated.
        assert_eq!(
            spelled_list(
                &fixture.unparser,
                &format!("Lblints{{}}({})", ints(&[ONE])),
                false
            ),
            ("ints ( 1 , .Ints )".to_owned(), vec!["Ints".to_owned()])
        );
    });
}

/// An empty list of `lists.k` prints as no text only where nothing else reads that text: not
/// beside another list's text, nor where another production writes the same text (`f()`), nor
/// as the one element of a list through a production that writes only its argument, nor where
/// two lists below one sort, or every list (a collection's `KItem`), read it. The greater
/// overload's terminator is one reading with its more specific overload's. A `NeList` whose
/// elements can be empty reads no text as its one empty element.
#[test]
fn an_empty_list_is_no_text_only_where_nothing_else_reads_it() {
    let stated = |sort: &str| vec![sort.to_owned()];
    check_spellings(vec![
        (format!("Lblints{{}}({INTS_NIL})"), "ints ( )", vec![]),
        // A cell's content alone, at its own sort.
        (INTS_NIL.to_owned(), "", vec![]),
        (
            format!("Lblcall{{}}({INTS_NIL})"),
            "f ( .Ints )",
            stated("Ints"),
        ),
        (format!("Lblcall{{}}({})", ints(&[ONE])), "f ( 1 )", vec![]),
        (
            format!("Lbltwo{{}}({INTS_NIL}, {})", ints(&[ONE])),
            "two .Ints 1",
            stated("Ints"),
        ),
        (
            format!("Lblrows{{}}(LblrowsCons{{}}({INTS_NIL}, LblrowsNil{{}}()))"),
            "rows ( .Ints )",
            stated("Ints"),
        ),
        (
            "Lblrows{}(LblrowsNil{}())".to_owned(),
            "rows ( .Rows )",
            stated("Rows"),
        ),
        (
            format!(
                "Lblrows{{}}(LblrowsCons{{}}({INTS_NIL}, LblrowsCons{{}}({}, LblrowsNil{{}}())))",
                ints(&[ONE])
            ),
            "rows ( ; 1 )",
            vec![],
        ),
        (
            format!(
                "Lblrows{{}}(LblrowsCons{{}}({}, LblrowsCons{{}}({INTS_NIL}, LblrowsNil{{}}())))",
                ints(&[ONE])
            ),
            "rows ( 1 ; )",
            vec![],
        ),
        (
            format!("Lblbands{{}}(LblbandsCons{{}}({INTS_NIL}, LblbandsNil{{}}()))"),
            "bands ( )",
            vec![],
        ),
        (
            format!(
                "Lblbands{{}}(LblbandsCons{{}}({INTS_NIL}, LblbandsCons{{}}({INTS_NIL}, LblbandsNil{{}}())))"
            ),
            "bands ( ; )",
            vec![],
        ),
        (
            "Lblalts{}(LblaltsNil{}())".to_owned(),
            "alts ( .Alts )",
            stated("Alts"),
        ),
        (
            format!("Lblws{{}}(LblwsCons{{}}(Lblwrap{{}}({INTS_NIL}), LblwsNil{{}}()))"),
            "ws ( .Ints )",
            stated("Ints"),
        ),
        (
            format!(
                "Lblws{{}}(LblwsCons{{}}(Lblwrap{{}}({INTS_NIL}), LblwsCons{{}}(Lblwrap{{}}({INTS_NIL}), LblwsNil{{}}())))"
            ),
            "ws ( ; )",
            vec![],
        ),
        (
            format!("Lblseq{{}}(inj{{SortInts{{}}, SortSeq{{}}}}({INTS_NIL}))"),
            "seq ( .Ints )",
            stated("Ints"),
        ),
        ("Lblexps{}(LblexpsNil{}())".to_owned(), "exps ( )", vec![]),
        (
            "Lblexps{}(inj{SortVals{}, SortExps{}}(LblvalsNil{}()))".to_owned(),
            "exps ( )",
            vec![],
        ),
        (
            format!(
                "Lbl'UndsPipe'-'-GT-Unds'{{}}(inj{{SortInt{{}}, SortKItem{{}}}}({ONE}), inj{{SortInts{{}}, SortKItem{{}}}}({INTS_NIL}))"
            ),
            "1 |-> .Ints",
            stated("Ints"),
        ),
    ]);
}

/// A list of `lists.k` prints its last element alone, without its terminator, except where the
/// text after it would continue it: its own separator before another `Ints`, or, for a
/// juxtaposed list, another argument's text.
#[test]
fn a_list_ends_without_its_terminator_only_where_nothing_continues_it() {
    let stated = |sort: &str| vec![sort.to_owned()];
    check_spellings(vec![
        (
            format!("Lblints{{}}({})", ints(&[ONE])),
            "ints ( 1 )",
            vec![],
        ),
        (
            format!("Lblints{{}}({})", ints(&[ONE, TWO])),
            "ints ( 1 , 2 )",
            vec![],
        ),
        (
            format!("Lbltwo{{}}({}, {})", ints(&[ONE]), ints(&[TWO])),
            "two 1 2",
            vec![],
        ),
        (
            format!("Lblpair{{}}({}, {})", ints(&[ONE]), ints(&[TWO])),
            "pair ( 1 , .Ints , 2 )",
            stated("Ints"),
        ),
        (
            format!("Lblcnt{{}}({}, {TWO})", ints(&[ONE])),
            "cnt ( 1 , 2 )",
            vec![],
        ),
        (
            format!("Lblgaps{{}}({})", gaps(&[ONE, TWO])),
            "gaps ( 1 2 )",
            vec![],
        ),
        (
            format!("Lbljuxt{{}}({}, {})", gaps(&[ONE]), gaps(&[TWO, THREE])),
            "juxt 1 .Gaps 2 3",
            stated("Gaps"),
        ),
        (
            format!(
                "Lblseq{{}}(inj{{SortGaps{{}}, SortSeq{{}}}}({}))",
                gaps(&[ONE])
            ),
            "seq ( 1 )",
            vec![],
        ),
    ]);
}

/// A list cell as a run's end holds one: `cat` is the associative concatenation, `item` a list
/// item, whose element stands under an injection as a `KItem` does.
const LONG_LIST: &str = r#"[]
module LONG-LIST
  sort SortInt{} [hook{}("INT.Int")]
  sort SortEvent{} []
  sort SortKItem{} []
  sort SortList{} []
  sort SortCell{} []
  symbol Lblevent{}(SortInt{}, SortInt{}) : SortEvent{} [format{}("event ( %1 , %2 )"), terminals{}("110101")]
  symbol Lblitem{}(SortKItem{}) : SortList{} [format{}("ListItem ( %1 )"), terminals{}("1101")]
  symbol Lblcat{}(SortList{}, SortList{}) : SortList{} [assoc{}(), format{}("%1 %2"), terminals{}("00")]
  symbol Lblbus{}(SortList{}) : SortCell{} [format{}("<bus>%i%n%1%d%n</bus>"), terminals{}("101")]
endmodule []
"#;

/// The `<bus>` cell of `length` events, its list nested to the right as the backend returns
/// it, and its print.
fn long_list(length: usize) -> (Pattern, String) {
    use k_rust::kore::ast::{Sort, Symbol};
    let sort = |name: &str| Sort::Application {
        name: name.to_owned(),
        arguments: Vec::new(),
    };
    let apply =
        |name: &str, sort_parameters: Vec<Sort>, arguments: Vec<Pattern>| Pattern::Application {
            symbol: Symbol {
                name: name.to_owned(),
                sort_parameters,
            },
            arguments,
        };
    let int = |value: usize| Pattern::DomainValue {
        sort: sort("SortInt"),
        value: value.to_string().into(),
    };
    let item = |index: usize| {
        apply(
            "Lblitem",
            Vec::new(),
            vec![apply(
                "inj",
                vec![sort("SortEvent"), sort("SortKItem")],
                vec![apply(
                    "Lblevent",
                    Vec::new(),
                    vec![int(index), int(index % 256)],
                )],
            )],
        )
    };
    let text = |index: usize| format!("ListItem ( event ( {index} , {} ) )", index % 256);
    let mut list = item(length - 1);
    for index in (0..length - 1).rev() {
        list = apply("Lblcat", Vec::new(), vec![item(index), list]);
    }
    let items = (0..length).map(text).collect::<Vec<_>>().join(" ");
    (
        apply("Lblbus", Vec::new(), vec![list]),
        format!("<bus>\n  {items}\n</bus>"),
    )
}

/// Print `cell` on a thread of its own with `stack` bytes of stack; the print, and the nodes of
/// the printer's term model that it copied, of which it may copy `budget`.
fn print_counted(cell: Pattern, stack: usize, budget: u64) -> (Printed, u64) {
    std::thread::Builder::new()
        .stack_size(stack)
        .spawn(move || {
            let unparser = Unparser::from_kore(LONG_LIST, "").expect("KORE");
            crate::node::copies::within(budget, || unparser.print_kore(&cell, &Options::default()))
        })
        .expect("spawn")
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}

/// The nodes of the printer's term model for [`long_list`]'s cell of `length` events: the cell,
/// a concatenation between two events, and seven an event (its item, injection and event, and
/// two domain values each over its text).
const fn long_list_nodes(length: u64) -> u64 {
    1 + (length - 1) + 7 * length
}

/// A list cell prints in time and memory linear in its length, on any thread.
///
/// The print copies a number of nodes proportional to the term's, where a pass that copies each
/// tail of the list before it descends into it copies `length²/2` events: the budget stops such
/// a pass at its first copy beyond it, long before it takes the memory of its copies. The
/// thread's stack is 20 bytes for each of the list's levels, so a pass that takes a frame of the
/// thread's stack per level, or releases the term so, overflows it.
#[test]
fn a_long_list_prints_with_copies_linear_in_its_length_on_a_small_stack() {
    const LENGTH: usize = 50_000;
    let (cell, expected) = long_list(LENGTH);
    let nodes = long_list_nodes(LENGTH as u64);
    let (printed, copied) = print_counted(cell, 1 << 20, 4 * nodes);
    assert_eq!(printed.warnings, []);
    assert!(printed.text == expected, "the print of {LENGTH} events");
    assert!(copied <= 4 * nodes, "{copied} copies of {nodes} nodes");
}

/// The copies a print makes of each node do not grow with the list: the count at twice the
/// length is at most twice the count.
#[test]
fn a_list_twice_as_long_prints_with_twice_the_copies() {
    let copies = |length: usize| {
        let (cell, expected) = long_list(length);
        let (printed, copied) = print_counted(cell, 1 << 20, u64::MAX);
        assert_eq!(printed.text, expected);
        copied
    };
    let (short, long) = (copies(200), copies(400));
    eprintln!("copies: {short} at 200 events, {long} at 400");
    assert!(long <= 2 * short, "{short} copies at 200, {long} at 400");
}

#[test]
fn try_print_kore_with_max_depth_rejects_deep_terms_and_nary_connectives() {
    let unparser = Unparser::from_kore(LONG_LIST, "").expect("KORE");
    let (shallow, expected) = long_list(8);
    let printed = unparser
        .try_print_kore_with_max_depth(&shallow, &Options::default(), 64)
        .expect("shallow term within depth bound");
    assert_eq!(printed.text, expected);

    let (deep, _) = long_list(300);
    let error = unparser
        .try_print_kore_with_max_depth(&deep, &Options::default(), 64)
        .expect_err("deep term must be rejected before recursion");
    assert!(
        error.to_string().contains("exceeds maximum unparse depth"),
        "{error}"
    );

    // An n-ary `\and` of 100 shallow leaves expands into a 100-deep binary tree under
    // `unflatten_and_or`, so it must also be caught by the pre-flight depth check.
    let sort_int = k_rust::kore::ast::Sort::Application {
        name: "SortInt".to_owned(),
        arguments: Vec::new(),
    };
    let leaf = Pattern::DomainValue {
        sort: sort_int.clone(),
        value: "1".into(),
    };
    let wide_and = Pattern::And {
        sort: sort_int,
        arguments: vec![leaf; 100],
    };
    let error = unparser
        .try_print_kore_with_max_depth(&wide_and, &Options::default(), 64)
        .expect_err("wide n-ary \\and must be rejected before unflatten_and_or");
    assert!(
        error.to_string().contains("exceeds maximum unparse depth"),
        "{error}"
    );
}

#[test]
fn try_print_kore_with_max_depth_rejects_balanced_ac_or_cyclic_alias_deep_sort_and_brackets() {
    // 1. Shallow balanced AC collection tree (depth 8, 128 leaves) flattens into a 128-deep spine
    //    under `sort_collections` and must be rejected when `max_depth` is 64.
    const AC_SYNTAX: &str = r#"[]
module AC
  sort SortBag{} []
  sort SortItem{} []
  symbol Lblbag{}(SortBag{}, SortBag{}) : SortBag{}
    [assoc{}(), comm{}(), format{}("%1 %2"), unit{}("Lblunit")]
  symbol Lblunit{}() : SortBag{} [format{}(".Bag")]
  symbol Lblitem{}(SortInt{}) : SortBag{} [format{}("i(%1)")]
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
endmodule []"#;
    let ac = Unparser::from_kore(AC_SYNTAX, "").expect("AC syntax");
    let int_sort = k_rust::kore::ast::Sort::Application {
        name: "SortInt".to_owned(),
        arguments: Vec::new(),
    };
    let sym = |name: &str| k_rust::kore::ast::Symbol {
        name: name.to_owned(),
        sort_parameters: Vec::new(),
    };
    let mut leaves: Vec<Pattern> = (0..128)
        .map(|i| Pattern::Application {
            symbol: sym("Lblitem"),
            arguments: vec![Pattern::DomainValue {
                sort: int_sort.clone(),
                value: i.to_string().into(),
            }],
        })
        .collect();
    while leaves.len() > 1 {
        let mut next = Vec::with_capacity(leaves.len() / 2);
        let mut iter = leaves.into_iter();
        while let (Some(l), Some(r)) = (iter.next(), iter.next()) {
            next.push(Pattern::Application {
                symbol: sym("Lblbag"),
                arguments: vec![l, r],
            });
        }
        leaves = next;
    }
    let balanced_bag = leaves.pop().unwrap();
    let error = ac
        .try_print_kore_with_max_depth(&balanced_bag, &Options::default(), 64)
        .expect_err("balanced AC collection exceeding max_depth on flatten must be rejected");
    assert!(
        error.to_string().contains("exceeds maximum unparse depth"),
        "{error}"
    );

    // 2. Shallow balanced `\or` tree with 128 distinct disjuncts must be rejected by `dedupe_disjuncts`.
    let mut disjuncts: Vec<Pattern> = (0..128)
        .map(|i| Pattern::DomainValue {
            sort: int_sort.clone(),
            value: i.to_string().into(),
        })
        .collect();
    while disjuncts.len() > 1 {
        let mut next = Vec::with_capacity(disjuncts.len() / 2);
        let mut iter = disjuncts.into_iter();
        while let (Some(l), Some(r)) = (iter.next(), iter.next()) {
            next.push(Pattern::Or {
                sort: int_sort.clone(),
                arguments: vec![l, r],
            });
        }
        disjuncts = next;
    }
    let balanced_or = disjuncts.pop().unwrap();
    let error = ac
        .try_print_kore_with_max_depth(&balanced_or, &Options::default(), 64)
        .expect_err("balanced \\or exceeding max_depth on dedupe_disjuncts must be rejected");
    assert!(
        error.to_string().contains("exceeds maximum unparse depth"),
        "{error}"
    );

    // 3. Cyclic `alias-rec` reversal must trip `max_depth` instead of recursing to `REVERSAL_BOUND`.
    let cyc = synthetic(&format!("{F_OF_X}, {F_OF_X}"), "alias-rec{}()");
    let shallow_f = pattern("Lblf{}(Lbla{}())");
    let error = cyc
        .try_print_kore_with_max_depth(&shallow_f, &Options::default(), 32)
        .expect_err("cyclic alias-rec reversal must be bounded by max_depth");
    assert!(
        error.to_string().contains("exceeds maximum unparse depth"),
        "{error}"
    );

    // 4. Deep `Sort` nesting must be rejected by `check_pattern_depth`.
    let mut deep_sort = int_sort.clone();
    for _ in 0..80 {
        deep_sort = k_rust::kore::ast::Sort::Application {
            name: "SortWrap".to_owned(),
            arguments: vec![deep_sort],
        };
    }
    let deep_sort_pat = Pattern::Top { sort: deep_sort };
    let error = ac
        .try_print_kore_with_max_depth(&deep_sort_pat, &Options::default(), 64)
        .expect_err("deep Sort nesting must be rejected before printing");
    assert!(
        error.to_string().contains("exceeds maximum unparse depth"),
        "{error}"
    );

    // 5. Bracket insertion doubling tree depth past `max_depth` must be rejected before printing.
    const BRACKET_SYNTAX: &str = r#"[]
module BRK
  sort SortE{} []
  symbol Lblmul{}(SortE{}, SortE{}) : SortE{} [format{}("%1 * %2"), left{}(Lblmul{}()), priorities{}(Lbladd{}())]
  symbol Lbladd{}(SortE{}, SortE{}) : SortE{} [format{}("%1 + %2"), left{}(Lbladd{}())]
  symbol Lblbrk{}(SortE{}) : SortE{} [bracket{}(), format{}("( %1 )")]
  symbol Lbla{}() : SortE{} [format{}("a")]
endmodule []"#;
    let brk = Unparser::from_kore(BRACKET_SYNTAX, "").expect("bracket syntax");
    let a = Pattern::Application {
        symbol: sym("Lbla"),
        arguments: Vec::new(),
    };
    // Depth 12 alternating `mul(add(..., a), a)`: each `add` inside `mul` inserts a bracket,
    // growing output depth past 16 while input depth is only 12.
    let mut expr = a.clone();
    for _ in 0..5 {
        let added = Pattern::Application {
            symbol: sym("Lbladd"),
            arguments: vec![expr, a.clone()],
        };
        expr = Pattern::Application {
            symbol: sym("Lblmul"),
            arguments: vec![added, a.clone()],
        };
    }
    let error = brk
        .try_print_kore_with_max_depth(&expr, &Options::default(), 14)
        .expect_err("bracket expansion exceeding max_depth must be rejected before printing");
    assert!(
        error.to_string().contains("exceeds maximum unparse depth"),
        "{error}"
    );

    // 6. Non-recursive depth-amplifying alias `h(w(w(w(X)))) => g(X)` applied bottom-up to
    //    `g^20(a)` (input depth 22) grows output height to 81 > max_depth(40) and must be rejected
    //    inside `Reverser::try_expand` before any deep clone/comparison runs.
    const AMP_SYNTAX: &str = r#"[]
module AMP
  sort SortS{} []
  symbol Lblh{}(SortS{}) : SortS{} [format{}("h(%1)")]
  symbol Lblw{}(SortS{}) : SortS{} [format{}("w(%1)")]
  symbol Lblg{}(SortS{}) : SortS{} [format{}("g(%1)")]
  symbol Lbla{}() : SortS{} [format{}("a")]
endmodule []"#;
    const AMP_MACROS: &str = r#"
axiom{R} \equals{SortS{}, R}(
  Lblh{}(Lblw{}(Lblw{}(Lblw{}(X:SortS{})))),
  Lblg{}(X:SortS{})
) [alias'Kywd'{}()]
"#;
    let amp = Unparser::from_kore(AMP_SYNTAX, AMP_MACROS).expect("amplifying unparser");
    let mut g_chain = Pattern::Application {
        symbol: sym("Lbla"),
        arguments: Vec::new(),
    };
    for _ in 0..20 {
        g_chain = Pattern::Application {
            symbol: sym("Lblg"),
            arguments: vec![g_chain],
        };
    }
    let error = amp
        .try_print_kore_with_max_depth(&g_chain, &Options::default(), 40)
        .expect_err("multiplicative alias height amplification must be rejected");
    assert!(
        error.to_string().contains("exceeds maximum unparse depth"),
        "{error}"
    );

    // 7. Malformed arity-0 AC or `\or` KORE patterns must not panic in `nest`.
    let empty_or = Pattern::Or {
        sort: int_sort.clone(),
        arguments: Vec::new(),
    };
    let _ = ac
        .try_print_kore_with_max_depth(&empty_or, &Options::default(), 64)
        .expect("empty \\or must not panic");
    let nested_empty_bag = Pattern::Application {
        symbol: sym("Lblbag"),
        arguments: vec![Pattern::Application {
            symbol: sym("Lblbag"),
            arguments: Vec::new(),
        }],
    };
    let _ = ac
        .try_print_kore_with_max_depth(&nested_empty_bag, &Options::default(), 64)
        .expect("arity-0 AC child must not panic");
}
