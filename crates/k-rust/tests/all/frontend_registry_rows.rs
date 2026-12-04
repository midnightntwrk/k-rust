//! What krust's K frontend does at the registry rows it answers
//! (`k_rust_backend::registry_rows::FRONTEND_ROWS`), on the catalogue's committed texts, each
//! beside a contrast that shows the cause; and at a settled frontend text that has no row.
//!
//! - `literal-equal-prec-regex` (`kk:t434-literal-equal-prec-regex`, default literal-first): a
//!   literal token production and a regex matching it at its whole length, both at `prec(2)`.
//!   The program parser lexes `abc` as the literal by the default, parsing `kw(abc)` and
//!   failing to parse `name(abc)` as an ordinary failure, and records the reading on both
//!   answers (`ParsedProgram::readings`, `ProgramParseError::readings`), as it does by
//!   `literal-own-prec-below-regex` (`kk:t433-literal-own-prec-before-regex`, default
//!   literal-first since KCore's rel51) beside a regex at a higher precedence.
//! - `literal-two-token-productions` (`kk:t430-literal-two-prec`, default `per-production` since
//!   KCore's rel51): one literal in two token productions at two precedences. The program
//!   parser lexes the literal as the token of the higher, so `bar(abc)` parses and `foo(abc)`
//!   fails as an ordinary failure, each recording the reading, as
//!   `literal-keyword-and-token-production` (`kk:t431-literal-keyword-and-token`, default
//!   `per-production-token`) lexes `abc` as `Foo`'s token at `prec(1)` above the keyword's
//!   default zero. Two tokens at the highest precedence, which neither row orders, still stop
//!   at the literal, the halt naming the row of the pairing ([`TIE_ROWS`]).
//! - `kk:t112-prio-owise-written-rejected`, settled at sentences-as-written, so no registry row:
//!   krust loads and compiles the text kompile rejects (the control that kills the evidence
//!   mutant `t112-not-a-definition-evidence`), and its run reads the rule's two marks as
//!   rule-owise-beside-priority's pick, which it records, or, strict, stops at
//!   `open(rule-owise-beside-priority)`.

use k_rust::{
    backend::{Backend, BackendOptions, ExecuteRequest, KoreExecutionResult, ReadingModeArg},
    builtin::embedded,
    definition::{AttributeKey, ResolvedDefinition, Sentence},
    inner::{
        HaltReason, LITERAL_FIRST, PER_PRODUCTION, PER_PRODUCTION_TOKEN, ParseError, ProgramParser,
        parse_readings,
    },
    k_rust_backend::{
        open_point::{Parameter, ParameterReading},
        registry_rows::{
            FRONTEND_ROWS, LITERAL_EQUAL_PREC_REGEX, LITERAL_KEYWORD_AND_TOKEN_PRODUCTION,
            LITERAL_OWN_PREC_BELOW_REGEX, LITERAL_TWO_TOKEN_PRODUCTIONS,
        },
    },
    kast::Sort,
    kompile::{
        CompilationBackend, CompileOptions, ConfigurationAssembler, ConfigurationError,
        ProgramGrammar, compile_loaded_definition,
    },
    kore::{
        ast::{Pattern, Sentence as KoreSentence},
        parser::{parse_definition, parse_pattern},
        printer::Printer,
    },
    outer::{LoadOptions, LoadedDefinition, ResolvedSource, load_with_options},
};

const T434_TEXT: &str = include_str!(
    "../../../../krs/semantics/kore/texts/t434-literal-equal-prec-regex/t434-literal-equal-prec-regex.k"
);
const T434_MODULE: &str = "T434-LITERAL-EQUAL-PREC-REGEX";
const T434_ENTRY: &str = "kk:t434-literal-equal-prec-regex";

const T112_TEXT: &str = include_str!(
    "../../../../krs/semantics/kore/texts/t112-prio-owise-written-rejected/t112-prio-owise-written-rejected.k"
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

/// The frontend rows at whose texts the program parser still halts where two tokens share the
/// highest precedence (`inner::HaltReason::TiedTokens`), which the row's default does not
/// order: the halt names the row with its default and ticket.
const TIE_ROWS: [&str; 2] = [
    LITERAL_TWO_TOKEN_PRODUCTIONS,
    LITERAL_KEYWORD_AND_TOKEN_PRODUCTION,
];

/// What the program parser does at a program of a lexer point's inputs, with the readings of
/// registry rows the answer records.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Outcome {
    /// The program parses; `$PGM`'s KORE pattern, read back by krust's KORE reader, is the
    /// one given.
    Parses(Pattern, Vec<ParameterReading>),
    /// An ordinary failure to parse, naming no catalogue entry.
    NoParse(Vec<ParameterReading>),
    /// Lexing stops at `abc`, citing the catalogue entry given.
    Halt(&'static str),
}

/// The outcomes of `programs` at `Pgm` under the main module's program parser of `source`.
/// A halt cites `halt_entry`.
fn outcomes(
    source: &str,
    module: &str,
    programs: &[&str],
    halt_entry: &'static str,
) -> Vec<Outcome> {
    let loaded = load("t434.k", source, module);
    let artifacts = compile_loaded_definition(&loaded, CompileOptions::default())
        .unwrap_or_else(|error| panic!("krust compiles the text: {error:?}"));
    let definition = loaded.into_definition();
    let resolved = ResolvedDefinition::resolve(&definition).expect("the definition resolves");
    let parser = ProgramParser::from_resolved(&resolved, module).expect("the program grammar");
    let grammar = ProgramGrammar::new(&definition).expect("the program grammar");
    let pgm = Sort::new("Pgm");
    programs
        .iter()
        .map(|program| match parser.parse(&pgm, program) {
            Ok(parsed) => {
                let mut assembler = ConfigurationAssembler::new(
                    &grammar,
                    module,
                    module,
                    &artifacts.configuration_variables,
                );
                // `$PGM`'s KORE is the program's only under the readings its parse took, so it
                // comes with them; `program_kore`, whose KORE lists none, refuses where there is
                // one. Moved: `program_kore` gave the KORE of a program resting on a reading
                // (cause: a program's own parse readings are carried with its value).
                let (kore, readings) = assembler
                    .program_kore_with_readings(&pgm, program, "-")
                    .unwrap_or_else(|error| panic!("{program}: {error:?}"));
                assert_eq!(readings, parsed.readings(), "{program}");
                let refused = assembler.program_kore(&pgm, program, "-");
                match parsed.readings().first() {
                    Some(&reading) => assert!(
                        matches!(
                            refused,
                            Err(ConfigurationError::UnrecordedReading { reading: refused, .. })
                                if refused == reading
                        ),
                        "{program}: {refused:?}"
                    ),
                    None => assert!(refused.is_ok(), "{program}: {refused:?}"),
                }
                let printed = Printer::compact().print_pattern(&kore);
                let read = parse_pattern(&printed).expect("krust's KORE reader reads its KORE");
                Outcome::Parses(read, parsed.readings().to_vec())
            }
            Err(error) => match &*error.error {
                ParseError::LexingHalt(halt) => {
                    assert_eq!(halt.token, "abc", "{program}: {error}");
                    let message = error.to_string();
                    assert!(message.contains(halt_entry), "{program}: {error}");
                    // The halts left at these texts are two tokens at the highest precedence,
                    // which the row's default does not order: the halt names the row with its
                    // default and ticket, and refuses as taking no reading of the tie, not as a
                    // default the frontend has yet to compute. Moved: the close was "krust does
                    // not compute the default yet" (cause: the tie's own headline).
                    assert!(
                        matches!(halt.reason, HaltReason::TiedTokens { .. }),
                        "{program}: {error}"
                    );
                    let row = FRONTEND_ROWS
                        .iter()
                        .find(|row| row.entry == halt_entry && TIE_ROWS.contains(&row.name))
                        .unwrap_or_else(|| panic!("{program}: a halt at {halt_entry}: {error}"));
                    assert!(
                        message.contains(&format!("{} ({halt_entry}, default ", row.name))
                            && message
                                .contains(&format!("ticket krust-rel51-pending-{}", row.name))
                            && message.contains(
                                "at the same highest precedence, 2, which places none of them \
                                 first, and the K user manual leaves the choice between them \
                                 arbitrary; krust takes no reading of the choice, and refuses \
                                 rather than lex the token as one of them"
                            )
                            && !message.contains("does not compute the default"),
                        "{program}: {error}"
                    );
                    Outcome::Halt(halt_entry)
                }
                ParseError::NoParse { .. } => {
                    assert!(!error.to_string().contains("kk:"), "{program}: {error}");
                    Outcome::NoParse(error.readings.clone())
                }
                other => panic!("{program}: an unexpected failure {other:?}"),
            },
        })
        .collect()
}

/// `$PGM`'s KORE pattern for `label(_)` of t434's `Pgm` at the `sort` token `text`, read by
/// krust's KORE reader.
fn applied_to_token(label: &str, sort: &str, text: &str) -> Pattern {
    applied_in(T434_MODULE, label, sort, text)
}

/// `$PGM`'s KORE pattern for `label(_)` of `module`'s `Pgm` at the `sort` token `text`, read
/// by krust's KORE reader.
fn applied_in(module: &str, label: &str, sort: &str, text: &str) -> Pattern {
    parse_pattern(&format!(
        r#"Lbl{label}'LParUndsRParUnds'{module}'Unds'Pgm'Unds'{sort}{{}}(\dv{{Sort{sort}{{}}}}("{text}"))"#
    ))
    .expect("a KORE pattern")
}

/// The inputs KRS's frontend test of the point reads (`frontend_readings.rs`, `T434`): the two
/// programs where the readings part, and the control `name(cab)`, a `Name` under both.
const T434_PROGRAMS: [&str; 3] = ["kw(abc)", "name(abc)", "name(cab)"];

/// At `kk:t434-literal-equal-prec-regex`'s text the registry row decides literal-first, under
/// which `abc` lexes as `Kw`'s literal: krust's program parser parses `kw(abc)`, to `$PGM`'s
/// `kw` of the `Kw` token, and fails to parse `name(abc)` as an ordinary failure that names no
/// entry, recording the reading at both, whose answers rest on it (under prec-order the lexer
/// may give `Name`'s token, and the answers swap); the control `name(cab)`, a `Name` under every
/// reading, parses with no reading recorded. The rule and configuration views take the literal
/// too, and keep the reading on the sentence parsed
/// ([`a_rule_like_parse_resting_on_a_literal_row_keeps_its_reading`]), and the
/// Bison exporter and a literal at `prec(0)` level with the layout still stop. The contrast at
/// the cause: the regex at `prec(3)`, one above the literal's, the pairing of
/// `literal-own-prec-below-regex` (`kk:t433-literal-own-prec-before-regex`), whose default
/// literal-first gives the same answers, recording that row instead. Moved: lexing stopped at
/// `abc` there, the row's default not computed (cause: literal-first implemented).
#[test]
fn a_literal_level_with_a_regex_lexes_by_literal_first_and_records_it() {
    let row = Parameter::named(LITERAL_EQUAL_PREC_REGEX);
    assert!(row.is_none(), "a frontend row is no backend parameter");
    let literal_first = vec![ParameterReading {
        parameter: LITERAL_EQUAL_PREC_REGEX,
        reading: LITERAL_FIRST,
    }];
    assert_eq!(
        outcomes(T434_TEXT, T434_MODULE, &T434_PROGRAMS, T434_ENTRY),
        [
            Outcome::Parses(applied_to_token("kw", "Kw", "abc"), literal_first.clone()),
            Outcome::NoParse(literal_first),
            Outcome::Parses(applied_to_token("name", "Name", "cab"), Vec::new()),
        ]
    );

    let higher = "module T434-LITERAL-EQUAL-PREC-REGEX\n  syntax Name ::= r\"[a-c]+\" \
                  [token, prec(3)]\n  syntax Kw ::= \"abc\" [token, prec(2)]\n  syntax Pgm ::= \
                  kw(Kw) | name(Name)\n  configuration <k> $PGM:Pgm </k>\nendmodule\n";
    let below = vec![ParameterReading {
        parameter: LITERAL_OWN_PREC_BELOW_REGEX,
        reading: LITERAL_FIRST,
    }];
    assert_eq!(
        outcomes(
            higher,
            T434_MODULE,
            &T434_PROGRAMS,
            "kk:t433-literal-own-prec-before-regex"
        ),
        [
            Outcome::Parses(applied_to_token("kw", "Kw", "abc"), below.clone()),
            Outcome::NoParse(below),
            Outcome::Parses(applied_to_token("name", "Name", "cab"), Vec::new()),
        ]
    );
}

const T435_TEXT: &str = include_str!(
    "../../../../krs/semantics/kore/texts/t435-literal-rule-view/t435-literal-rule-view.k"
);
const T435_MODULE: &str = "T435-LITERAL-RULE-VIEW";

/// The readings each rule-like sentence (rule, claim, context, configuration) of `source`'s
/// loaded definition lists as taken by its parse (`inner::parse_readings`), with whether the
/// sentence is an initializer rule, in the definition's order; sentences that list none are
/// left out.
fn sentence_readings(source: &str, module: &str) -> Vec<(&'static str, Vec<(String, String)>)> {
    let definition = load("readings.k", source, module).into_definition();
    definition
        .modules
        .iter()
        .flat_map(|module| module.local_sentences.iter())
        .filter_map(|sentence| {
            let kind = match &**sentence {
                Sentence::Rule { attributes, .. } if attributes.has(AttributeKey::Initializer) => {
                    "initializer"
                }
                Sentence::Rule { .. } => "rule",
                Sentence::Claim { .. } => "claim",
                Sentence::Context { .. } => "context",
                Sentence::Configuration { .. } => "configuration",
                _ => return None,
            };
            let readings = parse_readings(sentence.attributes());
            (!readings.is_empty()).then_some((kind, readings))
        })
        .collect()
}

fn named(parameter: &str, reading: &str) -> (String, String) {
    (parameter.to_owned(), reading.to_owned())
}

/// A rule, a claim, a context or a configuration declaration whose parse lexes a token by a
/// literal row's decided default keeps the reading on the sentence, as a program parse records
/// it on its answer: t435's rule `kw(abc)`, where K's `#LowerId` at `prec(2)` matches Kw's
/// literal at `prec(1)`, lists `literal-own-prec-in-rule-view` (`kk:t435-literal-rule-view`
/// (4)); at `prec(2)` it lists `literal-equal-prec-regex` instead (point (4), the pairing of
/// `kk:t434-literal-equal-prec-regex`); a literal a keyword and a token production write lists
/// `literal-keyword-and-token-production`; and a configuration that writes the literal lists it
/// on the declaration and on every initializer rule it is compiled to. t435's configuration,
/// `<k> $PGM:Pgm </k>`, writes no such token and lists nothing. Moved: the rule view recorded
/// nothing (cause: krust-literal-rows-rule-view).
#[test]
fn a_rule_like_parse_resting_on_a_literal_row_keeps_its_reading() {
    let in_rule_view = named("literal-own-prec-in-rule-view", LITERAL_FIRST);
    assert_eq!(
        sentence_readings(T435_TEXT, T435_MODULE),
        [("rule", vec![in_rule_view.clone()])]
    );

    let text = |kw: &str, sentences: &str| {
        format!(
            "module T\n  syntax Kw ::= \"abc\" [token, prec({kw})]\n  syntax Pgm ::= kw(Kw)\n  \
             {sentences}\nendmodule\n"
        )
    };
    assert_eq!(
        sentence_readings(
            &text(
                "2",
                "configuration <k> $PGM:Pgm </k>\n  rule <k> kw(abc) => .K </k>"
            ),
            "T"
        ),
        [("rule", vec![named(LITERAL_EQUAL_PREC_REGEX, LITERAL_FIRST)])]
    );
    assert_eq!(
        sentence_readings(
            &text(
                "1",
                "syntax Pgm ::= two(Pgm, Kw)\n  configuration <k> $PGM:Pgm </k>\n  \
                 context two(HOLE, abc)"
            ),
            "T"
        ),
        [("context", vec![in_rule_view.clone()])]
    );
    // The load expands the declaration into its cells' productions and initializer rules: the
    // one cell's initializer lists the reading.
    assert_eq!(
        sentence_readings(&text("1", "configuration <k> kw(abc) </k>"), "T"),
        [("initializer", vec![in_rule_view.clone()])]
    );

    let keyword = "module T\n  syntax Exp ::= \"abc\" | foo(Foo)\n  syntax Foo ::= \"abc\" \
                   [token, prec(3)]\n  configuration <k> $PGM:Exp </k>\n  rule <k> foo(abc) => \
                   .K </k>\n";
    assert_eq!(
        sentence_readings(&format!("{keyword}endmodule\n"), "T"),
        [(
            "rule",
            vec![named(
                LITERAL_KEYWORD_AND_TOKEN_PRODUCTION,
                PER_PRODUCTION_TOKEN
            )]
        )]
    );
}

const T430_TEXT: &str = include_str!(
    "../../../../krs/semantics/kore/texts/t430-literal-two-prec/t430-literal-two-prec.k"
);
const T430_MODULE: &str = "T430-LITERAL-TWO-PREC";
const T430_ENTRY: &str = "kk:t430-literal-two-prec";

const T431_TEXT: &str = include_str!(
    "../../../../krs/semantics/kore/texts/t431-literal-keyword-and-token/t431-literal-keyword-and-token.k"
);
const T431_MODULE: &str = "T431-LITERAL-KEYWORD-AND-TOKEN";
const T431_ENTRY: &str = "kk:t431-literal-keyword-and-token";

const T433_TEXT: &str = include_str!(
    "../../../../krs/semantics/kore/texts/t433-literal-own-prec-before-regex/t433-literal-own-prec-before-regex.k"
);
const T433_MODULE: &str = "T433-LITERAL-OWN-PREC-BEFORE-REGEX";
const T433_ENTRY: &str = "kk:t433-literal-own-prec-before-regex";

/// t430's module with `Bar`'s production attributed `bar`, `extra` sentences after the two
/// token productions, and `Pgm` declared as `pgm`.
fn t430_with(bar: &str, extra: &str, pgm: &str) -> String {
    format!(
        "module T430-LITERAL-TWO-PREC\n  syntax Foo ::= \"abc\" [token, prec(1)]\n  syntax Bar ::= \
         \"abc\" [{bar}]\n{extra}  syntax Pgm ::= {pgm}\n  configuration <k> $PGM:Pgm </k>\n\
         endmodule\n"
    )
}

/// The readings recorded at a program of a pairing of rows: `parameter` at `reading`, then the
/// literal-first rows given.
fn recorded(
    parameter: &'static str,
    reading: &'static str,
    literal_first: &[&'static str],
) -> Vec<ParameterReading> {
    std::iter::once(ParameterReading { parameter, reading })
        .chain(literal_first.iter().map(|parameter| ParameterReading {
            parameter,
            reading: LITERAL_FIRST,
        }))
        .collect()
}

/// Whether `outcome` parses, to a pattern whose printing names `named`, recording `readings`.
fn parses_naming(outcome: &Outcome, named: &str, readings: &[ParameterReading]) -> bool {
    matches!(outcome, Outcome::Parses(pattern, recorded)
        if Printer::compact().print_pattern(pattern).contains(named) && recorded == readings)
}

/// At `kk:t430-literal-two-prec`'s text, `Foo ::= "abc" [token, prec(1)]` beside
/// `Bar ::= "abc" [token, prec(2)]`, the row `literal-two-token-productions` decides
/// per-production (KCore's rel51): the two productions write two tokens, and `Bar`'s, at the
/// higher precedence, is tried first. So krust parses `bar(abc)`, to `$PGM`'s `bar` of the `Bar`
/// token, and fails to parse `foo(abc)` as an ordinary failure naming no entry, `Foo`'s
/// production yielding no token, as `bar(abc` fails; each records the reading, the answer
/// resting on it (krust records it at every program that lexes such a token, `bar(abc)` too,
/// which one-terminal parses alike). Moved: `foo(abc)` stopped at `abc`, citing the entry, and
/// `bar(abc)` and `bar(abc` recorded nothing (cause: per-production implemented).
///
/// The contrasts at the cause: a regex that matches `abc`, above, level with, between or below
/// the literals' precedences, where the literal is taken still (literal-first, recorded at a
/// regex at `Bar`'s `prec(2)` or above); `Bar`'s production without `prec`, at the default
/// zero below `Foo`'s 1, where `abc` is `Foo`'s token and `bar(abc)` fails; and `Pgm ::= Foo |
/// Bar`, whose `abc` is `Bar`'s token alone, no ambiguity. A third token production at
/// `prec(2)` puts two sorts at the top, which neither row orders, and lexing still stops there,
/// citing the entry. The catalogue's text of a keyword beside a literal token production
/// (`kk:t431-literal-keyword-and-token`), decided per-production-token, lexes `abc` as `Foo`'s
/// token at `prec(1)` above the keyword's default zero, and as the keyword at `prec(-1)`; that
/// of a literal token production beside a higher regex
/// (`kk:t433-literal-own-prec-before-regex`) lexes it as the literal, literal-first.
#[test]
fn a_literal_at_two_precedences_lexes_as_the_token_of_the_higher() {
    let per_production =
        |rows: &[&'static str]| recorded(LITERAL_TWO_TOKEN_PRODUCTIONS, PER_PRODUCTION, rows);
    assert_eq!(
        outcomes(
            T430_TEXT,
            T430_MODULE,
            &["bar(abc)", "foo(abc)", "bar(abc"],
            T430_ENTRY
        ),
        [
            Outcome::Parses(
                applied_in(T430_MODULE, "bar", "Bar", "abc"),
                per_production(&[])
            ),
            Outcome::NoParse(per_production(&[])),
            Outcome::NoParse(per_production(&[])),
        ]
    );

    let (bar, pgm) = ("token, prec(2)", "foo(Foo) | bar(Bar)");
    let with_regex = |prec: i32| {
        t430_with(
            bar,
            &format!("  syntax Name ::= r\"[a-c]+\" [token, prec({prec})]\n"),
            pgm,
        )
    };
    for (prec, rows) in [
        (3, &[LITERAL_OWN_PREC_BELOW_REGEX][..]),
        (2, &[LITERAL_EQUAL_PREC_REGEX][..]),
        (1, &[][..]),
        (0, &[][..]),
    ] {
        let source = with_regex(prec);
        assert_eq!(
            outcomes(&source, T430_MODULE, &["bar(abc)"], T430_ENTRY),
            [Outcome::Parses(
                applied_in(T430_MODULE, "bar", "Bar", "abc"),
                per_production(rows)
            )],
            "{source}"
        );
    }
    let source = t430_with("token", "", pgm);
    assert_eq!(
        outcomes(&source, T430_MODULE, &["bar(abc)", "foo(abc)"], T430_ENTRY),
        [
            Outcome::NoParse(per_production(&[])),
            Outcome::Parses(
                applied_in(T430_MODULE, "foo", "Foo", "abc"),
                per_production(&[])
            ),
        ],
        "{source}"
    );
    let source = t430_with(bar, "", "foo(Foo) | bar(Bar) | Foo | Bar");
    let [outcome] = &outcomes(&source, T430_MODULE, &["abc"], T430_ENTRY)[..] else {
        panic!("one program");
    };
    assert!(
        parses_naming(outcome, "SortBar", &per_production(&[])),
        "{source}: {outcome:?}"
    );
    let source = t430_with(bar, "  syntax Baz ::= \"abc\" [token, prec(2)]\n", pgm);
    assert_eq!(
        outcomes(&source, T430_MODULE, &["bar(abc)"], T430_ENTRY),
        [Outcome::Halt(T430_ENTRY)],
        "{source}"
    );

    let per_production_token = recorded(
        LITERAL_KEYWORD_AND_TOKEN_PRODUCTION,
        PER_PRODUCTION_TOKEN,
        &[],
    );
    assert_eq!(
        outcomes(
            T431_TEXT,
            T431_MODULE,
            &["exp(abc)", "foo(abc)"],
            T431_ENTRY
        ),
        [
            Outcome::NoParse(per_production_token.clone()),
            Outcome::Parses(
                applied_in(T431_MODULE, "foo", "Foo", "abc"),
                per_production_token.clone()
            ),
        ]
    );
    let keyword_above = "module T431-LITERAL-KEYWORD-AND-TOKEN\n  syntax Exp ::= \"abc\"\n  \
                         syntax Foo ::= \"abc\" [token, prec(-1)]\n  syntax Pgm ::= exp(Exp) | \
                         foo(Foo)\n  configuration <k> $PGM:Pgm </k>\nendmodule\n";
    let keyword = outcomes(
        keyword_above,
        T431_MODULE,
        &["exp(abc)", "foo(abc)"],
        T431_ENTRY,
    );
    assert!(
        parses_naming(
            &keyword[0],
            "Lblabc'Unds'T431-LITERAL-KEYWORD-AND-TOKEN'Unds'Exp{}()",
            &per_production_token
        ) && keyword[1] == Outcome::NoParse(per_production_token.clone()),
        "{keyword_above}: {keyword:?}"
    );

    let below = recorded(LITERAL_OWN_PREC_BELOW_REGEX, LITERAL_FIRST, &[]);
    let t433 = outcomes(
        T433_TEXT,
        T433_MODULE,
        &["kw(abc)", "name(abc)"],
        T433_ENTRY,
    );
    assert!(
        parses_naming(&t433[0], "SortKw", &below) && t433[1] == Outcome::NoParse(below.clone()),
        "{t433:?}"
    );

    for row in TIE_ROWS {
        assert!(
            FRONTEND_ROWS.iter().any(|frontend| frontend.name == row),
            "{row} is a frontend row"
        );
    }
}

/// `source` compiled for the Rust backend and run from the program `a(1)` at `Cmd`, in the
/// default reading mode.
fn run_a_of_one(source: &str) -> KoreExecutionResult {
    run_a_of_one_in(source, ReadingModeArg::Default)
}

/// `source` compiled for the Rust backend and run from the program `a(1)` at `Cmd`, in `mode`.
fn run_a_of_one_in(source: &str, mode: ReadingModeArg) -> KoreExecutionResult {
    run_program_in(source, T112_MODULE, "a(1)", mode)
}

/// `source`'s module `module` compiled for the Rust backend, the compiled KORE text beside the
/// run from `program` at `Cmd`, in `mode`.
fn compile_and_run(
    source: &str,
    module: &str,
    program: &str,
    mode: ReadingModeArg,
) -> (String, KoreExecutionResult) {
    let loaded = load("frontend.k", source, module);
    let artifacts = compile_loaded_definition(&loaded, CompileOptions::default())
        .unwrap_or_else(|error| panic!("krust compiles the text: {error:?}"));
    let frontend = loaded.into_definition();
    let grammar = ProgramGrammar::new(&frontend).expect("the program grammar");
    let mut assembler =
        ConfigurationAssembler::new(&grammar, module, module, &artifacts.configuration_variables);
    assembler
        .program(&Sort::new("Cmd"), program)
        .unwrap_or_else(|error| panic!("{program} parses: {error:?}"));
    let start = assembler.finish().expect("the initial configuration");
    let mut backend = Backend::new(&artifacts.definition_kore, module, BackendOptions::DEFAULT)
        .expect("the backend loads krust's KORE");
    // The constructor start krun runs from (`KompiledStart::admit`), which compares no keys of
    // the configuration map and so reads no hookless-token-literal: the leaf's readings are the
    // rules' alone.
    let definition = backend
        .select_definition(None)
        .expect("the backend's definition");
    let initial = start
        .admit(&definition, mode.into())
        .expect("the constructor start");
    let result = backend
        .execute_kore(ExecuteRequest {
            reading_mode: mode,
            ..ExecuteRequest::new(initial.pattern)
        })
        .expect("the run");
    (artifacts.definition_kore, result)
}

/// `source`'s module `module` compiled for the Rust backend and run from `program` at `Cmd`, in
/// `mode`.
fn run_program_in(
    source: &str,
    module: &str,
    program: &str,
    mode: ReadingModeArg,
) -> KoreExecutionResult {
    compile_and_run(source, module, program, mode).1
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
/// there, so it has no registry row, and no frontend row
/// or backend parameter names it. Compiling the text is the control that kills the evidence mutant
/// `t112-not-a-definition-evidence` (a consumer that refuses the text, as kompile does). A
/// strict run takes no reading of the two marks and stops at the step, the open-point halt
/// naming rule-owise-beside-priority, since the unmarked rule's 50 lies between 40 and 200. The
/// contrasts: the first rule alone, which kompile accepts, where krust reaches `b(1)` too,
/// recording no reading, as no other rule's order depends on the marks, so the recorded reading
/// is the competition's and krust's acceptance of the text does not depend on the second rule,
/// where kompile's refusal does; and the text with `owise` alone on the first rule, one mark,
/// where the unmarked rule (50) steps first to `c()`, recording no reading of the marks.
///
/// Each stepped end also lists [`END_COUNT_READINGS`], the readings its count rests on.
/// Moved: the default ends listed no count readings (cause: krust-integ9, 3cd3079e18,
/// T400-END: a stepped end owes its count, the {t397, t400} pair; applied ruling a8
/// 2026-12-02 T400-END). The strict run halts at the marks' open point before any end, as before.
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
        [
            END_COUNT_READINGS[0],
            END_COUNT_READINGS[1],
            "rule-owise-beside-priority#priority-attribute"
        ],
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
    assert_eq!(readings, END_COUNT_READINGS, "{state}");

    let first_rule_alone = "module T112-PRIO-OWISE-WRITTEN-REJECTED\n  imports INT\n  imports \
                            BOOL\n  syntax Cmd ::= a(Int) [symbol(a)] | b(Int) [symbol(b)] | c() \
                            [symbol(c)]\n  configuration <k> $PGM:Cmd </k>\n  rule <k> a(X) => \
                            b(X) </k> [owise, priority(40)]\nendmodule\n";
    let (state, readings) = leaf(&run_a_of_one(first_rule_alone));
    assert!(state.contains(b_of_one), "{state}");
    assert_eq!(readings, END_COUNT_READINGS, "{state}");
}

/// The readings a default stepped end lists for its count (T400-END): t400's `one-value` and
/// t397's `functional-axiom`, the {t397, t400} pair a strict run leaves open at the end.
const END_COUNT_READINGS: [&str; 2] = [
    "constructor-term-value-count#one-value",
    "functional-attribute-meaning#functional-axiom",
];

/// A function's equations, `f(5) => 5` of 50 and `f(X) => 0` marked `[owise, priority(40)]`,
/// run from `go(5)`, which steps to `out(f(5), f(-5))`.
const OWISE_PRIO40_TEXT: &str = "module OWISE-PRIO40\n  imports INT\n  syntax Int ::= f(Int) \
                                 [function, symbol(f)]\n  syntax Cmd ::= go(Int) [symbol(go)] | \
                                 out(Int, Int) [symbol(out)]\n  configuration <k> $PGM:Cmd \
                                 </k>\n  rule f(5) => 5 [priority(50)]\n  rule f(X) => 0 [owise, \
                                 priority(40)]\n  rule <k> go(X) => out(f(X), f(0 -Int X)) \
                                 </k>\nendmodule\n";

/// `Lblout{}(left, right)` at two integers, printed as a leaf is.
fn out_of(left: i64, right: i64) -> String {
    let pattern = parse_pattern(&format!(
        r#"Lblout{{}}(\dv{{SortInt{{}}}}("{left}"), \dv{{SortInt{{}}}}("{right}"))"#
    ))
    .expect("the pattern parses");
    Printer::compact().print_pattern(&pattern)
}

/// krust's frontend compiles a function rule marked both `owise` and `priority(40)`
/// (`kk:t212-eq-owise-prio40`'s marks), and its equation reaches the backend's
/// equation-owise-beside-priority (`kk:t425-eq-owise-beside-another-priority`) as krust writes
/// it: the axiom carries both marks, and its premise states what `owise` states whatever the
/// number, that no other equation of `f` applies, so it negates the equation of 50. Under that
/// premise the two equations never both apply, the readings give one theory, and the run gives
/// `f(5) = 5` and `f(-5) = 0` in the default and strict modes with no reading of the marks, as
/// KRS's `krs/semantics/kore/cases/c59-eq-owise-prio40` does on its KORE.
///
/// The stepped end owes its count (T400-END): the default end lists [`END_COUNT_READINGS`], and
/// the strict end, the same state, is open at that pair and lists no reading. Moved: the default
/// end listed no reading (cause: krust-integ9, 3cd3079e18, T400-END; applied ruling a8
/// 2026-12-02 T400-END).
#[test]
fn a_function_rule_marked_owise_and_priority_compiles_and_runs_as_its_premise_states() {
    let text = OWISE_PRIO40_TEXT;
    let (kore, _) = compile_and_run(text, "OWISE-PRIO40", "go(5)", ReadingModeArg::Default);
    let definition = parse_definition(&kore).expect("krust's KORE parses");
    let printer = Printer::compact();
    // The `owise` equation axioms of `f` (the generated sort predicates have their own).
    let owise_axioms = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            KoreSentence::Axiom {
                pattern,
                attributes,
                ..
            } => {
                let Pattern::Implies { left, right, .. } = pattern.as_ref() else {
                    return None;
                };
                let Pattern::Equals { left: head, .. } = right.as_ref() else {
                    return None;
                };
                if !matches!(head.as_ref(), Pattern::Application { symbol, .. } if symbol.name == "Lblf")
                {
                    return None;
                }
                let attributes = attributes
                    .0
                    .iter()
                    .map(|attribute| printer.print_pattern(attribute))
                    .collect::<Vec<_>>();
                attributes
                    .iter()
                    .any(|attribute| attribute == "owise{}()")
                    .then_some((left, attributes))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let [(left, attributes)] = owise_axioms.as_slice() else {
        panic!("one owise axiom of f: {owise_axioms:?}");
    };
    assert!(
        attributes
            .iter()
            .any(|attribute| attribute == r#"priority{}("40")"#),
        "{attributes:?}"
    );
    // The premise's first conjunct negates the disjunction of f's other equations: the equation
    // of 50, then the closing `\bottom`.
    let Pattern::And { arguments, .. } = left.as_ref() else {
        panic!("a premise: {left:?}");
    };
    let Some(Pattern::Not { argument, .. }) = arguments.first() else {
        panic!("a negated premise: {left:?}");
    };
    let Pattern::Or { arguments, .. } = argument.as_ref() else {
        panic!("a disjunction of siblings: {argument:?}");
    };
    assert!(
        matches!(arguments.as_slice(), [sibling, Pattern::Bottom { .. }]
            if !matches!(sibling, Pattern::Bottom { .. })),
        "{arguments:?}"
    );

    for (mode, expected) in [
        (ReadingModeArg::Default, END_COUNT_READINGS.as_slice()),
        (ReadingModeArg::Strict, [].as_slice()),
    ] {
        let result = run_program_in(text, "OWISE-PRIO40", "go(5)", mode);
        let (state, readings) = leaf(&result);
        assert!(state.contains(&out_of(5, 0)), "{mode:?}: {state}");
        assert_eq!(readings, expected, "{mode:?}: {state}");
        if matches!(mode, ReadingModeArg::Strict) {
            let json = serde_json::to_string(&result).expect("the result serializes");
            assert!(
                json.contains("open-point")
                    && json.contains("functional-attribute-meaning")
                    && json.contains("constructor-term-value-count"),
                "{json}"
            );
        }
    }
}
