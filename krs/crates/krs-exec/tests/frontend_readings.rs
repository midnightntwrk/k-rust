//! The readings of the catalogue's frontend-only points, told apart by the K frontend krs pins
//! (FRONTCOV, k-rust-a8, graph v104; corrected 2026-11-28).
//!
//! `kk:t430-literal-two-prec`, `kk:t431-literal-keyword-and-token`,
//! `kk:t433-literal-own-prec-before-regex`, `kk:t434-literal-equal-prec-regex` and
//! `kk:t435-literal-rule-view` ask how a literal token production ranks against another literal or
//! against a regular expression; `kk:t112-prio-owise-written-rejected`, settled, rules that the text
//! whose rule writes `owise` and `priority` beside another rule is a definition, kompile's rejection
//! of it being the evidence mutant `t112-not-a-definition-evidence`. kompile rejects every text
//! of these entries, so they have no KORE and kore.k cannot speak to them. Each test here loads the
//! entry's committed text (`include_str!`), runs krs's frontend (the pinned `k-rust` loader,
//! program parser, rule parser and compiler) on the inputs where the readings differ, and compares
//! what it does with what the reading predicts. `krs/semantics/kore/FRONTEND-TESTS.toml` maps each
//! reading id to its test, and [`the_index_names_exactly_the_tests_here`] checks the map against
//! this file.
//!
//! A reading predicts, for the inputs of its point, the outcomes a consumer that takes it may give:
//! a set of outcome vectors, one for a reading that fixes every outcome, several for one that leaves
//! a choice open. A reading whose open choice is one of several behaviours, each fixing every
//! outcome, is a family ([`Family`], FRONTCOV-4, k-rust-a8 2026-11-28): its hypotheses are its
//! members, `<reading>[<member>]`, one vector each ([`family`]). A reading whose vectors are
//! exactly a member's is that member, one hypothesis ([`is_the_member`]): the relation gives no
//! status of its own, and the hypotheses are compared with the reading left out, since the member
//! has no outcome of its own against it; the member's control is the reading's. A hypothesis is
//! told apart where one of its vectors is
//! no other hypothesis's: a parser whose outcomes are that vector implements it and no other. Such a
//! vector is a distinguishing control, and showing it exists covers nothing: a hypothesis is covered
//! only where KCore's registry decides it and a test asserts that krs computes its outcome on the
//! control.
//!
//! Each test asserts the state of KCore's registry (`kcore/open-points.toml`) at its point
//! ([`registry_is_as_stated`]): no row, or the one decided row the point states, and it fails
//! once that state changes, until it is rewritten to assert what the change calls for. Every
//! literal point here is decided (rel51): `kk:t430-literal-two-prec` by the row
//! `literal-two-token-productions` at per-production, `kk:t431-literal-keyword-and-token` by
//! `literal-keyword-and-token-production` at per-production-token (the member
//! `per-production-arbitrary[token]`), `kk:t433-literal-own-prec-before-regex` by
//! `literal-own-prec-below-regex`, `kk:t434-literal-equal-prec-regex` by
//! `literal-equal-prec-regex` (the member `prec-order[kw]`) and `kk:t435-literal-rule-view` by
//! `literal-own-prec-in-rule-view`, the last three at literal-first. Where a program is the input,
//! krs's program parser lexes `abc` by the decided reading and records the row's reading on each
//! answer that rests on it (`ParsedProgram::readings`, `ProgramParseError::readings`), and the
//! tests assert both: that krs computes the decided reading's outcome on the control, which covers
//! the decided reading's hypothesis, and that the answers name the reading they rest on
//! ([`decided_reading_is_computed`]). Where a reading is a family's member the outcome vector alone
//! could not say so, since the two admit the same one; the record names the reading. A rule view's
//! load (t435) records none, so there the outcome alone is asserted. Every test asserts what krs
//! does now, exactly, its record included.

use k_rust::{
    builtin::embedded,
    definition::ResolvedDefinition,
    inner::{ParseError, ProgramParser, RuleError},
    k_rust_backend::open_point::ParameterReading,
    kast::Sort,
    kompile::{CompilationBackend, CompileOptions, compile_loaded_definition},
    outer::{LoadError, LoadOptions, LoadedDefinition, ResolvedSource, load_with_options},
};

/// What a consumer does at one input of a point.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Outcome {
    /// The input parses; for a text, the text compiles to a definition.
    Parses,
    /// The input does not parse: a parse error, a token lexed as another sort than the one its
    /// place needs; for a text, the frontend refuses it.
    NoParse,
    /// The consumer refuses the input naming the point's entry, as one whose parse the text does
    /// not state: the `rest` reading's outcome where the other readings part. A lexer gives it by
    /// stopping at the token `abc`, citing the entry ([`halts_at_abc`]); krs gives it at no point
    /// here, every point being decided.
    Halt,
}

use Outcome::{Halt, NoParse, Parses};

/// The inputs a point is observed at, in its entry's text.
#[derive(Clone, Copy)]
enum Inputs {
    /// Programs at the program sort `Pgm`, parsed by the main module's program parser.
    Programs(&'static [&'static str]),
    /// The text's rules, which the loader parses in the rule view: one outcome, the load's.
    Rules,
    /// The text itself, compiled by krs's frontend: one outcome, `Parses` where it compiles,
    /// `NoParse` where the frontend refuses it. `control` is a text of the same module that the
    /// frontend must compile, so that a refusal is not a harness that cannot load the module.
    Definition { control: &'static str },
}

/// A frontend-only point of the catalogue: its entry, text, inputs, readings and what krs does.
struct Point {
    /// The entry's full id, which a halt cites and a registry row names.
    entry: &'static str,
    /// The entry's committed K text.
    text: &'static str,
    file: &'static str,
    module: &'static str,
    inputs: Inputs,
    /// A program the frontend must parse whatever the readings, so that a halt is not a grammar
    /// that failed to build, or `None` where every program of the text writes the token.
    control: Option<&'static str>,
    /// Each reading's name and its admissible outcome vectors, one outcome per input, as the
    /// entry's `[[reading]]` answers state.
    readings: &'static [(&'static str, &'static [&'static [Outcome]])],
    /// The readings that are families, with their members.
    families: &'static [Family],
    /// Each reading that is a family's member, as `(reading, family, member)`: one hypothesis.
    identified: &'static [(&'static str, &'static str, &'static str)],
    /// The registry row the point states KCore's registry has, `(name, default)`, decided; `None`
    /// where the registry has no row for the entry.
    decided: Option<(&'static str, &'static str)>,
    /// krs's outcomes now, one per input.
    krs: &'static [Outcome],
    /// The readings of registry rows krs records at each input now, as `(parameter, reading)`,
    /// one list per input: a program parse's record on its answer, success or failure; a load or
    /// a compile records none.
    recorded: &'static [&'static [Recorded]],
    /// Whether krs's frontend now compiles the text to a definition (load and compile).
    krs_compiles: bool,
}

/// A reading of a registry row as krs's frontend records it: `(parameter, reading)`.
type Recorded = (&'static str, &'static str);

/// The registry row of `kk:t430-literal-two-prec`, decided at per-production.
const LITERAL_TWO_TOKEN_PRODUCTIONS: Recorded = ("literal-two-token-productions", "per-production");

/// The registry row of `kk:t431-literal-keyword-and-token`, decided at per-production-token.
const LITERAL_KEYWORD_AND_TOKEN_PRODUCTION: Recorded = (
    "literal-keyword-and-token-production",
    "per-production-token",
);

/// The registry row of `kk:t434-literal-equal-prec-regex`, decided at literal-first.
const LITERAL_EQUAL_PREC_REGEX: Recorded = ("literal-equal-prec-regex", "literal-first");

/// The registry row of `kk:t433-literal-own-prec-before-regex`, decided at literal-first.
const LITERAL_OWN_PREC_BELOW_REGEX: Recorded = ("literal-own-prec-below-regex", "literal-first");

/// The registry row of `kk:t435-literal-rule-view`, decided at literal-first. The rule view's
/// load records no reading, so it is the decided row only.
const LITERAL_OWN_PREC_IN_RULE_VIEW: Recorded = ("literal-own-prec-in-rule-view", "literal-first");

/// A reading whose open choice is one of its members' behaviours: its hypotheses are its members,
/// each named `<reading>[<member>]` and given the outcome vectors of its one behaviour.
struct Family {
    reading: &'static str,
    members: &'static [(&'static str, &'static [&'static [Outcome]])],
}

/// `kk:t430-literal-two-prec`: `Foo ::= "abc" [token, prec(1)]` and `Bar ::= "abc" [token, prec(2)]`.
/// per-production: `abc` lexes as `Bar`, so `foo(abc)` does not parse and `bar(abc)` does;
/// one-terminal: both parse; rest: `bar(abc)` parses, on which both agree, and `foo(abc)` is
/// refused naming the entry. The registry decides per-production (`literal-two-token-productions`):
/// the two literals are equally specific, so `prec` orders them as written and Bar's, at 2, is
/// tried first. krs lexes `abc` as Bar in both programs, so it parses `bar(abc)` and fails to
/// parse `foo(abc)` as an ordinary failure, recording the reading at both. Every program writes
/// the token, so there is no control.
const T430: Point = Point {
    entry: "kk:t430-literal-two-prec",
    text: include_str!(
        "../../../semantics/kore/texts/t430-literal-two-prec/t430-literal-two-prec.k"
    ),
    file: "t430-literal-two-prec.k",
    module: "T430-LITERAL-TWO-PREC",
    inputs: Inputs::Programs(&["foo(abc)", "bar(abc)"]),
    control: None,
    readings: &[
        ("per-production", &[&[NoParse, Parses]]),
        ("one-terminal", &[&[Parses, Parses]]),
        ("rest", &[&[Halt, Parses]]),
    ],
    families: &[],
    identified: &[],
    decided: Some(LITERAL_TWO_TOKEN_PRODUCTIONS),
    krs: &[NoParse, Parses],
    recorded: &[
        &[LITERAL_TWO_TOKEN_PRODUCTIONS],
        &[LITERAL_TWO_TOKEN_PRODUCTIONS],
    ],
    krs_compiles: KRS_COMPILES_PROGRAMS,
};

/// `kk:t431-literal-keyword-and-token`: `Exp ::= "abc"` and `Foo ::= "abc" [token, prec(1)]`.
/// per-production-keyword: `exp(abc)` parses, `foo(abc)` does not; per-production-token: the
/// converse; per-production-arbitrary: exactly one of them, the text not saying which, a family
/// whose members are the keyword chosen and Foo's token chosen, per-production-keyword and
/// per-production-token being those members; one-terminal: both; rest: both refused naming the
/// entry, no reading agreeing on either. The registry decides per-production-token
/// (`literal-keyword-and-token-production`): the keyword has the default precedence zero and
/// Foo's token writes 1, so Foo's is tried first. krs lexes `abc` as Foo in both programs, so it
/// parses `foo(abc)` and fails to parse `exp(abc)` as an ordinary failure, recording the reading
/// at both, which covers the member `per-production-arbitrary[token]`. Every program writes the
/// token, so there is no control.
const T431: Point = Point {
    entry: "kk:t431-literal-keyword-and-token",
    text: include_str!(
        "../../../semantics/kore/texts/t431-literal-keyword-and-token/t431-literal-keyword-and-token.k"
    ),
    file: "t431-literal-keyword-and-token.k",
    module: "T431-LITERAL-KEYWORD-AND-TOKEN",
    inputs: Inputs::Programs(&["exp(abc)", "foo(abc)"]),
    control: None,
    readings: &[
        ("per-production-keyword", &[&[Parses, NoParse]]),
        ("per-production-token", &[&[NoParse, Parses]]),
        (
            "per-production-arbitrary",
            &[&[Parses, NoParse], &[NoParse, Parses]],
        ),
        ("one-terminal", &[&[Parses, Parses]]),
        ("rest", &[&[Halt, Halt]]),
    ],
    families: &[Family {
        reading: "per-production-arbitrary",
        members: &[
            ("keyword", &[&[Parses, NoParse]]),
            ("token", &[&[NoParse, Parses]]),
        ],
    }],
    identified: &[
        (
            "per-production-keyword",
            "per-production-arbitrary",
            "keyword",
        ),
        ("per-production-token", "per-production-arbitrary", "token"),
    ],
    decided: Some(LITERAL_KEYWORD_AND_TOKEN_PRODUCTION),
    krs: &[NoParse, Parses],
    recorded: &[
        &[LITERAL_KEYWORD_AND_TOKEN_PRODUCTION],
        &[LITERAL_KEYWORD_AND_TOKEN_PRODUCTION],
    ],
    krs_compiles: KRS_COMPILES_PROGRAMS,
};

/// `kk:t433-literal-own-prec-before-regex`: `Name ::= r"[a-c]+" [token, prec(2)]` and
/// `Kw ::= "abc" [token, prec(1)]`. literal-first: `kw(abc)` parses, `name(abc)` does not;
/// prec-order: the converse; rest: both refused naming the entry. Under every reading `name(cab)`
/// is a `Name`. The registry decides literal-first (`literal-own-prec-below-regex`): krs parses
/// `kw(abc)` and fails to parse `name(abc)` as an ordinary failure, recording the reading at both,
/// and parses the control with none recorded.
const T433: Point = Point {
    entry: "kk:t433-literal-own-prec-before-regex",
    text: include_str!(
        "../../../semantics/kore/texts/t433-literal-own-prec-before-regex/t433-literal-own-prec-before-regex.k"
    ),
    file: "t433-literal-own-prec-before-regex.k",
    module: "T433-LITERAL-OWN-PREC-BEFORE-REGEX",
    inputs: Inputs::Programs(&["kw(abc)", "name(abc)"]),
    control: Some("name(cab)"),
    readings: &[
        ("literal-first", &[&[Parses, NoParse]]),
        ("prec-order", &[&[NoParse, Parses]]),
        ("rest", &[&[Halt, Halt]]),
    ],
    families: &[],
    identified: &[],
    decided: Some(LITERAL_OWN_PREC_BELOW_REGEX),
    krs: &[Parses, NoParse],
    recorded: &[
        &[LITERAL_OWN_PREC_BELOW_REGEX],
        &[LITERAL_OWN_PREC_BELOW_REGEX],
    ],
    krs_compiles: KRS_COMPILES_PROGRAMS,
};

/// `kk:t434-literal-equal-prec-regex`: the regex and the literal both at `prec(2)`. literal-first:
/// `kw(abc)` parses, `name(abc)` does not; prec-order: exactly one of them, the text not saying
/// which, a family whose members are `Kw` chosen and `Name` chosen, literal-first being the member
/// `kw`. Under both, `name(cab)` is a `Name`. The registry decides literal-first
/// (`literal-equal-prec-regex`): krs parses `kw(abc)` and fails to parse `name(abc)` as an
/// ordinary failure, recording the reading at both, and parses the control with none recorded.
const T434: Point = Point {
    entry: "kk:t434-literal-equal-prec-regex",
    text: include_str!(
        "../../../semantics/kore/texts/t434-literal-equal-prec-regex/t434-literal-equal-prec-regex.k"
    ),
    file: "t434-literal-equal-prec-regex.k",
    module: "T434-LITERAL-EQUAL-PREC-REGEX",
    inputs: Inputs::Programs(&["kw(abc)", "name(abc)"]),
    control: Some("name(cab)"),
    readings: &[
        ("literal-first", &[&[Parses, NoParse]]),
        ("prec-order", &[&[Parses, NoParse], &[NoParse, Parses]]),
    ],
    families: &[Family {
        reading: "prec-order",
        members: &[
            ("kw", &[&[Parses, NoParse]]),
            ("name", &[&[NoParse, Parses]]),
        ],
    }],
    identified: &[("literal-first", "prec-order", "kw")],
    decided: Some(LITERAL_EQUAL_PREC_REGEX),
    krs: &[Parses, NoParse],
    recorded: &[&[LITERAL_EQUAL_PREC_REGEX], &[LITERAL_EQUAL_PREC_REGEX]],
    krs_compiles: KRS_COMPILES_PROGRAMS,
};

/// `kk:t435-literal-rule-view`: `Kw ::= "abc" [token, prec(1)]` written in the rule
/// `<k> kw(abc) => .K </k>`, where K's `#LowerId` at 2 matches it. literal-first: the rule parses;
/// prec-order: the rule is a parse error at `abc`; rest: the readings part on the text's validity,
/// and the text is refused naming the entry. Under literal-first and prec-order the program
/// `kw(abc)` parses, no regex matching `abc` in the program view, so the rule alone tells them apart
/// and is the one input. The registry decides literal-first (`literal-own-prec-in-rule-view`):
/// krs's rule parser lexes `abc` as the literal, the rule parses and the text compiles; a load
/// records no reading.
const T435: Point = Point {
    entry: "kk:t435-literal-rule-view",
    text: include_str!(
        "../../../semantics/kore/texts/t435-literal-rule-view/t435-literal-rule-view.k"
    ),
    file: "t435-literal-rule-view.k",
    module: "T435-LITERAL-RULE-VIEW",
    inputs: Inputs::Rules,
    control: None,
    readings: &[
        ("literal-first", &[&[Parses]]),
        ("prec-order", &[&[NoParse]]),
        ("rest", &[&[Halt]]),
    ],
    families: &[],
    identified: &[],
    decided: Some(LITERAL_OWN_PREC_IN_RULE_VIEW),
    krs: &[Parses],
    recorded: &[&[]],
    krs_compiles: true,
};

/// `kk:t112-prio-owise-written-rejected`: a rule writing `[owise, priority(40)]` beside a second
/// rewrite rule. The entry is settled: the text is a definition, its two rules as written (its
/// ruling, `ruling`). kompile's rejection of the text (exit 113) is no reading but the evidence
/// mutant `t112-not-a-definition-evidence`, a consumer that refuses the text. The one input is the
/// text, compiled by krs's frontend; the control is the same module with the first rule's
/// attributes removed. krs's frontend compiles the text, the ruling's outcome, so the mutant is
/// killed. The entry is settled, so the registry has no row for it.
const T112: Point = Point {
    entry: "kk:t112-prio-owise-written-rejected",
    text: include_str!(
        "../../../semantics/kore/texts/t112-prio-owise-written-rejected/t112-prio-owise-written-rejected.k"
    ),
    file: "t112-prio-owise-written-rejected.k",
    module: "T112-PRIO-OWISE-WRITTEN-REJECTED",
    inputs: Inputs::Definition {
        control: "module T112-PRIO-OWISE-WRITTEN-REJECTED
  imports INT
  imports BOOL
  syntax Cmd ::= a(Int) [symbol(a)] | b(Int) [symbol(b)] | c() [symbol(c)]
  configuration <k> $PGM:Cmd </k>
  rule <k> a(X) => b(X) </k>
  rule <k> a(_) => c() </k>
endmodule
",
    },
    control: None,
    readings: &[
        ("ruling", &[&[Parses]]),
        ("t112-not-a-definition-evidence", &[&[NoParse]]),
    ],
    families: &[],
    identified: &[],
    decided: None,
    krs: &[Parses],
    recorded: &[&[]],
    krs_compiles: true,
};

/// Whether krs's frontend compiles the texts of t430, t431, t433 and t434 now.
const KRS_COMPILES_PROGRAMS: bool = true;

const POINTS: [&Point; 6] = [&T430, &T431, &T433, &T434, &T435, &T112];

/// `text`, of the point's module, loaded as krust loads a definition for the Rust backend, with the
/// builtin prelude: the loader parses its configuration and its rules.
fn load(point: &Point, file: &str, text: &str) -> Result<LoadedDefinition, LoadError> {
    let mut resolver =
        |_: &str, path: &str| embedded(path).ok_or_else(|| format!("missing builtin {path}"));
    load_with_options(
        ResolvedSource::new(file, text),
        point.module,
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").expect("the embedded prelude")],
            ..CompilationBackend::Rust.load_options()
        },
    )
}

/// Whether `text` loads and compiles through krs's frontend; the error where it does not.
fn compiles(point: &Point, file: &str, text: &str) -> Result<(), String> {
    let loaded = load(point, file, text).map_err(|error| format!("load: {error}"))?;
    compile_loaded_definition(&loaded, CompileOptions::default())
        .map(|_| ())
        .map_err(|error| format!("compile: {}: {}", error.stage, error.message))
}

/// Whether `error` is the lexer's stop at `abc` that cites the point's entry.
fn halts_at_abc(point: &Point, error: &ParseError) -> bool {
    matches!(error, ParseError::LexingHalt(halt) if halt.token == "abc")
        && error.to_string().contains(point.entry)
}

/// The readings of registry rows a frontend answer records, as `(parameter, reading)`.
fn recorded(readings: &[ParameterReading]) -> Vec<Recorded> {
    readings
        .iter()
        .map(|reading| (reading.parameter, reading.reading))
        .collect()
}

/// krs's outcomes at the point's inputs, in the order of [`Point::readings`]' vectors, each with
/// the readings of registry rows krs records there.
fn krs_outcomes(point: &Point) -> Vec<(Outcome, Vec<Recorded>)> {
    let programs = match point.inputs {
        Inputs::Programs(programs) => programs,
        Inputs::Definition { control } => {
            compiles(point, "control.k", control).unwrap_or_else(|error| {
                panic!("{}: the control text compiles: {error}", point.entry)
            });
            let outcome = match compiles(point, point.file, point.text) {
                Ok(()) => Parses,
                Err(_) => NoParse,
            };
            return vec![(outcome, Vec::new())];
        }
        Inputs::Rules => {
            let outcome = match load(point, point.file, point.text) {
                Ok(_) => Parses,
                Err(LoadError::RuleParsing(RuleError::LexingHalt(halt)))
                    if halts_at_abc(point, &halt.error) =>
                {
                    Halt
                }
                Err(LoadError::RuleParsing(RuleError::LexingHalt(halt))) => {
                    panic!(
                        "{}: a halt at another token or point: {}",
                        point.entry, halt.error
                    )
                }
                Err(LoadError::RuleParsing(_)) => NoParse,
                Err(error) => panic!(
                    "{}: the text fails to load before its rules: {error}",
                    point.entry
                ),
            };
            return vec![(outcome, Vec::new())];
        }
    };
    let definition = load(point, point.file, point.text)
        .unwrap_or_else(|error| panic!("{}: the text loads: {error}", point.entry))
        .into_definition();
    let resolved = ResolvedDefinition::resolve(&definition)
        .unwrap_or_else(|error| panic!("{}: the definition resolves: {error:?}", point.entry));
    let parser = ProgramParser::from_resolved(&resolved, point.module)
        .unwrap_or_else(|error| panic!("{}: the program grammar builds: {error}", point.entry));
    let pgm = Sort::new("Pgm");
    if let Some(control) = point.control {
        let parsed = parser.parse(&pgm, control).unwrap_or_else(|error| {
            panic!(
                "{}: the control {control} parses under every reading: {error}",
                point.entry
            )
        });
        assert_eq!(
            recorded(parsed.readings()),
            [],
            "{}: the control {control} rests on no reading",
            point.entry
        );
    }
    let mut outcomes = Vec::new();
    for program in programs {
        outcomes.push(match parser.parse(&pgm, program) {
            Ok(parsed) => (Parses, recorded(parsed.readings())),
            Err(error) if halts_at_abc(point, &error.error) => (Halt, recorded(&error.readings)),
            Err(error) if matches!(*error.error, ParseError::LexingHalt(_)) => {
                panic!(
                    "{}: {program}: a halt at another token or point: {error}",
                    point.entry
                )
            }
            Err(error) => {
                assert!(
                    !error.to_string().contains("kk:"),
                    "{}: {program}: a failure naming an entry: {error}",
                    point.entry
                );
                (NoParse, recorded(&error.readings))
            }
        });
    }
    outcomes
}

/// The admissible outcome vectors of `reading` at `point`.
fn vectors(point: &Point, reading: &str) -> &'static [&'static [Outcome]] {
    point
        .readings
        .iter()
        .find(|(name, _)| *name == reading)
        .unwrap_or_else(|| panic!("{} has no reading {reading}", point.entry))
        .1
}

/// The family `reading` of `point`.
fn family_of<'a>(point: &'a Point, reading: &str) -> &'a Family {
    point
        .families
        .iter()
        .find(|family| family.reading == reading)
        .unwrap_or_else(|| panic!("{}#{reading} is no family", point.entry))
}

/// The admissible outcome vectors of a hypothesis of `point`: a reading, or a family's member
/// `<reading>[<member>]`.
fn hypothesis_vectors(point: &Point, hypothesis: &str) -> &'static [&'static [Outcome]] {
    let Some((reading, member)) = hypothesis
        .strip_suffix(']')
        .and_then(|named| named.split_once('['))
    else {
        return vectors(point, hypothesis);
    };
    family_of(point, reading)
        .members
        .iter()
        .find(|(name, _)| *name == member)
        .unwrap_or_else(|| panic!("{}#{reading} has no member {member}", point.entry))
        .1
}

/// The hypotheses of `point`: each reading that is no family and no family's member, and each
/// family's member (a reading that is a member is that member, so it is left out).
fn hypotheses(point: &Point) -> Vec<String> {
    let mut out = point
        .readings
        .iter()
        .map(|(name, _)| *name)
        .filter(|name| point.families.iter().all(|family| family.reading != *name))
        .filter(|name| {
            point
                .identified
                .iter()
                .all(|&(reading, ..)| reading != *name)
        })
        .map(str::to_owned)
        .collect::<Vec<_>>();
    for family in point.families {
        for (member, _) in family.members {
            out.push(format!("{}[{member}]", family.reading));
        }
    }
    out
}

/// The vectors of `hypothesis` that no other hypothesis of `point` admits: the outcomes that tell
/// it apart.
fn own_vectors(point: &Point, hypothesis: &str) -> Vec<&'static [Outcome]> {
    let all = hypotheses(point);
    assert!(
        all.iter().any(|h| h == hypothesis),
        "{}#{hypothesis} is no hypothesis: {all:?}",
        point.entry
    );
    hypothesis_vectors(point, hypothesis)
        .iter()
        .copied()
        .filter(|vector| {
            all.iter()
                .filter(|other| *other != hypothesis)
                .all(|other| !hypothesis_vectors(point, other).contains(vector))
        })
        .collect()
}

/// Whether `a` and `b` hold the same vectors.
fn same_vectors(a: &[&[Outcome]], b: &[&[Outcome]]) -> bool {
    a.iter().all(|vector| b.contains(vector)) && b.iter().all(|vector| a.contains(vector))
}

/// KCore's registry, `kcore/open-points.toml`, read as TOML.
fn registry() -> toml::Table {
    toml::from_str(include_str!("../../../../kcore/open-points.toml"))
        .expect("kcore/open-points.toml parses")
}

/// A registry row as the tests here read it.
#[derive(Debug, Eq, PartialEq)]
struct Row {
    name: String,
    status: Option<String>,
    default: Option<String>,
}

/// The registry's `[[parameter]]` rows whose `entry` is `entry`.
fn rows_for(registry: &toml::Table, entry: &str) -> Vec<Row> {
    let field = |row: &toml::Value, key: &str| {
        row.get(key)
            .and_then(toml::Value::as_str)
            .map(str::to_owned)
    };
    registry
        .get("parameter")
        .and_then(toml::Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or_default()
        .iter()
        .filter(|row| row.get("entry").and_then(toml::Value::as_str) == Some(entry))
        .map(|row| Row {
            name: field(row, "name").unwrap_or_else(|| "<no name>".to_owned()),
            status: field(row, "status"),
            default: field(row, "default"),
        })
        .collect()
}

/// The registry state every test here depends on: no `[[parameter]]` row names the point's entry
/// where the point states none ([`Point::decided`]), and exactly the one decided row with the
/// default it states where it states one, that default being one of its readings. A change fails
/// the test until it is rewritten to assert what krs must then do: a landed row, that krs computes
/// the decided reading's outcome on the control and records the reading.
fn registry_is_as_stated(point: &Point) {
    let rows = rows_for(&registry(), point.entry);
    match point.decided {
        None => assert!(
            rows.is_empty(),
            "{}: kcore/open-points.toml now has the row(s) {rows:?} for this entry; this test \
             asserts that the point awaits a decision and must be rewritten to assert that krs \
             computes the decided reading's outcome on its control and records the reading",
            point.entry
        ),
        Some((name, default)) => {
            vectors(point, default);
            assert_eq!(
                rows,
                [Row {
                    name: name.to_owned(),
                    status: Some("decided".to_owned()),
                    default: Some(default.to_owned()),
                }],
                "{}: the registry's rows for this entry",
                point.entry
            );
        }
    }
}

/// Where the registry decides the point: krs's outcomes are among the decided reading's, and
/// every reading krs records at an input is the decided row's, at least one input recording it,
/// so its answers name the reading they rest on. Nothing where the point is undecided. A point
/// observed through a load or a compile ([`Inputs::Rules`], [`Inputs::Definition`]) has no record
/// to name it: krs's loader and compiler carry no reading to their caller, so there the outcome
/// alone is asserted, and that no reading is recorded.
fn decided_reading_is_computed(point: &Point, krs: &[(Outcome, Vec<Recorded>)]) {
    let Some(row @ (_, default)) = point.decided else {
        return;
    };
    let outcomes = krs.iter().map(|(outcome, _)| *outcome).collect::<Vec<_>>();
    assert!(
        vectors(point, default).contains(&outcomes.as_slice()),
        "{}: krs's outcomes {outcomes:?} are not the decided reading {default}'s",
        point.entry
    );
    assert!(
        krs.iter()
            .all(|(_, readings)| readings.iter().all(|reading| *reading == row)),
        "{}: krs records a reading other than the decided row's: {krs:?}",
        point.entry
    );
    if !matches!(point.inputs, Inputs::Programs(_)) {
        assert!(
            krs.iter().all(|(_, readings)| readings.is_empty()),
            "{}: a load or a compile records a reading: {krs:?}",
            point.entry
        );
        return;
    }
    assert!(
        krs.iter().any(|(_, readings)| readings.contains(&row)),
        "{}: no answer of krs records the decided reading: {krs:?}",
        point.entry
    );
}

/// krs's outcomes at `point`, asserted to be what it does now, with what it records at each
/// input, and whether it compiles the text; where the registry decides the point, asserted to be
/// the decided reading's ([`decided_reading_is_computed`]).
fn krs_is_as_now(point: &Point) -> Vec<Outcome> {
    let krs = krs_outcomes(point);
    let outcomes = krs.iter().map(|(outcome, _)| *outcome).collect::<Vec<_>>();
    assert_eq!(
        outcomes, point.krs,
        "{}: krs's outcomes changed",
        point.entry
    );
    let records = krs
        .iter()
        .map(|(_, readings)| readings.as_slice())
        .collect::<Vec<_>>();
    assert_eq!(
        records, point.recorded,
        "{}: the readings krs records changed",
        point.entry
    );
    assert_eq!(
        compiles(point, point.file, point.text).is_ok(),
        point.krs_compiles,
        "{}: whether krs compiles the text changed",
        point.entry
    );
    decided_reading_is_computed(point, &krs);
    outcomes
}

/// The test of one hypothesis with a distinguishing control: the registry's state at its point
/// is the stated one, the hypothesis has an outcome of its own, and krs's outcomes are exactly
/// what it does now, which `takes` says are, or are not, among the hypothesis's. Where the
/// registry decides the point and `takes` holds, the hypothesis is the decided reading's (or the
/// member it is), and krs computes its outcome on the control, recording the reading: that test
/// covers it.
fn distinguishing_control(point: &Point, hypothesis: &str, takes: bool) {
    registry_is_as_stated(point);
    assert!(
        !own_vectors(point, hypothesis).is_empty(),
        "{}#{hypothesis}: no outcome of its own; the inputs do not tell it apart",
        point.entry
    );
    let krs = krs_is_as_now(point);
    assert_eq!(
        hypothesis_vectors(point, hypothesis).contains(&krs.as_slice()),
        takes,
        "{}#{hypothesis}: krs's outcomes {krs:?}",
        point.entry
    );
}

/// One test per hypothesis with a distinguishing control, and the table of their names that the
/// index's `[[control]]` rows are checked against. `takes` is whether krs's outcomes now are among
/// the hypothesis's, a coverage where the registry decides the point at that hypothesis: t430's
/// per-production, t431's `per-production-arbitrary[token]` (per-production-token), t433's and
/// t435's literal-first, and t434's `prec-order[kw]` (literal-first).
macro_rules! control_tests {
    ($($id:literal => $name:ident ($point:ident, $hypothesis:literal, $takes:literal);)*) => {
        $(
            #[doc = concat!("`", $id, "`: a distinguishing control.")]
            #[test]
            fn $name() {
                distinguishing_control(&$point, $hypothesis, $takes);
            }
        )*
        /// Each hypothesis id with a distinguishing control (a member's
        /// `kk:<entry>#<reading>[<member>]`) and the name of its test.
        const CONTROL_TESTS: &[(&str, &str)] = &[$(($id, stringify!($name))),*];
    };
}

control_tests! {
    "kk:t430-literal-two-prec#per-production" =>
        t430_per_production(T430, "per-production", true);
    "kk:t430-literal-two-prec#one-terminal" => t430_one_terminal(T430, "one-terminal", false);
    "kk:t430-literal-two-prec#rest" => t430_rest(T430, "rest", false);
    "kk:t431-literal-keyword-and-token#per-production-arbitrary[keyword]" =>
        t431_per_production_arbitrary_keyword(T431, "per-production-arbitrary[keyword]", false);
    "kk:t431-literal-keyword-and-token#per-production-arbitrary[token]" =>
        t431_per_production_arbitrary_token(T431, "per-production-arbitrary[token]", true);
    "kk:t431-literal-keyword-and-token#one-terminal" =>
        t431_one_terminal(T431, "one-terminal", false);
    "kk:t431-literal-keyword-and-token#rest" => t431_rest(T431, "rest", false);
    "kk:t433-literal-own-prec-before-regex#literal-first" =>
        t433_literal_first(T433, "literal-first", true);
    "kk:t433-literal-own-prec-before-regex#prec-order" =>
        t433_prec_order(T433, "prec-order", false);
    "kk:t433-literal-own-prec-before-regex#rest" => t433_rest(T433, "rest", false);
    "kk:t434-literal-equal-prec-regex#prec-order[kw]" =>
        t434_prec_order_kw(T434, "prec-order[kw]", true);
    "kk:t434-literal-equal-prec-regex#prec-order[name]" =>
        t434_prec_order_name(T434, "prec-order[name]", false);
    "kk:t435-literal-rule-view#literal-first" =>
        t435_literal_first(T435, "literal-first", true);
    "kk:t435-literal-rule-view#prec-order" => t435_prec_order(T435, "prec-order", false);
    "kk:t435-literal-rule-view#rest" => t435_rest(T435, "rest", false);
}

/// `t112-not-a-definition-evidence`, the evidence mutant of the settled
/// `kk:t112-prio-owise-written-rejected`: a consumer that refuses the text, as kompile does (exit
/// 113). The text tells it from the ruling, which compiles it; krs's frontend compiles it, the
/// ruling's outcome, so the mutant is killed. The registry has no row for the entry.
#[test]
fn t112_not_a_definition_evidence() {
    distinguishing_control(&T112, "t112-not-a-definition-evidence", false);
    assert!(
        vectors(&T112, "ruling").contains(&T112.krs),
        "krs does not compute the ruling's outcome on the text: the mutant is not killed"
    );
}

/// Each frontend evidence mutant and the name of its test, which the index's `[[evidence]]` rows
/// are checked against.
const EVIDENCE_TESTS: &[(&str, &str)] = &[(
    "t112-not-a-definition-evidence",
    "t112_not_a_definition_evidence",
)];

/// The test of a family: its reading's outcome vectors are exactly its members', each member's
/// vectors no other member's, so a parser that implements the reading implements exactly one
/// member. Over the tabulated inputs this is a check; that no other input parts them otherwise is
/// the argument of its `[[family]]` row. krs's outcomes are what it does now.
fn family(point: &Point, reading: &str) {
    registry_is_as_stated(point);
    let family = family_of(point, reading);
    for (at, (member, theirs)) in family.members.iter().enumerate() {
        for (other, others) in &family.members[at + 1..] {
            assert!(
                theirs.iter().all(|vector| !others.contains(vector)),
                "{}#{reading}: the members {member} and {other} share an outcome",
                point.entry
            );
        }
    }
    let members = family
        .members
        .iter()
        .flat_map(|(_, theirs)| theirs.iter().copied())
        .collect::<Vec<_>>();
    assert!(
        same_vectors(vectors(point, reading), &members),
        "{}#{reading}: its outcomes are not exactly its members'",
        point.entry
    );
    krs_is_as_now(point);
}

/// The test of a reading that is a family's member (a `[[not_distinguishable]]` row, a relation):
/// the two admit the same outcome vectors, so they are one hypothesis, the member, whose control is
/// the reading's. Over the tabulated inputs this is a check; that no other input separates them is the
/// row's argument. krs's outcomes are what it does now.
fn is_the_member(point: &Point, reading: &str, of: &str, member: &str) {
    registry_is_as_stated(point);
    assert!(
        point.identified.contains(&(reading, of, member)),
        "{}#{reading}: the point does not make it {of}[{member}]",
        point.entry
    );
    assert!(
        same_vectors(
            vectors(point, reading),
            hypothesis_vectors(point, &format!("{of}[{member}]"))
        ),
        "{}#{reading}: its outcomes are not {of}[{member}]'s",
        point.entry
    );
    krs_is_as_now(point);
}

/// One test per family, and the table the index's `[[family]]` rows are checked against.
macro_rules! family_tests {
    ($($id:literal => $name:ident ($point:ident, $reading:literal);)*) => {
        $(
            #[doc = concat!("`", $id, "`: a family; its hypotheses are its members.")]
            #[test]
            fn $name() {
                family(&$point, $reading);
            }
        )*
        /// Each family's reading id, its point and reading, and the name of its test.
        const FAMILY_TESTS: &[(&str, &Point, &str, &str)] =
            &[$(($id, &$point, $reading, stringify!($name))),*];
    };
}

family_tests! {
    "kk:t431-literal-keyword-and-token#per-production-arbitrary" =>
        t431_per_production_arbitrary_is_a_family(T431, "per-production-arbitrary");
    "kk:t434-literal-equal-prec-regex#prec-order" =>
        t434_prec_order_is_a_family(T434, "prec-order");
}

/// One test per reading that is a family's member, and the table the index's
/// `[[not_distinguishable]]` rows are checked against.
macro_rules! member_tests {
    ($($id:literal => $name:ident ($point:ident, $reading:literal, $of:literal, $member:literal);)*) => {
        $(
            #[doc = concat!("`", $id, "` is the member `", $of, "[", $member, "]`.")]
            #[test]
            fn $name() {
                is_the_member(&$point, $reading, $of, $member);
            }
        )*
        /// Each reading id that is a member, its point, reading, family and member, and the name
        /// of its test.
        const MEMBER_TESTS: &[(&str, &Point, &str, &str, &str, &str)] =
            &[$(($id, &$point, $reading, $of, $member, stringify!($name))),*];
    };
}

member_tests! {
    "kk:t431-literal-keyword-and-token#per-production-keyword" =>
        t431_per_production_keyword_is_the_member_keyword(
            T431, "per-production-keyword", "per-production-arbitrary", "keyword");
    "kk:t431-literal-keyword-and-token#per-production-token" =>
        t431_per_production_token_is_the_member_token(
            T431, "per-production-token", "per-production-arbitrary", "token");
    "kk:t434-literal-equal-prec-regex#literal-first" =>
        t434_literal_first_is_the_member_kw(T434, "literal-first", "prec-order", "kw");
}

/// [`registry_is_as_stated`]'s lookup finds a row that names an entry, and only such a row, with
/// its status and default.
#[test]
fn a_registry_row_for_an_entry_is_found() {
    let registry: toml::Table = toml::from_str(
        "[[parameter]]\nname = \"literal-pairing\"\nentry = \"kk:t430-literal-two-prec\"\nstatus = \"decided\"\n\
         default = \"rest\"\n\
         [[parameter]]\nname = \"other\"\nentry = \"kk:t431-literal-keyword-and-token\"\n",
    )
    .expect("the literal parses");
    assert_eq!(
        rows_for(&registry, T430.entry),
        [Row {
            name: "literal-pairing".to_owned(),
            status: Some("decided".to_owned()),
            default: Some("rest".to_owned()),
        }]
    );
    assert!(rows_for(&registry, T433.entry).is_empty());
    assert!(rows_for(&toml::Table::new(), T430.entry).is_empty());
}

/// The vectors stated above have one outcome per input, and so has krs's.
#[test]
fn every_point_states_one_outcome_per_input_for_each_reading() {
    for point in POINTS {
        let inputs = match point.inputs {
            Inputs::Programs(programs) => programs.len(),
            Inputs::Rules | Inputs::Definition { .. } => 1,
        };
        assert_eq!(point.krs.len(), inputs, "{}", point.entry);
        assert_eq!(point.recorded.len(), inputs, "{}", point.entry);
        let members = point.families.iter().flat_map(|family| {
            family
                .members
                .iter()
                .map(move |(member, theirs)| (format!("{}[{member}]", family.reading), *theirs))
        });
        for (name, vectors) in point
            .readings
            .iter()
            .map(|(name, theirs)| ((*name).to_owned(), *theirs))
            .chain(members)
        {
            assert!(!vectors.is_empty(), "{}#{name}", point.entry);
            assert!(
                vectors.iter().all(|vector| vector.len() == inputs),
                "{}#{name}",
                point.entry
            );
        }
    }
}

/// A member's vectors are one behaviour's: one vector each, the family's reading being one of
/// the point's readings, and a reading that is a member names a family of its point and one of
/// its members.
#[test]
fn every_family_member_is_one_behaviour_and_every_relation_names_one() {
    for point in POINTS {
        for family in point.families {
            vectors(point, family.reading);
            assert!(
                family.members.len() >= 2,
                "{}#{}",
                point.entry,
                family.reading
            );
            for (member, theirs) in family.members {
                assert_eq!(
                    theirs.len(),
                    1,
                    "{}#{}[{member}]",
                    point.entry,
                    family.reading
                );
            }
        }
        for &(reading, of, member) in point.identified {
            vectors(point, reading);
            hypothesis_vectors(point, &format!("{of}[{member}]"));
            assert!(
                point
                    .families
                    .iter()
                    .all(|family| family.reading != reading),
                "{}#{reading} is a family",
                point.entry
            );
        }
    }
}

/// What each row of FRONTEND-TESTS.toml's table `key` names, and its `test`, every row's other
/// string fields checked present: a `[[control]]`'s hypothesis (`reading`, or
/// `reading[member]`), a `[[family]]`'s `reading` and then its `members`, a
/// `[[not_distinguishable]]`'s `reading`, `family` and `member`, an `[[evidence]]`'s `mutant`.
fn index_rows(index: &toml::Table, key: &str) -> Vec<(Vec<String>, String)> {
    index
        .get(key)
        .and_then(toml::Value::as_array)
        .unwrap_or_else(|| panic!("FRONTEND-TESTS.toml has [[{key}]] rows"))
        .iter()
        .map(|row| {
            let field = |name: &str| {
                row.get(name)
                    .and_then(toml::Value::as_str)
                    .filter(|value| !value.trim().is_empty())
                    .unwrap_or_else(|| panic!("a [[{key}]] row without {name}: {row:?}"))
                    .to_owned()
            };
            if matches!(key, "family" | "not_distinguishable" | "evidence") {
                field("argument");
            }
            let names = match key {
                "evidence" => {
                    assert!(
                        row.get("kompile_exit")
                            .and_then(toml::Value::as_integer)
                            .is_some_and(|code| code != 0),
                        "an [[evidence]] row without a nonzero kompile_exit: {row:?}"
                    );
                    vec![field("mutant")]
                }
                "family" => std::iter::once(field("reading"))
                    .chain(
                        row.get("members")
                            .and_then(toml::Value::as_array)
                            .unwrap_or_else(|| panic!("a [[family]] row without members: {row:?}"))
                            .iter()
                            .map(|member| {
                                member
                                    .as_str()
                                    .unwrap_or_else(|| panic!("a member is no string: {row:?}"))
                                    .to_owned()
                            }),
                    )
                    .collect(),
                "not_distinguishable" => vec![field("reading"), field("family"), field("member")],
                _ if row.get("member").is_some() => {
                    vec![format!("{}[{}]", field("reading"), field("member"))]
                }
                _ => vec![field("reading")],
            };
            (names, field("test"))
        })
        .collect()
}

/// `krs/semantics/kore/FRONTEND-TESTS.toml` holds exactly one `[[control]]` row per hypothesis with
/// a distinguishing control, one `[[family]]` row (with its members) per family, one
/// `[[not_distinguishable]]` row per reading that is a family's member (with the family and the
/// member), and one `[[evidence]]` row per evidence mutant, each naming its test in this file, and
/// no other row: check.py's frontend line reads the index alone, and this test keeps it the tests
/// that exist. The families and the members' tables are the points' own. It holds no covered row:
/// check.py has no row form that records a coverage yet, so each hypothesis the registry decides
/// and a test covers (t430's per-production, t431's `per-production-arbitrary[token]`, t433's and
/// t435's literal-first, t434's `prec-order[kw]`) stands in it as a control, and the killed
/// `t112-not-a-definition-evidence` as an evidence row.
#[test]
fn the_index_names_exactly_the_tests_here() {
    let index: toml::Table =
        toml::from_str(include_str!("../../../semantics/kore/FRONTEND-TESTS.toml"))
            .expect("FRONTEND-TESTS.toml parses");
    let this_file = file!().replace('\\', "/");
    let test = |name: &str| format!("{this_file}::{name}");
    let families = FAMILY_TESTS
        .iter()
        .map(|&(id, point, reading, name)| {
            assert_eq!(id, format!("{}#{reading}", point.entry), "{name}");
            let members = family_of(point, reading).members.iter().map(|(m, _)| *m);
            let names = std::iter::once(id)
                .chain(members)
                .map(str::to_owned)
                .collect();
            (names, test(name))
        })
        .collect::<Vec<_>>();
    let members = MEMBER_TESTS
        .iter()
        .map(|&(id, point, reading, of, member, name)| {
            assert_eq!(id, format!("{}#{reading}", point.entry), "{name}");
            let family = format!("{}#{of}", point.entry);
            (vec![id.to_owned(), family, member.to_owned()], test(name))
        })
        .collect::<Vec<_>>();
    for point in POINTS {
        let mut tested = FAMILY_TESTS
            .iter()
            .filter(|(_, of, _, _)| std::ptr::eq(*of, point))
            .map(|(_, _, reading, _)| *reading)
            .collect::<Vec<_>>();
        let mut stated = point
            .families
            .iter()
            .map(|family| family.reading)
            .collect::<Vec<_>>();
        tested.sort_unstable();
        stated.sort_unstable();
        assert_eq!(tested, stated, "{}: the families tested", point.entry);
        let mut tested = MEMBER_TESTS
            .iter()
            .filter(|(_, of, ..)| std::ptr::eq(*of, point))
            .map(|&(_, _, reading, of, member, _)| (reading, of, member))
            .collect::<Vec<_>>();
        let mut stated = point.identified.to_vec();
        tested.sort_unstable();
        stated.sort_unstable();
        assert_eq!(tested, stated, "{}: the members tested", point.entry);
    }
    let single = |tests: &[(&str, &str)]| {
        tests
            .iter()
            .map(|(id, name)| (vec![(*id).to_owned()], test(name)))
            .collect::<Vec<_>>()
    };
    for (key, mut expected) in [
        ("control", single(CONTROL_TESTS)),
        ("family", families),
        ("not_distinguishable", members),
        ("evidence", single(EVIDENCE_TESTS)),
    ] {
        let mut indexed = index_rows(&index, key);
        indexed.sort();
        expected.sort();
        assert_eq!(indexed, expected, "[[{key}]]");
    }
    assert!(
        index.get("covered").is_none(),
        "FRONTEND-TESTS.toml has [[covered]] rows, a row form check.py does not read yet"
    );
}
