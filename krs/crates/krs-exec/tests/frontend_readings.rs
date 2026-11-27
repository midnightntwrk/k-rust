//! The readings of the catalogue's lexer points, told apart by the K frontend krs pins (FRONTCOV,
//! k-rust-a8, graph v104).
//!
//! `kk:t430-literal-two-prec`, `kk:t431-literal-keyword-and-token`,
//! `kk:t433-literal-own-prec-before-regex`, `kk:t434-literal-equal-prec-regex` and
//! `kk:t435-literal-rule-view` ask how a literal token production ranks against another literal or
//! against a regular expression. kompile rejects their texts, so they have no KORE and kore.k cannot
//! speak to them: each reading is covered here instead, by a test that loads the entry's committed
//! text (`include_str!`), runs krs's frontend (the pinned `k-rust` loader, program parser and rule
//! parser) on the inputs where the readings differ, and compares what it does with what the reading
//! predicts. `krs/semantics/kore/FRONTEND-TESTS.toml` maps each covered reading id to its test, and
//! [`the_index_names_exactly_the_tests_that_cover_a_reading`] checks the map against this file.
//!
//! A reading predicts, for the inputs of its point, the outcomes a consumer that takes it may give:
//! a set of outcome vectors, one for a reading that fixes every outcome, several for one that leaves
//! a choice open. A reading is told apart where one of its vectors is no other reading's.
//!
//! All five entries are unsettled, and neither KCore's registry (`kcore/open-points.toml`) nor
//! krust's pending rows hold a parameter for them: no reading is decided. So each test asserts what
//! krs does now and records that it awaits a decision. krs takes no reading: at every input where
//! the readings differ its lexer stops at the token `abc`, citing the entry ([`Outcome::Halt`]),
//! which is no reading's outcome. When a decision lands, the decided reading's test is the one that
//! must then find krs's outcomes among its vectors, and every other reading's that must not.

use k_rust::{
    builtin::embedded,
    definition::{Definition, ResolvedDefinition},
    inner::{ParseError, ProgramParser, RuleError, resolve_rule_bubbles},
    kast::Sort,
    kompile::CompilationBackend,
    outer::{LoadOptions, ResolvedSource, load_with_options},
};

/// What krs's frontend does at one input of a point.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Outcome {
    /// The input parses.
    Parses,
    /// The input does not parse: a parse error, a token lexed as another sort than the one its
    /// place needs.
    NoParse,
    /// Lexing stops at the token `abc`, citing the point's entry, and takes no reading of it.
    Halt,
}

use Outcome::{Halt, NoParse, Parses};

/// The inputs a lexer point is observed at, in its entry's text.
#[derive(Clone, Copy)]
enum Inputs {
    /// Programs at the program sort `Pgm`, parsed by the main module's program parser.
    Programs(&'static [&'static str]),
    /// The text's rules, resolved in the rule view, then programs at `Pgm`.
    RulesThenPrograms(&'static [&'static str]),
}

/// A lexer point of the catalogue: its entry, text, inputs and readings.
struct Point {
    /// The entry's full id, which a halt cites.
    entry: &'static str,
    /// The entry's committed K text.
    text: &'static str,
    file: &'static str,
    module: &'static str,
    inputs: Inputs,
    /// A program the frontend must parse whatever the readings, so that a halt is not a grammar
    /// that failed to build, or `None` where every program of the text writes the token.
    control: Option<&'static str>,
    /// Each reading's name and its admissible outcome vectors, one outcome per input (for
    /// `RulesThenPrograms`, the rules' outcome first), as the entry's `[[reading]]` answers state.
    readings: &'static [(&'static str, &'static [&'static [Outcome]])],
}

/// `kk:t430-literal-two-prec`: `Foo ::= "abc" [token, prec(1)]` and `Bar ::= "abc" [token, prec(2)]`.
/// per-production: `abc` lexes as `Bar`, so `foo(abc)` does not parse and `bar(abc)` does;
/// one-terminal: both parse.
const T430: Point = Point {
    entry: "kk:t430-literal-two-prec",
    text: include_str!("../../../semantics/kore/texts/t430-literal-two-prec/t430-literal-two-prec.k"),
    file: "t430-literal-two-prec.k",
    module: "T430-LITERAL-TWO-PREC",
    inputs: Inputs::Programs(&["foo(abc)", "bar(abc)"]),
    control: None,
    readings: &[
        ("per-production", &[&[NoParse, Parses]]),
        ("one-terminal", &[&[Parses, Parses]]),
    ],
};

/// `kk:t431-literal-keyword-and-token`: `Exp ::= "abc"` and `Foo ::= "abc" [token, prec(1)]`.
/// per-production-keyword: `exp(abc)` parses, `foo(abc)` does not; per-production-token: the
/// converse; per-production-arbitrary: exactly one of them, the text not saying which;
/// one-terminal: both.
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
    ],
};

/// `kk:t433-literal-own-prec-before-regex`: `Name ::= r"[a-c]+" [token, prec(2)]` and
/// `Kw ::= "abc" [token, prec(1)]`. literal-first: `kw(abc)` parses, `name(abc)` does not;
/// prec-order: the converse. Under both, `name(cab)` is a `Name`.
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
    ],
};

/// `kk:t434-literal-equal-prec-regex`: the regex and the literal both at `prec(2)`. literal-first:
/// `kw(abc)` parses, `name(abc)` does not; prec-order: exactly one of them, the text not saying
/// which. Under both, `name(cab)` is a `Name`.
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
};

/// `kk:t435-literal-rule-view`: `Kw ::= "abc" [token, prec(1)]` written in the rule
/// `<k> kw(abc) => .K </k>`, where K's `#LowerId` at 2 matches it. literal-first: the rule parses;
/// prec-order: the rule is a parse error at `abc`. Under both the program `kw(abc)` parses, no
/// regex matching `abc` in the program view: the rule alone tells them apart.
const T435: Point = Point {
    entry: "kk:t435-literal-rule-view",
    text: include_str!("../../../semantics/kore/texts/t435-literal-rule-view/t435-literal-rule-view.k"),
    file: "t435-literal-rule-view.k",
    module: "T435-LITERAL-RULE-VIEW",
    inputs: Inputs::RulesThenPrograms(&["kw(abc)"]),
    // the program kw(abc), an input, is the outcome every reading shares
    control: None,
    readings: &[
        ("literal-first", &[&[Parses, Parses]]),
        ("prec-order", &[&[NoParse, Parses]]),
    ],
};

/// The point's text loaded as krust loads a definition for the Rust backend, with the builtin
/// prelude; its rules stay bubbles.
fn load(point: &Point) -> Definition {
    let mut resolver =
        |_: &str, path: &str| embedded(path).ok_or_else(|| format!("missing builtin {path}"));
    load_with_options(
        ResolvedSource::new(point.file, point.text),
        point.module,
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").expect("the embedded prelude")],
            ..CompilationBackend::Rust.load_options()
        },
    )
    .unwrap_or_else(|error| panic!("{}: the text loads: {error}", point.entry))
    .into_definition()
}

/// Whether `error` is the lexer's stop at `abc` that cites the point's entry.
fn halts_at_abc(point: &Point, error: &ParseError) -> bool {
    matches!(error, ParseError::LexingHalt(halt) if halt.token == "abc")
        && error.to_string().contains(point.entry)
}

/// krs's outcomes at the point's inputs, in the order of [`Point::readings`]' vectors.
fn krs_outcomes(point: &Point) -> Vec<Outcome> {
    let definition = load(point);
    let mut outcomes = Vec::new();
    let programs = match point.inputs {
        Inputs::Programs(programs) => programs,
        Inputs::RulesThenPrograms(programs) => {
            outcomes.push(match resolve_rule_bubbles(&definition) {
                Ok(_) => Parses,
                Err(RuleError::LexingHalt(halt)) if halts_at_abc(point, &halt.error) => Halt,
                Err(RuleError::LexingHalt(halt)) => {
                    panic!("{}: a halt at another token or point: {}", point.entry, halt.error)
                }
                Err(_) => NoParse,
            });
            programs
        }
    };
    let resolved = ResolvedDefinition::resolve(&definition)
        .unwrap_or_else(|error| panic!("{}: the definition resolves: {error:?}", point.entry));
    let parser = ProgramParser::from_resolved(&resolved, point.module)
        .unwrap_or_else(|error| panic!("{}: the program grammar builds: {error}", point.entry));
    let pgm = Sort::new("Pgm");
    if let Some(control) = point.control {
        assert!(
            parser.parse(&pgm, control).is_ok(),
            "{}: the control {control} parses under every reading",
            point.entry
        );
    }
    for program in programs {
        outcomes.push(match parser.parse(&pgm, program) {
            Ok(_) => Parses,
            Err(error) if halts_at_abc(point, &error.error) => Halt,
            Err(error) if matches!(*error.error, ParseError::LexingHalt(_)) => {
                panic!("{}: {program}: a halt at another token or point: {error}", point.entry)
            }
            Err(_) => NoParse,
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

/// The vectors of `reading` that no other reading of `point` admits: the outcomes that tell it
/// apart.
fn own_vectors(point: &Point, reading: &str) -> Vec<&'static [Outcome]> {
    vectors(point, reading)
        .iter()
        .copied()
        .filter(|vector| {
            point
                .readings
                .iter()
                .filter(|(name, _)| *name != reading)
                .all(|(_, others)| !others.contains(vector))
        })
        .collect()
}

/// The test of one reading of an unsettled point no registry row decides: the reading is told
/// apart by the point's inputs, and krs, which takes no reading, stops at `abc` wherever an input
/// writes it in a place the readings part, so its outcomes are not among the reading's. The
/// reading awaits a decision.
fn awaits_decision(point: &Point, reading: &str) {
    assert!(
        !own_vectors(point, reading).is_empty(),
        "{}#{reading}: no outcome of its own; the inputs do not tell it apart",
        point.entry
    );
    let krs = krs_outcomes(point);
    assert!(
        krs.contains(&Halt),
        "{}: krs's outcomes {krs:?} take a reading, and the entry decides none",
        point.entry
    );
    assert!(
        !vectors(point, reading).contains(&krs.as_slice()),
        "{}#{reading}: krs's outcomes {krs:?} are the reading's",
        point.entry
    );
}

/// One test per reading id, and the table of their names that the index is checked against.
macro_rules! reading_tests {
    ($($reading:literal => $name:ident ($point:ident, $read:literal);)*) => {
        $(
            #[doc = concat!("`", $reading, "` (unsettled, no registry row): awaits a decision.")]
            #[test]
            fn $name() {
                awaits_decision(&$point, $read);
            }
        )*
        /// Each covered reading id and the name of its test.
        const READING_TESTS: &[(&str, &str)] = &[$(($reading, stringify!($name))),*];
    };
}

reading_tests! {
    "kk:t430-literal-two-prec#per-production" => t430_per_production(T430, "per-production");
    "kk:t430-literal-two-prec#one-terminal" => t430_one_terminal(T430, "one-terminal");
    "kk:t431-literal-keyword-and-token#per-production-keyword" =>
        t431_per_production_keyword(T431, "per-production-keyword");
    "kk:t431-literal-keyword-and-token#per-production-token" =>
        t431_per_production_token(T431, "per-production-token");
    "kk:t431-literal-keyword-and-token#one-terminal" => t431_one_terminal(T431, "one-terminal");
    "kk:t433-literal-own-prec-before-regex#literal-first" =>
        t433_literal_first(T433, "literal-first");
    "kk:t433-literal-own-prec-before-regex#prec-order" => t433_prec_order(T433, "prec-order");
    "kk:t434-literal-equal-prec-regex#literal-first" => t434_literal_first(T434, "literal-first");
    "kk:t434-literal-equal-prec-regex#prec-order" => t434_prec_order(T434, "prec-order");
    "kk:t435-literal-rule-view#literal-first" => t435_literal_first(T435, "literal-first");
    "kk:t435-literal-rule-view#prec-order" => t435_prec_order(T435, "prec-order");
}

/// `kk:t431-literal-keyword-and-token#per-production-arbitrary` is not told apart by any input:
/// a consumer that takes it lexes `abc` as the keyword or as `Foo`'s token, one of them, and so
/// behaves at every program as one taking per-production-keyword or per-production-token does.
/// Every outcome vector it admits is another reading's, so no parser test covers it, and the index
/// holds no row for it. krs's outcomes are none of them.
#[test]
fn t431_per_production_arbitrary_is_not_told_apart_by_any_input() {
    let reading = "per-production-arbitrary";
    assert!(own_vectors(&T431, reading).is_empty());
    let krs = krs_outcomes(&T431);
    assert_eq!(krs, [Halt, Halt]);
    assert!(!vectors(&T431, reading).contains(&krs.as_slice()));
}

/// The vectors stated above have one outcome per input, and every point's readings are the
/// entry's: each `[[reading]]` name of its entry, once.
#[test]
fn every_point_states_one_outcome_per_input_for_each_reading() {
    for point in [&T430, &T431, &T433, &T434, &T435] {
        let inputs = match point.inputs {
            Inputs::Programs(programs) => programs.len(),
            Inputs::RulesThenPrograms(programs) => programs.len() + 1,
        };
        for (name, vectors) in point.readings {
            assert!(!vectors.is_empty(), "{}#{name}", point.entry);
            assert!(
                vectors.iter().all(|vector| vector.len() == inputs),
                "{}#{name}",
                point.entry
            );
        }
    }
}

/// `krs/semantics/kore/FRONTEND-TESTS.toml` holds exactly one `[[frontend]]` row per covered
/// reading id, naming its test in this file, and no other row: check.py's frontend count reads the
/// index alone, and this test keeps it the tests that exist.
#[test]
fn the_index_names_exactly_the_tests_that_cover_a_reading() {
    let index: toml::Table =
        toml::from_str(include_str!("../../../semantics/kore/FRONTEND-TESTS.toml"))
            .expect("FRONTEND-TESTS.toml parses");
    let rows = index
        .get("frontend")
        .and_then(toml::Value::as_array)
        .expect("FRONTEND-TESTS.toml has [[frontend]] rows");
    let mut indexed = rows
        .iter()
        .map(|row| {
            let field = |key: &str| {
                row.get(key)
                    .and_then(toml::Value::as_str)
                    .unwrap_or_else(|| panic!("a row without {key}: {row:?}"))
                    .to_owned()
            };
            (field("reading"), field("test"))
        })
        .collect::<Vec<_>>();
    let this_file = file!().replace('\\', "/");
    let mut expected = READING_TESTS
        .iter()
        .map(|(reading, name)| ((*reading).to_owned(), format!("{this_file}::{name}")))
        .collect::<Vec<_>>();
    indexed.sort();
    expected.sort();
    assert_eq!(indexed, expected);
}
