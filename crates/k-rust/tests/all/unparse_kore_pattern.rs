//! The route from a term of the native kore.k's grammar back to KORE (`k_rust::unparse`): a KORE
//! text read by kore.k's program parser at `KorePattern`, written back through
//! `kore-syntax.k`'s productions and parsed by k-rust's KORE parser, is the pattern k-rust's KORE
//! parser reads from the text itself. The grammar is the frontend of krust's kcompile of
//! `krs/semantics/kore/native/kore.k` (the loaded definition reduced as `frontend.json` is), and
//! the productions are those of its syntax module, `KORE-NATIVE-SYNTAX`, the module a program
//! is read with.

use std::path::PathBuf;
use std::sync::LazyLock;

use k_rust::{
    builtin::embedded,
    inner::ProgramParser,
    kast::{Sort, Term, json},
    kompile::{CompilationBackend, ProgramGrammar, retain_runtime_frontend_sentences},
    kore::parser::parse_pattern,
    outer::{LoadOptions, ResolvedSource, load_with_options},
    unparse::{UnparseError, kore_pattern_of, program_text},
};

const SYNTAX_MODULE: &str = "KORE-NATIVE-SYNTAX";

struct Kore {
    grammar: ProgramGrammar,
    parser: ProgramParser,
}

#[path = "../support/kore_root.rs"]
mod kore_root;

fn native() -> PathBuf {
    kore_root::kore_root().join("native")
}

/// kore.k loaded once per test binary, with the prelude, as `krust kcompile` loads it.
static KORE: LazyLock<Kore> = LazyLock::new(|| {
    let directory = native();
    let source = std::fs::read_to_string(directory.join("kore.k")).unwrap();
    let mut resolver = |_: &str, required: &str| {
        let local = directory.join(required);
        if local.is_file() {
            let text = std::fs::read_to_string(&local).map_err(|error| error.to_string())?;
            return Ok(ResolvedSource::new(local.display().to_string(), text));
        }
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = load_with_options(
        ResolvedSource::new(directory.join("kore.k").display().to_string(), source),
        "KORE-NATIVE",
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            ..CompilationBackend::Rust.load_options()
        },
    )
    .unwrap();
    let mut frontend = loaded.into_definition();
    retain_runtime_frontend_sentences(&mut frontend);
    let grammar = ProgramGrammar::new(&frontend).unwrap();
    let parser = ProgramParser::from_resolved(grammar.resolved(), SYNTAX_MODULE).unwrap();
    Kore { grammar, parser }
});

fn sort(name: &str) -> Sort {
    Sort::new(name)
}

/// kore.k's reading of `text` at `sort`, presented, as it is in memory: the term is wrapped in
/// parser annotations (`Term::Annotated`, at least at its top), which `Term`'s `Debug` and
/// equality do not show.
fn read_annotated(text: &str, at: &str) -> Term {
    let kore = &*KORE;
    let parsed = kore
        .parser
        .parse(&sort(at), text)
        .unwrap_or_else(|error| panic!("kore.k reads {text:?} at {at}: {error}"));
    kore.parser.present(parsed).term().clone()
}

/// kore.k's reading of `text` at `sort` as the binding hands it on: `parseProgram` serializes
/// the presented term as KAST JSON, which carries no annotation, and `korePatternOf` reads that
/// JSON back. So an application is a top-level `Term::Apply` here, and not in
/// [`read_annotated`].
fn read(text: &str, at: &str) -> Term {
    let json = json::to_string(&read_annotated(text, at)).unwrap();
    json::from_str(&json).unwrap()
}

fn kore_of(term: &Term) -> Result<k_rust::kore::ast::Pattern, UnparseError> {
    let kore = &*KORE;
    kore_pattern_of(
        kore.grammar.resolved(),
        &kore.parser,
        term,
        &sort("KorePattern"),
    )
}

/// One text per `KorePattern` alternative of `kore-syntax.k`, and the combinations a8 names:
/// sort parameters, both kinds of variable, domain values with escapes, nested collections.
const ROUND_TRIPS: &[&str] = &[
    // KoreApp: plain and backslash symbols, empty and non-empty sort and argument lists.
    r#"f{}()"#,
    r#"Lbl'Unds'foo'-bar{}(X:SortInt{})"#,
    r#"\foo{}()"#,
    r#"g{S, SortList{SortInt{}}, T}(X:S, Y:SortList{SortInt{}}, Z:T)"#,
    // KoreElemVar, KoreSetVar.
    r#"X:SortInt{}"#,
    r#"@X:SortSet{}"#,
    r#"X':S"#,
    // KoreString: plain and with each escape. A raw character outside printable ASCII (`é`) is
    // not a KORE <char> (kore-syntax.md, "String literals"), and kore.k's KoreString does not
    // read it; it is written as an escape.
    r#""""#,
    r#""a b\t\n\f\r\"\\\x41\U0001F600""#,
    // The four-digit escape at the edges of the surrogate gap and at U+00E9, and the eight-digit
    // escape at the largest code point.
    r#""\u00e9\uD7FF\uE000\U0010FFFF""#,
    // Connectives.
    r#"\top{SortBool{}}()"#,
    r#"\bottom{S}()"#,
    r#"\not{SortBool{}}(X:SortBool{})"#,
    r#"\and{S}()"#,
    r#"\and{S}(X:S)"#,
    r#"\and{SortInt{}}(X:SortInt{}, \top{SortInt{}}(), f{}())"#,
    r#"\or{S}(X:S, \bottom{S}())"#,
    r#"\implies{S}(X:S, Y:S)"#,
    r#"\iff{S}(X:S, Y:S)"#,
    // Quantifiers.
    r#"\exists{SortInt{}}(X:SortInt{}, \equals{SortInt{}, SortInt{}}(X:SortInt{}, f{}()))"#,
    r#"\forall{S}(X:SortInt{}, \ceil{SortInt{}, S}(X:SortInt{}))"#,
    // Fixpoints.
    r#"\mu{}(@X:SortInt{}, @X:SortInt{})"#,
    r#"\nu{}(@X:SortInt{}, \not{SortInt{}}(@X:SortInt{}))"#,
    // Predicates.
    r#"\ceil{SortInt{}, SortBool{}}(f{}())"#,
    r#"\floor{SortInt{}, SortBool{}}(f{}())"#,
    r#"\equals{SortInt{}, R}(\dv{SortInt{}}("1"), X:SortInt{})"#,
    r#"\in{SortInt{}, R}(X:SortInt{}, \dv{SortInt{}}("1"))"#,
    // Rewriting.
    r#"\next{S}(X:S)"#,
    r#"\rewrites{S}(X:S, Y:S)"#,
    // Domain values, with escapes.
    r#"\dv{SortString{}}("")"#,
    // U+2028, which K's default layout reads as whitespace, is not a KORE <char> written raw;
    // it is written as its escape.
    r#"\dv{SortString{}}("q\"uote\\back\x7f \u2028")"#,
    // Sugar, kept as written by kore.k and read by the KORE parser from either text.
    r#"\left-assoc{}(f{}(a{}(), b{}(), c{}()))"#,
    r#"\right-assoc{}(f{}(a{}(), b{}(), c{}()))"#,
    // Nested collections: a map of sets, as a definition's collection symbols spell one.
    r#"Lbl'Unds'Map'Unds'{}(Lbl'UndsPipe'-'-GT-Unds'{}(\dv{SortInt{}}("1"), Lbl'Unds'Set'Unds'{}(LblSetItem{}(\dv{SortInt{}}("2")), Lbl'Unds'Set'Unds'{}(LblSetItem{}(inj{SortBool{}, SortKItem{}}(\dv{SortBool{}}("true"))), Lbl'Stop'Set{}()))), Lbl'Stop'Map{}())"#,
    // Comments and layout in the original, which the text written does not keep.
    "f{ /* c */ }( // line\n X:S ,\tY:S )",
];

/// Every text read by kore.k and written back gives the pattern the KORE parser reads from the
/// text itself; the comparison is equality of k-rust-kore's AST, which implies equality of any
/// canonical form of it. Both the term the binding hands on and the annotated term in memory
/// are written.
#[test]
fn each_kore_pattern_round_trips_through_kore_k() {
    for text in ROUND_TRIPS {
        let expected = parse_pattern(text).unwrap_or_else(|error| panic!("{text:?}: {error}"));
        for term in [
            read(text, "KorePattern"),
            read_annotated(text, "KorePattern"),
        ] {
            let written = kore_of(&term).unwrap_or_else(|error| panic!("{text:?}: {error}"));
            assert_eq!(written, expected, "{text:?}");
        }
    }
}

/// A `KoreSort` term is not a `KorePattern`, and is refused at that sort because of its sort.
/// The contrast is the same term written at its own sort.
#[test]
fn a_term_that_is_not_a_kore_pattern_is_refused_by_its_sort() {
    let term = read("SortList{SortInt{}}", "KoreSort");
    assert_eq!(
        kore_of(&term),
        Err(UnparseError::SortMismatch {
            term: "label kore'Sort'App".into(),
            found: sort("KoreSort"),
            expected: sort("KorePattern"),
        })
    );
    let kore = &*KORE;
    assert_eq!(
        program_text(
            kore.grammar.resolved(),
            &kore.parser,
            &term,
            &sort("KoreSort")
        ),
        Ok("SortList { SortInt { } }".to_owned())
    );
}

/// A function of kore.k's main module (`side`) has no production in the syntax module, so an
/// application of it is refused; its argument alone is written.
#[test]
fn a_main_module_function_is_refused_by_its_label() {
    let argument = read("X:S", "KorePattern");
    let applied = Term::apply("side", vec![argument.clone()]);
    assert_eq!(
        kore_of(&applied),
        Err(UnparseError::NoProduction {
            label: "side".into()
        })
    );
    assert!(kore_of(&argument).is_ok());
}

/// A K variable is not text of the grammar; the contrast is the KORE element variable it stands
/// for, which is.
#[test]
fn a_k_variable_is_refused_as_not_grammar_text() {
    assert_eq!(
        kore_of(&Term::variable("P")),
        Err(UnparseError::NotGrammarText { kind: "variable" })
    );
    assert!(kore_of(&read("P:S", "KorePattern")).is_ok());
}

/// A token whose text is not one lexeme of its sort is written as is and refused by the
/// read-back, which the grammar decides; the contrast is the same application with a token text
/// that is one `KoreId`.
#[test]
fn a_token_text_the_grammar_does_not_read_is_refused_by_the_read_back() {
    let with_symbol = |symbol: &str| {
        let Term::Apply { label, arguments } = &read("f{}()", "KorePattern") else {
            panic!("an application")
        };
        let (label, mut arguments) = (label.clone(), arguments.clone());
        arguments[0] = Term::Token {
            token: symbol.into(),
            sort: sort("KoreId"),
        };
        Term::Apply { label, arguments }
    };
    assert!(matches!(
        kore_of(&with_symbol("f g")),
        Err(UnparseError::ReadBackRefused { text, .. }) if text == "f g { } ( )"
    ));
    assert_eq!(
        kore_of(&with_symbol("fg")),
        Ok(parse_pattern("fg{}()").unwrap())
    );
}

/// A grammar whose string token admits any character but `"`, so a raw U+00E9 is one of its
/// lexemes: kore.k's `KoreString` admits only KORE's characters and refuses such a text at the
/// read-back, before KORE reads it.
const LAX_STRING: &str = r#"
module LAX-STRING-SYNTAX
  syntax Pat ::= Str
  syntax Str ::= r"[\\\"][^\\\"]*[\\\"]" [token]
endmodule

module LAX-STRING
  imports LAX-STRING-SYNTAX
endmodule
"#;

/// The text written is read as KORE text, so the string literal grammar holds of it
/// (`kore-syntax.md`:17-29): a literal that writes U+00E9 as itself, which the grammar reads
/// back, is no KORE text, refused naming the entry, the literal's node and the character. The
/// contrast is the code point written as an escape, which is the KORE string it spells.
#[test]
fn a_text_whose_literal_writes_a_raw_non_ascii_character_is_not_kore() {
    let mut resolver =
        |_: &str, required: &str| embedded(required).ok_or_else(|| format!("require {required}"));
    let loaded = load_with_options(
        ResolvedSource::new("lax-string.k".to_owned(), LAX_STRING.to_owned()),
        "LAX-STRING",
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            ..CompilationBackend::Rust.load_options()
        },
    )
    .unwrap();
    let mut frontend = loaded.into_definition();
    retain_runtime_frontend_sentences(&mut frontend);
    let grammar = ProgramGrammar::new(&frontend).unwrap();
    let parser = ProgramParser::from_resolved(grammar.resolved(), "LAX-STRING-SYNTAX").unwrap();
    let kore_of = |text: &str| {
        let parsed = parser
            .parse(&sort("Pat"), text)
            .unwrap_or_else(|error| panic!("the grammar reads {text:?}: {error}"));
        let term = parser.present(parsed).term().clone();
        kore_pattern_of(grammar.resolved(), &parser, &term, &sort("Pat"))
    };

    let raw = format!("\"caf{}\"", '\u{e9}');
    match kore_of(&raw) {
        Err(UnparseError::NotKore { text, error }) => {
            assert_eq!(text, raw);
            for part in [
                "invalid KORE (kk:t492-raw-non-ascii-literal): pattern node 1:",
                "U+00E9",
                "kore-syntax.md:17-29",
                "kore-syntax.md:323",
            ] {
                assert!(error.contains(part), "{error:?} does not contain {part:?}");
            }
        }
        other => panic!("a raw U+00E9 is no KORE text: {other:?}"),
    }
    let escaped = r#""caf\xe9""#;
    assert_eq!(kore_of(escaped), Ok(parse_pattern(escaped).unwrap()));
}
