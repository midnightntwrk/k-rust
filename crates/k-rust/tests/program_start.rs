//! The start of a run of a kompiled KORE text at a `pgm.kore` (`kompile::program_start`): the
//! constructor pattern the initializers' equations give at the map binding `$PGM` to the
//! program, with the projections those equations leave applied reduced by their own equations
//! (kk:t439-kompiled-start [ruling.kore] (2)-(5)). The definition is c131's text as K 7.1.337's
//! kompile writes it for the haskell backend; its configuration is
//! `<t> <k> $PGM:S </k> <xs> .. </xs> </t>`.

use k_rust::{
    kompile::{ContentReading, ProgramStartError, program_start},
    kore::{
        ast::{Definition, Pattern},
        parser::{parse_definition, parse_pattern},
    },
};

const CASE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../krs/semantics/kore/cases/c131-set-overlap-library-and-cell"
);

fn definition() -> Definition {
    let text = std::fs::read_to_string(format!("{CASE}/definition.kompile-7.1.337-haskell.kore"))
        .expect("the case's kompiled text is committed");
    parse_definition(&text).expect("the kompiled text parses")
}

fn program() -> String {
    std::fs::read_to_string(format!("{CASE}/pgm.kore")).expect("the case's pgm.kore is committed")
}

fn pattern(text: &str) -> Pattern {
    parse_pattern(text).expect("the pattern parses")
}

/// The arguments of `pattern`, an application of `symbol`.
fn arguments<'p>(pattern: &'p Pattern, symbol: &str) -> &'p [Pattern] {
    match pattern {
        Pattern::Application {
            symbol: head,
            arguments,
        } if head.name == symbol => arguments,
        other => panic!("expected an application of {symbol}, found {other:?}"),
    }
}

/// The content of `<generatedCounter>` that the text's own equation of `initGeneratedCounterCell`
/// states: the argument of the cell its right side applies.
fn stated_counter(definition: &Definition) -> Pattern {
    let mut stated = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            k_rust::kore::ast::Sentence::Axiom { pattern, .. } => Some(&**pattern),
            _ => None,
        })
        .filter_map(|axiom| {
            let Pattern::Implies { right, .. } = axiom else {
                return None;
            };
            let Pattern::Equals { left, right, .. } = &**right else {
                return None;
            };
            let Pattern::Application { symbol, .. } = &**left else {
                return None;
            };
            (symbol.name == "LblinitGeneratedCounterCell").then_some(&**right)
        });
    let right = stated
        .next()
        .expect("the text states the counter's initializer");
    assert!(stated.next().is_none(), "one equation states it");
    let cell = match right {
        Pattern::And { arguments, .. } => &arguments[0],
        other => other,
    };
    let [content] = arguments(cell, "Lbl'-LT-'generatedCounter'-GT-'") else {
        panic!("the counter cell has one argument");
    };
    content.clone()
}

/// c131's start at its `pgm.kore`: `<generatedTop>(<t>(<k>(kseq(inj{S,KItem}(P), dotk)), <xs>),
/// <generatedCounter>(C))`, `C` the content `initGeneratedCounterCell`'s equation states, and the
/// one reading taken, kk:t439-kompiled-start's `initializer-value` at the counter, named as the
/// registry names it.
#[test]
fn the_start_holds_the_program_in_k_and_the_stated_counter() {
    let definition = definition();
    let start = program_start(&definition, "CASE", &program()).expect("the start is built");
    let top = arguments(&start.pattern, "Lbl'-LT-'generatedTop'-GT-'");
    let [t, counter] = top else {
        panic!("the top cell holds <t> and the counter: {top:?}");
    };
    let [k, _xs] = arguments(t, "Lbl'-LT-'t'-GT-'") else {
        panic!("<t> holds <k> and <xs>");
    };
    assert_eq!(
        arguments(k, "Lbl'-LT-'k'-GT-'"),
        [pattern(&format!(
            "kseq{{}}(inj{{SortS{{}}, SortKItem{{}}}}({}), dotk{{}}())",
            program().trim()
        ))]
    );
    assert_eq!(
        arguments(counter, "Lbl'-LT-'generatedCounter'-GT-'"),
        [stated_counter(&definition)]
    );
    assert_eq!(
        start.content_readings,
        [ContentReading {
            path: vec![1, 0],
            symbols: vec![
                "Lbl'-LT-'generatedTop'-GT-'".to_owned(),
                "Lbl'-LT-'generatedCounter'-GT-'".to_owned(),
            ],
            parameter: "start-counter",
            reading: "initializer-value",
        }]
    );
}

/// The same text without its `topCellInitializer` attribute names no symbol whose equations
/// give the start: the start is refused for that cause, and the application is not returned in
/// its place. The contrast is `the_start_holds_the_program_in_k_and_the_stated_counter`.
#[test]
fn a_text_naming_no_top_cell_initializer_is_refused() {
    let mut definition = definition();
    let written = definition.attributes.0.len();
    definition.attributes.0.retain(|attribute| {
        !matches!(attribute, Pattern::Application { symbol, .. }
            if symbol.name == "topCellInitializer")
    });
    assert_eq!(definition.attributes.0.len(), written - 1);
    let refused = program_start(&definition, "CASE", &program()).unwrap_err();
    assert_eq!(refused.cause(), "no-top-cell-initializer", "{refused}");
    assert!(matches!(refused, ProgramStartError::Refused(_)));
}

/// A program text that is no pattern is refused as such, before the definition is read.
#[test]
fn a_program_text_that_is_no_pattern_is_refused() {
    let refused = program_start(&definition(), "CASE", "Lblgo{}(").unwrap_err();
    assert_eq!(refused.cause(), "program-text", "{refused}");
}
