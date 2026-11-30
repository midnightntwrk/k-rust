#![cfg(feature = "z3-inference")]
//! The KORE of an answer of the native kore.k (`krs/semantics/kore/native/kore.k`, `syntax
//! Answer`) in canonical form (`k_rust::canonical_term`), the bytes a run's answer cell is
//! compared by, is the content of `<answer>` as an answer's text is read: as kink's
//! `EndMatcher::read_cell` reads it, the pattern `<answer> TEXT` and `</answer>` on a line of its
//! own, compiled by `kompile::compile_search_pattern` in the definition's main module (the
//! compiler `krun --pattern` and the binding's `patternKore` use). The cell holds a computation,
//! so its content is the answer injected into `KItem` and followed by `.K`; the answer is the
//! injection's argument, and it is that term, Answer-sorted, that the canonical form gives.
//!
//! The answer's text is a real one, control c1's (`native/controls/c1-t409-alone/kore-k.toml`,
//! `[expect] ends`, the content of `answer`), read as textual KAST for the canonical side; the
//! pattern side reads the same text in the fixture `canonical-answer/answer-cell.pattern`, which
//! holds the pattern `read_cell` composes, so no K text is composed here. c1 is read from a frozen
//! copy, `canonical-answer/c1-t409-alone` (copied at 30eeea335b), so that a krs decision moving
//! c1's end does not move this test of the canonical form; `kore.k` and `kore-syntax.k`, the
//! native semantics the claim is about, are read live.

use std::path::{Path, PathBuf};

use k_rust::builtin::embedded;
use k_rust::canonical_term::TermCanonicalizer;
use k_rust::kast::{identifier::encode_label, parser::parse_term};
use k_rust::kompile::{
    CompilationBackend, CompileOptions, ProgramGrammar, compile_loaded_definition,
    compile_search_pattern, inline_pattern_attributes,
};
use k_rust::kore::ast::Pattern;
use k_rust::kore::parser::parse_definition;
use k_rust::outer::{LoadOptions, ResolvedSource, load_with_options};

const MAIN_MODULE: &str = "KORE-NATIVE";
const ANSWER_CELL: &str = include_str!("fixtures/canonical-answer/answer-cell.pattern");

#[path = "support/kore_root.rs"]
mod kore_root;

fn native() -> PathBuf {
    kore_root::kore_root().join("native")
}

/// Control c1's expected answer cell, the text of its only end's `answer`, from the frozen copy.
fn c1_answer_text() -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/canonical-answer/c1-t409-alone/kore-k.toml");
    let document: toml::Table = std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("{}: {error}", path.display()))
        .parse()
        .unwrap();
    let ends = document["expect"]["ends"].as_array().unwrap();
    assert_eq!(ends.len(), 1, "c1 states one end");
    ends[0]["cells"]["answer"].as_str().unwrap().to_owned()
}

/// The one application of `symbol` in `pattern`, pre-order.
fn applications<'p>(pattern: &'p Pattern, symbol: &str, found: &mut Vec<&'p Pattern>) {
    if let Pattern::Application { symbol: head, .. } = pattern
        && head.name == symbol
    {
        found.push(pattern);
    }
    match pattern {
        Pattern::Application { arguments, .. }
        | Pattern::And { arguments, .. }
        | Pattern::Or { arguments, .. } => {
            for argument in arguments {
                applications(argument, symbol, found);
            }
        }
        Pattern::Not { argument, .. } | Pattern::Ceil { argument, .. } => {
            applications(argument, symbol, found);
        }
        Pattern::Equals { left, right, .. } | Pattern::In { left, right, .. } => {
            applications(left, symbol, found);
            applications(right, symbol, found);
        }
        Pattern::Exists { body, .. } => applications(body, symbol, found),
        _ => {}
    }
}

/// The arguments of `pattern`, an application of `symbol`.
fn arguments_of<'p>(pattern: &'p Pattern, symbol: &str) -> &'p [Pattern] {
    match pattern {
        Pattern::Application {
            symbol: head,
            arguments,
        } if head.name == symbol => arguments,
        other => panic!("expected an application of {symbol}, found {other:?}"),
    }
}

#[test]
fn canonical_answer_is_the_content_of_the_answer_cell_as_read_cell_lowers_it() {
    let kore_k = native().join("kore.k");
    let source = std::fs::read_to_string(&kore_k).unwrap();
    let prelude = embedded("prelude.md").expect("embedded prelude should exist");
    let syntax = native().join("kore-syntax.k");
    let mut resolver = |_: &str, required: &str| {
        if required == "kore-syntax.k" {
            let text = std::fs::read_to_string(&syntax).map_err(|error| error.to_string())?;
            return Ok(ResolvedSource::new(syntax.display().to_string(), text));
        }
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = load_with_options(
        ResolvedSource::new(kore_k.display().to_string(), source),
        MAIN_MODULE,
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![prelude],
            excluded_module_attributes: vec![
                CompilationBackend::Rust.excluded_module_attribute().into(),
            ],
            ..LoadOptions::default()
        },
    )
    .expect("native kore.k should load");
    let grammar = ProgramGrammar::new(loaded.definition()).expect("native kore.k's grammar");
    let artifacts = compile_loaded_definition(&loaded, CompileOptions::default())
        .expect("native kore.k should compile");
    let execution =
        k_rust::definition::ResolvedDefinition::resolve(&artifacts.execution_definition)
            .expect("the execution definition resolves");

    // The canonical side: the answer's text read as KAST, in canonical form.
    let answer = parse_term(&c1_answer_text()).expect("c1's answer reads as textual KAST");
    let definition_kore = parse_definition(&artifacts.definition_kore).unwrap();
    let (canonical, _) = TermCanonicalizer::of(&definition_kore)
        .canonical(grammar.resolved(), MAIN_MODULE, &answer)
        .expect("c1's answer has a canonical form");

    // The read_cell side: the pattern `<answer> TEXT` / `</answer>` compiled in the main module.
    let contents = ANSWER_CELL.trim();
    let compiled = compile_search_pattern(
        grammar.resolved(),
        &execution,
        MAIN_MODULE,
        contents,
        inline_pattern_attributes("<pattern>", contents),
    )
    .expect("the answer cell's pattern compiles");
    let mut cells = Vec::new();
    applications(&compiled.pattern, &encode_label("<answer>"), &mut cells);
    let [cell] = cells[..] else {
        panic!("the pattern states <answer> once, found {}", cells.len());
    };
    let [content] = arguments_of(cell, &encode_label("<answer>")) else {
        panic!("<answer> has one argument");
    };
    let [item, rest] = arguments_of(content, "kseq") else {
        panic!("the content is one item and the rest of the computation");
    };
    assert!(
        arguments_of(rest, "dotk").is_empty(),
        "the item is the computation's only one"
    );
    let [injected] = arguments_of(item, "inj") else {
        panic!("the item is one injection into KItem");
    };
    let Pattern::Application { symbol, .. } = item else {
        unreachable!()
    };
    let sort = |name: &str| k_rust::kore::ast::Sort::Application {
        name: name.to_owned(),
        arguments: Vec::new(),
    };
    assert_eq!(
        symbol.sort_parameters,
        [sort("SortAnswer"), sort("SortKItem")]
    );

    assert_eq!(&canonical, injected);
    // Contrast: the cell's whole content, the computation around the answer, is not the
    // Answer-sorted term the canonical form gives.
    assert_ne!(&canonical, content);
    assert_ne!(&canonical, item);
}
