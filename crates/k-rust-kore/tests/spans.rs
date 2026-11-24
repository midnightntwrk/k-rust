//! Where each sentence of a parsed definition is written: the parser's token positions, as byte
//! ranges and as lines.

use k_rust_kore::kore::parser::{
    LineSpan, parse_definition, parse_definition_with_spans, parse_sentence,
};
use k_rust_kore::kore::query::{Filter, sentences, sentences_node};

const FIXTURES: [&str; 4] = [
    include_str!("fixtures/query-cells.kore"),
    include_str!("fixtures/cell-collection-map.kore"),
    include_str!("fixtures/cell-collection-set.kore"),
    include_str!("fixtures/sentence-spans.kore"),
];

/// The text at each sentence's byte range is that sentence and nothing more: it parses alone to
/// the sentence the definition holds.
#[test]
fn each_span_is_exactly_its_sentence() {
    for text in FIXTURES {
        let (definition, spans) = parse_definition_with_spans(text).unwrap();
        assert_eq!(definition, parse_definition(text).unwrap());
        assert_eq!(spans.modules.len(), definition.modules.len());
        for (position, module) in definition.modules.iter().enumerate() {
            assert_eq!(spans.modules[position].len(), module.sentences.len());
            for (index, sentence) in module.sentences.iter().enumerate() {
                let range = spans.get(position, index).unwrap();
                assert_eq!(&parse_sentence(&text[range]).unwrap(), sentence);
            }
        }
    }
}

fn lines(text: &str) -> Vec<Vec<(usize, usize)>> {
    let (_, spans) = parse_definition_with_spans(text).unwrap();
    spans
        .lines(text)
        .modules
        .into_iter()
        .map(|module| {
            module
                .into_iter()
                .map(
                    |LineSpan {
                         start_line,
                         end_line,
                     }| (start_line, end_line),
                )
                .collect()
        })
        .collect()
}

/// Lines count from 1; a comment before a sentence is not part of it, two sentences may share a
/// line, a string's `\n` escape ends no line, and CRLF numbers lines as LF does.
#[test]
fn spans_as_lines() {
    let text = FIXTURES[3];
    let expected = vec![vec![(3, 3), (3, 3), (6, 7)], vec![(11, 15)]];
    assert_eq!(lines(text), expected);
    assert_eq!(lines(&text.replace('\n', "\r\n")), expected);
}

/// The JSON of a filtered answer carries each sentence's lines, found by the module's position,
/// so a module name written twice does not confuse them; without lines it carries none.
#[test]
fn the_sentences_json_carries_lines() {
    let text = FIXTURES[3];
    let (definition, spans) = parse_definition_with_spans(text).unwrap();
    let lines = spans.lines(text);
    let answer = sentences(
        &definition,
        Filter {
            module: Some("FIRST"),
            label: Some("two\nlines"),
            ..Filter::default()
        },
    );
    let json = k_rust_kore::json_tree::to_string(&sentences_node(&answer, Some(&lines)), false);
    let value: serde_json::Value = serde_json::from_str(&json).unwrap();
    assert_eq!(value.as_array().unwrap().len(), 1);
    assert_eq!(
        value[0]["span"],
        serde_json::json!({"startLine": 11, "endLine": 15})
    );
    let json = k_rust_kore::json_tree::to_string(&sentences_node(&answer, None), false);
    let value: serde_json::Value = serde_json::from_str(&json).unwrap();
    assert!(value[0].get("span").is_none());
}
