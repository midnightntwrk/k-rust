//! Replacing one attribute list in a definition's own text (`kore::splice`): the bytes outside the
//! list are the text's, and the result reads back with the new list there and every other list
//! as it was.

use std::ops::Range;

use k_rust_kore::kore::ast::{Attributes, Definition};
use k_rust_kore::kore::parser::{
    parse_definition, parse_definition_with_attribute_spans, parse_pattern, parse_sentence,
};
use k_rust_kore::kore::query::{SentenceKind, sentence_attributes, sentence_attributes_mut};
use k_rust_kore::kore::splice::{
    AttributeEdit, AttributeTarget, SentenceSelector, SpliceError, replace_attributes,
    replace_attributes_many,
};

/// Comments inside and between lists, a `]` in a string literal and in a comment, tabs, blank
/// lines, CRLF line ends and lists over several lines.
const TEXT: &str = "// head ] comment\n[ topCellInitializer{}(init{}()) ,\n  src{}(\"a]b\") ]\n\n\
module   FIRST\r\n\
\tsort SortA{}   [ hook{}(\"A.A\") /* ] */ ]\r\n\
  symbol f{}(SortA{}) : SortA{}\n    [\n      function{}(),\n      // ] in a line comment\n      org'Stop'kframework'Stop'attributes'Stop'Location{}(\"Location(1,2,3,4)\")\n    ]\n\
endmodule [ first{}() ]\n\
/* between */ module SECOND\n\
  import FIRST [src{}(\"x\")]\n\
  hooked-sort SortB{} []\n\
  axiom{R} \\top{R}() [label{}(\"one\"), org'Stop'kframework'Stop'attributes'Stop'Source{}(\"Source(/a/b.k)\")]\n\
  alias al{}() : SortA{} where al{}() := f{}(X:SortA{}) [  ]\n\
  axiom{R} \\bottom{R}() [label{}(\"two\")]   // trailing\n\
endmodule\n  [second{}(), org'Stop'kframework'Stop'attributes'Stop'Source{}(\"Source(s.k)\")]\n// tail\n";

fn attributes(texts: &[&str]) -> Attributes {
    Attributes(
        texts
            .iter()
            .map(|text| parse_pattern(text).unwrap())
            .collect(),
    )
}

fn new_attributes() -> Attributes {
    attributes(&[
        "org'Stop'kframework'Stop'attributes'Stop'Location{}(\"Location(7001,1,7001,2)\")",
        "org'Stop'kframework'Stop'attributes'Stop'Source{}(\"Source(/flip/user/flip.k)\")",
        "label{}(\"new\")",
    ])
}

/// `result` is `text` with the bytes `range` replaced by the compact print of `attributes`: the
/// prefix and the suffix are compared byte for byte.
fn assert_only_range_replaced(
    text: &str,
    result: &str,
    range: Range<usize>,
    attributes: &Attributes,
) {
    let printed = attributes.to_string();
    let end = range.start + printed.len();
    assert_eq!(result.len(), text.len() - range.len() + printed.len());
    assert_eq!(
        result.as_bytes()[..range.start],
        text.as_bytes()[..range.start]
    );
    assert_eq!(&result[range.start..end], printed);
    assert_eq!(result.as_bytes()[end..], text.as_bytes()[range.end..]);
}

/// The attribute lists of a definition, in text order: the definition's, then each module's
/// sentences' and its own.
fn lists(definition: &Definition) -> Vec<&Attributes> {
    let mut all = vec![&definition.attributes];
    for module in &definition.modules {
        all.extend(module.sentences.iter().map(sentence_attributes));
        all.push(&module.attributes);
    }
    all
}

#[test]
fn each_attribute_span_is_exactly_its_list() {
    let (definition, spans) = parse_definition_with_attribute_spans(TEXT).unwrap();
    assert_eq!(definition, parse_definition(TEXT).unwrap());
    // A list read after an import of a module is that list alone: the span holds no other token.
    // And it starts at its `[` and ends at its `]`, so no whitespace or comment around it.
    let read = |range: &Range<usize>| {
        let list = &TEXT[range.clone()];
        assert!(list.starts_with('[') && list.ends_with(']'), "{list:?}");
        let sentence = parse_sentence(&format!("import M {list}")).unwrap();
        sentence_attributes(&sentence).clone()
    };
    assert_eq!(read(&spans.definition), definition.attributes);
    assert_eq!(spans.modules.len(), definition.modules.len());
    for (module, module_spans) in definition.modules.iter().zip(&spans.modules) {
        assert_eq!(read(&module_spans.module), module.attributes);
        assert_eq!(module_spans.sentences.len(), module.sentences.len());
        for (sentence, range) in module.sentences.iter().zip(&module_spans.sentences) {
            assert_eq!(&read(range), sentence_attributes(sentence));
        }
    }
}

/// Independent of the parser's spans: the list as written in `TEXT`, a `]` in a comment inside
/// it, is the only bytes that change.
#[test]
fn the_written_list_is_the_replaced_bytes() {
    let written = "[ hook{}(\"A.A\") /* ] */ ]";
    let start = TEXT.find(written).unwrap();
    assert_eq!(TEXT.matches(written).count(), 1);
    let result = replace_attributes(
        TEXT,
        AttributeTarget::Sentence {
            module: "FIRST",
            sentence: SentenceSelector::Index(0),
        },
        &Attributes::default(),
    )
    .unwrap();
    let expected = [&TEXT[..start], "[]", &TEXT[start + written.len()..]].concat();
    assert_eq!(result, expected);
}

#[test]
fn a_sentence_list_is_replaced_and_nothing_else() {
    let (definition, spans) = parse_definition_with_attribute_spans(TEXT).unwrap();
    let new = new_attributes();
    // FIRST's symbol, a list over several lines with a comment inside it.
    let by_index = replace_attributes(
        TEXT,
        AttributeTarget::Sentence {
            module: "FIRST",
            sentence: SentenceSelector::Index(1),
        },
        &new,
    )
    .unwrap();
    assert_only_range_replaced(TEXT, &by_index, spans.modules[0].sentences[1].clone(), &new);
    let mut expected = definition.clone();
    *sentence_attributes_mut(&mut expected.modules[0].sentences[1]) = new.clone();
    let reread = parse_definition(&by_index).unwrap();
    assert_eq!(reread, expected);
    // Every other list is the text's.
    let before = lists(&definition);
    let after = lists(&reread);
    assert_eq!(before.len(), after.len());
    for (position, (old, now)) in before.iter().zip(&after).enumerate() {
        if position == 2 {
            assert_eq!(*now, &new);
        } else {
            assert_eq!(old, now, "list {position}");
        }
    }
    // The same sentence named by its kind and symbol, and by its symbol alone.
    for kind in [Some(SentenceKind::Symbol), None] {
        let by_name = replace_attributes(
            TEXT,
            AttributeTarget::Sentence {
                module: "FIRST",
                sentence: SentenceSelector::Named { kind, name: "f" },
            },
            &new,
        )
        .unwrap();
        assert_eq!(by_name, by_index);
    }
}

#[test]
fn a_module_list_is_replaced_and_nothing_else() {
    let (definition, spans) = parse_definition_with_attribute_spans(TEXT).unwrap();
    let new = new_attributes();
    let result = replace_attributes(TEXT, AttributeTarget::Module("SECOND"), &new).unwrap();
    assert_only_range_replaced(TEXT, &result, spans.modules[1].module.clone(), &new);
    let mut expected = definition.clone();
    expected.modules[1].attributes = new.clone();
    assert_eq!(parse_definition(&result).unwrap(), expected);
    // FIRST's list, written between its `endmodule` and SECOND's leading comment.
    let empty = Attributes::default();
    let result = replace_attributes(TEXT, AttributeTarget::Module("FIRST"), &empty).unwrap();
    assert_only_range_replaced(TEXT, &result, spans.modules[0].module.clone(), &empty);
    // And the definition's own list, after the head comment.
    let result = replace_attributes(TEXT, AttributeTarget::Definition, &new).unwrap();
    assert_only_range_replaced(TEXT, &result, spans.definition.clone(), &new);
}

#[test]
fn several_lists_are_replaced_in_one_pass() {
    let (definition, spans) = parse_definition_with_attribute_spans(TEXT).unwrap();
    let new = new_attributes();
    let none = Attributes::default();
    let edits = [
        // Out of text order, to show the order of edits does not matter.
        AttributeEdit {
            target: AttributeTarget::Module("SECOND"),
            attributes: none.clone(),
        },
        AttributeEdit {
            target: AttributeTarget::Sentence {
                module: "SECOND",
                sentence: SentenceSelector::Index(2),
            },
            attributes: new.clone(),
        },
        AttributeEdit {
            target: AttributeTarget::Sentence {
                module: "SECOND",
                sentence: SentenceSelector::Named {
                    kind: Some(SentenceKind::Import),
                    name: "FIRST",
                },
            },
            attributes: new.clone(),
        },
    ];
    let result = replace_attributes_many(TEXT, &edits).unwrap();
    let second = &spans.modules[1];
    let mut expected_text = String::new();
    expected_text.push_str(&TEXT[..second.sentences[0].start]);
    expected_text.push_str(&new.to_string());
    expected_text.push_str(&TEXT[second.sentences[0].end..second.sentences[2].start]);
    expected_text.push_str(&new.to_string());
    expected_text.push_str(&TEXT[second.sentences[2].end..second.module.start]);
    expected_text.push_str(&none.to_string());
    expected_text.push_str(&TEXT[second.module.end..]);
    assert_eq!(result, expected_text);
    let mut expected = definition;
    *sentence_attributes_mut(&mut expected.modules[1].sentences[0]) = new.clone();
    *sentence_attributes_mut(&mut expected.modules[1].sentences[2]) = new;
    expected.modules[1].attributes = none;
    assert_eq!(parse_definition(&result).unwrap(), expected);
}

#[test]
fn an_unknown_target_is_refused_by_name() {
    let new = new_attributes();
    let refused = |target| {
        replace_attributes(TEXT, target, &new)
            .unwrap_err()
            .to_string()
    };
    assert_eq!(
        refused(AttributeTarget::Module("NOWHERE")),
        "no module \"NOWHERE\" in the KORE definition"
    );
    assert_eq!(
        refused(AttributeTarget::Sentence {
            module: "NOWHERE",
            sentence: SentenceSelector::Index(0),
        }),
        "no module \"NOWHERE\" in the KORE definition"
    );
    assert_eq!(
        refused(AttributeTarget::Sentence {
            module: "FIRST",
            sentence: SentenceSelector::Index(2),
        }),
        "no sentence 2 of module \"FIRST\" (it has 2 sentences)"
    );
    assert_eq!(
        refused(AttributeTarget::Sentence {
            module: "SECOND",
            sentence: SentenceSelector::Named {
                kind: Some(SentenceKind::Symbol),
                name: "f",
            },
        }),
        "no symbol \"f\" of module \"SECOND\""
    );
    // The sort is declared, but not as a symbol.
    assert_eq!(
        refused(AttributeTarget::Sentence {
            module: "FIRST",
            sentence: SentenceSelector::Named {
                kind: Some(SentenceKind::Symbol),
                name: "SortA",
            },
        }),
        "no symbol \"SortA\" of module \"FIRST\""
    );
}

#[test]
fn ambiguous_and_repeated_targets_are_refused() {
    let new = new_attributes();
    let twice = "[] module M sort S{} [] symbol S{}() : S{} [] endmodule []";
    let error = replace_attributes(
        twice,
        AttributeTarget::Sentence {
            module: "M",
            sentence: SentenceSelector::Named {
                kind: None,
                name: "S",
            },
        },
        &new,
    )
    .unwrap_err();
    assert_eq!(
        error,
        SpliceError::AmbiguousSentence {
            target: "sentence named \"S\" of module \"M\"".to_owned(),
            indices: vec![0, 1],
        }
    );
    let module = AttributeEdit {
        target: AttributeTarget::Module("M"),
        attributes: new.clone(),
    };
    let error = replace_attributes_many(twice, &[module.clone(), module]).unwrap_err();
    assert_eq!(
        error.to_string(),
        "the attributes of the module \"M\" are replaced twice"
    );
    let duplicated = "[] module M endmodule [] module M endmodule []";
    let error = replace_attributes(duplicated, AttributeTarget::Module("M"), &new).unwrap_err();
    assert_eq!(
        error.to_string(),
        "module \"M\" is declared 2 times in the KORE definition"
    );
    assert!(matches!(
        replace_attributes("module", AttributeTarget::Module("M"), &new),
        Err(SpliceError::Parse(_))
    ));
}
