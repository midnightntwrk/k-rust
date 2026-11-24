//! A bare sequence of sentences, as a `kore.txt` excerpt writes them, read with where each
//! sentence and each comment is written (`parse_sentences_with_spans`).

use std::path::{Path, PathBuf};

use k_rust_kore::kore::parser::{parse_sentence, parse_sentences_with_spans};

fn excerpts() -> Vec<PathBuf> {
    fn walk(directory: &Path, found: &mut Vec<PathBuf>) {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                walk(&path, found);
            } else if path.file_name().is_some_and(|name| name == "kore.txt") {
                found.push(path);
            }
        }
    }
    let mut found = Vec::new();
    walk(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../krs/semantics/kore"),
        &mut found,
    );
    found.sort();
    found
}

/// The one committed `kore.txt` that is not a sequence of sentences: it quotes lines of one
/// axiom (`//@ definition.kore:2642-2646`), its pattern's tail without the axiom's head, and is
/// refused.
const PART_OF_A_SENTENCE: &str = "texts/t398-hooked-algebraic-attribute/kore.txt";

/// Every other committed `kore.txt` reads as a sequence of sentences. The text at each sentence's
/// range is that sentence alone, and the text at each comment's range is one comment.
#[test]
fn every_committed_excerpt_reads_as_a_sentence_sequence() {
    let excerpts = excerpts();
    assert!(excerpts.len() > 100, "{}", excerpts.len());
    for path in excerpts {
        let text = std::fs::read_to_string(&path).unwrap();
        if path.ends_with(PART_OF_A_SENTENCE) {
            assert!(
                parse_sentences_with_spans(&text).is_err(),
                "{}",
                path.display()
            );
            continue;
        }
        let read = parse_sentences_with_spans(&text)
            .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        assert!(!read.sentences.is_empty(), "{}", path.display());
        assert_eq!(read.spans.len(), read.sentences.len());
        for (sentence, range) in read.sentences.iter().zip(&read.spans) {
            assert_eq!(&parse_sentence(&text[range.clone()]).unwrap(), sentence);
        }
        for range in &read.comments {
            let comment = &text[range.clone()];
            assert!(
                (comment.starts_with("//") && !comment.contains('\n'))
                    || (comment.starts_with("/*") && comment.ends_with("*/")),
                "{}: {comment:?}",
                path.display()
            );
        }
    }
}

/// Each comment's lines, and each sentence's, are those of the text it was read from; a comment
/// after a sentence on its line is on that line.
#[test]
fn comments_and_sentences_are_located_by_line() {
    let text = include_str!("fixtures/sentence-sequence.kore");
    let read = parse_sentences_with_spans(text).unwrap();
    let comments: Vec<(&str, usize, usize)> = read
        .comments
        .iter()
        .zip(read.comment_lines(text))
        .map(|(range, lines)| (&text[range.clone()], lines.start_line, lines.end_line))
        .collect();
    assert_eq!(
        comments,
        [
            ("//@ 7", 1, 1),
            ("// subsort", 4, 4),
            ("/* two\n   lines */", 5, 6),
            ("//@ 9", 7, 7),
        ]
    );
    let sentences: Vec<(usize, usize)> = read
        .sentence_lines(text)
        .iter()
        .map(|lines| (lines.start_line, lines.end_line))
        .collect();
    assert_eq!(sentences, [(2, 2), (3, 4), (8, 9)]);
}
