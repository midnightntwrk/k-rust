//! kore.k's section headers, read by `k_rust::outer::source_sections`, against the table KRS
//! keeps by hand in `krs/semantics/kore/native/SECTIONS.toml`: the headers of
//! `krs/semantics/kore/native/kore.k` are exactly the names the table lists, each once, in the
//! table's order. A header has a rule of at least [`MIN_RULE_DASHES`] dashes; a shorter-rule
//! comment is a sub-heading inside a section and is not read (KRS's ruling, 2026-12-04), so
//! adding one never fails here. A table edit that reorders, renames, drops or adds a section, or
//! a kore.k edit that does, fails here at the first name that differs. The table's
//! `first_line`s are not compared: every kore.k edit above a section moves its line, and
//! `source_sections` derives it (KRS's ruling).
//!
//! The same comments also cite rules by label. Every label a comment of kore.k cites names a
//! sentence of kore.k that carries it, so a comment never points at a deleted or renamed rule
//! (`every_label_a_kore_k_comment_cites_labels_a_sentence`).

use std::collections::BTreeSet;
use std::path::Path;

use k_rust::outer::{
    MIN_RULE_DASHES, SectionHeader, Sentence, git_blob_id, parse_with_comments, section_headers,
    source_sections,
};

/// The header name of a text whose only comment, on its first line, is `comment`.
fn name_of(comment: &str) -> Option<String> {
    let input = format!("{comment}\nmodule A\nendmodule\n");
    let mut headers = section_headers("header.k", &input).unwrap();
    assert!(headers.len() <= 1);
    headers.pop().map(|header| header.name)
}

/// A rule of `count` dashes.
fn rule(count: usize) -> String {
    "-".repeat(count)
}

#[test]
fn a_header_body_is_space_a_rule_of_dashes_space_and_a_name() {
    let long = rule(MIN_RULE_DASHES);
    assert_eq!(
        name_of(&format!("// {long} answers")).as_deref(),
        Some("answers")
    );
    assert_eq!(
        name_of(&format!("//\t{long}-- 2b. a chain (kk:t691) ----------  ")).as_deref(),
        Some("2b. a chain (kk:t691)")
    );
    // A trailing run of fewer than three dashes is part of the name.
    assert_eq!(
        name_of(&format!("// {long} a-b --")).as_deref(),
        Some("a-b --")
    );
    // Each part the pattern needs, missing in turn.
    assert_eq!(name_of(&format!("//{long} answers")), None);
    assert_eq!(
        name_of(&format!("// {} answers", rule(MIN_RULE_DASHES - 1))),
        None
    );
    assert_eq!(name_of("// ---- a sub-heading"), None);
    assert_eq!(name_of(&format!("// {long}answers")), None);
    assert_eq!(name_of(&format!("// {long}")), None);
    assert_eq!(name_of(&format!("// {long} ----")), None);
}

/// Only a `//` comment of the outer reading that begins its line heads a section: not a `//`
/// inside a terminal's string, a comment after code, a block comment, or a comment between a
/// rule's words (the bubble's to read).
#[test]
fn only_a_line_comment_that_begins_its_line_heads_a_section() {
    let r = rule(MIN_RULE_DASHES);
    let input = format!(
        "// {r} before\nmodule A\n  syntax Foo ::= \"// {r} quoted\" // {r} trailing\n  /* {r} block */\n\t// {r} first one\n  rule foo\n  // {r} inside\n  => bar\nendmodule\n"
    );
    let headers = section_headers("sections.k", &input).unwrap();
    assert_eq!(
        headers,
        [
            SectionHeader {
                name: "before".into(),
                first_line: 1,
                rule_dashes: MIN_RULE_DASHES,
            },
            SectionHeader {
                name: "first one".into(),
                first_line: 5,
                rule_dashes: MIN_RULE_DASHES,
            },
        ]
    );
}

#[test]
fn the_blob_id_is_gits() {
    // `git hash-object` of an empty file and of "hello\n".
    assert_eq!(git_blob_id(b""), "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
    assert_eq!(
        git_blob_id(b"hello\n"),
        "ce013625030ba8dba906f756967f9e9ca394464a"
    );
}

#[derive(serde::Deserialize)]
struct Table {
    section: Vec<Row>,
}

#[derive(serde::Deserialize)]
struct Row {
    name: String,
}

#[test]
fn kore_k_has_exactly_the_sections_its_table_lists_in_order() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../krs/semantics/kore/native");
    let table: Table =
        toml::from_str(&std::fs::read_to_string(root.join("SECTIONS.toml")).unwrap()).unwrap();
    let read = source_sections(&root.join("kore.k")).unwrap();
    let listed: Vec<&str> = table.section.iter().map(|row| row.name.as_str()).collect();
    for (index, name) in listed.iter().enumerate() {
        assert!(
            !listed[..index].contains(name),
            "SECTIONS.toml lists `{name}` twice"
        );
    }
    let found: Vec<&SectionHeader> = read.sections.iter().collect();
    let first_mismatch = (0..listed.len().max(found.len()))
        .find(|&index| listed.get(index).copied() != found.get(index).map(|h| h.name.as_str()));
    if let Some(index) = first_mismatch {
        let absent: Vec<&str> = listed
            .iter()
            .copied()
            .filter(|name| !found.iter().any(|header| header.name == *name))
            .collect();
        panic!(
            "kore.k (blob {}) and SECTIONS.toml first differ at section {}: the table lists {}, \
             kore.k's header there is {}; table names kore.k has no header for: {absent:?}",
            read.blob,
            index + 1,
            listed
                .get(index)
                .map_or("nothing more".to_owned(), |name| format!("`{name}`")),
            found
                .get(index)
                .map_or("none (no more headers)".to_owned(), |header| format!(
                    "`{}` at line {}",
                    header.name, header.first_line
                )),
        );
    }
}

/// The labels the text of one comment cites: each `[x]` whose `x` is label-shaped (a lowercase ASCII
/// letter, then lowercase ASCII letters, digits and `-`, with a `-` inside, as kore.k writes its
/// rule labels). A `[[x]]` (a TOML table such as `[[end]]`) and a bracket holding any other
/// character or shape (`[ruling.kore]`, a `[default]` of one word, `Sy [ D ]`, a class `[0-9]`)
/// cite nothing. Only the comment's prose is read, a string,
/// never K.
fn cited_labels(text: &str) -> Vec<&str> {
    let bytes = text.as_bytes();
    let mut cited = Vec::new();
    let mut from = 0;
    while let Some(found) = text[from..].find('[') {
        let open = from + found;
        from = open + 1;
        if open > 0 && bytes[open - 1] == b'[' {
            continue;
        }
        let Some(length) = text[open + 1..].find(']') else {
            break;
        };
        let close = open + 1 + length;
        if bytes.get(close + 1) == Some(&b']') {
            continue;
        }
        let inner = &text[open + 1..close];
        if label_shaped(inner) {
            cited.push(inner);
        }
    }
    cited
}

fn label_shaped(word: &str) -> bool {
    word.contains('-')
        && word.starts_with(|first: char| first.is_ascii_lowercase())
        && !word.ends_with('-')
        && word
            .bytes()
            .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'-')
}

/// The labels the sentences of the K text `input` carry (`rule [label]: ..`, as the outer parser
/// reads a bubble's label), and each label its comments cite, with the comment's first line.
/// A comment inside a bubble is the bubble's to read, so its citations are not seen here.
fn labels_and_citations(source: &str, input: &str) -> (BTreeSet<String>, Vec<(u32, String)>) {
    let (file, comments) = parse_with_comments(source, input).unwrap();
    let labels = file
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::Bubble(bubble) => bubble.label.clone(),
            _ => None,
        })
        .collect();
    let citations = comments
        .iter()
        .flat_map(|comment| {
            let text = &input[comment.span.start.offset..comment.span.end.offset];
            cited_labels(text)
                .into_iter()
                .map(|label| (comment.span.start.line, label.to_owned()))
        })
        .collect();
    (labels, citations)
}

#[test]
fn a_comment_cites_a_label_by_a_bracketed_label_shaped_word() {
    let input = "module A\n  // rule [a-b] holds; [ruling.kore], [default], [[end]], [x-y]], [0-9] and [ c-d ] cite nothing\n  rule [a-b]: foo => bar\n  rule baz\n  // in the bubble: [e-f]\n  => qux\n  // [c-d] is cited, /* [g-h] */ too\n  /* [i-j] */\nendmodule\n";
    let (labels, citations) = labels_and_citations("cite.k", input);
    assert_eq!(labels, BTreeSet::from(["a-b".to_owned()]));
    assert_eq!(
        citations,
        [
            (2, "a-b".to_owned()),
            (7, "c-d".to_owned()),
            (7, "g-h".to_owned()),
            (8, "i-j".to_owned()),
        ]
    );
}

/// Every label a comment of kore.k cites (outside a bubble) labels a sentence of kore.k or of the
/// syntax module it requires, so no comment names a rule that was deleted or renamed.
#[test]
fn every_label_a_kore_k_comment_cites_labels_a_sentence() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../krs/semantics/kore/native");
    let mut labels = BTreeSet::new();
    let mut citations = Vec::new();
    for name in ["kore.k", "kore-syntax.k"] {
        let input = std::fs::read_to_string(root.join(name)).unwrap();
        let (found, cited) = labels_and_citations(name, &input);
        labels.extend(found);
        if name == "kore.k" {
            citations = cited;
        }
    }
    let dangling: Vec<String> = citations
        .iter()
        .filter(|(_, label)| !labels.contains(label))
        .map(|(line, label)| format!("kore.k:{line} [{label}]"))
        .collect();
    assert!(
        dangling.is_empty(),
        "{} label citations in kore.k's comments name no sentence's label: {dangling:#?}",
        dangling.len()
    );
}
