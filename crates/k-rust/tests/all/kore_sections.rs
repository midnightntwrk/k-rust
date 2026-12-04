//! kore.k's section headers, read by `k_rust::outer::source_sections`, against the table KRS
//! keeps by hand in `krs/semantics/kore/native/SECTIONS.toml`: the headers of
//! `krs/semantics/kore/native/kore.k` are exactly the names the table lists, each once, in the
//! table's order. A header has a rule of at least [`MIN_RULE_DASHES`] dashes; a shorter-rule
//! comment is a sub-heading inside a section and is not read (KRS's ruling, 2026-12-04), so
//! adding one never fails here. A table edit that reorders, renames, drops or adds a section, or
//! a kore.k edit that does, fails here at the first name that differs. The table's
//! `first_line`s are not compared: every kore.k edit above a section moves its line, and
//! `source_sections` derives it (KRS's ruling).

use std::path::Path;

use k_rust::outer::{
    MIN_RULE_DASHES, SectionHeader, git_blob_id, section_headers, source_sections,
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
