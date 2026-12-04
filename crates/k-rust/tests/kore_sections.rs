//! kore.k's section headers, read by `k_rust::outer::source_sections`, against the table KRS
//! keeps by hand in `krs/semantics/kore/native/SECTIONS.toml`: every name the table lists is a
//! header of `krs/semantics/kore/native/kore.k` exactly once, in the table's order, and kore.k
//! has no other header but the short-rule ones `UNLISTED_HEADERS` pins until KRS rules on them.
//! A table edit that reorders, renames, drops or adds a section, or a kore.k edit that does,
//! fails here at the first name that differs. The table's `first_line`s are not compared (a
//! stale one only mislabels a group, SECTIONS.toml says).

use std::path::Path;

use k_rust::outer::{SectionHeader, git_blob_id, section_headers, source_sections};

/// The header name of a text whose only comment, on its first line, is `comment`.
fn name_of(comment: &str) -> Option<String> {
    let input = format!("{comment}\nmodule A\nendmodule\n");
    let mut headers = section_headers("header.k", &input).unwrap();
    assert!(headers.len() <= 1);
    headers.pop().map(|header| header.name)
}

#[test]
fn a_header_body_is_space_a_rule_of_dashes_space_and_a_name() {
    assert_eq!(name_of("// ---------- answers").as_deref(), Some("answers"));
    assert_eq!(
        name_of("//\t---- 2b. a chain (kk:t691) ----------  ").as_deref(),
        Some("2b. a chain (kk:t691)")
    );
    // A trailing run of fewer than three dashes is part of the name.
    assert_eq!(name_of("// ---- a-b --").as_deref(), Some("a-b --"));
    // Each part the pattern needs, missing in turn.
    assert_eq!(name_of("//---- answers"), None);
    assert_eq!(name_of("// --- answers"), None);
    assert_eq!(name_of("// ----answers"), None);
    assert_eq!(name_of("// ----------"), None);
    assert_eq!(name_of("// ---- ----"), None);
}

/// Only a `//` comment of the outer reading that begins its line heads a section: not a `//`
/// inside a terminal's string, a comment after code, a block comment, or a comment between a
/// rule's words (the bubble's to read).
#[test]
fn only_a_line_comment_that_begins_its_line_heads_a_section() {
    let input = "// ---- before\nmodule A\n  syntax Foo ::= \"// ---- quoted\" // ---- trailing\n  /* ---- block */\n\t// ---- first one\n  rule foo\n  // ---- inside\n  => bar\nendmodule\n";
    let headers = section_headers("sections.k", input).unwrap();
    assert_eq!(
        headers,
        [
            SectionHeader {
                name: "before".into(),
                first_line: 1,
                rule_dashes: 4,
            },
            SectionHeader {
                name: "first one".into(),
                first_line: 5,
                rule_dashes: 4,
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
    // The headers outside the table, pinned in order: a new one, or one the table comes to
    // list, fails below.
    let (unlisted, found): (Vec<&SectionHeader>, Vec<&SectionHeader>) = read
        .sections
        .iter()
        .partition(|header| UNLISTED_HEADERS.contains(&header.name.as_str()));
    let unlisted: Vec<&str> = unlisted.iter().map(|header| header.name.as_str()).collect();
    assert!(
        unlisted == UNLISTED_HEADERS,
        "kore.k (blob {}) no longer has exactly the unlisted headers this test pins; it has \
         {unlisted:?}",
        read.blob
    );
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
    // What `UNLISTED_HEADERS` says of them: each listed header's rule is longer than every
    // unlisted one's.
    let shortest_listed = found.iter().map(|header| header.rule_dashes).min();
    let longest_unlisted = read
        .sections
        .iter()
        .filter(|header| UNLISTED_HEADERS.contains(&header.name.as_str()))
        .map(|header| header.rule_dashes)
        .max();
    assert!(
        shortest_listed > longest_unlisted,
        "a listed header's rule ({shortest_listed:?} dashes) is no longer than an unlisted one's \
         ({longest_unlisted:?})"
    );
}

/// The headers of kore.k, in its order, that match the header pattern but SECTIONS.toml does not
/// list: each is written with a short rule (`// ---- name`) where the table's sections have a long
/// one. Whether they are sections (the table grows) or not headers (the pattern tightens) is
/// KRS's to rule; until then they are pinned here, so any change to them is seen.
const UNLISTED_HEADERS: [&str; 13] = [
    "the decided defaults of a rule's number (KDEFAULTS, k-rust-a8's ruling, 2026-11-27)",
    "the decided defaults kore.k reads (KDEFAULTS, k-rust-a8's ruling, 2026-11-27)",
    "no model under the unit law (NOMODEL)",
    "t833's parametric variant (KDKERRPARAM)",
    "no model at a finite hooked carrier (FINCARRIER)",
    "the count at a finite hooked carrier (FINCOUNT)",
    "FINCARRIER (2026-12-02; k-rust-a8's G1b scope: finite-carrier pigeonhole after FINCOUNT)",
    "applying a function symbol",
    "premises",
    "the decided defaults at INT.pow and INT.powmod (KDEFAULTS, k-rust-a8's ruling (A), \
     2026-11-27)",
    "the decided default at a zero divisor (kk:t441-mint-division-by-zero, unsettled in the text)",
    "a cell below its collection (T260)",
    "the either-or sentence of IOInt and IOString (T770)",
];
