//! The table behind `koreSections` (`src/kore_sections.rs`), compiled here on its own: the
//! crate's library links against Node's symbols and has no test harness.

#[path = "../src/kore_sections.rs"]
mod kore_sections;

use serde_json::{Value, json};

#[test]
fn a_text_s_table_names_its_path_blob_and_headers() {
    let text =
        "module A\n  // ---------------- first\n  syntax Foo\n  // ---- second ----\nendmodule\n";
    let table: Value = serde_json::from_str(&kore_sections::of_text("a.k", text).unwrap()).unwrap();
    assert_eq!(
        table,
        json!({
            "path": "a.k",
            "blob": k_rust::outer::git_blob_id(text.as_bytes()),
            "sections": [
                { "name": "first", "firstLine": 2, "ruleDashes": 16 },
                { "name": "second", "firstLine": 4, "ruleDashes": 4 },
            ],
        })
    );
}

/// The file route reads what the text route reads, and a text the outer parser refuses is an
/// error, where a parsing text with no header is an empty table.
#[test]
fn the_file_route_agrees_with_the_text_route_and_a_refused_text_is_an_error() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../krs/semantics/kore/native/kore.k"
    );
    let text = std::fs::read_to_string(path).unwrap();
    assert_eq!(
        kore_sections::of_file(path).unwrap(),
        kore_sections::of_text(path, &text).unwrap()
    );
    let error = kore_sections::of_text("bad.k", "module A\n// ---- x\n").unwrap_err();
    assert!(error.starts_with("bad.k does not parse as K"), "{error}");
    let empty: Value =
        serde_json::from_str(&kore_sections::of_text("ok.k", "module A\nendmodule\n").unwrap())
            .unwrap();
    assert_eq!(empty["sections"], json!([]));
}
