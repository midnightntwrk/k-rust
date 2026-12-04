//! The section headers of a K file such as kore.k, as k-rust's outer parser reads its layout
//! comments (`k_rust::outer::source_sections`, `section_headers`), with the identity of what
//! was read: its path and git blob id.
//!
//! The module uses no Node-API item, so `tests/kore_sections.rs` compiles it on its own: this
//! crate's library has no test harness (its code links against Node's symbols).

use std::path::Path;

use k_rust::outer::{SectionHeader, git_blob_id, section_headers, source_sections};
use serde_json::json;

/// The section headers of the K file at `path` as JSON: `{ path, blob, sections: [{ name,
/// firstLine, ruleDashes }] }`. An unreadable file, or one the outer parser refuses, is an
/// error.
pub fn of_file(path: &str) -> Result<String, String> {
    let read = source_sections(Path::new(path))?;
    Ok(table(&read.path, &read.blob, &read.sections))
}

/// [`of_file`] for the K text `text`, named `path` (in the result and in a parse error).
pub fn of_text(path: &str, text: &str) -> Result<String, String> {
    let sections = section_headers(path, text)
        .map_err(|error| format!("{path} does not parse as K: {error}"))?;
    Ok(table(path, &git_blob_id(text.as_bytes()), &sections))
}

fn table(path: &str, blob: &str, sections: &[SectionHeader]) -> String {
    let sections: Vec<_> = sections
        .iter()
        .map(|section| {
            json!({
                "name": section.name,
                "firstLine": section.first_line,
                "ruleDashes": section.rule_dashes,
            })
        })
        .collect();
    json!({ "path": path, "blob": blob, "sections": sections }).to_string()
}
