//! The status of a catalogue entry's ruling, read from its `entry.toml`: the string key `status`
//! of the `[ruling]` table (`krs/semantics/kore/SCHEMA.md`, where its values are `settled` and
//! `unsettled`). Cases and texts alike state it there.
//!
//! The module uses no Node-API item, so `tests/ruling_status.rs` compiles it on its own: this
//! crate's library has no test harness (its code links against Node's symbols).

use std::path::Path;

/// The status of the ruling of the entry in `entry_dir`, read from its `entry.toml`, as
/// [`ruling_status`] gives it.
pub fn read_entry_dir(entry_dir: &Path) -> Result<Option<String>, String> {
    let entry = entry_dir.display().to_string();
    let text = std::fs::read_to_string(entry_dir.join("entry.toml"))
        .map_err(|error| format!("{entry}: cannot read entry.toml: {error}"))?;
    ruling_status(&entry, &text)
}

/// The `status` of the `[ruling]` table of the `entry.toml` text `text`, as written: `None` where
/// there is no `[ruling]` table or it has no `status`. A `[ruling]` that is no table, and a
/// `status` that is no string, are errors. `entry` names the entry in errors.
pub fn ruling_status(entry: &str, text: &str) -> Result<Option<String>, String> {
    let root: toml::Table = text
        .parse()
        .map_err(|error| format!("{entry}: entry.toml is not valid TOML: {error}"))?;
    let ruling = match root.get("ruling") {
        None => return Ok(None),
        Some(toml::Value::Table(ruling)) => ruling,
        Some(other) => {
            return Err(format!(
                "{entry}: [ruling] is a {}, not a table",
                other.type_str()
            ));
        }
    };
    match ruling.get("status") {
        None => Ok(None),
        Some(toml::Value::String(status)) => Ok(Some(status.clone())),
        Some(other) => Err(format!(
            "{entry}: [ruling] status is a {}, not a string",
            other.type_str()
        )),
    }
}
