//! The expected ends of a catalogue entry, read from its `entry.toml`: the strict end,
//! `[ruling.kore.end]`, and where one is stated beside an open end, the default-mode end,
//! `[ruling.kore.default_end]` (`krs/semantics/kore/SCHEMA.md` 2.3).
//!
//! The module uses no Node-API item, so `tests/expected_ends.rs` compiles it on its own: this
//! crate's library has no test harness (its code links against Node's symbols).

use std::{collections::BTreeMap, path::Path};

use k_rust::kore::parser::parse_pattern;
use serde_json::{Value, json};

/// The form of an end, one key of `[ruling.kore.end]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EndKind {
    Finals,
    Nomodel,
    Open,
    Refused,
    Unsupported,
}

impl EndKind {
    const ALL: [EndKind; 5] = [
        EndKind::Finals,
        EndKind::Nomodel,
        EndKind::Open,
        EndKind::Refused,
        EndKind::Unsupported,
    ];

    /// The end's key in `entry.toml`, which is also its `kind` in the JSON.
    pub fn key(self) -> &'static str {
        match self {
            EndKind::Finals => "finals",
            EndKind::Nomodel => "nomodel",
            EndKind::Open => "open",
            EndKind::Refused => "refused",
            EndKind::Unsupported => "unsupported",
        }
    }

    fn of_key(key: &str) -> Option<EndKind> {
        EndKind::ALL.into_iter().find(|kind| kind.key() == key)
    }
}

/// One end of an entry under one assignment of readings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExpectedEnd {
    /// `None` for the strict end; the parameters and readings of `default_end` otherwise.
    pub assignment: Option<BTreeMap<String, String>>,
    pub kind: EndKind,
    /// An open end's ids in written order; the one id of `nomodel` and `refused`; the ticket of
    /// `unsupported`; none for `finals`.
    pub ids: Vec<String>,
    /// The number of patterns of a `finals` end, each of which parses as a KORE pattern; 0 for
    /// the other forms.
    pub finals: usize,
}

const END: &str = "[ruling.kore.end]";
const DEFAULT_END: &str = "[ruling.kore.default_end]";

/// The expected ends of the entry in `entry_dir`, as the JSON list `expected_ends` gives.
pub fn read_entry_dir(entry_dir: &Path) -> Result<String, String> {
    let entry = entry_dir.display().to_string();
    let text = std::fs::read_to_string(entry_dir.join("entry.toml"))
        .map_err(|error| format!("{entry}: cannot read entry.toml: {error}"))?;
    Ok(to_json(&expected_ends(&entry, &text)?))
}

/// The expected ends that the `entry.toml` text `text` states: none where it has no
/// `[ruling.kore.end]`, the strict end, and the default-mode end where one is stated. `entry`
/// names the entry in errors.
pub fn expected_ends(entry: &str, text: &str) -> Result<Vec<ExpectedEnd>, String> {
    let root: toml::Table = text
        .parse()
        .map_err(|error| format!("{entry}: entry.toml is not valid TOML: {error}"))?;
    let Some(kore) = subtable(entry, &root, "ruling", "[ruling]")?
        .map(|ruling| subtable(entry, ruling, "kore", "[ruling.kore]"))
        .transpose()?
        .flatten()
    else {
        return Ok(Vec::new());
    };
    let end = subtable(entry, kore, "end", END)?;
    let default_end = subtable(entry, kore, "default_end", DEFAULT_END)?;
    let Some(end) = end else {
        if default_end.is_some() {
            return Err(format!("{entry}: {DEFAULT_END} stands with no {END}"));
        }
        return Ok(Vec::new());
    };
    let strict = read_end(entry, END, end, None)?;
    let mut ends = vec![strict];
    if let Some(default_end) = default_end {
        if ends[0].kind != EndKind::Open {
            return Err(format!(
                "{entry}: {DEFAULT_END} stands beside a {} end; it may stand only beside an open end",
                ends[0].kind.key()
            ));
        }
        let readings = read_readings(entry, default_end)?;
        ends.push(read_end(entry, DEFAULT_END, default_end, Some(readings))?);
    }
    Ok(ends)
}

/// The JSON list of `ends`: per end, `assignment` (`null` or an object of strings), `kind`, `ids`
/// and `finals`.
pub fn to_json(ends: &[ExpectedEnd]) -> String {
    let records: Vec<Value> = ends
        .iter()
        .map(|end| {
            json!({
                "assignment": end.assignment,
                "kind": end.kind.key(),
                "ids": end.ids,
                "finals": end.finals,
            })
        })
        .collect();
    Value::Array(records).to_string()
}

/// The table at `key` of `table`, `None` where the key is absent.
fn subtable<'a>(
    entry: &str,
    table: &'a toml::Table,
    key: &str,
    name: &str,
) -> Result<Option<&'a toml::Table>, String> {
    match table.get(key) {
        None => Ok(None),
        Some(toml::Value::Table(table)) => Ok(Some(table)),
        Some(other) => Err(format!(
            "{entry}: {name} is a {}, not a table",
            other.type_str()
        )),
    }
}

/// The `readings` of a default-mode end: a table of parameter names to reading names.
fn read_readings(
    entry: &str,
    default_end: &toml::Table,
) -> Result<BTreeMap<String, String>, String> {
    let readings = subtable(
        entry,
        default_end,
        "readings",
        &format!("{DEFAULT_END} readings"),
    )?
    .ok_or_else(|| format!("{entry}: {DEFAULT_END} has no readings"))?;
    readings
        .iter()
        .map(|(parameter, reading)| match reading {
            toml::Value::String(reading) => Ok((parameter.clone(), reading.clone())),
            other => Err(format!(
                "{entry}: {DEFAULT_END} readings.{parameter} is a {}, not a string",
                other.type_str()
            )),
        })
        .collect()
}

/// The one end key of `table` (`readings` set aside in a default-mode end) and its value.
fn read_end(
    entry: &str,
    name: &str,
    table: &toml::Table,
    assignment: Option<BTreeMap<String, String>>,
) -> Result<ExpectedEnd, String> {
    let mut keys = Vec::new();
    for (key, value) in table {
        if assignment.is_some() && key == "readings" {
            continue;
        }
        let kind = EndKind::of_key(key).ok_or_else(|| {
            format!(
                "{entry}: {name} has the unknown key {key:?}; an end is one of finals, nomodel, open, refused, unsupported"
            )
        })?;
        keys.push((kind, value));
    }
    let [(kind, value)] = keys[..] else {
        return Err(format!(
            "{entry}: {name} has {} end keys; it needs exactly one",
            keys.len()
        ));
    };
    let (ids, finals) = match kind {
        EndKind::Finals => (Vec::new(), read_finals(entry, name, value)?),
        EndKind::Open => (read_open(entry, name, value)?, 0),
        EndKind::Nomodel | EndKind::Refused | EndKind::Unsupported => {
            (vec![string(entry, name, kind.key(), value)?], 0)
        }
    };
    Ok(ExpectedEnd {
        assignment,
        kind,
        ids,
        finals,
    })
}

fn string(entry: &str, name: &str, key: &str, value: &toml::Value) -> Result<String, String> {
    match value {
        toml::Value::String(value) => Ok(value.clone()),
        other => Err(format!(
            "{entry}: {name} {key} is a {}, not a string",
            other.type_str()
        )),
    }
}

fn array<'a>(
    entry: &str,
    name: &str,
    key: &str,
    value: &'a toml::Value,
) -> Result<&'a [toml::Value], String> {
    match value {
        toml::Value::Array(values) => Ok(values),
        other => Err(format!(
            "{entry}: {name} {key} is a {}, not an array",
            other.type_str()
        )),
    }
}

/// The number of patterns of a `finals` end, each a string that parses as a KORE pattern.
fn read_finals(entry: &str, name: &str, value: &toml::Value) -> Result<usize, String> {
    let patterns = array(entry, name, "finals", value)?;
    for (index, pattern) in patterns.iter().enumerate() {
        let pattern = string(entry, name, &format!("finals[{index}]"), pattern)?;
        parse_pattern(&pattern).map_err(|error| {
            format!("{entry}: {name} finals[{index}] is not a KORE pattern: {error}")
        })?;
    }
    Ok(patterns.len())
}

/// The ids of an `open` end, in written order: one string, or a non-empty list of distinct ones.
fn read_open(entry: &str, name: &str, value: &toml::Value) -> Result<Vec<String>, String> {
    if let toml::Value::String(id) = value {
        return Ok(vec![id.clone()]);
    }
    let values = array(entry, name, "open", value).map_err(|_| {
        format!(
            "{entry}: {name} open is a {}, not a string or an array",
            value.type_str()
        )
    })?;
    if values.is_empty() {
        return Err(format!("{entry}: {name} open is an empty list"));
    }
    let mut ids: Vec<String> = Vec::with_capacity(values.len());
    for (index, value) in values.iter().enumerate() {
        let id = string(entry, name, &format!("open[{index}]"), value)?;
        if ids.contains(&id) {
            return Err(format!("{entry}: {name} open names {id:?} twice"));
        }
        ids.push(id);
    }
    Ok(ids)
}
