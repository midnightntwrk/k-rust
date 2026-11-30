//! The text of `open_point::PARAMETERS` and `open_point::FRONTEND_PARAMETERS`, generated from
//! `KCore`'s registry, and the files it is generated from.
//!
//! k-rust-backend's build script includes this file and writes the text to
//! `$OUT_DIR/registry_parameters.rs`, which `open_point` includes; so does k-rust's
//! `build/source_digest.rs`, which hashes the same text into k-rust's build identity, since the
//! compiler reads it as one of the backend's sources.
//!
//! The registry (`kcore/open-points.toml`) is `KCore`'s, and krust carries no copy of it: each of
//! its rows becomes one `Parameter`, in the registry's order, of `PARAMETERS`, or, for a frontend
//! row (`src/registry_frontend_rows.rs`, which no backend step reads), of `FRONTEND_PARAMETERS`,
//! with the row's `name`, `entry`,
//! `point` and choice (`default`, or `policy` and `picks`, or undecided), the readings of its
//! entry at its point (the names of the entry's `[[reading]]` tables,
//! `krs/semantics/kore/texts/<dir>/entry.toml`, at an entry of several points those whose
//! `points` name the row's), and on a departure row (`kind = "depart"`) its columns' mutant ids.
//! Nothing else of a row is carried, and nothing is inferred: the registry's own checker holds a
//! row to its rules, and the backend's tests hold krust's code to the rows. One rule krust reads
//! the table by is checked here as well: a decided row's default, and each of its policy's picks,
//! names a `[[reading]]` of its entry at its point, `rest` included, on a departure
//! (`kind = "depart"`) as on any row (`kcore/open-points.toml`'s header; a8, 2026-11-30). A
//! choice is one of the text's readings, `rest` being the entry's reading that leaves the choice
//! to each interpretation, so a choice the entry does not state is an error of one line, not a
//! value krust supplies.
//!
//! A file it cannot read as it expects is an error of one line naming the file and, for an
//! entry, the registry row that names it.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

#[expect(
    dead_code,
    reason = "the generator reads only the rows' names; the file's other items serve registry_rows"
)]
mod frontend {
    include!("../src/registry_frontend_rows.rs");
}

/// The registry, from the repository's root.
pub const REGISTRY: &str = "kcore/open-points.toml";

/// The directory of the catalogue's entries, from the repository's root: `kk:<dir>`'s file is
/// `<CATALOGUE><dir>/entry.toml` (as `open_point`'s compile-time checks name it).
pub const CATALOGUE: &str = "krs/semantics/kore/texts/";

/// `PARAMETERS`' value and the files it is generated from.
pub struct Generated {
    /// The text of the two tables, an expression `(&[Parameter { .. }, ..], &[..])`, the backend
    /// rows (`PARAMETERS`) and the frontend rows (`FRONTEND_PARAMETERS`); or the one-line
    /// error of the first file that could not be read as expected.
    pub text: Result<String>,
    /// The files read for it, up to that one: the registry, then each entry file a row names, in
    /// the order read (an entry several rows name once per row).
    pub inputs: Vec<PathBuf>,
}

type Result<T> = std::result::Result<T, String>;

/// The TOML file at `file` (from `repository`), read for `context`, which names the file (and,
/// for an entry, the registry row that names it).
fn read_toml(
    repository: &Path,
    file: &str,
    context: &str,
    inputs: &mut Vec<PathBuf>,
) -> Result<toml::Table> {
    let path = repository.join(file);
    inputs.push(path.clone());
    let text = std::fs::read_to_string(&path)
        .map_err(|error| format!("{context}: cannot read the file: {error}"))?;
    text.parse().map_err(|error: toml::de::Error| {
        let line = error
            .span()
            .map(|span| text[..span.start].matches('\n').count() + 1);
        let at = line
            .map(|line| format!(" at line {line}"))
            .unwrap_or_default();
        format!("{context}: the file is no TOML{at}: {}", error.message())
    })
}

fn string<'a>(table: &'a toml::Table, key: &str, context: &str) -> Result<Option<&'a str>> {
    table
        .get(key)
        .map(|value| {
            value
                .as_str()
                .ok_or_else(|| format!("{context}: {key} is not a string"))
        })
        .transpose()
}

fn strings<'a>(value: &'a toml::Value, key: &str, context: &str) -> Result<Vec<&'a str>> {
    let not = || format!("{context}: {key} is not an array of strings");
    value
        .as_array()
        .ok_or_else(not)?
        .iter()
        .map(|item| item.as_str().ok_or_else(not))
        .collect()
}

fn tables<'a>(table: &'a toml::Table, key: &str, context: &str) -> Result<Vec<&'a toml::Table>> {
    let not = || format!("{context}: {key} is not an array of tables");
    let Some(value) = table.get(key) else {
        return Ok(Vec::new());
    };
    value
        .as_array()
        .ok_or_else(not)?
        .iter()
        .map(|value| value.as_table().ok_or_else(not))
        .collect()
}

/// The names of `entry`'s `[[reading]]` tables at `point`, in the file's order, each once: at
/// `None`, an entry of one point, every table's; at `Some(point)`, those whose `points` name
/// `point`. A reading of an entry of several points without `points` answers points no registry
/// row names yet (krs/semantics/kore/SCHEMA.md 2.4: a `points` name is a registered point), so it
/// is a reading of none of the registered points.
fn readings_at<'a>(
    entry: &'a toml::Table,
    point: Option<&str>,
    context: &str,
) -> Result<Vec<&'a str>> {
    let mut names = Vec::new();
    for table in tables(entry, "reading", context)? {
        let name = string(table, "name", context)?
            .ok_or_else(|| format!("{context}: a [[reading]] has no name"))?;
        let at_point = match (point, table.get("points")) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some(point), Some(points)) => {
                strings(points, &format!("reading {name}'s points"), context)?.contains(&point)
            }
        };
        if at_point && !names.contains(&name) {
            names.push(name);
        }
    }
    Ok(names)
}

/// Checks that each of `chosen`, a decided row's default or its policy's picks (`what` names
/// which), is one of `readings`, its entry's readings at the row's point: `rest` as any other,
/// on a departure as on any row. The first that is none is an error naming it and `context`.
fn chosen_readings(chosen: &[&str], readings: &[&str], what: &str, context: &str) -> Result<()> {
    match chosen.iter().find(|reading| !readings.contains(reading)) {
        None => Ok(()),
        Some(stray) => Err(format!(
            "{context}: the {what} {stray:?} names no [[reading]] of the entry there, whose \
             readings are {readings:?}"
        )),
    }
}

fn list(names: &[&str]) -> String {
    let items: Vec<String> = names.iter().map(|name| format!("{name:?}")).collect();
    format!("&[{}]", items.join(", "))
}

/// `PARAMETERS`' value, from the registry and the catalogue under `repository`, the
/// repository's root.
pub fn parameters(repository: &Path) -> Generated {
    let mut inputs = Vec::new();
    let text = generate(repository, &mut inputs);
    Generated { text, inputs }
}

fn generate(repository: &Path, inputs: &mut Vec<PathBuf>) -> Result<String> {
    let registry = read_toml(repository, REGISTRY, REGISTRY, inputs)?;
    let frontend: Vec<&str> = frontend::FRONTEND_ROWS.iter().map(|row| row.name).collect();
    let (mut backend_rows, mut frontend_rows) = (String::new(), String::new());
    for row in tables(&registry, "parameter", REGISTRY)? {
        let name = string(row, "name", REGISTRY)?
            .ok_or_else(|| format!("{REGISTRY}: a [[parameter]] row has no name"))?;
        let text = if frontend.contains(&name) {
            &mut frontend_rows
        } else {
            &mut backend_rows
        };
        let at_row = format!("registry row {name} ({REGISTRY})");
        let entry = string(row, "entry", &at_row)?.ok_or_else(|| format!("{at_row}: no entry"))?;
        let point = string(row, "point", &at_row)?;
        let directory = entry
            .strip_prefix("kk:")
            .ok_or_else(|| format!("{at_row}: entry {entry} is not kk:<dir>"))?;
        let file = format!("{CATALOGUE}{directory}/entry.toml");
        let mut context = format!("{at_row}, entry {file}");
        if let Some(point) = point {
            let _ = write!(context, " at point {point}");
        }
        let entry_toml = read_toml(repository, &file, &context, inputs)?;
        let readings = readings_at(&entry_toml, point, &context)?;
        let kind = match string(row, "kind", &at_row)? {
            None => "RowKind::Choice".to_owned(),
            Some("depart") => {
                let mut mutants = Vec::new();
                for column in tables(row, "columns", &at_row)? {
                    if let Some(mutant) = string(column, "mutant", &at_row)?
                        && !mutants.contains(&mutant)
                    {
                        mutants.push(mutant);
                    }
                }
                format!("RowKind::Departure {{ mutants: {} }}", list(&mutants))
            }
            Some(other) => return Err(format!("{at_row}: kind {other:?} is not \"depart\"")),
        };
        let choice = match (
            string(row, "status", &at_row)?,
            string(row, "default", &at_row)?,
            string(row, "policy", &at_row)?,
        ) {
            (Some("undecided"), None, None) => "Choice::Undecided".to_owned(),
            (Some("decided"), Some(default), None) => {
                chosen_readings(&[default], &readings, "default", &context)?;
                format!("Choice::Default({default:?})")
            }
            (Some("decided"), None, Some(policy)) => {
                let picks = row
                    .get("picks")
                    .ok_or_else(|| format!("{at_row}: policy {policy} has no picks"))?;
                let picks = strings(picks, "picks", &at_row)?;
                chosen_readings(
                    &picks,
                    &readings,
                    &format!("policy {policy}'s pick"),
                    &context,
                )?;
                format!(
                    "Choice::Policy {{ name: {policy:?}, picks: {} }}",
                    list(&picks)
                )
            }
            (status, default, policy) => {
                return Err(format!(
                    "{at_row}: status {status:?} with default {default:?} and policy \
                     {policy:?} is none of undecided, decided with a default, decided with a \
                     policy"
                ));
            }
        };
        let _ = writeln!(
            text,
            "    Parameter {{ name: {name:?}, entry: {entry:?}, point: {point:?}, readings: {}, \
             kind: {kind}, choice: {choice} }},",
            list(&readings)
        );
    }
    Ok(format!("(&[\n{backend_rows}], &[\n{frontend_rows}])"))
}
