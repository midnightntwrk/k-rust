//! Exposes the optimization level this crate is compiled at as `cfg(k_rust_opt_level = "N")`,
//! and writes `open_point::PARAMETERS` from KCore's registry (`$OUT_DIR/registry_parameters.rs`).
//!
//! Packaging this crate (`cargo package`) is unsupported until someone needs it: the build reads
//! `kcore/open-points.toml` and the catalogue's `entry.toml` files from the workspace, outside the
//! crate. After editing the readings of an entry a registry row names (or the registry itself),
//! run `cargo check -p k-rust-backend`: a row, reading or policy krust's code names that the edit
//! dropped fails it, in one line naming the row, its entry file and the reading or policy.
//!
//! The native stack a recursion takes per level is a property of the generated code: the
//! optimization level decides how large each frame is and how many frames a level takes, and
//! debug assertions add checks and the data they read. The stack the backend provides per level
//! of a pattern (`nesting::STACK_PER_LEVEL`) and the tests that bound the stack of a recursion
//! per level, tight enough that a regression in frame size fails, need that level, and Cargo
//! tells it only to build scripts.
//!
//! The registry (`kcore/open-points.toml`) is KCore's, and krust carries no copy of it: each of
//! its rows but the frontend rows (`src/registry_frontend_rows.rs`, which the backend does not
//! read) becomes one `Parameter`, in the registry's order, with the row's `name`, `entry`,
//! `point` and choice (`default`, or `policy` and `picks`, or undecided), the readings of its
//! entry at its point (the names of the entry's `[[reading]]` tables,
//! `krs/semantics/kore/texts/<dir>/entry.toml`, at an entry of several points those whose
//! `points` name the row's), and on a departure row (`kind = "depart"`) its columns' mutant ids.
//! Nothing else of a row is carried, and nothing is inferred: the registry's own checker holds a
//! row to its rules, and the backend's tests hold krust's code to the rows.
//!
//! A file this script cannot read as it expects fails the build in one line (`cargo::error`)
//! naming the file and, for an entry, the registry row that names it.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

#[allow(dead_code)]
mod frontend {
    include!("src/registry_frontend_rows.rs");
}

/// The registry, from the repository's root.
const REGISTRY: &str = "kcore/open-points.toml";

/// The directory of the catalogue's entries, from the repository's root: `kk:<dir>`'s file is
/// `<CATALOGUE><dir>/entry.toml` (as `open_point`'s compile-time checks name it).
const CATALOGUE: &str = "krs/semantics/kore/texts/";

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!(
        "cargo::rustc-check-cfg=cfg(k_rust_opt_level, values(\"0\", \"1\", \"2\", \"3\", \"s\", \"z\"))"
    );
    let level = std::env::var("OPT_LEVEL").expect("Cargo sets OPT_LEVEL for build scripts");
    println!("cargo::rustc-cfg=k_rust_opt_level=\"{level}\"");

    let manifest = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("Cargo sets it"));
    let out = PathBuf::from(std::env::var_os("OUT_DIR").expect("Cargo sets OUT_DIR"));
    let table = parameters(&manifest.join("../.."));
    std::fs::write(out.join("registry_parameters.rs"), table)
        .expect("the build script writes registry_parameters.rs");
}

/// Fails the build with `message`, one line. Cargo fails a build whose script emits
/// `cargo::error`; the script exits successfully so that Cargo shows that line alone and not the
/// script's output after it.
fn fail(message: &str) -> ! {
    println!("cargo::error={}", message.replace('\n', " "));
    std::process::exit(0)
}

/// The TOML file at `file` (from the repository's root), read for `context`, which names the file
/// (and, for an entry, the registry row that names it).
fn read_toml(repository: &Path, file: &str, context: &str) -> toml::Table {
    let path = repository.join(file);
    println!("cargo::rerun-if-changed={}", path.display());
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|error| fail(&format!("{context}: cannot read the file: {error}")));
    text.parse().unwrap_or_else(|error: toml::de::Error| {
        let line = error
            .span()
            .map(|span| text[..span.start].matches('\n').count() + 1);
        let at = line
            .map(|line| format!(" at line {line}"))
            .unwrap_or_default();
        fail(&format!(
            "{context}: the file is no TOML{at}: {}",
            error.message()
        ))
    })
}

fn string<'a>(table: &'a toml::Table, key: &str, context: &str) -> Option<&'a str> {
    table.get(key).map(|value| {
        value
            .as_str()
            .unwrap_or_else(|| fail(&format!("{context}: {key} is not a string")))
    })
}

fn strings<'a>(value: &'a toml::Value, key: &str, context: &str) -> Vec<&'a str> {
    let not = || -> ! { fail(&format!("{context}: {key} is not an array of strings")) };
    value
        .as_array()
        .unwrap_or_else(|| not())
        .iter()
        .map(|item| item.as_str().unwrap_or_else(|| not()))
        .collect()
}

fn tables<'a>(table: &'a toml::Table, key: &str, context: &str) -> Vec<&'a toml::Table> {
    let not = || -> ! { fail(&format!("{context}: {key} is not an array of tables")) };
    table
        .get(key)
        .map(|value| value.as_array().unwrap_or_else(|| not()))
        .map(Vec::as_slice)
        .unwrap_or_default()
        .iter()
        .map(|value| value.as_table().unwrap_or_else(|| not()))
        .collect()
}

/// The names of `entry`'s `[[reading]]` tables at `point`, in the file's order, each once: at
/// `None`, an entry of one point, every table's; at `Some(point)`, those whose `points` name
/// `point`. A reading of an entry of several points without `points` answers points no registry
/// row names yet (krs/semantics/kore/SCHEMA.md 2.4: a `points` name is a registered point), so it
/// is a reading of none of the registered points.
fn readings_at<'a>(entry: &'a toml::Table, point: Option<&str>, context: &str) -> Vec<&'a str> {
    let mut names = Vec::new();
    for table in tables(entry, "reading", context) {
        let name = string(table, "name", context)
            .unwrap_or_else(|| fail(&format!("{context}: a [[reading]] has no name")));
        let at_point = match point {
            None => true,
            Some(point) => table.get("points").is_some_and(|points| {
                strings(points, &format!("reading {name}'s points"), context).contains(&point)
            }),
        };
        if at_point && !names.contains(&name) {
            names.push(name);
        }
    }
    names
}

fn list(names: &[&str]) -> String {
    let items: Vec<String> = names.iter().map(|name| format!("{name:?}")).collect();
    format!("&[{}]", items.join(", "))
}

/// The text of `PARAMETERS`' value: an expression `&[Parameter { .. }, ..]`.
fn parameters(repository: &Path) -> String {
    let registry = read_toml(repository, REGISTRY, REGISTRY);
    let frontend: Vec<&str> = frontend::FRONTEND_ROWS.iter().map(|row| row.name).collect();
    println!("cargo::rerun-if-changed=src/registry_frontend_rows.rs");
    let mut text = String::from("&[\n");
    for row in tables(&registry, "parameter", REGISTRY) {
        let name = string(row, "name", REGISTRY)
            .unwrap_or_else(|| fail(&format!("{REGISTRY}: a [[parameter]] row has no name")));
        if frontend.contains(&name) {
            continue;
        }
        let at_row = format!("registry row {name} ({REGISTRY})");
        let entry =
            string(row, "entry", &at_row).unwrap_or_else(|| fail(&format!("{at_row}: no entry")));
        let point = string(row, "point", &at_row);
        let directory = entry
            .strip_prefix("kk:")
            .unwrap_or_else(|| fail(&format!("{at_row}: entry {entry} is not kk:<dir>")));
        let file = format!("{CATALOGUE}{directory}/entry.toml");
        let mut context = format!("{at_row}, entry {file}");
        if let Some(point) = point {
            let _ = write!(context, " at point {point}");
        }
        let entry_toml = read_toml(repository, &file, &context);
        let readings = readings_at(&entry_toml, point, &context);
        let kind = match string(row, "kind", &at_row) {
            None => "RowKind::Choice".to_owned(),
            Some("depart") => {
                let mut mutants = Vec::new();
                for column in tables(row, "columns", &at_row) {
                    if let Some(mutant) = string(column, "mutant", &at_row)
                        && !mutants.contains(&mutant)
                    {
                        mutants.push(mutant);
                    }
                }
                format!("RowKind::Departure {{ mutants: {} }}", list(&mutants))
            }
            Some(other) => fail(&format!("{at_row}: kind {other:?} is not \"depart\"")),
        };
        let choice = match (
            string(row, "status", &at_row),
            string(row, "default", &at_row),
            string(row, "policy", &at_row),
        ) {
            (Some("undecided"), None, None) => "Choice::Undecided".to_owned(),
            (Some("decided"), Some(default), None) => format!("Choice::Default({default:?})"),
            (Some("decided"), None, Some(policy)) => {
                let picks = row
                    .get("picks")
                    .unwrap_or_else(|| fail(&format!("{at_row}: policy {policy} has no picks")));
                format!(
                    "Choice::Policy {{ name: {policy:?}, picks: {} }}",
                    list(&strings(picks, "picks", &at_row))
                )
            }
            (status, default, policy) => fail(&format!(
                "{at_row}: status {status:?} with default {default:?} and policy {policy:?} is \
                 none of undecided, decided with a default, decided with a policy"
            )),
        };
        let _ = writeln!(
            text,
            "    Parameter {{ name: {name:?}, entry: {entry:?}, point: {point:?}, readings: {}, \
             kind: {kind}, choice: {choice} }},",
            list(&readings)
        );
    }
    text.push(']');
    text
}
