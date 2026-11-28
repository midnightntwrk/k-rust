//! Exposes the optimization level this crate is compiled at as `cfg(k_rust_opt_level = "N")`,
//! and writes `open_point::PARAMETERS` from KCore's registry (`$OUT_DIR/registry_parameters.rs`).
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

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

#[allow(dead_code)]
mod frontend {
    include!("src/registry_frontend_rows.rs");
}

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!(
        "cargo::rustc-check-cfg=cfg(k_rust_opt_level, values(\"0\", \"1\", \"2\", \"3\", \"s\", \"z\"))"
    );
    let level = std::env::var("OPT_LEVEL").expect("Cargo sets OPT_LEVEL for build scripts");
    println!("cargo::rustc-cfg=k_rust_opt_level=\"{level}\"");

    let manifest = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("Cargo sets it"));
    let out = PathBuf::from(std::env::var_os("OUT_DIR").expect("Cargo sets OUT_DIR"));
    let table = parameters(&manifest);
    std::fs::write(out.join("registry_parameters.rs"), table)
        .expect("the build script writes registry_parameters.rs");
}

fn read_toml(path: &Path) -> toml::Table {
    println!("cargo::rerun-if-changed={}", path.display());
    let text =
        std::fs::read_to_string(path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    text.parse()
        .unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

fn string<'a>(table: &'a toml::Table, key: &str) -> Option<&'a str> {
    table.get(key).map(|value| {
        value
            .as_str()
            .unwrap_or_else(|| panic!("{key} is a string: {table:?}"))
    })
}

fn tables<'a>(table: &'a toml::Table, key: &str) -> Vec<&'a toml::Table> {
    table
        .get(key)
        .map(|value| {
            value
                .as_array()
                .unwrap_or_else(|| panic!("{key} is an array"))
        })
        .map(Vec::as_slice)
        .unwrap_or_default()
        .iter()
        .map(|value| {
            value
                .as_table()
                .unwrap_or_else(|| panic!("a {key} is a table"))
        })
        .collect()
}

/// The names of `entry`'s `[[reading]]` tables at `point`, in the file's order, each once: at
/// `None`, an entry of one point, every table's; at `Some(point)`, those whose `points` name
/// `point`. A reading of an entry of several points without `points` answers points no registry
/// row names yet (krs/semantics/kore/SCHEMA.md 2.4: a `points` name is a registered point), so it
/// is a reading of none of the registered points.
fn readings_at<'a>(entry: &'a toml::Table, point: Option<&str>) -> Vec<&'a str> {
    let mut names = Vec::new();
    for table in tables(entry, "reading") {
        let name = string(table, "name").expect("a reading has a name");
        let at_point = match point {
            None => true,
            Some(point) => table.get("points").is_some_and(|points| {
                points
                    .as_array()
                    .unwrap_or_else(|| panic!("{name}: points is an array"))
                    .iter()
                    .any(|named| named.as_str().expect("a point is a string") == point)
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
fn parameters(manifest: &Path) -> String {
    let repository = manifest.join("../..");
    let registry = read_toml(&repository.join("kcore/open-points.toml"));
    let catalogue = repository.join("krs/semantics/kore/texts");
    let frontend: Vec<&str> = frontend::FRONTEND_ROWS.iter().map(|row| row.name).collect();
    println!("cargo::rerun-if-changed=src/registry_frontend_rows.rs");
    let mut text = String::from("&[\n");
    for row in tables(&registry, "parameter") {
        let name = string(row, "name").expect("a row has a name");
        if frontend.contains(&name) {
            continue;
        }
        let entry = string(row, "entry").unwrap_or_else(|| panic!("{name}: no entry"));
        let point = string(row, "point");
        let directory = entry
            .strip_prefix("kk:")
            .unwrap_or_else(|| panic!("{name}: an entry is kk:<dir>"));
        let entry_toml = read_toml(&catalogue.join(directory).join("entry.toml"));
        let readings = readings_at(&entry_toml, point);
        let kind = match string(row, "kind") {
            None => "RowKind::Choice".to_owned(),
            Some("depart") => {
                let mut mutants = Vec::new();
                for column in tables(row, "columns") {
                    if let Some(mutant) = string(column, "mutant")
                        && !mutants.contains(&mutant)
                    {
                        mutants.push(mutant);
                    }
                }
                format!("RowKind::Departure {{ mutants: {} }}", list(&mutants))
            }
            Some(other) => panic!("{name}: kind {other:?} is not \"depart\""),
        };
        let choice = match (
            string(row, "status"),
            string(row, "default"),
            string(row, "policy"),
        ) {
            (Some("undecided"), None, None) => "Choice::Undecided".to_owned(),
            (Some("decided"), Some(default), None) => format!("Choice::Default({default:?})"),
            (Some("decided"), None, Some(policy)) => {
                let picks: Vec<&str> = row
                    .get("picks")
                    .and_then(toml::Value::as_array)
                    .unwrap_or_else(|| panic!("{name}: a policy has picks"))
                    .iter()
                    .map(|pick| pick.as_str().expect("a pick is a string"))
                    .collect();
                format!(
                    "Choice::Policy {{ name: {policy:?}, picks: {} }}",
                    list(&picks)
                )
            }
            (status, default, policy) => {
                panic!("{name}: status {status:?} with default {default:?} and policy {policy:?}")
            }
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
