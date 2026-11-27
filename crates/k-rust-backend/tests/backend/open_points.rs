//! `open_point::PARAMETERS` is the Rust mirror of KCore's registry, `kcore/open-points.toml`:
//! each parameter's name, entry and choice; every default and policy pick is one of its entry's
//! `[[reading]]` names (`krs/semantics/kore/texts/<dir>/entry.toml`); and no name is a catalogue
//! id. The files are read as plain TOML.

use std::path::{Path, PathBuf};

use k_rust_backend::open_point::{Choice, PARAMETERS};
use k_rust_backend::registry_rows::{
    BLOCKED, DISPOSITIONS, DispositionProblem, PENDING_ROWS, disposition_problems,
};

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_toml(path: &Path) -> toml::Table {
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

/// One registry row as the fields the mirror carries: entry, status, default, policy, picks.
fn row(
    entry: Option<&str>,
    status: Option<&str>,
    default: Option<&str>,
    policy: Option<&str>,
    picks: &[&str],
) -> String {
    format!(
        "entry {entry:?}, status {status:?}, default {default:?}, policy {policy:?}, picks {picks:?}"
    )
}

/// KCore's registry file, row by row, against [`PARAMETERS`], in order. A failure names every
/// row the mirror lacks, every row only the mirror has, and every row whose fields differ.
#[test]
fn the_parameters_mirror_kcores_registry() {
    let path = repository().join("kcore/open-points.toml");
    let registry = read_toml(&path);
    let file: Vec<(String, String)> = registry["parameter"]
        .as_array()
        .expect("[[parameter]] tables")
        .iter()
        .map(|table| {
            let table = table.as_table().expect("a [[parameter]] table");
            let picks = table
                .get("picks")
                .map(|picks| {
                    picks
                        .as_array()
                        .expect("picks is an array")
                        .iter()
                        .map(|pick| pick.as_str().expect("a pick is a string"))
                        .collect::<Vec<_>>()
                })
                .unwrap_or_default();
            (
                string(table, "name").expect("a row has a name").to_owned(),
                row(
                    string(table, "entry"),
                    string(table, "status"),
                    string(table, "default"),
                    string(table, "policy"),
                    &picks,
                ),
            )
        })
        .collect();
    let mirror: Vec<(String, String)> = PARAMETERS
        .iter()
        .map(|parameter| {
            let fields = match &parameter.choice {
                Choice::Default(default) => row(
                    Some(parameter.entry),
                    Some("decided"),
                    Some(default),
                    None,
                    &[],
                ),
                Choice::Policy { name, picks } => row(
                    Some(parameter.entry),
                    Some("decided"),
                    None,
                    Some(name),
                    picks,
                ),
                Choice::Undecided => row(Some(parameter.entry), Some("undecided"), None, None, &[]),
            };
            (parameter.name.to_owned(), fields)
        })
        .collect();
    let find = |rows: &[(String, String)], name: &str| {
        rows.iter()
            .find(|(other, _)| other == name)
            .map(|(_, fields)| fields.clone())
    };
    let mut problems = Vec::new();
    for (name, fields) in &file {
        match find(&mirror, name) {
            None => problems.push(format!("missing from PARAMETERS: {name} ({fields})")),
            Some(ours) if ours != *fields => {
                problems.push(format!(
                    "{name} differs: registry {fields}; PARAMETERS {ours}"
                ));
            }
            Some(_) => {}
        }
    }
    for (name, fields) in &mirror {
        if find(&file, name).is_none() {
            problems.push(format!("only in PARAMETERS: {name} ({fields})"));
        }
    }
    let order = |rows: &[(String, String)]| {
        rows.iter()
            .map(|(name, _)| name.clone())
            .collect::<Vec<_>>()
    };
    if problems.is_empty() && order(&file) != order(&mirror) {
        problems.push(format!(
            "order differs: registry {:?}; PARAMETERS {:?}",
            order(&file),
            order(&mirror)
        ));
    }
    assert!(
        problems.is_empty(),
        "PARAMETERS does not mirror {}:\n{}",
        path.display(),
        problems.join("\n")
    );
}

/// Every decided default and every policy pick is one of the `[[reading]]` names of the
/// parameter's catalogue entry, and the mirror's readings are exactly those names, in order.
#[test]
fn every_default_and_pick_is_a_reading_of_its_entry() {
    for parameter in PARAMETERS {
        let directory = parameter
            .entry
            .strip_prefix("kk:")
            .unwrap_or_else(|| panic!("{}: an entry is kk:<dir>", parameter.name));
        let path = repository()
            .join("krs/semantics/kore/texts")
            .join(directory)
            .join("entry.toml");
        assert!(
            path.exists(),
            "{}: {} is in the catalogue",
            parameter.name,
            parameter.entry
        );
        let entry = read_toml(&path);
        let readings = entry
            .get("reading")
            .and_then(toml::Value::as_array)
            .map(|readings| {
                readings
                    .iter()
                    .filter_map(|reading| {
                        reading.as_table().and_then(|table| string(table, "name"))
                    })
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        assert_eq!(
            parameter.readings,
            readings.as_slice(),
            "{}: the readings of {}",
            parameter.name,
            parameter.entry
        );
        let chosen: Vec<&str> = match &parameter.choice {
            Choice::Default(default) => vec![default],
            Choice::Policy { picks, .. } => picks.to_vec(),
            Choice::Undecided => Vec::new(),
        };
        for reading in chosen {
            assert!(
                readings.contains(&reading),
                "{}: {reading} is not one of {}'s readings {readings:?}",
                parameter.name,
                parameter.entry
            );
        }
    }
}

/// A parameter's name is a stable descriptive name, never a catalogue id: it does not contain
/// `kk:`, and no hyphen-separated part of it is `t` followed by digits. Names are unique.
#[test]
fn no_parameter_name_is_a_catalogue_id() {
    let mut names = std::collections::BTreeSet::new();
    for parameter in PARAMETERS {
        let name = parameter.name;
        assert!(!name.contains("kk:"), "{name}");
        assert!(
            !name.split(['-', '_', ':', '#']).any(|part| {
                part.len() > 1
                    && part.starts_with('t')
                    && part[1..].bytes().all(|byte| byte.is_ascii_digit())
            }),
            "{name}"
        );
        assert!(names.insert(name), "{name} is named twice");
    }
}

/// The registry file's row names, in order.
fn registry_rows() -> Vec<String> {
    let registry = read_toml(&repository().join("kcore/open-points.toml"));
    registry["parameter"]
        .as_array()
        .expect("[[parameter]] tables")
        .iter()
        .map(|table| {
            string(table.as_table().expect("a [[parameter]] table"), "name")
                .expect("a row has a name")
                .to_owned()
        })
        .collect()
}

/// A pending row (`registry_rows::PENDING_ROWS`) is one the registry file does not carry yet: a
/// name both pending and in the file (or in `PARAMETERS`) fails, so the list shrinks as KCore's
/// batch lands. Pending names follow the registry's name rule and are unique.
#[test]
fn a_pending_row_is_in_neither_the_registry_nor_its_mirror() {
    let file = registry_rows();
    let mut names = std::collections::BTreeSet::new();
    let mut problems = Vec::new();
    for pending in PENDING_ROWS {
        let name = pending.name;
        if file.iter().any(|row| row == name) {
            problems.push(format!(
                "{name} is in kcore/open-points.toml: drop it from PENDING_ROWS"
            ));
        }
        if PARAMETERS.iter().any(|parameter| parameter.name == name) {
            problems.push(format!("{name} is in PARAMETERS"));
        }
        let catalogue_id = name.contains("kk:")
            || name.split(['-', '_', ':', '#']).any(|part| {
                part.len() > 1
                    && part.starts_with('t')
                    && part[1..].bytes().all(|byte| byte.is_ascii_digit())
            });
        if catalogue_id {
            problems.push(format!("{name} names a catalogue id"));
        }
        if !names.insert(name) {
            problems.push(format!("{name} is pending twice"));
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// krust's disposition table (`registry_rows::DISPOSITIONS`) covers the shared set, the registry
/// file's rows and the pending ones, exactly: a row without a disposition, a disposition naming
/// no row, and a `differs` each fail (`registry_rows`' unit tests give each cause its mutant).
#[test]
fn every_row_of_the_registry_and_the_pending_set_has_one_krust_disposition() {
    let file = registry_rows();
    let rows: Vec<&str> = file
        .iter()
        .map(String::as_str)
        .chain(PENDING_ROWS.iter().map(|pending| pending.name))
        .collect();
    let problems = disposition_problems(&rows, DISPOSITIONS, BLOCKED);
    assert!(
        problems.is_empty(),
        "krust's dispositions do not cover the shared rows:\n{problems:#?}"
    );
    // Against the file's rows alone, a pending row's disposition names no known row: the
    // contrast with the passing set above.
    let file_only: Vec<&str> = file.iter().map(String::as_str).collect();
    let problems = disposition_problems(&file_only, DISPOSITIONS, BLOCKED);
    assert!(
        problems.contains(&DispositionProblem::UnknownRow("nan-sign".to_owned())),
        "{problems:#?}"
    );
}

/// The rows no disposition fits yet (`registry_rows::BLOCKED`), pinned: the list may only
/// shrink, as krust's behaviour is changed to conform to a ruling, so a new entry needs this
/// test changed too.
#[test]
fn the_blocked_rows_are_exactly_the_known_five() {
    let blocked: Vec<&str> = BLOCKED.iter().map(|entry| entry.row).collect();
    assert_eq!(
        blocked,
        [
            "overload-uncovered-arguments",
            "priority-not-a-numeral",
            "rewrite-free-set-variable",
            "cell-below-its-collection",
            "float-abs-zero",
        ]
    );
}
