//! `open_point::PARAMETERS` is the Rust mirror of KCore's registry, `kcore/open-points.toml`:
//! each parameter's name, entry and choice; every default and policy pick is one of its entry's
//! `[[reading]]` names (`krs/semantics/kore/texts/<dir>/entry.toml`); and no name is a catalogue
//! id. The files are read as plain TOML.

use std::path::{Path, PathBuf};

use k_rust_backend::open_point::{Choice, PARAMETERS};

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

/// The registry file, field by field, against [`PARAMETERS`]. The file lands with KCore's
/// registry (branch `q-registry`); until then this test is ignored, and fails when run.
#[test]
#[ignore = "kcore/open-points.toml lands with KCore's registry (q-registry)"]
fn the_parameters_mirror_kcores_registry() {
    let path = repository().join("kcore/open-points.toml");
    assert!(
        path.exists(),
        "kcore/open-points.toml missing: lands with KCore's registry"
    );
    let registry = read_toml(&path);
    let tables = registry["parameter"]
        .as_array()
        .expect("[[parameter]] tables")
        .iter()
        .map(|table| table.as_table().expect("a [[parameter]] table"))
        .collect::<Vec<_>>();
    assert_eq!(
        tables.len(),
        PARAMETERS.len(),
        "one Rust parameter per registry entry"
    );
    for (table, parameter) in tables.iter().zip(PARAMETERS) {
        let name = string(table, "name");
        assert_eq!(name, Some(parameter.name));
        assert_eq!(string(table, "entry"), Some(parameter.entry), "{name:?}");
        let status = string(table, "status");
        match &parameter.choice {
            Choice::Default(default) => {
                assert_eq!(status, Some("decided"), "{name:?}");
                assert_eq!(string(table, "default"), Some(*default), "{name:?}");
                assert_eq!(string(table, "policy"), None, "{name:?}");
            }
            Choice::Policy {
                name: policy,
                picks,
            } => {
                assert_eq!(status, Some("decided"), "{name:?}");
                assert_eq!(string(table, "default"), None, "{name:?}");
                assert_eq!(string(table, "policy"), Some(*policy), "{name:?}");
                let listed = table["picks"]
                    .as_array()
                    .expect("picks is an array")
                    .iter()
                    .map(|pick| pick.as_str().expect("a pick is a string"))
                    .collect::<Vec<_>>();
                assert_eq!(listed, *picks, "{name:?}");
            }
            Choice::Undecided => {
                assert_eq!(status, Some("undecided"), "{name:?}");
                assert_eq!(string(table, "default"), None, "{name:?}");
                assert_eq!(string(table, "policy"), None, "{name:?}");
            }
        }
    }
}

/// The entries the registry names that land with KCore's registry and are not in the catalogue
/// yet. The list only shrinks: an entry here that exists fails the test below.
const PENDING_ENTRIES: &[&str] = &[
    "kk:t425-eq-owise-beside-another-priority",
    "kk:t427-mint-literal-width",
];

/// Every decided default and every policy pick is one of the `[[reading]]` names of the
/// parameter's catalogue entry.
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
        let pending = PENDING_ENTRIES.contains(&parameter.entry);
        assert_eq!(
            path.exists(),
            !pending,
            "{}: {} is in the catalogue exactly when it is not pending",
            parameter.name,
            parameter.entry
        );
        if pending {
            continue;
        }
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
