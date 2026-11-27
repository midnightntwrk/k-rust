//! `open_point::PARAMETERS` is the Rust mirror of KCore's registry, `kcore/open-points.toml`:
//! each parameter's name, entry, point and choice; every default and policy pick is one of its
//! entry's `[[reading]]` names at its point (`krs/semantics/kore/texts/<dir>/entry.toml`); and no
//! name is a catalogue id. The files are read as plain TOML.

use std::path::{Path, PathBuf};

use k_rust_backend::open_point::{Choice, PARAMETERS};
use k_rust_backend::registry_rows::{
    BLOCKED, DISPOSITIONS, DispositionProblem, FRONTEND_ROWS, PENDING_ROWS, disposition_problems,
    is_frontend_row,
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

/// One registry row as the fields the mirror carries: entry, point, status, default, policy,
/// picks. A row with no `point` is an entry of one point's, `None`.
fn row(
    entry: Option<&str>,
    point: Option<&str>,
    status: Option<&str>,
    default: Option<&str>,
    policy: Option<&str>,
    picks: &[&str],
) -> String {
    format!(
        "entry {entry:?}, point {point:?}, status {status:?}, default {default:?}, \
         policy {policy:?}, picks {picks:?}"
    )
}

/// The readings of a catalogue entry at a point, as a set: at `None`, an entry of one point,
/// the names of all its `[[reading]]` tables; at `Some(point)`, an entry of several points, the
/// names of the `[[reading]]` tables whose `points` name `point`, so that a reading whose
/// `points` list several points (as `rest` lists every one) is a reading of each, and the
/// file's order of the tables means nothing. A reading of an entry of several points without
/// `points` answers points no registry row names yet (krs/semantics/kore/SCHEMA.md 2.4: a
/// `points` name is a registered point), so it is a reading of none of the registered points. A
/// mirrored reading left untagged by mistake still fails: the mirror's readings must equal this
/// set ([`every_default_and_pick_is_a_reading_of_its_entry`]).
fn readings_at<'a>(
    entry: &'a toml::Table,
    point: Option<&str>,
) -> std::collections::BTreeSet<&'a str> {
    let tables = entry
        .get("reading")
        .map(|readings| readings.as_array().expect("[[reading]] tables"))
        .map(Vec::as_slice)
        .unwrap_or_default();
    tables
        .iter()
        .map(|reading| reading.as_table().expect("a [[reading]] table"))
        .filter(|table| {
            let Some(point) = point else { return true };
            let name = string(table, "name");
            let Some(points) = table.get("points") else {
                return false;
            };
            points
                .as_array()
                .unwrap_or_else(|| panic!("{name:?}: points is an array"))
                .iter()
                .any(|named| named.as_str().expect("a point is a string") == point)
        })
        .map(|table| string(table, "name").expect("a reading has a name"))
        .collect()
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
        // A frontend row is no parameter the backend reads (registry_rows::FRONTEND_ROWS,
        // checked by the_frontend_rows_are_registry_rows_the_backend_has_no_kore_of).
        .filter(|table| {
            !string(table.as_table().expect("a [[parameter]] table"), "name")
                .is_some_and(is_frontend_row)
        })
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
                    string(table, "point"),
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
            let (entry, point) = (Some(parameter.entry), parameter.point);
            let fields = match &parameter.choice {
                Choice::Default(default) => {
                    row(entry, point, Some("decided"), Some(default), None, &[])
                }
                Choice::Policy { name, picks } => {
                    row(entry, point, Some("decided"), None, Some(name), picks)
                }
                Choice::Undecided => row(entry, point, Some("undecided"), None, None, &[]),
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

/// Each frontend row (`registry_rows::FRONTEND_ROWS`, krust's explicit list, whose source is
/// KRS's `krs/semantics/kore/FRONTEND-TESTS.toml`, not on main yet) is a row of the registry
/// file with the entry the list states, once; its entry's text is one kompile rejects
/// (`[text] kompile = "rejects"`), so no KORE of kompile's reaches a backend at the point; its
/// decided default is one of the entry's readings; and no parameter of `PARAMETERS` is the row
/// or shares its entry. A registry row that is a backend parameter fails here as a frontend
/// row: the contrast is `rule-owise-beside-priority`, whose entry's text kompile accepts.
#[test]
fn the_frontend_rows_are_registry_rows_the_backend_has_no_kore_of() {
    let registry = read_toml(&repository().join("kcore/open-points.toml"));
    let tables: Vec<&toml::Table> = registry["parameter"]
        .as_array()
        .expect("[[parameter]] tables")
        .iter()
        .map(|table| table.as_table().expect("a [[parameter]] table"))
        .collect();
    // The problems of `name` with `entry` as a frontend row.
    let problems = |name: &str, entry: &str| {
        let mut problems = Vec::new();
        let rows: Vec<&&toml::Table> = tables
            .iter()
            .filter(|table| string(table, "name") == Some(name))
            .collect();
        let [table] = rows.as_slice() else {
            return vec![format!("{name}: {} registry rows, not one", rows.len())];
        };
        if string(table, "entry") != Some(entry) {
            problems.push(format!("{name}: the registry's entry is not {entry}"));
        }
        let directory = entry.strip_prefix("kk:").expect("an entry is kk:<dir>");
        let catalogue = read_toml(
            &repository()
                .join("krs/semantics/kore/texts")
                .join(directory)
                .join("entry.toml"),
        );
        let kompile = catalogue
            .get("text")
            .and_then(toml::Value::as_table)
            .and_then(|text| string(text, "kompile"));
        if kompile != Some("rejects") {
            problems.push(format!("{name}: kompile {kompile:?} the text of {entry}"));
        }
        match string(table, "default") {
            Some(default) if readings_at(&catalogue, None).contains(default) => {}
            default => problems.push(format!("{name}: default {default:?} is no reading")),
        }
        if PARAMETERS
            .iter()
            .any(|parameter| parameter.name == name || parameter.entry == entry)
        {
            problems.push(format!("{name}: a backend parameter"));
        }
        problems
    };
    for row in FRONTEND_ROWS {
        assert_eq!(problems(row.name, row.entry), Vec::<String>::new());
    }
    let contrast = problems(
        "rule-owise-beside-priority",
        "kk:t424-rewrite-owise-beside-another-priority",
    );
    assert!(
        contrast.iter().any(|problem| problem.contains("kompile"))
            && contrast
                .iter()
                .any(|problem| problem.ends_with("a backend parameter")),
        "{contrast:?}"
    );
}

/// Every decided default and every policy pick is one of the readings of the parameter's
/// catalogue entry at its point ([`readings_at`]), and the mirror's readings are exactly those
/// names, compared as sets, each once.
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
        let readings = readings_at(&entry, parameter.point);
        let mirrored: std::collections::BTreeSet<&str> =
            parameter.readings.iter().copied().collect();
        assert_eq!(
            mirrored.len(),
            parameter.readings.len(),
            "{}: a reading is mirrored twice in {:?}",
            parameter.name,
            parameter.readings
        );
        assert_eq!(
            mirrored, readings,
            "{}: the readings of {} at point {:?}",
            parameter.name, parameter.entry, parameter.point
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

/// The readings of an entry of two points, at each point and at none: a point's readings are
/// those whose `points` name it, whatever the file's order; a reading listing both points is a
/// reading of each; and a reading listing only the other point is not one of this point's.
#[test]
fn a_point_takes_the_readings_whose_points_name_it() {
    let entry: toml::Table = r#"
[[reading]]
name = "neg-flips"
points = ["neg-special"]

[[reading]]
name = "abs-keeps"
points = ["abs-special"]

[[reading]]
name = "rest"
points = ["neg-special", "abs-special"]

[[reading]]
name = "abs-clears"
points = ["abs-special"]
"#
    .parse()
    .expect("the fixture is TOML");
    let set = |names: &[&'static str]| names.iter().copied().collect();
    assert_eq!(
        readings_at(&entry, Some("abs-special")),
        set(&["abs-clears", "abs-keeps", "rest"])
    );
    assert_eq!(
        readings_at(&entry, Some("neg-special")),
        set(&["neg-flips", "rest"])
    );
    assert!(!readings_at(&entry, Some("neg-special")).contains("abs-keeps"));
    assert!(readings_at(&entry, Some("no-such-point")).is_empty());
    assert_eq!(
        readings_at(&entry, None),
        set(&["abs-clears", "abs-keeps", "neg-flips", "rest"])
    );
}

/// A reading of an entry of several points without `points` answers a point no registry row
/// names yet, so it is a reading of no registered point; the tagged reading beside it, the
/// contrast, is still the point's.
#[test]
fn a_reading_without_points_belongs_to_no_registered_point() {
    let entry: toml::Table = r#"
[[reading]]
name = "neg-flips"
points = ["neg-special"]

[[reading]]
name = "signed-limits"
"#
    .parse()
    .expect("the fixture is TOML");
    let at_point = readings_at(&entry, Some("neg-special"));
    assert!(!at_point.contains("signed-limits"), "{at_point:?}");
    assert_eq!(at_point, ["neg-flips"].into_iter().collect());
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

/// `registry-pending-rows.json`, `PENDING_ROWS` as data for readers that do not read Rust (KRS's
/// `check.py`), is exactly `PENDING_ROWS`: the same names and points, in the same order.
#[test]
fn the_pending_rows_file_is_exactly_pending_rows() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("registry-pending-rows.json");
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    let value: serde_json::Value =
        serde_json::from_str(&text).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    let entries = value
        .as_array()
        .unwrap_or_else(|| panic!("{} is a JSON array", path.display()));
    let file: Vec<(String, String)> = entries
        .iter()
        .map(|entry| {
            let object = entry
                .as_object()
                .unwrap_or_else(|| panic!("{} holds objects: {entry}", path.display()));
            assert_eq!(
                object.len(),
                2,
                "{}: an entry has exactly the keys name and point: {entry}",
                path.display()
            );
            let field = |key: &str| {
                object
                    .get(key)
                    .and_then(serde_json::Value::as_str)
                    .unwrap_or_else(|| panic!("{}: {key} is a string: {entry}", path.display()))
                    .to_owned()
            };
            (field("name"), field("point"))
        })
        .collect();
    let expected: Vec<(String, String)> = PENDING_ROWS
        .iter()
        .map(|pending| (pending.name.to_owned(), pending.point.to_owned()))
        .collect();
    assert_eq!(
        file,
        expected,
        "{} differs from registry_rows::PENDING_ROWS: regenerate the file from PENDING_ROWS (an array of {{\"name\", \"point\"}} objects in PENDING_ROWS' order)",
        path.display()
    );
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

/// The rows no disposition fits yet (`registry_rows::BLOCKED`), pinned: the list shrinks as
/// krust's behaviour is changed to conform to a ruling, and never grows for new behaviour; an
/// entry recording behaviour already on main names its fixing branch. A new entry needs this
/// test changed too.
#[test]
fn the_blocked_rows_are_exactly_the_known_ones() {
    let blocked: Vec<&str> = BLOCKED.iter().map(|entry| entry.row).collect();
    assert_eq!(
        blocked,
        [
            "overload-uncovered-arguments",
            // Recorded nowhere on main; ticket krust-ctor-value-count-load-reading.
            "constructor-term-value-count",
            // Recorded nowhere on main, found by the follows audit; the first two share ticket
            // krust-ctor-value-count-load-reading, the last two are krust-start-counter-reading
            // and krust-hookless-dv-reading.
            "constructor-attribute-meaning",
            "functional-attribute-meaning",
            "start-counter",
            "hookless-token-literal",
            // Recorded nowhere on main, exposed by KK-REG releases 1-3 and 5.
            // Ticket krust-float-infinity-order.
            "float-infinity-token-order",
            "float-isinfinite-at-infinity-tokens",
            // Ticket krust-float-zero-literal-sign.
            "float-zero-literal-sign",
            // Ticket krust-bytes-latin1-map.
            "bytes-string-char-map",
            // Ticket krust-ctor-value-count-load-reading.
            "k-sequence-freeness",
            // Ticket krust-hookless-dv-reading.
            "hookless-token-beyond-regex",
            // Ticket krust-overload-resolve; the last row is undecided.
            "overload-covered-arguments",
            "constructor-overloading-function",
            "overloading-constructor-in-left-side",
            // Ticket krust-ctor-value-count-load-reading.
            "sequence-functional-under-user-predicate-equation",
            // Ticket krust-bytes-pad-fewest.
            "bytes-pad-added-length",
        ]
    );
}
