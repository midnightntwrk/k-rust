//! `open_point::PARAMETERS` is generated at build time from KCore's registry,
//! `kcore/open-points.toml`, and the catalogue's entries (`krs/semantics/kore/texts/<dir>/entry.toml`;
//! the crate's `build.rs`), so krust carries no copy of the registry to hold equal to it. These
//! tests hold the generated rows and krust's own lists to the files: the rows are the registry's
//! but the frontend rows, in its order; every default and policy pick is one of its entry's
//! readings at its point, but a departure's, which may name `rest` or an implementation's value;
//! the frontend and pending rows are what their lists say; and no name is a catalogue id. That
//! the rows, readings and policies krust's code names are a row's is checked in `open_point`, at
//! compile time (`OpenPoint::at`, the one constructor of a point, and `ParameterReading::at`, in
//! a named constant wherever a reading is named by constants), and by the module's tests.
//! The files are read as plain TOML.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use k_rust_backend::open_point::{Choice, PARAMETERS, Parameter, RowKind};
use k_rust_backend::registry_rows::{FRONTEND_ROWS, PENDING_ROWS, is_frontend_row};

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

/// The readings of a catalogue entry at a point, as a set: at `None`, an entry of one point,
/// the names of all its `[[reading]]` tables; at `Some(point)`, an entry of several points, the
/// names of the `[[reading]]` tables whose `points` name `point`, so that a reading whose
/// `points` list several points (as `rest` lists every one) is a reading of each, and the
/// file's order of the tables means nothing. A reading of an entry of several points without
/// `points` answers points no registry row names yet (krs/semantics/kore/SCHEMA.md 2.4: a
/// `points` name is a registered point), so it is a reading of none of the registered points.
/// The build script reads a row's readings by the same rule.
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

/// The registry file's rows, in order.
fn registry_tables() -> Vec<toml::Table> {
    let registry = read_toml(&repository().join("kcore/open-points.toml"));
    registry["parameter"]
        .as_array()
        .expect("[[parameter]] tables")
        .iter()
        .map(|table| table.as_table().expect("a [[parameter]] table").clone())
        .collect()
}

/// The generated rows are the registry file's rows but the frontend rows, in its order, each
/// with the row's entry and point, and the readings of that entry at that point.
#[test]
fn the_parameters_are_the_registry_rows_but_the_frontend_rows() {
    let rows: Vec<toml::Table> = registry_tables()
        .into_iter()
        .filter(|table| !string(table, "name").is_some_and(is_frontend_row))
        .collect();
    let names: Vec<&str> = rows
        .iter()
        .map(|table| string(table, "name").expect("a row has a name"))
        .collect();
    let generated: Vec<&str> = PARAMETERS.iter().map(|parameter| parameter.name).collect();
    assert_eq!(generated, names);
    for (parameter, row) in PARAMETERS.iter().zip(&rows) {
        assert_eq!(
            Some(parameter.entry),
            string(row, "entry"),
            "{}",
            parameter.name
        );
        assert_eq!(parameter.point, string(row, "point"), "{}", parameter.name);
        let directory = parameter
            .entry
            .strip_prefix("kk:")
            .expect("an entry is kk:<dir>");
        let entry = read_toml(
            &repository()
                .join("krs/semantics/kore/texts")
                .join(directory)
                .join("entry.toml"),
        );
        let readings: std::collections::BTreeSet<&str> =
            parameter.readings.iter().copied().collect();
        assert_eq!(
            readings.len(),
            parameter.readings.len(),
            "{}",
            parameter.name
        );
        assert_eq!(
            readings,
            readings_at(&entry, parameter.point),
            "{}",
            parameter.name
        );
    }
}

/// Every default and policy pick is one of its entry's readings at its point, but on a
/// departure row ([`RowKind::Departure`]), whose default or pick may be `rest`, the decision's
/// reserved outcome, or a value a measured implementation shows and agrees with (the registry's
/// checker holds a departure to that). A failure lists every row's problem.
#[test]
fn every_default_and_pick_is_a_reading_of_its_entry_but_a_departures() {
    let mut problems = Vec::new();
    for parameter in PARAMETERS {
        if matches!(parameter.kind, RowKind::Departure { .. }) {
            continue;
        }
        let chosen: Vec<&str> = match &parameter.choice {
            Choice::Default(default) => vec![*default],
            Choice::Policy { picks, .. } => picks.to_vec(),
            Choice::Undecided => Vec::new(),
        };
        for reading in chosen {
            if !parameter.readings.contains(&reading) {
                problems.push(format!(
                    "{}: {reading} is not one of {}'s readings {:?}",
                    parameter.name, parameter.entry, parameter.readings
                ));
            }
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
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
    let tables = registry_tables();
    // The problems of `name` with `entry` as a frontend row.
    let problems = |name: &str, entry: &str| {
        let mut problems = Vec::new();
        let rows: Vec<&toml::Table> = tables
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
    registry_tables()
        .iter()
        .map(|table| string(table, "name").expect("a row has a name").to_owned())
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

/// kink's condition at `float-literal-above-range` (a8, 2026-11-28; `docs/compatibility.md`,
/// Domain values): krust treats a Float literal above range as defined, a term that denotes a
/// value, which is sound only while every sense of the row gives such a literal a value. The
/// senses are the row's readings, read from its entry's `[[reading]]` tables at its point, and
/// its measured columns. Each is checked to be a value, not to be one of a list of senses known
/// today (MAX, +Infinity, a finite value outside the format), so a sense KCore adds is checked by
/// what it is:
/// - a reading: its catalogue value class at the row's point is `some` (each interpretation
///   names a value), not `none`, `some-or-none` or `not-a-value`, and the row's default is one
///   of them;
/// - a column: an unmeasured one is no sense; a measured one whose mutant names a reading of the
///   entry takes that reading's class; any other is an implementation's outcome, which the
///   registry gives no class, so it is read by the registry's spellings of a sense with no value
///   (the reserved `rest`, `no-value`, no value, `\bottom`, an abort, a throw or a refusal), none of
///   which it may take; krust's own column either names its pick at a row that gives `rest`, or,
///   since KCore's rel51 decided the default `overflow-to-infinity`, names none and agrees with
///   that default, which the backend computes as an infinity and records as no pick (the `FLOAT`
///   hooks' and the term layer's tests).
#[test]
fn every_sense_of_float_literal_above_range_is_a_value() {
    const ROW: &str = "float-literal-above-range";
    let tables = registry_tables();
    let row = tables
        .iter()
        .find(|row| string(row, "name") == Some(ROW))
        .unwrap_or_else(|| panic!("{ROW} is a registry row"));
    let point = string(row, "point").expect("the row decides one point of its entry");
    let directory = string(row, "entry")
        .and_then(|entry| entry.strip_prefix("kk:"))
        .expect("an entry is kk:<dir>");
    let entry = read_toml(
        &repository()
            .join("krs/semantics/kore/texts")
            .join(directory)
            .join("entry.toml"),
    );
    let mut problems = Vec::new();
    // Each reading at the point, with its value class there.
    let classes: BTreeMap<&str, Option<&str>> = readings_at(&entry, Some(point))
        .into_iter()
        .map(|name| {
            let table = entry["reading"]
                .as_array()
                .expect("[[reading]] tables")
                .iter()
                .map(|reading| reading.as_table().expect("a [[reading]] table"))
                .find(|reading| string(reading, "name") == Some(name))
                .expect("a reading readings_at named");
            let class = table
                .get("value")
                .and_then(|value| value.get(point))
                .and_then(toml::Value::as_str);
            (name, class)
        })
        .collect();
    if classes.is_empty() {
        problems.push(format!("{ROW}: its entry has no reading at {point}"));
    }
    for (name, class) in &classes {
        if *class != Some("some") {
            problems.push(format!(
                "{ROW}: reading {name} has value class {class:?} at {point}, not some"
            ));
        }
    }
    match string(row, "default") {
        Some(default) if classes.contains_key(default) => {}
        default => problems.push(format!(
            "{ROW}: the default {default:?} is no reading of its entry at {point}, whose sense \
             names no value class"
        )),
    }
    let no_value = |text: &str| {
        let text = text.to_ascii_lowercase();
        text == "rest"
            || text.starts_with("rest:")
            || [
                "no-value",
                "no value",
                "bottom",
                "undefined",
                "abort",
                "throw",
                "refuse",
                "refusal",
            ]
            .iter()
            .any(|spelling| text.contains(spelling))
    };
    let columns = row
        .get("columns")
        .and_then(toml::Value::as_array)
        .expect("a departure row's columns");
    for column in columns {
        let column = column.as_table().expect("a column table");
        let source = string(column, "source").expect("a column's source");
        let outcome = string(column, "outcome").expect("a column's outcome");
        if outcome == "unmeasured" {
            continue;
        }
        match string(column, "mutant") {
            Some(mutant) => match classes.get(mutant) {
                Some(class) if *class != Some("some") => problems.push(format!(
                    "{ROW}: the {source} column's {mutant} is a reading of class {class:?}"
                )),
                Some(_) => {}
                None if no_value(mutant) || no_value(outcome) => problems.push(format!(
                    "{ROW}: the {source} column's {mutant} ({outcome}) is a sense with no value"
                )),
                None => {}
            },
            // A column without a mutant agrees with the decision or leaves it unsettled: its
            // sense is the readings' (above), unless its outcome itself names no value.
            None if source != "text" && no_value(outcome) => problems.push(format!(
                "{ROW}: the {source} column's outcome ({outcome}) is a sense with no value"
            )),
            None => {}
        }
        if source == "krust" {
            let parameter = Parameter::named(ROW).expect("a registry row");
            match string(column, "mutant") {
                // A column naming a mutant names krust's pick at a row that gives `rest`.
                Some(mutant) => {
                    if !parameter.krust_pick(mutant) {
                        problems.push(format!(
                            "{ROW}: krust's column ({mutant}) is no pick the backend takes there"
                        ));
                    }
                }
                // A column naming none agrees with the decided default (KCore's rel51): krust
                // computes the default's value, which is no pick of its own.
                None => {
                    let agrees = string(column, "relation") == Some("agrees");
                    let default = string(row, "default");
                    if !agrees || default.is_some_and(|default| parameter.krust_pick(default)) {
                        problems.push(format!(
                            "{ROW}: krust's column names no pick, so it must agree with the \
                             decided default {default:?}, which krust computes as no pick"
                        ));
                    }
                }
            }
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}
