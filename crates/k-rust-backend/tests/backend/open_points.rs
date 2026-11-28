//! `open_point::PARAMETERS` is the Rust mirror of KCore's registry, `kcore/open-points.toml`:
//! each parameter's name, entry, point, choice, kind and columns; every default and policy pick
//! is one of its entry's `[[reading]]` names at its point
//! (`krs/semantics/kore/texts/<dir>/entry.toml`), but a departure's default `rest`, which needs
//! none; and no name is a catalogue id. The files are read as plain TOML.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use k_rust_backend::open_point::{Choice, Column, PARAMETERS, Parameter, RowKind};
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

/// A departure row's `columns`, each column its keys and their string values, in key order, so
/// that the order the registry writes a column's keys in means nothing and a key only one side
/// has is a difference.
type Columns = Vec<BTreeMap<String, String>>;

/// One registry row as the fields the mirror carries: entry, point, status, default, policy,
/// picks, kind and columns. A row with no `point` is an entry of one point's, `None`; a row
/// with no `kind` and no `columns` is a choice among the entry's readings.
#[derive(Debug, PartialEq)]
struct Row<'a> {
    entry: Option<&'a str>,
    point: Option<&'a str>,
    status: Option<&'a str>,
    default: Option<&'a str>,
    policy: Option<&'a str>,
    picks: Vec<&'a str>,
    kind: Option<&'a str>,
    columns: Option<Columns>,
}

/// The row a `[[parameter]]` table of the registry states.
fn registry_row(table: &toml::Table) -> Row<'_> {
    let picks = table
        .get("picks")
        .map(|picks| {
            picks
                .as_array()
                .expect("picks is an array")
                .iter()
                .map(|pick| pick.as_str().expect("a pick is a string"))
                .collect()
        })
        .unwrap_or_default();
    let columns = table.get("columns").map(|columns| {
        columns
            .as_array()
            .expect("columns is an array")
            .iter()
            .map(|column| {
                column
                    .as_table()
                    .expect("a column is a table")
                    .iter()
                    .map(|(key, value)| {
                        let value = value
                            .as_str()
                            .unwrap_or_else(|| panic!("a column's {key} is a string: {value:?}"));
                        (key.clone(), value.to_owned())
                    })
                    .collect()
            })
            .collect()
    });
    Row {
        entry: string(table, "entry"),
        point: string(table, "point"),
        status: string(table, "status"),
        default: string(table, "default"),
        policy: string(table, "policy"),
        picks,
        kind: string(table, "kind"),
        columns,
    }
}

/// The row a mirrored parameter states, in the registry's terms.
fn mirrored_row(parameter: &Parameter) -> Row<'static> {
    let (status, default, policy, picks) = match &parameter.choice {
        Choice::Default(default) => (Some("decided"), Some(*default), None, Vec::new()),
        Choice::Policy { name, picks } => (Some("decided"), None, Some(*name), picks.to_vec()),
        Choice::Undecided => (Some("undecided"), None, None, Vec::new()),
    };
    let (kind, columns) = match &parameter.kind {
        RowKind::Choice => (None, None),
        RowKind::Departure { columns } => {
            let columns = columns
                .iter()
                .map(|column| {
                    [
                        ("source", Some(column.source)),
                        ("outcome", Some(column.outcome)),
                        ("relation", column.relation),
                        ("evidence", column.evidence),
                        ("mutant", column.mutant),
                    ]
                    .into_iter()
                    .filter_map(|(key, value)| Some((key.to_owned(), value?.to_owned())))
                    .collect()
                })
                .collect();
            (Some("depart"), Some(columns))
        }
    };
    Row {
        entry: Some(parameter.entry),
        point: parameter.point,
        status,
        default,
        policy,
        picks,
        kind,
        columns,
    }
}

/// How `parameters` fails to mirror `registry`, a registry file's TOML, row by row and in
/// order: every row the mirror lacks, every row only the mirror has, and every row whose
/// fields differ; where none of those holds, a different order. Empty where it mirrors it. A
/// frontend row is no parameter the backend reads (`registry_rows::FRONTEND_ROWS`, checked by
/// `the_frontend_rows_are_registry_rows_the_backend_has_no_kore_of`), so it is left out.
fn mirror_problems(registry: &toml::Table, parameters: &[Parameter]) -> Vec<String> {
    let file: Vec<(&str, Row<'_>)> = registry
        .get("parameter")
        .map(|rows| rows.as_array().expect("[[parameter]] tables").as_slice())
        .unwrap_or_default()
        .iter()
        .filter(|table| {
            !string(table.as_table().expect("a [[parameter]] table"), "name")
                .is_some_and(is_frontend_row)
        })
        .map(|table| {
            let table = table.as_table().expect("a [[parameter]] table");
            (
                string(table, "name").expect("a row has a name"),
                registry_row(table),
            )
        })
        .collect();
    let mirror: Vec<(&str, Row<'_>)> = parameters
        .iter()
        .map(|parameter| (parameter.name, mirrored_row(parameter)))
        .collect();
    fn find<'r, 'a>(rows: &'r [(&'a str, Row<'a>)], name: &str) -> Option<&'r Row<'a>> {
        rows.iter()
            .find(|(other, _)| *other == name)
            .map(|(_, fields)| fields)
    }
    fn order<'a>(rows: &[(&'a str, Row<'a>)]) -> Vec<&'a str> {
        rows.iter().map(|(name, _)| *name).collect()
    }
    let mut problems = Vec::new();
    for (name, fields) in &file {
        match find(&mirror, name) {
            None => problems.push(format!("missing from PARAMETERS: {name} ({fields:?})")),
            Some(ours) if ours != fields => {
                problems.push(format!(
                    "{name} differs: registry {fields:?}; PARAMETERS {ours:?}"
                ));
            }
            Some(_) => {}
        }
    }
    for (name, fields) in &mirror {
        if find(&file, name).is_none() {
            problems.push(format!("only in PARAMETERS: {name} ({fields:?})"));
        }
    }
    if problems.is_empty() && order(&file) != order(&mirror) {
        problems.push(format!(
            "order differs: registry {:?}; PARAMETERS {:?}",
            order(&file),
            order(&mirror)
        ));
    }
    problems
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
    let problems = mirror_problems(&read_toml(&path), PARAMETERS);
    assert!(
        problems.is_empty(),
        "PARAMETERS does not mirror {}:\n{}",
        path.display(),
        problems.join("\n")
    );
}

/// Whether `locator`, a column's evidence `path` or `path:line` (a line number from 1), names
/// a file of the repository.
fn evidence_is_a_file(locator: &str) -> bool {
    let (path, line) = match locator.split_once(':') {
        Some((path, line)) => (path, Some(line)),
        None => (locator, None),
    };
    let line_ok = line.is_none_or(|line| {
        !line.starts_with('0') && !line.is_empty() && line.bytes().all(|b| b.is_ascii_digit())
    });
    line_ok && !Path::new(path).is_absolute() && repository().join(path).is_file()
}

/// How `parameter` fails to state the readings of `entry`, its catalogue entry's TOML: a
/// reading mirrored twice, mirrored readings other than the entry's at its point
/// ([`readings_at`]), and a default or policy pick that is none of them. On a departure row
/// ([`RowKind::Departure`]) `rest`, as the default or as a policy's pick, is the decision's
/// reserved outcome, no reading of the entry, and needs none: the registry lets a departure name
/// it where the text gives a value and the decision is rest (at every instance, or at those
/// where the policy picks it). A departure's default or pick that a measured implementation
/// column shows and agrees with ([`Column::shows_and_agrees`]), its evidence an existing file of
/// the repository, needs no reading either: the decision departs from the text to that
/// implementation's value (kk:t142-float-inexact-rounding's `nearest-even`, the llvm column's;
/// kkids.py's `implementation_outcomes`). A row without `kind` has no such outcome, so there
/// `rest` is a reading like any other and must be the entry's.
fn reading_problems(parameter: &Parameter, entry: &toml::Table) -> Vec<String> {
    let mut problems = Vec::new();
    let readings = readings_at(entry, parameter.point);
    let mirrored: std::collections::BTreeSet<&str> = parameter.readings.iter().copied().collect();
    if mirrored.len() != parameter.readings.len() {
        problems.push(format!(
            "{}: a reading is mirrored twice in {:?}",
            parameter.name, parameter.readings
        ));
    }
    if mirrored != readings {
        problems.push(format!(
            "{}: the readings of {} at point {:?} are {readings:?}; PARAMETERS mirrors {mirrored:?}",
            parameter.name, parameter.entry, parameter.point
        ));
    }
    let columns: &[Column] = match parameter.kind {
        RowKind::Departure { columns } => columns,
        RowKind::Choice => &[],
    };
    let departure = matches!(parameter.kind, RowKind::Departure { .. });
    // A departure's alternative no reading names: rest, or one a measured implementation shows
    // and agrees with, on evidence that is a file of the repository.
    let departs_to = |chosen: &str| {
        departure
            && (chosen == "rest"
                || columns.iter().any(|column| {
                    column.shows_and_agrees(chosen)
                        && column.evidence.is_some_and(evidence_is_a_file)
                }))
    };
    let chosen: Vec<&str> = match &parameter.choice {
        Choice::Default(default) => vec![*default],
        Choice::Policy { picks, .. } => picks.to_vec(),
        Choice::Undecided => Vec::new(),
    }
    .into_iter()
    .filter(|chosen| !departs_to(chosen))
    .collect();
    for reading in chosen {
        if !readings.contains(&reading) {
            problems.push(format!(
                "{}: {reading} is not one of {}'s readings {readings:?}",
                parameter.name, parameter.entry
            ));
        }
    }
    problems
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

/// Every parameter's entry is in the catalogue and states the parameter's readings
/// ([`reading_problems`]). A failure lists every parameter's problems, not only the first's.
#[test]
fn every_default_and_pick_is_a_reading_of_its_entry() {
    let mut problems = Vec::new();
    for parameter in PARAMETERS {
        let directory = parameter
            .entry
            .strip_prefix("kk:")
            .unwrap_or_else(|| panic!("{}: an entry is kk:<dir>", parameter.name));
        let path = repository()
            .join("krs/semantics/kore/texts")
            .join(directory)
            .join("entry.toml");
        if !path.exists() {
            problems.push(format!(
                "{}: {} is not in the catalogue",
                parameter.name, parameter.entry
            ));
            continue;
        }
        problems.extend(reading_problems(parameter, &read_toml(&path)));
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// A registry of two rows, a choice and a departure whose default is `rest`, for the mirror's
/// fixture tests ([`fixture_choice`], [`fixture_departure`]).
const FIXTURE_REGISTRY: &str = r#"
[[parameter]]
name = "search-from-start"
entry = "kk:t900-one-point"
default = "from-start"
reason = "A fixture."
status = "decided"

[[parameter]]
name = "search-below-zero"
entry = "kk:t901-two-points"
point = "below-zero"
default = "rest"
reason = "A fixture."
status = "decided"
kind = "depart"
columns = [
  { source = "text", relation = "departs", outcome = "-1", mutant = "below-zero-not-found", evidence = "krs/semantics/kore/texts/t901-two-points/entry.toml" },
  { source = "krust", outcome = "unmeasured" },
]
"#;

const FIXTURE_COLUMNS: &[Column] = &[
    Column {
        source: "text",
        outcome: "-1",
        relation: Some("departs"),
        evidence: Some("krs/semantics/kore/texts/t901-two-points/entry.toml"),
        mutant: Some("below-zero-not-found"),
    },
    Column::unmeasured("krust"),
];

/// [`FIXTURE_REGISTRY`]'s choice row, mirrored.
fn fixture_choice() -> Parameter {
    Parameter {
        name: "search-from-start",
        entry: "kk:t900-one-point",
        point: None,
        readings: &["from-start", "no-value"],
        kind: RowKind::Choice,
        choice: Choice::Default("from-start"),
    }
}

/// [`FIXTURE_REGISTRY`]'s departure row, mirrored.
fn fixture_departure() -> Parameter {
    Parameter {
        name: "search-below-zero",
        entry: "kk:t901-two-points",
        point: Some("below-zero"),
        readings: &["bound-at-or-before"],
        kind: RowKind::Departure {
            columns: FIXTURE_COLUMNS,
        },
        choice: Choice::Default("rest"),
    }
}

fn fixture_registry() -> toml::Table {
    FIXTURE_REGISTRY.parse().expect("the fixture is TOML")
}

/// The contrast: a mirror of both rows, the departure's kind and columns included, has no
/// problem, whatever order the registry writes a column's keys in.
#[test]
fn a_mirror_of_a_choice_and_a_departure_row_has_no_problem() {
    assert_eq!(
        mirror_problems(
            &fixture_registry(),
            &[fixture_choice(), fixture_departure()]
        ),
        Vec::<String>::new()
    );
}

/// A registry row the mirror lacks is named as missing, and nothing else is reported.
#[test]
fn a_registry_row_the_mirror_lacks_is_missing() {
    let problems = mirror_problems(&fixture_registry(), &[fixture_choice()]);
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert!(
        problems[0].starts_with("missing from PARAMETERS: search-below-zero ("),
        "{problems:?}"
    );
}

/// A mirrored row the registry lacks is named as only in the mirror.
#[test]
fn a_mirrored_row_the_registry_lacks_is_only_in_the_mirror() {
    let extra = Parameter {
        name: "search-past-length",
        ..fixture_choice()
    };
    let problems = mirror_problems(
        &fixture_registry(),
        &[fixture_choice(), fixture_departure(), extra],
    );
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert!(
        problems[0].starts_with("only in PARAMETERS: search-past-length ("),
        "{problems:?}"
    );
}

/// A default that differs is a difference of the row, which names both defaults.
#[test]
fn a_differing_default_is_a_differing_row() {
    let departure = Parameter {
        choice: Choice::Default("bound-at-or-before"),
        ..fixture_departure()
    };
    let problems = mirror_problems(&fixture_registry(), &[fixture_choice(), departure]);
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert!(
        problems[0].starts_with("search-below-zero differs: registry ")
            && problems[0].contains(r#"default: Some("rest")"#)
            && problems[0].contains(r#"default: Some("bound-at-or-before")"#),
        "{problems:?}"
    );
}

/// A departure mirrored as a choice differs in its kind and its columns.
#[test]
fn a_departure_mirrored_as_a_choice_is_a_differing_row() {
    let departure = Parameter {
        kind: RowKind::Choice,
        ..fixture_departure()
    };
    let problems = mirror_problems(&fixture_registry(), &[fixture_choice(), departure]);
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert!(
        problems[0].starts_with("search-below-zero differs: registry ")
            && problems[0].contains(r#"kind: Some("depart")"#)
            && problems[0].contains("kind: None, columns: None"),
        "{problems:?}"
    );
}

/// A column that differs in one field, here its mutant, is a difference of the row.
#[test]
fn a_differing_column_is_a_differing_row() {
    const COLUMNS: &[Column] = &[
        Column {
            mutant: Some("below-zero-no-value"),
            ..FIXTURE_COLUMNS[0]
        },
        Column::unmeasured("krust"),
    ];
    let departure = Parameter {
        kind: RowKind::Departure { columns: COLUMNS },
        ..fixture_departure()
    };
    let problems = mirror_problems(&fixture_registry(), &[fixture_choice(), departure]);
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert!(
        problems[0].starts_with("search-below-zero differs: registry ")
            && problems[0].contains("below-zero-not-found")
            && problems[0].contains("below-zero-no-value"),
        "{problems:?}"
    );
}

/// The same rows in another order are reported as an order difference alone.
#[test]
fn the_same_rows_in_another_order_differ_in_order() {
    assert_eq!(
        mirror_problems(
            &fixture_registry(),
            &[fixture_departure(), fixture_choice()]
        ),
        vec![
            r#"order differs: registry ["search-from-start", "search-below-zero"]; PARAMETERS ["search-below-zero", "search-from-start"]"#
                .to_owned()
        ]
    );
}

/// An entry of two points whose readings name `below-zero`, with no `rest` reading.
const FIXTURE_ENTRY: &str = r#"
[[reading]]
name = "bound-at-or-before"
points = ["below-zero", "past-length"]
"#;

/// The contrast: a departure's default `rest` needs no reading of that name.
#[test]
fn a_departure_defaults_to_rest_with_no_rest_reading() {
    let entry: toml::Table = FIXTURE_ENTRY.parse().expect("the fixture is TOML");
    assert_eq!(
        reading_problems(&fixture_departure(), &entry),
        Vec::<String>::new()
    );
}

/// A row of the same shape without `kind` names `rest` as a reading, which the entry lacks.
#[test]
fn a_choice_row_defaulting_to_rest_needs_a_rest_reading() {
    let entry: toml::Table = FIXTURE_ENTRY.parse().expect("the fixture is TOML");
    let choice = Parameter {
        kind: RowKind::Choice,
        ..fixture_departure()
    };
    assert_eq!(
        reading_problems(&choice, &entry),
        vec![
            r#"search-below-zero: rest is not one of kk:t901-two-points's readings {"bound-at-or-before"}"#
                .to_owned()
        ]
    );
}

/// A departure's policy may pick `rest` beside a reading of the entry with no `rest` reading
/// (replace-empty-needle's `description-within-length-else-rest`); the contrast: the same
/// policy on a row without `kind` names `rest` as a reading, which the entry lacks.
#[test]
fn a_departure_policy_may_pick_rest_with_no_rest_reading() {
    let entry: toml::Table = FIXTURE_ENTRY.parse().expect("the fixture is TOML");
    let departure = Parameter {
        choice: Choice::Policy {
            name: "bound-within-else-rest",
            picks: &["bound-at-or-before", "rest"],
        },
        ..fixture_departure()
    };
    assert_eq!(
        reading_problems(&departure, &entry),
        Vec::<String>::new()
    );
    let choice = Parameter {
        kind: RowKind::Choice,
        ..departure
    };
    assert_eq!(
        reading_problems(&choice, &entry),
        vec![
            r#"search-below-zero: rest is not one of kk:t901-two-points's readings {"bound-at-or-before"}"#
                .to_owned()
        ]
    );
}

/// A departure's default other than `rest` is a reading like any other, and must be the entry's.
#[test]
fn a_departure_default_other_than_rest_must_be_a_reading() {
    let entry: toml::Table = FIXTURE_ENTRY.parse().expect("the fixture is TOML");
    let departure = Parameter {
        choice: Choice::Default("below-zero-no-value"),
        ..fixture_departure()
    };
    assert_eq!(
        reading_problems(&departure, &entry),
        vec![
            r#"search-below-zero: below-zero-no-value is not one of kk:t901-two-points's readings {"bound-at-or-before"}"#
                .to_owned()
        ]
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
            // Read where a step uses a constructor's at most one value, not yet at the collection
            // hooks that decide by term identity (SET.in, SET.union, MAP.inclusion, ...; no
            // count rests on it, ruling a8); branch krust-ctor-value-count-recorded.
            "constructor-term-value-count",
            // Recorded nowhere on main, found by the follows audit; the first shares ticket
            // krust-ctor-value-count-load-reading, the last is krust-start-counter-reading
            // (hookless-token-literal, found the same way, is recorded per site). The audit's
            // functional-attribute-meaning is recorded by the load now (`load_readings.rs`).
            "constructor-attribute-meaning",
            "start-counter",
            // Recorded nowhere on main, exposed by KK-REG releases 1-3 and 5.
            // Ticket krust-float-zero-literal-sign.
            "float-zero-literal-sign",
            // Ticket krust-bytes-latin1-map.
            "bytes-string-char-map",
            // Ticket krust-hookless-dv-reading: the frontend's #token lowering.
            "hookless-token-beyond-regex",
            // Ticket krust-bytes-pad-fewest.
            "bytes-pad-added-length",
            // Recorded nowhere on main, exposed by KK-REG releases 6, 7 and 8; each its own
            // ticket, krust-<row>.
            "substitution-variable-position",
            "claim-without-path-attribute",
            "claim-unmentioned-counter",
            "requires-of-several-values-or",
            "requires-predicate-at-bool",
            // Recorded nowhere on main, exposed by KK-REG release 12; ticket
            // krust-constructor-attribute-sites.
            "constructor-terms-finite",
        ]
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
///   which it may take; krust's own column names its pick at the row, which the backend computes
///   as an infinity (the `FLOAT` hooks' and the term layer's tests).
#[test]
fn every_sense_of_float_literal_above_range_is_a_value() {
    const ROW: &str = "float-literal-above-range";
    let registry = read_toml(&repository().join("kcore/open-points.toml"));
    let row = registry["parameter"]
        .as_array()
        .expect("[[parameter]] tables")
        .iter()
        .map(|row| row.as_table().expect("a [[parameter]] table"))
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
            let mutant = string(column, "mutant");
            let pick = mutant.is_some_and(|mutant| {
                Parameter::named(ROW).is_some_and(|parameter| parameter.krust_pick(mutant))
            });
            if !pick {
                problems.push(format!(
                    "{ROW}: krust's column ({mutant:?}) is no pick the backend takes there"
                ));
            }
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}
