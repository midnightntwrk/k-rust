//! `open_point::PARAMETERS` is generated at build time from KCore's registry,
//! `kcore/open-points.toml`, and the catalogue's entries (`krs/semantics/kore/texts/<dir>/entry.toml`;
//! the crate's `build.rs`), so krust carries no copy of the registry to hold equal to it. These
//! tests hold the generated rows and krust's own lists to the files: the rows are the registry's
//! but the frontend rows, in its order; every default and policy pick is one of its entry's
//! readings at its point, `rest` included, on a departure as on any row; the frontend and
//! pending rows are what their lists say; and no name is a catalogue id. That
//! the rows, readings and policies krust's code names are a row's is checked in `open_point`, at
//! compile time (`OpenPoint::at`, the one constructor of a point, and `ParameterReading::at`, in
//! a named constant wherever a reading is named by constants), and by the module's tests.
//! The files are read as plain TOML.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::open_point::{
    Choice, FRONTEND_PARAMETERS, NamedReadingError, NamedReadings, PARAMETERS, Parameter,
    ParameterReading, ReadingMode,
};
use k_rust_backend::rewrite::{ExecutionOptions, HaltReason, IndeterminateReason, Pattern};
use k_rust_backend::simplify::SimplificationError;
use k_rust_backend::term::Term;
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;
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

/// Every default and policy pick is one of its entry's readings at its point, `rest` as any
/// other, on a departure row as on any row (kcore/open-points.toml's header; a8, 2026-11-30).
/// The build script fails on a row that breaks this (`build/registry.rs`); this test holds the
/// generated table to it. A failure lists every row's problem.
#[test]
fn every_default_and_pick_is_a_reading_of_its_entry() {
    let mut problems = Vec::new();
    for parameter in PARAMETERS {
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
/// decided default is one of the entry's readings; no parameter of `PARAMETERS` is the row or
/// shares its entry, so no point constant names it (`OpenPoint::at`) and no step resolves it
/// (`Parameter::named`); and `FRONTEND_PARAMETERS` holds it with that entry and default, the
/// row a KORE list of readings may carry (`Parameter::listed`). A registry row that is a backend
/// parameter fails here as a frontend row: the contrast is `rule-owise-beside-priority`, whose
/// entry's text kompile accepts. What the backend does with a listed reading of one is
/// [`a_frontend_rows_listed_reading_is_asked_recorded_and_granted_and_decides_nothing`]'s.
#[test]
fn the_frontend_rows_are_listed_readings_no_step_resolves() {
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
        let default = string(table, "default");
        match default {
            Some(default) if readings_at(&catalogue, None).contains(default) => {}
            default => problems.push(format!("{name}: default {default:?} is no reading")),
        }
        if PARAMETERS
            .iter()
            .any(|parameter| parameter.name == name || parameter.entry == entry)
            || Parameter::named(name).is_some()
        {
            problems.push(format!("{name}: a backend parameter"));
        }
        let listed = FRONTEND_PARAMETERS
            .iter()
            .filter(|row| row.name == name)
            .collect::<Vec<_>>();
        match listed.as_slice() {
            [row]
                if row.entry == entry
                    && matches!(row.choice, Choice::Default(chosen) if Some(chosen) == default)
                    && Parameter::listed(name) == Some(*row) => {}
            rows => problems.push(format!("{name}: {} listed rows, not this one", rows.len())),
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

/// A rewrite axiom `a() => b()`, listing `listed` as its `kRustAxiomReadings` when given.
fn listing_definition(listed: Option<(&str, &str)>) -> BackendDefinition {
    let list = listed.map_or_else(String::new, |(parameter, reading)| {
        format!(r#", kRustAxiomReadings{{}}("{parameter}", "{reading}")"#)
    });
    let source = format!(
        r#"[]
module MAIN
  sort SortS{{}} []
  symbol a{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol b{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  axiom{{}} \rewrites{{SortS{{}}}}(
      \and{{SortS{{}}}}(a{{}}(), \top{{SortS{{}}}}()),
      \and{{SortS{{}}}}(b{{}}(), \top{{SortS{{}}}}())
  ) [label{{}}("listing"){list}]
endmodule []
"#
    );
    let syntax = parse_definition(&source).expect("the definition parses");
    BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
}

/// The one leaf of a run of `definition` from `initial`, in `mode`, under `named`, its start
/// resting on `start`: its term, whether it stopped at the point of `stopped`, and its readings.
fn listing_run(
    definition: &BackendDefinition,
    initial: &str,
    mode: ReadingMode,
    named: &NamedReadings,
    start: &[ParameterReading],
    stopped: &str,
) -> (Term, bool, Vec<ParameterReading>) {
    let leaves = k_rust_backend::rewrite::execute_with_solver(
        definition,
        Pattern {
            term: internal_term(definition, initial),
            constraints: Vec::new(),
        },
        ExecutionOptions {
            reading_mode: mode,
            named_readings: named.clone(),
            start_readings: start.to_vec(),
            ..ExecutionOptions::default()
        },
        &k_rust_backend::smt::NoSolver,
    )
    .leaves;
    let [leaf] = leaves.as_slice() else {
        panic!("one leaf: {leaves:#?}");
    };
    // A step stops at the point as indeterminate, a start before any step as a simplification.
    let at_point = match &leaf.halt_reason {
        HaltReason::Indeterminate(IndeterminateReason::OpenPoint { point, .. })
        | HaltReason::Simplification(SimplificationError::OpenPoint { point, .. }) => {
            point.parameter_name() == stopped
        }
        _ => false,
    };
    (leaf.pattern.term.clone(), at_point, leaf.readings())
}

/// a8's ruling (A) on the frontend rows: a frontend row's reading, taken by the frontend's
/// kompile-time parse, is carried in the KORE's lists, and the backend asks, records, stops at
/// and grants it as any listed reading, where the listing axiom applies or the listing start is
/// taken, and decides nothing by it. For each frontend row and its default, on a rewrite axiom
/// `a() => b()` listing it: a default-mode run steps to `b()` and records it; a strict run stops
/// at `a()` at the row's point, taking nothing; a strict run granted the default's id steps to
/// `b()` and records it; and the id of any other reading of the row is refused, since no code
/// path parses by it. The axiom without the list steps to the same `b()` in either mode and
/// records nothing, so no behaviour rests on which reading is listed. A start resting on the
/// reading (`ExecutionOptions::start_readings`) is recorded by a default-mode run and stops a
/// strict one at the start, as the listing axiom does. The end `b()`, a `functional{}()`
/// constructor the rule wrote, rests on its count (T400-END): a default-mode run records the
/// pair `one-value` and `functional-axiom` there beside the row's reading ([`ended`]), and a
/// strict run that reaches it stops there, at the end, at no frontend row's point.
#[test]
fn a_frontend_rows_listed_reading_is_asked_recorded_and_granted_and_decides_nothing() {
    // `readings` beside the end's pair, in the order a leaf lists them (by parameter).
    let ended = |readings: &[ParameterReading]| {
        let mut all = readings.to_vec();
        all.extend([crate::support::ONE_VALUE, crate::support::FUNCTIONAL_AXIOM]);
        all.sort_by_key(|reading| (reading.parameter, reading.reading));
        all
    };
    let none = NamedReadings::default();
    let plain = listing_definition(None);
    let a = internal_term(&plain, "a{}()");
    let b = internal_term(&plain, "b{}()");
    for row in FRONTEND_PARAMETERS {
        let Choice::Default(default) = row.choice else {
            panic!("{}: a frontend row's choice is a default", row.name);
        };
        let reading = ParameterReading {
            parameter: row.name,
            reading: default,
        };
        let listing = listing_definition(Some((row.name, default)));
        let granted = NamedReadings::from_ids(&[row.reading_id(default)]).expect("granted");
        let run = |definition, mode, named: &NamedReadings, start: &[ParameterReading]| {
            listing_run(definition, "a{}()", mode, named, start, row.name)
        };
        assert_eq!(
            run(&listing, ReadingMode::Default, &none, &[]),
            (b.clone(), false, ended(&[reading])),
            "{}: default",
            row.name
        );
        assert_eq!(
            run(&listing, ReadingMode::Strict, &none, &[]),
            (a.clone(), true, Vec::new()),
            "{}: strict",
            row.name
        );
        assert_eq!(
            run(&listing, ReadingMode::Strict, &granted, &[]),
            (b.clone(), false, vec![reading]),
            "{}: granted",
            row.name
        );
        for (mode, readings) in [
            (ReadingMode::Default, ended(&[])),
            (ReadingMode::Strict, Vec::new()),
        ] {
            assert_eq!(
                run(&plain, mode, &none, &[]),
                (b.clone(), false, readings),
                "{}: {mode:?} without the list",
                row.name
            );
        }
        assert_eq!(
            run(&plain, ReadingMode::Default, &none, &[reading]),
            (b.clone(), false, ended(&[reading])),
            "{}: a start resting on it, default",
            row.name
        );
        assert_eq!(
            run(&plain, ReadingMode::Strict, &none, &[reading]),
            (a.clone(), true, Vec::new()),
            "{}: a start resting on it, strict",
            row.name
        );
        for other in row.readings.iter().filter(|other| **other != default) {
            assert!(
                matches!(
                    NamedReadings::from_ids(&[row.reading_id(other)]),
                    Err(NamedReadingError::NoCodePath { .. })
                ),
                "{}: {other} is refused",
                row.name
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
