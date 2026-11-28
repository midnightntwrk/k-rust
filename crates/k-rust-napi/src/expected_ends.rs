//! The expected ends of a catalogue entry, read from its `entry.toml`: the strict end,
//! `[ruling.kore.end]`, and where one is stated beside an open end, the default-mode end,
//! `[ruling.kore.default_end]` (`krs/semantics/kore/SCHEMA.md` 2.3). An entry that states no
//! `[ruling.kore.end]` has no expected end, which is told apart from every stated end, the empty
//! one (`finals = []`) included.
//!
//! The same reader reads the ends a native control states in its `end.toml`
//! (`krs/semantics/kore/native/README.md`, "Controls"): its `[[end]]` blocks, each an end of the
//! same forms under the hypotheses its optional `readings` key names, one block strict; a caller
//! names a set of hypotheses and gets the block under that set.
//!
//! The module uses no Node-API item, so `tests/expected_ends.rs` compiles it on its own: this
//! crate's library has no test harness (its code links against Node's symbols).

use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

use k_rust::kore::{
    ast::Pattern, json as kore_json, printer::Printer as KorePrinter, validity::pattern_from_text,
};
use serde::Serialize;
use serde_json::{json, value::RawValue};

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
    /// the other forms. It is `patterns.len()`.
    pub finals: usize,
    /// The patterns of a `finals` end in written order, each as k-rust's KORE parser reads it;
    /// none for the other forms.
    pub patterns: Vec<Pattern>,
}

const END: &str = "[ruling.kore.end]";
const DEFAULT_END: &str = "[ruling.kore.default_end]";

/// The expected ends of the entry in `entry_dir`, as the JSON `expected_ends` gives: `null` where
/// the entry states no end, else the list of its ends.
pub fn read_entry_dir(entry_dir: &Path) -> Result<String, String> {
    let entry = entry_dir.display().to_string();
    let text = std::fs::read_to_string(entry_dir.join("entry.toml"))
        .map_err(|error| format!("{entry}: cannot read entry.toml: {error}"))?;
    to_json(expected_ends(&entry, &text)?.as_deref())
}

/// The expected ends that the `entry.toml` text `text` states: `None` where it states no
/// `[ruling.kore.end]`; otherwise the strict end, then the default-mode end where one is stated.
/// `entry` names the entry in errors.
pub fn expected_ends(entry: &str, text: &str) -> Result<Option<Vec<ExpectedEnd>>, String> {
    let root: toml::Table = text
        .parse()
        .map_err(|error| format!("{entry}: entry.toml is not valid TOML: {error}"))?;
    let Some(kore) = subtable(entry, &root, "ruling", "[ruling]")?
        .map(|ruling| subtable(entry, ruling, "kore", "[ruling.kore]"))
        .transpose()?
        .flatten()
    else {
        return Ok(None);
    };
    let end = subtable(entry, kore, "end", END)?;
    let default_end = subtable(entry, kore, "default_end", DEFAULT_END)?;
    let Some(end) = end else {
        if default_end.is_some() {
            return Err(format!("{entry}: {DEFAULT_END} stands with no {END}"));
        }
        return Ok(None);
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
    Ok(Some(ends))
}

/// One end's JSON record.
#[derive(Serialize)]
struct EndRecord<'a> {
    assignment: &'a Option<BTreeMap<String, String>>,
    kind: &'static str,
    ids: &'a [String],
    finals: usize,
    patterns: Vec<SerializedPattern>,
}

/// A pattern in the form the binding gives KORE in (`parseKore`'s `SerializedKore`): its
/// canonical text, printed at the binding's default width, and its KORE JSON v1 document, placed
/// in the record as written so no depth limit of a JSON value applies to it.
#[derive(Serialize)]
struct SerializedPattern {
    text: String,
    kore: Box<RawValue>,
}

/// The width the binding's KORE printer uses where no width is given.
const KORE_WIDTH: usize = 100;

fn serialized_pattern(pattern: &Pattern) -> Result<SerializedPattern, String> {
    let kore = kore_json::to_string(pattern).map_err(|error| error.to_string())?;
    Ok(SerializedPattern {
        text: KorePrinter::pretty(KORE_WIDTH).print_pattern(pattern),
        kore: RawValue::from_string(kore).map_err(|error| error.to_string())?,
    })
}

/// The JSON of `ends`: `null` for no end, else the list of its records, per end `assignment`
/// (`null` or an object of strings), `kind`, `ids`, `finals` and `patterns`, each final of a
/// `finals` end in written order as `{text, kore}`.
pub fn to_json(ends: Option<&[ExpectedEnd]>) -> Result<String, String> {
    let records = ends
        .map(|ends| {
            ends.iter()
                .map(|end| {
                    Ok(EndRecord {
                        assignment: &end.assignment,
                        kind: end.kind.key(),
                        ids: &end.ids,
                        finals: end.finals,
                        patterns: end
                            .patterns
                            .iter()
                            .map(serialized_pattern)
                            .collect::<Result<_, String>>()?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()
        })
        .transpose()?;
    serde_json::to_string(&records).map_err(|error| error.to_string())
}

/// One `[[end]]` block of a native control's `end.toml`: an end under the hypotheses it names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ControlEnd {
    /// The hypotheses of the block's optional key `readings`, in written order: `None` where the
    /// key is absent. Each is a whole id (`kk:<entry>#<reading>`, or another form a later
    /// read-table gives), compared whole and never taken apart here. `Some([])` is kept apart
    /// from the absent key as written; both name the empty set, the strict run.
    pub hypotheses: Option<Vec<String>>,
    /// The block's end, of the forms of `[ruling.kore.end]`; its `assignment` is `None`.
    pub end: ExpectedEnd,
}

impl ControlEnd {
    /// The set of hypotheses the block is under; empty for the strict block.
    fn readings(&self) -> BTreeSet<&str> {
        self.hypotheses
            .iter()
            .flatten()
            .map(String::as_str)
            .collect()
    }
}

/// The keys an `end.toml` may hold: the argument for the ends, the ends, the module whose theory
/// is read, and the marker that the module is absent from the text.
const CONTROL_KEYS: [&str; 4] = ["argument", "end", "module", "module_absent"];

/// The end the control in `control_dir` states under the set of hypotheses `readings`, read from
/// its `end.toml` by [`control_ends`] and chosen by [`control_end_under`], as the JSON
/// [`control_end_json`] gives.
pub fn read_control_dir(control_dir: &Path, readings: &[String]) -> Result<String, String> {
    let control = control_dir.display().to_string();
    let text = std::fs::read_to_string(control_dir.join("end.toml"))
        .map_err(|error| format!("{control}: cannot read end.toml: {error}"))?;
    let ends = control_ends(&control, &text)?;
    Ok(control_end_json(control_end_under(
        &control, &ends, readings,
    )?))
}

/// The `[[end]]` blocks that the `end.toml` text `text` states, in written order. `end` is an
/// array of tables, one or more; each block holds one end of the forms of `[ruling.kore.end]`
/// and optionally `readings`, a list of distinct strings, and the annotations `defaults` (a table
/// of strings) and `spurious` (an array of tables), which leave the end as it is. Exactly one
/// block is strict (it names
/// no hypothesis), and no two blocks name one set of hypotheses, compared as sets: so each set
/// chooses at most one block. A plain `[end]` table, an empty array, a key other than `module`,
/// `argument`, `end` and `module_absent`, and a `module_absent` other than `true` are errors, so
/// no end is left unread. `control` names the control in errors.
pub fn control_ends(control: &str, text: &str) -> Result<Vec<ControlEnd>, String> {
    let root: toml::Table = text
        .parse()
        .map_err(|error| format!("{control}: end.toml is not valid TOML: {error}"))?;
    if let Some(key) = root
        .keys()
        .find(|key| !CONTROL_KEYS.contains(&key.as_str()))
    {
        return Err(format!(
            "{control}: end.toml has the unknown key {key:?}; its keys are module, argument, end and module_absent"
        ));
    }
    match root.get("module_absent") {
        None | Some(toml::Value::Boolean(true)) => {}
        Some(other) => {
            return Err(format!(
                "{control}: end.toml module_absent is written only as true, not {other}"
            ));
        }
    }
    let blocks = match root.get("end") {
        None => return Err(format!("{control}: end.toml states no [[end]] block")),
        Some(toml::Value::Array(blocks)) => blocks,
        Some(toml::Value::Table(_)) => {
            return Err(format!(
                "{control}: end.toml end is a plain [end] table; a control states its ends as [[end]] blocks"
            ));
        }
        Some(other) => {
            return Err(format!(
                "{control}: end.toml end is a {}, not an array of [[end]] blocks",
                other.type_str()
            ));
        }
    };
    if blocks.is_empty() {
        return Err(format!("{control}: end.toml states no [[end]] block"));
    }
    let mut ends: Vec<ControlEnd> = Vec::with_capacity(blocks.len());
    for (index, block) in blocks.iter().enumerate() {
        let name = format!("end.toml end[{index}]");
        let toml::Value::Table(block) = block else {
            return Err(format!(
                "{control}: {name} is a {}, not a table",
                block.type_str()
            ));
        };
        let mut block = block.clone();
        let hypotheses = block
            .remove("readings")
            .map(|value| read_hypotheses(control, &name, &value))
            .transpose()?;
        // Annotations on the end, which do not change what it is: `defaults`, the decided
        // registry rows the end rests on (a table of parameter to reading), and `spurious`, the
        // mutants it kills only spuriously (an array of tables). KRS's `check.py` checks them
        // against the registry and `kink.lock`; here only their shape is read.
        if let Some(value) = block.remove("defaults") {
            let toml::Value::Table(defaults) = &value else {
                return Err(format!(
                    "{control}: {name} defaults is a {}, not a table",
                    value.type_str()
                ));
            };
            for (parameter, reading) in defaults {
                string(control, &name, &format!("defaults.{parameter}"), reading)?;
            }
        }
        if let Some(value) = block.remove("spurious") {
            for (index, mutant) in array(control, &name, "spurious", &value)?
                .iter()
                .enumerate()
            {
                if !mutant.is_table() {
                    return Err(format!(
                        "{control}: {name} spurious[{index}] is a {}, not a table",
                        mutant.type_str()
                    ));
                }
            }
        }
        let end = ControlEnd {
            hypotheses,
            end: read_end(control, &name, &block, None)?,
        };
        if let Some(other) = ends
            .iter()
            .position(|other| other.readings() == end.readings())
        {
            return Err(if end.readings().is_empty() {
                format!(
                    "{control}: end.toml end[{other}] and end[{index}] are both strict; exactly one block names no readings"
                )
            } else {
                format!(
                    "{control}: end.toml end[{other}] and end[{index}] name one set of readings, {:?}",
                    end.readings()
                )
            });
        }
        ends.push(end);
    }
    if !ends.iter().any(|end| end.readings().is_empty()) {
        return Err(format!(
            "{control}: end.toml has no strict [[end]] block; exactly one block names no readings"
        ));
    }
    Ok(ends)
}

/// The block of `ends` whose hypotheses are the set `readings`, compared as sets; the empty set
/// chooses the strict block. An id named twice in `readings`, and a set no block names, are
/// errors naming the control and the set.
pub fn control_end_under<'a>(
    control: &str,
    ends: &'a [ControlEnd],
    readings: &[String],
) -> Result<&'a ControlEnd, String> {
    let mut set = BTreeSet::new();
    for reading in readings {
        if !set.insert(reading.as_str()) {
            return Err(format!(
                "{control}: the readings {readings:?} name {reading:?} twice; readings are a set"
            ));
        }
    }
    ends.iter()
        .find(|end| end.readings() == set)
        .ok_or_else(|| {
            format!("{control}: end.toml has no [[end]] block under the readings {readings:?}")
        })
}

/// The JSON record of a control's end: `hypotheses` (`null` or a list of strings), `kind`, `ids`
/// and `finals`.
pub fn control_end_json(control: &ControlEnd) -> String {
    json!({
        "hypotheses": control.hypotheses,
        "kind": control.end.kind.key(),
        "ids": control.end.ids,
        "finals": control.end.finals,
    })
    .to_string()
}

/// The hypotheses of an `[[end]]` block's `readings`: a list of distinct strings, each kept whole.
fn read_hypotheses(control: &str, name: &str, value: &toml::Value) -> Result<Vec<String>, String> {
    let values = array(control, name, "readings", value)?;
    let mut hypotheses: Vec<String> = Vec::with_capacity(values.len());
    for (index, value) in values.iter().enumerate() {
        let hypothesis = string(control, name, &format!("readings[{index}]"), value)?;
        if hypotheses.contains(&hypothesis) {
            return Err(format!(
                "{control}: {name} readings names {hypothesis:?} twice"
            ));
        }
        hypotheses.push(hypothesis);
    }
    Ok(hypotheses)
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
    let (ids, patterns) = match kind {
        EndKind::Finals => (Vec::new(), read_finals(entry, name, value)?),
        EndKind::Open => (read_open(entry, name, value)?, Vec::new()),
        EndKind::Nomodel | EndKind::Refused | EndKind::Unsupported => {
            (vec![string(entry, name, kind.key(), value)?], Vec::new())
        }
    };
    Ok(ExpectedEnd {
        assignment,
        kind,
        ids,
        finals: patterns.len(),
        patterns,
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

/// The patterns of a `finals` end in written order, each a string of KORE text that k-rust reads
/// as a pattern (`kore::validity::pattern_from_text`); a string it does not read, or that is no
/// KORE text, is refused, naming the end and the index.
fn read_finals(entry: &str, name: &str, value: &toml::Value) -> Result<Vec<Pattern>, String> {
    array(entry, name, "finals", value)?
        .iter()
        .enumerate()
        .map(|(index, pattern)| {
            let pattern = string(entry, name, &format!("finals[{index}]"), pattern)?;
            pattern_from_text(&pattern).map_err(|error| {
                format!("{entry}: {name} finals[{index}] is not a KORE pattern: {error}")
            })
        })
        .collect()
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
