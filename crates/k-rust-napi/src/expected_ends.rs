//! The expected ends of a catalogue entry, read from its `entry.toml`: the strict end,
//! `[ruling.kore.end]`, and where one is stated beside an open end, the default-mode end,
//! `[ruling.kore.default_end]` (`krs/semantics/kore/SCHEMA.md` 2.3). An entry that states no
//! `[ruling.kore.end]` has no expected end, which is told apart from every stated end, the empty
//! one (`finals = []`) included.
//!
//! The same reader reads the ends a native control states in its `end.toml`
//! (`krs/semantics/kore/native/README.md`, "Controls"): its `[[end]]` blocks, each an end of the
//! same forms under the hypotheses its optional `readings` key names, one block strict; a caller
//! names a set of hypotheses and gets the block under that set. A control has an entry's shape
//! (`README.md`, "A control's default-mode end"): where it states a top-level `[default_end]`,
//! that is the end of its strict document in default mode, under the registry readings its
//! `defaults` names, as an entry's `[ruling.kore.default_end]` is under its `readings`; the
//! strict block stays the text's end. [`ControlEnds::expected_ends`] gives the two in the shape
//! of an entry's ends.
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
    /// `unwritable = { sort, entry }`: the run reaches a value of `sort` that `entry` states, the
    /// same in every model, and the text's signature names no symbol to write it. A terminal end:
    /// the value is settled, only its writing is missing. Its entry is the end's one id and its
    /// sort is [`ExpectedEnd::sort`].
    Unwritable,
    /// `undetermined = { entry }`: the text's models disagree on the finals, so the text
    /// determines no finals list; `entry` states the disagreement. A terminal end: no finals list
    /// is the expected one. Its entry is the end's one id.
    Undetermined,
}

impl EndKind {
    const ALL: [EndKind; 7] = [
        EndKind::Finals,
        EndKind::Nomodel,
        EndKind::Open,
        EndKind::Refused,
        EndKind::Unsupported,
        EndKind::Unwritable,
        EndKind::Undetermined,
    ];

    /// The end's key in `entry.toml`, which is also its `kind` in the JSON.
    pub fn key(self) -> &'static str {
        match self {
            EndKind::Finals => "finals",
            EndKind::Nomodel => "nomodel",
            EndKind::Open => "open",
            EndKind::Refused => "refused",
            EndKind::Unsupported => "unsupported",
            EndKind::Unwritable => "unwritable",
            EndKind::Undetermined => "undetermined",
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
    /// An open end's ids in written order; the ids of `nomodel`, a set, sorted by code point; the
    /// one id of `refused`; the ticket of
    /// `unsupported`; the `entry` of `unwritable` and `undetermined`; none for `finals`.
    pub ids: Vec<String>,
    /// The `sort` of an `unwritable` end, exactly as written (a KORE sort's text, which this
    /// reader checks only as a string); `None` for the other forms.
    pub sort: Option<String>,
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
    /// Written on an `unwritable` end only, so every other record keeps its keys.
    #[serde(skip_serializing_if = "Option::is_none")]
    sort: &'a Option<String>,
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
/// (`null` or an object of strings), `kind`, `ids`, `sort` (on an `unwritable` end only), `finals`
/// and `patterns`, each final of a `finals` end in written order as `{text, kore}`.
pub fn to_json(ends: Option<&[ExpectedEnd]>) -> Result<String, String> {
    let records = ends
        .map(|ends| {
            ends.iter()
                .map(|end| {
                    Ok(EndRecord {
                        assignment: &end.assignment,
                        kind: end.kind.key(),
                        ids: &end.ids,
                        sort: &end.sort,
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

/// The ends a native control's `end.toml` states.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ControlEnds {
    /// The `[[end]]` blocks, in written order.
    pub blocks: Vec<ControlEnd>,
    /// The control's `[default_end]`: the end of its strict document in default mode, its
    /// `assignment` the registry readings its `defaults` names; `None` where it states none.
    pub default_end: Option<ExpectedEnd>,
}

impl ControlEnds {
    /// The control's ends in the shape of an entry's ([`expected_ends`]): the strict block's end
    /// (`assignment` `None`), then the default-mode end where one is stated.
    pub fn expected_ends(&self) -> Vec<ExpectedEnd> {
        self.blocks
            .iter()
            .filter(|block| block.readings().is_empty())
            .map(|block| block.end.clone())
            .chain(self.default_end.clone())
            .collect()
    }
}

/// The keys an `end.toml` may hold: the argument for the ends, the default-mode end, the ends,
/// the module whose theory is read, the marker that the module is absent from the text, and the
/// P3 records (`[[p3]]`, a claim that the theory has no model, with its evidence status), which
/// state no end and which KRS's `native/tools/expect.ts` checks (`P3_RECORD`), and the count
/// releases (`[[count_release]]`, a rewrite axiom argued to apply in no model, so that the
/// constructor counts only its right side writes bear on no end), which state no end either and
/// which KRS's `native/tools/countopen.ts` checks (`COUNT_RELEASE`); this reader skips both.
const CONTROL_KEYS: [&str; 7] = [
    "argument",
    "count_release",
    "default_end",
    "end",
    "module",
    "module_absent",
    "p3",
];

const CONTROL_DEFAULT_END: &str = "end.toml [default_end]";

/// The end the control in `control_dir` states under the set of hypotheses `readings`, read from
/// its `end.toml` by [`control_ends`] and chosen by [`control_end_under`], as the JSON
/// [`control_end_json`] gives.
pub fn read_control_dir(control_dir: &Path, readings: &[String]) -> Result<String, String> {
    let control = control_dir.display().to_string();
    let ends = read_control_ends(control_dir)?;
    Ok(control_end_json(control_end_under(
        &control,
        &ends.blocks,
        readings,
    )?))
}

/// The ends of the control in `control_dir` in the shape of an entry's, as the JSON [`to_json`]
/// gives for an entry: the strict block's record, then the `[default_end]` record where the
/// control states one ([`ControlEnds::expected_ends`]).
pub fn read_control_dir_ends(control_dir: &Path) -> Result<String, String> {
    let ends = read_control_ends(control_dir)?.expected_ends();
    to_json(Some(ends.as_slice()))
}

fn read_control_ends(control_dir: &Path) -> Result<ControlEnds, String> {
    let control = control_dir.display().to_string();
    let text = std::fs::read_to_string(control_dir.join("end.toml"))
        .map_err(|error| format!("{control}: cannot read end.toml: {error}"))?;
    control_ends(&control, &text)
}

/// The ends that the `end.toml` text `text` states: its `[[end]]` blocks, in written order, and
/// its `[default_end]`. `end` is an array of tables, one or more; each block holds one end of the
/// forms of `[ruling.kore.end]` and optionally `readings`, a list of distinct strings, and the
/// annotations `defaults` (a non-empty table of non-empty strings) and `spurious` (an array of
/// tables), which leave the end as it is. Exactly one block is strict (it names no hypothesis),
/// and no two blocks name one set of hypotheses, compared as sets: so each set chooses at most
/// one block. A plain `[end]` table, an empty array, a key other than `module`, `argument`, `end`,
/// `default_end` and `module_absent`, and a `module_absent` other than `true` are errors, so no
/// end is left unread.
///
/// `[default_end]` holds one end of the same forms and `defaults`, the registry readings it is
/// taken under (parameter to reading), which become its `assignment`: the counterpart of an
/// entry's `[ruling.kore.default_end]` and its `readings`. It is refused without `defaults`,
/// beside `module_absent` (whose every end is refused), and beside `defaults` on the strict
/// block, since the defaults then stand in `[default_end]` only. Unlike an entry's, it may stand
/// beside a strict end that is not open: where a registry departure decides a point the text
/// settles, the strict end is the text's settled answer and `[default_end]` the decision's. Which
/// registry row it names is checked by KRS's `native/tools/expect.ts` (`CONTROL_DEPART_END`); this
/// reader has no registry. `control` names the control in errors.
pub fn control_ends(control: &str, text: &str) -> Result<ControlEnds, String> {
    let root: toml::Table = text
        .parse()
        .map_err(|error| format!("{control}: end.toml is not valid TOML: {error}"))?;
    if let Some(key) = root
        .keys()
        .find(|key| !CONTROL_KEYS.contains(&key.as_str()))
    {
        return Err(format!(
            "{control}: end.toml has the unknown key {key:?}; its keys are module, argument, end, default_end, module_absent, p3 and count_release"
        ));
    }
    let module_absent = match root.get("module_absent") {
        None => false,
        Some(toml::Value::Boolean(true)) => true,
        Some(other) => {
            return Err(format!(
                "{control}: end.toml module_absent is written only as true, not {other}"
            ));
        }
    };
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
    let mut strict_defaults = false;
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
        // mutants it kills only spuriously (an array of tables). Here only their shape is read;
        // nothing checks them against the registry and `kink.lock` since KRS's Python catalogue
        // checker, which did, was deleted (2026-12-09).
        if let Some(value) = block.remove("defaults") {
            read_defaults(control, &name, &value)?;
            strict_defaults |= hypotheses.as_deref().unwrap_or_default().is_empty();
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
    let default_end = root
        .get("default_end")
        .map(|value| read_control_default_end(control, value, module_absent, strict_defaults))
        .transpose()?;
    Ok(ControlEnds {
        blocks: ends,
        default_end,
    })
}

/// A control's `[default_end]` (see [`control_ends`]): its one end key, its `assignment` the
/// table `defaults`.
fn read_control_default_end(
    control: &str,
    value: &toml::Value,
    module_absent: bool,
    strict_defaults: bool,
) -> Result<ExpectedEnd, String> {
    let name = CONTROL_DEFAULT_END;
    let toml::Value::Table(table) = value else {
        return Err(format!(
            "{control}: {name} is a {}, not a table",
            value.type_str()
        ));
    };
    if module_absent {
        return Err(format!(
            "{control}: {name} stands beside module_absent, whose every end is refused"
        ));
    }
    if strict_defaults {
        return Err(format!(
            "{control}: {name} stands beside defaults on the strict [[end]] block; the defaults stand in default_end only"
        ));
    }
    let mut table = table.clone();
    let defaults = table
        .remove("defaults")
        .ok_or_else(|| format!("{control}: {name} has no defaults"))?;
    let defaults = read_defaults(control, name, &defaults)?;
    Ok(ExpectedEnd {
        assignment: Some(defaults),
        ..read_end(control, name, &table, None)?
    })
}

/// A `defaults` table, of a block or of `[default_end]`: a non-empty table of parameter names to
/// non-empty reading names.
fn read_defaults(
    control: &str,
    name: &str,
    value: &toml::Value,
) -> Result<BTreeMap<String, String>, String> {
    let toml::Value::Table(defaults) = value else {
        return Err(format!(
            "{control}: {name} defaults is a {}, not a table",
            value.type_str()
        ));
    };
    if defaults.is_empty() {
        return Err(format!("{control}: {name} defaults is an empty table"));
    }
    defaults
        .iter()
        .map(|(parameter, reading)| {
            let reading = string(control, name, &format!("defaults.{parameter}"), reading)?;
            if reading.is_empty() {
                return Err(format!(
                    "{control}: {name} defaults.{parameter} is an empty string"
                ));
            }
            Ok((parameter.clone(), reading))
        })
        .collect()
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
/// and `finals`, and `sort` on an `unwritable` end only.
pub fn control_end_json(control: &ControlEnd) -> String {
    let mut record = json!({
        "hypotheses": control.hypotheses,
        "kind": control.end.kind.key(),
        "ids": control.end.ids,
        "finals": control.end.finals,
    });
    if let Some(sort) = &control.end.sort {
        record["sort"] = json!(sort);
    }
    record.to_string()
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
                "{entry}: {name} has the unknown key {key:?}; an end is one of finals, nomodel, open, refused, unsupported, unwritable, undetermined"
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
    let mut sort = None;
    let (ids, patterns) = match kind {
        EndKind::Finals => (Vec::new(), read_finals(entry, name, value)?),
        EndKind::Open => (read_open(entry, name, value)?, Vec::new()),
        EndKind::Nomodel => (read_nomodel(entry, name, value)?, Vec::new()),
        EndKind::Refused | EndKind::Unsupported => {
            (vec![string(entry, name, kind.key(), value)?], Vec::new())
        }
        EndKind::Unwritable => {
            let (written_sort, id) = read_unwritable(entry, name, value)?;
            sort = Some(written_sort);
            (vec![id], Vec::new())
        }
        EndKind::Undetermined => (vec![read_undetermined(entry, name, value)?], Vec::new()),
    };
    Ok(ExpectedEnd {
        assignment,
        kind,
        ids,
        sort,
        finals: patterns.len(),
        patterns,
    })
}

/// The `sort` and `entry` of an `unwritable` end: a table of exactly those two keys, each a
/// string. The sort is kept exactly as written; k-rust has no public reader of a KORE sort from
/// text, so it is checked here as a string only.
fn read_unwritable(
    entry: &str,
    name: &str,
    value: &toml::Value,
) -> Result<(String, String), String> {
    let toml::Value::Table(table) = value else {
        return Err(format!(
            "{entry}: {name} unwritable is a {}, not a table of sort and entry",
            value.type_str()
        ));
    };
    if let Some(key) = table
        .keys()
        .find(|key| !["sort", "entry"].contains(&key.as_str()))
    {
        return Err(format!(
            "{entry}: {name} unwritable has the unknown key {key:?}; its keys are sort and entry"
        ));
    }
    let field = |key: &str| {
        let value = table
            .get(key)
            .ok_or_else(|| format!("{entry}: {name} unwritable has no {key}"))?;
        string(entry, name, &format!("unwritable.{key}"), value)
    };
    Ok((field("sort")?, field("entry")?))
}

/// The `entry` of an `undetermined` end: a table of exactly that one key, a string.
fn read_undetermined(entry: &str, name: &str, value: &toml::Value) -> Result<String, String> {
    let toml::Value::Table(table) = value else {
        return Err(format!(
            "{entry}: {name} undetermined is a {}, not a table of entry",
            value.type_str()
        ));
    };
    if let Some(key) = table.keys().find(|key| key.as_str() != "entry") {
        return Err(format!(
            "{entry}: {name} undetermined has the unknown key {key:?}; its one key is entry"
        ));
    }
    let value = table
        .get("entry")
        .ok_or_else(|| format!("{entry}: {name} undetermined has no entry"))?;
    string(entry, name, "undetermined.entry", value)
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

/// The ids of a `nomodel` end: the set of the full ids of the entries whose rulings the absence of
/// a model follows from (a8's ruling NOMODELSET: every nomodel end is a set of entry ids, a
/// singleton included), written `nomodel = ["kk:a", ..]`, a non-empty array of distinct strings.
/// A set has no order, so the ids are given sorted by code point, and two ends that write one set
/// in two orders read alike.
///
/// Transitional: the old form, one plain string (`nomodel = "kk:a"`), is also read, as the
/// one-element set. It stays only until KRS's NOMODELSET re-records the ends written so (about
/// 30); then this reader refuses it.
fn read_nomodel(entry: &str, name: &str, value: &toml::Value) -> Result<Vec<String>, String> {
    if let toml::Value::String(id) = value {
        return Ok(vec![id.clone()]);
    }
    let values = array(entry, name, "nomodel", value).map_err(|_| {
        format!(
            "{entry}: {name} nomodel is a {}, not an array of entry ids",
            value.type_str()
        )
    })?;
    if values.is_empty() {
        return Err(format!(
            "{entry}: {name} nomodel is an empty array; a nomodel end names at least one entry"
        ));
    }
    let mut ids = BTreeSet::new();
    for (index, value) in values.iter().enumerate() {
        let id = string(entry, name, &format!("nomodel[{index}]"), value)?;
        if ids.contains(&id) {
            return Err(format!("{entry}: {name} nomodel names {id:?} twice"));
        }
        ids.insert(id);
    }
    Ok(ids.into_iter().collect())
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
