//! The readings of KCore's open parameters (`k_rust_backend::open_point`) a command took, and
//! the one rule for whether it warns of one.
//!
//! A decided reading ([`super::proving::decided_reading`]: the registry's default, or a pick of
//! its policy) is the semantics' answer at its point, not a doubt, so `krun`, `kore-exec`,
//! `kore-simplify` and `kprove` print nothing for it (a8 ruling 2026-11-28). A reading no
//! registry choice takes (a load reading that only withholds) is
//! warned of, once per run or proof, as before.
//!
//! Every reading a command takes, decided or not, is recorded here ([`take`]), and the command
//! writes the record to the file `--report-readings FILE` or [`REPORT_READINGS_VARIABLE`] names
//! ([`write_report`]), on success and on failure alike. The record is process-wide: one command
//! runs per process. A command whose answer is "no model" by a sentence of the text's own decided
//! false of every model (`super::execution::NoModel::sentences`) writes an empty report whatever
//! it took on the way: that answer holds under every reading, so it consumes none (a8's Ruling 1;
//! the direct record of the same text lists none either). Where that no model uses an element
//! only kk:t400-ctor-functional's reader's test gives, a default run's report lists that entry's
//! `one-value`, recorded and not named (t836's naming line, 2026-12-05;
//! `super::execution::NoModel::recorded`).
//!
//! The report is a JSON array, one object per distinct reading, sorted by parameter and then
//! reading, one object per line:
//!
//! ```json
//! [
//! {"parameter":"mint-literal-out-of-range","reading":"residue","entry":"kk:t427-mint-literal-width"},
//! {"parameter":"float-to-int-non-finite","reading":"unspecified","entry":"kk:t143-float-special-operands","pick":true}
//! ]
//! ```
//!
//! `parameter` is the registry name ([`Parameter::name`]), `reading` the reading's name and
//! `entry` the full `kk:<dir>` id of the catalogue entry that rules on the parameter
//! ([`Parameter::entry`]). `"pick":true`, present on a row only, marks a value krust picks for
//! itself at a row whose choice gives `rest` ([`is_recorded_krust_pick`]): the row is
//! `parameter`, the pick `reading`. A run's `readings` elsewhere list a pick as any other
//! reading, beside a `picks` list of `{row, pick}`; this report is an array, so the mark is on
//! the row, and a reader of `parameter` and `reading` alone reads the report as before. The
//! command line names no Explore mode, and a strict run takes no pick, so every row the report
//! holds was taken in default mode, or names no pick. A reading krun's `--reading` granted is
//! listed as any other, in either mode, as krust-direct's named readings are (`readings ⊇ H`): a
//! strict run, which takes no other, lists exactly the readings it was granted. A run that took no reading
//! writes `[]`.
//! When the named path is an
//! existing directory, the command writes a file of its own in it,
//! `<command>-<process id>[-<n>].json`, so that the krust processes of one gate, which share its
//! environment, do not overwrite each other's report.

use std::{
    collections::BTreeSet,
    fs, io,
    path::{Path, PathBuf},
    sync::{Mutex, PoisonError},
};

use k_rust_backend::open_point::{
    Parameter, ParameterReading, ReadingMode, is_recorded_krust_pick,
};

/// The environment variable naming the readings report's file when `--report-readings` is not
/// given; the flag takes precedence. Unset or empty asks for no report.
pub const REPORT_READINGS_VARIABLE: &str = "KRUST_REPORT_READINGS";

/// The readings this process's command took.
static TAKEN: Mutex<BTreeSet<ParameterReading>> = Mutex::new(BTreeSet::new());

/// Whether a command warns that it took `reading`: exactly when the reading is not decided
/// ([`super::proving::decided_reading`]). This is the one place that decides it.
pub fn warns(reading: ParameterReading) -> bool {
    !super::proving::is_decided(reading)
}

/// Record that the command took `reading`, for its report, and say whether it warns of it
/// ([`warns`]).
pub fn take(reading: ParameterReading) -> bool {
    TAKEN
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .insert(reading);
    warns(reading)
}

/// The readings the command took so far, sorted.
pub fn taken() -> Vec<ParameterReading> {
    TAKEN
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .iter()
        .copied()
        .collect()
}

/// The report of `readings` (module documentation): a JSON array, one object per line.
pub fn report_json(readings: &[ParameterReading]) -> String {
    let readings = readings.iter().collect::<BTreeSet<_>>();
    if readings.is_empty() {
        return "[]\n".to_owned();
    }
    let rows = readings
        .into_iter()
        .map(|reading| {
            let entry = Parameter::listed(reading.parameter).map(|parameter| parameter.entry);
            // The command line names no Explore mode and a strict run takes no pick (module
            // documentation), so a pick's name at its row is the pick a default run took.
            let pick = if is_recorded_krust_pick(
                ReadingMode::Default,
                reading.parameter,
                reading.reading,
            ) {
                ",\"pick\":true"
            } else {
                ""
            };
            // Written by hand so the keys keep this order, which `serde_json` maps do not.
            format!(
                "{{\"parameter\":{},\"reading\":{},\"entry\":{}{pick}}}",
                serde_json::Value::from(reading.parameter),
                serde_json::Value::from(reading.reading),
                serde_json::Value::from(entry),
            )
        })
        .collect::<Vec<_>>();
    format!("[\n{}\n]\n", rows.join(",\n"))
}

/// The report's file: `--report-readings FILE` when given, otherwise
/// [`REPORT_READINGS_VARIABLE`] when set and not empty.
pub fn report_target(flag: Option<PathBuf>) -> Option<PathBuf> {
    flag.or_else(|| {
        std::env::var_os(REPORT_READINGS_VARIABLE)
            .filter(|value| !value.is_empty())
            .map(PathBuf::from)
    })
}

/// The readings the report of a command lists, where its outcome failed with `failure` (`None`
/// where it succeeded): where that is the text's own "no model" (module documentation), only
/// those it records though it rests on none, kk:t400-ctor-functional's `one-value` where it
/// records that entry's value count (`super::execution::NoModel::recorded`, t836's naming line
/// of 2026-12-05); otherwise every reading it took ([`taken`]).
pub fn reported(failure: Option<&(dyn std::error::Error + 'static)>) -> Vec<ParameterReading> {
    match failure
        .and_then(|failure| failure.downcast_ref::<super::execution::NoModel>())
        .filter(|no_model| !no_model.sentences.is_empty())
    {
        Some(no_model) => no_model.recorded.clone(),
        None => taken(),
    }
}

/// Write `readings`, those the command `command` took that its report lists ([`reported`]), to
/// `target`, or, when `target` is an existing directory, to a new file of this process in it
/// (module documentation). Gives back the path written.
pub fn write_report(
    target: &Path,
    command: &str,
    readings: &[ParameterReading],
) -> io::Result<PathBuf> {
    let text = report_json(readings);
    if !target.is_dir() {
        fs::write(target, text)?;
        return Ok(target.to_owned());
    }
    let process = std::process::id();
    for attempt in 0u32.. {
        let name = if attempt == 0 {
            format!("{command}-{process}.json")
        } else {
            format!("{command}-{process}-{attempt}.json")
        };
        let path = target.join(name);
        match fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
        {
            Ok(mut file) => {
                io::Write::write_all(&mut file, text.as_bytes())?;
                return Ok(path);
            }
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error),
        }
    }
    unreachable!("some attempt's name is free")
}

#[cfg(test)]
mod tests {
    use super::super::proving::decided_reading;
    use super::*;
    use k_rust_backend::open_point::PARAMETERS;

    #[test]
    fn every_parameter_names_its_entry_by_a_full_kk_id() {
        for parameter in PARAMETERS {
            assert!(
                parameter.entry.starts_with("kk:") && parameter.entry.len() > 3,
                "{} names the entry {:?}",
                parameter.name,
                parameter.entry
            );
        }
    }

    #[test]
    fn the_report_is_one_sorted_row_per_distinct_reading() {
        assert_eq!(report_json(&[]), "[]\n");
        let residue =
            decided_reading("mint-literal-out-of-range", "residue").expect("residue is decided");
        let entry = Parameter::named("mint-literal-out-of-range").unwrap().entry;
        let other = PARAMETERS
            .iter()
            .find(|parameter| parameter.name < "mint-literal-out-of-range")
            .expect("a parameter sorts before mint-literal-out-of-range");
        let first = ParameterReading {
            parameter: other.name,
            reading: other.readings[0],
        };
        let report = report_json(&[residue, first, residue]);
        let rows: serde_json::Value = serde_json::from_str(&report).expect("the report is JSON");
        assert_eq!(
            rows,
            serde_json::json!([
                {"parameter": other.name, "reading": other.readings[0], "entry": other.entry},
                {"parameter": "mint-literal-out-of-range", "reading": "residue", "entry": entry},
            ])
        );
        assert_eq!(report.lines().count(), 4, "{report}");
    }

    /// A pick's row carries `"pick":true` and keeps its other keys; a decided reading of the
    /// same name at another row (`no-value` at int-pow-negative) carries no mark, and a report of
    /// decided readings only is written as before. Moved: kk:t712's former row's `no-value`
    /// carries no mark, the row's default now, and find-negative-index's `from-start` is no
    /// pick, no row now (cause: KCore's rel51). Moved: replaceat-empty-off-range's `letter`
    /// carries no mark, the row decided `description`, and string-count-overlapping-occurrences'
    /// `left-to-right` stands for a recorded pick (cause: KCore's rel44a). Moved:
    /// string-count-overlapping-occurrences' `left-to-right` carries no mark, the row's default
    /// now (cause: KCore's rel64). Moved: the reading at `chrChar` of a surrogate's number is
    /// string-surrogate-code-points' default `scalar-values-only`, no mark, kk:t712's row gone
    /// (cause: CHRROWS).
    #[test]
    fn the_report_marks_krusts_picks_on_their_rows() {
        let row = |parameter, reading| ParameterReading { parameter, reading };
        let surrogate = row("string-surrogate-code-points", "scalar-values-only");
        let float_to_int = row("float-to-int-non-finite", "unspecified");
        let letter = row("replaceat-empty-off-range", "letter");
        let overlap = row("string-count-overlapping-occurrences", "left-to-right");
        let power = row("int-pow-negative", "no-value");
        let residue =
            decided_reading("mint-literal-out-of-range", "residue").expect("residue is decided");
        let report = report_json(&[power, surrogate, residue, float_to_int, letter, overlap]);
        let rows: serde_json::Value = serde_json::from_str(&report).expect("the report is JSON");
        let entry = |parameter| Parameter::named(parameter).unwrap().entry;
        assert_eq!(
            rows,
            serde_json::json!([
                {"parameter": "float-to-int-non-finite", "reading": "unspecified",
                 "entry": entry("float-to-int-non-finite"), "pick": true},
                {"parameter": "int-pow-negative", "reading": "no-value",
                 "entry": entry("int-pow-negative")},
                {"parameter": "mint-literal-out-of-range", "reading": "residue",
                 "entry": entry("mint-literal-out-of-range")},
                {"parameter": "replaceat-empty-off-range", "reading": "letter",
                 "entry": entry("replaceat-empty-off-range")},
                {"parameter": "string-count-overlapping-occurrences", "reading": "left-to-right",
                 "entry": entry("string-count-overlapping-occurrences")},
                {"parameter": "string-surrogate-code-points", "reading": "scalar-values-only",
                 "entry": entry("string-surrogate-code-points")},
            ])
        );
        assert!(!report_json(&[power, surrogate, residue, letter, overlap]).contains("pick"));
    }

    #[test]
    fn a_decided_reading_is_not_warned_of_and_an_undecided_one_is() {
        let residue =
            decided_reading("mint-literal-out-of-range", "residue").expect("residue is decided");
        assert!(!warns(residue));
        let no_value = ParameterReading {
            parameter: "mint-literal-out-of-range",
            reading: "no-value",
        };
        assert!(warns(no_value));
    }
}
