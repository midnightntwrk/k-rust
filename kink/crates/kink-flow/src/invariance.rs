//! Invariance pairs (`[[same_theory]]`): two programs whose texts state one theory must get one
//! answer, at the baseline and at every mutant (a8's ruling of 2026-12-12, "Determinacy is an
//! obligation the corpus checks by pairs").
//!
//! A pair names a program (`program`), the program it states the same theory as
//! (`same_theory_as`), and the relation between their texts (`relation`): `reorder` (the operands
//! of associative-commutative connectives in another order), `renest` (another nesting of an
//! associative connective) or `reprint` (the same sentences printed again). The relation is
//! recorded, never read: every relation makes the two texts state one theory, which is all the
//! check rests on. Pairs are opt-in, so a reader keyed to a ruled form (kk:t03's ensures split)
//! is exempt by leaving the pair undeclared. A pair is in no digest, key or lock: it decides no
//! program's outcome, only a judgement over two programs' outcomes.
//!
//! **An answer.** A program's answer on a side (the baseline, or one mutant) is the set of its
//! run's ends, each projected by the flow's result slot and then by the pair's projection (the
//! flow's first listed end projection, kore.k's `answer`), with each end's `kind` fact and
//! whether it is a ticket, an end the flow declares incomplete. A run whose ends are not all of its
//! ends (a failure, a bound, the clock, an undecided leaf, a run not made) has no answer: it is
//! [`Answer::Undecided`].
//!
//! **Two answers** ([`compare`]):
//! - either undecided: undecided (an inconclusive or budget-bound answer is no disagreement);
//! - both tickets: agree, whatever the tickets (two incomplete ends, the same kind);
//! - one ticket: undecided (a ticket answer is never a kill, a8's ruling of 2026-12-01);
//! - equal projected answers: agree;
//! - both of one kind that is no set of finals (`nomodel`, `refused`, `unwritable`,
//!   `undetermined`, `open-point`): agree (the entry each cites may differ);
//! - otherwise: they differ.
//!
//! **At the baseline** a pair that differs is a finding (the document's `data.findings`, kind
//! `same-theory`), which leaves `has_data` as it is. **At a mutant** a pair whose answers agree at
//! the baseline and differ at the mutant kills it, class [`KILL_CLASS`], even where each answer
//! alone is vacuously sound.

use std::collections::{BTreeMap, BTreeSet};

use k_rust::kore::ast::Pattern;
use serde_json::{Value, json};
use toml::Value as Toml;

use crate::manifest::{ManifestError, Program};
use crate::ResultProjection;

/// The class of a kill a pair's disagreement makes.
pub const KILL_CLASS: &str = "K-DET";

/// The kind of a baseline finding of a pair that differs, in `data.findings`.
pub const FINDING_KIND: &str = "same-theory";

/// How the two texts of a pair differ.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relation {
    Reorder,
    Renest,
    Reprint,
}

impl Relation {
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::Reorder => "reorder",
            Self::Renest => "renest",
            Self::Reprint => "reprint",
        }
    }

    fn of(name: &str) -> Option<Self> {
        match name {
            "reorder" => Some(Self::Reorder),
            "renest" => Some(Self::Renest),
            "reprint" => Some(Self::Reprint),
            _ => None,
        }
    }
}

/// One `[[same_theory]]` table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SameTheory {
    /// `program`: a program id of the corpus.
    pub program: String,
    /// `same_theory_as`: another program id of the corpus.
    pub same_theory_as: String,
    pub relation: Relation,
}

impl SameTheory {
    /// The pair as a document member.
    #[must_use]
    pub fn value(&self) -> Value {
        json!({
            "program": self.program,
            "same_theory_as": self.same_theory_as,
            "relation": self.relation.name(),
        })
    }
}

/// The `[[same_theory]]` tables of a manifest, each member a program of `programs`.
///
/// # Errors
///
/// A table that is not one, an unknown or missing key, an unknown relation, a program id the
/// corpus does not hold, a pair of a program with itself, or a pair written twice.
pub fn pairs(value: &Toml, programs: &[Program]) -> Result<Vec<SameTheory>, ManifestError> {
    let Toml::Array(tables) = value else {
        return Err(ManifestError::new(
            "same_theory",
            "expected [[same_theory]] tables",
        ));
    };
    let known = programs
        .iter()
        .map(|program| program.id.as_str())
        .collect::<BTreeSet<_>>();
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for (i, table) in tables.iter().enumerate() {
        let key = |name: &str| format!("same_theory[{i}].{name}");
        let Toml::Table(table) = table else {
            return Err(ManifestError::new(
                &format!("same_theory[{i}]"),
                "expected a table",
            ));
        };
        crate::manifest::known_keys(
            table,
            &format!("same_theory[{i}]"),
            &["program", "same_theory_as", "relation"],
        )?;
        let string = |name: &str| match table.get(name) {
            Some(Toml::String(text)) if !text.trim().is_empty() => Ok(text.clone()),
            Some(_) => Err(ManifestError::new(&key(name), "expected a nonblank string")),
            None => Err(ManifestError::new(&key(name), "missing")),
        };
        let program = string("program")?;
        let same_theory_as = string("same_theory_as")?;
        let relation = string("relation")?;
        let relation = Relation::of(&relation).ok_or_else(|| {
            ManifestError::new(
                &key("relation"),
                format!("unknown relation {relation:?}: one of reorder, renest, reprint"),
            )
        })?;
        for (name, id) in [("program", &program), ("same_theory_as", &same_theory_as)] {
            if !known.contains(id.as_str()) {
                return Err(ManifestError::new(
                    &key(name),
                    format!("{id:?} names no program of the corpus"),
                ));
            }
        }
        if program == same_theory_as {
            return Err(ManifestError::new(
                &key("same_theory_as"),
                "a program is paired with itself",
            ));
        }
        let unordered = if program < same_theory_as {
            (program.clone(), same_theory_as.clone())
        } else {
            (same_theory_as.clone(), program.clone())
        };
        if !seen.insert(unordered) {
            return Err(ManifestError::new(
                &format!("same_theory[{i}]"),
                "the pair is written twice",
            ));
        }
        out.push(SameTheory {
            program,
            same_theory_as,
            relation,
        });
    }
    Ok(out)
}

/// A program's answer on one side.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    Decided {
        /// The ends as the pair's projection keeps them.
        answers: BTreeSet<Pattern>,
        /// Each end's `kind` fact, where the flow's `[[end]]` states one.
        kinds: BTreeSet<String>,
        /// Whether some end is a ticket, an end the flow declares incomplete.
        ticket: bool,
    },
    Undecided(String),
}

impl Answer {
    /// The answer as a document member: its kinds, or why it is undecided.
    #[must_use]
    pub fn value(&self) -> Value {
        match self {
            Self::Decided { kinds, ticket, .. } => {
                json!({"kinds": kinds, "ticket": ticket})
            }
            Self::Undecided(why) => json!({"undecided": why}),
        }
    }
}

/// Two answers compared ([`compare`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PairVerdict {
    Agree,
    Differ(String),
    Undecided(String),
}

impl PairVerdict {
    #[must_use]
    pub fn name(&self) -> &'static str {
        match self {
            Self::Agree => "agree",
            Self::Differ(_) => "differ",
            Self::Undecided(_) => "undecided",
        }
    }

    #[must_use]
    pub fn reason(&self) -> Option<&str> {
        match self {
            Self::Agree => None,
            Self::Differ(why) | Self::Undecided(why) => Some(why),
        }
    }
}

/// Whether two answers of one theory agree (the module's rules).
#[must_use]
pub fn compare(a: &Answer, b: &Answer) -> PairVerdict {
    let (
        Answer::Decided {
            answers: left,
            kinds: left_kinds,
            ticket: left_ticket,
        },
        Answer::Decided {
            answers: right,
            kinds: right_kinds,
            ticket: right_ticket,
        },
    ) = (a, b)
    else {
        let why = [a, b]
            .iter()
            .find_map(|answer| match answer {
                Answer::Undecided(why) => Some(why.clone()),
                Answer::Decided { .. } => None,
            })
            .unwrap_or_default();
        return PairVerdict::Undecided(why);
    };
    match (left_ticket, right_ticket) {
        (true, true) => return PairVerdict::Agree,
        (true, false) | (false, true) => {
            return PairVerdict::Undecided(
                "one answer is a ticket, an end the flow declares incomplete: a ticket answer is \
                 never a kill"
                    .to_owned(),
            );
        }
        (false, false) => {}
    }
    if left == right {
        return PairVerdict::Agree;
    }
    // An answer that is no set of finals (nomodel, refused, unwritable, undetermined, an open
    // point) agrees with one of the same kind: the entry each cites may differ with the text's
    // form, the kind may not. Finals are compared as values, above.
    let value_free = |kinds: &BTreeSet<String>| {
        !kinds.is_empty() && kinds.iter().all(|kind| kind != "finals" && kind != "stuck")
    };
    if value_free(left_kinds) && left_kinds == right_kinds {
        return PairVerdict::Agree;
    }
    PairVerdict::Differ(format!(
        "the answers differ: kinds {} and {}",
        kinds_text(left_kinds),
        kinds_text(right_kinds)
    ))
}

fn kinds_text(kinds: &BTreeSet<String>) -> String {
    if kinds.is_empty() {
        "(none stated)".to_owned()
    } else {
        kinds.iter().cloned().collect::<Vec<_>>().join("+")
    }
}

/// The projection a pair compares answers under: the first listed `end` projection of a K flow
/// whose cells name a comparison (kore.k's `answer`); `None` where there is none.
#[must_use]
pub fn pair_projection<'s>(
    manifest: &crate::FlowManifest,
    spec: &'s crate::admit::AdmittedSpec,
) -> Option<&'s ResultProjection> {
    manifest.run_projections().iter().find_map(|projection| {
        spec.projections
            .get(&projection.name)
            .and_then(|cells| cells.as_ref().ok())
    })
}

/// A program's answer from the ends of a run that are every end it has (`ends`, each as the
/// flow's result slot projects it): projected by `projection`, each with its `kind` fact and
/// whether it is a ticket, both read by the baseline definition's declared-end functions, one
/// observer for every side.
#[must_use]
pub fn answer_of_ends(
    manifest: &crate::FlowManifest,
    spec: &crate::admit::AdmittedSpec,
    projection: &ResultProjection,
    ends: &[Pattern],
) -> Answer {
    if ends.is_empty() {
        return Answer::Undecided("the run has no end".to_owned());
    }
    let kinds = spec
        .reported_ends(&manifest.end_renderer, ends, &spec.result.not_compared)
        .unwrap_or_default()
        .into_iter()
        .filter_map(|(_, report)| {
            report
                .facts
                .as_ref()
                .and_then(|facts| facts.get("kind"))
                .and_then(Value::as_str)
                .map(str::to_owned)
        })
        .collect();
    Answer::Decided {
        answers: ends
            .iter()
            .map(|end| crate::projected::project(projection, end))
            .collect(),
        kinds,
        ticket: spec.ticket(&manifest.end_renderer, ends).is_some(),
    }
}

/// A program's baseline answer from its results row ([`crate::results::ProgramRow`]): the ends
/// of its result record (the row's, else the stored record under `execution` in `cache`, else
/// `fallback`'s, the command's own baseline run of it) where the row is comparable, else
/// undecided.
#[must_use]
pub fn baseline_answer(
    manifest: &crate::FlowManifest,
    spec: &crate::admit::AdmittedSpec,
    projection: &ResultProjection,
    row: Option<(&crate::manifest::Program, &crate::results::ProgramRow)>,
    execution: crate::digest::ExecutionDigest,
    cache: &std::path::Path,
    fallback: &dyn Fn(&crate::results::ProgramRow) -> Option<Vec<String>>,
) -> Answer {
    let Some((program, row)) = row else {
        return Answer::Undecided("the program's baseline did not run in this command".to_owned());
    };
    if row.row["class"] != "comparable" {
        return Answer::Undecided(format!(
            "the program's baseline is not comparable ({})",
            row.row["class"].as_str().unwrap_or("no class")
        ));
    }
    // The row's record where it holds the ends, else the stored record (as `run`'s projections
    // read a baseline's ends).
    let texts = row
        .record
        .as_ref()
        .and_then(crate::results::record_final_configuration)
        .map(|texts| texts.into_iter().map(str::to_owned).collect::<Vec<_>>())
        .or_else(|| {
            row.inputs
                .as_ref()
                .and_then(|inputs| {
                    crate::results::current_record(manifest, execution, program, inputs, cache)
                })
                .and_then(|record| {
                    crate::results::record_final_configuration(&record)
                        .map(|texts| texts.into_iter().map(str::to_owned).collect::<Vec<_>>())
                })
        })
        .or_else(|| fallback(row));
    let Some(texts) = texts else {
        return Answer::Undecided("the baseline's record holds no ends".to_owned());
    };
    let ends = texts
        .iter()
        .map(|text| k_rust::kore::parser::parse_pattern(text))
        .collect::<Result<Vec<_>, _>>();
    match ends {
        Ok(ends) => answer_of_ends(manifest, spec, projection, &ends),
        Err(error) => Answer::Undecided(format!("a baseline end does not parse: {error}")),
    }
}

/// The baseline verdict of each of the flow's pairs over the command's results rows (`rows`, each
/// found by its `id`); empty where the flow declares no pair. A flow with pairs and
/// no projection that compares cells has every pair undecided.
#[must_use]
pub fn baseline_of_rows(
    manifest: &crate::FlowManifest,
    spec: &crate::admit::AdmittedSpec,
    rows: &[crate::results::ProgramRow],
    execution: crate::digest::ExecutionDigest,
    cache: &std::path::Path,
    fallback: &dyn Fn(&crate::results::ProgramRow) -> Option<Vec<String>>,
) -> Vec<BaselinePair> {
    if manifest.same_theory.is_empty() {
        return Vec::new();
    }
    let projection = pair_projection(manifest, spec);
    baseline_pairs(&manifest.same_theory, |id| {
        let Some(projection) = projection else {
            return Answer::Undecided("the flow lists no end projection that compares cells".to_owned());
        };
        let program = manifest.programs.iter().find(|program| program.id == id);
        let row = rows.iter().find(|row| row.row["id"] == id);
        baseline_answer(manifest, spec, projection, program.zip(row), execution, cache, fallback)
    })
}

/// A pair's verdict at the baseline.
#[derive(Clone, Debug)]
pub struct BaselinePair {
    pub pair: SameTheory,
    pub answers: [Answer; 2],
    pub verdict: PairVerdict,
}

impl BaselinePair {
    #[must_use]
    pub fn value(&self) -> Value {
        let mut value = self.pair.value();
        value["verdict"] = json!(self.verdict.name());
        value["reason"] = json!(self.verdict.reason());
        value["answers"] = json!([self.answers[0].value(), self.answers[1].value()]);
        value
    }

    /// The baseline finding of a pair that differs, as `data.findings` lists it.
    #[must_use]
    pub fn finding(&self) -> Option<Value> {
        let PairVerdict::Differ(why) = &self.verdict else {
            return None;
        };
        Some(json!({
            "kind": FINDING_KIND,
            "name": format!("{} | {}", self.pair.program, self.pair.same_theory_as),
            "verdict": "differ",
            "description": format!(
                "the two programs state one theory ({}) and the baseline answers them \
                 differently: {why}",
                self.pair.relation.name()
            ),
            "next": "make the specification's answer independent of the texts' difference, or \
                     remove the pair if the texts do not state one theory",
        }))
    }
}

/// The baseline verdict of each pair, each member's answer given by `answer` (by program id).
pub fn baseline_pairs(
    pairs: &[SameTheory],
    mut answer: impl FnMut(&str) -> Answer,
) -> Vec<BaselinePair> {
    let mut memo: BTreeMap<String, Answer> = BTreeMap::new();
    let mut of = |id: &str| {
        memo.entry(id.to_owned())
            .or_insert_with(|| answer(id))
            .clone()
    };
    pairs
        .iter()
        .map(|pair| {
            let answers = [of(&pair.program), of(&pair.same_theory_as)];
            let verdict = compare(&answers[0], &answers[1]);
            BaselinePair {
                pair: pair.clone(),
                answers,
                verdict,
            }
        })
        .collect()
}

/// Adds the baseline pairs to a run document: `same_theory` lists each pair with its verdict,
/// and each that differs is a finding in `data.findings` (kind [`FINDING_KIND`]).
pub fn annotate_document(document: &mut Value, baseline: &[BaselinePair]) {
    if baseline.is_empty() {
        return;
    }
    document["same_theory"] = json!(baseline.iter().map(BaselinePair::value).collect::<Vec<_>>());
    let findings = baseline
        .iter()
        .filter_map(BaselinePair::finding)
        .collect::<Vec<_>>();
    if findings.is_empty() {
        return;
    }
    if !document["data"].is_object() {
        document["data"] = json!({});
    }
    match document["data"]["findings"].as_array_mut() {
        Some(list) => list.extend(findings),
        None => document["data"]["findings"] = Value::Array(findings),
    }
}

/// The judgement of a mutant's row by the pairs that agree at the baseline: each pair's verdict
/// (`same_theory` in the row), and, where some differs and the row is not killed, the row killed
/// with class [`KILL_CLASS`], `killed_by` the members of each differing pair and `killer` the
/// first of them whose answer moved from the baseline's.
pub fn judge_row(
    row: &mut Value,
    baseline: &[BaselinePair],
    mut mutant: impl FnMut(&str) -> Answer,
) {
    if baseline.is_empty() {
        return;
    }
    let mut memo: BTreeMap<String, Answer> = BTreeMap::new();
    let mut of = |id: &str| {
        memo.entry(id.to_owned())
            .or_insert_with(|| mutant(id))
            .clone()
    };
    let mut entries = Vec::new();
    let mut killers: Vec<(String, String)> = Vec::new();
    for base in baseline {
        let mut entry = base.pair.value();
        if base.verdict != PairVerdict::Agree {
            entry["verdict"] = json!("undecided");
            entry["reason"] = json!(format!(
                "the pair does not agree at the baseline ({}): no mutant is judged by it",
                base.verdict.name()
            ));
            entries.push(entry);
            continue;
        }
        let answers = [of(&base.pair.program), of(&base.pair.same_theory_as)];
        let verdict = compare(&answers[0], &answers[1]);
        entry["verdict"] = json!(verdict.name());
        entry["reason"] = json!(verdict.reason());
        entry["answers"] = json!([answers[0].value(), answers[1].value()]);
        if let PairVerdict::Differ(_) = verdict {
            let ids = [&base.pair.program, &base.pair.same_theory_as];
            let moved = (0..2)
                .find(|&i| compare(&answers[i], &base.answers[i]) != PairVerdict::Agree)
                .unwrap_or(0);
            killers.push((ids[moved].clone(), ids[1 - moved].clone()));
        }
        entries.push(entry);
    }
    row["same_theory"] = Value::Array(entries);
    if killers.is_empty() || row["status"] == "killed" {
        return;
    }
    row["status_before_same_theory"] = row["status"].clone();
    row["status"] = json!("killed");
    row["kill_class"] = json!(KILL_CLASS);
    row["killer"] = json!(killers[0].0);
    let mut by = killers
        .iter()
        .flat_map(|(a, b)| [a.clone(), b.clone()])
        .collect::<Vec<_>>();
    by.dedup();
    row["killed_by"] = json!(by);
    row["reason"] = json!(format!(
        "{KILL_CLASS}: programs stating one theory answer differently under the mutant and alike \
         under the baseline ({})",
        killers
            .iter()
            .map(|(a, b)| format!("{a} | {b}"))
            .collect::<Vec<_>>()
            .join("; ")
    ));
}

#[cfg(test)]
mod tests {
    use super::*;
    use k_rust::kore::parser::parse_pattern;

    fn decided(texts: &[&str], kinds: &[&str], ticket: bool) -> Answer {
        Answer::Decided {
            answers: texts.iter().map(|t| parse_pattern(t).unwrap()).collect(),
            kinds: kinds.iter().map(|k| (*k).to_owned()).collect(),
            ticket,
        }
    }

    #[test]
    fn compare_rules() {
        let done_a = decided(&["a{}()"], &["finals"], false);
        let done_b = decided(&["b{}()"], &["finals"], false);
        let nomodel_1 = decided(&["n1{}()"], &["nomodel"], false);
        let nomodel_2 = decided(&["n2{}()"], &["nomodel"], false);
        let ticket_1 = decided(&["t1{}()"], &["ticket"], true);
        let ticket_2 = decided(&["t2{}()"], &["ticket"], true);
        let undecided = Answer::Undecided("cut".to_owned());
        assert_eq!(compare(&done_a, &done_a.clone()), PairVerdict::Agree);
        assert!(matches!(compare(&done_a, &done_b), PairVerdict::Differ(_)));
        assert!(matches!(compare(&done_a, &nomodel_1), PairVerdict::Differ(_)));
        assert_eq!(compare(&nomodel_1, &nomodel_2), PairVerdict::Agree);
        assert_eq!(compare(&ticket_1, &ticket_2), PairVerdict::Agree);
        assert!(matches!(compare(&ticket_1, &nomodel_1), PairVerdict::Undecided(_)));
        assert!(matches!(compare(&undecided, &done_a), PairVerdict::Undecided(_)));
        assert!(matches!(compare(&done_a, &undecided), PairVerdict::Undecided(_)));
    }

    #[test]
    fn row_killed_only_where_the_baseline_agrees() {
        let pair = SameTheory {
            program: "p".to_owned(),
            same_theory_as: "q".to_owned(),
            relation: Relation::Reorder,
        };
        let nomodel = decided(&["n{}()"], &["nomodel"], false);
        let done = decided(&["a{}()"], &["finals"], false);
        let agreeing = baseline_pairs(std::slice::from_ref(&pair), |_| nomodel.clone());
        let mut row = json!({"status": "survived"});
        judge_row(&mut row, &agreeing, |id| {
            if id == "p" { done.clone() } else { nomodel.clone() }
        });
        assert_eq!(row["status"], "killed");
        assert_eq!(row["kill_class"], KILL_CLASS);
        assert_eq!(row["killer"], "p");
        assert_eq!(row["killed_by"], json!(["p", "q"]));
        // A pair that differs at the baseline is a finding and judges no mutant.
        let differing = baseline_pairs(std::slice::from_ref(&pair), |id| {
            if id == "p" { done.clone() } else { nomodel.clone() }
        });
        assert!(differing[0].finding().is_some());
        let mut row = json!({"status": "survived"});
        judge_row(&mut row, &differing, |_| done.clone());
        assert_eq!(row["status"], "survived");
        // An undecided mutant answer is no kill.
        let mut row = json!({"status": "survived"});
        judge_row(&mut row, &agreeing, |id| {
            if id == "p" { Answer::Undecided("cut".to_owned()) } else { done.clone() }
        });
        assert_eq!(row["status"], "survived");
        assert_eq!(row["same_theory"][0]["verdict"], "undecided");
    }
}
