//! What a flow declares of an `[[implementation]]`'s verdicts beside its views: the programs on
//! which it is waived to differ from the definition (`[[waiver]] check = "view"`), and the other
//! implementation it computes the same function as (`agrees_with`).
//!
//! # Waived views
//!
//! `[[waiver]] check = "view", implementation, program, view, cites, reason` says that the
//! implementation's answer on `program` differs from the definition under `view`, resting on
//! `cites`, for `reason`. The waiver is a claim about one verdict, which [`with_waivers`] reads,
//! its outcome a [`WaiverOutcome`]:
//!
//! - `different`: the claim holds, `waived`. The verdict and its first difference are kept (the
//!   lock pins them as it pins every row), the entry has `waiver: {cites, reason, outcome:
//!   "waived"}`, and its status is 0 where a required view's `different` is 1.
//! - `equal`: the claim is false, so the waiver outlives its difference (`lapsed`, status 1,
//!   whether or not the view is required): remove it.
//! - any other verdict (`not-compared`, `pending`, `could-not-apply`, a metric's), or no verdict
//!   (a failed run, a view outside its domain): no evidence either way (`not-waived`). The entry
//!   has the row's own status, and is neither a pass nor a finding by itself.
//!
//! The document lists every view waiver of a selected implementation with its outcome
//! (`waivers`, each `check = "view"`), so a waiver whose row has no verdict entry is reported too.
//!
//! # Pairs
//!
//! `agrees_with = "<other>"` says that the two implementations compute the same function, and
//! `agrees_with = ["<other>", ...]` says it of each implementation named, so the implementations
//! of one function are each paired with each other. The relation is symmetric: a pair declared on
//! both sides is one pair, its first the implementation declared first
//! ([`crate::manifest::agreement_pairs`]). For every program and every view both
//! declare alike that compares an answer with the definition's (an acceptance view or an end view,
//! [`crate::manifest::paired_views`]), the two answers are compared with each other
//! ([`program_pairs`]) by the comparisons that compare an answer with the definition's side:
//!
//! - whether each accepts the program (an end word `stopped` or `final` accepts, `rejected`
//!   rejects), as an acceptance view compares;
//! - for two rejections, the parts of their refusals both state
//!   ([`super::Vocabulary::judge_answer_refusals`]), as an acceptance view compares a refusal
//!   with the definition's ends;
//! - for an end view of two answers that accept, the words of their ends, then the view's cells
//!   ([`super::Vocabulary::compare_answers`]), as an end view compares an answer's cells with the
//!   definition's end.
//!
//! The definition's side of each of those comparisons is a reading of the definition; the pair's
//! is a second answer, read by the same reader as the first (its cells and its refusal accepted by
//! [`super::Vocabulary::read_answer`] and [`super::Vocabulary::read_refusal_of`]), and each
//! comparison asks whether two readings are one value, which does not depend on which is
//! called the first. The verdict per (pair, program, view) is `agree`, `disagree` (status 1, the
//! first difference of format [`super::PAIR_DIFFERENCE_FORMAT`]), `not-compared` (`no-answer`,
//! status 0, where a side gave no answer or answered `could-not-apply` or `horizon`, that side's
//! own row carrying its status; else the reason of a comparison both answered that did not
//! conclude, with a definition row's status for it, [`super::NotCompared::status`]), or
//! `both-differ-from-definition` (status 0): the two agree and both are `different` from the
//! definition there (a waived one included). That
//! verdict is the finding of the claim's fixed point: two implementations that agree while the
//! definition differs point at the definition's side, which two independent `different` rows
//! cannot show; the rows carry the definition's verdicts, and their statuses.
//!
//! A front end that compares no two answers' cells
//! ([`super::Vocabulary::compares_answer_cells`]) refuses a pair that shares an end view before
//! anything runs ([`pair_refusal`], read by [`super::front_end_compares`], so `check` reports it
//! too): such a pair would compare nothing there and report no difference. A pair of acceptance
//! views compares no cell, so every front end compares it.
//!
//! A pair reads no side of the definition, so it is compared where the definition gives no end
//! to compare (a run cut by its bounds or the clock, an `unknown`): each implementation in a pair
//! is asked there, for no channel, its views' rows stay the definition's `not-compared`, and its
//! answer is the pair's side (`super::command`). An implementation in no pair is not asked there.
//!
//! A pair is compared only where `compare` runs both of its implementations (`--only` selecting
//! one leaves it out), and a view outside its projection's domain is no pair's. The lock's
//! `[compare]` section holds each pair verdict as a `[[compare.pair]]` row after its
//! `[[compare.verdict]]` rows ([`pair_rows`]); a pair whose side's run gave no answer, or whose
//! definition run the clock stopped, keeps its recorded row, as the rows of that run do, but where
//! it now disagrees, which no host can change ([`kept_pairs`]).

use super::{
    AnswerRefusals, AnswersQuestion, Judged, NotCompared, PAIR_DIFFERENCE_FORMAT, RefusalJudged,
    Stated, StatedEnd, Vocabulary,
};
use crate::cli::{EXIT_NO, EXIT_YES};
use crate::manifest::{
    FlowManifest, ImplementationSection, ViewSection, WaiverOutcome, agreement_pairs,
};
use kink_patch::canonical_json;
use serde_json::{Value, json};
use std::collections::BTreeSet;

/// One implementation's answer on a program, as compare read it: the answer and its canonical
/// `refused`; `None` where its run gave none.
pub(super) type Side = Option<(Stated, Option<Value>)>;

/// The member of a document, and of a lock section, that holds the pairs' verdicts.
pub(super) const PAIRS: &str = "pairs";

/// The lock section's table of a pair row (`[[compare.pair]]`).
pub const PAIR_ROW: &str = "pair";

/// The pair verdicts, in the order a summary counts them.
pub(super) const PAIR_VERDICTS: [&str; 4] = [
    "holds",
    "does-not-hold",
    "both-differ-from-definition",
    "not-compared",
];

/// The outcomes of a view waiver, in the order a summary counts them.
pub(super) const WAIVER_OUTCOMES: [&str; 3] = [
    WaiverOutcome::Waived.as_str(),
    WaiverOutcome::Lapsed.as_str(),
    WaiverOutcome::NotWaived.as_str(),
];

/// The reason of a pair view one side of which gave no answer to compare.
const NO_ANSWER: &str = "no-answer";

/// What a front end that compares no two answers' cells says when asked to
/// ([`super::Vocabulary::compare_answers`]); [`pair_refusal`] refuses the declarations that would
/// ask it.
pub(super) const NO_ANSWER_COMPARISON: &str = "this front end compares an answer's cells with \
     the definition's ends only, not with another implementation's answer \
     (`Vocabulary::compare_answers`)";

/// Why `implementation` of `manifest` is a declaration a front end cannot compare, where the
/// front end compares no two answers' cells (`compares_cells` false): the first end view a pair
/// it is in (`agrees_with`, either side's) is compared under, which would compare nothing and be
/// reported as no difference. `None` where it is in no such pair, or the front end compares
/// cells. An acceptance view compares no cell, so a pair of acceptance views is compared by every
/// front end.
pub(super) fn pair_refusal(
    manifest: &FlowManifest,
    implementation: &ImplementationSection,
    compares_cells: bool,
) -> Option<String> {
    if compares_cells {
        return None;
    }
    let projections = manifest.projections();
    let implementations = &manifest.implementations;
    agreement_pairs(implementations)
        .into_iter()
        .filter(|&(first, second)| {
            implementations[first].name == implementation.name
                || implementations[second].name == implementation.name
        })
        .find_map(|(first, second)| {
            let (first, second) = (&implementations[first], &implementations[second]);
            crate::manifest::paired_views(first, second, &projections)
                .into_iter()
                .find(|view| !view.accepts)
                .map(|view| {
                    format!(
                        "implementation `{}`: the pair `{}` ~ `{}` (`agrees_with`) compares the \
                         end view `{}`, and {NO_ANSWER_COMPARISON}: compare the pair under its \
                         acceptance views alone, or with a front end that compares two answers",
                        implementation.name, first.name, second.name, view.name
                    )
                })
        })
}

/// The pairs of `selected` (the implementations compare runs, in the declaration's order) that
/// `agrees_with` declares, by their positions in `selected`; a pair one of whose sides is not
/// selected is none.
pub(super) fn selected_pairs(
    manifest: &FlowManifest,
    selected: &[&ImplementationSection],
) -> Vec<(usize, usize)> {
    let position = |index: usize| {
        selected
            .iter()
            .position(|implementation| implementation.name == manifest.implementations[index].name)
    };
    agreement_pairs(&manifest.implementations)
        .into_iter()
        .filter_map(|(first, second)| Some((position(first)?, position(second)?)))
        .collect()
}

/// The entry of `view` in an (implementation, program) row.
fn entry<'r>(row: &'r Value, view: &str) -> Option<&'r Value> {
    row["views"]
        .as_array()
        .into_iter()
        .flatten()
        .find(|entry| entry["view"] == view)
}

/// A pair view's comparison.
enum PairJudged {
    Agree,
    Disagree(Value),
    /// A side gave no answer to compare (reason `no-answer`, status 0: that side's own row
    /// carries the status of its failure, or of its answer).
    NoAnswer(String),
    /// Both sides answered and the comparison did not conclude: the reason, whose status is a
    /// definition row's for it ([`NotCompared::status`]).
    NotCompared(NotCompared),
}

/// The verdicts of every pair of `pairs` on one program (module documentation, "Pairs"): `rows`
/// and `sides` are the program's rows and answers, one per implementation of `selected`.
///
/// # Errors
///
/// A failure of a front end's comparison, which fails the command.
#[allow(clippy::too_many_arguments)]
pub(super) fn program_pairs(
    manifest: &FlowManifest,
    vocabulary: &dyn Vocabulary,
    pairs: &[(usize, usize)],
    selected: &[&ImplementationSection],
    program: &str,
    rows: &[Value],
    sides: &[Side],
    not_compared: &[String],
) -> Result<Vec<Value>, String> {
    let projections = manifest.projections();
    let mut verdicts = Vec::new();
    for &(first, second) in pairs {
        let implementations = [selected[first], selected[second]];
        for view in
            crate::manifest::paired_views(implementations[0], implementations[1], &projections)
        {
            let entries = [
                entry(&rows[first], &view.name),
                entry(&rows[second], &view.name),
            ];
            // A view outside its projection's domain, or whose membership is not decided, asks
            // nothing: it is no pair's.
            if entries.iter().flatten().any(|entry| {
                entry["reason"] == super::OUTSIDE_DOMAIN_REASON
                    || entry["reason"] == super::DOMAIN_UNDECIDED_REASON
            }) {
                continue;
            }
            let answered = |position: usize| {
                sides[position]
                    .as_ref()
                    .filter(|_| !rows[position]["failure"].is_object())
            };
            let judged = match (answered(first), answered(second)) {
                (Some(one), Some(other)) => judge(
                    vocabulary,
                    view,
                    implementations,
                    [one, other],
                    not_compared,
                )?,
                _ => {
                    let silent = [first, second]
                        .into_iter()
                        .zip(implementations)
                        .filter(|(position, _)| answered(*position).is_none())
                        .map(|(position, implementation)| {
                            match rows[position]["failure"]["kind"].as_str() {
                                Some(kind) => {
                                    format!("`{}`'s run failed ({kind})", implementation.name)
                                }
                                None => format!("`{}` was not asked", implementation.name),
                            }
                        })
                        .collect::<Vec<_>>();
                    PairJudged::NoAnswer(format!("{}: no answer to compare", silent.join(" and ")))
                }
            };
            let definition =
                entries.map(|entry| entry.map_or(Value::Null, |e| e["verdict"].clone()));
            let mut row = json!({
                "implementation": implementations[0].name,
                "agrees_with": implementations[1].name,
                "program": program,
                "view": view.name,
                "verdict": null,
                "difference": null,
                "reason": null,
                "detail": null,
                "status": EXIT_YES,
                "definition": definition,
            });
            match judged {
                PairJudged::Agree if definition.iter().all(|verdict| *verdict == "different") => {
                    row["verdict"] = json!("both-differ-from-definition");
                    row["detail"] = json!(
                        "the two answers agree, and both differ from the definition: the \
                         definition's side, or both implementations, is wrong here"
                    );
                }
                PairJudged::Agree => row["verdict"] = json!("holds"),
                PairJudged::Disagree(mut difference) => {
                    if let (Some((one, _)), Some((other, _))) = (answered(first), answered(second))
                    {
                        super::with_readings(
                            &mut difference,
                            ["implementation", "agrees_with"],
                            [&one.readings, &other.readings],
                        );
                    }
                    row["verdict"] = json!("does-not-hold");
                    row["difference"] = difference;
                    row["status"] = json!(EXIT_NO);
                }
                PairJudged::NoAnswer(detail) => {
                    row["verdict"] = json!("not-compared");
                    row["reason"] = json!(NO_ANSWER);
                    row["detail"] = json!(detail);
                }
                PairJudged::NotCompared(reason) => {
                    row["verdict"] = json!("not-compared");
                    row["reason"] = json!(reason.reason());
                    row["detail"] = json!(reason.detail());
                    row["status"] = json!(reason.status());
                }
            }
            verdicts.push(row);
        }
    }
    Ok(verdicts)
}

/// Whether an answer accepts (`stopped`, `final`) or rejects the program; `None` for one that
/// states neither (`horizon`, `could-not-apply`).
const fn accepts(stated: &Stated) -> Option<&'static str> {
    match &stated.end {
        StatedEnd::Ended(_) => Some("accepts"),
        StatedEnd::Rejected { .. } => Some("rejects"),
        StatedEnd::Horizon | StatedEnd::CouldNotApply(_) => None,
    }
}

/// The comparison of two answers under `view` (module documentation, "Pairs").
fn judge(
    vocabulary: &dyn Vocabulary,
    view: &ViewSection,
    implementations: [&ImplementationSection; 2],
    sides: [&(Stated, Option<Value>); 2],
    not_compared: &[String],
) -> Result<PairJudged, String> {
    let difference = |at: &str, first: Value, second: Value| {
        PairJudged::Disagree(json!({
            "format": PAIR_DIFFERENCE_FORMAT,
            "at": at,
            "implementation": first,
            "agrees_with": second,
        }))
    };
    let mut words = [""; 2];
    for (position, (stated, _)) in sides.iter().enumerate() {
        let Some(word) = accepts(stated) else {
            return Ok(PairJudged::NoAnswer(format!(
                "`{}` answered `{}`, which neither accepts nor rejects the program",
                implementations[position].name,
                stated.word()
            )));
        };
        words[position] = word;
    }
    if words[0] != words[1] {
        return Ok(difference("accepts", json!(words[0]), json!(words[1])));
    }
    if words[0] == "rejects" {
        let written = sides.map(|(stated, _)| match &stated.end {
            StatedEnd::Rejected {
                refused: Some(refused),
                ..
            } => Some(refused),
            _ => None,
        });
        return Ok(match (written, sides[0].1.as_ref(), sides[1].1.as_ref()) {
            ([Some(first), Some(second)], Some(one), Some(other)) => {
                match vocabulary.judge_answer_refusals(&AnswerRefusals {
                    implementations,
                    written: [first, second],
                    canonical: [one, other],
                })? {
                    RefusalJudged::Agree => PairJudged::Agree,
                    RefusalJudged::Different(difference) => PairJudged::Disagree(difference),
                    RefusalJudged::SeveralEnds(detail) | RefusalJudged::Undecided(detail) => {
                        PairJudged::NotCompared(NotCompared::Undecided(detail))
                    }
                }
            }
            // A refusal one side does not state is compared with nothing.
            _ => PairJudged::Agree,
        });
    }
    if view.accepts {
        return Ok(PairJudged::Agree);
    }
    let ends = sides.map(|(stated, _)| stated.word());
    if ends[0] != ends[1] {
        return Ok(difference("end", json!(ends[0]), json!(ends[1])));
    }
    let (Some(first), Some(second)) = (sides[0].0.cells.as_ref(), sides[1].0.cells.as_ref()) else {
        return Ok(PairJudged::NoAnswer(
            "an answer an end view compares states no `cells`".to_owned(),
        ));
    };
    Ok(
        match vocabulary.compare_answers(&AnswersQuestion {
            implementations,
            view,
            cells: [first, second],
            not_compared,
        })? {
            Judged::Equal {
                compared_cells: 0, ..
            } => PairJudged::NotCompared(NotCompared::ComparedNothing(
                "the view compares no cell both answers state: a comparison of nothing is no \
                 agreement"
                    .to_owned(),
            )),
            Judged::Equal { .. } => PairJudged::Agree,
            Judged::Different { difference, .. } => PairJudged::Disagree(difference),
            Judged::NotCompared(reason) => PairJudged::NotCompared(reason),
        },
    )
}

/// Each view waiver of `selected` read against its verdict in `rows` (module documentation,
/// "Waived views"): the entry of the view gets `waiver`, `{cites, reason, ticket, outcome}`, and the
/// value is the document's `waivers`, one per waiver, `{check: "view", implementation, program,
/// view, cites, reason, ticket, outcome, verdict}` (`verdict` null where the row has no entry of the
/// view).
pub(super) fn with_waivers(selected: &[&ImplementationSection], rows: &mut [Value]) -> Vec<Value> {
    let mut waivers = Vec::new();
    for implementation in selected {
        for difference in &implementation.differences {
            let row = rows.iter_mut().find(|row| {
                row["implementation"] == implementation.name.as_str()
                    && row["program"] == difference.program.as_str()
            });
            let entry = row.and_then(|row| {
                row["views"]
                    .as_array_mut()
                    .into_iter()
                    .flatten()
                    .find(|entry| entry["view"] == difference.view.as_str())
            });
            let verdict = entry
                .as_ref()
                .map_or(Value::Null, |entry| entry["verdict"].clone());
            let outcome = match verdict.as_str() {
                Some("different") => WaiverOutcome::Waived,
                Some("equal") => WaiverOutcome::Lapsed,
                _ => WaiverOutcome::NotWaived,
            }
            .as_str();
            if let Some(entry) = entry {
                entry["waiver"] = json!({
                    "cites": difference.cites,
                    "reason": difference.reason,
                    "ticket": difference.ticket,
                    "outcome": outcome,
                });
            }
            waivers.push(json!({
                "check": "view",
                "implementation": implementation.name,
                "program": difference.program,
                "view": difference.view,
                "cites": difference.cites,
                "reason": difference.reason,
                "ticket": difference.ticket,
                "outcome": outcome,
                "verdict": verdict,
            }));
        }
    }
    waivers
}

/// The status a view entry's `waiver` gives it, beside its verdict's: `Some(0)` for a waived
/// `different` (in place of the verdict's), `Some(1)` for a lapsed waiver (joined with the
/// verdict's, whether or not the view is required), `None` otherwise (the verdict's own).
pub(super) fn waiver_status(entry: &Value) -> Option<u8> {
    let outcome = &entry["waiver"]["outcome"];
    if outcome == WaiverOutcome::Waived.as_str() {
        Some(EXIT_YES)
    } else if outcome == WaiverOutcome::Lapsed.as_str() {
        Some(EXIT_NO)
    } else {
        None
    }
}

/// The counts of a summary: each pair verdict over `pairs`, and each outcome over `waivers`;
/// `None` for a member a document does not have.
pub(super) fn counts(pairs: Option<&[Value]>, waivers: Option<&[Value]>) -> [Option<Value>; 2] {
    let count = |rows: &[Value], key: &str, values: &[&str]| {
        let mut counts = serde_json::Map::new();
        for value in values {
            counts.insert(
                (*value).into(),
                json!(rows.iter().filter(|row| row[key] == *value).count()),
            );
        }
        Value::Object(counts)
    };
    [
        pairs.map(|pairs| count(pairs, "verdict", &PAIR_VERDICTS)),
        waivers.map(|waivers| count(waivers, "outcome", &WAIVER_OUTCOMES)),
    ]
}

/// The id of a pair row: its (implementation, agrees_with, program, view) as one JSON array.
fn pair_id(row: &Value) -> String {
    let field = |key: &str| row[key].as_str().unwrap_or_default();
    json!([
        field("implementation"),
        field("agrees_with"),
        field("program"),
        field("view")
    ])
    .to_string()
}

/// The pair rows of a compare document's lock section, in the document's order: `{implementation,
/// agrees_with, program, view, verdict, reason, difference}`, `reason` a `not-compared` verdict's
/// and `difference` canonical JSON, as a verdict row's are. A pair's `detail` is words, never
/// recorded. The rows are `pair_verdicts` where a lock set them ([`kept_pairs`]), else the live
/// ones.
#[must_use]
pub fn pair_rows(document: &Value) -> Vec<Value> {
    if let Some(rows) = document["pair_verdicts"].as_array() {
        return rows.clone();
    }
    document[PAIRS]
        .as_array()
        .into_iter()
        .flatten()
        .map(|pair| {
            json!({
                "implementation": pair["implementation"],
                "agrees_with": pair["agrees_with"],
                "program": pair["program"],
                "view": pair["view"],
                "verdict": pair["verdict"],
                "reason": if pair["verdict"] == "not-compared" { pair["reason"].clone() } else { Value::Null },
                "difference": if pair["difference"].is_null() {
                    Value::Null
                } else {
                    json!(canonical_json(&pair["difference"]))
                },
            })
        })
        .collect()
}

/// The recorded pair rows of `recorded` (a lock's `[compare]` section), each as JSON.
fn recorded_pairs(recorded: Option<&toml::Table>) -> Vec<Value> {
    recorded
        .and_then(|table| table.get(PAIR_ROW))
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|row| serde_json::to_value(row).ok())
        .map(|mut row| {
            for key in ["reason", "difference"] {
                if row.get(key).is_none() {
                    row[key] = Value::Null;
                }
            }
            row
        })
        .collect()
}

/// The pair rows the lock section holds after a run: each live row ([`pair_rows`]), but the
/// recorded row of a pair one of whose (implementation, program) rows rests on a run that gave no
/// answer (`undecided`, [`super::keep`]): no verdict of it was decided on this host, so none can
/// contradict the record. A live `disagree` is the exception: both sides answered and differ,
/// which holds against any side of the definition another host's run gives (that side only turns
/// an `agree` into `both-differ-from-definition`), so it is decided and replaces the record. A
/// pair with no recorded row has its live row.
pub(super) fn kept_pairs(
    recorded: Option<&toml::Table>,
    document: &Value,
    undecided: &BTreeSet<(String, String)>,
) -> Vec<Value> {
    let recorded = recorded_pairs(recorded);
    pair_rows(document)
        .into_iter()
        .map(|live| {
            let program = live["program"].as_str().unwrap_or_default().to_owned();
            let rests = ["implementation", "agrees_with"].iter().any(|key| {
                undecided.contains(&(
                    live[*key].as_str().unwrap_or_default().to_owned(),
                    program.clone(),
                ))
            });
            // A live `disagree` is decided whatever the host: both sides answered, and two answers
            // that differ differ against every definition side, so it is never kept over.
            if rests
                && live["verdict"] != "does-not-hold"
                && let Some(row) = recorded.iter().find(|row| pair_id(row) == pair_id(&live))
            {
                let mut row = row.clone();
                if let Some(members) = row.as_object_mut() {
                    members.retain(|key, _| live.get(key).is_some());
                }
                return row;
            }
            live
        })
        .collect()
}

/// Each pair row a run gives (`document`, after [`super::keep`]) that differs from the one
/// `recorded` holds, or that it does not hold: `{implementation, agrees_with, program, view,
/// recorded, now}`, each side `{verdict, reason, difference}` (`recorded` null for a pair the
/// section does not hold), in the document's order. The lock's `pair_changes`, which `--locked
/// --only` (comparing the rows it selected, not the whole section) decides by: a pair is compared
/// only where both its implementations are selected, so every live pair row is one it selected.
#[must_use]
pub fn pair_changes(recorded: Option<&toml::Table>, document: &Value) -> Vec<Value> {
    let recorded = recorded_pairs(recorded);
    let compared = |row: &Value| json!({"verdict": row["verdict"], "reason": row["reason"], "difference": row["difference"]});
    pair_rows(document)
        .iter()
        .filter_map(|live| {
            let before = recorded
                .iter()
                .find(|row| pair_id(row) == pair_id(live))
                .map(compared);
            let now = compared(live);
            (before.as_ref() != Some(&now)).then(|| {
                json!({
                    "implementation": live["implementation"],
                    "agrees_with": live["agrees_with"],
                    "program": live["program"],
                    "view": live["view"],
                    "recorded": before,
                    "now": now,
                })
            })
        })
        .collect()
}

/// The stderr lines of a stale lock's `pair_changes`: `PATH: FIRST ~ SECOND PROGRAM VIEW: pair
/// recorded VERDICT, now VERDICT`.
#[must_use]
pub fn pair_change_lines(path: &str, lock: &Value) -> Vec<String> {
    let verdict = |side: &Value| match (side["verdict"].as_str(), side["reason"].as_str()) {
        (None, _) => "nothing".to_owned(),
        (Some(verdict), Some(reason)) => format!("{verdict} ({reason})"),
        (Some(verdict), None) if !side["difference"].is_null() => {
            format!(
                "{verdict} {}",
                side["difference"].as_str().unwrap_or_default()
            )
        }
        (Some(verdict), None) => verdict.to_owned(),
    };
    lock["pair_changes"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|change| {
            let field = |key: &str| change[key].as_str().unwrap_or("?");
            format!(
                "{path}: {} ~ {} {} {}: pair recorded {}, now {}",
                field("implementation"),
                field("agrees_with"),
                field("program"),
                field("view"),
                verdict(&change["recorded"]),
                verdict(&change["now"])
            )
        })
        .collect()
}

/// The `--output text` lines of a document's pairs, one per pair verdict: `FIRST ~ SECOND PROGRAM
/// VIEW: VERDICT`, with a disagreement's first difference and a `not-compared` verdict's detail.
pub(super) fn pair_lines(document: &Value) -> Vec<String> {
    let text = |value: &Value| match value {
        Value::String(text) => text.clone(),
        Value::Null => "?".to_owned(),
        other => other.to_string(),
    };
    document[PAIRS]
        .as_array()
        .into_iter()
        .flatten()
        .map(|pair| {
            let (first, second) = (text(&pair["implementation"]), text(&pair["agrees_with"]));
            let verdict = text(&pair["verdict"]);
            let detail = match verdict.as_str() {
                "does-not-hold" => {
                    let difference = &pair["difference"];
                    let at = match difference["at"].as_str() {
                        Some("cell") => format!("cell `{}`", text(&difference["cell"])),
                        Some(at) => at.to_owned(),
                        None => "?".to_owned(),
                    };
                    format!(
                        " at {at}: {first} {}, {second} {}",
                        text(&difference["implementation"]),
                        text(&difference["agrees_with"])
                    )
                }
                "not-compared" => format!(
                    " ({}): {}",
                    text(&pair["reason"]),
                    pair["detail"].as_str().unwrap_or_default()
                ),
                _ => String::new(),
            };
            format!(
                "{first} ~ {second} {} {}: {verdict}{detail}",
                text(&pair["program"]),
                text(&pair["view"])
            )
        })
        .collect()
}

/// The `--output text` lines of the view waivers no view entry carries: one per waiver whose
/// row has no verdict of its view (`not-waived` with a null `verdict`).
pub(super) fn waiver_lines(document: &Value) -> Vec<String> {
    document["waivers"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|waiver| waiver["verdict"].is_null())
        .map(|waiver| {
            format!(
                "{} {} {}: waiver not-waived (no verdict): {}",
                waiver["implementation"].as_str().unwrap_or("?"),
                waiver["program"].as_str().unwrap_or("?"),
                waiver["view"].as_str().unwrap_or("?"),
                super::quoted_line(waiver["reason"].as_str().unwrap_or_default())
            )
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{PairJudged, judge};
    use crate::admit::InputFiles;
    use crate::compare::{
        EndWord, Judged, Question, Stated, StatedEnd, TraceAnswer, TraceQuestion, Vocabulary,
    };
    use crate::manifest::{Given, ImplementationSection, Program, ViewSection};
    use k_rust::kore::ast::Pattern;
    use serde_json::{Value, json};

    /// A front end with only what every front end has: the pair comparisons are its defaults,
    /// as the krs front end's are.
    struct Defaults;

    impl Vocabulary for Defaults {
        fn check(&self, _: &ImplementationSection) -> Result<(), String> {
            Ok(())
        }
        fn start(&self, _: &Pattern) -> Result<Value, String> {
            unreachable!()
        }
        fn inputs(&self, _: &Program, _: &mut dyn InputFiles) -> Result<Value, String> {
            unreachable!()
        }
        fn read_answer(&self, _: &ImplementationSection, _: &Value) -> Result<(), String> {
            unreachable!()
        }
        fn compare(&self, _: &Question<'_>) -> Result<Judged, String> {
            unreachable!()
        }
        fn observe_request(&self, _: &[String]) -> Result<Vec<Value>, String> {
            unreachable!()
        }
        fn judge_trace(&self, _: &TraceQuestion<'_>) -> Result<TraceAnswer, String> {
            unreachable!()
        }
    }

    fn view(accepts: bool) -> ViewSection {
        ViewSection {
            name: "v".to_owned(),
            required: true,
            channels: None,
            accepts,
            front_end: serde_json::Map::new(),
            projection: None,
        }
    }

    fn implementation(name: &str) -> ImplementationSection {
        ImplementationSection {
            name: name.to_owned(),
            command: vec!["x".to_owned()],
            given: Given::Inputs,
            omits: Vec::new(),
            identity: None,
            answers: None,
            time_ms: None,
            views: vec![view(true)],
            differences: Vec::new(),
            agrees_with: Vec::new(),
        }
    }

    fn ended(cells: Value) -> (Stated, Option<Value>) {
        (
            Stated {
                end: StatedEnd::Ended(EndWord::Final),
                cells: Some(cells),
                observations: None,
                metrics: None,
                readings: Default::default(),
            },
            None,
        )
    }

    fn rejected(refused: Value) -> (Stated, Option<Value>) {
        (
            Stated {
                end: StatedEnd::Rejected {
                    message: None,
                    refused: Some(refused.clone()),
                },
                cells: None,
                observations: None,
                metrics: None,
                readings: Default::default(),
            },
            Some(refused),
        )
    }

    /// The verdict, and the first difference's `at`, of `one` against `other` under `view`.
    fn judged(
        view: &ViewSection,
        one: &(Stated, Option<Value>),
        other: &(Stated, Option<Value>),
    ) -> Value {
        let (a, b) = (implementation("a"), implementation("b"));
        match judge(&Defaults, view, [&a, &b], [one, other], &[]).unwrap() {
            PairJudged::Agree => json!(["holds"]),
            PairJudged::Disagree(difference) => json!(["does-not-hold", difference["at"]]),
            PairJudged::NoAnswer(_) => json!(["not-compared", super::NO_ANSWER, 0]),
            PairJudged::NotCompared(reason) => {
                json!(["not-compared", reason.reason(), reason.status()])
            }
        }
    }

    /// A front end that compares no two answers' cells (the default, as krs's is) refuses a
    /// pair sharing an end view before anything runs (stage `implementation`, reason
    /// `unsupported-front-end`, naming the view), from either side, and admits a pair of
    /// acceptance views; kink-flow's own front end (no vocabulary) admits both.
    #[test]
    fn the_default_front_end_refuses_a_pair_of_end_views() {
        let flow = |views: &str| {
            let implementation = |name: &str, keys: &str| {
                format!(
                    "[[implementation]]\nname = \"{name}\"\ncommand = [\"x\"]\ngiven = \
                     \"inputs\"\nviews = [{views}]\n{keys}\n"
                )
            };
            crate::manifest::FlowManifest::decode(
                &format!(
                    "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n\n{}{}",
                    implementation("a", ""),
                    implementation("b", "agrees_with = \"a\"\n")
                ),
                std::path::Path::new("."),
            )
            .unwrap()
        };
        let end = flow(
            "{ name = \"accepts\", kind = \"accepts\" }, { name = \"out\", compare = [\"pc\"] }",
        );
        for implementation in &end.implementations {
            let refusal = crate::compare::front_end_compares(&end, implementation, Some(&Defaults))
                .expect_err("the pair's end view is refused");
            assert_eq!(refusal.reason, "unsupported-front-end");
            assert!(
                refusal.detail.starts_with(&format!(
                    "implementation `{}`: the pair `a` ~ `b` (`agrees_with`) compares the end \
                     view `out`, and this front end compares an answer's cells with the \
                     definition's ends only",
                    implementation.name
                )),
                "{}",
                refusal.detail
            );
        }
        let acceptance = flow("{ name = \"accepts\", kind = \"accepts\" }");
        for implementation in &acceptance.implementations {
            assert!(
                crate::compare::front_end_compares(&acceptance, implementation, Some(&Defaults))
                    .is_ok()
            );
        }
    }

    /// A front end that compares no two answers' cells (the default, as krs's is) still compares a
    /// pair's acceptance and refused ends: two refusals of one end whose reasons are other
    /// documents are not decided, status 3 as a definition row's `undecided` is, never a pass;
    /// refusals of other ends differ, and equal documents agree.
    #[test]
    fn the_default_front_end_compares_acceptance_and_refused_ends() {
        let accepts = ended(json!({"x": 1}));
        let refused = |end: &str, reason: Value| rejected(json!({"end": end, "reason": reason}));
        let (acceptance, end) = (view(true), view(false));
        assert_eq!(judged(&acceptance, &accepts, &accepts), json!(["holds"]));
        assert_eq!(
            judged(&acceptance, &accepts, &refused("e", Value::Null)),
            json!(["does-not-hold", "accepts"])
        );
        assert_eq!(
            judged(
                &acceptance,
                &refused("e", json!(1)),
                &refused("f", json!(1))
            ),
            json!(["does-not-hold", "refused"])
        );
        assert_eq!(
            judged(
                &acceptance,
                &refused("e", json!(1)),
                &refused("e", json!(1))
            ),
            json!(["holds"])
        );
        assert_eq!(
            judged(&end, &refused("e", json!(1)), &refused("e", json!(2))),
            json!(["not-compared", "undecided", 3])
        );
        assert_eq!(
            judged(
                &acceptance,
                &refused("e", json!(1)),
                &refused("e", Value::Null)
            ),
            json!(["holds"])
        );
    }
}
