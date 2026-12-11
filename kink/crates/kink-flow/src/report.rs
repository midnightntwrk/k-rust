//! The survivor report (flow README 5.7): what the run document says about each mutation that
//! no program killed, and the `report` command, which prints the last run's document again.
//!
//! The run document (`kink-flow run`, [`crate::search`]) is the report. Beyond the kill
//! search's own fields it carries, for every mutation that is not `killed`, what an LLM needs to
//! write a program that kills it:
//!
//! - `rules`: each edited rule's file, lines, label and K text before and after the edit,
//!   sliced from the file's K view by the sentence's span (F-04's [`EditedRule`], F-10's view),
//!   so no K printer is involved and the text is exactly what the specification and the
//!   mutation list say;
//! - `witnesses`: the comparable programs whose cached coverage witnesses the mutant's compiled
//!   edit (kink-campaign `CompiledEdit`, [`crate::search`] step 2): programs that applied a
//!   removed axiom's sentence (k-rust `applied`) when its edit is confined to its right-hand side
//!   or `ensures`, programs that matched it (`matched`) otherwise, every program for an edit that
//!   is not site-local; read from the command's live call, or from the
//!   outcome file on a row tier 1 decided with no call, and `null` when there is neither;
//! - `witnesses_global`: whether the edit is not site-local (an equation's left-hand side or
//!   attribute, a removed or inserted equation, a declaration, ...), so that every program is a
//!   witness whatever its coverage reaches, since a changed pattern can match terms no baseline
//!   run tried; `null` when `witnesses` is `null` or no program is comparable;
//! - `executed`: each program the mutant ran on, with its outcome and, when the outcome is
//!   neither `agree` nor `distinguish`, a `cause` read from the runner's evidence for that run;
//! - `action`: what the status asks of the LLM.
//!
//! A mutation that states the verdict it expects (`expect`, [`crate::Expect`]) has its
//! expectation checked against its row's status ([`mutation_expectation`]): `met`, `unmet` or
//! `inconclusive`, in the row's `expectation` and the document's `expectations`. It changes no
//! status, no digest, no key and no lock line: it is checked again from the row on every run,
//! cached or live, and joins only the exit status (`crate::cli::run_status`).
//!
//! At the top level, `survivors` names the mutations no program killed that a new program could
//! kill (status `survived`, `timeout` or `unknown`), `unusable_programs` lists once every
//! program that cannot kill (its result class is not `comparable`), with its class and cause,
//! and `untargeted_rules` the rules no mutation of the list targets (flow F-13).
//!
//! Flow F-13 (version 3): an executed entry's `slots` names each oracle slot
//! ([`slots_value`]); a stopped run's cause carries its leaf census ([`census_clause`]).
//!
//! Re-pin R0c-fix-2 (version 4): every resolved mutation's row carries `removed_claims`
//! ([`claims_value`]): the trusted claims its edit leaves unbacked, which the mutant every
//! program runs on does not carry (`removed`), and those no removal takes away, which refuse the
//! mutant (`unsupported`, status `unknown`, reason `unsupported-claims`).
//!
//! Re-pin R0c-fix-3 (version 5): every resolved mutation's row carries `inconsistent_pairs`,
//! each `{first, second, position, reason, differs}`: the pairs of equations k-rust's
//! critical-pair check does not show to join, which refuse a mutant that is not a theory with
//! models (status `not-admitted`, kink-native `consistency`); empty otherwise. `differs` says
//! whether the check shows the pair to differ: the reason is `inconsistent-mutant` when some pair
//! does, and `consistency-open` when the check decided none (not shown to be a slip, nor shown
//! not to be one: a pair whose conditions the check could not decide may still give two values). Neither has a verdict.
//!
//! Re-pin L2-2-fix-1 (version 6): every row whose patch applies carries `typing_diagnostics`
//! ([`typing_diagnostics_value`]): the edited rules' errors in compilation's typing view, which
//! refuse nothing (compilation decides whether the mutant is valid); empty otherwise.
//!
//! Re-pin adoption A-1 (version 9): an executed entry of a live run whose mutant run lists a
//! contradicted claim carries `specification_diagnostics` ([`specification_diagnostics_value`]),
//! and one whose run took an undecided solver answer carries `smt_unknowns`; a program's row
//! (in `programs`, from its result record) carries both always.
//!
//! fz26 KINK-BASELINE-FINDINGS (version 10): the document carries `data`, the baseline's full
//! critical-pair check under the flow's `[spec] assume_joined`; a mutation made `unknown` with
//! reason `baseline-findings` lists the unnamed `findings`; and a `comparable` program row is
//! marked `unable_to_kill: "baseline-findings"` while such a finding is left.
//!
//! kink27 R5-WEAKENING (version 11): a mutation whose edit only weakens the specification (it
//! deletes equations of functions or lemmas, or replaces one by an instance of itself: a narrower
//! pattern or `requires`) has the status `unkillable` with reason `weakening`, runs nothing, and
//! its row's `weakening` names each edited equation or lemma (null on every other row); a mutant run's cause names the function whose
//! application an indeterminate leaf holds unreduced ([`executed_cause`]). Since version 28 an
//! edit whose `requires` adds only conditions that hold under every valuation of their variables
//! keeps its equation (kind `valid-condition`), and a mutation of only such edits is `equivalent`
//! with reason `valid-condition`.
//!
//! CF-03 (version 15): a run of a definition whose short-circuit analysis flags a rule is judged
//! by k-rust's `shortCircuitReadings` list of that run, so `spec.exclusion` no longer names the
//! short-circuit reading (the check and coverage documents' `spec.short_circuit` name the flagged
//! rules); an executed entry whose mutant run lists readings that count against it carries
//! `short_circuit_readings` (`crate::exclusion::readings_value`), and its cause names the step;
//! a program's row carries its baseline run's (`coverage`).
//!
//! CF-16 (version 12): every executed entry of a compared program carries `difference`, the kill
//! evidence of a distinguishing one (null otherwise; [`crate::evidence`]): the first differing
//! cell path between an end of one side outside the other's set and its nearest end there, both
//! values as K text (KORE as fallback), bounded, and each end's computation head and class. It is
//! computed at kill time, live, and stored in the killing program's tier-1 record, so a cached
//! kill shows it too, as does a one-sided kill (from the run's one-sided ends, which killed). A
//! distinguishing slot's `sides` is no longer null for a cached or one-sided kill: it is read from
//! the difference ([`slots_value`]). A program's row carries `ends`, each end's `{head, class}`.
//!
//! CF-23 (version 15): the document carries `schedule`, `first-kill` or `full` (`run --full`),
//! and `matrix`, the kill matrix of a full run per comparable program ([`matrix`]; null under
//! first-kill); every row carries `killed_by`, every killing program in corpus order under
//! `full` (null under first-kill and on a row no fold decided). A full row's `executed` lists
//! every program in corpus order, its cached and live cells merged.
//!
//! Version 27: the cause of a mutant run's undecided end names the application of an edited
//! function that a stuck, undefined-step, indeterminate or stop leaf holds unreduced, with its
//! arguments
//! ([`executed_cause`]), and an `unknown` row every undecided program of which, live or from the
//! outcome cache, is undecided by such applications ([`open_application_cause`]: every leaf whose
//! path is incomplete holds one) has the reason `open-application`, with its own `action`, as
//! `stack-stop` has. A program's `mismatches` entry names each side's `open_application`, and a
//! `run --verify` row has the reason `run` gives its cold call (`stack-stop`,
//! `open-application`).
//!
//! Version 29 (the killer record, [`crate::lock`]): the document carries `lock`, null without
//! `--lock`, else `{path, status, reason, header, changes}`: `status` `created`, `written`,
//! `unchanged`, `stale` (under `--locked`, a finding) or `not-written`, `reason` (`only`, `verify`,
//! `stopped`, `refused`, `write-failed` or `locked`) when nothing was written, `header` whether
//! the lines before the first mutation differ, `changes` each mutation whose `(status, killer,
//! reason)` differs, `{mutation, recorded, now}`; a lock that does not decode is `{path, outcome:
//! "refused", detail}` and refuses the run. Every row carries `recorded_killer`, the lock's killer
//! or null, and `killer_change`: null when the killer is the recorded one, else `no-record`,
//! `not-in-corpus`, `not-comparable` (with `unusable_killer`, `source` `record`),
//! `clock-stopped`, `no-longer-kills` or `not-run`. The document's `order` leaves: the search
//! order is fixed.
//!
//! Version 23: an executed entry of a live run on which kink's own solver questions about
//! it (its leaf feasibility and observation decider, kink-campaign
//! `RunNotes::decider_smt_unknowns`) took an undecided answer carries `decider_smt_unknowns`, and
//! a program's row carries its baseline run's always; reported, never an exclusion, as
//! `smt_unknowns` is.
//!
//! Nothing here reads or changes a verdict: every status is the kill search's, which is the
//! campaign runner's fold over live and cached outcomes (README 7.5.3).

use crate::outcomes::slot_name;
use crate::{
    cli::{CommandSpelling, Verb},
    evidence::{EndReader, HEAD_CAP},
    manifest::{Budget, FlowManifest},
    mutation::{EditedRule, InvalidReason, Mutation, RuleText},
    results::{ResultClass, corpus_cache_directory, kebab, non_value_text},
    search::REPORT_FILE,
};
use kink_campaign::{
    CrossCause, CrossEnd, CrossRefusal, ExecutionFailureKind, FinalResult, LeafCensus, Observation,
    ObservationVerdict, OracleOutcome, OracleSide, OracleValue, SideRun, TestEvidence, TestRun,
};
use kink_native::{bridge::OpenApplication, execution::SolverProfile};
use kink_patch::{Baseline, Claim, SentenceOrigin, TypingDiagnostic, Withdrawal};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

/// The `schema` of the run document, which is also the report.
pub const RUN_SCHEMA: &str = "kink-flow-run";

/// The `cycle_cells` member of the check and run documents (Foldiboy round 4, R4-2; README,
/// "What a run compares where it looks for a return"): `{cycle_states, cells}`, each cell
/// `{cell, path, status}` with `status` `blanked`, `read` (and `reader`, the first rule or
/// equation of the definition found to read it) or `kept` (and `kept_by`, every read of the run
/// that keeps it); `{error}` where the report could not be read.
#[must_use]
pub fn cycle_cells_value(report: &Result<kink_campaign::CycleCells, String>) -> Value {
    use k_rust::k_rust_backend::rewrite::{CellReader, EquationKey, EquationTheory, RuleClause};
    use kink_campaign::{CycleCellKeeper, CycleCellStatus};
    let report = match report {
        Ok(report) => report,
        Err(error) => return json!({"error": error}),
    };
    let reader = |reader: &CellReader| match reader {
        CellReader::Rule {
            rule,
            position,
            clause,
        } => {
            let (name, variables, at) = match clause {
                RuleClause::Root => ("root", Vec::new(), None),
                RuleClause::Pattern { at } => ("pattern", Vec::new(), Some(at.clone())),
                RuleClause::Repeated { variable } => ("repeated", vec![variable.clone()], None),
                RuleClause::Existential { variable } => {
                    ("existential", vec![variable.clone()], None)
                }
                RuleClause::Requires { variable } => ("requires", vec![variable.clone()], None),
                RuleClause::Ensures { variables } => ("ensures", variables.clone(), None),
                RuleClause::RightSide { variables } => ("right-side", variables.clone(), None),
                RuleClause::RightSideShape => ("right-side-shape", Vec::new(), None),
            };
            json!({
                "kind": "rule",
                "rule_label": rule,
                "position": position,
                "clause": name,
                "variables": variables,
                "at": at,
                "text": reader.to_string(),
            })
        }
        CellReader::Equation {
            theory,
            key,
            equation,
            position,
        } => json!({
            "kind": "equation",
            "theory": match theory {
                EquationTheory::Function => "function",
                EquationTheory::Simplification => "simplification",
                EquationTheory::Ceil => "ceil",
                EquationTheory::Predicate => "predicate",
            },
            "key": match key {
                EquationKey::Symbol(symbol) => json!({"symbol": symbol}),
                EquationKey::Variable => json!("variable"),
                EquationKey::And => json!("conjunction"),
                EquationKey::Names(symbol) => json!({"names": symbol}),
            },
            "equation_label": equation,
            "position": position,
            "text": reader.to_string(),
        }),
    };
    let keeper = |keeper: &CycleCellKeeper| match keeper {
        CycleCellKeeper::Point { channel, cell } => {
            json!({"kind": "point", "channel": channel, "cell": cell})
        }
        CycleCellKeeper::Log { channel, cell } => {
            json!({"kind": "log", "channel": channel, "cell": cell})
        }
        CycleCellKeeper::Functions { cell } => json!({"kind": "observer-functions", "cell": cell}),
        CycleCellKeeper::StopCondition { cell } => {
            json!({"kind": "stop-condition", "cell": cell})
        }
    };
    let cells = report
        .cells
        .iter()
        .map(|cell| {
            let mut value = json!({"cell": cell.name, "path": cell.path});
            match &cell.status {
                CycleCellStatus::Blanked => value["status"] = json!("blanked"),
                CycleCellStatus::Read(found) => {
                    value["status"] = json!("read");
                    value["reader"] = reader(found);
                }
                CycleCellStatus::Kept(keepers) => {
                    value["status"] = json!("kept");
                    value["kept_by"] = keepers.iter().map(keeper).collect();
                }
            }
            value
        })
        .collect::<Vec<_>>();
    json!({"cycle_states": report.cycle_states, "cells": cells})
}

/// The name of the observation slot of an executed entry's `slots`, after the end slots
/// ([`crate::observed::ResultProjection::slots`]), under `[observe]`.
pub const OBSERVATION_SLOT: &str = "observations";

/// The name of the determinacy slot of an executed entry's `slots`, after every other slot, under
/// `[run] determinacy` (kink-campaign `RunOptions::determinacy`; kink `trust.md`, "What a
/// determinacy kill trusts").
pub const DETERMINACY_SLOT: &str = "determinacy";

/// Every slot of a pair by name, in slot order: the end slots `ends`
/// ([`crate::observed::ResultProjection::slots`]), then [`OBSERVATION_SLOT`] under `[observe]`
/// (`observed`), then [`DETERMINACY_SLOT`] under `[run] determinacy` (`determinacy`), the order
/// kink-campaign appends them in. A reader names a slot by this list, never by its index alone,
/// since the slot after the end slots is the observation slot or the determinacy slot by what the
/// flow declares.
#[must_use]
pub fn slot_names(ends: [&'static str; 2], observed: bool, determinacy: bool) -> Vec<&'static str> {
    let mut names = ends.to_vec();
    if observed {
        names.push(OBSERVATION_SLOT);
    }
    if determinacy {
        names.push(DETERMINACY_SLOT);
    }
    names
}

/// What a distinguishing determinacy slot's `subjects` say ([`slots_value`]): it distinguishes
/// only where the baseline's complete run read no value the definition leaves open and the
/// mutant's run reached one (kink-campaign `determinacy_outcome`).
fn determinacy_subjects() -> Value {
    json!({"baseline": "decided", "mutant": "open"})
}

/// The cause of a determinacy slot that is neither `agree` nor `distinguish`: one of the two runs
/// is no evidence of whether only the mutant's reaches a value the definition leaves open.
pub const DETERMINACY_UNKNOWN: &str = "whether only the mutant's run reaches a value the \
     definition's decisions leave open is not decided: the baseline's run reads one, is excluded \
     or is incomplete, or the mutant's run is excluded otherwise, is not ground, or is incomplete \
     without reaching one";

/// The observation slot's verdict of a run's notes (kink-campaign `RunNotes::observation`), when
/// the pair judged it.
#[must_use]
pub fn observation_verdict(notes: &kink_campaign::RunNotes) -> Option<&ObservationVerdict> {
    match &notes.observation {
        Some(Observation::Compared(comparison)) => comparison.verdict.as_ref(),
        _ => None,
    }
}

/// What the observation slot reports beside its outcome, as an executed entry's slot and an
/// outcome record keep it: `{position: {channel, index, at_end}}` where it distinguished, with
/// `outside` (kink-campaign `Outside::name`) where the two sides' prefix sets differ,
/// `{horizon: {<channel>: {elements, opening}}}` where it agreed and some channel's agreement
/// rests on the baseline's horizon, each with the number of elements agreed on and why the
/// baseline's channel opened there (kink-campaign `Opening::name`), `{cause}` where it was
/// unknown; null otherwise (an agreement to every channel's end).
#[must_use]
pub fn observation_slot(verdict: &ObservationVerdict) -> Value {
    match verdict.outcome {
        OracleOutcome::Distinguish => verdict.position.as_ref().map_or(Value::Null, |position| {
            let mut slot = json!({"position": {
                "channel": position.channel,
                "index": position.index,
                "at_end": position.at_end,
            }});
            // A difference of prefix sets names the side whose prefix the other lacks.
            if let Some(outside) = position.outside {
                slot["position"]["outside"] = json!(outside.name());
            }
            slot
        }),
        OracleOutcome::Agree if !verdict.horizon.is_empty() => {
            let horizon = verdict
                .horizon
                .iter()
                .map(|(channel, at)| (channel.clone(), at.value()))
                .collect::<serde_json::Map<_, _>>();
            json!({"horizon": horizon})
        }
        OracleOutcome::Unknown => verdict
            .cause
            .as_ref()
            .map_or(Value::Null, |cause| json!({"cause": cause})),
        _ => Value::Null,
    }
}

/// `slots` (an executed entry's) with the members of `observation` ([`observation_slot`]) added to
/// its observation slot; unchanged when `observation` is null or there is no such slot.
pub fn with_observation(slots: &mut Value, observation: &Value) {
    let (Some(slot), Some(members)) = (
        slots
            .get_mut(OBSERVATION_SLOT)
            .and_then(Value::as_object_mut),
        observation.as_object(),
    ) else {
        return;
    };
    for (name, value) in members {
        slot.insert(name.clone(), value.clone());
    }
}

/// The run document's `kills_contradicted_later` (Foldiboy round 3, R3-3): each program whose
/// request on a mutant killed at a mark, on the facts known at its point, then went on (a
/// narrower projection needed the run past it), completed, and found a contradicted claim of the
/// definition after the point that denies the kill's premise (kink-campaign
/// `Outcome::contradicted_later`): `[{mutation, program, search}]`, in row order, `search` `row`
/// for an entry of the row's own `executed` and `projections` for one of its
/// `projection_search`; `None` where there is none. A warning: every verdict is decided on the
/// facts known at its own point, so the kill stands, as it does in a flow whose request stops
/// before the claim; the row is a finding about the definition's claims.
#[must_use]
pub fn kills_contradicted_later(rows: &[Value]) -> Option<Value> {
    let entries = rows
        .iter()
        .flat_map(|row| {
            let listed = |entries: &Value, search: &'static str| {
                entries
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter(|entry| entry.get("contradicted_later").is_some())
                    .map(|entry| {
                        json!({"mutation": row["id"], "program": entry["program"],
                               "search": search})
                    })
                    .collect::<Vec<_>>()
            };
            let mut found = listed(&row["executed"], "row");
            found.extend(listed(&row["projection_search"]["executed"], "projections"));
            found
        })
        .collect::<Vec<_>>();
    (!entries.is_empty()).then_some(Value::Array(entries))
}

/// One line per entry of the run document's `kills_contradicted_later`
/// ([`kills_contradicted_later`]), for stderr: a kill of the mutation by the program whose
/// premise a contradicted claim the request found past its point denies.
#[must_use]
pub fn contradicted_later_lines(document: &Value) -> Vec<String> {
    document["kills_contradicted_later"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|entry| {
            format!(
                "{}: the kill by {} stands on the facts known at its point, but the run past it \
                 found a contradicted claim of the definition that denies its premise \
                 (kills_contradicted_later)",
                entry["mutation"].as_str().unwrap_or("?"),
                entry["program"].as_str().unwrap_or("?"),
            )
        })
        .collect()
}

/// The agreements up to a horizon of a survivor's executed entries: `[{program, horizon}]`, each
/// program whose observation slot agreed only up to the baseline's horizons (`horizon` as the
/// slot has it, [`observation_slot`]), in the entries' order; empty when none did.
#[must_use]
pub fn survivor_horizons(executed: &[Value]) -> Vec<Value> {
    executed
        .iter()
        .filter_map(|entry| {
            let horizon = entry["slots"][OBSERVATION_SLOT].get("horizon")?;
            Some(json!({"program": entry["program"], "horizon": horizon}))
        })
        .collect()
}

/// k-rust's contradicted-claim records of one run as specification diagnostics (re-pin adoption
/// A-1): each `{claim, symbol, k_label, rule_id, rule_label, application, undefined,
/// observing_rule_id, observing_rule_label, ground, observed_in, says}`, the terms as KORE text.
/// `claim` is `total` or `preserves-definedness`; `observed_in` is `run` or `load` (a load record
/// is a fact about the definition, on every run's list); `says`, for a ground record, states what
/// it shows ("the `total` claim of `f` is false at `f(0)`"), and is null for a non-ground one,
/// which shows nothing. Every record excludes its run (`contradicted-claim`) but a withheld
/// claim's, which carries `withheld_claim: true` (absent otherwise): a `simplification` ceil
/// equation no site applies, so no step rests on it and its falsity bears on no verdict (a8
/// ruling A, kk:t217; `kink_native::execution::contradicts_a_claim`). None is ever evidence for a
/// kill.
pub fn specification_diagnostics_value(
    records: &[k_rust::backend::ContradictedClaimOutput<k_rust::kore::ast::Pattern>],
) -> Value {
    let text = |term: &k_rust::kore::ast::Pattern| term.to_string();
    Value::Array(
        records
            .iter()
            .map(|record| {
                let claim = serde_json::to_value(record.claim).unwrap_or(Value::Null);
                let observed_in = serde_json::to_value(record.observed_in).unwrap_or(Value::Null);
                let application = text(&record.application);
                let subject = record
                    .k_label
                    .as_deref()
                    .or(record.symbol.as_deref())
                    .or(record.rule_label.as_deref())
                    .unwrap_or(record.rule_id.as_str());
                let says = record.ground.then(|| {
                    format!(
                        "the `{}` claim of `{subject}` is false at `{application}`",
                        claim.as_str().unwrap_or("?")
                    )
                });
                let mut value = json!({
                    "claim": claim,
                    "symbol": record.symbol,
                    "k_label": record.k_label,
                    "rule_id": record.rule_id,
                    "rule_label": record.rule_label,
                    "application": application,
                    "undefined": text(&record.undefined),
                    "observing_rule_id": record.rewrite_rule_id,
                    "observing_rule_label": record.rewrite_rule_label,
                    "ground": record.ground,
                    "observed_in": observed_in,
                    "says": says,
                });
                if record.withheld_claim {
                    value["withheld_claim"] = Value::Bool(true);
                }
                value
            })
            .collect(),
    )
}
/// The claims a mutation's edit leaves unbacked (kink-patch `ClaimSupport::withdraw`):
/// `{removed: [claim], unsupported: [claim]}`, each claim `{module, index, label, key, value}`
/// for a baseline sentence (`label` null when it has none) or `{inserted: <edit index>, key,
/// value}` for a sentence the patch inserts. A removed `simplification` claim is a deleted lemma.
pub fn claims_value(baseline: &Baseline, withdrawal: &Withdrawal) -> Value {
    let claim = |claim: &Claim| match &claim.origin {
        SentenceOrigin::Baseline(at) => json!({
            "module": at.module,
            "index": at.index,
            "label": baseline.sentence(at).and_then(|sentence| {
                sentence
                    .attributes()
                    .value(k_rust::definition::AttributeKey::Label)
                    .and_then(Value::as_str)
                    .map(str::to_owned)
            }),
            "key": claim.key,
            "value": claim.value,
        }),
        SentenceOrigin::Inserted { edit } => {
            json!({"inserted": edit, "key": claim.key, "value": claim.value})
        }
    };
    json!({
        "removed": withdrawal.withdrawn.iter().map(claim).collect::<Vec<_>>(),
        "unsupported": withdrawal.unsupported.iter().map(claim).collect::<Vec<_>>(),
    })
}

/// The typing errors of a mutation's edited rules in compilation's typing view (kink-patch
/// `Mutant::typing_diagnostics`), each `{module, index, label, message}` for a baseline
/// sentence (`label` null when it has none) or `{inserted: <edit index>, message}`. Diagnostics
/// only: no typing error refuses a mutation, and compilation decides whether the mutant is valid
/// (k-rust's view refuses shapes compilation accepts; kink-patch crate docs).
pub fn typing_diagnostics_value(baseline: &Baseline, diagnostics: &[TypingDiagnostic]) -> Value {
    Value::Array(
        diagnostics
            .iter()
            .map(|diagnostic| match &diagnostic.origin {
                SentenceOrigin::Baseline(at) => json!({
                    "module": at.module,
                    "index": at.index,
                    "label": baseline.sentence(at).and_then(|sentence| {
                        sentence
                            .attributes()
                            .value(k_rust::definition::AttributeKey::Label)
                            .and_then(Value::as_str)
                            .map(str::to_owned)
                    }),
                    "message": diagnostic.message,
                }),
                SentenceOrigin::Inserted { edit } => {
                    json!({"inserted": edit, "message": diagnostic.message})
                }
            })
            .collect(),
    )
}

/// The `schema` of the document `report` prints when there is no report to print.
pub const MISSING_SCHEMA: &str = "kink-flow-report";

/// The statuses of a survivor: no program killed the mutation, and a new program could.
pub const SURVIVOR_STATUSES: [&str; 3] = ["survived", "timeout", "unknown"];

/// The document's text on stdout, for `run` and `report` alike, so that `report` prints the
/// bytes `run` printed, with each check's `determination` beside its word
/// ([`crate::determination::annotated`]).
pub fn render(document: &Value) -> String {
    serde_json::to_string_pretty(&crate::determination::annotated(document))
        .expect("JSON values encode")
}

/// Like [`render`], annotating an owned `document` in place without deep-cloning the JSON DOM.
pub fn render_owned(mut document: Value) -> String {
    crate::determination::annotate(&mut document);
    serde_json::to_string_pretty(&document).expect("JSON values encode")
}

/// One edited rule of a mutation: `{module, index, file, label, start_line, end_line, edits,
/// before, after}`; `after` is null for a deleted rule. An edited grammar declaration (PJ-34) has
/// `kind: "grammar"` besides: `module` and `index` name the item its edits address, `label` the
/// production's name (or null), and the lines and texts are the declaration's.
pub fn rule_value(rule: &EditedRule) -> Value {
    let mut value = json!({
        "module": rule.at.module,
        "index": rule.at.index,
        "file": rule.file,
        "label": rule.label,
        "start_line": rule.start_line,
        "end_line": rule.end_line,
        "edits": rule.edits,
        "before": rule.before,
        "after": rule.after,
    });
    if rule.kind == crate::mutation::EditedKind::Grammar {
        value["kind"] = json!("grammar");
    }
    value
}

/// The `rules` of a resolved mutation, in sentence order.
pub fn rules_value(rules: &[EditedRule]) -> Value {
    Value::Array(rules.iter().map(rule_value).collect())
}

/// What a status asks of the LLM, its next steps spelled by `spelling`; `None` for `killed`.
/// `reason` refines `error`. Under kink-flow's own spelling it is [`action`].
pub fn action_spelled(
    status: &str,
    reason: Option<&str>,
    spelling: &dyn CommandSpelling,
) -> Option<String> {
    match status {
        "error" if reason == Some("outcome-conflict") => Some(format!(
            "check the outcome cache: a cached agreement says the mutant ran, a live call says it \
             did not; run `{} --verify`",
            spelling.command(Verb::Run)
        )),
        "error" if reason.is_some_and(is_corpus_error) => Some(format!(
            "fix the corpus: a cached result no longer describes its program's baseline run; \
             run `{} --verify`",
            spelling.command(Verb::Coverage)
        )),
        _ => action(status, reason).map(str::to_owned),
    }
}

/// What the row of a mutation a front end refused asks of its author
/// ([`InvalidReason::External`]): the front end's next step; `None` for every reason of
/// kink-flow's own, whose action is the status's ([`action`]).
pub fn refused_action(reason: InvalidReason) -> Option<String> {
    match reason {
        InvalidReason::External { next, .. } => {
            Some(format!("fix the mutation: {next} (reason, edit, detail)"))
        }
        _ => None,
    }
}

/// The pseudo-reason [`action`] reads for a `survived` row some program of which agreed only up to
/// a horizon a larger budget can move (the row's `horizon`, opening `bound` or `cycle`); the
/// row's own `reason` stays null.
pub const HORIZON_REASON: &str = "horizon";

/// The pseudo-reason [`action`] reads for a `survived` row some program of which agreed only up to
/// a horizon, and every such horizon is where the baseline's channel opened for a reason of its
/// run, not of the budget (an undecided element, a branch, an undecided path): a larger budget
/// reaches the same horizon. The row's own `reason` stays null.
pub const HORIZON_OPENED_REASON: &str = "horizon-opened";

/// The pseudo-reason of a survivor's horizons ([`survivor_horizons`]): [`HORIZON_REASON`] when
/// some channel's horizon is where a bound cut the baseline's path, or past a cycle-closed
/// baseline channel where the mutant's path may have been cut (opening `cycle`), else
/// [`HORIZON_OPENED_REASON`].
#[must_use]
pub fn horizon_reason(horizons: &[Value]) -> &'static str {
    let bound = horizons.iter().any(|entry| {
        entry["horizon"]
            .as_object()
            .into_iter()
            .flatten()
            .any(|(_, at)| {
                [kink_campaign::Opening::Bound, kink_campaign::Opening::Cycle]
                    .iter()
                    .any(|opening| at["opening"] == opening.name())
            })
    });
    if bound {
        HORIZON_REASON
    } else {
        HORIZON_OPENED_REASON
    }
}

/// What a status asks of the LLM, as `kink-flow` spells its commands
/// ([`action_spelled`]); `None` for `killed`. `reason` refines `error`.
pub fn action(status: &str, reason: Option<&str>) -> Option<&'static str> {
    Some(match status {
        "killed" => return None,
        "survived" if reason == Some(HORIZON_REASON) => {
            "raise the bound or write another program: every executed program agreed, and some \
             agreed only up to the horizon of a baseline's observation channel (horizon): the \
             mutant may differ past it, which no program observed; a larger budget observes more \
             of a channel whose opening is bound, may observe more of the mutant's where it is \
             cycle (the baseline's channel is complete, and the mutant's run stopped before \
             showing whether it emits more), and observes no more of any other"
        }
        "survived" if reason == Some(HORIZON_OPENED_REASON) => {
            "write another program: every executed program agreed, and some agreed only up to the \
             horizon of a baseline's observation channel (horizon), which opened there at an \
             undecided element, a branch or an undecided path (its opening), not at a bound, so \
             a larger budget observes no more of it: the mutant may differ past it, which no \
             program observed"
        }
        "survived" if reason == Some(GRAMMAR_SURVIVOR_REASON) => GRAMMAR_SURVIVOR_ACTION,
        "survived" if reason == Some(crate::reparse::SAME_PARSE_EQUIVALENT) => {
            "write a case whose text the mutant's grammar parses otherwise than the \
             specification's: a program on which one grammar fails to parse, or parses to another \
             term (every case parses alike under both grammars, grammar), or, for a text the \
             mutant parses and the specification must not, a program stating `expect = { rejected \
             = \"parse\" }`; the mutant compiles to the baseline's definition, so every case \
             parsed alike agrees"
        }
        "survived" => {
            "write a program that matches an edited rule and whose final configuration the edit \
             changes outside the cells result.not_compared lists: every executed program \
             reached a comparable result and agreed"
        }
        "timeout" => {
            "write a program that ends under the mutant within budget.time_ms with a final \
             configuration that differs outside the cells result.not_compared lists: a program \
             did not end on the mutant, and no program killed it"
        }
        "unknown" if reason == Some("baseline-findings") => {
            "fix the specification, or name each finding you accept as a premise in [spec] \
             assume_joined: its full critical-pair check has findings (findings), so the \
             definition may identify the ends kink compares and no program can kill"
        }
        "unknown" if reason == Some("mutant-findings") => {
            "report it, or change the mutation: the claim-free mutant's findings outside the \
             heads its edit can change differ from the baseline's, so kink cannot compare its ends"
        }
        "unknown" if reason == Some("stack-stop") => {
            "write a program on an input the mutant ends on, which kills it when its final \
             configuration differs: the mutant's run recursed until it met a stop for lack of \
             native stack, which no budget bounds, so a program on which it does not end cannot \
             kill it; when it recurses without end on every input that reaches the edit, write \
             the misunderstanding as a mutant that ends, or drop the mutation"
        }
        "unknown" if reason == Some(WORK_BUDGET_REASON) => {
            "raise [budget] work_factor if the mutant may end after more work, which runs again \
             only the programs the budget cut: every program the mutant did not judge was cut by \
             its work budget (each cause names the polls and the bound), so the program is not \
             what stopped the comparison, the mutant did more than work_factor times the \
             baseline's work; when it recurses without end on every input that reaches the edit, \
             no program can tell it apart by its end: accept it as unknown, write the \
             misunderstanding as a mutant that ends, or drop the mutation"
        }
        "unknown" if reason == Some(TICKET_REASON) => {
            "give the definition a value where the ticket stands, or accept the mutation as \
             unknown: every program the mutant did not judge differs from it only at a ticket, an \
             end the flow declares incomplete (each cause names the end and its ticket), where the \
             definition gives the program no value yet, so a difference there pins a placeholder \
             and is never a kill; a program the mutant runs to the same ticket with the same ends \
             agrees"
        }
        "unknown" if reason == Some(OPEN_APPLICATION_REASON) => {
            "write a program on which the mutant reduces every application it builds of the \
             function the cause names: every program the mutant did not judge ends with such an \
             application, which no equation of the mutant reduces and kink cannot compare; when \
             the edit leaves the function's value open on every input that reaches it (it only \
             narrows the equation), no program can kill it: write the misunderstanding as a \
             replacement, an equation whose result differs, or drop the mutation"
        }
        "unknown" if reason == Some(crate::reparse::ACCEPTANCE_NOT_DECIDED) => {
            "declare which ends accept a program, or observe the program under a [stop] its run \
             reaches: the mutant's grammar rejects a case (grammar), and whether the \
             specification accepts it is not known, so the rejection may be the specification's \
             own at a later layer (acceptance ignores the stage)"
        }
        "unknown" if reason == Some(crate::reparse::RUN_NOT_SUPPORTED) => {
            "keep the mutation: its verdict needs a run of the mutant kink does not make yet \
             (grammar): the mutant compiles to the specification's definition, so it runs no \
             test, and a case its grammar parses to another term, or that the specification \
             rejects at parse and its grammar parses, is judged only by a run from its term"
        }
        "unknown" if reason == Some(crate::reparse::MUTANT_ACCEPTANCE_NOT_DECIDED) => {
            "declare which ends accept a program, or observe the case under a [stop] the mutant's \
             run reaches: the mutant's grammar parses a case the specification rejects at parse \
             (grammar), and whether the mutant's run alone of it accepts it is not known, so a \
             later layer of the mutant may reject it (acceptance ignores the stage)"
        }
        "unknown" if reason == Some(crate::reparse::MUTANT_REFUSES) => {
            "change the mutation: the mutant's grammar refuses a case otherwise than at parse \
             (grammar: a variable's module gives no parser, or a variable is missing), a fault \
             of the mutant, not of the case"
        }
        "unknown" if reason == Some(crate::reparse::KILLER_NOT_A_CASE) => {
            "report it: the campaign call's killer of a grammar mutant is no program the mutant \
             ran as a case of the mutation (detail), which the call's programs exclude"
        }
        "unknown" => {
            "write a program whose final configuration under the mutant kink can compare: the \
             cause of each executed program says what stopped the comparison"
        }
        crate::search::NOT_KILLED_ON_SELECTION
            if reason == Some(crate::search::NO_SELECTED_PROGRAM) =>
        {
            "select a program whose baseline result is comparable, or run without --program and \
             --programs-from: no selected program has a comparable result, so the mutants ran on \
             none (detail)"
        }
        crate::search::NOT_KILLED_ON_SELECTION
            if reason == Some(crate::search::NO_SELECTED_COUNTING_PROGRAM) =>
        {
            "nothing to do for the selection: it holds no counting program, and no selected waived \
             program kills the mutant (waiver_fixes and waiver_undecided name those that are a \
             candidate fix or undecided); the run asked nothing of the corpus, so select a \
             counting program, or run without --program and --programs-from, for its verdict"
        }
        crate::search::NOT_KILLED_ON_SELECTION => {
            "nothing to do for the selection: every selected program agreed, and the run asked \
             nothing of the corpus (a program left out may kill it); run without --program and \
             --programs-from for its verdict"
        }
        crate::search::NOT_KILLED_BY_CANDIDATES => {
            "write a killer, or record why none exists: no program of the mutation's candidate \
             list (candidates) kills it, and the run asked nothing of the corpus (a program left \
             out may kill it)"
        }
        crate::search::UNDECIDED_ON_SELECTION => {
            "nothing to do for the selection's verdict: no selected program killed it and some \
             selected program's run of the mutant did not decide at the run's floor of polls \
             (undecided_at: the selection's floor unless --poll-floor gave the corpus's or a \
             number; selected_status, reason, the cause of each executed program), and the run \
             asked nothing of the corpus (a program left out may kill it); run without --program \
             and --programs-from for its verdict"
        }
        "equivalent" if reason == Some(crate::search::VALID_CONDITION_REASON) => {
            "nothing can kill it: the edit only adds to a requires conditions that hold of every \
             value of their variables' sorts, such as the sort predicate of a variable of that \
             sort, so each edited equation is the specification's own and the mutant has exactly \
             the specification's models (weakening, kind valid-condition); drop or change the \
             mutation"
        }
        "equivalent" => {
            "nothing can kill it: the mutant compiles to the baseline's definition; drop or \
             change the mutation"
        }
        "unkillable" => {
            "nothing can kill it: the edit only deletes equations of functions or lemmas, or \
             replaces one by an instance of itself (a narrower pattern or requires, giving each \
             remaining input the value it had), so every model of the specification is a model \
             of the mutant and no execution can tell them apart (weakening); to test the \
             misunderstanding, write what it gives on the inputs the narrowed equation no longer \
             covers, or change a right-hand side or a rewrite rule, or drop the mutation"
        }
        "not-admitted" if reason == Some("inconsistent-mutant") => {
            "fix the mutation: k-rust's check shows two equations of one function to differ \
             where both apply (inconsistent_pairs, a pair with differs: true), so the mutant may \
             have no model. If the edit widened a guard, make the guards exclusive or the \
             results equal; if it only narrowed one (the \
             equation gives every input it still covers the value the baseline gives) and \
             no equation of that function ranks after it (priority, owise), no program can kill \
             it whatever the check says, since the specification is one of its models: change a \
             right-hand side or a rewrite rule instead; a narrowing ranked before another \
             equation of its function widens that one, and the mutant may have no model"
        }
        "not-admitted" if reason == Some("consistency-open") => {
            "rewrite the mutation, or wait for k-rust: k-rust's check could not decide whether \
             two equations of one function agree where both apply (inconsistent_pairs, each \
             with differs: false), so the mutant is not shown to have a model and no verdict is \
             drawn; the mutation is not shown to be a slip, nor shown not to be one. A pair whose \
             reason is that the conditions are neither refuted nor enough to join gives two \
             different results, and the check could not decide whether both conditions can hold \
             at once: if they can (as after a widened guard), the mutant has no model and the \
             edit is a slip to fix; if they cannot (as with `C` against `notBool C`), it is a \
             limit of the check. Any other reason is a limit of the check alone. Rewrite the \
             guards or equations so the check can refute or join the pair. If the \
             edit widened a guard, make the guards exclusive or the results equal; if it only \
             narrowed one (the equation gives every input it still covers the value the \
             baseline gives) and no equation of that function ranks after it (priority, owise), \
             no program can kill it whatever the check says, since the specification is one of \
             its models: change a right-hand side or a rewrite rule instead; a narrowing ranked \
             before another equation of its function widens that one, and the mutant may have \
             no model"
        }
        "not-admitted" if reason == Some(kink_native::plain::PLAIN_ONE_VALUE_REASON) => {
            "change the mutation, or wait for k-rust: the mutant declares a plain symbol (one with \
             no constructor, function or macro attribute, such as `total` without `function`) \
             that no written sentence states to have exactly one value, and k-rust still reads \
             such an application as one value in places (ticket \
             krust-plain-one-value-assumptions), so no verdict is drawn from the mutant; keep \
             the attribute that gives the symbol its value, or state its one value as an axiom, \
             until that ticket lands"
        }
        "not-admitted" if reason == Some("stop-unresolved") => {
            "keep the stop's rule a labelled rewrite rule: the edit removes or renames the label a \
             rule of [stop] names, or turns that rule into an equation, so the observation the \
             stop states is not defined on the mutant; edit the rule's sides instead, or name \
             another rule in [stop]"
        }
        "not-admitted" if reason == Some("point-unresolved") => {
            "keep each point rule a labelled rewrite rule: the edit removes or renames the label a \
             point class of [observe] names, or turns that rule into an equation, so the class has \
             no events on the mutant; edit the rule's sides instead (`requires false` keeps the \
             label and states that the rule never fires), or observe another rule"
        }
        "not-admitted" if reason == Some("observation-incompatible") => {
            "keep the declarations of the observed cells' sorts: the edit declares otherwise a \
             sort or symbol the cells [observe] reads reach, or makes a constructor of one head an \
             axiom, so a cell's content could denote another value on the mutant; edit rules \
             instead, or observe other cells"
        }
        "not-admitted" if reason == Some("stop-condition-incompatible") => {
            "keep the declarations of the stop condition's cells: the edit declares otherwise a \
             sort or symbol the cells [stop] when reads reach, or adds a subsort of one, and the \
             condition reads every side's cells as the specification declares them, so the \
             mutant could be asked another question; edit rules instead, or read other cells"
        }
        "not-admitted" => "fix the mutation: the mutant does not compile (reason)",
        "invalid-mutation" => "fix the mutation: it does not resolve (reason, edit, detail)",
        "error" if reason == Some("grammar-not-run") => {
            "judge the grammar mutation with `run` (first-kill or --full, with or without \
             --verify), or leave it out of this list: this command or mode does not parse the \
             cases again under a mutant's grammar (detail)"
        }
        "error" if reason == Some("host-stack-refused") => {
            "rerun where the host grants more address space: the system refused the native stack \
             kink needs to encode this mutation's patch (detail); the mutation is not at fault"
        }
        "error" if reason == Some("outcome-conflict") => {
            "check the outcome cache: a cached agreement says the mutant ran, a live call says it \
             did not; run `kink-flow run FLOW.toml MUTATIONS.toml --verify`"
        }
        "error" if reason.is_some_and(is_corpus_error) => {
            "fix the corpus: a cached result no longer describes its program's baseline run; \
             run `kink-flow coverage FLOW.toml --verify`"
        }
        "error" if reason == Some("no-comparable-program") => {
            "write a program whose baseline result is comparable: no program can kill yet"
        }
        "error" if reason == Some("resolution-mismatch") => {
            "report it: the memo of this mutation's resolution differs from its live resolution \
             (top-level mismatches); delete the cache's memo/ directory to stop trusting it"
        }
        "error" if reason.is_some_and(|r| r.starts_with("outcome-mismatch:")) => {
            "report it: a cached outcome differs from a live run of the same inputs (top-level \
             mismatches); delete the cache's outcomes/ directory to stop trusting it"
        }
        _ => "report it: the runner failed for the mutant (reason)",
    })
}

fn is_corpus_error(reason: &str) -> bool {
    reason.starts_with("baseline-mismatch:")
        || reason.starts_with("program-refused:")
        || reason == "baseline-count-mismatch"
        || reason == "campaign-refused"
        || reason == "outcome-conflict"
}

/// The most characters of one final configuration's KORE text the report shows.
pub const KORE_CAP: usize = 4000;

/// An executed entry's `slots` (flow F-13): an object keyed by slot name (`slots`, every slot's,
/// [`slot_names`]; a slot past the names is the observation slot), each `{outcome}`, and for a
/// distinguishing slot `sides`: for the determinacy slot `{"baseline": "decided", "mutant":
/// "open"}`, for
/// `exit-stop` each side's exit-stop kinds (`{"baseline": ["stuck"], "mutant": []}`: an undefined
/// step is no end and has no kind), for `whole-term` (or `cells`, the final term without the
/// cells left out) each side's number of final configurations and,
/// when `killer_terms` (the killing program's entry), the mutant's final configurations as
/// KORE text, each capped at [`KORE_CAP`] characters (`{"text", "truncated"}`). When the two
/// sides' values are not at hand (a cached outcome, or a one-sided kill, whose mutant side is
/// `Unknown`: re-pin L1-2, the mutant's run reached its work budget), the sides are read from the
/// kill's `difference` (CF-16, [`crate::evidence`]): the same shape, each side's count and classes
/// of the ends the difference compared, and for an incomplete mutant side (its run's one-sided
/// ends) `complete: false` (whole-term) or `mutant_complete: false` (exit-stop); null when
/// there is no difference either.
pub fn slots_value(
    slots: &[&str],
    outcomes: &[OracleOutcome],
    baseline: Option<&SideRun>,
    mutant: Option<&SideRun>,
    killer_terms: bool,
    difference: &Value,
) -> Value {
    let side = |run: Option<&SideRun>, slot: usize| match run {
        Some(SideRun::Sides { sides }) => sides.get(slot).cloned(),
        _ => None,
    };
    let names = slots;
    let mut slots = serde_json::Map::new();
    for (slot, outcome) in outcomes.iter().enumerate() {
        // The observation slot follows the end slots (kink-campaign `RunOptions::observe`), and
        // the determinacy slot every other.
        let name = names.get(slot).copied().unwrap_or(OBSERVATION_SLOT);
        let mut value = json!({"outcome": slot_name(*outcome)});
        if *outcome == OracleOutcome::Distinguish && name == DETERMINACY_SLOT {
            value["subjects"] = determinacy_subjects();
        } else if *outcome == OracleOutcome::Distinguish {
            value["subjects"] =
                match slot_sides(side(baseline, slot), side(mutant, slot), killer_terms) {
                    Value::Null => difference_sides(name, difference),
                    sides => sides,
                };
        }
        slots.insert(name.to_owned(), value);
    }
    Value::Object(slots)
}

/// The two sides of a distinguishing slot (both are values, except for a one-sided kill, whose
/// mutant side is `Unknown`: re-pin L1-2); null when either is missing or not a value.
fn slot_sides(
    baseline: Option<OracleSide>,
    mutant: Option<OracleSide>,
    killer_terms: bool,
) -> Value {
    match (baseline, mutant) {
        (
            Some(OracleSide::Normal(OracleValue::ExitStop(baseline))),
            Some(OracleSide::Normal(OracleValue::ExitStop(mutant))),
        ) => {
            let kinds = |stops: &BTreeSet<kink_campaign::ExitStop>| {
                stops
                    .iter()
                    .map(|stop| kebab(&format!("{:?}", stop.class)))
                    .collect::<Vec<_>>()
            };
            json!({"baseline": kinds(&baseline), "mutant": kinds(&mutant)})
        }
        (
            Some(OracleSide::Normal(OracleValue::FinalResult(FinalResult::WholeTerm(baseline)))),
            Some(OracleSide::Normal(OracleValue::FinalResult(FinalResult::WholeTerm(mutant)))),
        ) => {
            let mut mutant_side = json!({"final_configurations": mutant.len()});
            if killer_terms {
                mutant_side["kore"] = mutant
                    .iter()
                    .map(|term| capped(term.to_string()))
                    .collect::<Vec<_>>()
                    .into();
            }
            json!({
                "baseline": {"final_configurations": baseline.len()},
                "mutant": mutant_side,
            })
        }
        _ => Value::Null,
    }
}

/// A distinguishing slot's sides read from a kill's `difference` ([`slots_value`]): kink's own
/// evidence names each side's count and classes, a front end's evidence (`krs-difference/3`,
/// sides `left` and `right`) each side's count of ends (`ends`) and whether it is complete. A
/// front end's evidence is given only where both sides have an end (`crate::evidence`), so the
/// exit stop, which under the flow's classifier distinguishes only a side with no end from one
/// with some, has no sides in it; a document of another shape gives none.
fn difference_sides(slot: &str, difference: &Value) -> Value {
    // The observation slot's sides are the two elements of kink's observation evidence
    // ([`crate::evidence`]); null where the kill's evidence is its ends'.
    if slot == OBSERVATION_SLOT {
        return if difference["position"].is_object() {
            json!({
                "baseline": difference["baseline"]["element"],
                "mutant": difference["mutant"]["element"],
            })
        } else {
            Value::Null
        };
    }
    if difference["format"] != crate::evidence::K_EVIDENCE_VERSION {
        let (baseline, mutant) = (&difference["left"], &difference["right"]);
        if !matches!(slot, "whole-term" | "cells")
            || baseline["name"] != "baseline"
            || mutant["name"] != "mutant"
        {
            return Value::Null;
        }
        let mut mutant_side = json!({"final_configurations": mutant["ends"]});
        if mutant["complete"] != true {
            mutant_side["complete"] = json!(false);
        }
        return json!({
            "baseline": {"final_configurations": baseline["ends"]},
            "mutant": mutant_side,
        });
    }
    let (baseline, mutant) = (&difference["baseline"], &difference["mutant"]);
    if !baseline.is_object() || !mutant.is_object() {
        return Value::Null;
    }
    let complete = mutant["complete"] == true;
    match slot {
        "exit-stop" => {
            let mut sides = json!({"baseline": baseline["classes"], "mutant": mutant["classes"]});
            if !complete {
                sides["mutant_complete"] = json!(false);
            }
            sides
        }
        "whole-term" | "cells" => {
            let mut mutant_side = json!({"final_configurations": mutant["final_configurations"]});
            if !complete {
                mutant_side["complete"] = json!(false);
            }
            json!({
                "baseline": {"final_configurations": baseline["final_configurations"]},
                "mutant": mutant_side,
            })
        }
        _ => Value::Null,
    }
}

/// `{text, truncated}`: `text` cut to [`KORE_CAP`] characters.
fn capped(text: String) -> Value {
    match text.char_indices().nth(KORE_CAP) {
        Some((end, _)) => json!({"text": &text[..end], "truncated": true}),
        None => json!({"text": text, "truncated": false}),
    }
}

/// What a run's leaf census says (flow F-13): `k-rust returned 412 leaves (stuck 400, cancelled
/// 12), the deepest at depth 1830`, or that it returned none. After a time stop the leaves are
/// the paths that had ended or were cancelled when the bound fired; many ended paths and a
/// shallow deepest leaf suggest path explosion, few leaves and a deep one non-termination.
pub fn census_clause(census: &LeafCensus) -> String {
    let total = census.total();
    if total == 0 {
        return "k-rust returned no leaves, so neither the paths nor the depth reached are known"
            .to_owned();
    }
    let kinds = census
        .leaves
        .iter()
        .map(|(halt, count)| format!("{} {count}", kebab(&format!("{halt:?}"))))
        .collect::<Vec<_>>()
        .join(", ");
    let mut clause = format!(
        "k-rust returned {total} {} ({kinds}), the deepest at depth {}",
        if total == 1 { "leaf" } else { "leaves" },
        census.deepest.unwrap_or_default()
    );
    clause.push_str(&open_point_clause(&census.open_points));
    clause
}

/// What a run's open-point leaves say, by the parameter each stopped at (`LeafCensus::open_points`,
/// counted from each `Indeterminate` leaf's `SearchFailureOutput::OpenPoint` cause): `; 2 leaves
/// stopped at a step depending on P, taking no reading of it` for each parameter, in name order,
/// and nothing for a run without one.
pub fn open_point_clause(open_points: &BTreeMap<String, usize>) -> String {
    open_points
        .iter()
        .map(|(parameter, count)| {
            format!(
                "; {count} {} at a step depending on {parameter}, taking no reading of it",
                if *count == 1 {
                    "leaf stopped"
                } else {
                    "leaves stopped"
                },
            )
        })
        .collect()
}

/// What [`executed_cause`] reads of a mutant's run beyond the runner's evidence, when the session
/// recorded the run: its leaf census, the functions some of whose equations the mutation edits
/// (kink-patch `ClaimSupport::edited_equation_heads`), and the reader that prints a term of it.
#[derive(Clone, Copy)]
pub struct MutantCensus<'c> {
    pub census: &'c LeafCensus,
    pub edited: &'c BTreeSet<String>,
    pub reader: &'c EndReader,
}

/// The application [`mutant_census_clause`] names: the first open application of the census
/// (kink-campaign `LeafCensus::open`) of a function whose equations the mutation edits, with the
/// function's K label. Only an edited function is named: an application of any other function is
/// unreduced for a reason the edit does not name (it may be irreducible in the baseline as well),
/// and an open value that only a rule's condition reads is in no state, so then none is named.
fn named_open(census: MutantCensus<'_>) -> Option<(&OpenApplication, String)> {
    census.census.open.iter().find_map(|open| {
        let label = k_rust::kast::identifier::label_or_name(&open.symbol);
        census.edited.contains(&label).then_some((open, label))
    })
}

/// [`census_clause`] of a mutant's run, and, when a final leaf of it whose state k-rust normalised
/// (stuck, an undefined step, indeterminate or a stop's) holds an application of a function whose equations the
/// mutation edits that no equation of the mutant reduces ([`named_open`]), that leaf's halt and
/// depth and the application, its arguments printed by the command's reader (kink27
/// R5-WEAKENING, fix round 1). A baseline's census is described by
/// [`census_clause`] alone.
fn mutant_census_clause(census: MutantCensus<'_>) -> String {
    let mut clause = census_clause(census.census);
    if let Some(open) = open_clause(census) {
        clause.push_str("; ");
        clause.push_str(&open);
    }
    clause
}

/// The clause of [`mutant_census_clause`] that names the open application ([`named_open`]):
/// `its stuck leaf at depth 0 holds `plus ( s(zero) , zero )`, an application of the function
/// `plus`, ...: the mutant leaves its value open there`; `None` when none is named.
fn open_clause(census: MutantCensus<'_>) -> Option<String> {
    let (open, label) = named_open(census)?;
    let printed = census.reader.print(&open.application, HEAD_CAP);
    let text = printed["text"].as_str().unwrap_or_default();
    let ellipsis = if printed["truncated"] == true {
        "..."
    } else {
        ""
    };
    Some(format!(
        "its {} leaf at depth {} holds `{text}{ellipsis}`, an application of the function \
         `{label}`, whose equations the mutation edits, that no equation of the mutant reduces: \
         the mutant leaves its value open there",
        kebab(&format!("{:?}", open.halt)),
        open.depth,
    ))
}

/// Whether some compared slot of the mutant's run is `unknown` or `timeout` for a reason of its
/// own run: its side is not a value, and the pair's cross-definition judgement did not refuse it
/// (a side refused there ended in a value of its own definition, so its census says nothing of
/// the cause; fz26 KINK-CAUSE-SUBTERM).
fn incomplete(sides: &[OracleSide], across: &[CrossRefusal]) -> bool {
    sides.iter().enumerate().any(|(slot, side)| {
        matches!(side, OracleSide::Unknown | OracleSide::Timeout)
            && !across.iter().any(|refusal| {
                refusal.slot == slot && !refusal.baseline_end && undecides(refusal)
            })
    })
}

/// The run document's `owed.kills` (a8's ruling Q30): `{count, by_killer, rows}`, where `rows`
/// lists each `killed` row with an `owed` member (`{id, killer, programs}`: whether its killer's
/// kill rests on a mutant's ticket on a program that owes a value, and every program whose entry
/// kills so), `count` the number of such rows and `by_killer` the number whose killer's kill is
/// such a kill, the rows that would not be `killed` without the rule.
#[must_use]
pub fn owed_kills(rows: &[Value]) -> Value {
    let owed = rows
        .iter()
        .filter(|row| row["status"] == "killed")
        .filter_map(|row| {
            let owed = row.get("owed")?;
            Some(json!({"id": row["id"], "killer": owed["killer"], "programs": owed["programs"]}))
        })
        .collect::<Vec<_>>();
    json!({
        "count": owed.len(),
        "by_killer": owed.iter().filter(|row| row["killer"] == true).count(),
        "rows": owed,
    })
}

/// Whether `refusal` is a reason its slot is undecided: every cross-definition refusal but an owed
/// ticket ([`CrossCause::OwedTicket`]), which leaves the slot compared as any pair's (a8's ruling
/// Q30) and so explains no undecided slot.
fn undecides(refusal: &CrossRefusal) -> bool {
    !matches!(refusal.cause, CrossCause::OwedTicket(_))
}

/// The ticket of the mutant's evidence `across` where the pair was compared under the owed rule
/// (a8's ruling Q30, kink-campaign `CrossCause::OwedTicket`): the mutant's run ends in it on a
/// program that owes a value, where the baseline's gives one. `{end, ticket}`, as a program row's
/// `incomplete` names a ticket; `None` where no such refusal is recorded.
#[must_use]
pub fn owed_ticket(across: &[CrossRefusal]) -> Option<Value> {
    across.iter().find_map(|refusal| match &refusal.cause {
        CrossCause::OwedTicket(ticket) => Some(json!({"end": ticket.end, "ticket": ticket.text})),
        _ => None,
    })
}

/// Whether an executed program's outcome on the mutant is undecided (neither every slot
/// `agree` nor some slot `distinguish`) because the ends of the mutant's run hold open
/// applications of edited functions: the run was compared, a slot of it is undecided for a reason
/// of its own run ([`incomplete`]), some leaf's path is incomplete, and every leaf whose path is
/// incomplete (kink-campaign `RunNotes::incomplete_leaves`) holds, in its state or its path
/// condition, an application of a function the mutation edits that no equation of the mutant
/// reduces (`LeafCensus::leaf_open`, kink-native `open_symbols`). A failed run is undecided for
/// another reason.
///
/// Each such leaf is final and its state one k-rust normalised (kink-native `open_applications`),
/// so the application is one no equation of the mutant reduces. In its state, it makes a stuck,
/// indeterminate or stop leaf's state no value and keeps an undefined step's pre-step
/// configuration from being shown to exist; in its path condition, it leaves open whether the
/// leaf has an instance (an undefined step whose rule's result is undefined where the function's
/// value is, for example). Either way its path is incomplete by that application, and an
/// incomplete path makes every state slot undecided by its stop before any end is read
/// (kink-campaign `state_side`). When every
/// incomplete path is such a leaf's, the slot is undecided by those applications. A leaf whose path is incomplete for
/// another reason (a depth, breadth or work bound, an undecided step, an undecided feasibility)
/// and that holds none keeps the slot undecided by itself, so its program does not have this
/// cause, although its cause may still name an application another leaf holds
/// ([`executed_cause`]). [`OPEN_APPLICATION_REASON`] is the mutation's reason when every
/// undecided program has this cause.
///
/// `census` is the mutant run's leaf census, when the session recorded it, and `edited` the
/// functions some of whose equations the mutation edits (kink-patch
/// `ClaimSupport::edited_equation_heads`), by K label.
#[must_use]
pub fn open_application_cause(
    run: &TestRun,
    mutant: Option<&TestEvidence>,
    census: Option<&LeafCensus>,
    edited: &BTreeSet<String>,
) -> bool {
    let (TestRun::Compared(outcomes), Some(mutant), Some(census)) = (run, mutant, census) else {
        return false;
    };
    let SideRun::Sides { sides } = &mutant.run else {
        return false;
    };
    let leaves = &mutant.notes.incomplete_leaves;
    let edited = |symbols: &BTreeSet<String>| {
        symbols
            .iter()
            .any(|symbol| edited.contains(&k_rust::kast::identifier::label_or_name(symbol)))
    };
    !outcomes.contains(&OracleOutcome::Distinguish)
        && !outcomes
            .iter()
            .all(|outcome| *outcome == OracleOutcome::Agree)
        && incomplete(sides, &mutant.notes.across)
        && !leaves.is_empty()
        && leaves
            .iter()
            .all(|leaf| census.leaf_open.get(*leaf).is_some_and(edited))
}

/// The `reason` of an `unknown` mutation every undecided program of which ends, under the
/// mutant, with an application of a function the mutation edits that no equation of the mutant
/// reduces ([`open_application_cause`]): the end is no value, so kink cannot compare it.
pub const OPEN_APPLICATION_REASON: &str = "open-application";

/// The reason of an `unknown` row that no program kills and every undecided program of which,
/// live or from the outcome cache, differs from the mutant only at a ticket, an end the flow
/// declares incomplete (a8's ruling, 2026-12-01: a ticket answer is never a kill, and the same
/// ticket on both sides agrees): each such program's cause names its ticket.
pub const TICKET_REASON: &str = "differs-only-at-tickets";

/// The reason of an `unknown` row every undecided program of which, live or from the outcome
/// cache, is undecided because kink's work budget cut the mutant's run (FB45-KINK: its last leaf
/// is `poll-bound`, after `max(work_factor × P, P_max)` polls): the program did not stop the
/// comparison, the mutant's work did, so the row's action names the budget.
pub const WORK_BUDGET_REASON: &str = "work-budget";

/// A mutant run its work budget cut (FB45-KINK, `[budget] work_factor`): the run ended at its
/// bound of polls `bound`, `max(factor × baseline, floor)`, where `baseline` is the polls of the
/// program's baseline run.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PollCut {
    pub bound: u64,
    pub baseline: u64,
    pub factor: u64,
}

impl PollCut {
    /// What the cause says of the cut: `the mutant's run used more than 5 × the baseline's 1234
    /// polls (6170), its work budget ([budget] work_factor), so it is no complete run`, or, where
    /// the corpus's floor is the bound, that the run used more than that many polls, the polls of
    /// the corpus's most expensive baseline run. A function of the bound and the baseline's
    /// count, never of a clock.
    #[must_use]
    pub fn clause(self) -> String {
        let Self {
            bound,
            baseline,
            factor,
        } = self;
        if baseline.saturating_mul(factor) >= bound {
            format!(
                "the mutant's run used more than {factor} × the baseline's {baseline} polls \
                 ({bound}), its work budget ([budget] work_factor), so it is no complete run"
            )
        } else {
            format!(
                "the mutant's run used more than {bound} polls, its work budget: the polls of the \
                 corpus's most expensive baseline run, above {factor} × this program's baseline's \
                 {baseline} ([budget] work_factor), so it is no complete run"
            )
        }
    }
}

/// The `cause` of an executed program's outcome on the mutant, from the runner's evidence for
/// that run and, when the session recorded it, the leaf census of the mutant's run: `None` when
/// the outcome is `agree` or `distinguish` (or the test was skipped). `slots` names the slots
/// ([`slots_value`], [`slot_names`]); `observation` is the observation slot's verdict, under
/// `[observe]`, whose cause is that slot's; the determinacy slot's cause is
/// [`DETERMINACY_UNKNOWN`].
#[allow(clippy::too_many_arguments)]
pub fn executed_cause(
    slots: &[&str],
    run: &TestRun,
    mutant: Option<&SideRun>,
    across: &[CrossRefusal],
    budget: Budget,
    census: Option<MutantCensus<'_>>,
    observation: Option<&ObservationVerdict>,
    cut: Option<PollCut>,
) -> Option<String> {
    match run {
        TestRun::SkippedAfterKill => None,
        TestRun::Failed(kind) => Some(match (kind, census) {
            (ExecutionFailureKind::TimeLimit, Some(census)) => format!(
                "{}; when the bound fired {}",
                failure_cause(*kind, budget),
                mutant_census_clause(census)
            ),
            (ExecutionFailureKind::ResourceLimit, Some(census)) => format!(
                "{}; the mutant's run: {}",
                failure_cause(*kind, budget),
                mutant_census_clause(census)
            ),
            _ => failure_cause(*kind, budget),
        }),
        TestRun::Compared(outcomes) => {
            if outcomes.contains(&OracleOutcome::Distinguish)
                || outcomes
                    .iter()
                    .all(|outcome| *outcome == OracleOutcome::Agree)
            {
                return None;
            }
            let sides = match mutant {
                Some(SideRun::Sides { sides }) => sides.as_slice(),
                _ => &[],
            };
            // The open application the mutant's run ends holding, when one is named: the cause
            // leads with it, and a slot it leaves undecided needs no list of every other way a
            // run can end short of a value, which the census still shows.
            let open = census
                .filter(|_| incomplete(sides, across))
                .and_then(open_clause);
            // Slots with the same cause are named together: `exit-stop, whole-term: <cause>`.
            let mut groups: Vec<(Vec<&str>, String)> = Vec::new();
            // An unknown or timed-out side: the census tells a depth bound from an undecided end.
            let refused = |slot: usize, baseline_end: bool| {
                across.iter().find(|refusal| {
                    refusal.slot == slot && refusal.baseline_end == baseline_end && undecides(refusal)
                })
            };
            for (slot, outcome) in outcomes.iter().enumerate() {
                if *outcome == OracleOutcome::Agree {
                    continue;
                }
                let name = slots.get(slot).copied().unwrap_or(OBSERVATION_SLOT);
                if name == DETERMINACY_SLOT {
                    let cause = DETERMINACY_UNKNOWN.to_owned();
                    match groups.iter_mut().find(|(_, existing)| *existing == cause) {
                        Some((names, _)) => names.push(name),
                        None => groups.push((vec![name], cause)),
                    }
                    continue;
                }
                if name == OBSERVATION_SLOT {
                    // The observation slot: its verdict says why it is not decided.
                    let cause = observation
                        .and_then(|verdict| verdict.cause.clone())
                        .unwrap_or_else(|| slot_cause(*outcome, None, budget));
                    match groups.iter_mut().find(|(_, existing)| *existing == cause) {
                        Some((names, _)) => names.push(name),
                        None => groups.push((vec![name], cause)),
                    }
                    continue;
                }
                // The mutant's own refusal first; the baseline's only when the mutant's side is
                // otherwise a value.
                let cross = refused(slot, false).or_else(|| {
                    refused(slot, true).filter(|_| {
                        !matches!(
                            sides.get(slot),
                            Some(OracleSide::Unknown | OracleSide::Timeout)
                        )
                    })
                });
                let cause = cross.map_or_else(
                    || match (sides.get(slot), &open) {
                        (Some(OracleSide::Unknown), Some(_)) => {
                            "the mutant's run did not end in a value kink can compare".to_owned()
                        }
                        (side, _) => slot_cause(*outcome, side, budget),
                    },
                    cross_cause,
                );
                match groups.iter_mut().find(|(_, existing)| *existing == cause) {
                    Some((names, _)) => names.push(name),
                    None => groups.push((vec![name], cause)),
                }
            }
            let mut cause = groups
                .iter()
                .map(|(names, cause)| format!("{}: {cause}", names.join(", ")))
                .collect::<Vec<_>>()
                .join("; ");
            if let Some(open) = &open {
                cause = format!("{open}; {cause}");
            }
            // FB45-KINK: a run its work budget cut says so first, with the polls and the bound.
            if let Some(cut) = cut {
                cause = format!("{}; {cause}", cut.clause());
            }
            if let (true, Some(census)) = (incomplete(sides, across), census) {
                // With the open application named first, the census follows without it.
                let clause = if open.is_some() {
                    census_clause(census.census)
                } else {
                    mutant_census_clause(census)
                };
                cause.push_str(&format!("; the mutant's run: {clause}"));
            }
            Some(cause)
        }
    }
}

pub(crate) fn append_infrastructure_detail(base: String, detail: Option<&str>) -> String {
    match detail.map(str::trim).filter(|detail| !detail.is_empty()) {
        Some(detail) => format!("{base}: {detail}"),
        None => base,
    }
}

/// Appends the coarse backend phase active when `time_ms` expired to a timeout cause string,
/// keeping any existing prefix (`the mutant's run did not end within time_ms = N; when the bound
/// fired ...`) intact for backward compatibility.
pub(crate) fn append_timeout_phase(base: String, phase: Option<&str>) -> String {
    match phase.map(str::trim).filter(|phase| !phase.is_empty()) {
        Some(phase) => format!("{base} (during {phase})"),
        None => base,
    }
}

pub(crate) fn failure_cause_with_detail(
    kind: ExecutionFailureKind,
    budget: Budget,
    detail: Option<&str>,
) -> String {
    let base = failure_cause(kind, budget);
    if kind == ExecutionFailureKind::Infrastructure {
        append_infrastructure_detail(base, detail)
    } else {
        base
    }
}

pub(crate) fn failure_cause(kind: ExecutionFailureKind, budget: Budget) -> String {
    match kind {
        ExecutionFailureKind::TimeLimit => format!(
            "the mutant's run did not end within time_ms = {}",
            budget.time_ms
        ),
        ExecutionFailureKind::ResourceLimit => format!(
            "a resource bound stopped the mutant's run (max_depth = {}, or the simplifier's \
             bound)",
            budget.max_depth
        ),
        ExecutionFailureKind::Indeterminate => {
            "the mutant's run could not decide how to proceed (for example an undecided side \
             condition)"
                .into()
        }
        ExecutionFailureKind::Infrastructure => "the backend failed during the mutant's run".into(),
        ExecutionFailureKind::StackStop => {
            "stack-stop: the mutant's run met a stop for lack of native stack, so its result can \
             depend on the host's threads"
                .into()
        }
        ExecutionFailureKind::LoadStackStop => {
            "load-stack-stop: loading the mutant's definition met a stop for lack of native \
             stack, so its loaded theory can depend on the host's threads"
                .into()
        }
        ExecutionFailureKind::ContradictedClaim => {
            "contradicted-claim: a run of this program (the mutant's, or the baseline's) takes an \
             undefined step that falsifies a `total` or `preserves-definedness` claim, or k-rust \
             lists a contradicted claim the run or the definition's load observed, so the \
             definition is inconsistent there and this program's comparison is no evidence"
                .into()
        }
        ExecutionFailureKind::ImplementationChosenHook => {
            "implementation-chosen-hook: the mutant uses a hook whose value k-rust chooses \
             where the definition leaves it open, with no run-level record of the value \
             (an evaluated hook that neither a builtin file nor k-rust's crypto contract \
             documents)"
                .into()
        }
        ExecutionFailureKind::ShortCircuitReading => {
            "short-circuit-reading: a run of this program (the mutant's, or the baseline's) read \
             the definedness of an operand a short-circuiting backend may skip, the operand after \
             the deciding one of andBool, orBool, impliesBool, #if, andThenBool or orElseBool, \
             which k-rust found undefined or left undecided at a step its definition's \
             short-circuit analysis does not clear, so another reading the definition leaves to \
             the backend may give that run another result"
                .into()
        }
        ExecutionFailureKind::AllowanceRefusal => {
            "allowance-refusal: a Bytes hook of the mutant's run was refused for the process's \
             memory allowance, a property of the host"
                .into()
        }
        ExecutionFailureKind::ImplementationChosenValue => {
            "implementation-chosen-value: the mutant's run read a value the definition leaves \
             open, which k-rust chose (k-rust's list of the run's open values, each named by its \
             class)"
                .into()
        }
        ExecutionFailureKind::UnsupportedHook => {
            "unsupported-hook: the mutant's run, or its definition's load, left an application \
             unevaluated as an unsupported hook, which can steer a result without a leaf showing \
             it"
            .into()
        }
        ExecutionFailureKind::PassedStop => {
            "passed-stop: a run of this program went on past a step of a stop rule that had \
             another successor, so its ends need not be the ends of the observation the stop \
             states"
                .into()
        }
        ExecutionFailureKind::UndecidedText { ticket } => format!(
            "undecided-text: the run's watch refused the mutant's run at a sentence of the text \
             that k-rust does not decide ({ticket}), so no final state of it is established; the \
             backend did not fail"
        ),
        ExecutionFailureKind::StopCondition => {
            "stop-condition: the stop condition ([stop] when) was left undecided at an arrival of \
             the mutant's run of this program (its evaluation ran out of its budget, or the \
             solver answered unknown), or had no value there, so whether the run ended where the \
             condition says is not known"
                .into()
        }
        ExecutionFailureKind::EqualsCondition => {
            "equals-condition: a rule or equation condition of the mutant equates two terms \
             ({ A #Equals B }), which k-rust may decide wrongly when they may be undefined"
                .into()
        }
        ExecutionFailureKind::InputGate => {
            "input-refused: kink refuses, on the mutant's definition, the initial \
             configuration the mutant's grammar parses the program to (the check every \
             specification start passes), so the mutant's run of it is not made"
                .into()
        }
        // No row reads one: a cancelled run is never kept or adopted (kink-campaign
        // `BaselineSession::with_cancel`), so the call that writes the row makes the run itself.
        ExecutionFailureKind::Cancelled => {
            "cancelled: the mutant's run was stopped from outside it, so it is no evidence".into()
        }
        ExecutionFailureKind::AnalysisBound => format!(
            "analysis-bound: an analysis of the mutant's run (its leaves' feasibility, or the \
             judgement of its ends) spent its work bound of {} polls before its answer, so the \
             ends a comparison would read are not known",
            kink_native::execution::ANALYSIS_POLLS
        ),
    }
}

/// Why a slot the pair's cross-definition judgement refused is unknown (kink-campaign
/// `judge_across`; fz26 KINK-CAUSE-SUBTERM, KINK-OVERLOAD-VALUE review N4): the side, that its
/// run did end in a value of its own definition, and why that end is not data under the other
/// side's definition.
fn cross_cause(refusal: &CrossRefusal) -> String {
    let (side, other) = if refusal.baseline_end {
        ("baseline", "mutant")
    } else {
        ("mutant", "baseline")
    };
    // A ticket answer is never a kill, and the same ticket on both sides agrees (a8's ruling,
    // kink-campaign `judge_tickets`).
    if let CrossCause::SameTicket(ticket) = &refusal.cause {
        let text = ticket
            .text
            .as_deref()
            .map_or_else(String::new, |text| format!(" ({text})"));
        return format!(
            "same ticket: both runs end at `{}`{text}, an end the flow declares incomplete, \
             where the definition gives the program no value yet; they agree on the ticket, and a \
             difference beside it is never a kill, so the program is unknown for the mutant",
            ticket.end
        );
    }
    if let CrossCause::Ticket(ticket) = &refusal.cause {
        let text = ticket
            .text
            .as_deref()
            .map_or_else(String::new, |text| format!(" ({text})"));
        return format!(
            "ticket: the {side}'s run ends at `{}`{text}, an end the flow declares incomplete, \
             where the definition gives the program no value yet; a ticket answer is never a \
             kill, so the program is unknown for the mutant",
            ticket.end
        );
    }
    if refusal.cause == CrossCause::NoEnds {
        return format!(
            "the {side}'s state value has no final configurations to judge under the {other}'s \
             definition, so it is not compared"
        );
    }
    let (head, judge) = match refusal.end {
        CrossEnd::Terminal => (
            format!(
                "the {side}'s run ended in a value of its own definition, but that end is not \
                 data under the {other}'s definition, so the two ends cannot be compared"
            ),
            other,
        ),
        CrossEnd::Binding => (
            format!(
                "a binding of the {side}'s match is not definition-independent under the \
                 mutant's definition, which judges the bindings of both sides"
            ),
            "mutant",
        ),
        CrossEnd::Payload => (
            format!(
                "a term the {side}'s pattern relations read is not definition-independent under \
                 the {other}'s definition, so its relation decisions cannot be compared"
            ),
            other,
        ),
    };
    match &refusal.cause {
        CrossCause::NoData => format!(
            "{head} (the {judge}'s definition admits no end as data: it has no data facts or a \
             finding of its full check is left)"
        ),
        CrossCause::NotData(Some(failure)) => {
            format!("{head}; there, {}", non_value_text(failure))
        }
        CrossCause::NotData(None)
        | CrossCause::NoEnds
        | CrossCause::Ticket(_)
        | CrossCause::SameTicket(_)
        | CrossCause::OwedTicket(_) => format!(
            "{head} (every node passes its own test there, but its canonical form there differs)"
        ),
    }
}

/// Why one oracle slot neither agreed nor distinguished. The baseline side of a comparable
/// program is always a value, so the mutant's side says why.
fn slot_cause(outcome: OracleOutcome, mutant: Option<&OracleSide>, budget: Budget) -> String {
    match mutant {
        Some(OracleSide::Timeout) => format!(
            "a path of the mutant's run did not end within time_ms = {}",
            budget.time_ms
        ),
        Some(OracleSide::Unknown) => format!(
            "the mutant's run did not end in a value kink can compare (a path stopped at \
             max_depth = {} or ended undecided, the run reached its work budget (work_factor = \
             {}), or a final configuration holds a collection kink cannot compare, such as one \
             with a Bytes key, an unevaluated function or a symbolic term)",
            budget.max_depth, budget.work_factor,
        ),
        Some(OracleSide::Error) => "the backend failed while running the mutant".into(),
        Some(OracleSide::SemanticCrash(_)) => {
            "the mutant's run ended in a semantic crash, which the flow does not compare".into()
        }
        Some(OracleSide::Normal(_)) | None => match outcome {
            OracleOutcome::Incomparable => {
                "the baseline and mutant values are of kinds the oracle cannot compare".into()
            }
            OracleOutcome::Timeout => "the comparison ran out of time".into(),
            OracleOutcome::Unknown => "the comparison was undecided".into(),
            _ => "the comparison failed".into(),
        },
    }
}

/// The action of a `survived` row whose mutation expects to survive, met
/// ([`mutation_expectation`]) with no qualification ([`survival_limits`]): the run asks nothing
/// of a control the corpus does not kill.
pub const EXPECTED_SURVIVOR_ACTION: &str = "nothing: it survived, as its expectation states";

/// The `expectation` member of a mutation row whose mutation states `expect` (the row's own
/// `expect`, [`crate::Expect`]): `{verdict, detail}`, `verdict` `met`, `unmet` or `inconclusive`
/// as the row's `status` answers the claim, null for a row without `expect`. It is a function of
/// the row's status, which does not depend on the schedule, so it is the same under `--full` and
/// first-kill; `detail` names what the row says against the claim (the killers, the status, the
/// programs left undecided), and says when a met control is vacuous or met only within limits.
///
/// - `killed`: a kill is a difference in every model, so a control's claim is false of the
///   corpus (unmet) and a kill expectation's met.
/// - `survived`: no program distinguished, so a control is met and a kill expectation unmet. A
///   survival that rests on a horizon (`horizon`) or on a stop that hides the edit
///   (`stop_hides_edit`) is weaker: no program observed past the horizon, or took the edited step,
///   so the control is met only within what the runs observed, and `detail` says so
///   ([`survival_limits`]).
/// - `equivalent`, `unkillable`: no program of any corpus can kill the mutant, which a control's
///   claim follows from (met, but vacuous: it tests no observation) and a kill expectation's
///   contradicts (unmet).
/// - `timeout`, `unknown`: kink could not decide whether some program distinguishes, so the claim
///   is neither confirmed nor refuted (inconclusive).
/// - every other status (`invalid-mutation`, `not-admitted`, `error`, a projection's
///   `undecided`): no verdict exists to check (inconclusive); the row's own status already fails
///   the run.
///
/// A mutation that states `expect` per projection (`{NAME: "survive" | "kill"}`,
/// [`crate::Expected::Projections`]) is checked under each by the same rule, on the row's entry
/// for that projection ([`projection_expectations`]).
#[must_use]
pub fn mutation_expectation(row: &Value) -> Value {
    if let Some(named) = row["expect"].as_object() {
        return projection_expectations(row, named);
    }
    let Some(expect) = row["expect"].as_str().and_then(crate::Expect::parse) else {
        return Value::Null;
    };
    status_expectation(row, expect)
}

/// What the account of a survivor asks for ([`implied_expectation`]).
const UNACCOUNTED_ACTION: &str = "kill it with a case; or, if no corpus should kill it, mark it a \
     control with `expect = \"survive\"` and the argument in its `misunderstanding`; or waive it \
     with `[[waiver]] check = \"mutation\"`, citing what it rests on";

/// The expectation of a row whose mutation states no `expect`: every mutation is held to be
/// killed, or accounted for. `{verdict, detail, implied: true}`, with `waiver: {cites, reason,
/// ticket, outcome}` where `waiver` names the row:
///
/// | Status | no waiver | a waiver |
/// | --- | --- | --- |
/// | `killed` | holds | holds, the waiver `lapsed` (1) |
/// | `survived` | does-not-hold (1): unaccounted | [`crate::expect::WAIVED`], `waived` (0) |
/// | `equivalent`, `unkillable` | holds: no program of any corpus can kill it | holds, `lapsed` (1) |
/// | `timeout`, `unknown` | inconclusive (3) | inconclusive, `not-waived` |
///
/// A row with no verdict (`invalid-mutation`, `not-admitted`, `error`) has none (null), and its
/// own status says what failed; under a waiver it is inconclusive, `not-waived`. A survivor of a
/// mutation that states `expect = "survive"` is a control, accounted for by its expectation
/// ([`mutation_expectation`]); a mutation that states `expect` takes no waiver
/// ([`crate::mutation::MutationList::check_waivers`]).
///
/// A waiver that names programs in `while_waived` accepts a `survived` row only while each of
/// them has an expectation waiver among `programs`, the flow's ([`MutationWaiver::restored`]).
/// Where one has none, the survivor is unaccounted again, does-not-hold, and the waiver
/// `lapsed` (1), with `lapse: {reason: "expectation-restored", programs}` naming those programs:
/// the waived expectation it rested on is restored (or never was waived), so the corpus should
/// kill the mutant now, or the waiver be written afresh with a new reason. Every other status
/// is judged as without the key. The waiver states `while_waived` only where it is written, so
/// a waiver without it reads as before.
///
/// [`MutationWaiver::restored`]: crate::manifest::MutationWaiver::restored
#[must_use]
pub fn implied_expectation(
    row: &Value,
    waiver: Option<&crate::manifest::MutationWaiver>,
    programs: &[crate::manifest::Program],
) -> Value {
    use crate::manifest::WaiverOutcome;
    let status = row["status"].as_str().unwrap_or("no status");
    let restored = waiver.map_or_else(Vec::new, |waiver| waiver.restored(programs));
    let (verdict, detail, outcome) = match status {
        "killed" => (
            "holds",
            waiver.map(|_| {
                format!(
                    "killed by {}: the waiver accepts nothing, so drop it",
                    killers(row)
                )
            }),
            WaiverOutcome::Lapsed,
        ),
        "survived" if waiver.is_some() && !restored.is_empty() => (
            "does-not-hold",
            Some(format!(
                "survived, and its waiver has lapsed (expectation-restored): it rests on the \
                 waived expectation of {}, and the flow has no [[waiver]] check = \
                 \"expectation\" of {}, so the survival is unaccounted again: kill it with a \
                 case, or waive it afresh with a new reason",
                restored
                    .iter()
                    .map(|program| format!("`{program}`"))
                    .collect::<Vec<_>>()
                    .join(", "),
                if restored.len() == 1 { "it" } else { "them" },
            )),
            WaiverOutcome::Lapsed,
        ),
        "survived" if waiver.is_some() => (crate::expect::WAIVED, None, WaiverOutcome::Waived),
        "survived" => (
            "does-not-hold",
            Some(format!(
                "survived, and no expectation or waiver accounts for it: {UNACCOUNTED_ACTION}"
            )),
            WaiverOutcome::NotWaived,
        ),
        "equivalent" | crate::search::UNKILLABLE => (
            "holds",
            waiver.map(|_| {
                format!(
                    "{status}: no program of any corpus can kill it, so the waiver accepts \
                     nothing; drop it"
                )
            }),
            WaiverOutcome::Lapsed,
        ),
        "timeout" | "unknown" => (
            "inconclusive",
            Some(format!(
                "{}: whether some program kills it is not decided",
                undecided(row, status)
            )),
            WaiverOutcome::NotWaived,
        ),
        // A run on a selection of programs asked nothing of the corpus: nothing to account for.
        crate::search::NOT_KILLED_ON_SELECTION
        | crate::search::NOT_KILLED_BY_CANDIDATES
        | crate::search::UNDECIDED_ON_SELECTION => {
            return Value::Null;
        }
        _ if waiver.is_none() => return Value::Null,
        _ => (
            "inconclusive",
            Some(format!("it has no verdict: {}", with_reason(row, status))),
            WaiverOutcome::NotWaived,
        ),
    };
    let mut value = json!({"verdict": verdict, "detail": detail, "implied": true});
    if let Some(waiver) = waiver {
        value["waiver"] = json!({
            "cites": waiver.cites,
            "reason": waiver.reason,
            "ticket": waiver.ticket,
            "outcome": outcome.as_str(),
        });
        if !waiver.while_waived.is_empty() {
            value["waiver"]["while_waived"] = json!(waiver.while_waived);
        }
        if status == "survived" && !restored.is_empty() {
            value["waiver"]["lapse"] =
                json!({"reason": EXPECTATION_RESTORED, "programs": restored});
        }
    }
    value
}

/// Why a mutation waiver that names programs in `while_waived` lapsed on a survivor
/// (`waiver.lapse.reason`, [`implied_expectation`]): one of them has no expectation waiver.
pub const EXPECTATION_RESTORED: &str = "expectation-restored";

/// [`mutation_expectation`] of `row`'s own status against `expect`.
fn status_expectation(row: &Value, expect: crate::Expect) -> Value {
    let survive = expect == crate::Expect::Survive;
    let expected = if survive {
        "expected to survive"
    } else {
        "expected to be killed"
    };
    let status = row["status"].as_str().unwrap_or("no status");
    // A run on a selection of programs judged the mutant on some programs only: a kill there is
    // a kill, but nothing confirms or refutes the expectation otherwise (agreeing or undecided
    // cells alike), and it is not checked.
    if status == crate::search::NOT_KILLED_ON_SELECTION
        || status == crate::search::NOT_KILLED_BY_CANDIDATES
        || status == crate::search::UNDECIDED_ON_SELECTION
    {
        return Value::Null;
    }
    let (verdict, detail) = match status {
        "killed" if survive => (
            "does-not-hold",
            Some(format!("{expected}, killed by {}", killers(row))),
        ),
        "killed" => ("holds", None),
        "survived" if survive => ("holds", survival_limits(row)),
        "survived" => ("does-not-hold", Some(format!("{expected}, survived"))),
        "equivalent" | crate::search::UNKILLABLE if survive => (
            "holds",
            Some(format!(
                "vacuous: the mutant is {status}, so no program of any corpus can kill it, and the \
                 expectation tests no observation"
            )),
        ),
        "equivalent" | crate::search::UNKILLABLE => (
            "does-not-hold",
            Some(format!(
                "{expected}, {status}: no program of any corpus can kill it"
            )),
        ),
        "timeout" | "unknown" => (
            "inconclusive",
            Some(format!(
                "{expected}, {}: not confirmed",
                undecided(row, status)
            )),
        ),
        _ => (
            "inconclusive",
            Some(format!(
                "{expected}, but it has no verdict: {}",
                with_reason(row, status)
            )),
        ),
    };
    json!({"verdict": verdict, "detail": detail})
}

/// The expectation of a row whose mutation states `expect` per projection (`named`, `{NAME:
/// verdict}`): `{verdict, detail, projections}`, `projections` one `{name, verdict, detail}` per
/// named projection, in the row's listed order then by name, each [`mutation_expectation`]'s rule
/// on the row's entry for it (its `status`, `killer` and `reason`; a survivor's limits from the
/// row's `stop_hides_edit` and the horizons of the programs that agreed under it). In a flow
/// that declares no projection (a row with no `projections`) the one name is `default`, whose
/// status is the row's. A named projection the row has no entry for (`[run] projections` does
/// not list it, or `--verify` judged none) is `inconclusive`. `verdict` is the worst of them
/// (`unmet`, then `inconclusive`, then `met`) and `detail` the details of those with that
/// verdict, each prefixed `under NAME: `.
fn projection_expectations(row: &Value, named: &serde_json::Map<String, Value>) -> Value {
    let listed = row["projections"].as_array();
    let mut names = listed
        .into_iter()
        .flatten()
        .filter_map(|entry| entry["name"].as_str())
        .filter(|name| named.contains_key(*name))
        .collect::<Vec<_>>();
    let rest = named
        .keys()
        .map(String::as_str)
        .filter(|name| !names.contains(name))
        .collect::<Vec<_>>();
    names.extend(rest);
    let entries = names
        .into_iter()
        .map(|name| {
            let expect = named[name].as_str().and_then(crate::Expect::parse);
            let judged = match listed {
                None if name == crate::manifest::DEFAULT_PROJECTION => Some(row.clone()),
                None => None,
                Some(listed) => listed
                    .iter()
                    .find(|entry| entry["name"] == name)
                    .map(|entry| projection_row(row, entry, name)),
            };
            let value = match (expect, judged) {
                (Some(expect), Some(judged)) => status_expectation(&judged, expect),
                (expect, _) => {
                    let expected = if expect == Some(crate::Expect::Survive) {
                        "expected to survive"
                    } else {
                        "expected to be killed"
                    };
                    let why = if listed.is_some() {
                        "[run] projections does not list it (or it has `run = false`)"
                    } else {
                        "the run judged no projection"
                    };
                    json!({"verdict": "inconclusive",
                           "detail": format!("{expected}, but not judged: {why}")})
                }
            };
            json!({"name": name, "verdict": value["verdict"], "detail": value["detail"]})
        })
        .collect::<Vec<_>>();
    let verdict = ["does-not-hold", "inconclusive"]
        .into_iter()
        .find(|verdict| entries.iter().any(|entry| entry["verdict"] == *verdict))
        .unwrap_or("holds");
    let details = entries
        .iter()
        .filter(|entry| entry["verdict"] == verdict)
        .filter_map(|entry| {
            Some(format!(
                "under {}: {}",
                entry["name"].as_str()?,
                entry["detail"].as_str()?
            ))
        })
        .collect::<Vec<_>>();
    json!({
        "verdict": verdict,
        "detail": (!details.is_empty()).then(|| details.join("; ")),
        "projections": entries,
    })
}

/// The row [`status_expectation`] reads for `row`'s entry under the projection `name`: the
/// entry's `status`, `killer` and `reason`, the row's `stop_hides_edit` (a function of the edit
/// and the corpus, whatever is observed) and, as `horizon`, the horizons of the programs that
/// agreed under it (the row's executed entries and its `projection_search`'s).
fn projection_row(row: &Value, entry: &Value, name: &str) -> Value {
    let agreed = row["executed"]
        .as_array()
        .into_iter()
        .flatten()
        .chain(
            row["projection_search"]["executed"]
                .as_array()
                .into_iter()
                .flatten(),
        )
        .filter(|executed| executed["projections"][name] == "agree")
        .cloned()
        .collect::<Vec<_>>();
    let horizons = survivor_horizons(&agreed);
    json!({
        "status": entry["status"],
        "killer": entry["killer"],
        "reason": entry["reason"],
        "stop_hides_edit": row["stop_hides_edit"],
        "horizon": if horizons.is_empty() { Value::Null } else { json!(horizons) },
    })
}

/// What limits a met control's survival, null when nothing does: a survivor some program of
/// which agreed only up to the horizon of a baseline's observation channel (`horizon`), on which
/// the mutant may differ past it, and one whose edited rule's step the stop hides from every
/// program (`stop_hides_edit`), on which no run shows what the edit changes. Either way the
/// control's claim holds only of what the runs observed, which is weaker than survival.
fn survival_limits(row: &Value) -> Option<String> {
    let mut limits = Vec::new();
    let horizons = row["horizon"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|entry| entry["program"].as_str())
        .collect::<Vec<_>>();
    if !horizons.is_empty() {
        limits.push(format!(
            "{} agreed only up to the horizon of a baseline's observation channel (horizon), and \
             the mutant may differ past it",
            horizons.join(", ")
        ));
    }
    if row["stop_hides_edit"]
        .as_array()
        .is_some_and(|hidden| !hidden.is_empty())
    {
        limits.push(
            "the stop hides the edit from every program (stop_hides_edit), so no run shows what \
             it changes"
                .to_owned(),
        );
    }
    (!limits.is_empty()).then(|| {
        format!(
            "met only within what the runs observed: {}; the row's action says what would \
             observe more",
            limits.join("; ")
        )
    })
}

/// The programs that killed a row: its `killed_by` (`--full`), else its `killer`.
fn killers(row: &Value) -> String {
    let all = row["killed_by"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .collect::<Vec<_>>();
    if all.is_empty() {
        row["killer"].as_str().unwrap_or("a program").to_owned()
    } else {
        all.join(", ")
    }
}

/// `status` with each program the row's search left undecided and its cause (`executed` entries
/// whose outcome is neither `agree` nor `distinguish`), or with the row's reason when it names
/// none.
fn undecided(row: &Value, status: &str) -> String {
    let programs = row["executed"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|entry| entry["outcome"] != "agree" && entry["outcome"] != "distinguish")
        .filter_map(|entry| {
            let program = entry["program"].as_str()?;
            let cause = entry["cause"]
                .as_str()
                .or_else(|| entry["outcome"].as_str())
                .unwrap_or("undecided");
            Some(format!("{program}: {cause}"))
        })
        .collect::<Vec<_>>();
    if programs.is_empty() {
        with_reason(row, status)
    } else {
        format!("{status} ({})", programs.join("; "))
    }
}

/// `status`, with the row's reason in parentheses when it has one.
fn with_reason(row: &Value, status: &str) -> String {
    match row["reason"].as_str() {
        Some(reason) => format!("{status} ({reason})"),
        None => status.to_owned(),
    }
}

/// Each row's `expectation`: the one its mutation states ([`mutation_expectation`]), else the
/// one every mutation is held to ([`implied_expectation`]: some program kills it, unless a
/// `[[waiver]] check = "mutation"` of `waivers` accepts its survival, its `while_waived` read
/// against the expectation waivers of `programs`, the flow's); and the `survived` row of
/// a met control whose survival nothing limits asks nothing ([`EXPECTED_SURVIVOR_ACTION`]; one
/// resting on a horizon or a hidden edit keeps its action). Returns the run document's
/// `expectations`: the ids of the rows whose stated expectation holds, does not hold and is
/// inconclusive (`holds`, `does-not-hold`, `inconclusive`), in row order; `unaccounted`, the
/// survivors no expectation and no waiver accounts for, `waived`, the survivors a waiver accepts,
/// and `lapsed`, the rows whose waiver accepts nothing; and `unchecked`, the ids of the mutations
/// of `list` that state `expect` and have no row (the run stopped before them at a corpus error,
/// or `--only` left them out), in list order, so that no expectation the run did not check reads
/// as met.
pub fn check_expectations(
    mutations: &mut [Value],
    list: &[Mutation],
    waivers: &[crate::manifest::MutationWaiver],
    programs: &[crate::manifest::Program],
) -> Value {
    let mut verdicts = BTreeMap::from([
        ("holds", Vec::new()),
        ("does-not-hold", Vec::new()),
        ("inconclusive", Vec::new()),
        ("unaccounted", Vec::new()),
        ("waived", Vec::new()),
        ("lapsed", Vec::new()),
        ("unchecked", Vec::new()),
    ]);
    for row in mutations.iter_mut() {
        let stated = !row["expect"].is_null();
        let expectation = if stated {
            mutation_expectation(row)
        } else {
            let waiver = waivers
                .iter()
                .find(|waiver| row["id"] == waiver.mutation.as_str());
            implied_expectation(row, waiver, programs)
        };
        let listed = match expectation["verdict"].as_str() {
            Some(verdict) if stated => Some(verdict),
            Some("does-not-hold") => Some("unaccounted"),
            Some(crate::expect::WAIVED) => Some("waived"),
            _ => None,
        };
        if let Some(ids) = listed.and_then(|key| verdicts.get_mut(key)) {
            ids.push(row["id"].clone());
        }
        if crate::expect::lapsed(&expectation)
            && let Some(ids) = verdicts.get_mut("lapsed")
        {
            ids.push(row["id"].clone());
        }
        if row["status"] == "survived"
            && row["expect"] == crate::Expect::Survive.as_str()
            && expectation["verdict"] == "holds"
            && expectation["detail"].is_null()
        {
            row["action"] = json!(EXPECTED_SURVIVOR_ACTION);
        }
        row["expectation"] = expectation;
    }
    let unchecked = list
        .iter()
        .filter(|mutation| mutation.expect.is_some())
        .filter(|mutation| {
            !mutations
                .iter()
                .any(|row| row["id"] == mutation.id.as_str())
        })
        .map(|mutation| json!(mutation.id))
        .collect();
    verdicts.insert("unchecked", unchecked);
    json!(verdicts)
}

/// The verdict of a pending row's `expectation` ([`pending_expectation`]): a word that says the
/// mutation's expectation was not checked, since the mutant has no verdict, and that a ticket
/// accounts for that (`reference/checks.toml`, check `mutation-expectation`, `not_run`: status 0).
pub const PENDING: &str = "pending";

/// What became of a `pending` marker against its row ([`pending_expectation`]): it holds, it
/// has lapsed, or the row is neither.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PendingOutcome {
    /// `not-admitted` with reason `consistency-open`: the marker accounts for the row.
    Pending,
    /// A verdict (`killed`, `survived`, `equivalent`, `unkillable`): the check decides the
    /// mutant now, so the ticket appears to have landed (status 1).
    Lapsed,
    /// Any other status or reason: the marker accounts for nothing, and the row's own status
    /// stands.
    NotPending,
}

impl PendingOutcome {
    /// The outcome's name in documents (`expectation.pending.outcome` on run rows;
    /// `families.flips.items[].pending.outcome` on coverage flips).
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Pending => "pending",
            Self::Lapsed => "lapsed",
            Self::NotPending => "not-pending",
        }
    }
}

/// The `expectation` of a row whose mutation states `pending` ([`crate::PendingMarker`]), from the
/// one it has without the marker (`expectation`, [`implied_expectation`]; a pending mutation states
/// no `expect` and takes no waiver). The marker changes no status and no verdict; it says only how
/// the row is accounted for, in `pending: {ticket, reason, outcome, detail}`:
///
/// | Row | `expectation` | outcome | status |
/// | --- | --- | --- | --- |
/// | `not-admitted`, `consistency-open` | [`PENDING`] | `pending` | 0 |
/// | `killed`, `survived`, `equivalent`, `unkillable` | as without the marker | `lapsed` | 1, joined with the expectation's |
/// | any other | as without the marker, or inconclusive where it has none | `not-pending` | the row's own |
///
/// - A consistency-open row has no answer (status 3, [`crate::cli::mutation_exit_status`]): the
///   check could not decide whether two of the mutant's equations give two values at one
///   instance, so the mutant may have no model, and no run of it means anything. Retrying does
///   not help until the check can decide such a pair, which is the ticket's work. The marker
///   names that work, so the row is accounted for: no finding, and not unanswered either, since
///   the author has said what would answer it. It stays visible (the row's `expectation` and the
///   document's `pending`), it is counted neither killed nor waived nor accounted for by a
///   verdict, and the mutation score, which counts verdicts, does not see it.
/// - A verdict means the check decided the mutant: what the ticket waited for has happened, so
///   the marker is stale, a finding that says to drop it. The verdict is reported as it would be
///   without the marker, since the marker never claimed one.
/// - Any other row (`inconsistent-mutant`, another refusal, `invalid-mutation`, `error`,
///   `timeout`, `unknown`) is not what the marker accounts for, so its own status stands: an
///   author's error stays 2, a run without an answer stays 3. A row with no expectation is
///   given an inconclusive one, as a waiver's row is, which moves no status that 2 or 1 already
///   gives.
#[must_use]
pub fn pending_expectation(
    row: &Value,
    expectation: Value,
    marker: &crate::PendingMarker,
) -> Value {
    let status = row["status"].as_str().unwrap_or("no status");
    let open = status == "not-admitted" && row["reason"] == crate::cli::CONSISTENCY_OPEN;
    let (outcome, detail) = if open {
        (
            PendingOutcome::Pending,
            format!(
                "pending on `{}`: {}; k-rust's consistency check could not decide the mutant \
                 (consistency-open), and the ticket names the work that would let it decide",
                marker.ticket, marker.reason
            ),
        )
    } else if matches!(
        status,
        "killed" | "survived" | "equivalent" | crate::search::UNKILLABLE
    ) {
        (
            PendingOutcome::Lapsed,
            format!(
                "it is pending on `{}`, but the mutant now has a verdict ({status}): the ticket \
                 appears to have landed, so drop `pending`",
                marker.ticket
            ),
        )
    } else {
        (
            PendingOutcome::NotPending,
            format!(
                "it is pending on `{}`, which accounts only for a mutant the consistency check \
                 could not decide (not-admitted, consistency-open); this row is {}, whose own \
                 status stands",
                marker.ticket,
                with_reason(row, status)
            ),
        )
    };
    let mut value = match outcome {
        PendingOutcome::Pending => json!({
            "verdict": PENDING,
            "detail": detail,
            "implied": true,
        }),
        _ if expectation.is_null() => json!({
            "verdict": "inconclusive",
            "detail": format!("it has no verdict: {}", with_reason(row, status)),
            "implied": true,
        }),
        _ => expectation,
    };
    value["pending"] = json!({
        "ticket": marker.ticket,
        "reason": marker.reason,
        "outcome": outcome.as_str(),
        "detail": detail,
    });
    value
}

/// Whether `expectation`, a mutation row's `expectation` member, says that its `pending` marker
/// holds ([`pending_expectation`]).
#[must_use]
pub fn pending_holds(expectation: &Value) -> bool {
    expectation["pending"]["outcome"] == PendingOutcome::Pending.as_str()
}

/// Whether `expectation`, a mutation row's `expectation` member, says that its `pending` marker
/// has lapsed ([`pending_expectation`]): status 1.
#[must_use]
pub fn pending_lapsed(expectation: &Value) -> bool {
    expectation["pending"]["outcome"] == PendingOutcome::Lapsed.as_str()
}

/// Each row's `expectation` under its mutation's `pending` marker among `markers`
/// ([`pending_expectation`]), after [`check_expectations`] gave it the one without. Returns the
/// run document's `pending`, `{count, rows, lapsed}`: `rows` each row whose marker holds, `lapsed`
/// each whose marker has lapsed, in row order, each as `{id, ticket}`, and `count` the number of
/// `rows`; `None` where no marker names a row of the run, so a document without one is the
/// document it was before markers.
pub fn check_pending(mutations: &mut [Value], markers: &[crate::PendingMarker]) -> Option<Value> {
    let mut held = Vec::new();
    let mut lapsed = Vec::new();
    let mut marked = false;
    for row in mutations.iter_mut() {
        let Some(marker) = markers
            .iter()
            .find(|marker| row["id"] == marker.mutation.as_str())
        else {
            continue;
        };
        marked = true;
        let without = row["expectation"].take();
        let expectation = pending_expectation(row, without, marker);
        let entry = json!({"id": row["id"], "ticket": marker.ticket});
        if pending_holds(&expectation) {
            held.push(entry);
        } else if pending_lapsed(&expectation) {
            lapsed.push(entry);
        }
        row["expectation"] = expectation;
    }
    marked.then(|| json!({"count": held.len(), "rows": held, "lapsed": lapsed}))
}

/// One line per mutation row of a run document whose expectation does not hold, is inconclusive
/// or has a lapsed waiver (`mutation ID: DETAIL`), in row order, then one per row whose `pending`
/// marker has lapsed ([`pending_lapsed`]), in row order, then one per candidate fix of the
/// document's `waiver_fixes` ([`waiver_fixes`]), one per obligation of a query document whose
/// pattern's expectation fails (`pattern ID: DETAIL`), and one per `[[coverage.pending]]` flip
/// whose outcome is `lapsed` or `not-pending` (`flip ID: DETAIL`), which both front ends print on
/// stderr whatever the output format: a command that fails on an expectation or pending marker
/// says which.
#[must_use]
pub fn expectation_lines(document: &Value) -> Vec<String> {
    let lines = |key: &str, noun: &str| {
        document[key]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|row| {
                matches!(
                    row["expectation"]["verdict"].as_str(),
                    Some("does-not-hold" | "inconclusive")
                ) || crate::expect::lapsed(&row["expectation"])
            })
            .map(|row| {
                format!(
                    "{noun} {}: {}",
                    row["id"].as_str().unwrap_or("?"),
                    row["expectation"]["detail"].as_str().unwrap_or("no detail")
                )
            })
            // A lapsed `pending` marker is a finding of its own, whatever the expectation says.
            .chain(
                document[key]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter(|row| pending_lapsed(&row["expectation"]))
                    .map(|row| {
                        format!(
                            "{noun} {}: {}",
                            row["id"].as_str().unwrap_or("?"),
                            row["expectation"]["pending"]["detail"]
                                .as_str()
                                .unwrap_or("no detail")
                        )
                    }),
            )
            .collect::<Vec<_>>()
    };
    let mut all = lines("mutations", "mutation");
    // A candidate fix is said loudly: the edit may lift the waiver it names.
    all.extend(
        waiver_fixes(document["mutations"].as_array().map_or(&[][..], Vec::as_slice))
            .and_then(|fixes| fixes.as_array().cloned())
            .into_iter()
            .flatten()
            .map(|fix| {
                format!(
                    "mutation {}: a candidate fix of {}: its ends differ from the baseline's and                      meet the expectation the flow waives, so it kills nothing there; if the edit                      is right, apply it and lift the waiver",
                    fix["mutation"].as_str().unwrap_or("?"),
                    fix["program"].as_str().unwrap_or("?"),
                )
            }),
    );
    all.extend(lines("obligations", "pattern"));
    all.extend(
        document["families"]["flips"]["items"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|item| {
                matches!(
                    item["pending"]["outcome"].as_str(),
                    Some("lapsed" | "not-pending")
                )
            })
            .map(|item| {
                format!(
                    "flip {}: {}",
                    item["id"].as_str().unwrap_or("?"),
                    item["pending"]["detail"].as_str().unwrap_or("no detail")
                )
            }),
    );
    all.extend(
        document["families"]["flips"]["pending"]["not_pending"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|entry| entry["status"].is_null())
            .map(|entry| {
                format!(
                    "flip {}: {}",
                    entry["id"].as_str().unwrap_or("?"),
                    entry["detail"]
                        .as_str()
                        .unwrap_or("the pending flip is absent from this coverage document")
                )
            }),
    );
    all
}

/// The run document's `waiver_fixes`: each `(mutation, program)` of a row's `waiver_fixes`
/// (`search::waived`), a waived program on which the mutant's ends differ from the baseline's
/// and meet the expectation the flow waives, `[{mutation, program}]` in row order; `None` where
/// no row names one.
#[must_use]
pub fn waiver_fixes(mutations: &[Value]) -> Option<Value> {
    let fixes = mutations
        .iter()
        .flat_map(|row| {
            row["waiver_fixes"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|program| json!({"mutation": row["id"], "program": program}))
        })
        .collect::<Vec<_>>();
    (!fixes.is_empty()).then(|| json!(fixes))
}

/// Each `(mutation, program)` of the rows' `member`, a list of program ids, as
/// `[{mutation, program}]` in row order (the run document's `ruled.beside` for `ruled_beside`).
#[must_use]
pub fn row_pairs(mutations: &[Value], member: &str) -> Value {
    json!(
        mutations
            .iter()
            .flat_map(|row| {
                row[member]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .map(|program| json!({"mutation": row["id"], "program": program}))
            })
            .collect::<Vec<_>>()
    )
}

/// The ids of the survivors among the document's mutation rows, in run order.
pub fn survivors(mutations: &[Value]) -> Vec<Value> {
    mutations
        .iter()
        .filter(|row| {
            SURVIVOR_STATUSES
                .iter()
                .any(|status| row["status"] == *status)
        })
        .map(|row| row["id"].clone())
        .collect()
}

/// The run document's `projection_counts`, for a run whose rows carry `projections` (a flow that
/// declares `[[projection]]`; `None` otherwise): one `{name, counts, survivors}` per projection
/// the rows name, in the order they first name them, `counts` the rows per status under it (each
/// of [`crate::search::STATUSES`], then `undecided`, then `not-judged` where some row has it) and
/// `survivors` the ids of the rows whose status under it is a survivor's ([`SURVIVOR_STATUSES`]),
/// in row order. They count the run's
/// rows, as `counts` and `survivors` do; a lock's counts per projection count the rows its
/// section holds ([`crate::verdicts`]).
#[must_use]
pub fn projection_counts(mutations: &[Value]) -> Option<Value> {
    let tallies = crate::verdicts::projection_tallies(mutations);
    if tallies.is_empty() {
        return None;
    }
    // Each row with its status under the projection `name`.
    let entries = |name: &Value| {
        mutations
            .iter()
            .filter_map(|row| {
                let entry = row["projections"]
                    .as_array()?
                    .iter()
                    .find(|entry| entry["name"] == *name)?;
                Some((row, entry["status"].as_str().unwrap_or_default()))
            })
            .collect::<Vec<_>>()
    };
    Some(json!(
        tallies
            .iter()
            .map(|tally| {
                let name = &tally["name"];
                // `not-judged` is counted only where some row has it (`[run]
                // executed_cells_only`), so a document without one is the bytes it was.
                let not_judged = entries(name)
                    .iter()
                    .any(|(_, at)| *at == crate::projected::NOT_JUDGED);
                let counts = crate::search::STATUSES
                    .iter()
                    .chain([&crate::projected::UNDECIDED])
                    .chain(not_judged.then_some(&crate::projected::NOT_JUDGED))
                    .map(|status| {
                        let count = entries(name).iter().filter(|(_, at)| at == status).count();
                        ((*status).to_owned(), json!(count))
                    })
                    .collect::<serde_json::Map<_, _>>();
                let survivors = entries(name)
                    .into_iter()
                    .filter(|(_, status)| SURVIVOR_STATUSES.contains(status))
                    .map(|(row, _)| row["id"].clone())
                    .collect::<Vec<_>>();
                json!({"name": name, "counts": counts, "survivors": survivors})
            })
            .collect::<Vec<_>>()
    ))
}

/// The pseudo-reason [`action`] reads for a `survived` row of a grammar mutation (one with a
/// `grammar` member, [`crate::reparse`]) whose own `reason` is null: every case agreed, so the
/// case to write is one whose parse differs. The row's `reason` stays null.
pub const GRAMMAR_SURVIVOR_REASON: &str = "grammar-survivor";

/// What a grammar survivor asks for ([`GRAMMAR_SURVIVOR_REASON`], [`grammar_targets`]).
const GRAMMAR_SURVIVOR_ACTION: &str = "write a case that tells the two grammars apart (the \
     declaration before and after, rules): a program stating `expect = { rejected = \"parse\" }` \
     whose text the mutant's grammar parses and the specification's does not, where the mutant \
     adds texts, or a program the specification accepts and the mutant does not parse, or \
     parses to another term whose run differs; the edit's form does not say which, and every \
     case parsed agreed (grammar). Where the mutant's later layers reject every text its grammar adds (an \
     added production no rule reads and no macro expands away), no case tells it apart: argue it and keep \
     it with `expect = \"survive\"`, or drop it";

/// Whether `row` is a judged grammar mutation's (it has `grammar`) with a grammar declaration
/// among its `rules`: a rule mutation whose cases were parsed again because it edits a macro rule
/// (PJ-35) has `grammar` too, but no declaration a missing case's text must tell apart, so it is
/// no grammar target and its survivor's action is a rule survivor's.
#[must_use]
pub fn edits_grammar(row: &Value) -> bool {
    row.get("grammar").is_some()
        && entries(row, "rules")
            .iter()
            .any(|rule| rule["kind"] == "grammar")
}

/// The run document's `grammar_targets` (PJ-34), for a run some row of which is a grammar
/// mutation the search judged (it has a `grammar` member, [`crate::reparse`]); `None` otherwise,
/// so a run that judges no grammar mutation writes the document it wrote before. One entry per
/// `survived` grammar row, in row order: `{mutation, declarations, rejected, action}`, where
/// `declarations` are the row's grammar `rules` entries (`{file, label, start_line, end_line,
/// before, after}`: the specification's declaration and the mutant's, between which a missing
/// case's text must tell), and `rejected` the programs stating `rejected = "parse"` that the
/// mutant rejects too (the malformed cases the corpus has, which do not tell this mutant
/// apart). A survivor of a grammar mutation is a target for a case the specification rejects
/// at parse, or for one it accepts and the mutant parses apart or not at all; the edit's form
/// does not say which, since a kill's direction is its witness's ([`crate::reparse`]). The list
/// is read from the rows alone, which a warm run repeats.
#[must_use]
pub fn grammar_targets(mutations: &[Value]) -> Option<Value> {
    if !mutations.iter().any(|row| row.get("grammar").is_some()) {
        return None;
    }
    Some(json!(
        mutations
            .iter()
            .filter(|row| row["status"] == "survived" && edits_grammar(row))
            .map(|row| {
                let declarations = entries(row, "rules")
                    .iter()
                    .filter(|rule| rule["kind"] == "grammar")
                    .map(|rule| {
                        json!({
                            "file": rule["file"],
                            "label": rule["label"],
                            "start_line": rule["start_line"],
                            "end_line": rule["end_line"],
                            "before": rule["before"],
                            "after": rule["after"],
                        })
                    })
                    .collect::<Vec<_>>();
                let rejected = entries(row, "grammar")
                    .iter()
                    .filter(|case| case["stated"] == "parse" && case["reparse"] == "rejected")
                    .map(|case| case["program"].clone())
                    .collect::<Vec<_>>();
                json!({
                    "mutation": row["id"],
                    "declarations": declarations,
                    "rejected": rejected,
                    "action": GRAMMAR_SURVIVOR_ACTION,
                })
            })
            .collect::<Vec<_>>()
    ))
}

/// The entries of `row`'s array `member`, none where it is no array.
fn entries<'r>(row: &'r Value, member: &str) -> &'r [Value] {
    row[member].as_array().map_or(&[], Vec::as_slice)
}

/// The kill matrix of a full run (`run --full`), from its program rows (the `coverage` rows, in
/// corpus order) and its mutation rows: `{programs: [{id, kills, sole_killer_of, undecided}]}`,
/// one entry per program that can kill (`comparable` or `comparable-prefix`), in corpus order (a list, since a JSON
/// object would order the ids by name): each program of `run`'s O ([`crate::results::counts`]; one
/// whose baseline ends in a ticket included, its cells unknown by kink-campaign's ticket rule),
/// and each waived program that kills outside O ([`crate::results::kills_waived`]), whose entry
/// says `waived: true`, so that every program a row's `killed_by` names has its entry. `kills`
/// are the mutations (in row order) whose `killed_by` holds the program, `sole_killer_of` those
/// whose `killed_by` is exactly the program (a kill a waived program shares is no counting
/// program's alone), and `undecided` those whose `executed` has an entry of the program with an
/// outcome other than `agree` and `distinguish` (a timeout, an unknown, an incomparable, an error
/// or a failed run), or, for a grammar mutation, whose `grammar` case of the program is `unknown`
/// (its reparse, which runs nothing, left it undecided), or, for a waived program, whose
/// `waiver_undecided` names it, and for a program judged by its ruling (`[ruled]`), whose
/// `ruled_undecided` names it (a difference the ruling cannot judge): the cells where the
/// program might kill and the run could not tell. A row with no cell (a mutation that does not
/// resolve, an `unkillable` one, a corpus error, a mutant that failed as a whole) is in no list.
/// Nothing reads it back.
pub fn matrix(programs: &[Value], mutations: &[Value]) -> Value {
    let comparable = programs
        .iter()
        .filter(|row| crate::results::counts(row) || crate::results::kills_waived(row))
        .map(|row| {
            let id = &row["id"];
            let waived = !crate::results::counts(row);
            let ids = |keep: &dyn Fn(&Value) -> bool| {
                mutations
                    .iter()
                    .filter(|mutation| keep(mutation))
                    .map(|mutation| mutation["id"].clone())
                    .collect::<Vec<_>>()
            };
            let killed_by = |mutation: &Value| {
                mutation["killed_by"]
                    .as_array()
                    .map(Vec::as_slice)
                    .unwrap_or_default()
                    .to_vec()
            };
            let mut entry = json!({
                "id": id,
                "kills": ids(&|mutation| killed_by(mutation).contains(id)),
                "sole_killer_of": ids(&|mutation| killed_by(mutation) == [id.clone()]),
                "undecided": ids(&|mutation| {
                    mutation["executed"].as_array().into_iter().flatten().any(|entry| {
                        entry["program"] == *id
                            && entry["outcome"] != "agree"
                            && entry["outcome"] != "distinguish"
                    }) || mutation["grammar"].as_array().into_iter().flatten().any(|case| {
                        case["program"] == *id && case["verdict"] == "unknown"
                    }) || (waived
                        && mutation["waiver_undecided"]
                            .as_array()
                            .is_some_and(|programs| programs.contains(id)))
                        || mutation["ruled_undecided"]
                            .as_array()
                            .is_some_and(|programs| programs.contains(id))
                }),
            });
            // Absent on a counting program's entry, so a flow with no waived program's matrix is
            // the one it was.
            if waived {
                entry["waived"] = json!(true);
            }
            entry
        })
        .collect::<Vec<_>>();
    json!({"programs": comparable})
}

/// What a full run's mutation `row` (`run --full`) states of each program, as an obligation of
/// the corpus ([`crate::prune`]): "some program kills the mutation", an existential over the
/// corpus as a pattern's obligation is ([`crate::query`]).
///
/// - A row that a program can kill (`killed`, or a survivor: `survived`, `timeout`, `unknown`)
///   is an obligation. Its dischargers are `killed_by`, every program whose cell is a proved
///   difference; its unknown cells are the programs whose executed entry is neither `agree` nor
///   `distinguish` (a timeout, an unknown, an incomparable, an error or a failed run) and the
///   waived programs its `waiver_undecided` names, as the kill matrix's `undecided` lists them
///   ([`matrix`]). A killed row whose `killed_by` is null
///   (no full fold decided it) names its `killer` alone.
/// - A killed row of a mutation that expects to survive ([`expects_survival`]) is no obligation:
///   its killers refute the expectation, a finding each of them is evidence of.
/// - Every other row (`equivalent`, `unkillable`, `not-admitted`, `invalid-mutation`, `error`) is
///   none: no program of any corpus kills it, or no verdict was reached; a row with no cell, a
///   mutant that failed as a whole, has the same status whatever programs the corpus holds.
#[must_use]
pub fn kill_cells(row: &Value) -> crate::prune::Reading {
    row_kill_cells(row, expects_survival(row))
}

/// Whether `row` states that its mutation survives on the row's own status: `expect =
/// "survive"`, or, in a flow that declares no projection (a row with no `projections`), `expect =
/// { default = "survive" }`, whose `default` is the row.
#[must_use]
pub fn expects_survival(row: &Value) -> bool {
    let survive = crate::Expect::Survive.as_str();
    row["expect"] == survive
        || (row["projections"].is_null() && row["expect"]["default"] == survive)
}

/// [`kill_cells`], the row's killers refuting a claim of survival where `survive`.
fn row_kill_cells(row: &Value, survive: bool) -> crate::prune::Reading {
    use crate::prune::{Cells, Reading};
    let status = row["status"].as_str().unwrap_or_default();
    let strings = |value: &Value| {
        value
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    let killers = || {
        if row["killed_by"].is_array() {
            strings(&row["killed_by"])
        } else {
            row["killer"]
                .as_str()
                .map(str::to_owned)
                .into_iter()
                .collect()
        }
    };
    if status == "killed" && survive {
        return Reading::Refuted(killers());
    }
    if status != "killed" && !SURVIVOR_STATUSES.contains(&status) {
        return Reading::None;
    }
    let mut unknown = Vec::new();
    for entry in row["executed"].as_array().into_iter().flatten() {
        if entry["outcome"] != "agree"
            && entry["outcome"] != "distinguish"
            && let Some(program) = entry["program"].as_str()
            && !unknown.iter().any(|known| known == program)
        {
            unknown.push(program.to_owned());
        }
    }
    // A waived program's difference the ruling cannot judge (`waiver_undecided`), and a ruled
    // program's (`ruled_undecided`), is no kill and no agreement: an unknown cell, as the kill
    // matrix lists it ([`matrix`]).
    for program in row["waiver_undecided"]
        .as_array()
        .into_iter()
        .chain(row["ruled_undecided"].as_array())
        .flatten()
        .filter_map(Value::as_str)
    {
        if !unknown.iter().any(|known| known == program) {
            unknown.push(program.to_owned());
        }
    }
    let dischargers = if status == "killed" {
        killers()
    } else {
        Vec::new()
    };
    unknown.retain(|program| !dischargers.contains(program));
    Reading::Obligation(Cells {
        dischargers,
        unknown,
        unnamed: false,
    })
}

/// What a run's mutation `row` states of each program under the listed projection
/// `projection`, in a flow that declares `[[projection]]`, as the obligation "some program of the
/// projection's domain kills the mutation under it" ([`crate::prune`], "Projections"). A table
/// `expect` naming the projection `survive` is the claim its killers refute, as `expect =
/// "survive"` is the row's ([`kill_cells`]).
///
/// - `domain` `None`: the projection is judged as the run's own (`projected::Judge::Run`, no
///   `domain`), so its status is the row's and its cells are the row's own, read as
///   [`kill_cells`] reads them.
/// - `domain` the comparable programs of the projection's domain (corpus order): the cells are
///   the verdicts `run` gave each program under the projection, from the row's `executed` and
///   its `projection_search.executed` (a later entry for a program replaces an earlier):
///   `killed` discharges, `unknown` is an unknown cell, `agree` neither; the projection's
///   `killer` discharges where it is `killed`. A program outside the domain has no cell. A
///   status that is no kill obligation (`equivalent`, `unkillable`, `invalid-mutation`,
///   `not-admitted`, `error`, `no-comparable-program` among them) is none; `undecided` (a
///   projection `run` does not judge, or a search under the projections that judged nothing)
///   leaves each program of the domain with no verdict unknown. A row whose status no program
///   decides (a mutant-scope status, or no executed program) gives every projection its own
///   status, so its cells are the row's, restricted to the domain.
#[must_use]
pub fn projection_kill_cells(
    row: &Value,
    projection: &str,
    domain: Option<&[String]>,
) -> crate::prune::Reading {
    use crate::prune::{Cells, Reading};
    let survive = row["expect"][projection] == crate::Expect::Survive.as_str();
    let Some(domain) = domain else {
        return row_kill_cells(row, survive);
    };
    let within = |ids: Vec<String>| {
        ids.into_iter()
            .filter(|id| domain.contains(id))
            .collect::<Vec<_>>()
    };
    let executed = row["executed"].as_array().map_or(&[][..], Vec::as_slice);
    if !matches!(
        row["status"].as_str(),
        Some("killed" | "survived" | "unknown")
    ) || executed.is_empty()
    {
        return match row_kill_cells(row, survive) {
            Reading::Refuted(by) => Reading::Refuted(within(by)),
            Reading::Obligation(cells) => Reading::Obligation(Cells {
                dischargers: within(cells.dischargers),
                unknown: within(cells.unknown),
                unnamed: cells.unnamed,
            }),
            reading => reading,
        };
    }
    let entry = row["projections"]
        .as_array()
        .into_iter()
        .flatten()
        .find(|entry| entry["name"] == projection);
    let status = entry.and_then(|entry| entry["status"].as_str());
    let mut verdicts = BTreeMap::<&str, &str>::new();
    for judged in executed.iter().chain(
        row["projection_search"]["executed"]
            .as_array()
            .into_iter()
            .flatten(),
    ) {
        if let (Some(program), Some(verdict)) = (
            judged["program"].as_str(),
            judged["projections"][projection].as_str(),
        ) {
            verdicts.insert(program, verdict);
        }
    }
    let killer = entry
        .filter(|_| status == Some("killed"))
        .and_then(|entry| entry["killer"].as_str());
    let dischargers = domain
        .iter()
        .filter(|id| verdicts.get(id.as_str()) == Some(&"killed") || killer == Some(id.as_str()))
        .cloned()
        .collect::<Vec<_>>();
    if status == Some("killed") && survive {
        return Reading::Refuted(dischargers);
    }
    // A projection not judged past the row's first kill (`[run] executed_cells_only`) is read as
    // an undecided one: its cells with no verdict are unknown.
    let undecided =
        status == Some(crate::projected::UNDECIDED) || status == Some(crate::projected::NOT_JUDGED);
    if status != Some("killed")
        && !undecided
        && !status.is_some_and(|status| SURVIVOR_STATUSES.contains(&status))
    {
        return Reading::None;
    }
    let unknown = domain
        .iter()
        .filter(|id| !dischargers.contains(id))
        .filter(|id| match verdicts.get(id.as_str()) {
            Some(verdict) => *verdict == "unknown",
            None => undecided,
        })
        .cloned()
        .collect();
    Reading::Obligation(Cells {
        dischargers,
        unknown,
        unnamed: false,
    })
}

/// What a grammar mutation's `row` of `run` states of each program, as the obligation "some
/// program kills the mutation" ([`crate::prune`], "Grammar mutations"): the row's `grammar` gives
/// each case's verdict from parsing it again under the mutant's grammar, and no cell of it can be
/// asked one at a time. Its dischargers are the cases whose reparse kills, the row's killer where
/// it is `killed` and, in a full row (`run --full`, `killed_by` an array), every case whose cell
/// kills; its unknown cells the cases whose reparse is `unknown`, the executed entries neither
/// `agree` nor `distinguish`, and the cases left to a run (`run`): in a first-kill row unless the
/// row is `survived` (the search then ran every case and none killed), in a full row where no
/// executed entry decides the case's run (a call that ran no test). A killed row whose mutation
/// expects to survive is refuted by its dischargers; a row of another status than [`kill_cells`]
/// reads as an obligation is none.
#[must_use]
pub fn grammar_kill_cells(row: &Value) -> crate::prune::Reading {
    grammar_row_kill_cells(row, expects_survival(row))
}

/// [`grammar_kill_cells`], the row's dischargers refuting a claim of survival where `survive`.
fn grammar_row_kill_cells(row: &Value, survive: bool) -> crate::prune::Reading {
    use crate::prune::{Cells, Reading};
    let status = row["status"].as_str().unwrap_or_default();
    let cases = row["grammar"].as_array().map_or(&[][..], Vec::as_slice);
    let program = |case: &Value| case["program"].as_str().map(str::to_owned);
    let full = row["killed_by"].is_array();
    let mut dischargers = cases
        .iter()
        .filter(|case| case["verdict"] == "killed")
        .filter_map(program)
        .collect::<Vec<_>>();
    let known = |id: Option<&str>, dischargers: &mut Vec<String>| {
        if let Some(id) = id
            && !dischargers.iter().any(|known| known == id)
        {
            dischargers.push(id.to_owned());
        }
    };
    if status == "killed" {
        known(row["killer"].as_str(), &mut dischargers);
    }
    for killer in row["killed_by"].as_array().into_iter().flatten() {
        known(killer.as_str(), &mut dischargers);
    }
    if status == "killed" && survive {
        return Reading::Refuted(dischargers);
    }
    if status != "killed" && !SURVIVOR_STATUSES.contains(&status) {
        return Reading::None;
    }
    let decided = |case: &Value| {
        row["executed"]
            .as_array()
            .into_iter()
            .flatten()
            .any(|entry| {
                entry["program"] == case["program"]
                    && entry["alone"] != true
                    && (entry["outcome"] == "agree" || entry["outcome"] == "distinguish")
            })
    };
    let mut unknown = cases
        .iter()
        .filter(|case| {
            case["verdict"] == "unknown"
                || (case["verdict"] == "run"
                    && if full {
                        !decided(case)
                    } else {
                        status != "survived"
                    })
        })
        .filter_map(program)
        .collect::<Vec<_>>();
    for entry in row["executed"].as_array().into_iter().flatten() {
        if entry["outcome"] != "agree"
            && entry["outcome"] != "distinguish"
            && let Some(program) = entry["program"].as_str()
            && !unknown.iter().any(|known| known == program)
        {
            unknown.push(program.to_owned());
        }
    }
    unknown.retain(|program| !dischargers.contains(program));
    Reading::Obligation(Cells {
        dischargers,
        unknown,
        unnamed: false,
    })
}

/// What a grammar mutation's `row` states of each program under the listed projection
/// `projection`, in a flow that declares `[[projection]]` (R3; [`crate::prune`], "Grammar
/// mutations"), as [`projection_kill_cells`] reads a rule mutation's row:
///
/// - `domain` `None`: the projection is judged as the run's own, so its cells are the row's own
///   ([`grammar_kill_cells`]), a table `expect` naming it `survive` the claim they refute.
/// - `domain` the comparable programs of its domain: a case whose reparse decides it (`killed`,
///   `agree`, `unknown`) has that verdict under every projection, and a case left to a run has the
///   verdict `run` gave its run under the projection (the executed entries of the row and of its
///   `projection_search`, a later one replacing an earlier); the projection's `killer` discharges
///   where it is `killed`. A case of its domain with no verdict under it is unknown unless the
///   projection survived (the search under it then judged every case of its domain). A row whose
///   status no case decides gives every projection its own status, so its cells are the row's,
///   restricted to the domain; `undecided` leaves each case of the domain with no verdict
///   unknown.
#[must_use]
pub fn grammar_projection_kill_cells(
    row: &Value,
    projection: &str,
    domain: Option<&[String]>,
) -> crate::prune::Reading {
    use crate::prune::{Cells, Reading};
    let survive = row["expect"][projection] == crate::Expect::Survive.as_str();
    let Some(domain) = domain else {
        return grammar_row_kill_cells(row, survive);
    };
    let within = |ids: Vec<String>| {
        ids.into_iter()
            .filter(|id| domain.contains(id))
            .collect::<Vec<_>>()
    };
    if !matches!(
        row["status"].as_str(),
        Some("killed" | "survived" | "unknown" | "timeout")
    ) {
        return match grammar_row_kill_cells(row, survive) {
            Reading::Refuted(by) => Reading::Refuted(within(by)),
            Reading::Obligation(cells) => Reading::Obligation(Cells {
                dischargers: within(cells.dischargers),
                unknown: within(cells.unknown),
                unnamed: cells.unnamed,
            }),
            reading => reading,
        };
    }
    let entry = row["projections"]
        .as_array()
        .into_iter()
        .flatten()
        .find(|entry| entry["name"] == projection);
    let status = entry.and_then(|entry| entry["status"].as_str());
    let mut verdicts = BTreeMap::<&str, &str>::new();
    for case in row["grammar"].as_array().into_iter().flatten() {
        if let (Some(program), Some(verdict @ ("killed" | "agree" | "unknown"))) =
            (case["program"].as_str(), case["verdict"].as_str())
            && case["stated"].is_null()
        {
            verdicts.insert(program, verdict);
        }
    }
    for judged in row["executed"].as_array().into_iter().flatten().chain(
        row["projection_search"]["executed"]
            .as_array()
            .into_iter()
            .flatten(),
    ) {
        if let (Some(program), Some(verdict)) = (
            judged["program"].as_str(),
            judged["projections"][projection].as_str(),
        ) {
            verdicts.insert(program, verdict);
        }
    }
    let killer = entry
        .filter(|_| status == Some("killed"))
        .and_then(|entry| entry["killer"].as_str());
    let dischargers = domain
        .iter()
        .filter(|id| verdicts.get(id.as_str()) == Some(&"killed") || killer == Some(id.as_str()))
        .cloned()
        .collect::<Vec<_>>();
    if status == Some("killed") && survive {
        return Reading::Refuted(dischargers);
    }
    // A projection not judged past the row's first kill (`[run] executed_cells_only`) is read as
    // an undecided one: its cells with no verdict are unknown.
    let undecided =
        status == Some(crate::projected::UNDECIDED) || status == Some(crate::projected::NOT_JUDGED);
    if status != Some("killed")
        && !undecided
        && !status.is_some_and(|status| SURVIVOR_STATUSES.contains(&status))
    {
        return Reading::None;
    }
    let unknown = domain
        .iter()
        .filter(|id| !dischargers.contains(id))
        .filter(|id| match verdicts.get(id.as_str()) {
            Some(verdict) => *verdict == "unknown",
            None => status != Some("survived"),
        })
        .cloned()
        .collect();
    Reading::Obligation(Cells {
        dischargers,
        unknown,
        unnamed: false,
    })
}

/// Every program that cannot kill (its result class is not `comparable`), once, from the
/// `coverage` rows: `{id, class, cause}`.
pub fn unusable_programs(programs: &[Value]) -> Vec<Value> {
    programs
        .iter()
        .filter(|row| !ResultClass::can_kill(&row["class"]))
        .map(|row| json!({"id": row["id"], "class": row["class"], "cause": row["cause"]}))
        .collect()
}

/// The authored rules no resolving mutation of the list targets (the mutation-side analogue of
/// rule coverage; flow F-13, from the F-07 decision), in sentence order: `{module, index, label,
/// file, start_line, end_line, address, text}`, where `address` is how a mutation edit can
/// address the rule (`{"rule": label}`, or `{"file", "line"}` for an unlabelled rule) and
/// `text` its K text in the file's K view (null when the rule has no usable span).
/// Informational only: outside every digest and key.
pub fn untargeted_rules(
    rules: &[RuleText],
    targeted: &BTreeSet<kink_patch::SentenceRef>,
) -> Vec<Value> {
    rules
        .iter()
        .filter(|rule| !targeted.contains(&rule.at))
        .map(|rule| {
            let address = match &rule.label {
                Some(label) => json!({"rule": label}),
                None => json!({"file": rule.file, "line": rule.start_line}),
            };
            json!({
                "module": rule.at.module,
                "index": rule.at.index,
                "label": rule.label,
                "file": rule.file,
                "start_line": rule.start_line,
                "end_line": rule.end_line,
                "address": address,
                "text": rule.text,
            })
        })
        .collect()
}

/// Options of the `report` command.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ReportOptions {
    /// The cache directory; default `<directory of FLOW.toml>/.kink-flow`.
    pub cache: Option<PathBuf>,
}

/// `kink-flow report`: the stored run document, exactly as `run` last wrote it, or a
/// `kink-flow-report` document saying why there is none; and whether there was one.
pub fn report(manifest: &FlowManifest, options: &ReportOptions) -> (Value, bool) {
    report_spelled(manifest, options, &crate::cli::KinkFlowSpelling)
}

/// [`report`], the next steps of a missing or unreadable report spelled by `spelling`.
pub fn report_spelled(
    manifest: &FlowManifest,
    options: &ReportOptions,
    spelling: &dyn CommandSpelling,
) -> (Value, bool) {
    stored_report(&manifest.directory, options, spelling)
}

/// [`report_spelled`] for the corpus whose manifest is in `directory`: the stored report is a
/// file of the cache, and the cache directory is a function of the manifest's directory and
/// `--cache` alone, so a front end prints it without loading or building the specification.
pub fn stored_report(
    directory: &Path,
    options: &ReportOptions,
    spelling: &dyn CommandSpelling,
) -> (Value, bool) {
    let path = corpus_cache_directory(directory, options.cache.as_deref()).join(REPORT_FILE);
    match read_report(&path, spelling) {
        Ok(document) => (document, true),
        // Version 2 names, under the Z3 profile, the Z3 build of the process that looked
        // (`z3`, `crate::with_z3_build`), as every kink-flow document does: a stored run document
        // decided on another build is `unreadable`, and the two builds are then both named.
        Err((outcome, detail)) => (
            crate::with_z3_build(json!({
                "schema": MISSING_SCHEMA,
                "k_rust_revision": crate::k_rust_revision(),
                "profile": SolverProfile::BUILD.name(),
                "outcome": outcome,
                "path": path.display().to_string(),
                "detail": detail,
            })),
            false,
        ),
    }
}

/// The stored run document, or `(outcome, detail)` with outcome `missing` or `unreadable`.
fn read_report(
    path: &Path,
    spelling: &dyn CommandSpelling,
) -> Result<Value, (&'static str, String)> {
    let text = fs::read_to_string(path).map_err(|e| {
        (
            "missing",
            format!(
                "no run report ({e}): run `{}` first",
                spelling.command(Verb::Run)
            ),
        )
    })?;
    let again = spelling.verb(Verb::Run);
    let document = kink_patch::parse_json(&text).map_err(|e| match e {
        kink_patch::JsonError::Syntax(_) => ("unreadable", format!("the report is not JSON: {e}")),
        // Re-pin L1-3-tail: kink's depth limit or the host's refused stack, not a malformed file.
        other => ("unreadable", format!("the report cannot be read: {other}")),
    })?;
    // Its shape is this build's when the build is ([`kink_campaign::writer_difference`] below).
    if document["schema"] != RUN_SCHEMA {
        return Err((
            "unreadable",
            format!(
                "the report has schema {}, not {RUN_SCHEMA}: run `{again}` again",
                document["schema"]
            ),
        ));
    }
    // `report` honours the stored statuses without re-deriving them, so it prints only a document
    // this build wrote (packet CACHE-ID-fix-1): most verdict code has no version constant, and
    // only the build identity tells that it changed.
    if let Some(reason) = kink_campaign::writer_difference(
        &document["kink_build"],
        &document["kink"],
        &kink_campaign::kink_build(),
    ) {
        return Err((
            "unreadable",
            format!(
                "the report is not this build's ({reason}), so its statuses may rest on verdict \
                 code this build no longer runs: run `{again}` again"
            ),
        ));
    }
    if let Some(key) = kink_campaign::identity_difference(&document["kink"]) {
        return Err((
            "unreadable",
            format!(
                "the report was written under another kink identity (`{key}` is missing or \
                 differs), so its statuses may rest on algorithms this build no longer runs: run \
                 `{again}` again"
            ),
        ));
    }
    // Under the Z3 profile the statuses are a function of the Z3 build the document names
    // (`z3`), which a dynamically linked Z3 keeps outside the build identity above.
    if let Some(reason) =
        kink_campaign::z3_difference(document.get("z3"), &kink_campaign::z3_build())
    {
        return Err((
            "unreadable",
            format!(
                "the report is not this Z3 build's ({reason}), so its statuses may rest on solver \
                 answers this build does not give: run `{again}` again"
            ),
        ));
    }
    Ok(document)
}

#[cfg(test)]
mod tests {
    use super::*;
    use kink_campaign::{RunNotes, RunStop};
    use std::collections::BTreeMap;

    /// Every slot is named by what it is, not by its index: under `[observe]` and `[run]
    /// determinacy` the slot after the end slots is the observation slot and the last the
    /// determinacy slot, under the key alone the slot after the end slots is the determinacy slot,
    /// and a determinacy slot that distinguishes names its subjects; an `unknown` determinacy slot
    /// has its own cause, not the observation slot's.
    #[test]
    fn the_determinacy_slot_is_named_by_what_it_is() {
        let ends = crate::observed::WHOLE_TERM_SLOTS;
        assert_eq!(slot_names(ends, false, false), ends);
        assert_eq!(
            slot_names(ends, false, true),
            ["exit-stop", "whole-term", DETERMINACY_SLOT]
        );
        assert_eq!(
            slot_names(ends, true, true),
            [
                "exit-stop",
                "whole-term",
                OBSERVATION_SLOT,
                DETERMINACY_SLOT
            ]
        );
        let unknown = OracleOutcome::Unknown;
        let distinguish = OracleOutcome::Distinguish;
        let both = slot_names(ends, true, true);
        let slots = slots_value(
            &both,
            &[unknown, unknown, unknown, distinguish],
            None,
            None,
            false,
            &Value::Null,
        );
        assert_eq!(
            slots,
            json!({
                "exit-stop": {"outcome": "unknown"},
                "whole-term": {"outcome": "unknown"},
                "observations": {"outcome": "unknown"},
                "determinacy": {
                    "outcome": "distinguish",
                    "subjects": {"baseline": "decided", "mutant": "open"},
                },
            })
        );
        let agree = OracleOutcome::Agree;
        let run = TestRun::Compared(vec![agree, agree, unknown]);
        let cause = executed_cause(
            &slot_names(ends, false, true),
            &run,
            None,
            &[],
            Budget::default(),
            None,
            None,
            None,
        );
        assert_eq!(cause, Some(format!("determinacy: {DETERMINACY_UNKNOWN}")));
    }

    /// `grammar_targets` lists the `survived` rows of judged grammar mutations, each with its
    /// grammar declarations and the stated malformed cases the mutant rejects too; it is absent
    /// where no row is a judged grammar mutation, and a grammar row of another status and a
    /// rule row are not listed.
    #[test]
    fn grammar_targets_list_the_grammar_survivors() {
        let declaration = json!({
            "module": "CALC-SYNTAX", "index": 4, "file": "calc.k", "label": "mul",
            "start_line": 3, "end_line": 5, "edits": [0], "kind": "grammar",
            "before": "syntax Exp ::= Exp \"*\" Exp", "after": "syntax Exp ::= Exp Exp",
        });
        let case = |program: &str, stated: bool, reparse: &str| {
            let stated = stated.then_some("parse");
            json!({"program": program, "stated": stated, "reparse": reparse})
        };
        let rule = json!({"id": "rule", "status": "survived", "reason": null, "rules": []});
        assert_eq!(grammar_targets(std::slice::from_ref(&rule)), None);
        let survivor = json!({
            "id": "juxtapose", "status": "survived", "reason": null,
            "rules": [declaration],
            "grammar": [
                case("add", false, "same"),
                case("bad", true, "rejected"),
                case("worse", true, "rejected"),
            ],
        });
        let unknown = json!({
            "id": "plus", "status": "unknown", "reason": "grammar-run-not-supported",
            "rules": [], "grammar": [case("bad", true, "different")],
        });
        let targets = grammar_targets(&[rule, survivor, unknown]).expect("a grammar row");
        assert_eq!(targets.as_array().unwrap().len(), 1, "{targets:#}");
        let target = &targets[0];
        assert_eq!(target["mutation"], "juxtapose");
        assert_eq!(target["rejected"], json!(["bad", "worse"]));
        assert_eq!(
            target["declarations"],
            json!([{
                "file": "calc.k", "label": "mul", "start_line": 3, "end_line": 5,
                "before": "syntax Exp ::= Exp \"*\" Exp", "after": "syntax Exp ::= Exp Exp",
            }])
        );
        assert!(
            target["action"]
                .as_str()
                .unwrap()
                .contains("rejected = \"parse\""),
            "{target:#}"
        );
        assert_eq!(
            action("survived", Some(GRAMMAR_SURVIVOR_REASON)),
            Some(GRAMMAR_SURVIVOR_ACTION)
        );
    }

    /// A mutant run's evidence with both slots `unknown` and the leaves whose paths the bridge
    /// left incomplete.
    fn unknown(incomplete: &[usize]) -> TestEvidence {
        TestEvidence {
            test_id: "t".into(),
            run: SideRun::Sides {
                sides: vec![OracleSide::Unknown, OracleSide::Unknown],
            },
            notes: RunNotes {
                incomplete_leaves: incomplete.iter().copied().collect(),
                ..RunNotes::default()
            },
            ends: BTreeSet::new(),
            undefined_steps: false,
            one_sided_ends: BTreeSet::new(),
            stop_ends: BTreeSet::new(),
            end_readings: BTreeMap::new(),
            payloads: BTreeMap::new(),
        }
    }

    /// A census whose leaves hold, each, the open applications of these KORE symbols.
    fn census(leaf_open: &[&[&str]]) -> LeafCensus {
        LeafCensus {
            stop: RunStop::Finished,
            leaves: BTreeMap::new(),
            deepest: None,
            rule_ids: BTreeSet::new(),
            work: Some(1),
            open: Vec::new(),
            open_points: BTreeMap::new(),
            leaf_open: leaf_open
                .iter()
                .map(|symbols| symbols.iter().map(|s| (*s).to_owned()).collect())
                .collect(),
        }
    }

    /// The clause that names the open points a run's leaves stopped at (`open_point_clause`),
    /// which a mutant's executed cause and a refused baseline's cause carry: one clause per
    /// parameter, in name order, with the number of leaves that stopped there, and nothing for a
    /// run without one. `census_clause` appends it after the leaf counts. The census is
    /// synthetic: no registry row is undecided since k-rust's DECIDE4, so no default-mode run
    /// stops at an open point (kink `trust.md`, "What every verdict holds under"); the
    /// `OpenPoint` leaf a strict run gives is pinned by kink-native `tests/run_facts.rs`
    /// `a_guard_at_an_open_point_stops_and_neither_guard_lists_an_unsupported_hook`. That
    /// `LeafCensus::of` counts those leaves, and how a refused baseline's cause composes the
    /// clause (kink-flow `results.rs`), need a run that stops at one, and are not pinned here.
    #[test]
    fn a_census_names_each_open_point_its_leaves_stopped_at() {
        use kink_native::execution::HaltClass;
        assert_eq!(open_point_clause(&BTreeMap::new()), "");
        let open_points = BTreeMap::from([
            ("bytes-negative-start".to_owned(), 1),
            ("an-open-parameter".to_owned(), 2),
        ]);
        assert_eq!(
            open_point_clause(&open_points),
            "; 2 leaves stopped at a step depending on an-open-parameter, taking no reading of \
             it; 1 leaf stopped at a step depending on bytes-negative-start, taking no reading of \
             it"
        );
        let mut stopped = census(&[]);
        stopped.leaves = BTreeMap::from([(HaltClass::Stuck, 1), (HaltClass::Indeterminate, 3)]);
        stopped.deepest = Some(7);
        stopped.open_points = open_points;
        assert_eq!(
            census_clause(&stopped),
            "k-rust returned 4 leaves (stuck 1, indeterminate 3), the deepest at depth 7; 2 \
             leaves stopped at a step depending on an-open-parameter, taking no reading of it; 1 \
             leaf stopped at a step depending on bytes-negative-start, taking no reading of it"
        );
        stopped.open_points = BTreeMap::new();
        assert_eq!(
            census_clause(&stopped),
            "k-rust returned 4 leaves (stuck 1, indeterminate 3), the deepest at depth 7"
        );
    }

    /// A program is undecided by an open application only when every leaf whose path is
    /// incomplete holds an application of an edited function: a leaf incomplete for another
    /// reason (here a depth-bound leaf, which holds none) keeps the slots undecided by itself,
    /// whatever another leaf holds. A run with no incomplete path, a failed run, a run some slot
    /// of which distinguishes, and an application of a function the mutation does not edit give
    /// no such cause.
    #[test]
    fn an_open_application_is_the_cause_only_when_every_incomplete_leaf_holds_one() {
        let edited = BTreeSet::from(["f".to_owned()]);
        let undecided = TestRun::Compared(vec![OracleOutcome::Unknown, OracleOutcome::Unknown]);
        let cause = |run: &TestRun, incomplete: &[usize], leaves: &[&[&str]]| {
            open_application_cause(
                run,
                Some(&unknown(incomplete)),
                Some(&census(leaves)),
                &edited,
            )
        };
        assert!(cause(&undecided, &[0], &[&["Lblf"]]));
        assert!(cause(&undecided, &[1], &[&[], &["Lblf", "Lblg"]]));
        assert!(cause(&undecided, &[0, 1], &[&["Lblf"], &["Lblf"]]));
        // A second leaf incomplete for another reason.
        assert!(!cause(&undecided, &[0, 1], &[&["Lblf"], &[]]));
        // An application of a function the mutation does not edit.
        assert!(!cause(&undecided, &[0], &[&["Lblg"]]));
        // No incomplete path, or a leaf the census does not know.
        assert!(!cause(&undecided, &[], &[&["Lblf"]]));
        assert!(!cause(&undecided, &[2], &[&["Lblf"]]));
        // Not undecided.
        let distinguished =
            TestRun::Compared(vec![OracleOutcome::Distinguish, OracleOutcome::Unknown]);
        assert!(!cause(&distinguished, &[0], &[&["Lblf"]]));
        let agreed = TestRun::Compared(vec![OracleOutcome::Agree, OracleOutcome::Agree]);
        assert!(!cause(&agreed, &[0], &[&["Lblf"]]));
        assert!(!cause(
            &TestRun::Failed(ExecutionFailureKind::TimeLimit),
            &[0],
            &[&["Lblf"]]
        ));
        // Without a recorded census nothing is known of the leaves.
        assert!(!open_application_cause(
            &undecided,
            Some(&unknown(&[0])),
            None,
            &edited
        ));
    }

    /// A mutant the stop condition cannot read is `not-admitted` under the reason its
    /// mutant-scope failure is named by, `stop-condition-incompatible`, and the action says what
    /// to keep, not that the mutant does not compile; a run whose condition gave no answer is
    /// `unknown` with the cause `stop-condition`.
    #[test]
    fn a_stop_condition_names_its_reason_its_action_and_its_cause() {
        let reason = crate::results::kebab(&format!(
            "{:?}",
            kink_campaign::MutantScopeFailure::StopConditionIncompatible
        ));
        assert_eq!(reason, "stop-condition-incompatible");
        assert_eq!(
            kink_campaign::MutantScopeFailure::StopConditionIncompatible.status(),
            kink_campaign::MutantStatus::NotAdmitted
        );
        let given = action("not-admitted", Some(&reason)).unwrap();
        assert!(given.contains("stop condition's cells"), "{given}");
        assert_ne!(Some(given), action("not-admitted", None));
        let cause = failure_cause(ExecutionFailureKind::StopCondition, Budget::default());
        assert!(cause.starts_with("stop-condition: "), "{cause}");
    }

    #[test]
    fn infrastructure_failure_cause_surfaces_underlying_detail() {
        let budget = Budget::default();
        assert_eq!(
            failure_cause_with_detail(
                ExecutionFailureKind::Infrastructure,
                budget,
                Some("backend error: stack segment refused"),
            ),
            "the backend failed during the mutant's run: backend error: stack segment refused"
        );
        assert_eq!(
            failure_cause_with_detail(ExecutionFailureKind::Infrastructure, budget, None),
            "the backend failed during the mutant's run"
        );
        assert_eq!(
            failure_cause_with_detail(ExecutionFailureKind::Infrastructure, budget, Some("   ")),
            "the backend failed during the mutant's run"
        );
        // Non-infrastructure failures ignore any detail string.
        assert_eq!(
            failure_cause_with_detail(ExecutionFailureKind::TimeLimit, budget, Some("ignored")),
            failure_cause(ExecutionFailureKind::TimeLimit, budget)
        );
        assert_eq!(
            append_timeout_phase(
                "the mutant's run did not end within time_ms = 200".into(),
                Some("z3"),
            ),
            "the mutant's run did not end within time_ms = 200 (during z3)"
        );
        assert_eq!(
            append_timeout_phase(
                "the mutant's run did not end within time_ms = 200; when the bound fired 1 leaf"
                    .into(),
                Some("matching"),
            ),
            "the mutant's run did not end within time_ms = 200; when the bound fired 1 leaf (during matching)"
        );
        assert_eq!(
            append_timeout_phase(
                "the mutant's run did not end within time_ms = 200".into(),
                None,
            ),
            "the mutant's run did not end within time_ms = 200"
        );
    }
}
