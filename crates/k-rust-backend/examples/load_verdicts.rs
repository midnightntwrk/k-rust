//! Report the verdicts of a compiled definition's load-time critical-pair check as JSON, so two
//! builds of the backend can be compared on the same texts without reading any KORE text.
//!
//! ```text
//! load_verdicts [--all] LABEL DEFINITION.kore MAIN-MODULE [LABEL DEFINITION.kore MAIN-MODULE ...]
//! ```
//!
//! A MAIN-MODULE of `-` names the definition's last module. Each definition is loaded with
//! [`BackendDefinition::internalize`]; the verdict reported is the load's own
//! ([`BackendDefinition::value_claims`], scope `Gate`), and with `--all` also the full check
//! ([`BackendDefinition::value_claims_in_scope`] at `CheckScope::All`). One JSON object per
//! definition is printed on its own line: the counts, the tainted symbols, the precondition rows,
//! every non-joined pair (equations by unique id, position, reason, withdrawn symbols, whether it
//! withdraws a claim and whether the backend reports it), the witness equations, and the readings
//! the loaded theory rests on ([`BackendDefinition::load_readings`]). A load that fails prints an
//! object with its error.
//!
//! `cargo run -p k-rust-backend --example load_verdicts -- ...`

use std::process::ExitCode;
use std::time::Instant;

use k_rust_backend::confluence::{CheckScope, UnjoinedReason, ValueClaims};
use k_rust_backend::definition::BackendDefinition;
use k_rust_kore::kore::parser::parse_definition;
use serde_json::{Value, json};

/// The variant of `reason`, without its payload.
fn reason_kind(reason: &UnjoinedReason) -> String {
    match reason {
        UnjoinedReason::DifferentResults => "DifferentResults".into(),
        UnjoinedReason::JoinBudget => "JoinBudget".into(),
        UnjoinedReason::JoinRefused => "JoinRefused".into(),
        UnjoinedReason::ConditionOpen => "ConditionOpen".into(),
        UnjoinedReason::EnsuresDiffer => "EnsuresDiffer".into(),
        UnjoinedReason::Unresolved(shape) => format!("Unresolved({shape:?})"),
        UnjoinedReason::UnboundResultVariables => "UnboundResultVariables".into(),
        UnjoinedReason::ComputedBelowRoot(_) => "ComputedBelowRoot".into(),
        UnjoinedReason::UnsupportedRightHandSide => "UnsupportedRightHandSide".into(),
        UnjoinedReason::UninhabitedSort { reason, .. } => {
            format!("UninhabitedSort({})", reason_kind(reason))
        }
        UnjoinedReason::UnmodelledHook(_) => "UnmodelledHook".into(),
        UnjoinedReason::OpenLiteral(_) => "OpenLiteral".into(),
        UnjoinedReason::AxiomReading(parameter) => format!("AxiomReading({parameter})"),
    }
}

/// The written places of `rule`: each origin's source and location attributes.
fn origins(rule: &k_rust_backend::rule::RewriteRule) -> Vec<Value> {
    rule.attributes
        .origins
        .iter()
        .map(|origin| json!({ "source": origin.source, "location": origin.location }))
        .collect()
}

fn verdict(claims: &ValueClaims) -> Value {
    let counts = claims.counts().without_memo_work();
    let pairs = claims
        .unjoined()
        .iter()
        .map(|pair| {
            json!({
                "first": pair.first.attributes.unique_id,
                "first_label": pair.first.attributes.label,
                "second": pair.second.attributes.unique_id,
                "second_label": pair.second.attributes.label,
                "first_origins": origins(&pair.first),
                "second_origins": origins(&pair.second),
                "position": pair.position,
                "reason_kind": reason_kind(&pair.reason),
                "reason": pair.reason.to_string(),
                "withdrawn": pair.withdrawn.iter().map(|name| name.to_string()).collect::<Vec<_>>(),
                "relevant": pair.relevant(),
                "reported": pair.reported(),
                "in_argument": pair.in_argument(),
                "hook": pair.hook.as_ref().map(|name| name.to_string()),
            })
        })
        .collect::<Vec<_>>();
    let violations = claims
        .violations()
        .iter()
        .map(|violation| {
            json!({
                "rule": violation.rule.as_ref().map(|rule| rule.attributes.unique_id.clone()),
                "kind": violation.kind.to_string(),
                "withdraws": violation.kind.withdraws(),
            })
        })
        .collect::<Vec<_>>();
    json!({
        "counts": {
            "equations": counts.equations,
            "pairs": counts.pairs,
            "overlaps": counts.overlaps,
            "uninhabited": counts.uninhabited,
            "refuted": counts.refuted,
            "joined": counts.joined,
            "unjoined": counts.unjoined,
            "several_matches": counts.several_matches,
            "skipped": counts.skipped,
            "condition_budget_stops": counts.condition_budget_stops,
            "condition_stack_stops": counts.condition_stack_stops,
            "hook_refuted": counts.hook.refuted,
            "hook_joined": counts.hook.joined,
            "hook_not_joined": counts.hook.not_joined,
            "witnesses": counts.witnesses,
            "witness_pass": format!("{:?}", counts.witness_pass),
        },
        "tainted_symbols": claims
            .tainted_symbols()
            .iter()
            .map(|name| name.to_string())
            .collect::<Vec<_>>(),
        "violations": violations,
        "unjoined": pairs,
        "witnesses": claims
            .witnesses()
            .iter()
            .map(|rule| rule.attributes.unique_id.clone())
            .collect::<Vec<_>>(),
    })
}

fn report(label: &str, path: &str, main_module: &str, all: bool) -> Result<Value, String> {
    let text = std::fs::read_to_string(path).map_err(|error| format!("{path}: {error}"))?;
    let syntax = parse_definition(&text).map_err(|error| format!("parse: {error}"))?;
    let main_module = match main_module {
        "-" => syntax
            .modules
            .last()
            .map(|module| module.name.clone())
            .ok_or("no module")?,
        name => name.to_owned(),
    };
    let start = Instant::now();
    let definition = BackendDefinition::internalize(&syntax, &main_module)
        .map_err(|error| format!("load {main_module}: {error}"))?;
    let load_seconds = start.elapsed().as_secs_f64();
    let readings = definition
        .load_readings()
        .iter()
        .map(|reading| format!("{}#{}", reading.parameter, reading.reading))
        .collect::<Vec<_>>();
    let mut result = json!({
        "label": label,
        "module": main_module,
        "load_seconds": load_seconds,
        "load_readings": readings,
        "gate": verdict(definition.value_claims()),
    });
    if all {
        let start = Instant::now();
        let full = definition.value_claims_in_scope(CheckScope::All);
        result["all_seconds"] = json!(start.elapsed().as_secs_f64());
        result["all"] = verdict(&full);
    }
    Ok(result)
}

fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1).collect::<Vec<_>>();
    let all = arguments.first().is_some_and(|first| first == "--all");
    if all {
        arguments.remove(0);
    }
    if arguments.is_empty() || arguments.len() % 3 != 0 {
        eprintln!(
            "usage: load_verdicts [--all] LABEL DEFINITION.kore MAIN-MODULE [LABEL DEFINITION.kore MAIN-MODULE ...]"
        );
        return ExitCode::from(2);
    }
    let mut failed = false;
    for triple in arguments.chunks(3) {
        let line = match report(&triple[0], &triple[1], &triple[2], all) {
            Ok(value) => value,
            Err(error) => {
                failed = true;
                json!({ "label": triple[0], "error": error })
            }
        };
        println!("{line}");
    }
    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
