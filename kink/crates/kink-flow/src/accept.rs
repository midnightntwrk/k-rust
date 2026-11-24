//! `kink-flow accept FLOW.toml --projection NAME [--only CASE]... [--cache DIR] [--output
//! json|text]`: write the value each case's implementation states under a snapshot projection as
//! the case's snapshot, the value a user accepts (projections PJ-20). It is the only command that
//! writes a snapshot ([`crate::snapshot`]).
//!
//! # What is written
//!
//! The projection's producer is the one implementation whose views name it (decoding refuses a
//! second). `accept` runs `compare` of that implementation on the selected cases (every case of
//! the flow, or those `--only` names) and takes the value each snapshot view of the projection
//! judged ([`crate::compare::observed_snapshots`]): the run is compare's own, its requests, its
//! answer cache and its result cache, so the value written is the value a `compare` of the same
//! flow, cache and build judges, and a `compare` after `accept` finds it `equal`. Each value is
//! rendered as [`SnapshotValue::render`] renders it, into `snapshots/<projection>/<case id>.json`
//! beside the flow ([`snapshot::path`]); a file that already holds the value (as a JSON value: a
//! re-ordered or re-spaced file holds it) is left as it is, so `accept` changes exactly the files
//! a `compare` judges `pending`, `different` or `snapshot-unreadable`. Each file is written to a
//! temporary file beside it and renamed over it.
//!
//! Under a `metric` projection the value is the metric's baseline, `{metric, value}`
//! ([`crate::metric::baseline`]), the count the case's answer states; a case whose answer states
//! none is `not-accepted` (`metric-unstated`). A host-dependent metric has no baseline: `accept`
//! refuses its projection (`host-dependent`).
//!
//! Under a definition-sourced metric (`source = "definition"`) the value is a count of the
//! definition's run on the case, which no implementation states, so it has no producer
//! ([`definition`]): `accept` admits the specification, brings the result cache up to date for
//! the selected cases (as `compare` does before it asks an implementation), and writes each case's
//! count read from its result record ([`crate::metric::definition_value`]), the value `check`
//! reads from the same record, so a `check` after `accept` finds the case `stayed`. A case whose
//! record decides no count (several paths, no end, an open channel) is `not-accepted`
//! (`value-undecided`), and the document's `implementation` is null.
//!
//! # Cases rejected before they run
//!
//! A case whose entry states that the definition rejects it before it runs, and that admission
//! rejects there (`expect = { rejected = .. }`, met), has no run: no count of the definition's run
//! and no end, so there is no value to accept and none a later command reads. It is `skipped`,
//! reason `rejected-before-run`, and its file is left as it is: under a definition metric, where
//! `check` gives it `not-compared` with that reason and status 0, and under an implementation's
//! projection wherever compare gives its view that reason (an implementation given `start` is not
//! asked about it), status 0 there too. A skipped case decides no exit status. A case whose
//! statement is unmet (admission admits it) is not skipped: by its statement it does not run
//! either, so it is `not-accepted`, as `check` gives it no answer.
//!
//! # Cases without a value
//!
//! A case whose run gives no value is `not-accepted`, with the verdict, reason and detail
//! compare gives its snapshot view, and its file is left as it is (absent, or the value accepted
//! before): an answer `could-not-apply` states nothing of the program (README D6), so it is no
//! value to accept and no reason to drop the one accepted; a failure other than a crash under an
//! `accepts` projection (`spawn`, `malformed`, `timeout`, `unavailable`, `exhausted`: a run
//! that spent the implementation's own budget has no answer within it; a crash under an `end`
//! projection,
//! which states no end) states none either; and a case compare does not ask (its baseline has no
//! end, its inputs cannot be read) has no observed value. A case outside the projection's
//! `domain` has no snapshot: it is listed only where `--only` names it.
//!
//! # Stale files
//!
//! A file under `snapshots/<projection>/` that is the snapshot of no case of the flow in the
//! projection's domain (the case was removed, renamed or left the domain) is listed as `stale`
//! and never removed: no command reads it, so it decides no verdict, and whether its case is gone
//! or will return is the user's decision, as is deleting the value they accepted.
//!
//! # What else is written
//!
//! Nothing under the flow but the projection's snapshots, and the cache compare's run writes
//! (result records, answers of an implementation that declares `identity`, definition traces):
//! each entry is a function of its key, the entry `compare` writes for the same run, so no later
//! verdict changes; a later `compare` reads the answer `accept` accepted. An implementation's
//! committed answer records (`answers`, [`crate::answer_records`]) are read as `compare` reads
//! them, and none is written: they are beside the flow. No lock is read or written.
//!
//! # Exit status
//!
//! 2 for a refused command (an unknown projection, one whose relation is not a snapshot or that
//! no view names, a host-dependent metric's, a `--only` case the flow does not hold, a refused manifest, specification or
//! comparison, an implementation a K flow cannot compare in K text), a snapshot that
//! cannot be written, or a result
//! record that cannot (compare's `cache_error`); else 3 where a selected case is `not-accepted`;
//! else 0 (a `skipped` case included).

use crate::cli::{EXIT_UNANSWERED, EXIT_UNASKED, EXIT_YES, exit_join};
use crate::compare::{CompareOptions, SnapshotObserved, Vocabulary};
use crate::manifest::{FlowManifest, ImplementationSection, Membership, ProjectionSection};
use crate::results::ResultClass;
use crate::snapshot::{self, Reference, SnapshotValue};
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

/// The schema of the accept document.
pub const ACCEPT_SCHEMA: &str = "kink-flow-accept";

/// The accept document's version: its keys and their meanings. 2 (KCore feedback kc1, D1): a
/// case rejected before it runs is `skipped`, reason `rejected-before-run`, and decides no exit
/// status, where version 1 made it `not-accepted` (exit 3); `summary` adds `skipped`, and the
/// text's last line names no implementation, `accept P: ...`, for a definition metric (D2), where
/// version 1 printed `accept P (): ...`.
/// 3 (KC-A) since a K flow's comparison runs where every compared implementation is compared by
/// acceptance alone (`crate::own_vocabulary`, `compare` version 16), so a snapshot view of an
/// `accepts` projection on a K flow is accepted where version 2 refused the command
/// (`unsupported-front-end`); a flow a front end binds gives version 2's document but for its
/// version.
/// 4 (kc2, R11) since an implementation of `kink-implementation/4` may answer `unavailable`
/// (`compare` version 17): a case whose answer it is is `not-accepted` with the reason
/// `unavailable` and the implementation's reason as its detail, as a case whose command cannot
/// be started is with the reason `spawn`, and its file is left as it is; a flow without an
/// implementation of the fourth protocol gives version 3's document but for its version.
/// 5 (kc3, KC3-A) since an implementation of `kink-implementation/5` may answer `exhausted`
/// (`compare` version 18): a case whose answer it is is `not-accepted` with the reason
/// `exhausted` and the implementation's reason as its detail, as a case whose answer is
/// `unavailable` is, and its file is left as it is; a flow without an implementation of the fifth
/// protocol gives version 4's document but for its version.
/// 6 (R23) since a K pattern that writes a variable spelled as a token of a sort where it stands
/// does not lower (`crate::pattern`, "Tokens and variables"), as in `compare` version 21: on a K
/// flow a case whose answer's cell or reason text writes one is `not-accepted` (`malformed`) with
/// a detail naming each such variable, its token and its cast; a case whose `[expect] ends`
/// writes one is refused at admission; and a domain pattern that writes one leaves the
/// membership it decides undecided (`domain-undecided`). A corpus and answers with no such
/// variable write version 5's document but for its version.
/// 7 (KN-1) since rule H of the declaration census passes `STRING.token2string` at `(T) -> String`
/// and `STRING.string2token` at `(String) -> T`, `T` a `[token]` sort of the definition with no
/// sort hook (kink-native `census::natural_token_hook`, census v3): a specification that declares
/// one is admitted where version 6 refused it at stage `declaration-census` (`vi-t13`), and the
/// detail of a refusal of either hook at another sort names that signature beside the reference's.
/// Also in 7 (KN-1): an element of a K flow's `[expect] ends` may state cells by name and content,
/// `{ cells = { <cell> = "<content>" } }` (`crate::expect::ends::EndPattern`): a case stating one
/// is admitted where version 6 refused it (`inputs`/`expectation-value`), and an unmet
/// expectation's `kink-k-ends/1` difference prints the element as the table written. A corpus whose
/// expectations are all strings, over a definition that declares neither hook other than at the
/// reference's signatures, writes version 6's document but for its version.
pub const ACCEPT_VERSION: u64 = 7;

/// The outcome of a case rejected before it runs (module documentation, "Cases rejected before
/// they run").
const SKIPPED: &str = "skipped";

/// The row of `case`, rejected before it runs: `skipped`, its file left as it is.
fn skipped_row(case: &str, verdict: Value, detail: Value) -> Value {
    json!({
        "case": case,
        "snapshot": null,
        "outcome": SKIPPED,
        "verdict": verdict,
        "reason": crate::check::REJECTED_BEFORE_RUN_REASON,
        "detail": detail,
    })
}

/// The status a case row's outcome adds: 3 where it is not accepted, 2 where its file cannot be
/// written, else 0.
fn outcome_status(case: &Value) -> u8 {
    match case["outcome"].as_str() {
        Some("not-accepted") => EXIT_UNANSWERED,
        Some("unwritten") => EXIT_UNASKED,
        _ => EXIT_YES,
    }
}

/// `kink-flow accept`'s options.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct AcceptOptions {
    /// `--projection NAME`: the snapshot projection whose values are accepted.
    pub projection: String,
    /// `--only CASE`: accept only these cases; empty: every case of the flow.
    pub only: Vec<String>,
    /// `--cache DIR`: compare's cache (default: `.kink-flow` beside FLOW.toml).
    pub cache: Option<PathBuf>,
}

/// The document of a command refused before anything was written, at `stage`.
fn refused(options: &AcceptOptions, stage: &str, reason: &str, detail: &str) -> Value {
    json!({
        "schema": ACCEPT_SCHEMA,
        "version": ACCEPT_VERSION,
        "k_rust_revision": crate::k_rust_revision(),
        "projection": options.projection,
        "implementation": null,
        "spec": null,
        "refusal": {"stage": stage, "reason": reason, "detail": detail},
        "cases": [],
        "changed": [],
        "stale": [],
        "summary": null,
    })
}

/// The names of `names`, as a refusal lists them.
fn listed<'a>(names: impl Iterator<Item = &'a str>) -> String {
    let names = names.map(|name| format!("`{name}`")).collect::<Vec<_>>();
    if names.is_empty() {
        "none".to_owned()
    } else {
        names.join(", ")
    }
}

/// The projection `options` names and its producer, the one implementation whose views name it;
/// the refused document where the projection is unknown or no snapshot, no view names it, or a
/// `--only` case is no case of the flow.
fn selection<'m>(
    manifest: &'m FlowManifest,
    options: &AcceptOptions,
) -> Result<(ProjectionSection, &'m ImplementationSection), Value> {
    let name = options.projection.as_str();
    let refuse = |reason: &str, detail: String| refused(options, "accept", reason, &detail);
    let Some(projection) = manifest.projection(name) else {
        return Err(refuse(
            "unknown-projection",
            format!(
                "--projection {name}: the manifest declares no projection of this name (it \
                 declares {})",
                listed(manifest.projections.iter().map(|p| p.name.as_str()))
            ),
        ));
    };
    if projection.is_host_dependent() {
        return Err(refuse(
            "host-dependent",
            format!(
                "--projection {name}: the projection measures a host-dependent metric, which is \
                 reported only: its value is a fact of the host, so no baseline of it is kept"
            ),
        ));
    }
    if !projection.is_snapshot() {
        return Err(refuse(
            "not-a-snapshot",
            format!(
                "--projection {name}: the projection's sides are compared with the definition's; \
                 only a projection with relation = \"snapshot\" has snapshots to accept"
            ),
        ));
    }
    let Some(producer) = manifest.implementations.iter().find(|implementation| {
        implementation
            .views
            .iter()
            .any(|view| view.projection.as_deref() == Some(name))
    }) else {
        return Err(refuse(
            "no-producer",
            format!(
                "--projection {name}: no [[implementation]] has a view naming the projection, so \
                 nothing states a value for it"
            ),
        ));
    };
    if let Some(case) = options
        .only
        .iter()
        .find(|case| !manifest.programs.iter().any(|program| &program.id == *case))
    {
        return Err(refuse(
            "unknown-case",
            format!("--only {case}: the flow has no case of this id"),
        ));
    }
    Ok((projection, producer))
}

/// `kink-flow accept`: the accept document and the exit status (module documentation).
#[must_use]
pub fn command(
    manifest: &FlowManifest,
    options: &AcceptOptions,
    vocabulary: Option<&dyn Vocabulary>,
) -> (Value, u8) {
    // A behavioral domain the command line's dispatch did not resolve is resolved here, with no
    // front end's pattern list (`crate::domain`): `stale` and compare's run read one membership.
    let resolved = match crate::domain::resolve(
        manifest,
        crate::domain::PatternSources::default(),
        options.cache.as_deref(),
    ) {
        Ok(resolved) => resolved,
        Err(error) => {
            return (
                crate::cli::Verb::Accept.manifest_refused(&error),
                EXIT_UNASKED,
            );
        }
    };
    let manifest = resolved.as_ref().unwrap_or(manifest);
    if let Some(projection) = manifest
        .projection(&options.projection)
        .filter(ProjectionSection::is_definition_metric)
    {
        return definition(manifest, options, &projection);
    }
    let (projection, producer) = match selection(manifest, options) {
        Ok(selected) => selected,
        Err(refused) => return (refused, EXIT_UNASKED),
    };
    let mut selected = manifest.clone();
    if !options.only.is_empty() {
        selected
            .programs
            .retain(|program| options.only.contains(&program.id));
    }
    let compare = CompareOptions {
        only: vec![producer.name.clone()],
        cache: options.cache.clone(),
        lock: None,
        locked: false,
    };
    let (compared, observed) = crate::compare::observed_snapshots(&selected, &compare, vocabulary);
    let mut document = json!({
        "schema": ACCEPT_SCHEMA,
        "version": ACCEPT_VERSION,
        "k_rust_revision": crate::k_rust_revision(),
        "projection": projection.name,
        "implementation": producer.name,
        "spec": compared["spec"],
        "refusal": null,
        "cases": [],
        "changed": [],
        "stale": [],
        "summary": null,
    });
    if compared["refusal"].is_object() {
        document["refusal"] = compared["refusal"].clone();
        return (document, EXIT_UNASKED);
    }
    if compared["spec"]["outcome"] != "admitted" {
        return (document, EXIT_UNASKED);
    }
    let mut status = EXIT_YES;
    if compared["cache_error"] == true {
        document["cache_error"] = json!(true);
        status = EXIT_UNASKED;
    }
    let views = producer
        .views
        .iter()
        .filter(|view| view.projection.as_deref() == Some(projection.name.as_str()))
        .map(|view| view.name.as_str())
        .collect::<Vec<_>>();
    let mut cases = Vec::new();
    for program in &selected.programs {
        let row = compared["rows"]
            .as_array()
            .into_iter()
            .flatten()
            .find(|row| row["program"] == program.id.as_str());
        let entry = row.and_then(|row| {
            row["views"]
                .as_array()
                .into_iter()
                .flatten()
                .find(|entry| views.iter().any(|view| entry["view"] == *view))
        });
        let outside =
            entry.is_some_and(|entry| entry["reason"] == crate::compare::OUTSIDE_DOMAIN_REASON);
        if outside && !options.only.contains(&program.id) {
            continue;
        }
        let value = observed
            .iter()
            .find(|observed| {
                observed.program == program.id && observed.projection == projection.name
            })
            .map(|SnapshotObserved { value, .. }| value);
        let case = match entry {
            Some(entry)
                if value.is_none()
                    && entry["reason"] == crate::check::REJECTED_BEFORE_RUN_REASON =>
            {
                skipped_row(
                    &program.id,
                    entry["verdict"].clone(),
                    entry["detail"].clone(),
                )
            }
            _ => case_row(manifest, &projection.name, &program.id, value, entry, row),
        };
        status = exit_join(status, outcome_status(&case));
        cases.push(case);
    }
    let stale = stale(manifest, &projection);
    document["summary"] = summary(&cases, stale.len());
    document["changed"] = cases
        .iter()
        .filter(|case| matches!(case["outcome"].as_str(), Some("created" | "replaced")))
        .map(|case| case["snapshot"].clone())
        .collect();
    document["cases"] = json!(cases);
    document["stale"] = json!(stale);
    (document, status)
}

/// `accept` of the definition-sourced metric `projection` (module documentation): each selected
/// case's count of the definition's run, read from its result record once the cache is up to
/// date, written as its baseline.
fn definition(
    manifest: &FlowManifest,
    options: &AcceptOptions,
    projection: &ProjectionSection,
) -> (Value, u8) {
    if let Some(case) = options
        .only
        .iter()
        .find(|case| !manifest.programs.iter().any(|program| &program.id == *case))
    {
        return (
            refused(
                options,
                "accept",
                "unknown-case",
                &format!("--only {case}: the flow has no case of this id"),
            ),
            EXIT_UNASKED,
        );
    }
    let (Some(metric), Some(count)) = (&projection.metric, projection.definition_count()) else {
        unreachable!("a definition metric has a metric and a count");
    };
    let mut selected = manifest.clone();
    if !options.only.is_empty() {
        selected
            .programs
            .retain(|program| options.only.contains(&program.id));
    }
    let mut document = json!({
        "schema": ACCEPT_SCHEMA,
        "version": ACCEPT_VERSION,
        "k_rust_revision": crate::k_rust_revision(),
        "projection": projection.name,
        "implementation": null,
        "spec": null,
        "refusal": null,
        "cases": [],
        "changed": [],
        "stale": [],
        "summary": null,
    });
    let spec_value = |record: &kink_corpus::admission::AdmissionRecord, digest: Option<String>| {
        let refusal = record.refusal.as_ref();
        json!({
            "outcome": if refusal.is_some() { "refused" } else { "admitted" },
            "stage": refusal.map(|r| &r.stage),
            "reason": refusal.map(|r| &r.reason),
            "detail": refusal.map(|r| &r.detail),
            "digest": digest,
        })
    };
    let (mut record, admitted) = crate::admit::admit_spec(&selected);
    let Some((spec, mut inputs)) = admitted else {
        document["spec"] = spec_value(&record, None);
        return (document, EXIT_UNASKED);
    };
    let mut inputs = inputs.session(&spec);
    let cache = crate::results::cache_directory(&selected, options.cache.as_deref());
    let runner = match crate::results::BaselineRunner::new(&spec, &selected) {
        Ok(runner) => runner,
        Err(error) => {
            record.refusal = Some(crate::results::runner_refusal(error));
            document["spec"] = spec_value(&record, None);
            return (document, EXIT_UNASKED);
        }
    };
    let update =
        crate::results::update_results(&spec, &selected, &mut inputs, &runner, &cache, false, None);
    document["spec"] = spec_value(&record, Some(update.spec_digest.to_string()));
    let mut status = EXIT_YES;
    if crate::compare::programs_failed(&update) {
        document["cache_error"] = json!(true);
        status = EXIT_UNASKED;
    }
    let mut cases = Vec::new();
    for (program, row) in selected.programs.iter().zip(&update.rows) {
        let membership = projection.membership(program);
        if matches!(membership, Membership::Outside) && !options.only.contains(&program.id) {
            continue;
        }
        let case = if let Membership::Undecided { detail, .. } = &membership {
            // A case the domain may hold: not accepted, and visible (`crate::domain`).
            json!({
                "case": program.id,
                "snapshot": null,
                "outcome": "not-accepted",
                "verdict": null,
                "reason": crate::compare::DOMAIN_UNDECIDED_REASON,
                "detail": format!(
                    "whether the projection's domain holds the case is not decided: {detail}"
                ),
            })
        } else if membership.is_held() && row.row["class"] == ResultClass::Rejected.as_str() {
            skipped_row(
                &program.id,
                Value::Null,
                json!(
                    "the case's entry states that the definition rejects it before it runs, so \
                     it has no run to count"
                ),
            )
        } else if membership.is_held() {
            let value = row
                .record
                .as_ref()
                .ok_or_else(|| match row.row["class"].as_str() {
                    Some(class) => format!(
                        "the baseline's run of the case is `{class}` and has no result record \
                         to read its count from"
                    ),
                    None => "the case is refused or rejected before it runs, so it has no \
                             baseline run"
                        .to_owned(),
                })
                .and_then(|record| crate::metric::definition_value(count, record))
                .map(|value| crate::metric::baseline(&metric.name, value));
            let mut case = case_row(
                manifest,
                &projection.name,
                &program.id,
                value.as_ref().ok(),
                None,
                None,
            );
            if let Err(why) = value {
                case["reason"] = json!(crate::check::VALUE_UNDECIDED_REASON);
                case["detail"] = json!(why);
            }
            case
        } else {
            // Named by `--only` outside the domain: no snapshot.
            json!({
                "case": program.id,
                "snapshot": null,
                "outcome": "not-accepted",
                "verdict": null,
                "reason": crate::compare::OUTSIDE_DOMAIN_REASON,
                "detail": "the case is outside the projection's domain, so it has no snapshot",
            })
        };
        status = exit_join(status, outcome_status(&case));
        cases.push(case);
    }
    let stale = stale(manifest, projection);
    document["summary"] = summary(&cases, stale.len());
    document["changed"] = cases
        .iter()
        .filter(|case| matches!(case["outcome"].as_str(), Some("created" | "replaced")))
        .map(|case| case["snapshot"].clone())
        .collect();
    document["cases"] = json!(cases);
    document["stale"] = json!(stale);
    (document, status)
}

/// The count of each outcome of `cases`, and of the `stale` files.
fn summary(cases: &[Value], stale: usize) -> Value {
    let count = |outcome: &str| {
        cases
            .iter()
            .filter(|case| case["outcome"] == outcome)
            .count()
    };
    json!({
        "created": count("created"),
        "replaced": count("replaced"),
        "unchanged": count("unchanged"),
        "not_accepted": count("not-accepted"),
        "skipped": count(SKIPPED),
        "unwritten": count("unwritten"),
        "stale": stale,
    })
}

/// The row of `case` under the projection `name`: its snapshot (relative to the flow's
/// directory), the verdict compare gave its view (`entry`; the implementation's failure where
/// the view has no row), and its outcome: `created`, `replaced` or `unchanged` where the run
/// states `value`, `unwritten` where its file cannot be written, `not-accepted` where there is no
/// value.
fn case_row(
    manifest: &FlowManifest,
    name: &str,
    case: &str,
    value: Option<&SnapshotValue>,
    entry: Option<&Value>,
    row: Option<&Value>,
) -> Value {
    let relative = snapshot::relative(name, case);
    let mut out = json!({
        "case": case,
        "snapshot": relative,
        "outcome": null,
        "verdict": entry.map_or(Value::Null, |entry| entry["verdict"].clone()),
        "reason": entry.map_or(Value::Null, |entry| entry["reason"].clone()),
        "detail": null,
    });
    let Some(value) = value else {
        out["outcome"] = json!("not-accepted");
        out["detail"] = match (entry, row) {
            (Some(entry), _) => entry["detail"].clone(),
            (None, Some(row)) if row["failure"].is_object() => {
                out["reason"] = row["failure"]["kind"].clone();
                row["failure"]["detail"].clone()
            }
            _ => json!("the implementation was not asked for the case"),
        };
        return out;
    };
    let path = snapshot::path(&manifest.directory, name, case);
    let outcome = match snapshot::read(&path) {
        Reference::Value(accepted) if &accepted == value => "unchanged",
        Reference::Missing => "created",
        Reference::Value(_) | Reference::Unreadable(_) => "replaced",
    };
    if outcome != "unchanged"
        && let Err(error) = write(&path, &value.render())
    {
        out["outcome"] = json!("unwritten");
        out["detail"] = json!(format!("{relative} cannot be written: {error}"));
        return out;
    }
    out["outcome"] = json!(outcome);
    out
}

/// Write `text` at `path`: to a temporary file beside it, renamed over it, so a reader sees the
/// old file or the new one; the parent directories are created.
fn write(path: &Path, text: &str) -> std::io::Result<()> {
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent)?;
    let mut temporary = path.as_os_str().to_owned();
    temporary.push(format!(".accept-{}", std::process::id()));
    let temporary = PathBuf::from(temporary);
    fs::write(&temporary, text)?;
    fs::rename(&temporary, path).inspect_err(|_| {
        let _ = fs::remove_file(&temporary);
    })
}

/// The files under `projection`'s directory (relative to the flow's, `/` separating components,
/// sorted) that are the snapshot of no case of `manifest` the projection's domain may hold: one
/// it holds, or one whose membership of its behavioral domain is undecided (`crate::domain`),
/// whose snapshot may be the case's.
fn stale(manifest: &FlowManifest, projection: &ProjectionSection) -> Vec<String> {
    let name = projection.name.as_str();
    let expected = manifest
        .programs
        .iter()
        .filter(|program| !matches!(projection.membership(program), Membership::Outside))
        .map(|program| snapshot::relative(name, &program.id))
        .collect::<BTreeSet<_>>();
    let mut found = BTreeSet::new();
    let mut pending = vec![snapshot::directory(name)];
    while let Some(relative) = pending.pop() {
        let directory = relative
            .split('/')
            .fold(manifest.directory.clone(), |path, part| path.join(part));
        let Ok(entries) = fs::read_dir(&directory) else {
            continue;
        };
        for entry in entries.flatten() {
            let Some(file) = entry.file_name().to_str().map(str::to_owned) else {
                continue;
            };
            let path = format!("{relative}/{file}");
            match entry.file_type() {
                Ok(kind) if kind.is_dir() => pending.push(path),
                Ok(_) if !expected.contains(&path) => {
                    found.insert(path);
                }
                _ => {}
            }
        }
    }
    found.into_iter().collect()
}

/// The `--output text` rendering of an accept document: one line per file written (`created`,
/// `replaced`), per case not accepted or skipped and per stale file, then the counts, after the
/// projection and its implementation in parentheses (none for a definition metric, which has
/// no implementation).
///
/// # Errors
///
/// The document is not an accept document.
pub fn text(document: &Value) -> Result<String, String> {
    if document["schema"] != ACCEPT_SCHEMA {
        return Err("the document is not an accept document".to_owned());
    }
    let mut text = String::new();
    let projection = document["projection"].as_str().unwrap_or_default();
    if let Some(refusal) = document["refusal"].as_object() {
        let field = |key: &str| refusal.get(key).and_then(Value::as_str).unwrap_or_default();
        let _ = writeln!(
            text,
            "accept {projection}: refused ({}/{}): {}",
            field("stage"),
            field("reason"),
            field("detail")
        );
        return Ok(text);
    }
    if document["spec"]["outcome"] != "admitted" {
        let _ = writeln!(
            text,
            "accept {projection}: the specification is refused: {}",
            document["spec"]["detail"].as_str().unwrap_or_default()
        );
        return Ok(text);
    }
    for case in document["cases"].as_array().into_iter().flatten() {
        let field = |key: &str| case[key].as_str().unwrap_or_default();
        match field("outcome") {
            outcome @ ("created" | "replaced") => {
                let _ = writeln!(text, "{outcome} {}", field("snapshot"));
            }
            "not-accepted" => {
                let why = [field("verdict"), field("reason")]
                    .into_iter()
                    .filter(|part| !part.is_empty())
                    .collect::<Vec<_>>()
                    .join(" ");
                let _ = writeln!(
                    text,
                    "not accepted {} ({why}): {}",
                    field("case"),
                    field("detail")
                );
            }
            "skipped" => {
                let _ = writeln!(
                    text,
                    "skipped {} ({}): {}",
                    field("case"),
                    field("reason"),
                    field("detail")
                );
            }
            "unwritten" => {
                let _ = writeln!(text, "unwritten {}", field("detail"));
            }
            _ => {}
        }
    }
    for path in document["stale"].as_array().into_iter().flatten() {
        let _ = writeln!(
            text,
            "stale {} (the snapshot of no case of the projection's domain; not removed)",
            path.as_str().unwrap_or_default()
        );
    }
    let summary = &document["summary"];
    let count = |key: &str| summary[key].as_u64().unwrap_or_default();
    let producer = document["implementation"]
        .as_str()
        .map(|implementation| format!(" ({implementation})"))
        .unwrap_or_default();
    let _ = writeln!(
        text,
        "accept {projection}{producer}: {} created, {} replaced, {} unchanged, {} not accepted, \
         {} skipped, {} stale",
        count("created"),
        count("replaced"),
        count("unchanged"),
        count("not_accepted"),
        count("skipped"),
        count("stale"),
    );
    Ok(text)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A snapshot is written through a temporary file beside it, its directories created, and
    /// the temporary file does not remain.
    #[test]
    fn a_snapshot_is_written_by_rename_into_new_directories() {
        let dir = std::env::temp_dir().join(format!("kink-flow-accept-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let path = dir.join("snapshots/p/a%20b/c.json");
        write(&path, "{}\n").unwrap();
        write(&path, "{\n  \"answer\": \"accepted\"\n}\n").unwrap();
        assert_eq!(
            fs::read_to_string(&path).unwrap(),
            "{\n  \"answer\": \"accepted\"\n}\n"
        );
        let names = fs::read_dir(path.parent().unwrap())
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(names, ["c.json"]);
        fs::remove_dir_all(&dir).unwrap();
    }

    /// The text lists each file changed, each case not accepted and each stale file, then the
    /// counts; a refused document is one line naming its stage and reason.
    #[test]
    fn the_text_lists_the_changed_files_and_the_counts() {
        let document = json!({
            "schema": ACCEPT_SCHEMA,
            "projection": "msg",
            "implementation": "diag",
            "spec": {"outcome": "admitted"},
            "refusal": null,
            "cases": [
                {"case": "a", "snapshot": "snapshots/msg/a.json", "outcome": "created"},
                {"case": "b", "snapshot": "snapshots/msg/b.json", "outcome": "unchanged"},
                {"case": "c", "snapshot": "snapshots/msg/c.json", "outcome": "replaced"},
                {"case": "d", "snapshot": "snapshots/msg/d.json", "outcome": "not-accepted",
                 "verdict": null, "reason": "timeout", "detail": "the clock cancelled it"},
                {"case": "e", "snapshot": null, "outcome": "skipped", "verdict": "not-compared",
                 "reason": "rejected-before-run", "detail": "not asked"},
            ],
            "stale": ["snapshots/msg/gone.json"],
            "summary": {"created": 1, "replaced": 1, "unchanged": 1, "not_accepted": 1,
                        "skipped": 1, "unwritten": 0, "stale": 1},
        });
        assert_eq!(
            text(&document).unwrap(),
            "created snapshots/msg/a.json\n\
             replaced snapshots/msg/c.json\n\
             not accepted d (timeout): the clock cancelled it\n\
             skipped e (rejected-before-run): not asked\n\
             stale snapshots/msg/gone.json (the snapshot of no case of the projection's domain; \
             not removed)\n\
             accept msg (diag): 1 created, 1 replaced, 1 unchanged, 1 not accepted, 1 skipped, 1 \
             stale\n"
        );
        // D2: a definition metric has no implementation, so the counts follow the projection.
        let definition = json!({
            "schema": ACCEPT_SCHEMA,
            "projection": "explored",
            "implementation": null,
            "spec": {"outcome": "admitted"},
            "refusal": null,
            "cases": [],
            "stale": [],
            "summary": {"created": 4, "replaced": 0, "unchanged": 0, "not_accepted": 0,
                        "skipped": 0, "unwritten": 0, "stale": 0},
        });
        assert_eq!(
            text(&definition).unwrap(),
            "accept explored: 4 created, 0 replaced, 0 unchanged, 0 not accepted, 0 skipped, 0 \
             stale\n"
        );
        let options = AcceptOptions {
            projection: "nope".to_owned(),
            ..AcceptOptions::default()
        };
        let refused = refused(
            &options,
            "accept",
            "unknown-projection",
            "no such projection",
        );
        assert_eq!(
            text(&refused).unwrap(),
            "accept nope: refused (accept/unknown-projection): no such projection\n"
        );
        assert!(text(&json!({"schema": "kink-flow-compare"})).is_err());
    }
}
