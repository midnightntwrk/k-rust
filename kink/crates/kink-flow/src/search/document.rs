//! The run document, its refusals and the report's path.

use super::*;

/// The rules the resolving mutations address.
pub fn targeted(
    resolutions: &[Result<ResolvedMutation, InvalidMutation>],
) -> BTreeSet<SentenceRef> {
    resolutions
        .iter()
        .flatten()
        .flat_map(|resolved| resolved.rules.iter().map(|rule| rule.at.clone()))
        .collect()
}

pub(super) fn document(
    record: &AdmissionRecord,
    digest: Option<Sha256Digest>,
    programs: &[Value],
    mutations: Vec<Value>,
    stopped: Option<Value>,
    accounting: Accounting<'_>,
) -> Value {
    let refusal = record.refusal.as_ref();
    let mut mutations = mutations;
    if let Some(hides) = accounting
        .stop
        .and_then(|manifest| crate::check::StopHides::of(manifest, accounting.coverage))
    {
        for row in &mut mutations {
            hides.annotate_survivor(row);
        }
    }
    // Each row's expectation, from its status: the same on every run of the same verdicts; and
    // each one the run did not check.
    let expectations = crate::report::check_expectations(
        &mut mutations,
        accounting.list,
        accounting.waivers,
        accounting.programs,
    );
    // Each pending row's account ([`crate::report::check_pending`]), from the expectation it has
    // without its marker.
    let pending = crate::report::check_pending(&mut mutations, accounting.pending);
    let survivors = survivors(&mutations);
    // The kill matrix of a full run, from its rows (`report::matrix`); null under first-kill, whose
    // rows hold only the cells up to the first kill, and when the specification is refused.
    let matrix = if refusal.is_none() && accounting.schedule == schedule_name(ScheduleMode::Full) {
        matrix(programs, &mutations)
    } else {
        Value::Null
    };
    let counts = STATUSES
        .iter()
        .map(|status| {
            (
                (*status).to_owned(),
                json!(mutations.iter().filter(|m| m["status"] == *status).count()),
            )
        })
        .collect::<Map<_, _>>();
    let mut document = crate::with_z3_build(json!({
        "schema": RUN_SCHEMA,
        "k_rust_revision": crate::k_rust_revision(),
        "profile": SolverProfile::BUILD.name(),
        "result_schema_version": RESULT_SCHEMA_VERSION,
        "kink_build": run_document_build(),
        "kink": kink_campaign::kink_identity(),
        "spec": {
            "outcome": if refusal.is_some() { "refused" } else { "admitted" },
            "stage": refusal.map(|r| &r.stage),
            "reason": refusal.map(|r| &r.reason),
            "detail": refusal.map(|r| &r.detail),
            "digest": digest.map(|d| d.to_string()),
            "execution_digest": accounting.execution,
            "files": record
                .files
                .iter()
                .map(|f| json!({"name": f.name, "sha256": f.sha256.to_string()}))
                .collect::<Vec<_>>(),
            "exclusion": accounting.exclusion,
        },
        "programs": programs,
        "unusable_programs": unusable_programs(programs),
        "mutations": mutations,
        "counts": counts,
        "survivors": survivors,
        "expectations": expectations,
        "result": accounting.result,
        "stopped": stopped,
        "outcome_cache": accounting.outcome_cache,
        "mismatches": accounting.mismatches,
        "baseline_runs": accounting.baseline_runs,
        "schedule": accounting.schedule,
        "matrix": matrix,
        "untargeted_rules": accounting.untargeted_rules,
        "data": accounting.data,
        "lock": accounting.lock,
    }));
    // Absent where no `pending` marker names a row, so such a document is the one it was before
    // markers.
    if let Some(pending) = pending {
        document["pending"] = pending;
    }
    // Absent without a stop, so a document without one is the document it was before stops.
    if let Some(stop) = accounting.stop.and_then(FlowManifest::stop_value) {
        document["stop"] = stop;
    }
    if let Some(observe) = accounting.observe {
        document["observe"] = observe;
    }
    // Absent without `[observe]` (Foldiboy round 4, R4-2).
    if let Some(cycle_cells) = accounting.cycle_cells {
        document["cycle_cells"] = cycle_cells;
    }
    if let Some(projections) = accounting.projections {
        document["projections"] = projections;
    }
    if let Some(counts) = crate::report::projection_counts(
        document["mutations"]
            .as_array()
            .map_or(&[][..], Vec::as_slice),
    ) {
        document["projection_counts"] = counts;
    }
    // Absent where no row is a grammar mutation the search judged, so such a document is the one
    // it was before grammar mutations were judged.
    if let Some(targets) = crate::report::grammar_targets(
        document["mutations"]
            .as_array()
            .map_or(&[][..], Vec::as_slice),
    ) {
        document["grammar_targets"] = targets;
    }
    // Absent where no kill's premise is contradicted later, so such a document is the one it
    // was before (R3-3).
    if let Some(contradicted) = crate::report::kills_contradicted_later(
        document["mutations"]
            .as_array()
            .map_or(&[][..], Vec::as_slice),
    ) {
        document["kills_contradicted_later"] = contradicted;
    }
    document
}

/// The run document's `kink_build`: the build that wrote it (kink-campaign `identity::kink_build`,
/// packet CACHE-ID-fix-1), or null when the executable cannot be read, which `kink-flow report`
/// never accepts.
fn run_document_build() -> Value {
    kink_campaign::kink_build().map_or(Value::Null, |build| json!(build.to_string()))
}

/// The run document of a mutation list that does not decode, for a run under `schedule`: it names
/// the schedule, and its `matrix` is null, since no specification was admitted for it.
pub fn mutation_list_refused(detail: &str, schedule: ScheduleMode) -> Value {
    crate::with_z3_build(json!({
        "schema": RUN_SCHEMA,
        "schedule": schedule_name(schedule),
        "matrix": null,
        "k_rust_revision": crate::k_rust_revision(),
        "profile": SolverProfile::BUILD.name(),
        "kink_build": run_document_build(),
        "kink": kink_campaign::kink_identity(),
        "mutation_list": {"outcome": "refused", "detail": detail},
    }))
}

/// The run document of a run whose lock at `path` does not decode (README, "The corpus record"):
/// it names the schedule and the refused lock (`lock: {path, outcome: "refused", detail}`), and has
/// no specification and no mutation row, since the lock is read before admission.
pub fn lock_refused(path: &Path, detail: &str, schedule: ScheduleMode) -> Value {
    crate::with_z3_build(json!({
        "schema": RUN_SCHEMA,
        "schedule": schedule_name(schedule),
        "matrix": null,
        "k_rust_revision": crate::k_rust_revision(),
        "profile": SolverProfile::BUILD.name(),
        "kink_build": run_document_build(),
        "kink": kink_campaign::kink_identity(),
        "lock": crate::lock::refused_value(path, detail),
    }))
}

/// The path of the run document of the cache `cache` (or the manifest's default cache).
pub fn report_path(manifest: &FlowManifest, cache: Option<&Path>) -> PathBuf {
    cache_directory(manifest, cache).join(REPORT_FILE)
}
