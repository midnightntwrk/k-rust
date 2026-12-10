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
    // A report only, absent where no specification was admitted ([`crate::whole_text`]).
    if let Some(whole_text) = accounting.whole_text {
        whole_text.annotate(&mut document);
    }
    if let Some(counts) = crate::report::projection_counts(
        document["mutations"]
            .as_array()
            .map_or(&[][..], Vec::as_slice),
    ) {
        document["projection_counts"] = counts;
    }
    // Absent where no waived program's difference is a candidate fix (`search::waived`), so such
    // a document is the one it was before waived programs could kill.
    if let Some(fixes) = crate::report::waiver_fixes(
        document["mutations"]
            .as_array()
            .map_or(&[][..], Vec::as_slice),
    ) {
        document["waiver_fixes"] = fixes;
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
    // Absent where the flow declares no `[owed]` (a8's ruling Q30), so such a document is the
    // one it was before: the list, the programs that owe a value, and every row whose kill rests
    // on a mutant's ticket on one of them, counted apart from the kills by value.
    if let Some(mut owed) = accounting.owed {
        owed["kills"] = crate::report::owed_kills(
            document["mutations"]
                .as_array()
                .map_or(&[][..], Vec::as_slice),
        );
        document["owed"] = owed;
    }
    // Absent where the flow declares no `[ruled]`, so such a document is the one it was before:
    // the list, the programs judged by their ruling in this run, and each (mutation, program)
    // whose difference met the ruling (`ruled_beside`), which killed nothing.
    if let Some(mut ruled) = accounting.ruled {
        ruled["beside"] = crate::report::row_pairs(
            document["mutations"]
                .as_array()
                .map_or(&[][..], Vec::as_slice),
            "ruled_beside",
        );
        document["ruled"] = ruled;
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

/// The members of a run document that only a judged mutation list gives. A baselines-only
/// document ([`RunMode::BaselinesOnly`]) has each of them null, never empty or zero, so that no
/// reader takes it for a list that was judged and had no row, no survivor and no untargeted rule.
const LIST_MEMBERS: [&str; 8] = [
    "mutations",
    "counts",
    "survivors",
    "expectations",
    "untargeted_rules",
    "outcome_cache",
    "matrix",
    "schedule",
];

/// Restate `document` as a baselines-only run's ([`RunMode::BaselinesOnly`]): `scope`
/// [`BASELINES_ONLY`], each member only a judged list gives null ([`LIST_MEMBERS`]), and
/// `not_checked`, what a run of a list checks and this run did not: the list itself
/// (`mutations`), each `[[waiver]] check = "mutation"` of `manifest` (`mutation_waivers`: its
/// ids, which no list was read to check them against, so none is reported as accepting or
/// lapsing anything), and, where the run was given a lock (`lock`), the lock's mutation rows
/// (`lock_mutation_rows`), which are neither compared nor written. The program rows, their
/// expectation verdicts (waivers of expectations included) and every member of the admission
/// stay as the run gave them.
pub fn baselines_only_document(document: &mut Value, manifest: &FlowManifest, lock: bool) {
    let Some(object) = document.as_object_mut() else {
        return;
    };
    object.insert("scope".to_owned(), json!(BASELINES_ONLY));
    for member in LIST_MEMBERS {
        if let Some(value) = object.get_mut(member) {
            *value = Value::Null;
        }
    }
    let waivers = manifest
        .mutation_waivers
        .iter()
        .map(|waiver| json!(waiver.mutation))
        .collect::<Vec<_>>();
    let mut not_checked = json!({
        "mutations": "no mutation list is read: no mutation is resolved, compiled, run or judged",
        "mutation_waivers": {
            "waivers": waivers,
            "detail": "a mutation waiver is checked against the mutation list it accepts a \
                       survivor of, and no list is read",
        },
    });
    if lock {
        not_checked["lock_mutation_rows"] = json!(
            "the lock's mutation rows are neither compared nor written: only its expectation \
             rows are compared, under --locked"
        );
    }
    object.insert("not_checked".to_owned(), not_checked);
}

/// Restate `document` as a run of `--only` that resolved only the mutations it selects (`run
/// --only` outside `--verify`): `untargeted_rules` null, never empty, and `not_checked` naming
/// it. Which rules no mutation of the list targets is a fact of every mutation's resolution,
/// refused ones included, and the run resolved only its selection, so it is not known; reading
/// the unresolved mutations as targeting nothing would list rules that some of them target. Each
/// row is its own mutation's, which the run resolved, so every other member stays as built.
pub(super) fn only_document(document: &mut Value) {
    let Some(object) = document.as_object_mut() else {
        return;
    };
    object.insert("untargeted_rules".to_owned(), Value::Null);
    object.insert(
        "not_checked".to_owned(),
        json!({
            "untargeted_rules": "--only resolves only the mutations it selects, so the rules the \
                                 list's other mutations (and its refused ones) target are not \
                                 known: a run without --only lists the rules no mutation targets",
        }),
    );
}

/// Why `options` cannot go with [`RunMode::BaselinesOnly`], or `None`: each refused option
/// chooses or judges mutations, and a baselines-only run judges none. A selection of programs
/// (`--program`, `--programs-from`) is not refused: the run is then the baseline phase of the
/// selected programs alone ([`super::session::program_selection`]).
#[must_use]
pub fn baselines_only_conflict(options: &RunOptions) -> Option<&'static str> {
    if !options.only.is_empty() {
        return Some("--only selects mutations of a list, and --baselines-only judges none");
    }
    if options.schedule == ScheduleMode::Full {
        return Some(
            "--full runs every program on every mutation, and --baselines-only judges none",
        );
    }
    if !options.try_killers.is_empty() {
        return Some("--try names a killer hint for a mutation, and --baselines-only judges none");
    }
    None
}

/// The run document of a baselines-only run refused for `detail` ([`baselines_only_conflict`])
/// before anything ran.
pub(super) fn baselines_only_refused(detail: &str) -> Value {
    let mut document = mutation_list_refused(detail, ScheduleMode::FirstKill);
    if let Some(object) = document.as_object_mut() {
        object.remove("mutation_list");
    }
    document["options"] = json!({"outcome": "refused", "detail": detail});
    document
}

/// The line `run --baselines-only` prints on stderr, whatever the output ([`RunMode::
/// BaselinesOnly`]): that the document is the baseline phase alone, how many programs state an
/// expectation and the verdicts they got, and what was not checked; none for any other document.
#[must_use]
pub fn baselines_only_lines(document: &Value) -> Vec<String> {
    if document["scope"] != BASELINES_ONLY || document["spec"]["outcome"] != "admitted" {
        return Vec::new();
    }
    let programs = document["programs"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    let mut verdicts = BTreeMap::<&str, usize>::new();
    for program in programs {
        if let Some(verdict) = program["expectation"]["verdict"].as_str() {
            *verdicts.entry(verdict).or_default() += 1;
        }
    }
    let stated = verdicts.values().sum::<usize>();
    let verdicts = if verdicts.is_empty() {
        String::new()
    } else {
        format!(
            " ({})",
            verdicts
                .iter()
                .map(|(verdict, count)| format!("{count} {verdict}"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    let waivers = document["not_checked"]["mutation_waivers"]["waivers"]
        .as_array()
        .map_or(0, Vec::len);
    let lock = if document["not_checked"]["lock_mutation_rows"].is_null() {
        ""
    } else {
        ", nor the lock's mutation rows"
    };
    vec![format!(
        "baselines only: {} judged, {stated} against a stated expectation{verdicts}; no mutation \
         list was judged, so no mutation verdict is given and no mutation waiver ({waivers} in \
         the flow) is checked{lock}",
        plural(programs.len(), "baseline"),
    )]
}
