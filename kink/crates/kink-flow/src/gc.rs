//! `.kink-flow/` cache garbage collection (`kink-flow gc` and `krs kink gc`).
//!
//! Computes the union of active specification, execution, outcome, and mutant-ends keys across one
//! or more `FLOW.toml` manifests without running live baselines or mutating cache stores, then
//! removes superseded entries across all 12 `.kink-flow/` stores while preserving `report.json`,
//! spec-independent `implementation-answers/` (unless `--all` or `--older-than` is given), and
//! in-flight `.tmp*` files younger than one hour.

use crate::{
    admit::{AdmissionCache, AdmittedSpec, admit_spec_cached},
    cli::{EXIT_UNASKED, EXIT_YES},
    digest::{ExecutionDigest, ends_execution_digest, execution_digest, spec_digest},
    manifest::FlowManifest,
    memo::MemoUse,
    results::{BaselineRunner, cache_directory, owes, rules, stored_rows_available},
    search::{ends_store, tier1_store},
};
use kink_corpus::admission::AdmissionRecord;
use serde_json::{Map, Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
    time::{Duration, SystemTime},
};

/// The `schema` field of a `kink-flow gc` document.
pub const GC_SCHEMA: &str = "kink-flow-gc";
/// The `version` field of a `kink-flow gc` document.
pub const GC_VERSION: u64 = 1;

/// Minimum age before a `.tmp*` atomic-write staging file may be considered abandoned.
const IN_FLIGHT_TEMP_GRACE: Duration = Duration::from_secs(60 * 60);
/// Seconds in one day, for `--older-than DAYS`.
const SECONDS_PER_DAY: u64 = 24 * 60 * 60;

/// Options of `kink-flow gc`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct GcOptions {
    /// Cache directory to clean (default: `.kink-flow` beside the first `FLOW.toml`).
    pub cache: Option<PathBuf>,
    /// Compute and report what would be removed without deleting anything.
    pub dry_run: bool,
    /// Prune entries older than this many days (applies to stale entries on keyed stores, and to
    /// spec-independent stores such as `implementation-answers/` and unkeyed `krs-judge/`).
    pub older_than_days: Option<u64>,
    /// Remove all cached entries across every store, still preserving `report.json` and in-flight
    /// `.tmp*` files younger than one hour.
    pub all: bool,
}

/// Union of currently active cache keys across one or more corpora.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ActiveKeys {
    /// Active specification digests (`memo/resolutions`, `memo/baseline`, `memo/census`,
    /// `memo/whole_text`).
    pub spec_digests: BTreeSet<String>,
    /// Active execution digests (`results`, `patterns`, `memo/connections`, `memo/evidence`,
    /// `definition-traces`).
    pub execution_digests: BTreeSet<String>,
    /// Active tier-1 outcome context hashes (`outcomes/<ctx>`).
    pub outcome_contexts: BTreeSet<String>,
    /// Active mutant-ends context hashes (`mutant-ends/<ctx>`).
    pub ends_contexts: BTreeSet<String>,
    /// Current process evaluation identity, if known (`crate::evaluation::evaluation_identity`).
    pub evaluation_identity: Option<String>,
    /// Active `(build, emission)` judge cache identities from `krs kink`. `None` when invoked
    /// without a KRS front end, in which case `krs-judge/` is preserved unless `--all` or
    /// `--older-than` is given.
    pub judge_identities: Option<BTreeSet<(String, String)>>,
}

impl ActiveKeys {
    /// Union `other` into `self`.
    pub fn merge(&mut self, other: Self) {
        self.spec_digests.extend(other.spec_digests);
        self.execution_digests.extend(other.execution_digests);
        self.outcome_contexts.extend(other.outcome_contexts);
        self.ends_contexts.extend(other.ends_contexts);
        if self.evaluation_identity.is_none() {
            self.evaluation_identity = other.evaluation_identity;
        }
        match (&mut self.judge_identities, other.judge_identities) {
            (Some(target), Some(source)) => target.extend(source),
            (None, Some(source)) => self.judge_identities = Some(source),
            _ => {}
        }
    }
}

/// Per-store accounting for a `gc` pass.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct StoreStats {
    /// Entries kept in this store.
    pub kept: usize,
    /// Entries removed (or that would be removed under `--dry-run`) in this store.
    pub removed: usize,
    /// Bytes reclaimed (or that would be reclaimed under `--dry-run`) in this store.
    pub bytes_reclaimed: u64,
}

impl StoreStats {
    fn value(self) -> Value {
        json!({
            "kept": self.kept,
            "removed": self.removed,
            "bytes_reclaimed": self.bytes_reclaimed,
        })
    }
}

/// Result of scanning and pruning one `.kink-flow/` cache directory.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct GcReport {
    pub dry_run: bool,
    pub cache: PathBuf,
    pub kept_entries: usize,
    pub removed_entries: usize,
    pub bytes_reclaimed: u64,
    pub per_store: BTreeMap<String, StoreStats>,
}

impl GcReport {
    /// Render the report as a `kink-flow-gc` JSON document.
    #[must_use]
    pub fn document(&self) -> Value {
        let mut per_store = Map::new();
        for (name, stats) in &self.per_store {
            per_store.insert(name.clone(), stats.value());
        }
        json!({
            "schema": GC_SCHEMA,
            "version": GC_VERSION,
            "dry_run": self.dry_run,
            "cache": self.cache.display().to_string(),
            "kept_entries": self.kept_entries,
            "removed_entries": self.removed_entries,
            "bytes_reclaimed": self.bytes_reclaimed,
            "per_store": per_store,
        })
    }
}

/// Run `kink-flow gc` for a single decoded manifest.
#[must_use]
pub fn command(manifest: &FlowManifest, options: &GcOptions) -> (Value, u8) {
    let cache = cache_directory(manifest, options.cache.as_deref());
    gc_manifests(&[manifest], &cache, options, None)
}

/// Run `gc` across one or more decoded manifests sharing `cache`, computing the union of active
/// keys across every manifest so shared caches are never clobbered.
///
/// `judge_identities` carries active `krs-judge` `(build, emission)` tuples when called from
/// `krs kink gc`; pass `None` from standalone `kink-flow gc`.
#[must_use]
pub fn gc_manifests(
    manifests: &[&FlowManifest],
    cache: &Path,
    options: &GcOptions,
    judge_identities: Option<BTreeSet<(String, String)>>,
) -> (Value, u8) {
    let mut active = ActiveKeys {
        evaluation_identity: crate::evaluation::evaluation_identity()
            .ok()
            .map(|id| id.to_string()),
        judge_identities,
        ..ActiveKeys::default()
    };
    if !options.all {
        for manifest in manifests {
            match active_keys_for_manifest(manifest, cache) {
                Ok(keys) => active.merge(keys),
                Err(record) => return (admission_refused(&record, cache, options.dry_run), EXIT_UNASKED),
            }
        }
    }
    let report = collect_cache(cache, &active, options);
    (report.document(), EXIT_YES)
}

/// Compute every active cache key for `manifest` without mutating `cache` or running live
/// baselines.
///
/// # Errors
///
/// Returns the admission record when `manifest`'s specification fails admission; callers refuse
/// garbage collection rather than pruning with an incomplete active set.
pub fn active_keys_for_manifest(
    manifest: &FlowManifest,
    cache: &Path,
) -> Result<ActiveKeys, AdmissionRecord> {
    let mut mismatches = Vec::new();
    let (record, admitted) = admit_spec_cached(
        manifest,
        Some(AdmissionCache {
            cache,
            read_only: true,
            verify: false,
        }),
        MemoUse::On,
        &mut mismatches,
    );
    let Some((spec, mut inputs)) = admitted else {
        return Err(record);
    };
    let mut active = ActiveKeys {
        evaluation_identity: crate::evaluation::evaluation_identity()
            .ok()
            .map(|id| id.to_string()),
        ..ActiveKeys::default()
    };
    let spec_key = spec_digest(manifest, &spec.loaded.files);
    active.spec_digests.insert(spec_key.to_string());
    let execution = execution_digest(manifest, &spec);
    active.execution_digests.insert(execution.digest.to_string());
    let ends_execution = ends_execution_digest(manifest, &spec);
    active
        .execution_digests
        .insert(ends_execution.digest.to_string());

    let (owed, ruled) = stored_owed_and_ruled(manifest, &spec, &mut inputs, cache);
    record_contexts(manifest, &spec, cache, execution, &owed, &ruled, &mut active);

    if manifest.has_compare_only_programs() {
        let verification = manifest.verification_manifest();
        let verification_ids: BTreeSet<&str> = verification
            .programs
            .iter()
            .map(|program| program.id.as_str())
            .collect();
        let owed_v: BTreeSet<String> = owed
            .iter()
            .filter(|id| verification_ids.contains(id.as_str()))
            .cloned()
            .collect();
        let ruled_v: BTreeSet<String> = ruled
            .iter()
            .filter(|id| verification_ids.contains(id.as_str()))
            .cloned()
            .collect();
        record_contexts(
            &verification,
            &spec,
            cache,
            execution,
            &owed_v,
            &ruled_v,
            &mut active,
        );
    }

    let empty = BTreeSet::new();
    for program in manifest
        .programs
        .iter()
        .filter(|program| program.scope.is_compare_only())
    {
        let narrowed = FlowManifest {
            programs: vec![program.clone()],
            ..manifest.clone()
        };
        if let Ok(tier1) = tier1_store(&narrowed, &spec, cache, execution, &empty, Some(&empty)) {
            active
                .outcome_contexts
                .insert(tier1.context_sha256().to_owned());
            if let Some(ends) = ends_store(&narrowed, &spec, cache, Some(&tier1)) {
                active.ends_contexts.insert(ends.context_sha256().to_owned());
            }
        }
    }

    Ok(active)
}

/// Read stored baseline rows (without running live baselines) to determine the active `[owed]` and
/// `[ruled]` sets when the manifest declares either section.
fn stored_owed_and_ruled(
    manifest: &FlowManifest,
    spec: &AdmittedSpec,
    inputs: &mut crate::admit::ProgramInputs,
    cache: &Path,
) -> (BTreeSet<String>, BTreeSet<String>) {
    if manifest.owed.is_none() && manifest.ruled.is_none() {
        return (BTreeSet::new(), BTreeSet::new());
    }
    // Clear `run_prune` so stored baseline rows written under `--prune off` are also accepted.
    let unpruned = FlowManifest {
        run_prune: false,
        ..manifest.clone()
    };
    let Ok(runner) = BaselineRunner::new(spec, &unpruned) else {
        return (BTreeSet::new(), BTreeSet::new());
    };
    let mut session = inputs.session(spec);
    let programs: Vec<&crate::manifest::Program> = unpruned.programs.iter().collect();
    let stored = stored_rows_available(spec, &unpruned, &mut session, &runner, cache, &programs);
    let mut owed = BTreeSet::new();
    if let Some(owed_section) = &manifest.owed {
        for (id, row) in &stored {
            if owed_section.programs.contains(id) && owes(&row.row).is_ok() {
                owed.insert(id.clone());
            }
        }
    }
    let mut ruled = BTreeSet::new();
    if let Some(ruled_section) = &manifest.ruled {
        for (id, row) in &stored {
            if ruled_section.programs.contains(id) && rules(&row.row).is_ok() {
                ruled.insert(id.clone());
            }
        }
    }
    (owed, ruled)
}

/// Record both `run` (`Some(ruled)`) and `coverage` (`None`) tier-1 outcome and mutant-ends
/// context digests for `manifest`.
fn record_contexts(
    manifest: &FlowManifest,
    spec: &AdmittedSpec,
    cache: &Path,
    execution: ExecutionDigest,
    owed: &BTreeSet<String>,
    ruled: &BTreeSet<String>,
    active: &mut ActiveKeys,
) {
    for ruled_arg in [Some(ruled), None] {
        if let Ok(tier1) = tier1_store(manifest, spec, cache, execution, owed, ruled_arg) {
            active
                .outcome_contexts
                .insert(tier1.context_sha256().to_owned());
            if let Some(ends) = ends_store(manifest, spec, cache, Some(&tier1)) {
                active
                    .ends_contexts
                    .insert(ends.context_sha256().to_owned());
            }
        }
    }
}

/// Scan `cache` across all 12 stores plus `implementation-answers/` and remove (or report under
/// `dry_run`) superseded entries according to `active` and `options`.
#[must_use]
pub fn collect_cache(cache: &Path, active: &ActiveKeys, options: &GcOptions) -> GcReport {
    collect_cache_at(cache, active, options, SystemTime::now())
}

fn collect_cache_at(
    cache: &Path,
    active: &ActiveKeys,
    options: &GcOptions,
    now: SystemTime,
) -> GcReport {
    let mut report = GcReport {
        dry_run: options.dry_run,
        cache: cache.to_path_buf(),
        ..GcReport::default()
    };
    if !cache.is_dir() {
        return report;
    }

    let older_than = options
        .older_than_days
        .map(|days| Duration::from_secs(days.saturating_mul(SECONDS_PER_DAY)));

    // 1. results/<exec_digest>
    prune_directory_store(
        &cache.join("results"),
        "results",
        &active.execution_digests,
        options,
        older_than,
        now,
        &mut report,
    );
    // 2. patterns/<exec_digest>
    prune_directory_store(
        &cache.join("patterns"),
        "patterns",
        &active.execution_digests,
        options,
        older_than,
        now,
        &mut report,
    );
    // 3. outcomes/<ctx>
    prune_directory_store(
        &cache.join(crate::outcomes::OUTCOMES_DIRECTORY),
        "outcomes",
        &active.outcome_contexts,
        options,
        older_than,
        now,
        &mut report,
    );
    // 4. mutant-ends/<ctx>
    prune_directory_store(
        &cache.join(crate::mutant_ends::MUTANT_ENDS_DIRECTORY),
        "mutant-ends",
        &active.ends_contexts,
        options,
        older_than,
        now,
        &mut report,
    );

    let memo = cache.join(crate::memo::MEMO_DIRECTORY);
    // 5. memo/resolutions/<spec_digest>
    prune_directory_store(
        &memo.join("resolutions"),
        "memo/resolutions",
        &active.spec_digests,
        options,
        older_than,
        now,
        &mut report,
    );
    // 6. memo/baseline/<spec_digest>.bin
    prune_stem_file_store(
        &memo.join("baseline"),
        "memo/baseline",
        ".bin",
        &active.spec_digests,
        options,
        older_than,
        now,
        &mut report,
    );
    // 7. memo/census/<spec_digest>.json
    prune_stem_file_store(
        &memo.join("census"),
        "memo/census",
        ".json",
        &active.spec_digests,
        options,
        older_than,
        now,
        &mut report,
    );
    // 8. memo/whole_text/<spec_digest>.json
    prune_stem_file_store(
        &memo.join("whole_text"),
        "memo/whole_text",
        ".json",
        &active.spec_digests,
        options,
        older_than,
        now,
        &mut report,
    );
    // 9. memo/connections/*.json
    prune_json_key_store(
        &memo.join("connections"),
        "memo/connections",
        options,
        older_than,
        now,
        &mut report,
        |record| connection_record_active(record, active),
    );
    // 10. memo/evidence/*.json
    prune_json_key_store(
        &memo.join("evidence"),
        "memo/evidence",
        options,
        older_than,
        now,
        &mut report,
        |record| result_nested_record_active(record, active, false),
    );
    // 11. definition-traces/*.json
    prune_json_key_store(
        &cache.join(crate::compare::DEFINITION_TRACES_DIRECTORY),
        "definition-traces",
        options,
        older_than,
        now,
        &mut report,
        |record| result_nested_record_active(record, active, true),
    );
    // 12. krs-judge/*.json
    if let Some(judge_identities) = &active.judge_identities {
        prune_json_key_store(
            &cache.join("krs-judge"),
            "krs-judge",
            options,
            older_than,
            now,
            &mut report,
            |record| judge_record_active(record, judge_identities),
        );
    } else {
        prune_unkeyed_store(
            &cache.join("krs-judge"),
            "krs-judge",
            options,
            older_than,
            now,
            &mut report,
        );
    }

    // Spec-independent implementation answers: preserved unless `--all` or `--older-than`.
    prune_unkeyed_store(
        &cache.join(crate::compare::ANSWERS_DIRECTORY),
        "implementation-answers",
        options,
        older_than,
        now,
        &mut report,
    );

    report
}

/// Prune a store whose direct children are keyed subdirectories (`results/<d>`, `patterns/<d>`,
/// `outcomes/<c>`, `mutant-ends/<c>`, `memo/resolutions/<s>`).
fn prune_directory_store(
    dir: &Path,
    store_name: &str,
    active_names: &BTreeSet<String>,
    options: &GcOptions,
    older_than: Option<Duration>,
    now: SystemTime,
    report: &mut GcReport,
) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut stats = StoreStats::default();
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        if is_temp_name(&name) {
            handle_temp_entry(&path, options, older_than, now, &mut stats);
            continue;
        }
        let key = name.to_string_lossy();
        let is_active = !options.all && active_names.contains(key.as_ref());
        let remove = should_remove_entry(&path, is_active, options.all, older_than, now);
        apply_decision(&path, remove, options.dry_run, &mut stats);
    }
    record_store_stats(store_name, stats, report);
}

/// Prune a store whose direct children are files named `<digest><suffix>` (`memo/baseline`,
/// `memo/census`, `memo/whole_text`).
#[allow(clippy::too_many_arguments)]
fn prune_stem_file_store(
    dir: &Path,
    store_name: &str,
    suffix: &str,
    active_names: &BTreeSet<String>,
    options: &GcOptions,
    older_than: Option<Duration>,
    now: SystemTime,
    report: &mut GcReport,
) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut stats = StoreStats::default();
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        if is_temp_name(&name) {
            handle_temp_entry(&path, options, older_than, now, &mut stats);
            continue;
        }
        let name_str = name.to_string_lossy();
        let is_active = !options.all
            && name_str
                .strip_suffix(suffix)
                .is_some_and(|stem| active_names.contains(stem));
        let remove = should_remove_entry(&path, is_active, options.all, older_than, now);
        apply_decision(&path, remove, options.dry_run, &mut stats);
    }
    record_store_stats(store_name, stats, report);
}

/// Prune a flat JSON store whose files carry a `"key"` object tested by `is_record_active`.
fn prune_json_key_store(
    dir: &Path,
    store_name: &str,
    options: &GcOptions,
    older_than: Option<Duration>,
    now: SystemTime,
    report: &mut GcReport,
    is_record_active: impl Fn(&Value) -> bool,
) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut stats = StoreStats::default();
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        if is_temp_name(&name) {
            handle_temp_entry(&path, options, older_than, now, &mut stats);
            continue;
        }
        let is_active = if options.all {
            false
        } else {
            fs::read_to_string(&path)
                .ok()
                .and_then(|text| kink_patch::parse_json(&text).ok())
                .is_some_and(|record| is_record_active(&record))
        };
        let remove = should_remove_entry(&path, is_active, options.all, older_than, now);
        apply_decision(&path, remove, options.dry_run, &mut stats);
    }
    record_store_stats(store_name, stats, report);
}

/// Prune a store whose entries are preserved by default and removed only under `--all` or
/// `--older-than DAYS` (`implementation-answers/`, and `krs-judge/` without judge identity).
fn prune_unkeyed_store(
    dir: &Path,
    store_name: &str,
    options: &GcOptions,
    older_than: Option<Duration>,
    now: SystemTime,
    report: &mut GcReport,
) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut stats = StoreStats::default();
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        if is_temp_name(&name) {
            handle_temp_entry(&path, options, older_than, now, &mut stats);
            continue;
        }
        let remove = if !options.all && older_than.is_none() {
            false
        } else if contains_fresh_temp(&path, now) {
            false
        } else if let Some(max_age) = older_than {
            is_older_than(&path, max_age, now)
        } else {
            options.all
        };
        apply_decision(&path, remove, options.dry_run, &mut stats);
    }
    record_store_stats(store_name, stats, report);
}

fn handle_temp_entry(
    path: &Path,
    options: &GcOptions,
    older_than: Option<Duration>,
    now: SystemTime,
    stats: &mut StoreStats,
) {
    if is_fresh_temp(path, now) {
        stats.kept += 1;
        return;
    }
    let remove = match older_than {
        Some(max_age) => is_older_than(path, max_age, now),
        None => true,
    };
    apply_decision(path, remove, options.dry_run, stats);
}

fn should_remove_entry(
    path: &Path,
    is_active: bool,
    all: bool,
    older_than: Option<Duration>,
    now: SystemTime,
) -> bool {
    if is_active {
        return false;
    }
    if contains_fresh_temp(path, now) {
        return false;
    }
    match (all, older_than) {
        (_, Some(max_age)) => is_older_than(path, max_age, now),
        (_, None) => true,
    }
}

fn apply_decision(path: &Path, remove: bool, dry_run: bool, stats: &mut StoreStats) {
    if !remove {
        stats.kept += 1;
        return;
    }
    let bytes = entry_size(path);
    if !dry_run {
        let removed = match fs::symlink_metadata(path) {
            Ok(meta) if meta.is_dir() => fs::remove_dir_all(path),
            Ok(_) => fs::remove_file(path),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
            Err(error) => Err(error),
        };
        if removed.is_err() {
            stats.kept += 1;
            return;
        }
    }
    stats.removed += 1;
    stats.bytes_reclaimed = stats.bytes_reclaimed.saturating_add(bytes);
}

fn record_store_stats(store_name: &str, stats: StoreStats, report: &mut GcReport) {
    if stats.kept == 0 && stats.removed == 0 {
        return;
    }
    report.kept_entries += stats.kept;
    report.removed_entries += stats.removed;
    report.bytes_reclaimed = report.bytes_reclaimed.saturating_add(stats.bytes_reclaimed);
    report.per_store.insert(store_name.to_owned(), stats);
}

fn extract_digest(value: &Value) -> Option<&str> {
    value
        .as_str()
        .or_else(|| value.get("digest").and_then(Value::as_str))
}

fn evaluation_matches(field: Option<&Value>, active: Option<&str>) -> bool {
    let Some(active) = active else {
        return true;
    };
    field.and_then(Value::as_str) == Some(active)
}

fn connection_record_active(record: &Value, active: &ActiveKeys) -> bool {
    let Some(key) = record.get("key") else {
        return false;
    };
    let Some(exec) = key.get("execution").and_then(extract_digest) else {
        return false;
    };
    active.execution_digests.contains(exec)
        && evaluation_matches(key.get("evaluation"), active.evaluation_identity.as_deref())
}

fn result_nested_record_active(
    record: &Value,
    active: &ActiveKeys,
    allow_top_level: bool,
) -> bool {
    let Some(key) = record.get("key") else {
        return false;
    };
    let scope = match key.get("result") {
        Some(result) => result,
        None if allow_top_level => key,
        None => return false,
    };
    let Some(exec) = scope.get("execution").and_then(extract_digest) else {
        return false;
    };
    active.execution_digests.contains(exec)
        && evaluation_matches(
            scope.get("evaluation"),
            active.evaluation_identity.as_deref(),
        )
}

fn judge_record_active(record: &Value, active_judges: &BTreeSet<(String, String)>) -> bool {
    let Some(key) = record.get("key") else {
        return false;
    };
    let (Some(build), Some(emission)) = (
        key.get("build").and_then(Value::as_str),
        key.get("emission").and_then(Value::as_str),
    ) else {
        return false;
    };
    active_judges.contains(&(build.to_owned(), emission.to_owned()))
}

fn is_temp_name(name: &OsStr) -> bool {
    name.to_string_lossy().starts_with(".tmp")
}

fn is_fresh_temp(path: &Path, now: SystemTime) -> bool {
    if !path.file_name().is_some_and(is_temp_name) {
        return false;
    }
    match fs::symlink_metadata(path).and_then(|meta| meta.modified()) {
        Ok(modified) => match now.duration_since(modified) {
            Ok(age) => age < IN_FLIGHT_TEMP_GRACE,
            // Future mtime (clock skew): treat as in-flight and never delete.
            Err(_) => true,
        },
        Err(_) => false,
    }
}

fn contains_fresh_temp(path: &Path, now: SystemTime) -> bool {
    if is_fresh_temp(path, now) {
        return true;
    }
    let Ok(meta) = fs::symlink_metadata(path) else {
        return false;
    };
    if !meta.is_dir() {
        return false;
    }
    let Ok(entries) = fs::read_dir(path) else {
        return false;
    };
    for entry in entries.flatten() {
        if contains_fresh_temp(&entry.path(), now) {
            return true;
        }
    }
    false
}

fn latest_mtime(path: &Path) -> Option<SystemTime> {
    let meta = fs::symlink_metadata(path).ok()?;
    let mut latest = meta.modified().ok();
    if meta.is_dir()
        && let Ok(entries) = fs::read_dir(path)
    {
        for entry in entries.flatten() {
            if let Some(child) = latest_mtime(&entry.path()) {
                latest = Some(match latest {
                    Some(current) if current >= child => current,
                    _ => child,
                });
            }
        }
    }
    latest
}

fn is_older_than(path: &Path, max_age: Duration, now: SystemTime) -> bool {
    latest_mtime(path).is_some_and(|modified| {
        now.duration_since(modified)
            .is_ok_and(|age| age > max_age)
    })
}

fn entry_size(path: &Path) -> u64 {
    let Ok(meta) = fs::symlink_metadata(path) else {
        return 0;
    };
    if !meta.is_dir() {
        return meta.len();
    }
    let mut total = 0u64;
    if let Ok(entries) = fs::read_dir(path) {
        for entry in entries.flatten() {
            total = total.saturating_add(entry_size(&entry.path()));
        }
    }
    total
}

fn admission_refused(record: &AdmissionRecord, cache: &Path, dry_run: bool) -> Value {
    let refusal = record.refusal.as_ref();
    json!({
        "schema": GC_SCHEMA,
        "version": GC_VERSION,
        "dry_run": dry_run,
        "cache": cache.display().to_string(),
        "spec": {
            "outcome": "refused",
            "stage": refusal.map(|r| r.stage.as_str()),
            "reason": refusal.map(|r| r.reason.as_str()),
            "detail": refusal.map(|r| r.detail.as_str()),
        },
        "kept_entries": 0,
        "removed_entries": 0,
        "bytes_reclaimed": 0,
        "per_store": {},
    })
}

/// Format a `kink-flow-gc` JSON document for `--output text`.
///
/// # Errors
///
/// Returns an error when `document` is not a `kink-flow-gc` document.
pub fn text(document: &Value) -> Result<String, String> {
    if document["schema"] != GC_SCHEMA {
        return Err(format!(
            "expected a `{GC_SCHEMA}` document, got {:?}",
            document["schema"]
        ));
    }
    if document["spec"]["outcome"] == "refused" {
        let stage = document["spec"]["stage"].as_str().unwrap_or("unknown");
        let reason = document["spec"]["reason"].as_str().unwrap_or("refused");
        let detail = document["spec"]["detail"]
            .as_str()
            .unwrap_or("specification refused");
        return Ok(format!("gc refused ({stage}/{reason}): {detail}\n"));
    }
    let dry_run = document["dry_run"].as_bool().unwrap_or(false);
    let cache = document["cache"].as_str().unwrap_or("");
    let kept = document["kept_entries"].as_u64().unwrap_or(0);
    let removed = document["removed_entries"].as_u64().unwrap_or(0);
    let bytes = document["bytes_reclaimed"].as_u64().unwrap_or(0);
    let mode = if dry_run { " (dry-run)" } else { "" };
    let verb = if dry_run { "would reclaim" } else { "reclaimed" };
    let mut out = format!(
        "gc{mode}: {cache}\nkept {kept}, removed {removed}, {verb} {}\n",
        human_bytes(bytes)
    );
    if let Some(stores) = document["per_store"].as_object() {
        for (name, stats) in stores {
            let store_kept = stats["kept"].as_u64().unwrap_or(0);
            let store_removed = stats["removed"].as_u64().unwrap_or(0);
            let store_bytes = stats["bytes_reclaimed"].as_u64().unwrap_or(0);
            out.push_str(&format!(
                "  {name}: kept {store_kept}, removed {store_removed} ({})\n",
                human_bytes(store_bytes)
            ));
        }
    }
    Ok(out)
}

fn human_bytes(bytes: u64) -> String {
    const KIB: u64 = 1024;
    const MIB: u64 = 1024 * KIB;
    const GIB: u64 = 1024 * MIB;
    if bytes >= GIB {
        format!("{:.2} GiB ({bytes} B)", bytes as f64 / GIB as f64)
    } else if bytes >= MIB {
        format!("{:.2} MiB ({bytes} B)", bytes as f64 / MIB as f64)
    } else if bytes >= KIB {
        format!("{:.2} KiB ({bytes} B)", bytes as f64 / KIB as f64)
    } else {
        format!("{bytes} B")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs::File;

    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir()
            .join(format!("kink-flow-gc-tests-{}", std::process::id()))
            .join(name);
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn write_file(path: &Path, content: &[u8]) {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, content).unwrap();
    }

    fn set_age(path: &Path, age: Duration) {
        let target = SystemTime::now().checked_sub(age).unwrap();
        let file = File::options().write(true).open(path).unwrap();
        file.set_modified(target).unwrap();
    }

    fn calc_k() -> &'static str {
        kink_patch::repo::repo_text("kink/testdata/flow/calc/calc.k")
    }

    /// Build a manifest with `[stop]`, `[ruled]`, a verification program, and a `scope = "compare"`
    /// program with a distinct `stop_count`, so `run` outcomes, `coverage` outcomes, `run`
    /// mutant-ends, `coverage` mutant-ends, and the compare-only program's mutant-ends all hash to
    /// distinct active contexts.
    fn write_rich_corpus(dir: &Path, k_source: &str) -> FlowManifest {
        write_file(&dir.join("calc.k"), k_source.as_bytes());
        write_file(
            &dir.join("ruled.toml"),
            b"source = \"test\"\nprograms = [\"add\"]\n",
        );
        write_file(
            &dir.join("FLOW.toml"),
            br#"[spec]
entry = "calc.k"
main_module = "CALC"
syntax_module = "CALC-SYNTAX"

[stop]
after = ["CALC.add"]

[ruled]
programs = "ruled.toml"

[[implementation]]
name = "ref"
command = ["true"]
given = "inputs"
views = [{ name = "out", compare = ["k"], required = true }]

[[program]]
id = "add"
text = "1 + 2"

[[program]]
id = "cmp"
text = "1 + 2 + 3"
scope = "compare"
stop_count = 2
"#,
        );
        FlowManifest::read(&dir.join("FLOW.toml")).unwrap()
    }

    /// Populate all 12 stores plus `implementation-answers/`, `report.json`, and a fresh `.tmp-*`
    /// file with both active entries (from `active`) and stale entries.
    fn populate_all_stores(
        cache: &Path,
        active: &ActiveKeys,
        active_judge: (&str, &str),
    ) -> (Vec<PathBuf>, Vec<PathBuf>) {
        let mut active_paths = Vec::new();
        let mut stale_paths = Vec::new();

        let eval = active
            .evaluation_identity
            .as_deref()
            .unwrap_or("active-eval");
        let active_exec = active.execution_digests.iter().next().unwrap().as_str();
        let active_spec = active.spec_digests.iter().next().unwrap().as_str();

        // 1. results/<d>
        let p = cache.join("results").join(active_exec).join("prog.json");
        write_file(&p, b"{\"active\":true}");
        active_paths.push(p);
        let p = cache.join("results").join("stale-exec").join("prog.json");
        write_file(&p, b"{\"stale\":true}");
        stale_paths.push(p.parent().unwrap().to_path_buf());

        // 2. patterns/<d>
        let p = cache.join("patterns").join(active_exec).join("pat.json");
        write_file(&p, b"{\"active\":true}");
        active_paths.push(p);
        let p = cache.join("patterns").join("stale-exec").join("pat.json");
        write_file(&p, b"{\"stale\":true}");
        stale_paths.push(p.parent().unwrap().to_path_buf());

        // 3. outcomes/<c> (both run and coverage)
        for ctx in &active.outcome_contexts {
            let p = cache.join("outcomes").join(ctx).join("mut.json");
            write_file(&p, b"{\"active\":true}");
            active_paths.push(p);
        }
        let p = cache.join("outcomes").join("stale-outcome").join("mut.json");
        write_file(&p, b"{\"stale\":true}");
        stale_paths.push(p.parent().unwrap().to_path_buf());

        // 4. mutant-ends/<c> (run, coverage, and compare-scoped program)
        for ctx in &active.ends_contexts {
            let p = cache.join("mutant-ends").join(ctx).join("mut.json");
            write_file(&p, b"{\"active\":true}");
            active_paths.push(p);
        }
        let p = cache
            .join("mutant-ends")
            .join("stale-ends")
            .join("mut.json");
        write_file(&p, b"{\"stale\":true}");
        stale_paths.push(p.parent().unwrap().to_path_buf());

        // 5. memo/resolutions/<s>
        let p = cache
            .join("memo/resolutions")
            .join(active_spec)
            .join("m.json");
        write_file(&p, b"{}");
        active_paths.push(p);
        let p = cache
            .join("memo/resolutions")
            .join("stale-spec")
            .join("m.json");
        write_file(&p, b"{}");
        stale_paths.push(p.parent().unwrap().to_path_buf());

        // 6. memo/baseline/<s>.bin
        let p = cache
            .join("memo/baseline")
            .join(format!("{active_spec}.bin"));
        write_file(&p, b"BIN-ACTIVE");
        active_paths.push(p);
        let p = cache.join("memo/baseline/stale-spec.bin");
        write_file(&p, b"BIN-STALE");
        stale_paths.push(p);

        // 7. memo/census/<s>.json
        let p = cache
            .join("memo/census")
            .join(format!("{active_spec}.json"));
        write_file(&p, b"{}");
        active_paths.push(p);
        let p = cache.join("memo/census/stale-spec.json");
        write_file(&p, b"{}");
        stale_paths.push(p);

        // 8. memo/whole_text/<s>.json
        let p = cache
            .join("memo/whole_text")
            .join(format!("{active_spec}.json"));
        write_file(&p, b"{}");
        active_paths.push(p);
        let p = cache.join("memo/whole_text/stale-spec.json");
        write_file(&p, b"{}");
        stale_paths.push(p);

        // 9. memo/connections/*.json
        let p = cache.join("memo/connections/active.json");
        write_file(
            &p,
            json!({
                "schema": "kink-flow-memo",
                "key": {
                    "execution": {"kind": "kink-flow/execution/v1", "digest": active_exec},
                    "evaluation": eval,
                },
                "value": true,
            })
            .to_string()
            .as_bytes(),
        );
        active_paths.push(p);
        let p = cache.join("memo/connections/stale.json");
        write_file(
            &p,
            json!({
                "schema": "kink-flow-memo",
                "key": {
                    "execution": {"kind": "kink-flow/execution/v1", "digest": "stale-exec"},
                    "evaluation": eval,
                },
                "value": true,
            })
            .to_string()
            .as_bytes(),
        );
        stale_paths.push(p);

        // 10. memo/evidence/*.json
        let p = cache.join("memo/evidence/active.json");
        write_file(
            &p,
            json!({
                "schema": "kink-flow-memo",
                "key": {
                    "result": {
                        "execution": {"kind": "kink-flow/execution/v1", "digest": active_exec},
                        "evaluation": eval,
                    }
                },
                "value": true,
            })
            .to_string()
            .as_bytes(),
        );
        active_paths.push(p);
        let p = cache.join("memo/evidence/stale.json");
        write_file(
            &p,
            json!({
                "schema": "kink-flow-memo",
                "key": {
                    "result": {
                        "execution": {"kind": "kink-flow/execution/v1", "digest": "stale-exec"},
                        "evaluation": eval,
                    }
                },
                "value": true,
            })
            .to_string()
            .as_bytes(),
        );
        stale_paths.push(p);

        // 11. definition-traces/*.json
        let p = cache.join("definition-traces/active.json");
        write_file(
            &p,
            json!({
                "schema": "kink-flow-memo",
                "key": {
                    "result": {
                        "execution": {"kind": "kink-flow/execution/v1", "digest": active_exec},
                        "evaluation": eval,
                    }
                },
                "value": [],
            })
            .to_string()
            .as_bytes(),
        );
        active_paths.push(p);
        let p = cache.join("definition-traces/stale.json");
        write_file(
            &p,
            json!({
                "schema": "kink-flow-memo",
                "key": {
                    "result": {
                        "execution": {"kind": "kink-flow/execution/v1", "digest": "stale-exec"},
                        "evaluation": eval,
                    }
                },
                "value": [],
            })
            .to_string()
            .as_bytes(),
        );
        stale_paths.push(p);

        // 12. krs-judge/*.json
        let p = cache.join("krs-judge/active.json");
        write_file(
            &p,
            json!({
                "key": {
                    "build": active_judge.0,
                    "emission": active_judge.1,
                },
                "judged": {},
            })
            .to_string()
            .as_bytes(),
        );
        active_paths.push(p);
        let p = cache.join("krs-judge/stale.json");
        write_file(
            &p,
            json!({
                "key": {
                    "build": active_judge.0,
                    "emission": "stale-emission",
                },
                "judged": {},
            })
            .to_string()
            .as_bytes(),
        );
        stale_paths.push(p);

        // Always-preserved entries: implementation-answers/, report.json, fresh .tmp-*
        let p = cache.join("implementation-answers/impl1.json");
        write_file(&p, b"{\"answer\":\"ok\"}");
        active_paths.push(p);
        let p = cache.join("report.json");
        write_file(&p, b"{\"schema\":\"kink-flow-run\"}");
        active_paths.push(p);
        let p = cache.join("memo/baseline/.tmp-1234-1");
        write_file(&p, b"in-flight");
        active_paths.push(p);

        (active_paths, stale_paths)
    }

    #[test]
    fn gc_dry_run_reports_exact_counts_and_deletes_nothing() {
        let dir = scratch("dry-run");
        let manifest = write_rich_corpus(&dir, calc_k());
        let cache = dir.join(".kink-flow");
        let active = active_keys_for_manifest(&manifest, &cache).unwrap();
        assert!(
            active.outcome_contexts.len() >= 2,
            "expected distinct run and coverage outcome contexts: {:?}",
            active.outcome_contexts
        );
        assert!(
            active.ends_contexts.len() >= 3,
            "expected distinct run, coverage, and compare-program ends contexts: {:?}",
            active.ends_contexts
        );

        let judge = ("build-1", "emission-1");
        let (active_paths, stale_paths) = populate_all_stores(&cache, &active, judge);
        let expected_bytes: u64 = stale_paths.iter().map(|path| entry_size(path)).sum();

        let judge_set = BTreeSet::from([(judge.0.to_owned(), judge.1.to_owned())]);
        let (doc, status) = gc_manifests(
            &[&manifest],
            &cache,
            &GcOptions {
                cache: Some(cache.clone()),
                dry_run: true,
                older_than_days: None,
                all: false,
            },
            Some(judge_set),
        );
        assert_eq!(status, EXIT_YES);
        assert_eq!(doc["schema"], GC_SCHEMA);
        assert_eq!(doc["version"], GC_VERSION);
        assert_eq!(doc["dry_run"], true);
        assert_eq!(doc["removed_entries"].as_u64(), Some(stale_paths.len() as u64));
        assert_eq!(doc["bytes_reclaimed"].as_u64(), Some(expected_bytes));
        for path in active_paths.iter().chain(&stale_paths) {
            assert!(path.exists(), "dry-run must not delete {}", path.display());
        }
        let rendered = text(&doc).unwrap();
        assert!(rendered.contains("dry-run"), "{rendered}");
        assert!(rendered.contains("would reclaim"), "{rendered}");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn gc_prunes_only_stale_entries_across_all_twelve_stores() {
        let dir = scratch("all-twelve");
        let manifest = write_rich_corpus(&dir, calc_k());
        let cache = dir.join(".kink-flow");
        let active = active_keys_for_manifest(&manifest, &cache).unwrap();

        let judge = ("build-1", "emission-1");
        let (active_paths, stale_paths) = populate_all_stores(&cache, &active, judge);
        let expected_bytes: u64 = stale_paths.iter().map(|path| entry_size(path)).sum();

        let judge_set = BTreeSet::from([(judge.0.to_owned(), judge.1.to_owned())]);
        let (doc, status) = gc_manifests(
            &[&manifest],
            &cache,
            &GcOptions {
                cache: Some(cache.clone()),
                dry_run: false,
                older_than_days: None,
                all: false,
            },
            Some(judge_set),
        );
        assert_eq!(status, EXIT_YES);
        assert_eq!(doc["dry_run"], false);
        assert_eq!(doc["removed_entries"].as_u64(), Some(stale_paths.len() as u64));
        assert_eq!(doc["bytes_reclaimed"].as_u64(), Some(expected_bytes));
        for path in &active_paths {
            assert!(path.exists(), "active entry must be preserved: {}", path.display());
        }
        for path in &stale_paths {
            assert!(!path.exists(), "stale entry must be removed: {}", path.display());
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn gc_multi_corpus_preserves_union_of_active_entries() {
        let dir = scratch("multi-corpus");
        let corpus_a = dir.join("corpus-a");
        let corpus_b = dir.join("corpus-b");
        let shared_cache = dir.join("shared-cache");

        let manifest_a = write_rich_corpus(&corpus_a, calc_k());
        let modified_k = format!("{}\n// distinct spec bytes for corpus B\n", calc_k());
        let manifest_b = write_rich_corpus(&corpus_b, &modified_k);

        let keys_a = active_keys_for_manifest(&manifest_a, &shared_cache).unwrap();
        let keys_b = active_keys_for_manifest(&manifest_b, &shared_cache).unwrap();
        let spec_a = keys_a.spec_digests.iter().next().unwrap();
        let spec_b = keys_b.spec_digests.iter().next().unwrap();
        assert_ne!(spec_a, spec_b, "corpus A and B must have distinct spec digests");

        let file_a = shared_cache.join(format!("memo/baseline/{spec_a}.bin"));
        let file_b = shared_cache.join(format!("memo/baseline/{spec_b}.bin"));
        let file_stale = shared_cache.join("memo/baseline/stale-spec.bin");
        write_file(&file_a, b"A");
        write_file(&file_b, b"B");
        write_file(&file_stale, b"STALE");

        let (doc, status) = gc_manifests(
            &[&manifest_a, &manifest_b],
            &shared_cache,
            &GcOptions {
                cache: Some(shared_cache.clone()),
                dry_run: false,
                older_than_days: None,
                all: false,
            },
            None,
        );
        assert_eq!(status, EXIT_YES);
        assert_eq!(doc["removed_entries"].as_u64(), Some(1));
        assert!(file_a.exists(), "corpus A baseline memo must be kept");
        assert!(file_b.exists(), "corpus B baseline memo must be kept");
        assert!(!file_stale.exists(), "stale baseline memo must be removed");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn gc_older_than_and_all_modes_respect_safety_invariants() {
        let dir = scratch("older-than-and-all");
        let cache = dir.join(".kink-flow");
        let active = ActiveKeys {
            spec_digests: BTreeSet::from(["active-spec".to_owned()]),
            ..ActiveKeys::default()
        };

        let active_bin = cache.join("memo/baseline/active-spec.bin");
        let recent_stale = cache.join("memo/baseline/recent-stale.bin");
        let old_stale = cache.join("memo/baseline/old-stale.bin");
        let recent_answer = cache.join("implementation-answers/recent.json");
        let old_answer = cache.join("implementation-answers/old.json");
        let report = cache.join("report.json");
        let fresh_tmp = cache.join("memo/baseline/.tmp-999-1");

        for (path, body) in [
            (&active_bin, &b"active"[..]),
            (&recent_stale, &b"recent"[..]),
            (&old_stale, &b"old"[..]),
            (&recent_answer, &b"{}"[..]),
            (&old_answer, &b"{}"[..]),
            (&report, &b"{\"schema\":\"kink-flow-run\"}"[..]),
            (&fresh_tmp, &b"tmp"[..]),
        ] {
            write_file(path, body);
        }
        let twenty_days = Duration::from_secs(20 * SECONDS_PER_DAY);
        set_age(&active_bin, twenty_days);
        set_age(&old_stale, twenty_days);
        set_age(&old_answer, twenty_days);

        // --older-than 14: prunes old stale + old implementation-answers, keeps active + recent + report + fresh tmp.
        let report_older = collect_cache(
            &cache,
            &active,
            &GcOptions {
                cache: Some(cache.clone()),
                dry_run: false,
                older_than_days: Some(14),
                all: false,
            },
        );
        assert_eq!(report_older.removed_entries, 2);
        assert!(active_bin.exists());
        assert!(recent_stale.exists());
        assert!(!old_stale.exists());
        assert!(recent_answer.exists());
        assert!(!old_answer.exists());
        assert!(report.exists());
        assert!(fresh_tmp.exists());

        // --all: removes remaining cached entries, still preserves report.json and fresh .tmp-*.
        let report_all = collect_cache(
            &cache,
            &active,
            &GcOptions {
                cache: Some(cache.clone()),
                dry_run: false,
                older_than_days: None,
                all: true,
            },
        );
        assert_eq!(report_all.removed_entries, 3);
        assert!(!active_bin.exists());
        assert!(!recent_stale.exists());
        assert!(!recent_answer.exists());
        assert!(report.exists(), "report.json must always be preserved");
        assert!(fresh_tmp.exists(), "fresh .tmp-* must always be preserved");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn gc_preserves_live_coverage_cache_with_zero_reruns() {
        let dir = scratch("live-coverage-cache");
        write_file(&dir.join("calc.k"), calc_k().as_bytes());
        let flow_path = dir.join("FLOW.toml");
        write_file(
            &flow_path,
            br#"[spec]
entry = "calc.k"
main_module = "CALC"
syntax_module = "CALC-SYNTAX"

[[program]]
id = "add"
text = "1 + 2"

[[program]]
id = "mul"
text = "2 * 3"
"#,
        );
        let manifest = FlowManifest::read(&flow_path).unwrap();
        let cache = dir.join(".kink-flow");

        let (first, first_status) =
            crate::cli::coverage(&flow_path, &crate::coverage::CoverageOptions::default());
        assert_eq!(first_status, EXIT_YES, "{first}");
        assert_eq!(first["baseline_runs"]["live"].as_u64(), Some(2));

        // Plant stale entries across multiple stores alongside the live cache, plus a deeply
        // nested active connection memo (> 128 JSON nesting levels) to confirm deep JSON parses.
        let active_keys = active_keys_for_manifest(&manifest, &cache).unwrap();
        let active_exec = active_keys.execution_digests.iter().next().unwrap();
        let eval = active_keys
            .evaluation_identity
            .as_deref()
            .unwrap_or("active-eval");
        let mut deep_val = json!(true);
        for _ in 0..160 {
            deep_val = json!([deep_val]);
        }
        let deep_active = cache.join("memo/connections/deep-active.json");
        write_file(
            &deep_active,
            json!({
                "schema": "kink-flow-memo",
                "key": {
                    "execution": {"kind": "kink-flow/execution/v1", "digest": active_exec},
                    "evaluation": eval,
                },
                "value": deep_val,
            })
            .to_string()
            .as_bytes(),
        );
        let stale_legacy_no_eval = cache.join("memo/connections/legacy-no-eval.json");
        write_file(
            &stale_legacy_no_eval,
            json!({
                "schema": "kink-flow-memo",
                "key": {
                    "execution": {"kind": "kink-flow/execution/v1", "digest": active_exec},
                },
                "value": true,
            })
            .to_string()
            .as_bytes(),
        );
        let stale_paths = [
            cache.join("results/stale-exec"),
            cache.join("outcomes/stale-ctx"),
            cache.join("memo/baseline/stale-spec.bin"),
            cache.join("memo/census/stale-spec.json"),
            cache.join("memo/whole_text/stale-spec.json"),
            cache.join("definition-traces/stale.json"),
            stale_legacy_no_eval,
        ];
        write_file(&stale_paths[0].join("prog.json"), b"{}");
        write_file(&stale_paths[1].join("mut.json"), b"{}");
        write_file(&stale_paths[2], b"STALE");
        write_file(&stale_paths[3], b"{}");
        write_file(&stale_paths[4], b"{}");
        write_file(&stale_paths[5], b"{\"key\":{\"execution\":\"stale\"}}");

        let (gc_doc, gc_status) = command(&manifest, &GcOptions::default());
        assert_eq!(gc_status, EXIT_YES, "{gc_doc}");
        assert_eq!(
            gc_doc["removed_entries"].as_u64(),
            Some(stale_paths.len() as u64)
        );
        for stale in &stale_paths {
            assert!(!stale.exists(), "stale entry must be removed: {}", stale.display());
        }
        assert!(
            deep_active.exists(),
            "deeply nested active JSON record (>128 levels) must be preserved"
        );

        let (second, second_status) =
            crate::cli::coverage(&flow_path, &crate::coverage::CoverageOptions::default());
        assert_eq!(second_status, EXIT_YES, "{second}");
        assert_eq!(
            second["baseline_runs"],
            json!({"live": 0, "reused": 0, "diagnostic": 0})
        );
        assert_eq!(second["summary"]["computed"].as_u64(), Some(0));
        let programs = second["programs"].as_array().unwrap();
        assert_eq!(programs.len(), 2);
        assert!(
            programs.iter().all(|row| row["cached"] == true),
            "every program must remain a cache hit after gc: {programs:?}"
        );
        let _ = fs::remove_dir_all(&dir);
    }
}
