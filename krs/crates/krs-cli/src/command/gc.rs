//! Garbage collection for generated collector artifacts under `target/krs/` (`krs gc`).

use super::CommandError;
use super::collector::{collector_last_used, is_krs_collector_dir};
use crate::metadata::cargo_metadata_no_deps;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

/// Default number of most recently used collector directories retained by `krs gc`.
pub const DEFAULT_GC_KEEP: usize = 8;

/// Seconds per day for `--older-than DAYS`.
const SECONDS_PER_DAY: u64 = 24 * 60 * 60;

/// Request parameters for `krs gc`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GcRequest {
    /// Cargo manifest used to discover the target directory when `--target-dir` is not given.
    pub manifest_path: PathBuf,
    /// Explicit Cargo target directory (`--target-dir DIR`), bypassing `cargo metadata`.
    pub target_dir: Option<PathBuf>,
    /// Report what would be removed without deleting anything (`--dry-run`).
    pub dry_run: bool,
    /// Remove marked collector directories older than this many days (`--older-than DAYS`).
    pub older_than_days: Option<u64>,
    /// Number of most recently used marked collector directories to keep (`--keep N`).
    /// Defaults to [`DEFAULT_GC_KEEP`] when neither `--older-than` nor `--all` is given.
    pub keep: Option<usize>,
    /// Remove all marked collector directories as well as `target/krs/collector-target` and
    /// `target/krs/hook-modules` (`--all`).
    pub all: bool,
}

impl Default for GcRequest {
    fn default() -> Self {
        Self {
            manifest_path: PathBuf::from("Cargo.toml"),
            target_dir: None,
            dry_run: false,
            older_than_days: None,
            keep: None,
            all: false,
        }
    }
}

/// Summary of a `krs gc` sweep over `<target_dir>/krs/`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct GcReport {
    /// Cargo target directory that was swept.
    pub target_dir: PathBuf,
    /// Whether this sweep was a dry run.
    pub dry_run: bool,
    /// Marked collector directories kept.
    pub kept_collectors: usize,
    /// Marked collector directories removed (or eligible for removal under `--dry-run`).
    pub removed_collectors: usize,
    /// Legacy nested `<collector>/target/` subdirectories removed inside kept collector dirs.
    pub legacy_targets_removed: usize,
    /// Shared `target/krs/{collector-target,hook-modules}` directories removed under `--all`.
    pub shared_dirs_removed: usize,
    /// Total bytes reclaimed (or reclaimable under `--dry-run`).
    pub bytes_reclaimed: u64,
}

impl GcReport {
    /// Render a concise human-readable summary for stdout.
    #[must_use]
    pub fn render(&self) -> String {
        let mode = if self.dry_run { " (dry-run)" } else { "" };
        let verb = if self.dry_run {
            "would reclaim"
        } else {
            "reclaimed"
        };
        let mut out = String::new();
        let _ = writeln!(
            out,
            "krs gc{mode}: {}",
            self.target_dir.join("krs").display()
        );
        let _ = writeln!(
            out,
            "collectors: kept {}, removed {}",
            self.kept_collectors, self.removed_collectors
        );
        if self.legacy_targets_removed > 0 {
            let _ = writeln!(
                out,
                "legacy nested target/ directories removed: {}",
                self.legacy_targets_removed
            );
        }
        if self.shared_dirs_removed > 0 {
            let _ = writeln!(
                out,
                "shared krs directories removed: {}",
                self.shared_dirs_removed
            );
        }
        let _ = writeln!(out, "{verb}: {}", format_bytes(self.bytes_reclaimed));
        out
    }
}

/// Run `krs gc` for `request`, resolving the Cargo target directory via `--target-dir` or
/// `cargo metadata --no-deps`.
///
/// # Errors
///
/// Returns [`CommandError`] when `cargo metadata` fails or does not report a target directory.
pub fn execute_gc(request: &GcRequest) -> Result<GcReport, CommandError> {
    let target_dir = if let Some(dir) = &request.target_dir {
        dir.clone()
    } else {
        let metadata = cargo_metadata_no_deps(&request.manifest_path)?;
        let target = metadata.target_directory.as_deref().ok_or_else(|| {
            CommandError::InvalidMetadata(
                "Cargo metadata did not provide a target_directory".to_owned(),
            )
        })?;
        PathBuf::from(target)
    };
    Ok(execute_gc_at(&target_dir, request, SystemTime::now()))
}

/// Sweep `<target_dir>/krs/` at timestamp `now` according to `request`.
#[must_use]
pub fn execute_gc_at(target_dir: &Path, request: &GcRequest, now: SystemTime) -> GcReport {
    let mut report = GcReport {
        target_dir: target_dir.to_path_buf(),
        dry_run: request.dry_run,
        ..GcReport::default()
    };
    let krs_root = target_dir.join("krs");
    let collectors_root = krs_root.join("collectors");

    if let Ok(entries) = fs::read_dir(&collectors_root) {
        let mut collectors: Vec<(PathBuf, SystemTime)> = Vec::new();
        for entry in entries.flatten() {
            let path = entry.path();
            if !fs::symlink_metadata(&path).is_ok_and(|meta| meta.is_dir()) {
                continue;
            }
            // Safety invariant: never inspect or delete a directory lacking `.krs-collector`.
            if !is_krs_collector_dir(&path) {
                continue;
            }
            let mtime = collector_last_used(&path).unwrap_or(now);
            collectors.push((path, mtime));
        }
        collectors.sort_by(|left, right| right.1.cmp(&left.1).then_with(|| left.0.cmp(&right.0)));

        let max_age = request
            .older_than_days
            .map(|days| Duration::from_secs(days.saturating_mul(SECONDS_PER_DAY)));
        let keep_limit = if request.all {
            Some(0)
        } else if request.keep.is_some() {
            request.keep
        } else if max_age.is_some() {
            None
        } else {
            Some(DEFAULT_GC_KEEP)
        };

        for (rank, (dir, mtime)) in collectors.into_iter().enumerate() {
            let beyond_keep = keep_limit.is_some_and(|limit| rank >= limit);
            let expired = max_age.is_some_and(|limit| {
                now.duration_since(mtime)
                    .is_ok_and(|age| age > limit)
            });
            let remove_dir = request.all || beyond_keep || expired;
            if remove_dir {
                let bytes = dir_size(&dir);
                if remove_dir_if_present(&dir, request.dry_run) {
                    report.removed_collectors += 1;
                    report.bytes_reclaimed = report.bytes_reclaimed.saturating_add(bytes);
                } else {
                    report.kept_collectors += 1;
                }
            } else {
                report.kept_collectors += 1;
                // Even inside kept collector directories, reclaim legacy pre-shared-target
                // nested `target/` subdirectories.
                let legacy_target = dir.join("target");
                if fs::symlink_metadata(&legacy_target).is_ok_and(|meta| meta.is_dir()) {
                    let bytes = dir_size(&legacy_target);
                    if remove_dir_if_present(&legacy_target, request.dry_run) {
                        report.legacy_targets_removed += 1;
                        report.bytes_reclaimed = report.bytes_reclaimed.saturating_add(bytes);
                    }
                }
            }
        }
    }

    if request.all {
        for shared in ["collector-target", "hook-modules"] {
            let path = krs_root.join(shared);
            if fs::symlink_metadata(&path).is_ok_and(|meta| meta.is_dir()) {
                let bytes = dir_size(&path);
                if remove_dir_if_present(&path, request.dry_run) {
                    report.shared_dirs_removed += 1;
                    report.bytes_reclaimed = report.bytes_reclaimed.saturating_add(bytes);
                }
            }
        }
    }

    report
}

fn remove_dir_if_present(path: &Path, dry_run: bool) -> bool {
    if dry_run {
        return true;
    }
    match fs::remove_dir_all(path) {
        Ok(()) => true,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => true,
        Err(_) => false,
    }
}

fn dir_size(path: &Path) -> u64 {
    let Ok(meta) = fs::symlink_metadata(path) else {
        return 0;
    };
    if !meta.is_dir() {
        return meta.len();
    }
    let mut total = 0u64;
    if let Ok(entries) = fs::read_dir(path) {
        for entry in entries.flatten() {
            total = total.saturating_add(dir_size(&entry.path()));
        }
    }
    total
}

fn format_bytes(bytes: u64) -> String {
    const KIB: u64 = 1024;
    const MIB: u64 = 1024 * KIB;
    const GIB: u64 = 1024 * MIB;
    let scaled = |unit: u64, suffix: &str| {
        let whole = bytes / unit;
        let tenths = ((bytes % unit).saturating_mul(10)) / unit;
        format!("{whole}.{tenths} {suffix} ({bytes} B)")
    };
    if bytes >= GIB {
        scaled(GIB, "GiB")
    } else if bytes >= MIB {
        scaled(MIB, "MiB")
    } else if bytes >= KIB {
        scaled(KIB, "KiB")
    } else {
        format!("{bytes} B")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::command::collector::LAST_USED_FILE;
    use std::fs::OpenOptions;

    fn make_collector(
        root: &Path,
        name: &str,
        marked: bool,
        with_legacy_target: bool,
        age: Duration,
        now: SystemTime,
    ) -> PathBuf {
        let dir = root.join(name);
        fs::create_dir_all(&dir).unwrap();
        let mtime = now.checked_sub(age).unwrap();
        if marked {
            let marker = dir.join(crate::generate::COLLECTOR_MARKER_FILE);
            fs::write(&marker, crate::generate::COLLECTOR_MARKER).unwrap();
            OpenOptions::new()
                .write(true)
                .open(&marker)
                .unwrap()
                .set_modified(mtime)
                .unwrap();
        }
        let stamp = dir.join(LAST_USED_FILE);
        fs::write(&stamp, b"").unwrap();
        OpenOptions::new()
            .write(true)
            .open(&stamp)
            .unwrap()
            .set_modified(mtime)
            .unwrap();
        fs::write(dir.join("Cargo.toml"), b"[package]\nname = \"c\"\n").unwrap();
        if with_legacy_target {
            let nested = dir.join("target/debug");
            fs::create_dir_all(&nested).unwrap();
            fs::write(nested.join("artifact.rlib"), vec![b'x'; 2048]).unwrap();
        }
        dir
    }

    #[test]
    fn gc_dry_run_and_keep_remove_legacy_targets_and_ignore_unmarked() {
        let tmp = tempfile::tempdir().unwrap();
        let target_dir = tmp.path().join("target");
        let collectors_root = target_dir.join("krs/collectors");
        fs::create_dir_all(&collectors_root).unwrap();
        let now = SystemTime::now();

        let newest = make_collector(
            &collectors_root,
            "c0-newest",
            true,
            true,
            Duration::from_secs(60),
            now,
        );
        let second = make_collector(
            &collectors_root,
            "c1-second",
            true,
            true,
            Duration::from_secs(120),
            now,
        );
        let third = make_collector(
            &collectors_root,
            "c2-third",
            true,
            true,
            Duration::from_secs(180),
            now,
        );
        let fourth = make_collector(
            &collectors_root,
            "c3-fourth",
            true,
            false,
            Duration::from_secs(240),
            now,
        );
        let unmarked = make_collector(
            &collectors_root,
            "foreign-dir",
            false,
            true,
            Duration::from_secs(90 * SECONDS_PER_DAY),
            now,
        );

        let dry = execute_gc_at(
            &target_dir,
            &GcRequest {
                target_dir: Some(target_dir.clone()),
                dry_run: true,
                keep: Some(2),
                ..GcRequest::default()
            },
            now,
        );
        assert_eq!(dry.kept_collectors, 2);
        assert_eq!(dry.removed_collectors, 2);
        assert_eq!(dry.legacy_targets_removed, 2);
        assert!(dry.bytes_reclaimed >= 4096);
        assert!(dry.render().contains("(dry-run)"));
        // Dry run must delete nothing.
        assert!(newest.join("target").exists());
        assert!(second.join("target").exists());
        assert!(third.exists());
        assert!(fourth.exists());
        assert!(unmarked.exists());

        let live = execute_gc_at(
            &target_dir,
            &GcRequest {
                target_dir: Some(target_dir.clone()),
                dry_run: false,
                keep: Some(2),
                ..GcRequest::default()
            },
            now,
        );
        assert_eq!(live.kept_collectors, 2);
        assert_eq!(live.removed_collectors, 2);
        assert_eq!(live.legacy_targets_removed, 2);
        assert_eq!(live.bytes_reclaimed, dry.bytes_reclaimed);
        assert!(newest.exists());
        assert!(!newest.join("target").exists(), "legacy target/ must be removed");
        assert!(second.exists());
        assert!(!second.join("target").exists(), "legacy target/ must be removed");
        assert!(!third.exists());
        assert!(!fourth.exists());
        assert!(unmarked.exists(), "unmarked dir must never be touched");
        assert!(
            unmarked.join("target").exists(),
            "unmarked dir contents must never be touched"
        );
    }

    #[test]
    fn gc_older_than_and_all_remove_shared_targets() {
        let tmp = tempfile::tempdir().unwrap();
        let target_dir = tmp.path().join("target");
        let collectors_root = target_dir.join("krs/collectors");
        let shared_target = target_dir.join("krs/collector-target");
        let hook_modules = target_dir.join("krs/hook-modules");
        fs::create_dir_all(&collectors_root).unwrap();
        fs::create_dir_all(&shared_target).unwrap();
        fs::create_dir_all(&hook_modules).unwrap();
        fs::write(shared_target.join("deps.rlib"), vec![b'a'; 1024]).unwrap();
        fs::write(hook_modules.join("hook.so"), vec![b'b'; 512]).unwrap();

        let now = SystemTime::now();
        let recent = make_collector(
            &collectors_root,
            "recent",
            true,
            false,
            Duration::from_secs(2 * SECONDS_PER_DAY),
            now,
        );
        let old = make_collector(
            &collectors_root,
            "old",
            true,
            false,
            Duration::from_secs(20 * SECONDS_PER_DAY),
            now,
        );

        let aged = execute_gc_at(
            &target_dir,
            &GcRequest {
                target_dir: Some(target_dir.clone()),
                older_than_days: Some(14),
                ..GcRequest::default()
            },
            now,
        );
        assert_eq!(aged.kept_collectors, 1);
        assert_eq!(aged.removed_collectors, 1);
        assert_eq!(aged.shared_dirs_removed, 0);
        assert!(recent.exists());
        assert!(!old.exists());
        assert!(shared_target.exists());
        assert!(hook_modules.exists());

        let all = execute_gc_at(
            &target_dir,
            &GcRequest {
                target_dir: Some(target_dir.clone()),
                all: true,
                ..GcRequest::default()
            },
            now,
        );
        assert_eq!(all.kept_collectors, 0);
        assert_eq!(all.removed_collectors, 1);
        assert_eq!(all.shared_dirs_removed, 2);
        assert!(!recent.exists());
        assert!(!shared_target.exists());
        assert!(!hook_modules.exists());
    }
}
