//! Regression tests for:
//! 1. Prompt 23: Read-only `krs` commands (`krs check`) never mutate a workspace's tracked
//!    `Cargo.lock` (bytes and mtime untouched), even when `.cargo/config.toml` applies `[patch]`
//!    overrides to git dependencies.
//! 2. Prompt 27: Generated collector manifests emit `[patch.*]` entries redirecting git/registry
//!    `krs` dependencies onto the installed KRS checkout so no workspace `.cargo/config.toml`
//!    `[patch]` is needed, and conflicting local `path` dependencies fail fast with
//!    `krs::plan::facade-mismatch`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, SystemTime};

use krs_test_support::{fixture_build_env, krs_command, shared_fixture_target, temp_dir};
use serde_json::Value;

const MINIMAL_LIB: &str = r#"use k::KResult;
use k::Term;
use k::builtin::{Int, KSequence};

k::sorts! {
    Prog: k::KItem;
}

#[k::constructors(sort = Prog, result = KResult)]
pub enum ProgSyntax {
    #[k::syntax("step ( {n} , {delta} )")]
    Step { n: Int, delta: Int },
    #[k::syntax("yield ( {n} )")]
    Yield { n: Int },
    #[k::syntax("done ( {n} )")]
    Done { n: Int },
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
    #[k::cell(name = "acc")]
    pub acc: Int,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] program: Prog) -> Self {
        Self {
            k: k::k![program],
            acc: 0,
        }
    }
}

k::rules! {
    for Machine;
    use ProgSyntax::*;

    apply_step: { k: [Step { n, delta }, ..], acc: a } => {
        k: [Yield { n: n + delta }, ..],
        acc: a + n + delta,
    };

    finish_yield: { k: [Yield { n }, ..], acc: a } => {
        k: [Done { n: n + a }, ..],
        acc: a,
    };
}
"#;

fn real_krs_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../krs")
        .canonicalize()
        .expect("installed krs crate exists")
}

/// Creates a minimal local git repository containing a stub `krs` package (with no macros or
/// external dependencies) and returns `(file_url, commit_sha)`.
fn init_stub_krs_git_repo(repo_dir: &Path) -> (String, String) {
    fs::create_dir_all(repo_dir.join("src")).unwrap();
    fs::write(
        repo_dir.join("Cargo.toml"),
        r#"[package]
name = "krs"
version = "0.1.0"
edition = "2024"
publish = false

[features]
default = ["inventory"]
inventory = []
"#,
    )
    .unwrap();
    fs::write(
        repo_dir.join("src/lib.rs"),
        "// Stub krs crate in a local git test fixture.\n",
    )
    .unwrap();

    let git = |args: &[&str]| {
        let output = Command::new("git")
            .current_dir(repo_dir)
            .args(args)
            .output()
            .expect("git runs");
        assert!(
            output.status.success(),
            "git {args:?} failed:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        output
    };
    git(&["-c", "init.defaultBranch=main", "init"]);
    git(&["add", "."]);
    git(&[
        "-c",
        "user.name=KRS Test",
        "-c",
        "user.email=krs-test@example.com",
        "-c",
        "commit.gpgsign=false",
        "commit",
        "-m",
        "init stub krs",
    ]);
    let head = git(&["rev-parse", "HEAD"]);
    let sha = String::from_utf8(head.stdout).unwrap().trim().to_owned();
    let canonical = repo_dir.canonicalize().unwrap();
    (format!("file://{}", canonical.display()), sha)
}

fn krs_cmd(target: &Path, cwd: &Path) -> Command {
    let mut command = krs_command(env!("CARGO_BIN_EXE_krs"));
    fixture_build_env(&mut command, target);
    command.current_dir(cwd);
    command
}

#[test]
fn krs_check_leaves_tracked_cargo_lock_bytes_and_mtime_untouched_with_patch_config() {
    let target = shared_fixture_target();
    let dir = temp_dir();
    let root = dir.path();

    let (git_url, commit_sha) = init_stub_krs_git_repo(&root.join("fake-krs"));
    let ws = root.join("workspace");
    fs::create_dir_all(ws.join("src")).unwrap();
    fs::create_dir_all(ws.join(".cargo")).unwrap();

    let git_url_toml = serde_json::to_string(&git_url).unwrap();
    let real_krs_toml = serde_json::to_string(real_krs_dir().to_str().unwrap()).unwrap();

    fs::write(
        ws.join("Cargo.toml"),
        format!(
            r#"[package]
name = "lockfile_check_lang"
version = "0.1.0"
edition = "2024"
publish = false

[dependencies]
k = {{ package = "krs", git = {git_url_toml} }}

[package.metadata.krs]
k-namespace = "ORG-KRS-LOCKFILE-CHECK"

[package.metadata.krs.definitions.main]
"#
        ),
    )
    .unwrap();
    fs::write(ws.join("src/lib.rs"), MINIMAL_LIB).unwrap();

    // Workspace `.cargo/config.toml` patches the git dependency onto the local checkout.
    // Without `CARGO_RESOLVER_LOCKFILE_PATH` isolation, `cargo metadata` rewrites `Cargo.lock`,
    // stripping `source = "git+..."` from the tracked lockfile.
    fs::write(
        ws.join(".cargo/config.toml"),
        format!(
            "[patch.{git_url_toml}]\nkrs = {{ path = {real_krs_toml} }}\n"
        ),
    )
    .unwrap();

    let lock_path = ws.join("Cargo.lock");
    let tracked_lock = format!(
        r#"# This file is automatically @generated by Cargo.
# It is not intended for manual editing.
version = 4

[[package]]
name = "krs"
version = "0.1.0"
source = "git+{git_url}#{commit_sha}"

[[package]]
name = "lockfile_check_lang"
version = "0.1.0"
dependencies = [
 "krs",
]
"#
    );
    fs::write(&lock_path, &tracked_lock).unwrap();
    let old_mtime = SystemTime::UNIX_EPOCH + Duration::from_secs(1_700_000_000);
    fs::OpenOptions::new()
        .write(true)
        .open(&lock_path)
        .unwrap()
        .set_modified(old_mtime)
        .unwrap();

    let manifest = ws.join("Cargo.toml");
    let output = krs_cmd(target.path(), &ws)
        .args([
            "check",
            "--manifest-path",
            manifest.to_str().unwrap(),
            "--package",
            "lockfile_check_lang",
            "--definition",
            "main",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "krs check failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    assert_eq!(
        fs::read_to_string(&lock_path).unwrap(),
        tracked_lock,
        "tracked Cargo.lock bytes were mutated by read-only krs check"
    );
    assert_eq!(
        fs::metadata(&lock_path).unwrap().modified().unwrap(),
        old_mtime,
        "tracked Cargo.lock mtime was modified by read-only krs check"
    );
}

#[test]
fn collector_manifest_patches_git_krs_dependency_without_workspace_cargo_config() {
    let target = shared_fixture_target();
    let dir = temp_dir();
    let root = dir.path();

    let (git_url, _commit_sha) = init_stub_krs_git_repo(&root.join("fake-krs"));
    let ws = root.join("workspace");
    fs::create_dir_all(ws.join("src")).unwrap();

    let git_url_toml = serde_json::to_string(&git_url).unwrap();
    fs::write(
        ws.join("Cargo.toml"),
        format!(
            r#"[package]
name = "git_patched_lang"
version = "0.1.0"
edition = "2024"
publish = false

[dependencies]
k = {{ package = "krs", git = {git_url_toml} }}

[package.metadata.krs]
k-namespace = "ORG-KRS-GIT-PATCHED"

[package.metadata.krs.definitions.main]
"#
        ),
    )
    .unwrap();
    fs::write(ws.join("src/lib.rs"), MINIMAL_LIB).unwrap();

    // No `.cargo/config.toml` and no `Cargo.lock` in the workspace: the generated collector must
    // patch the git `krs` dependency onto the installed checkout by itself (and compiling against
    // the empty stub `krs` in `fake-krs` would fail immediately without the generated `[patch]`).
    let manifest = ws.join("Cargo.toml");
    let output = krs_cmd(target.path(), &ws)
        .args([
            "check",
            "--manifest-path",
            manifest.to_str().unwrap(),
            "--package",
            "git_patched_lang",
            "--definition",
            "main",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "krs check failed without workspace .cargo/config.toml patch:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let ws_canonical = ws.canonicalize().unwrap();
    let collector_manifest = fs::read_dir(target.path().join("krs/collectors"))
        .unwrap()
        .filter_map(Result::ok)
        .filter_map(|entry| fs::read_to_string(entry.path().join("Cargo.toml")).ok())
        .find(|text| {
            text.contains("git_patched_lang")
                && (text.contains(ws.to_str().unwrap())
                    || text.contains(ws_canonical.to_str().unwrap()))
        })
        .expect("collector manifest for git_patched_lang must exist");
    assert!(
        collector_manifest.contains(&format!("\n[patch.{git_url_toml}]\nkrs = {{ path = ")),
        "expected self-contained [patch] in generated collector manifest:\n{collector_manifest}"
    );
    assert!(
        !ws.join("Cargo.lock").exists(),
        "read-only krs check must not create a new Cargo.lock in the workspace"
    );
}

#[test]
fn conflicting_local_path_krs_dependency_reports_facade_mismatch() {
    let target = shared_fixture_target();
    let dir = temp_dir();
    let root = dir.path();

    let other_krs = root.join("other-krs");
    fs::create_dir_all(other_krs.join("src")).unwrap();
    fs::write(
        other_krs.join("Cargo.toml"),
        r#"[package]
name = "krs"
version = "0.1.0"
edition = "2024"
publish = false

[features]
default = ["inventory"]
inventory = []
"#,
    )
    .unwrap();
    fs::write(other_krs.join("src/lib.rs"), "// other checkout\n").unwrap();

    let ws = root.join("workspace");
    fs::create_dir_all(ws.join("src")).unwrap();
    fs::write(
        ws.join("Cargo.toml"),
        r#"[package]
name = "path_mismatch_lang"
version = "0.1.0"
edition = "2024"
publish = false

[dependencies]
k = { package = "krs", path = "../other-krs" }

[package.metadata.krs]
k-namespace = "ORG-KRS-PATH-MISMATCH"

[package.metadata.krs.definitions.main]
"#,
    )
    .unwrap();
    fs::write(ws.join("src/lib.rs"), MINIMAL_LIB).unwrap();

    let manifest = ws.join("Cargo.toml");
    let output = krs_cmd(target.path(), &ws)
        .args([
            "check",
            "--manifest-path",
            manifest.to_str().unwrap(),
            "--package",
            "path_mismatch_lang",
            "--definition",
            "main",
            "--message-format",
            "json",
        ])
        .output()
        .unwrap();
    assert!(
        !output.status.success(),
        "expected facade-mismatch failure, got success"
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    let diagnostics: Vec<Value> = stderr
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .collect();
    let mismatch = diagnostics
        .iter()
        .find(|diag| diag["code"] == "krs::plan::facade-mismatch")
        .unwrap_or_else(|| {
            panic!("expected krs::plan::facade-mismatch diagnostic in stderr:\n{stderr}")
        });
    let message = mismatch["message"].as_str().unwrap_or_default();
    let other_manifest = other_krs.join("Cargo.toml").canonicalize().unwrap();
    let real_manifest = real_krs_dir().join("Cargo.toml").canonicalize().unwrap();
    assert!(
        message.contains(&other_manifest.display().to_string()),
        "expected conflicting manifest path in message:\n{message}"
    );
    assert!(
        message.contains(&real_manifest.display().to_string()),
        "expected installed krs manifest path in message:\n{message}"
    );
}
