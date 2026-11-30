//! Writes kink-flow's evaluation description to `$OUT_DIR/evaluation.json`, which
//! `crate::evaluation` embeds and digests into the evaluation identity that keys every store
//! (README, "The cache directory").
//!
//! A stored record is a function of its key's inputs and of the code that computed it. The
//! description names that code and nothing else of the build:
//! - every workspace crate kink-flow is built from, read from `cargo metadata` (the normal and
//!   build dependencies of kink-flow, transitively, for this target; dev-dependencies are not
//!   linked): for each, its version, its resolved features and a digest of its directory's files
//!   (sources, `build.rs`, the manifest, and the data it embeds or generates from, such as
//!   k-rust's `builtin` and `cparser`), leaving out `tests`, `examples`, `benches`,
//!   `proptest-regressions`, dot files and the README, license and notice files at its root;
//! - the files outside those directories k-rust-backend's build script generates its registry
//!   table from (`kcore/open-points.toml` and each entry file a row names; `build/registry.rs`),
//!   and the table itself;
//! - of kink-flow itself, only the files `src/evaluation/modules.rs` classifies as outcome (and
//!   any file under `src` it does not name), the build script, the manifest and `reference`;
//! - for every crates.io (or other registry or git) package in the same closure, its name,
//!   version, source and `Cargo.lock` checksum;
//! - the compiler (`rustc -vV`), cargo (`cargo -V`), the target and every `CARGO_CFG_*` value Cargo gives a build
//!   script (debug assertions, panic strategy, target features), the profile and optimization
//!   level, the encoded `RUSTFLAGS`, kink-flow's enabled features and the workspace's `[profile]`
//!   table (whose overrides set overflow checks and other crates' levels).
//!
//! What it does not name: the executable's bytes, so a rebuild that changes only presentation
//! code, tests or other crates keeps every record. The Z3 build stays in each key's solver value,
//! as before. Nor the features each linked crate was compiled with: one `cargo` invocation
//! unifies them across the packages it builds, which a build script cannot see, so the
//! `features` recorded per crate are only `cargo metadata`'s resolution of the workspace, and
//! the identity reads the compiled feature set at run time instead (`crate::evaluation`,
//! "Features").
//!
//! When the description cannot be made (no `cargo metadata`, a layout it does not expect), it is
//! `{"unverified": reason}` and the identity is unknown, so every store recomputes and writes
//! nothing, as when the executable could not be read before.
//!
//! Every hashed file and every hashed directory is a `rerun-if-changed` trigger, as are
//! `Cargo.lock` and the workspace manifest.

#[path = "src/evaluation/modules.rs"]
#[allow(dead_code)]
mod modules;

#[path = "../../../crates/k-rust-backend/build/registry.rs"]
#[allow(dead_code)]
mod registry;

use serde_json::{Map, Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo sets OUT_DIR"));
    let description = match describe() {
        Ok(description) => description,
        Err(reason) => {
            println!("cargo::warning=kink-flow's evaluation identity is unverified: {reason}");
            json!({ "unverified": reason })
        }
    };
    let text = serde_json::to_string_pretty(&description).expect("a JSON value prints");
    fs::write(out.join("evaluation.json"), text).expect("OUT_DIR is writable");
}

fn var(name: &str) -> Result<String, String> {
    env::var(name).map_err(|e| format!("{name}: {e}"))
}

/// A 128-bit FNV-1a digest of each file's path relative to `root` (with `/` separators), its
/// length and its bytes, in hexadecimal (as k-rust's `build/source_digest.rs`): it tells
/// different sources apart; the identity is the SHA-256 of the description that holds it.
fn files_digest(root: &Path, files: &[PathBuf]) -> String {
    let mut parts = Vec::new();
    for file in files {
        parts.push(relative(root, file).into_bytes());
        parts.push(fs::read(file).unwrap_or_default());
    }
    fnv(&parts)
}

/// The 128-bit FNV-1a digest of each part's length and bytes, in hexadecimal.
fn fnv(parts: &[Vec<u8>]) -> String {
    const OFFSET: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
    const PRIME: u128 = 0x0000_0000_0100_0000_0000_0000_0000_013b;
    let mut hash = OFFSET;
    let mut feed = |bytes: &[u8]| {
        for &byte in bytes {
            hash ^= u128::from(byte);
            hash = hash.wrapping_mul(PRIME);
        }
    };
    for part in parts {
        feed(&(part.len() as u64).to_le_bytes());
        feed(part);
    }
    format!("{hash:032x}")
}

fn relative(root: &Path, file: &Path) -> String {
    file.strip_prefix(root)
        .unwrap_or(file)
        .components()
        .map(|component| component.as_os_str().to_string_lossy())
        .collect::<Vec<_>>()
        .join("/")
}

/// Every regular, non-dot file under `directory`, recursively; symbolic links are not followed.
fn files_under(directory: &Path, files: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(directory) else {
        return;
    };
    for entry in entries.flatten() {
        if entry.file_name().to_string_lossy().starts_with('.') {
            continue;
        }
        let path = entry.path();
        match fs::symlink_metadata(&path) {
            Ok(metadata) if metadata.is_dir() => files_under(&path, files),
            Ok(metadata) if metadata.is_file() => files.push(path),
            _ => {}
        }
    }
}

/// The top-level entries of a crate directory that are hashed: all but the test, example and
/// bench directories, dot files, `target`, and the README, license and notice files.
fn crate_entries(directory: &Path) -> Vec<PathBuf> {
    const SKIPPED_DIRECTORIES: [&str; 5] = [
        "tests",
        "examples",
        "benches",
        "proptest-regressions",
        "target",
    ];
    const SKIPPED_PREFIXES: [&str; 4] = ["README", "LICENSE", "NOTICE", "CHANGELOG"];
    let mut entries: Vec<PathBuf> = fs::read_dir(directory)
        .into_iter()
        .flatten()
        .flatten()
        .filter(|entry| {
            let name = entry.file_name().to_string_lossy().into_owned();
            let is_dir = entry.file_type().is_ok_and(|kind| kind.is_dir());
            !name.starts_with('.')
                && !(is_dir && SKIPPED_DIRECTORIES.contains(&name.as_str()))
                && !(!is_dir && SKIPPED_PREFIXES.iter().any(|p| name.starts_with(p)))
        })
        .map(|entry| entry.path())
        .collect();
    entries.sort();
    entries
}

fn trigger(path: &Path) {
    println!("cargo::rerun-if-changed={}", path.display());
}

fn describe() -> Result<Value, String> {
    let manifest_dir = PathBuf::from(var("CARGO_MANIFEST_DIR")?);
    let target = var("TARGET")?;
    let metadata = Command::new(var("CARGO")?)
        .args(["metadata", "--format-version", "1", "--locked", "--offline"])
        .args(["--filter-platform", &target, "--manifest-path"])
        .arg(manifest_dir.join("Cargo.toml"))
        .output()
        .map_err(|e| format!("cargo metadata: {e}"))?;
    if !metadata.status.success() {
        return Err(format!(
            "cargo metadata: {}",
            String::from_utf8_lossy(&metadata.stderr).trim()
        ));
    }
    let metadata: Value = serde_json::from_slice(&metadata.stdout)
        .map_err(|e| format!("cargo metadata's output: {e}"))?;
    let workspace = PathBuf::from(
        metadata["workspace_root"]
            .as_str()
            .ok_or("cargo metadata names no workspace root")?,
    );
    let packages: BTreeMap<&str, &Value> = metadata["packages"]
        .as_array()
        .ok_or("cargo metadata lists no packages")?
        .iter()
        .filter_map(|package| Some((package["id"].as_str()?, package)))
        .collect();
    let nodes: BTreeMap<&str, &Value> = metadata["resolve"]["nodes"]
        .as_array()
        .ok_or("cargo metadata has no resolve")?
        .iter()
        .filter_map(|node| Some((node["id"].as_str()?, node)))
        .collect();
    let own_manifest = manifest_dir.join("Cargo.toml");
    let root = packages
        .iter()
        .find(|(_, package)| {
            package["manifest_path"]
                .as_str()
                .is_some_and(|path| Path::new(path) == own_manifest)
        })
        .map(|(id, _)| *id)
        .ok_or("cargo metadata does not list kink-flow")?;
    // The closure over normal and build edges.
    let mut closure = BTreeSet::from([root]);
    let mut pending = vec![root];
    while let Some(id) = pending.pop() {
        let node = nodes
            .get(id)
            .ok_or_else(|| format!("no resolve node {id}"))?;
        for dep in node["deps"].as_array().into_iter().flatten() {
            let linked = dep["dep_kinds"]
                .as_array()
                .into_iter()
                .flatten()
                .any(|kind| kind["kind"].as_str() != Some("dev"));
            if let Some(pkg) = dep["pkg"].as_str()
                && linked
                && closure.insert(pkg)
            {
                pending.push(pkg);
            }
        }
    }
    let lock_path = workspace.join("Cargo.lock");
    trigger(&lock_path);
    let lock: toml::Table = fs::read_to_string(&lock_path)
        .map_err(|e| format!("{}: {e}", lock_path.display()))?
        .parse()
        .map_err(|e| format!("{}: {e}", lock_path.display()))?;
    let checksums: BTreeMap<(String, String, String), String> = lock
        .get("package")
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|package| {
            let field = |name: &str| package.get(name)?.as_str().map(str::to_owned);
            Some((
                (field("name")?, field("version")?, field("source")?),
                field("checksum").unwrap_or_default(),
            ))
        })
        .collect();
    let mut crates = Vec::new();
    let mut registry_packages = Vec::new();
    let mut backend = None;
    for id in &closure {
        let package = packages[id];
        let name = package["name"].as_str().unwrap_or_default();
        let version = package["version"].as_str().unwrap_or_default();
        let features = nodes
            .get(id)
            .map_or(Value::Null, |node| node["features"].clone());
        if let Some(source) = package["source"].as_str() {
            let checksum = checksums
                .get(&(name.to_owned(), version.to_owned(), source.to_owned()))
                .cloned()
                .unwrap_or_default();
            registry_packages.push(json!({
                "name": name, "version": version, "source": source,
                "checksum": checksum, "features": features,
            }));
            continue;
        }
        if *id == root {
            continue;
        }
        let directory = Path::new(package["manifest_path"].as_str().unwrap_or_default())
            .parent()
            .ok_or_else(|| format!("{name} has no directory"))?
            .to_path_buf();
        if name == "k-rust-backend" {
            backend = Some(directory.clone());
        }
        let mut files = Vec::new();
        for entry in crate_entries(&directory) {
            trigger(&entry);
            if entry.is_dir() {
                files_under(&entry, &mut files);
            } else {
                files.push(entry);
            }
        }
        files.sort();
        crates.push(json!({
            "name": name,
            "version": version,
            "path": relative(&workspace, &directory),
            "features": features,
            "files": files.len(),
            "digest": files_digest(&workspace, &files),
        }));
    }
    let generated = match backend {
        None => Value::Null,
        Some(_) => {
            let table = registry::parameters(&workspace);
            for input in &table.inputs {
                trigger(input);
            }
            let text = table
                .text
                .map_err(|e| format!("k-rust-backend's registry table: {e}"))?;
            let mut inputs = table.inputs.clone();
            inputs.sort();
            inputs.dedup();
            json!({
                "registry_inputs": files_digest(&workspace, &inputs),
                "registry_table": fnv(&[text.into_bytes()]),
            })
        }
    };
    Ok(json!({
        "schema": "kink-flow/evaluation-description/v1",
        "crates": crates,
        "generated": generated,
        "kink_flow": own(&manifest_dir, &workspace)?,
        "registry_packages": registry_packages,
        "build": build_settings(&workspace)?,
    }))
}

/// kink-flow's own part: its outcome files (and any file under `src` the table does not name),
/// each with its digest, and its build script, manifest and `reference` data.
fn own(manifest_dir: &Path, workspace: &Path) -> Result<Value, String> {
    let src = manifest_dir.join("src");
    trigger(&src);
    let mut present = Vec::new();
    files_under(&src, &mut present);
    let skipped: BTreeSet<PathBuf> = modules::MODULES
        .iter()
        .filter(|(_, class)| *class != modules::Class::Outcome)
        .map(|(path, _)| manifest_dir.join(path))
        .collect();
    let mut files: Vec<PathBuf> = present
        .into_iter()
        .filter(|file| !skipped.contains(file))
        .collect();
    let reference = manifest_dir.join("reference");
    trigger(&reference);
    files_under(&reference, &mut files);
    for name in ["build.rs", "Cargo.toml"] {
        let file = manifest_dir.join(name);
        trigger(&file);
        files.push(file);
    }
    files.sort();
    let digests: Map<String, Value> = files
        .iter()
        .map(|file| {
            (
                relative(manifest_dir, file),
                json!(files_digest(workspace, std::slice::from_ref(file))),
            )
        })
        .collect();
    let mut features: Vec<String> = env::vars()
        .filter_map(|(name, _)| name.strip_prefix("CARGO_FEATURE_").map(str::to_owned))
        .collect();
    features.sort();
    Ok(json!({ "files": digests, "features": features }))
}

/// The compiler, the target, the profile and the flags.
fn build_settings(workspace: &Path) -> Result<Value, String> {
    let rustc = Command::new(var("RUSTC")?)
        .arg("-vV")
        .output()
        .map_err(|e| format!("rustc -vV: {e}"))?;
    if !rustc.status.success() {
        return Err("rustc -vV failed".to_owned());
    }
    let cargo = Command::new(var("CARGO")?)
        .arg("-V")
        .output()
        .map_err(|e| format!("cargo -V: {e}"))?;
    if !cargo.status.success() {
        return Err("cargo -V failed".to_owned());
    }
    let cfg: BTreeMap<String, String> = env::vars()
        .filter(|(name, _)| name.starts_with("CARGO_CFG_"))
        .collect();
    let workspace_manifest = workspace.join("Cargo.toml");
    trigger(&workspace_manifest);
    let profiles = fs::read_to_string(&workspace_manifest)
        .map_err(|e| format!("{}: {e}", workspace_manifest.display()))?
        .parse::<toml::Table>()
        .map_err(|e| format!("{}: {e}", workspace_manifest.display()))?
        .get("profile")
        .map(|profile| profile.to_string())
        .unwrap_or_default();
    Ok(json!({
        "rustc": String::from_utf8_lossy(&rustc.stdout).trim(),
        "cargo": String::from_utf8_lossy(&cargo.stdout).trim(),
        "target": var("TARGET")?,
        "profile": var("PROFILE")?,
        "opt_level": var("OPT_LEVEL")?,
        "cfg": cfg,
        "rustflags": env::var("CARGO_ENCODED_RUSTFLAGS").unwrap_or_default(),
        "workspace_profiles": profiles,
    }))
}
