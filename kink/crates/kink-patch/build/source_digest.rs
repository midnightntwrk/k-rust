//! The source digest of a k-rust checkout as kink's test binaries see it: the files a kink test
//! binary is compiled from, read from the disk (committed or not). kink-patch's build script
//! computes it over the tree it builds in (when `KINK_BUILD_SOURCE_DIGEST` is set) and
//! `kink_patch::repo` computes it again over `KINK_REPO_ROOT`, so a test binary refuses to read a
//! tree it was not built from. Included with `#[path]` by both; std only, since a build script and
//! a library of kink-patch share no dependency but std.
//!
//! The hashed set ([`source_files`]), every path relative to the checkout's root:
//! - `Cargo.toml`, `Cargo.lock` and `.cargo/config.toml` (the workspace, the resolved
//!   dependencies, the build environment);
//! - every crate directory of `kink/crates/` (a directory with a `Cargo.toml`) and every crate
//!   [`LINKED_CRATES`] names (the crates outside kink that kink is built from; not all of
//!   `crates/`, whose napi and wasm packages hold ignored build outputs a lived-in checkout has and
//!   a fresh one has not): every file under it except its `tests`, `examples`, `benches` and
//!   `proptest-regressions` directories, its README, license, notice and changelog files, and
//!   any dot file, `target` or `node_modules` at any depth. That is each crate's sources, build
//!   script, manifest and the data its sources embed (k-rust's `builtin` and `cparser`,
//!   kink-flow's `reference`);
//! - of the kink crates also every `.rs` file under `tests`: the test binaries' own sources;
//! - every `.rs` file under `kink/testdata` (the support modules kink's tests include with
//!   `#[path]`);
//! - `kcore/open-points.toml` and every `entry.toml` under `krs/semantics/kore/texts`: the inputs
//!   k-rust-backend's build script generates its registry table from (a superset of them, read
//!   without parsing the registry, which would need a TOML parser kink-patch does not have).
//!
//! A test that embeds a file with `include_str!`/`include_bytes!` may do so only for a file of
//! this set; every other repository file a kink test reads is read at run time from
//! `kink_patch::repo::repo_root()`.
//!
//! The digest is a 128-bit FNV-1a, as k-rust's `build/source_digest.rs`: of each file's relative
//! path (with `/` separators) and its bytes, each preceded by its length, in path order. It tells
//! two sources apart; it is not a cryptographic commitment.

use std::{
    fs,
    path::{Path, PathBuf},
};

/// The variable that makes kink-patch's build script compute the digest. Without it the build
/// records no digest (the script then reruns only when the variable or the script changes, so an
/// edit of a test does not rebuild every kink crate), and `KINK_REPO_ROOT` is refused.
pub const BUILD_VARIABLE: &str = "KINK_BUILD_SOURCE_DIGEST";

/// The crate directories outside `kink/crates/` that a kink crate is built from: the path
/// dependencies of the kink crates (normal, build and dev) and theirs (normal and build),
/// transitively, optional ones included. kink-campaign's `identity` test checks the list is exactly
/// that closure.
pub const LINKED_CRATES: &[&str] = &[
    "crates/k-rust",
    "crates/k-rust-backend",
    "crates/k-rust-domain",
    "crates/k-rust-fuzz",
    "crates/k-rust-hook-validate",
    "crates/k-rust-hook-wasmtime",
    "crates/k-rust-hooks",
    "crates/k-rust-hooks-abi",
    "crates/k-rust-hooks-krypto",
    "crates/k-rust-kore",
    "crates/k-rust-regex",
    "krs/crates/krs-unparse",
];

/// The directories of a crate that are not hashed whole (`tests` is hashed for its `.rs` files
/// in a kink crate).
const SKIPPED_DIRECTORIES: [&str; 4] = ["tests", "examples", "benches", "proptest-regressions"];

/// The top-level files of a crate that are not hashed.
const SKIPPED_PREFIXES: [&str; 4] = ["README", "LICENSE", "NOTICE", "CHANGELOG"];

/// The files of the hashed set and the build script's `rerun-if-changed` triggers: the root files
/// (present or not), every hashed file, and each directory hashed whole (a crate's `src`, a kink
/// crate's `tests`), so a file added there reruns it. A crate added to `crates/` changes
/// `Cargo.lock`; an `entry.toml` added to the corpus without a registry row reruns nothing, and the
/// digest of the tree then differs from the build's until the next build (a refusal, never a
/// false pass).
pub struct Sources {
    pub files: Vec<PathBuf>,
    pub watched: Vec<PathBuf>,
}

/// The hashed set of the checkout at `root` (module documentation), sorted by relative path. It
/// fails when `root` has no `Cargo.toml`, `crates` or `kink/crates`.
pub fn source_files(root: &Path) -> Result<Sources, String> {
    for required in ["Cargo.toml", "crates", "kink/crates"] {
        if !root.join(required).exists() {
            return Err(format!(
                "{} is not a k-rust checkout: it has no {required}",
                root.display()
            ));
        }
    }
    let mut sources = Sources {
        files: Vec::new(),
        watched: Vec::new(),
    };
    for file in [
        "Cargo.toml",
        "Cargo.lock",
        ".cargo/config.toml",
        "kcore/open-points.toml",
    ] {
        let path = root.join(file);
        sources.watched.push(path.clone());
        if path.is_file() {
            sources.files.push(path);
        }
    }
    let mut crates = Vec::new();
    crates.extend(subdirectories(&root.join("kink/crates")));
    crates.extend(LINKED_CRATES.iter().map(|path| root.join(path)));
    for directory in crates {
        if !directory.join("Cargo.toml").is_file() {
            continue;
        }
        for entry in entries(&directory) {
            let name = file_name(&entry);
            if entry.is_dir() {
                if SKIPPED_DIRECTORIES.contains(&name.as_str()) || skipped(&name) {
                    continue;
                }
                sources.watched.push(entry.clone());
                files_under(&entry, &mut sources.files, |_| true);
            } else if entry.is_file()
                && !skipped(&name)
                && !SKIPPED_PREFIXES
                    .iter()
                    .any(|prefix| name.starts_with(prefix))
            {
                sources.files.push(entry);
            }
        }
        if directory
            .parent()
            .is_some_and(|parent| parent.ends_with("kink/crates"))
        {
            let tests = directory.join("tests");
            sources.watched.push(tests.clone());
            files_under(&tests, &mut sources.files, is_rust);
        }
    }
    files_under(&root.join("kink/testdata"), &mut sources.files, is_rust);
    for entry in subdirectories(&root.join("krs/semantics/kore/texts")) {
        let file = entry.join("entry.toml");
        if file.is_file() {
            sources.files.push(file);
        }
    }
    sources.files.sort_by_key(|file| relative(root, file));
    sources.files.dedup();
    sources.watched.extend(sources.files.iter().cloned());
    Ok(sources)
}

/// The digest of the hashed set of the checkout at `root`, in hexadecimal.
pub fn source_digest(root: &Path) -> Result<String, String> {
    digest_of(root, &source_files(root)?)
}

/// The digest of `sources`, the hashed set of the checkout at `root`.
pub fn digest_of(root: &Path, sources: &Sources) -> Result<String, String> {
    let mut hash = Fnv::new();
    for file in &sources.files {
        let bytes = fs::read(file).map_err(|error| format!("{}: {error}", file.display()))?;
        hash.part(relative(root, file).as_bytes());
        hash.part(&bytes);
    }
    Ok(hash.hex())
}

struct Fnv(u128);

impl Fnv {
    const OFFSET: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
    const PRIME: u128 = 0x0000_0000_0100_0000_0000_0000_0000_013b;

    fn new() -> Self {
        Self(Self::OFFSET)
    }

    fn feed(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 ^= u128::from(byte);
            self.0 = self.0.wrapping_mul(Self::PRIME);
        }
    }

    fn part(&mut self, bytes: &[u8]) {
        self.feed(&(bytes.len() as u64).to_le_bytes());
        self.feed(bytes);
    }

    fn hex(&self) -> String {
        format!("{:032x}", self.0)
    }
}

/// Whether a name is left out at any depth: a dot file, a `target` or a `node_modules`.
fn skipped(name: &str) -> bool {
    name.starts_with('.') || name == "target" || name == "node_modules"
}

fn is_rust(path: &Path) -> bool {
    path.extension().is_some_and(|extension| extension == "rs")
}

fn file_name(path: &Path) -> String {
    path.file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_default()
}

/// The entries of a directory, sorted; none when it cannot be read.
fn entries(directory: &Path) -> Vec<PathBuf> {
    let mut entries: Vec<PathBuf> = fs::read_dir(directory)
        .into_iter()
        .flatten()
        .flatten()
        .map(|entry| entry.path())
        .collect();
    entries.sort();
    entries
}

fn subdirectories(directory: &Path) -> Vec<PathBuf> {
    entries(directory)
        .into_iter()
        .filter(|entry| entry.is_dir() && !skipped(&file_name(entry)))
        .collect()
}

/// Every regular file under `directory` that `keep` accepts, recursively, leaving out
/// [`skipped`] names; symbolic links are not followed.
fn files_under(directory: &Path, files: &mut Vec<PathBuf>, keep: fn(&Path) -> bool) {
    for entry in entries(directory) {
        if skipped(&file_name(&entry)) {
            continue;
        }
        match fs::symlink_metadata(&entry) {
            Ok(metadata) if metadata.is_dir() => files_under(&entry, files, keep),
            Ok(metadata) if metadata.is_file() && keep(&entry) => files.push(entry),
            _ => {}
        }
    }
}

/// `file` relative to `root`, with `/` separators.
fn relative(root: &Path, file: &Path) -> String {
    file.strip_prefix(root)
        .unwrap_or(file)
        .components()
        .map(|component| component.as_os_str().to_string_lossy())
        .collect::<Vec<_>>()
        .join("/")
}
