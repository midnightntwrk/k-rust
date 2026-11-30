//! The k-rust checkout whose files kink's tests read at run time: `KINK_REPO_ROOT` when it is
//! set, otherwise the checkout this crate was built in (three levels above its manifest).
//!
//! The variable lets one build of kink's test binaries serve several checkouts (the landing
//! worktrees of `kink-tier.py inputs`): the binaries read the corpus, fixtures and documents of
//! the checkout the variable names. A binary is only valid for a checkout it could have been
//! built from, so a root from the variable is accepted only when the checkout's source digest
//! (`build/source_digest.rs`, included here: the crates' sources, the kink tests' own sources,
//! the workspace manifest and lock, and the registry's inputs) equals the digest the build
//! recorded ([`BUILD_SOURCE_DIGEST`]). A build without `KINK_BUILD_SOURCE_DIGEST=1` records none
//! and refuses every root from the variable.
//!
//! Every repository file a kink test reads is reached through [`repo_root`], [`kink_root`] or
//! [`kink_crate`], never through `CARGO_MANIFEST_DIR`, so a test binary reads the checkout it
//! was told to (kink/README.md, "Sharing one build across checkouts").

#[path = "../build/source_digest.rs"]
#[allow(
    dead_code,
    reason = "the build script uses the rerun triggers; this module only the digest"
)]
mod source_digest;

use std::{
    collections::BTreeMap,
    ffi::OsString,
    io::Write as _,
    path::{Path, PathBuf},
    sync::{Mutex, OnceLock},
};

/// The variable naming a checkout other than the one this crate was built in.
pub const VARIABLE: &str = "KINK_REPO_ROOT";

/// The variable a build sets to record its source digest (`build.rs`).
pub const BUILD_VARIABLE: &str = source_digest::BUILD_VARIABLE;

/// What the build recorded: the source digest of the checkout it was built in, or
/// `unverified: <reason>`.
pub const BUILD_SOURCE_DIGEST: &str = include_str!(concat!(env!("OUT_DIR"), "/kink-source-digest"));

/// Where the root came from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Origin {
    /// `KINK_REPO_ROOT`, checked against [`BUILD_SOURCE_DIGEST`].
    Variable,
    /// The checkout of this crate's manifest.
    Manifest,
}

/// The root of the k-rust checkout kink's tests read, resolved once per process; the first call
/// writes `kink root: <path> (from KINK_REPO_ROOT|manifest)` to stderr (directly, so libtest's
/// capture does not hide it). It panics, on every call, when `KINK_REPO_ROOT` names a checkout
/// whose source digest is not the build's.
pub fn repo_root() -> &'static Path {
    static ROOT: OnceLock<Result<PathBuf, String>> = OnceLock::new();
    let root = ROOT.get_or_init(|| {
        let default = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
        let default = default.canonicalize().unwrap_or(default);
        let resolved = resolve(std::env::var_os(VARIABLE), default, BUILD_SOURCE_DIGEST);
        if let Ok((root, origin)) = &resolved {
            let from = match origin {
                Origin::Variable => VARIABLE,
                Origin::Manifest => "manifest",
            };
            let _ = writeln!(
                std::io::stderr(),
                "kink root: {} (from {from})",
                root.display()
            );
        }
        resolved.map(|(root, _)| root)
    });
    match root {
        Ok(root) => root,
        Err(refusal) => panic!("{refusal}"),
    }
}

/// `kink/` of [`repo_root`].
pub fn kink_root() -> PathBuf {
    repo_root().join("kink")
}

/// The directory of the kink crate `name` (`kink/crates/<name>`) of [`repo_root`].
pub fn kink_crate(name: &str) -> PathBuf {
    kink_root().join("crates").join(name)
}

/// The root `variable` names, when it is set and its checkout has the source digest `recorded`
/// (a [`BUILD_SOURCE_DIGEST`]); `default` when it is unset. A refusal names the root, and both
/// digests when both are known.
pub fn resolve(
    variable: Option<OsString>,
    default: PathBuf,
    recorded: &str,
) -> Result<(PathBuf, Origin), String> {
    let Some(variable) = variable else {
        return Ok((default, Origin::Manifest));
    };
    let root = PathBuf::from(variable);
    let shown = root.display();
    let root = root
        .canonicalize()
        .map_err(|error| format!("{VARIABLE}={shown}: {error}"))?;
    if let Some(reason) = recorded.strip_prefix("unverified: ") {
        return Err(format!(
            "{VARIABLE}={shown}: this test binary records no source digest ({reason}), so no \
             checkout can be checked against it; build it with {BUILD_VARIABLE}=1"
        ));
    }
    let digest = source_digest::source_digest(&root)
        .map_err(|reason| format!("{VARIABLE}={shown}: no source digest: {reason}"))?;
    if digest != recorded {
        return Err(format!(
            "{VARIABLE}={shown}: the checkout {} has source digest {digest}, but this test \
             binary was built from source digest {recorded}; its crates, kink tests, workspace \
             manifest, lock or registry inputs differ from the build's, so this binary is not \
             its tests",
            root.display()
        ));
    }
    Ok((root, Origin::Variable))
}

/// The bytes of the file at `relative` (a `/`-separated path from [`repo_root`]), read once per
/// process and kept: the run-time form of an `include_bytes!` of a repository file. It panics when
/// the file cannot be read.
pub fn repo_bytes(relative: &str) -> &'static [u8] {
    static READ: Mutex<BTreeMap<String, &'static [u8]>> = Mutex::new(BTreeMap::new());
    let mut read = READ
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    read.entry(relative.to_owned()).or_insert_with(|| {
        let path = repo_root().join(relative);
        let bytes =
            std::fs::read(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        Box::leak(bytes.into_boxed_slice())
    })
}

/// The text of the file at `relative`, as [`repo_bytes`]: the run-time form of an `include_str!`
/// of a repository file. It panics when the file is not UTF-8.
pub fn repo_text(relative: &str) -> &'static str {
    std::str::from_utf8(repo_bytes(relative)).unwrap_or_else(|error| panic!("{relative}: {error}"))
}

/// The source digest of the checkout at `root` (`build/source_digest.rs`).
///
/// # Errors
/// When `root` is not a k-rust checkout or a hashed file cannot be read.
pub fn source_digest_of(root: &Path) -> Result<String, String> {
    source_digest::source_digest(root)
}

/// The path dependencies a kink crate may have outside `crates/` and `kink/crates/`, all of
/// them in the hashed set.
pub const EXTERNAL_CRATES: &[&str] = source_digest::EXTERNAL_CRATES;
