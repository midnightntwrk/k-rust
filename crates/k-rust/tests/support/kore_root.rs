//! The root of KRS's KORE corpus (`krs/semantics/kore`) that a test reading the corpus reads:
//! `KRS_KORE_ROOT` when it is set, otherwise the corpus of the tree the test binary was built in.
//!
//! The variable lets one test binary read the corpus of another worktree. The binary is only
//! valid for a tree it could have been built from: the backend's registry table is generated at
//! build time from `kcore/open-points.toml` and the `entry.toml` files its rows name
//! (`crates/k-rust-backend/build/registry.rs`), so a corpus whose registry or entries differ would
//! be read against the parameters the binary was built with, not its own. A root from the
//! variable is therefore accepted only when its tree (three levels above `krs/semantics/kore`)
//! has the source digest of the binary's build identity (`k_rust::build_identity`), the digest
//! k-rust's build script computes (`build/source_digest.rs`, included here): k-rust's members'
//! sources and the registry table.
//!
//! Included with `#[path]` by k-rust's and k-rust-napi's tests that read the corpus.

#[path = "../../build/source_digest.rs"]
#[allow(
    dead_code,
    reason = "the build script uses every item; this module only the digest"
)]
pub mod source_digest;

use std::{
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    sync::OnceLock,
};

/// The variable naming a corpus root outside the tree the binary was built in.
pub const VARIABLE: &str = "KRS_KORE_ROOT";

/// Where a corpus root came from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Origin {
    /// `KRS_KORE_ROOT`, checked against the binary's build identity.
    Variable,
    /// The corpus beside the manifest the binary was built from.
    Manifest,
}

/// The corpus root of this test binary, printed on each call. It panics when `KRS_KORE_ROOT`
/// names a root that is not a `krs/semantics/kore` of a tree with this binary's source digest.
pub fn kore_root() -> PathBuf {
    static ROOT: OnceLock<(PathBuf, Origin)> = OnceLock::new();
    let (root, origin) = ROOT.get_or_init(|| {
        let default = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../krs/semantics/kore");
        resolve(
            std::env::var_os(VARIABLE),
            default,
            &k_rust::build_identity(),
        )
        .unwrap_or_else(|refusal| panic!("{refusal}"))
    });
    let from = match origin {
        Origin::Variable => VARIABLE,
        Origin::Manifest => "manifest",
    };
    eprintln!("kore root: {} (from {from})", root.display());
    root.clone()
}

/// The root `variable` names, when it is set and its tree has the source digest of `identity`
/// (`<version>+src.<digest>`); `default` when it is unset. A refusal names the root, and the two
/// digests when both are known.
pub fn resolve(
    variable: Option<OsString>,
    default: PathBuf,
    identity: &str,
) -> Result<(PathBuf, Origin), String> {
    let Some(variable) = variable else {
        return Ok((default, Origin::Manifest));
    };
    let root = PathBuf::from(variable);
    let shown = root.display();
    let canonical =
        fs::canonicalize(&root).map_err(|error| format!("{VARIABLE}={shown}: {error}"))?;
    if !canonical.ends_with("krs/semantics/kore") {
        return Err(format!(
            "{VARIABLE}={shown}: {} is not a tree's krs/semantics/kore",
            canonical.display()
        ));
    }
    let tree = canonical
        .ancestors()
        .nth(3)
        .expect("a path ending in three components has a third ancestor");
    let Some((_, binary)) = identity.split_once("+src.") else {
        return Err(format!(
            "{VARIABLE}={shown}: this test binary is an unverified build ({identity}), so no \
             tree can be checked against it"
        ));
    };
    let Some(digest) = source_digest::source_digest(&tree.join("crates/k-rust")).digest else {
        return Err(format!(
            "{VARIABLE}={shown}: the tree {} has no source digest (a member or its registry \
             cannot be read), so it cannot be checked against this test binary's {binary}",
            tree.display()
        ));
    };
    if digest != binary {
        return Err(format!(
            "{VARIABLE}={shown}: the tree {} has source digest {digest}, but this test binary \
             was built from source digest {binary}; its registry, entries or sources differ, so \
             its ends would be read against parameters it was not built with",
            tree.display()
        ));
    }
    Ok((root, Origin::Variable))
}
