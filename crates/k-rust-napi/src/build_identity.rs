//! The build identity `buildIdentity` answers, and the source digest `sourceDigestOf` computes
//! from a checkout.
//!
//! The identity is k-rust's (`k_rust::build_identity`): `<version>+src.<digest>`, the digest of
//! the sources and registry table this binding's k-rust was built from, or `<version>+unverified`
//! outside the workspace layout. The digest of a checkout is computed by the code k-rust's build
//! script computes its own with (`../k-rust/build/source_digest.rs`, included here as that script
//! includes it), so a checkout's digest equals the identity's suffix exactly when a k-rust built
//! from it would have this binding's identity: two such trees read KRS's corpus against the same
//! registry parameters.
//!
//! The module uses no Node-API item, so `tests/build_identity.rs` compiles it on its own: this
//! crate's library has no test harness (its code links against Node's symbols).

#[path = "../../k-rust/build/source_digest.rs"]
#[allow(
    dead_code,
    reason = "the build script uses every item; the binding only the digest"
)]
mod source_digest;

use std::{fs, path::Path};

/// k-rust's build identity, as this binding links it.
#[must_use]
pub fn build_identity() -> String {
    k_rust::build_identity()
}

/// The source digest of the k-rust in the checkout whose root is `root` (the directory holding
/// `crates/k-rust`), as the build identity of a k-rust built from it would state it; `None` when
/// the checkout does not have the workspace layout or its registry cannot be read. The root is
/// canonicalized first: the digest names files by their paths below the workspace, and a root
/// spelled with `..` (or relative) gives another digest for the same tree.
#[must_use]
pub fn checkout_source_digest(root: &Path) -> Option<String> {
    let root = fs::canonicalize(root).ok()?;
    source_digest::source_digest(&root.join("crates/k-rust")).digest
}
