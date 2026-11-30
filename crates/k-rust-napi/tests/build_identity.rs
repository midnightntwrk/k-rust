//! The identity behind `buildIdentity` and the digest behind `sourceDigestOf`
//! (`src/build_identity.rs`), compiled here on its own: the crate's library links against Node's
//! symbols and has no test harness.
//!
//! Built from this tree, the binding's identity is k-rust's version and this checkout's source
//! digest, and it is a verified build.

#[path = "../src/build_identity.rs"]
mod build_identity;

use std::path::Path;

#[test]
fn the_identity_is_k_rusts_version_and_this_checkouts_source_digest() {
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let manifest: toml::Table = std::fs::read_to_string(checkout.join("crates/k-rust/Cargo.toml"))
        .unwrap()
        .parse()
        .unwrap();
    let version = manifest["package"]["version"].as_str().unwrap();
    let digest =
        build_identity::checkout_source_digest(&checkout).expect("this checkout has the layout");
    let identity = build_identity::build_identity();
    assert_eq!(identity, format!("{version}+src.{digest}"));
    assert!(k_rust::is_verified_build(&identity), "{identity}");
}

#[test]
fn a_directory_without_the_layout_has_no_digest() {
    let empty = Path::new(env!("CARGO_TARGET_TMPDIR")).join("napi-build-identity-empty");
    std::fs::create_dir_all(&empty).unwrap();
    assert_eq!(build_identity::checkout_source_digest(&empty), None);
}
