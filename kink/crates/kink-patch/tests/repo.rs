//! The root kink's tests read (`kink_patch::repo`): `KINK_REPO_ROOT` is accepted only for a
//! checkout whose source digest is the build's.

use kink_patch::repo::{Origin, resolve, source_digest_of};
use std::{
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
};

/// A checkout in the layout the digest reads, with one file of each hashed kind and one of each
/// left-out kind.
fn layout(test: &str) -> PathBuf {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("kink-repo-root")
        .join(test);
    let _ = fs::remove_dir_all(&root);
    let write = |path: &str, text: &str| {
        let path = root.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    };
    write("Cargo.toml", "[workspace]\n");
    write("Cargo.lock", "# lock\n");
    write("crates/k-rust/Cargo.toml", "[package]\nname = \"k-rust\"\n");
    write("crates/k-rust/src/lib.rs", "pub fn a() {}\n");
    write("crates/k-rust/builtin/b.md", "embedded\n");
    write("crates/k-rust/tests/fixture.kore", "fixture\n");
    write("crates/k-rust/README.md", "readme\n");
    write("kink/crates/k/Cargo.toml", "[package]\nname = \"k\"\n");
    write("kink/crates/k/src/lib.rs", "pub fn k() {}\n");
    write("kink/crates/k/tests/t.rs", "#[test]\nfn t() {}\n");
    write(
        "kink/crates/k/tests/data/expected.k",
        "module E endmodule\n",
    );
    write("kink/testdata/k/support.rs", "pub fn s() {}\n");
    write("kink/testdata/k/a.k", "module A endmodule\n");
    write("kcore/open-points.toml", "# registry\n");
    write("krs/semantics/kore/texts/t1/entry.toml", "# entry\n");
    write("krs/semantics/kore/texts/t1/text.md", "corpus\n");
    write("docs/compatibility.md", "doc\n");
    root
}

fn digest(root: &Path) -> String {
    source_digest_of(root).unwrap()
}

#[test]
fn without_the_variable_the_root_is_the_manifests() {
    let default = PathBuf::from("/nowhere");
    assert_eq!(
        resolve(None, default.clone(), "unverified: x"),
        Ok((default, Origin::Manifest))
    );
}

#[test]
fn a_build_without_a_digest_refuses_every_root() {
    let root = layout("unverified");
    let refusal = resolve(
        Some(OsString::from(&root)),
        PathBuf::new(),
        "unverified: built without KINK_BUILD_SOURCE_DIGEST=1",
    )
    .unwrap_err();
    assert!(refusal.contains("KINK_BUILD_SOURCE_DIGEST=1"), "{refusal}");
}

#[test]
fn a_checkout_with_the_builds_digest_is_accepted() {
    let root = layout("same");
    let recorded = digest(&root);
    let (resolved, origin) =
        resolve(Some(OsString::from(&root)), PathBuf::new(), &recorded).unwrap();
    assert_eq!(origin, Origin::Variable);
    assert_eq!(resolved, root.canonicalize().unwrap());
}

#[test]
fn files_a_test_reads_at_run_time_leave_the_digest() {
    let root = layout("data");
    let before = digest(&root);
    for (path, text) in [
        ("crates/k-rust/tests/fixture.kore", "other\n"),
        ("crates/k-rust/README.md", "other\n"),
        (
            "kink/crates/k/tests/data/expected.k",
            "module F endmodule\n",
        ),
        ("kink/testdata/k/a.k", "module B endmodule\n"),
        ("krs/semantics/kore/texts/t1/text.md", "other\n"),
        ("docs/compatibility.md", "other\n"),
        ("crates/k-rust/target/debug/x", "build output\n"),
        (
            "crates/k-rust-napi/dist/native.js",
            "a crate kink does not link\n",
        ),
        ("crates/k-rust/src/.lock", "editor\n"),
    ] {
        fs::create_dir_all(root.join(path).parent().unwrap()).unwrap();
        fs::write(root.join(path), text).unwrap();
    }
    assert_eq!(digest(&root), before);
}

#[test]
fn a_change_of_a_source_the_binary_is_built_from_refuses_the_root() {
    for (path, text) in [
        ("Cargo.lock", "# other\n"),
        ("crates/k-rust/src/lib.rs", "pub fn b() {}\n"),
        ("crates/k-rust/builtin/b.md", "other\n"),
        ("crates/k-rust/Cargo.toml", "[package]\nname = \"b\"\n"),
        ("kink/crates/k/src/lib.rs", "pub fn j() {}\n"),
        ("kink/crates/k/tests/t.rs", "#[test]\nfn u() {}\n"),
        ("kink/crates/k/tests/added.rs", "\n"),
        ("kink/testdata/k/support.rs", "pub fn r() {}\n"),
        ("kcore/open-points.toml", "# other\n"),
        ("krs/semantics/kore/texts/t1/entry.toml", "# other\n"),
    ] {
        let root = layout("source");
        let recorded = digest(&root);
        fs::write(root.join(path), text).unwrap();
        let refusal = resolve(Some(OsString::from(&root)), PathBuf::new(), &recorded).unwrap_err();
        assert!(refusal.contains(&recorded), "{path}: {refusal}");
    }
}

#[test]
fn a_directory_that_is_no_checkout_is_refused() {
    let root = layout("partial");
    fs::remove_dir_all(root.join("kink/crates")).unwrap();
    let refusal = resolve(Some(OsString::from(&root)), PathBuf::new(), "0").unwrap_err();
    assert!(refusal.contains("kink/crates"), "{refusal}");
}
