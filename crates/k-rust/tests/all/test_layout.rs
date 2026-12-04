//! The layout of k-rust's integration tests: every test file is a module of the binary `all`
//! (`tests/all/main.rs`), except the files at the top of `tests/` that `tests/separate.toml`
//! names, each with the reason it needs a binary of its own.
//!
//! Cargo builds and runs every file at the top of `tests/` as a binary of its own, and never
//! compiles a file of `tests/all/` that `main.rs` does not declare; these tests make both loud.

use std::{collections::BTreeSet, fs, path::Path};

/// The kinds of reason `tests/separate.toml` accepts; its header states each.
const KINDS: &[&str] = &[
    "global-allocator",
    "process-state",
    "harness-false",
    "required-features",
    "crate-root-attribute",
    "gate-executable",
];

fn tests_directory() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/tests"))
}

/// The stems of the `.rs` files directly in `directory`.
fn rust_files(directory: &Path) -> BTreeSet<String> {
    fs::read_dir(directory)
        .unwrap_or_else(|error| panic!("{}: {error}", directory.display()))
        .map(|entry| entry.unwrap().path())
        .filter(|path| {
            path.is_file() && path.extension().is_some_and(|extension| extension == "rs")
        })
        .map(|path| path.file_stem().unwrap().to_str().unwrap().to_owned())
        .collect()
}

#[test]
fn every_separate_test_binary_has_a_reason() {
    let path = tests_directory().join("separate.toml");
    let table: toml::Value = toml::from_str(&fs::read_to_string(&path).unwrap())
        .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    let mut named = BTreeSet::new();
    for entry in table["binary"].as_array().expect("[[binary]] entries") {
        let name = entry["name"].as_str().expect("a name");
        let kind = entry["kind"].as_str().expect("a kind");
        let reason = entry["reason"].as_str().expect("a reason");
        assert!(
            KINDS.contains(&kind),
            "{name}: kind {kind:?} is not one of {KINDS:?}"
        );
        assert!(!reason.trim().is_empty(), "{name}: the reason is empty");
        assert!(named.insert(name.to_owned()), "{name} is listed twice");
    }
    let files = rust_files(tests_directory());
    let unlisted = files.difference(&named).collect::<Vec<_>>();
    assert!(
        unlisted.is_empty(),
        "{unlisted:?} at the top of crates/k-rust/tests build as test binaries of their own. Move \
         each into tests/all/ with a `mod` line in tests/all/main.rs; a file that cannot be a \
         module there needs an entry in tests/separate.toml with its reason"
    );
    let stale = named.difference(&files).collect::<Vec<_>>();
    assert!(
        stale.is_empty(),
        "tests/separate.toml names no file: {stale:?}"
    );
}

#[test]
fn every_file_of_all_is_a_module_of_it() {
    let directory = tests_directory().join("all");
    let main = fs::read_to_string(directory.join("main.rs")).unwrap();
    let declared = main
        .lines()
        .filter_map(|line| line.trim().strip_prefix("mod ")?.strip_suffix(';'))
        .map(str::to_owned)
        .collect::<BTreeSet<_>>();
    let mut files = rust_files(&directory);
    files.remove("main");
    let undeclared = files.difference(&declared).collect::<Vec<_>>();
    assert!(
        undeclared.is_empty(),
        "tests/all/main.rs declares no module for {undeclared:?}, so they never compile"
    );
}
