use std::{fs, path::Path};

use toml::Value;

// How k-rust's build script names the Z3 archive a static link takes, included as the build
// script includes it.
#[path = "../../build/z3_archive.rs"]
#[allow(
    dead_code,
    reason = "the build script uses every item; these tests the archive's identity and its memo"
)]
mod z3_archive;

/// The identity the build script remembers for an archive is the one reading the archive gives,
/// and is read again once the archive's size or modification time moves.
#[test]
fn remembered_archive_identity_is_the_archives() {
    let directory = Path::new(env!("CARGO_TARGET_TMPDIR")).join("z3-archive-memo");
    let _ = fs::remove_dir_all(&directory);
    fs::create_dir_all(&directory).unwrap();
    let archive = directory.join("libz3.a");
    let memo = directory.join("memo");
    fs::write(&archive, b"!<arch>\n\0Z3 5.3.3.0\0").unwrap();

    let fresh = z3_archive::archive_identity(&archive).unwrap();
    assert_eq!(fresh.1, "5.3.3");
    let remembered = || z3_archive::remembered_identity(&archive, Some(&memo));
    assert_eq!(remembered(), Some(fresh.clone()));
    assert!(memo.is_file(), "the identity is remembered");
    assert_eq!(remembered(), Some(fresh.clone()));
    // Without a memo the archive is read each time.
    assert_eq!(
        z3_archive::remembered_identity(&archive, None),
        Some(fresh.clone())
    );

    // The memo is what a rerun reads while the archive is unchanged: a digest written into it
    // in place of the archive's is what comes back.
    let forge = || {
        let mut forged = "0".repeat(64).into_bytes();
        forged.extend_from_slice(&fs::read(&memo).unwrap()[64..]);
        fs::write(&memo, forged).unwrap();
    };
    forge();
    assert_eq!(remembered(), Some(("0".repeat(64), fresh.1.clone())));

    // Another size: the archive is read again.
    fs::write(&archive, b"!<arch>\n\0Z3 5.3.3.0\0\0").unwrap();
    let grown = z3_archive::archive_identity(&archive).unwrap();
    assert_ne!(grown.0, fresh.0);
    assert_eq!(remembered(), Some(grown));

    // The same size and another modification time: read again.
    forge();
    fs::write(&archive, b"!<arch>\n\0Z3 5.3.2.0\0\0").unwrap();
    let modified = std::time::SystemTime::UNIX_EPOCH + std::time::Duration::from_secs(1_000_000);
    let set_modified = |path: &Path| {
        fs::File::options()
            .write(true)
            .open(path)
            .unwrap()
            .set_modified(modified)
            .unwrap();
    };
    set_modified(&archive);
    let rewritten = z3_archive::archive_identity(&archive).unwrap();
    assert_eq!(rewritten.1, "5.3.2");
    assert_eq!(remembered(), Some(rewritten.clone()));

    // A link pointed at another archive of the same size and modification time, as a Nix
    // profile's link to a store archive is (the store gives every file one fixed time): the
    // memo is keyed by the file the link resolves to, so the other archive is read.
    #[cfg(unix)]
    {
        let other = directory.join("other.a");
        fs::write(&other, b"!<arch>\n\0Z3 5.3.1.0\0\0").unwrap();
        set_modified(&other);
        let link = directory.join("link");
        std::os::unix::fs::symlink(&archive, &link).unwrap();
        let through_link = || z3_archive::remembered_identity(&link, Some(&memo));
        assert_eq!(through_link(), Some(rewritten));
        fs::remove_file(&link).unwrap();
        std::os::unix::fs::symlink(&other, &link).unwrap();
        assert_eq!(
            through_link(),
            Some(z3_archive::archive_identity(&other).unwrap())
        );
    }
}

/// The digest and release this build recorded for the Z3 archive it found on the environment
/// route (`K_RUST_Z3_ARCHIVE_SHA256`, possibly from the memo) are those of that archive as it is
/// now. Nothing to compare when the build downloaded the release, recorded nothing, or took the
/// archive from a directory other than `Z3_LIBRARY_PATH_OVERRIDE`, the first one it searches.
#[test]
fn recorded_archive_identity_is_the_archives() {
    let recorded = (
        env!("K_RUST_Z3_ARCHIVE_SHA256"),
        env!("K_RUST_Z3_ARCHIVE_RELEASE"),
    );
    let Some(directory) = option_env!("Z3_LIBRARY_PATH_OVERRIDE") else {
        return;
    };
    let archive = Path::new(directory).join("libz3.a");
    if recorded.0.is_empty() || cfg!(feature = "z3-inference-gh-release") || !archive.is_file() {
        return;
    }
    let (digest, release) = z3_archive::archive_identity(&archive).unwrap();
    assert_eq!(recorded, (digest.as_str(), release.as_str()));
}

/// Published Z3 5.3.3 release digests exist for macOS (`aarch64`, `x86_64`) and Linux (`x86_64`,
/// `aarch64`), each a distinct 64-character lowercase SHA-256 hex digest.
#[test]
fn published_archives_cover_macos_and_linux_targets() {
    let mut digests = std::collections::BTreeSet::new();
    for (arch, os) in [
        ("x86_64", "linux"),
        ("aarch64", "linux"),
        ("aarch64", "macos"),
        ("x86_64", "macos"),
    ] {
        let (digest, release) = z3_archive::published_archive("5.3.3", arch, os)
            .unwrap_or_else(|| panic!("expected published 5.3.3 archive for {arch}-{os}"));
        assert_eq!(release, "5.3.3");
        assert_eq!(digest.len(), 64, "{arch}-{os}: {digest}");
        assert!(
            digest
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
            "{arch}-{os}: {digest}"
        );
        assert!(
            digests.insert(digest),
            "duplicate published digest for {arch}-{os}"
        );
    }
    assert_eq!(
        z3_archive::published_archive("9.9.9", "aarch64", "macos"),
        None
    );
    assert_eq!(z3_archive::shared_library_name("macos"), "libz3.dylib");
    assert_eq!(z3_archive::shared_library_name("ios"), "libz3.dylib");
    assert_eq!(z3_archive::shared_library_name("linux"), "libz3.so");
}

/// On the environment route, macOS checks `libz3.dylib` (not `libz3.so`) beside `libz3.a`: a
/// directory holding both `libz3.dylib` and `libz3.a` resolves dynamically unless static linking
/// is requested, and a directory holding `libz3.dylib` alone stops the search before later
/// directories.
#[test]
fn environment_route_checks_platform_shared_library_extension() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("z3-env-shared-ext");
    let _ = fs::remove_dir_all(&root);
    let mixed = root.join("mixed");
    let dylib_only = root.join("dylib-only");
    let archive_only = root.join("archive-only");
    for dir in [&mixed, &dylib_only, &archive_only] {
        fs::create_dir_all(dir).unwrap();
    }
    let archive_bytes = b"!<arch>\n\x005.3.3.0 430d19e697e2ec9bad79ff210d41b4a7a5fcfa3e 430d19e\0";
    fs::write(mixed.join("libz3.a"), archive_bytes).unwrap();
    fs::write(mixed.join("libz3.dylib"), b"fake dylib").unwrap();
    fs::write(dylib_only.join("libz3.dylib"), b"fake dylib").unwrap();
    fs::write(archive_only.join("libz3.a"), archive_bytes).unwrap();

    let expected_identity = z3_archive::archive_identity(&archive_only.join("libz3.a")).unwrap();

    // macOS dynamic default: `libz3.dylib` beside `libz3.a` selects dynamic linking -> None.
    assert_eq!(
        z3_archive::find_environment_archive(
            std::slice::from_ref(&mixed),
            false,
            "macos",
            None,
            false
        ),
        None
    );
    // macOS static link requested: hashes `libz3.a` even with `libz3.dylib` present.
    assert_eq!(
        z3_archive::find_environment_archive(
            std::slice::from_ref(&mixed),
            true,
            "macos",
            None,
            false
        ),
        Some((mixed.join("libz3.a"), Some(expected_identity.clone())))
    );
    // macOS `libz3.dylib` alone in first directory stops the search before `archive_only`.
    assert_eq!(
        z3_archive::find_environment_archive(
            &[dylib_only.clone(), archive_only.clone()],
            false,
            "macos",
            None,
            false,
        ),
        None
    );
    // macOS `libz3.a` alone hashes the archive.
    assert_eq!(
        z3_archive::find_environment_archive(
            std::slice::from_ref(&archive_only),
            false,
            "macos",
            None,
            false
        ),
        Some((
            archive_only.join("libz3.a"),
            Some(expected_identity.clone())
        ))
    );
    // Linux ignores `libz3.dylib` and looks for `libz3.so`.
    assert_eq!(
        z3_archive::find_environment_archive(
            std::slice::from_ref(&mixed),
            false,
            "linux",
            None,
            false
        ),
        Some((mixed.join("libz3.a"), Some(expected_identity)))
    );
    fs::write(mixed.join("libz3.so"), b"fake so").unwrap();
    assert_eq!(
        z3_archive::find_environment_archive(
            std::slice::from_ref(&mixed),
            false,
            "linux",
            None,
            false
        ),
        None
    );
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn z3_acquisition_is_feature_selectable() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let workspace = manifest(&root.join("Cargo.toml"));
    let frontend = manifest(&root.join("crates/k-rust/Cargo.toml"));
    let backend = manifest(&root.join("crates/k-rust-backend/Cargo.toml"));

    // The backend links `z3-sys` directly to read Z3's error state; it is the same crate the
    // `z3` crate builds on, so neither workspace entry may pick how Z3 is acquired.
    for name in ["z3", "z3-sys"] {
        let dependency = &workspace["workspace"]["dependencies"][name];
        assert_eq!(
            dependency["default-features"].as_bool(),
            Some(false),
            "{name}"
        );
        assert!(
            dependency.get("features").is_none(),
            "the workspace dependency {name} must not impose an acquisition mode: {dependency:#?}"
        );
    }

    let frontend_features = frontend["features"].as_table().unwrap();
    assert_feature(
        frontend_features,
        "default",
        &["cli", "z3-inference-gh-release"],
    );
    assert_feature(
        frontend_features,
        "cli",
        &[
            "dep:clap",
            "dep:socket2",
            "dep:tracing-chrome",
            "dep:tracing-subscriber",
            // The wasmtime hook-module provider (HM-23); it depends on no Z3 crate.
            "hook-modules",
            "z3-inference",
        ],
    );
    assert_feature(
        frontend_features,
        "hook-modules",
        &["dep:k-rust-hook-wasmtime"],
    );
    assert_feature(
        frontend_features,
        "z3-inference",
        &["dep:z3", "k-rust-backend/z3"],
    );
    assert_feature(
        frontend_features,
        "z3-inference-gh-release",
        &[
            "z3-inference",
            "z3/gh-release",
            "k-rust-backend/z3-gh-release",
        ],
    );

    let backend_features = backend["features"].as_table().unwrap();
    // serde_json, which also writes the SMT trace (`K_RUST_SMT_TRACE`), is an unconditional
    // dependency since the JSON hooks read and write JSON text in every build.
    assert_feature(backend_features, "z3", &["dep:z3", "dep:z3-sys"]);
    assert_feature(backend_features, "z3-gh-release", &["z3", "z3/gh-release"]);

    for (name, features) in [
        ("frontend z3-inference", &frontend_features["z3-inference"]),
        ("frontend cli", &frontend_features["cli"]),
        ("backend z3", &backend_features["z3"]),
    ] {
        let features = strings(features);
        assert!(
            features.iter().all(|feature| !is_acquisition(feature)),
            "system feature {name} selects an acquisition mode: {features:?}"
        );
    }
}

fn manifest(path: &Path) -> Value {
    fs::read_to_string(path)
        .unwrap_or_else(|error| panic!("could not read {}: {error}", path.display()))
        .parse()
        .unwrap_or_else(|error| panic!("could not parse {}: {error}", path.display()))
}

fn assert_feature(table: &toml::Table, name: &str, expected: &[&str]) {
    assert_eq!(strings(&table[name]), expected, "feature {name}");
}

fn strings(value: &Value) -> Vec<&str> {
    value
        .as_array()
        .unwrap()
        .iter()
        .map(|value| value.as_str().unwrap())
        .collect()
}

fn is_acquisition(feature: &str) -> bool {
    ["gh-release", "bundled", "vendored", "vcpkg"]
        .iter()
        .any(|mode| feature.contains(mode))
}
