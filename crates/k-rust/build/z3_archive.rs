//! The Z3 archive a static link of this build takes its Z3 code from, for `k_rust::backend::z3_build`.
//!
//! How many resource units Z3 counts for a query is a function of the code that searches, so the
//! build a resource-bounded answer depends on is named by the file that code comes from. When Z3
//! is linked dynamically that file is the shared library, which the running process reads
//! itself. When it is linked statically the code is inside the executable, among everything else
//! the executable holds, so no digest the process can take of itself names Z3 alone: the digest of
//! the executable changes with every change to the program around Z3. The archive (`libz3.a`) the
//! link takes Z3 from does name it, and only the build knows which archive that is, so this
//! script records its SHA-256 as `K_RUST_Z3_ARCHIVE_SHA256`, and the Z3 release the archive
//! holds as `K_RUST_Z3_ARCHIVE_RELEASE` (both empty when it cannot say).
//!
//! The archive follows from the route that provides Z3 to `z3-sys`:
//! - k-rust's `z3-inference-gh-release` feature (`z3-sys`'s `gh-release`): `z3-sys` downloads the
//!   published release asset for the target and links its `libz3.a` statically. The asset is
//!   fixed by the release, the target's architecture and its OS, so its archive is named by the
//!   digest [`PUBLISHED`] lists for it. `z3-sys` downloads into its own build directory, which no
//!   other build script can read, and does not check what it downloads, so the digest is the
//!   published asset's, not a measurement of the download; a release or target [`PUBLISHED`] does
//!   not list records nothing.
//! - otherwise, the environment route: the linker resolves `-lz3` in the first directory of its
//!   search path that holds a `libz3`, taking the shared library there unless the link is static
//!   (`Z3_STATIC` or `PKG_CONFIG_ALL_STATIC`) or the directory holds only the archive. Of that
//!   path this script sees `Z3_LIBRARY_PATH_OVERRIDE` (which `z3-sys` passes first) and
//!   `LIBRARY_PATH` (which the linker searches after the paths it is given); when the first of
//!   their directories that holds a `libz3` gives the archive, the digest is that file's. A
//!   shared library there, or no such directory, records nothing: the link is dynamic, or takes an
//!   archive from a path this script does not see, such as a `pkg-config` file's.
//!
//! `z3_build` uses the record only when the running process finds Z3's code inside its own image,
//! so a link that turned out dynamic is named by its shared library instead, and only when the
//! release the record names is the release the linked Z3 reports.
//!
//! On the environment route `z3-sys` takes `Z3_SYS_Z3_VERSION`, when it is set, in place of the
//! version it detects, and describes the library to the `z3` crate by it: the version-gated
//! functions the crate offers and the numbering of the enumerations `z3-sys` binds follow it.
//! A value that is not the linked release makes the build describe another Z3 than it links, so
//! when this script finds the archive and the release it holds, a different `Z3_SYS_Z3_VERSION`
//! fails the build. A dynamic link, or an archive this script does not see, is not checked here.
//!
//! The archive found on the environment route is read once per state of the file, not once per
//! run of this script: [`remembered_identity`] keeps its identity in `OUT_DIR`.

use std::path::{Path, PathBuf};

/// The `libz3.a` of each published release asset `z3-sys`'s `gh-release` downloads: the release,
/// the target's architecture and OS as Cargo names them, the asset, and the archive's SHA-256.
const PUBLISHED: &[(&str, &str, &str, &str, &str)] = &[
    (
        "4.16.0",
        "x86_64",
        "linux",
        "z3-4.16.0-x64-glibc-2.39",
        "be85aeff225c953bee73df3b3eec46adcadf68d03b0b47a50cbb2e4bf1fe52cb",
    ),
    (
        "5.3.3",
        "x86_64",
        "linux",
        // The asset `.github/actions/krs-z3` downloads and checks by the digest of its zip.
        "z3-5.3.3-x64-glibc-2.39",
        "7ca2ea1f27e40c86269d6ff7f0e82293708253cb05dbec094c90b08c4ec04d31",
    ),
    (
        "5.3.3",
        "aarch64",
        "linux",
        "z3-5.3.3-arm64-glibc-2.38",
        "025df337f30f9b37a39fd00c50a7fe0830ddca8e8ce598b408d89c33e4b71f83",
    ),
    (
        "5.3.3",
        "aarch64",
        "macos",
        "z3-5.3.3-arm64-osx-13.3",
        "38f23226e82d0d71fa7782c3a49447554e843bc3e30d494cb7aa1a3c90255466",
    ),
    (
        "5.3.3",
        "x86_64",
        "macos",
        "z3-5.3.3-x64-osx-13.3",
        "4dc6e055cb118cf5da12ca37a09d37809f00314bd6fd92d23aa79cad51a96095",
    ),
];

/// The release `z3-sys`'s `gh-release` downloads when `Z3_SYS_Z3_VERSION` is unset. The
/// repository's `.cargo/config.toml` sets it to the release krs links (`Krs.lock` `[solver]
/// linked`), which this `z3-sys` does not download by default.
const GH_RELEASE_DEFAULT: &str = "5.3.2";

/// The published `libz3.a` identity `(sha256, release)` for `(release, target_arch, target_os)`,
/// or `None` when [`PUBLISHED`] does not list that release and target.
pub fn published_archive(release: &str, arch: &str, os: &str) -> Option<(String, String)> {
    PUBLISHED
        .iter()
        .find(|(r, a, o, _, _)| *r == release && *a == arch && *o == os)
        .map(|(release, _, _, _, digest)| ((*digest).to_owned(), (*release).to_owned()))
}

/// The shared-library filename the target linker looks for beside `libz3.a` when resolving `-lz3`.
pub fn shared_library_name(target_os: &str) -> &'static str {
    match target_os {
        "macos" | "ios" => "libz3.dylib",
        _ => "libz3.so",
    }
}

/// Search `directories` in linker order for `libz3`: returns `(archive_path, identity)` when the
/// first directory holding a `libz3` resolves to the static archive `libz3.a` (because
/// `static_link` is set or no target shared library sits beside it); returns `None` when a shared
/// library is selected or no directory holds `libz3`.
pub fn find_environment_archive(
    directories: &[PathBuf],
    static_link: bool,
    target_os: &str,
    memo: Option<&Path>,
    emit_triggers: bool,
) -> Option<(PathBuf, Option<(String, String)>)> {
    let shared_name = shared_library_name(target_os);
    for directory in directories {
        let archive = directory.join("libz3.a");
        let shared = directory.join(shared_name);
        let (has_archive, has_shared) = (archive.is_file(), shared.exists());
        if emit_triggers {
            // A missing trigger would rerun this script on every build, so only files that exist.
            for file in [(has_archive, &archive), (has_shared, &shared)]
                .into_iter()
                .filter_map(|(exists, file)| exists.then_some(file))
            {
                println!("cargo::rerun-if-changed={}", file.display());
            }
        }
        if !has_archive && !has_shared {
            continue;
        }
        if has_archive && (static_link || !has_shared) {
            let identity = remembered_identity(&archive, memo);
            return Some((archive, identity));
        }
        return None;
    }
    None
}

/// The archive this build links Z3 from: its SHA-256, as lowercase hexadecimal, and the Z3
/// release it holds (`5.3.3`); `None` when the build links no Z3, links it dynamically, or takes
/// an archive it cannot name. Prints the rerun triggers of what it reads.
pub fn z3_archive() -> Option<(String, String)> {
    for variable in [
        "Z3_SYS_Z3_VERSION",
        "Z3_LIBRARY_PATH_OVERRIDE",
        "LIBRARY_PATH",
        "Z3_STATIC",
        "PKG_CONFIG_ALL_STATIC",
    ] {
        println!("cargo::rerun-if-env-changed={variable}");
    }
    std::env::var_os("CARGO_FEATURE_Z3_INFERENCE")?;
    let os = std::env::var("CARGO_CFG_TARGET_OS").ok()?;
    if std::env::var_os("CARGO_FEATURE_Z3_INFERENCE_GH_RELEASE").is_some() {
        let release =
            std::env::var("Z3_SYS_Z3_VERSION").unwrap_or_else(|_| GH_RELEASE_DEFAULT.to_owned());
        let arch = std::env::var("CARGO_CFG_TARGET_ARCH").ok()?;
        return published_archive(&release, &arch, &os);
    }
    let static_link = ["Z3_STATIC", "PKG_CONFIG_ALL_STATIC"]
        .iter()
        .any(|variable| std::env::var_os(variable).is_some_and(|value| !value.is_empty()));
    let mut directories: Vec<PathBuf> = std::env::var_os("Z3_LIBRARY_PATH_OVERRIDE")
        .map(PathBuf::from)
        .into_iter()
        .collect();
    if let Some(paths) = std::env::var_os("LIBRARY_PATH") {
        directories
            .extend(std::env::split_paths(&paths).filter(|path| !path.as_os_str().is_empty()));
    }
    let memo = std::env::var_os("OUT_DIR").map(|out| PathBuf::from(out).join(MEMO));
    let (archive, identity) =
        find_environment_archive(&directories, static_link, &os, memo.as_deref(), true)?;
    if let (Some((_, release)), Ok(declared)) = (&identity, std::env::var("Z3_SYS_Z3_VERSION")) {
        assert!(
            declared.is_empty() || declared == *release,
            "Z3_SYS_Z3_VERSION is {declared}, but {} holds Z3 {release}: z3-sys would \
             describe the library it links as Z3 {declared}. Link Z3 {declared}, or set \
             Z3_SYS_Z3_VERSION={release} in the environment (the repository's \
             .cargo/config.toml sets it to the release krs links, Krs.lock [solver] \
             linked, and a value in the environment takes precedence).",
            archive.display()
        );
    }
    identity
}

/// The file in the build script's `OUT_DIR` that remembers the identity of the archive it last read.
const MEMO: &str = "z3-archive-identity";

/// [`archive_identity`] of `archive`, remembered in the file `memo` from one run of this script to
/// the next.
///
/// Every edit of a k-rust source reruns this script (`build/source_digest.rs` makes each one a
/// trigger), and reading and hashing the archive (about 140 MB for Z3 5.3.3) is most of what a
/// rerun costs. The memo holds the identity together with the archive's canonical path (symbolic
/// links resolved), size and modification time as they were before the archive was read, and is
/// reused only when all three are unchanged, which is how Cargo itself tells that a file has
/// changed. So a reused identity is the one reading the archive would give now, unless the file
/// was rewritten in place to the same size without its modification time moving. Z3 archives are
/// installed, not edited: a Nix store archive has the fixed modification time the store gives
/// every file, but its path names its content, and a profile or other link that is pointed at
/// another archive changes the canonical path. A memo that cannot be read, that another archive or
/// another state of this one wrote, or that cannot be written is ignored, and an identity that
/// cannot be computed is not remembered.
pub fn remembered_identity(archive: &Path, memo: Option<&Path>) -> Option<(String, String)> {
    let Some((memo, archive)) = memo.zip(std::fs::canonicalize(archive).ok()) else {
        return archive_identity(archive);
    };
    // The key is taken before the archive is read, and the file read is the one the key names: a
    // change while it is read then leaves a key that no longer matches, never an old identity
    // under the new key.
    let key = archive_key(&archive);
    if let Some(key) = &key
        && let Some(identity) = read_memo(memo, key)
    {
        return Some(identity);
    }
    let identity = archive_identity(&archive)?;
    if let Some(key) = key {
        let mut bytes = format!("{}\n{}\n", identity.0, identity.1).into_bytes();
        bytes.extend_from_slice(&key);
        let _ = std::fs::write(memo, bytes);
    }
    Some(identity)
}

/// What names the state of the archive at the canonical `path`: its size and modification time,
/// then the path as the operating system spells it.
fn archive_key(path: &Path) -> Option<Vec<u8>> {
    let metadata = std::fs::metadata(path).ok()?;
    let modified = metadata
        .modified()
        .ok()?
        .duration_since(std::time::UNIX_EPOCH)
        .ok()?;
    let mut key = format!(
        "{} {}.{:09}\n",
        metadata.len(),
        modified.as_secs(),
        modified.subsec_nanos()
    )
    .into_bytes();
    key.extend_from_slice(path.as_os_str().as_encoded_bytes());
    Some(key)
}

/// The identity a memo remembers when it was written for `key`: the digest line, the release
/// line, then the key, which comes last so that a memo cut short never matches.
fn read_memo(memo: &Path, key: &[u8]) -> Option<(String, String)> {
    let bytes = std::fs::read(memo).ok()?;
    let mut parts = bytes.splitn(3, |byte| *byte == b'\n');
    let (digest, release, written_for) = (parts.next()?, parts.next()?, parts.next()?);
    let hex = |byte: &u8| byte.is_ascii_digit() || (b'a'..=b'f').contains(byte);
    let version = |byte: &u8| byte.is_ascii_digit() || *byte == b'.';
    (written_for == key
        && digest.len() == 64
        && digest.iter().all(hex)
        && !release.is_empty()
        && release.iter().all(version))
    .then(|| {
        (
            String::from_utf8_lossy(digest).into_owned(),
            String::from_utf8_lossy(release).into_owned(),
        )
    })
}

/// The SHA-256 of the archive at `path`, as lowercase hexadecimal, and the one Z3 release whose
/// full-version literal (the string `Z3_get_full_version` returns) it holds; `None` when it cannot
/// be read or holds no such literal or several.
pub fn archive_identity(path: &Path) -> Option<(String, String)> {
    use sha2::{Digest, Sha256};
    let bytes = std::fs::read(path).ok()?;
    let digest = Sha256::digest(&bytes)
        .iter()
        .fold(String::with_capacity(64), |mut hex, byte| {
            use std::fmt::Write;
            let _ = write!(hex, "{byte:02x}");
            hex
        });
    let releases = bytes
        .split(|byte| *byte == 0)
        .filter_map(full_version_release)
        .collect::<std::collections::BTreeSet<_>>();
    let mut releases = releases.into_iter();
    match (releases.next(), releases.next()) {
        (Some(release), None) => Some((digest, release)),
        _ => None,
    }
}

/// The release a whole C string of an archive names when it is a Z3 full-version literal: the
/// four-part version, written `Z3 4.16.0.0` by Z3's Python build and `5.3.3.0` by its `CMake`
/// build, which may add the commit hash and the `git describe` text after it, each as one further
/// word (`5.3.3.0 430d19e6… 430d19e`).
fn full_version_release(string: &[u8]) -> Option<String> {
    let text = std::str::from_utf8(string).ok()?;
    let text = text.strip_prefix("Z3 ").unwrap_or(text);
    let mut words = text.split(' ');
    let parts: Vec<&str> = words.next()?.split('.').collect();
    let numeric = |part: &&str| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit());
    let suffix: Vec<&str> = words.collect();
    let word = |word: &&str| {
        !word.is_empty()
            && word
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'.' | b'_'))
    };
    (parts.len() == 4 && parts.iter().all(numeric) && suffix.len() <= 2 && suffix.iter().all(word))
        .then(|| parts[..3].join("."))
}
