//! The evaluation identity (2026-11-30): what every kink-flow store key names of the code that
//! computed its record, in place of the executable's digest (kink-campaign
//! `identity::kink_build`), which changed with every rebuild and so discarded every record.
//!
//! A record is a function of its key's inputs (the definition, the program, the budget, the
//! stop, the projection, the solver and kink's versioned algorithms, each already a member) and
//! of the code that evaluates and judges. That code is fixed by three things, and the identity
//! names each:
//! - **the sources**: the build script (`build.rs`) describes every workspace crate kink-flow is
//!   built from (derived from `cargo metadata`, with a digest of each crate's files), the
//!   registry packages of the same closure with their `Cargo.lock` checksums, and of kink-flow
//!   itself only the files [`modules::MODULES`] classifies as outcome;
//! - **the toolchain and flags**: the same description names `rustc -vV`, `cargo -V`, the
//!   target, profile, flags and `cfg` values;
//! - **the features each linked crate was compiled with** ("Features" below), read at run time.
//!
//! The identity is the SHA-256 of the description and the features under
//! [`EVALUATION_DOMAIN`]. A rebuild that changes only presentation code
//! ([`modules::Class::Presentation`]), tests, documentation outside the hashed files, or crates
//! kink-flow does not link, keeps the identity and so every record.
//!
//! **Features.** One `cargo` invocation unifies the features of every package it builds: `cargo
//! test -p kink-flow` turns kink-corpus's `measure` on through kink-flow's dev-dependency, `cargo
//! build -p kink-flow -p krs-cli` turns on whatever krs-cli asks of k-rust. The kink-flow
//! binary such a command links is built from crates compiled with those features, so its code
//! can differ from a `cargo build -p kink-flow` binary of the same sources. A build script cannot
//! see that unification (it is run once per package and feature set of its own, and `cargo
//! metadata`'s `features` are the workspace's resolution, not any build's), so the identity
//! reads it at run time, in two ways:
//! - [`FEATURES`] of kink-flow and the `FEATURES` constants of kink-corpus, kink-campaign and
//!   kink-native: each lists every feature its crate declares with `cfg!(feature = …)`, which is
//!   by the language the feature set that crate was compiled with (the tests check each list
//!   names exactly its manifest's `[features]` keys);
//! - [`graph_witness`]: the type identity of a type of this crate, which rustc derives from the
//!   crate's `-C metadata`; cargo derives that metadata from the crate's package, its features,
//!   its profile and the metadata of every dependency, recursively, so it differs when any crate
//!   of the linked graph, registry crates included, is compiled with other features. That is a
//!   property of the toolchain, not of the language: `tests/all/graph_witness.rs` pins it on this
//!   toolchain (a feature unified into a transitive dependency by a sibling package or by a
//!   dev-dependency moves the witness; a source edit, a rebuild and another checkout directory
//!   do not), and `cargo -V` is in the description so another cargo is another identity.
//!
//! The crates outside kink/ (k-rust, k-rust-backend, k-rust-kore, k-rust-fuzz, krs-unparse and
//! their path dependencies) have no `FEATURES` constant, so for them the witness is the only
//! reader of the compiled feature set; a `pub const FEATURES: &[(&str, bool)]` in each, of the
//! same form, would let the identity read theirs by the language too. Registry crates can have
//! no such constant: for them the witness stays the reader.
//!
//! **Front ends.** A front end that embeds the library (krs-cli's `krs kink`) brings code of its
//! own that reaches records: its kill-evidence renderer, its invariant resolver, its vocabulary.
//! That code is outside kink-flow's closure, so the description cannot name it. Only a process
//! that runs kink-flow's own front end alone says so ([`declare_own_front_end`], which the
//! `kink-flow` binary calls first); in every other process (a front end's executable, a test
//! binary) the identity also digests the executable (kink-campaign `identity::kink_build`), so
//! records there are kept exactly as long as before.
//!
//! `kink_build` remains the executable's provenance in documents (`kink_build` of the run,
//! compare, query and fuzz documents and `report`'s check of the run document), never a key.

pub mod modules;

use kink_patch::{Sha256Digest, payload_digest};
use std::sync::{
    OnceLock,
    atomic::{AtomicBool, Ordering},
};

/// Every cargo feature kink-flow declares, each with whether this build enabled it (`cfg!`), as
/// kink-corpus's, kink-campaign's and kink-native's `FEATURES` (module documentation,
/// "Features").
pub const FEATURES: &[(&str, bool)] = &[
    ("choice-sampling", cfg!(feature = "choice-sampling")),
    ("default", cfg!(feature = "default")),
    ("z3", cfg!(feature = "z3")),
];

/// The type whose identity is [`graph_witness`]: declared here, in an outcome file, so its path
/// does not move with presentation edits.
struct GraphWitness;

/// The hexadecimal of what `TypeId::of::<GraphWitness>()` feeds a hasher: a function of this
/// crate's compiled `-C metadata`, which cargo derives from the features and the metadata of
/// every crate this one is linked with (module documentation, "Features").
#[must_use]
pub fn graph_witness() -> String {
    /// A hasher that keeps the bytes it is fed.
    struct Bytes(Vec<u8>);
    impl std::hash::Hasher for Bytes {
        fn finish(&self) -> u64 {
            0
        }
        fn write(&mut self, bytes: &[u8]) {
            self.0.extend_from_slice(bytes);
        }
    }
    let mut bytes = Bytes(Vec::new());
    std::hash::Hash::hash(&std::any::TypeId::of::<GraphWitness>(), &mut bytes);
    bytes.0.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// What the identity reads at run time of the compiled feature set: each `FEATURES` list's
/// enabled names and the [`graph_witness`], as canonical JSON.
#[must_use]
pub fn compiled_features() -> String {
    let enabled = |features: &[(&str, bool)]| -> Vec<String> {
        features
            .iter()
            .filter(|(_, on)| *on)
            .map(|(name, _)| (*name).to_owned())
            .collect()
    };
    serde_json::json!({
        "graph_witness": graph_witness(),
        "kink-campaign": enabled(kink_campaign::FEATURES),
        "kink-corpus": enabled(kink_corpus::FEATURES),
        "kink-flow": enabled(FEATURES),
        "kink-native": enabled(kink_native::FEATURES),
    })
    .to_string()
}

/// Whether this process runs kink-flow's own front end alone ([`declare_own_front_end`]).
static OWN_FRONT_END: AtomicBool = AtomicBool::new(false);

/// Declares that this process runs kink-flow's own front end alone, so that every record it
/// writes is a function of the described code: the `kink-flow` binary calls it before any
/// command. A declaration after the identity was first computed changes nothing, so the identity
/// is one per process.
pub fn declare_own_front_end() {
    OWN_FRONT_END.store(true, Ordering::SeqCst);
}

/// The domain of the evaluation identity's digest.
pub const EVALUATION_DOMAIN: &str = "kink-flow/evaluation/v1";

/// The description the build script wrote (`build.rs`): canonical JSON, or
/// `{"unverified": reason}` when it could not describe the build.
pub const DESCRIPTION: &str = include_str!(concat!(env!("OUT_DIR"), "/evaluation.json"));

/// The evaluation identity, computed once per process: `payload_digest(EVALUATION_DOMAIN, D)`
/// where `D` is `DESCRIPTION`, a NUL byte and [`compiled_features`] in a process that declared
/// kink-flow's own front end, and that followed by a NUL byte and the executable's digest in
/// every other process (module documentation, "Features" and "Front ends").
///
/// # Errors
/// When the build script could not describe the build, or, without the declaration, when the
/// executable cannot be read: every store then recomputes and writes nothing.
pub fn evaluation_identity() -> Result<Sha256Digest, String> {
    static IDENTITY: OnceLock<Result<Sha256Digest, String>> = OnceLock::new();
    IDENTITY
        .get_or_init(|| {
            let description: serde_json::Value = serde_json::from_str(DESCRIPTION)
                .map_err(|e| format!("kink-flow's evaluation description is unreadable: {e}"))?;
            if let Some(reason) = description.get("unverified") {
                return Err(format!(
                    "kink-flow's evaluation identity is unverified ({})",
                    reason.as_str().unwrap_or_default()
                ));
            }
            let mut payload = DESCRIPTION.as_bytes().to_vec();
            payload.push(0);
            payload.extend_from_slice(compiled_features().as_bytes());
            if OWN_FRONT_END.load(Ordering::SeqCst) {
                return Ok(payload_digest(EVALUATION_DOMAIN, &payload));
            }
            let executable = kink_campaign::kink_build()?;
            payload.push(0);
            payload.extend_from_slice(executable.to_string().as_bytes());
            Ok(payload_digest(EVALUATION_DOMAIN, &payload))
        })
        .clone()
}

#[cfg(test)]
mod tests {
    use super::modules::{Class, MODULES};
    use super::*;
    use crate::digest::{ExecutionDigest, outcome_context};
    use crate::manifest::Budget;
    use crate::mutation::Mutation;
    use crate::observed::ResultProjection;
    use kink_campaign::StateProjection;
    use kink_patch::sha256;
    use serde_json::Value;
    use std::path::{Path, PathBuf};

    fn files_under(directory: &Path, files: &mut Vec<PathBuf>) {
        for entry in std::fs::read_dir(directory).unwrap().flatten() {
            let path = entry.path();
            if path.is_dir() {
                files_under(&path, files);
            } else if !entry.file_name().to_string_lossy().starts_with('.') {
                files.push(path);
            }
        }
    }

    /// Every file under `src` is classified, every classified path is a file, and the table is
    /// sorted without duplicates: a new module cannot escape the classification.
    #[test]
    fn every_source_file_is_classified() {
        let crate_dir = kink_patch::repo::kink_crate("kink-flow");
        let mut present = Vec::new();
        files_under(&crate_dir.join("src"), &mut present);
        let present: Vec<String> = {
            let mut names: Vec<String> = present
                .iter()
                .map(|path| {
                    path.strip_prefix(&crate_dir)
                        .unwrap()
                        .components()
                        .map(|c| c.as_os_str().to_string_lossy().into_owned())
                        .collect::<Vec<_>>()
                        .join("/")
                })
                .collect();
            names.sort();
            names
        };
        let named: Vec<String> = MODULES.iter().map(|(path, _)| (*path).to_owned()).collect();
        let unclassified: Vec<&String> = present.iter().filter(|p| !named.contains(p)).collect();
        assert!(
            unclassified.is_empty(),
            "classify these files in src/evaluation/modules.rs: {unclassified:?}"
        );
        let missing: Vec<&String> = named.iter().filter(|p| !present.contains(p)).collect();
        assert!(
            missing.is_empty(),
            "classified files that do not exist: {missing:?}"
        );
        assert!(
            named.windows(2).all(|pair| pair[0] < pair[1]),
            "MODULES is sorted by path, each path once"
        );
    }

    /// The text of a source file without its `#[cfg(test)]` module (the last item of each
    /// presentation file that has one).
    fn shipped_text(path: &str) -> String {
        let text =
            std::fs::read_to_string(kink_patch::repo::kink_crate("kink-flow").join(path)).unwrap();
        match text.find("\n#[cfg(test)]\nmod tests") {
            Some(at) => text[..at].to_owned(),
            None => text,
        }
    }

    /// The presentation files that give nothing back: no value their code computes reaches the
    /// rest of the crate but what a caller's own closure returned (`modules`, "Presentation").
    const SILENT: [&str; 3] = ["src/heap.rs", "src/progress.rs", "src/search/progress.rs"];

    /// The presentation files whose values are only a command's inputs (which programs a
    /// command runs, which options it was given), each with the only files that may name it:
    /// a record is a function of its key's inputs and the outcome code, so code that chooses
    /// the inputs chooses which records are read and written, never what one holds.
    const INPUT_ONLY: [(&str, &str, &[&str]); 1] = [(
        "src/compare/summary.rs",
        "compare::summary::",
        &["src/cli.rs", "src/compare/command.rs", "src/search/session.rs"],
    )];

    /// Every presentation file is one of [`SILENT`] or [`INPUT_ONLY`], and has its shape: a
    /// silent file's visible functions return nothing, `Self`, an opaque type of its own or a
    /// type parameter (the result of a closure the caller passed), take no `&mut` but their own
    /// state's, and its shipped code keeps no shared state and formats no value for a caller; an
    /// input-only file is named by no file but those listed.
    #[test]
    fn presentation_files_give_nothing_back() {
        let presentation: Vec<&str> = MODULES
            .iter()
            .filter(|(_, class)| *class == Class::Presentation)
            .map(|(path, _)| *path)
            .collect();
        let mut argued: Vec<&str> = SILENT.to_vec();
        argued.extend(INPUT_ONLY.iter().map(|(path, ..)| *path));
        argued.sort_unstable();
        assert_eq!(
            presentation, argued,
            "each presentation file has its argument here"
        );
        for path in SILENT {
            let text = shipped_text(path);
            for shared in [
                "static ",
                "Cell<",
                "Mutex",
                "RwLock",
                "Atomic",
                "OnceLock",
                "thread_local",
                "fmt::",
                "impl Display",
                "derive(Debug",
                "derive(Clone",
            ] {
                assert!(!text.contains(shared), "{path} has `{shared}`");
            }
            let mut offset = 0;
            for line in text.split_inclusive('\n') {
                let start = offset;
                offset += line.len();
                let trimmed = line.trim_start();
                if !(trimmed.starts_with("pub") && trimmed.contains("fn ")) {
                    continue;
                }
                let signature = &text[start..];
                let signature = &signature[..signature.find(['{', ';']).unwrap()];
                let named = signature.find("fn ").unwrap();
                let open = named + signature[named..].find('(').unwrap();
                let parameters = &signature[open..];
                assert!(
                    !parameters.replace("&mut self", "").contains("&mut"),
                    "{path}: `{signature}` takes a `&mut`"
                );
                let closed = signature.rfind(')').unwrap();
                let Some(arrow) = signature[closed..].find("->").map(|arrow| closed + arrow) else {
                    continue;
                };
                let returned = signature[arrow + 2..].trim();
                let generic = signature[..open].contains(&format!("<{returned}>"));
                assert!(
                    generic || ["Self", "Beat<'a>"].contains(&returned),
                    "{path}: `{signature}` gives back `{returned}`"
                );
            }
        }
        for (path, named_as, referrers) in INPUT_ONLY {
            let mut files = Vec::new();
            files_under(
                &kink_patch::repo::kink_crate("kink-flow").join("src"),
                &mut files,
            );
            for file in files {
                let relative = file
                    .strip_prefix(kink_patch::repo::kink_crate("kink-flow"))
                    .unwrap()
                    .to_string_lossy()
                    .trim_start_matches('/')
                    .to_owned();
                if relative == path || referrers.contains(&relative.as_str()) {
                    continue;
                }
                let class = MODULES
                    .iter()
                    .find(|(p, _)| *p == relative)
                    .map(|(_, c)| *c);
                if class == Some(Class::Test) {
                    continue;
                }
                // Shipped code, not comments (a doc link uses no value) or test modules.
                let text = shipped_text(&relative);
                let named = text
                    .lines()
                    .any(|line| !line.trim_start().starts_with("//") && line.contains(named_as));
                assert!(
                    !named,
                    "{relative} names {path}, whose values are only a command's inputs"
                );
            }
        }
    }

    /// Each `FEATURES` list the identity reads names exactly the features its crate's manifest
    /// declares, sorted: a feature added to a manifest cannot escape the identity.
    #[test]
    fn every_declared_feature_is_read() {
        let crates = kink_patch::repo::kink_crate("kink-flow")
            .parent()
            .unwrap()
            .to_path_buf();
        for (name, features) in [
            ("kink-campaign", kink_campaign::FEATURES),
            ("kink-corpus", kink_corpus::FEATURES),
            ("kink-flow", FEATURES),
            ("kink-native", kink_native::FEATURES),
        ] {
            let manifest: toml::Table =
                std::fs::read_to_string(crates.join(name).join("Cargo.toml"))
                    .unwrap()
                    .parse()
                    .unwrap();
            let mut declared: Vec<&str> = manifest
                .get("features")
                .and_then(toml::Value::as_table)
                .map(|table| table.keys().map(String::as_str).collect())
                .unwrap_or_default();
            declared.sort_unstable();
            let listed: Vec<&str> = features.iter().map(|(feature, _)| *feature).collect();
            assert_eq!(
                listed, declared,
                "{name}'s FEATURES and its [features] keys"
            );
        }
        let compiled: Value = serde_json::from_str(&compiled_features()).unwrap();
        assert_eq!(compiled["graph_witness"], graph_witness());
        assert_eq!(
            graph_witness().len(),
            16,
            "TypeId hashes as one u64 on this toolchain"
        );
    }

    /// The description digests exactly the outcome files of `src`, and the identity is the same
    /// on every call.
    #[test]
    fn identity_is_stable_and_digests_the_outcome_files() {
        let first = evaluation_identity().expect("the build is described");
        assert_eq!(evaluation_identity(), Ok(first));
        let description: Value = serde_json::from_str(DESCRIPTION).unwrap();
        let files = description["kink_flow"]["files"].as_object().unwrap();
        let digested: Vec<&str> = files
            .keys()
            .map(String::as_str)
            .filter(|path| path.starts_with("src/"))
            .collect();
        let outcome: Vec<&str> = MODULES
            .iter()
            .filter(|(_, class)| *class == Class::Outcome)
            .map(|(path, _)| *path)
            .collect();
        assert_eq!(digested, outcome);
        let crates: Vec<&str> = description["crates"]
            .as_array()
            .unwrap()
            .iter()
            .map(|krate| krate["name"].as_str().unwrap())
            .collect();
        for name in [
            "k-rust",
            "k-rust-backend",
            "k-rust-kore",
            "kink-campaign",
            "kink-corpus",
            "kink-native",
            "kink-patch",
            "kink-pattern",
        ] {
            assert!(
                crates.contains(&name),
                "{name} is in the closure: {crates:?}"
            );
        }
        assert!(
            !crates.contains(&"kink-flow"),
            "kink-flow is digested by its outcome files"
        );
        assert!(
            description["build"]["rustc"]
                .as_str()
                .unwrap()
                .contains("rustc")
        );
        assert!(
            !description["registry_packages"]
                .as_array()
                .unwrap()
                .is_empty()
        );
    }

    /// Every store key names the evaluation identity as `evaluation` and has no `kink_build`.
    #[test]
    fn every_store_key_names_the_evaluation_identity() {
        let identity = evaluation_identity().expect("the build is described");
        let spec = sha256(b"spec");
        let execution = ExecutionDigest {
            kind: "test",
            digest: sha256(b"execution"),
        };
        let budget = Budget::default();
        let mutation = Mutation {
            id: "m".to_owned(),
            misunderstanding: "a test".to_owned(),
            expect: None,
            edits: Vec::new(),
            insertions: Vec::new(),
        };
        let result = ResultProjection {
            state: StateProjection::WholeTerm,
            compared: None,
            not_compared: Vec::new(),
            unobservable: Vec::new(),
            observable_state: StateProjection::WholeTerm,
            observable_left_out: Vec::new(),
        };
        let result_key = crate::results::result_key(
            execution,
            sha256(b"program"),
            budget,
            Some(identity),
            None,
            None,
            None,
        );
        let keys = [
            (
                "resolution",
                crate::memo::resolution_key(spec, identity, budget, &mutation),
            ),
            (
                "baseline",
                crate::memo::baseline_key(spec, identity, budget),
            ),
            ("census", crate::memo::census_key(spec, identity, budget)),
            (
                "whole_text",
                crate::memo::whole_text_key(spec, identity, budget),
            ),
            (
                "connection",
                crate::memo::connection_key(
                    &execution.value(),
                    identity,
                    budget,
                    "axiom",
                    &Value::Null,
                    "symbol",
                    &[],
                ),
            ),
            ("result", result_key.clone()),
            (
                "outcome context",
                outcome_context(identity, execution, budget, &result, None, None, None),
            ),
            (
                "pattern answer",
                crate::query::answer_key(
                    identity,
                    execution,
                    sha256(b"program"),
                    sha256(b"pattern"),
                    budget,
                    None,
                ),
            ),
        ];
        for (store, key) in &keys {
            assert!(key.get("kink_build").is_none(), "{store}: {key}");
            assert_eq!(key["evaluation"], identity.to_string(), "{store}: {key}");
        }
        // The evidence memo and the definition traces hold the result key whole.
        let evidence = crate::memo::evidence_key(&result_key, &Value::Null, &[]);
        assert!(evidence.to_string().contains(&identity.to_string()));
        assert!(!evidence.to_string().contains("kink_build"));
    }
}
