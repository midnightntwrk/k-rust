//! The evaluation identity (2026-11-30): what every kink-flow store key names of the code that
//! computed its record, in place of the executable's digest (kink-campaign
//! `identity::kink_build`), which changed with every rebuild and so discarded every record.
//!
//! A record is a function of its key's inputs (the definition, the program, the budget, the
//! stop, the projection, the solver and kink's versioned algorithms, each already a member) and
//! of the code that evaluates and judges. The build script (`build.rs`) describes that code:
//! every workspace crate kink-flow is built from (derived from `cargo metadata`, with a digest of
//! each crate's files), the registry packages of the same closure with their `Cargo.lock`
//! checksums, the compiler, target, profile, flags and features, and of kink-flow itself only the
//! files [`modules::MODULES`] classifies as outcome. The identity is the SHA-256 of that
//! description under [`EVALUATION_DOMAIN`]. A rebuild that changes only presentation code
//! ([`modules::Class::Presentation`]), tests, documentation outside the hashed files, or crates
//! kink-flow does not link, keeps the identity and so every record.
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

/// The evaluation identity, computed once per process: `payload_digest(EVALUATION_DOMAIN,
/// DESCRIPTION)` in a process that declared kink-flow's own front end, else the same digest of
/// `DESCRIPTION`, a NUL byte and the executable's digest (module documentation, "Front ends").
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
            if OWN_FRONT_END.load(Ordering::SeqCst) {
                return Ok(payload_digest(EVALUATION_DOMAIN, DESCRIPTION.as_bytes()));
            }
            let executable = kink_campaign::kink_build()?;
            let mut payload = DESCRIPTION.as_bytes().to_vec();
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
        let crate_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut present = Vec::new();
        files_under(&crate_dir.join("src"), &mut present);
        let present: Vec<String> = {
            let mut names: Vec<String> = present
                .iter()
                .map(|path| {
                    path.strip_prefix(crate_dir)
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
        assert!(missing.is_empty(), "classified files that do not exist: {missing:?}");
        assert!(
            named.windows(2).all(|pair| pair[0] < pair[1]),
            "MODULES is sorted by path, each path once"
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
            assert!(crates.contains(&name), "{name} is in the closure: {crates:?}");
        }
        assert!(!crates.contains(&"kink-flow"), "kink-flow is digested by its outcome files");
        assert!(description["build"]["rustc"].as_str().unwrap().contains("rustc"));
        assert!(!description["registry_packages"].as_array().unwrap().is_empty());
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
        };
        let result = ResultProjection {
            state: StateProjection::WholeTerm,
            compared: None,
            not_compared: Vec::new(),
            unobservable: Vec::new(),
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
            ("census", crate::memo::census_key(spec, identity, budget)),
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
