//! The per-user cache of compiled stages for `krs parse`, `run`, `search`, and `prove`.
//!
//! Each of those commands compiles its Definition IR through the native frontend before it does anything else, and that compilation dominates a short run.
//! The compiled stage ([`krs_exec::CompiledStage`]) is stored under a key that digests the Definition IR's canonical JSON, the stage format, and the identity of the running `krs` executable, which links k-rust, so a changed definition or `krs` build (k-rust included) misses.
//! `krs prove --spec-module NAME` also compiles that author spec module's proof definition ([`krs_exec::SpecStage`]); it is stored under the same key plus the module name, and the Definition IR digest covers the spec module's content.
//! A definition with project hooks has a stage that carries its hook modules ([`krs_exec::HookModule`]); its key also names each module's namespace and identity ([`StageCache::with_hook_modules`]).
//! Neither the Definition IR nor the `krs` executable depends on a hook's body (a body is reached only through its module), so a changed body misses through the module's identity alone.
//! A key without modules leaves the field out, so it has the fields a key had before modules existed; the stage format in it changed with them (`krs-exec-stage/3`), so entries stored before are not restored.
//! Results are never cached: a run still runs.
//!
//! The store is `KRS_STAGE_CACHE_DIR`, or `${XDG_CACHE_HOME:-~/.cache}/krs/compiled-stages/v1`, and belongs to one Unix user.
//! A store inside the input's Cargo workspace is not used, so an entry is never committed with the package; the command warns (`krs::exec::stage-cache`) and compiles the stage.
//! An entry unused for 30 days is deleted, at most once a day.
//! Every failure to read or write the store only means the stage is compiled again.

use super::result_cache::{Executable, executable};
use krs_exec::{CompiledStage, HookModule, SPEC_STAGE_FORMAT, STAGE_FORMAT, SpecStage};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

/// Overrides the store directory.
const STAGE_CACHE_VARIABLE: &str = "KRS_STAGE_CACHE_DIR";
/// The layout version of the store directory.
const LAYOUT: &str = "v1";
/// The schema of an entry's header.
const SCHEMA: u32 = 1;
const MAX_UNUSED: Duration = Duration::from_hours(30 * 24);
const PRUNE_INTERVAL: Duration = Duration::from_hours(24);

/// What the key digests.
#[derive(Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Key {
    stage_format: String,
    krs_version: String,
    krs: Executable,
    definition_ir_sha256: String,
    /// The author spec module of a [`SpecStage`]; absent for the definition's [`CompiledStage`].
    #[serde(default, skip_serializing_if = "Option::is_none")]
    spec_module: Option<String>,
    /// The hook modules the stage carries, in namespace order; absent for a definition without
    /// project hooks, whose key then has the fields it had before modules existed.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    hook_modules: Vec<KeyModule>,
}

/// What a key names of one hook module.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(deny_unknown_fields)]
struct KeyModule {
    namespace: String,
    /// The module's identity, the SHA-256 of its bytes.
    sha256: String,
}

/// An entry: its key in full, then the payload digest, ahead of the payload.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Header {
    schema: u32,
    key: Key,
    payload_len: usize,
    payload_sha256: String,
}

/// One definition's place in the store.
pub(super) struct StageCache {
    root: PathBuf,
    entry: PathBuf,
    key: Key,
}

/// A store directory that lies inside the input's Cargo workspace, which is therefore not used.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct StoreInsideWorkspace {
    /// The store directory, resolved.
    store: PathBuf,
    /// The workspace root, resolved.
    workspace: PathBuf,
    /// Whether [`STAGE_CACHE_VARIABLE`] named the store.
    explicit: bool,
}

impl StoreInsideWorkspace {
    /// The warning text.
    pub(super) fn message(&self) -> String {
        let named = if self.explicit {
            format!("{STAGE_CACHE_VARIABLE} names `{}`", self.store.display())
        } else {
            format!("the stage cache `{}`", self.store.display())
        };
        format!(
            "{named}, which is inside the Cargo workspace `{}`, so the compiled stage is neither restored nor stored and every command compiles the definition again; set {STAGE_CACHE_VARIABLE} to a directory outside the workspace",
            self.workspace.display()
        )
    }
}

impl StageCache {
    /// The entry for the definition whose canonical JSON has the SHA-256 `definition_sha256` (`None` for a definition without one, which has no entry): `Ok(None)` when there is no usable store, and an error when the store lies inside the input's Cargo workspace.
    pub(super) fn new(
        definition_sha256: Option<&str>,
        workspace_root: Option<&Path>,
    ) -> Result<Option<Self>, StoreInsideWorkspace> {
        let Some(root) = store_root(std::env::var_os(STAGE_CACHE_VARIABLE), workspace_root)? else {
            return Ok(None);
        };
        Ok(definition_sha256.and_then(|digest| Self::at(root, digest)))
    }

    fn at(root: PathBuf, definition_sha256: &str) -> Option<Self> {
        let krs = executable(&std::env::current_exe().ok()?, true)?;
        let key = Key {
            stage_format: STAGE_FORMAT.to_owned(),
            krs_version: env!("CARGO_PKG_VERSION").to_owned(),
            krs,
            definition_ir_sha256: definition_sha256.to_owned(),
            spec_module: None,
            hook_modules: Vec::new(),
        };
        Self::keyed(root, key)
    }

    /// The entry for the same definition's stage carrying `modules`, the modules that compute its
    /// project hooks: the key also names each one's namespace and identity, so a stage is
    /// restored only for the modules it carries. The entry of [`Self::for_spec_module`] made
    /// from it keeps them.
    pub(super) fn with_hook_modules(self, modules: &[HookModule]) -> Option<Self> {
        let mut hook_modules = modules
            .iter()
            .map(|module| KeyModule {
                namespace: module.namespace().to_owned(),
                sha256: module.sha256(),
            })
            .collect::<Vec<_>>();
        hook_modules.sort();
        let key = Key {
            hook_modules,
            ..self.key
        };
        Self::keyed(self.root, key)
    }

    fn keyed(root: PathBuf, key: Key) -> Option<Self> {
        let digest = sha256(&serde_json::to_vec(&key).ok()?);
        let entry = root
            .join("entries")
            .join(&digest[..2])
            .join(format!("{digest}.stage"));
        Some(Self { root, entry, key })
    }

    /// The entry for the proof definition of the author spec module `module` of the same Definition IR.
    pub(super) fn for_spec_module(&self, module: &str) -> Option<Self> {
        let key = Key {
            stage_format: SPEC_STAGE_FORMAT.to_owned(),
            spec_module: Some(module.to_owned()),
            ..self.key.clone()
        };
        Self::keyed(self.root.clone(), key)
    }

    /// The stored stage, when the entry exists, is intact, and was written under this exact key.
    pub(super) fn load(&self) -> Option<CompiledStage> {
        let stage = CompiledStage::decode(&self.load_payload()?)?;
        self.touch();
        Some(stage)
    }

    /// The stored spec stage, when the entry exists, is intact, and was written under this exact key.
    pub(super) fn load_spec(&self) -> Option<SpecStage> {
        let stage = SpecStage::decode(&self.load_payload()?)
            .filter(|stage| self.key.spec_module.as_deref() == Some(stage.module()))?;
        self.touch();
        Some(stage)
    }

    /// The entry's payload, when the entry is intact and was written under this exact key.
    fn load_payload(&self) -> Option<Vec<u8>> {
        let mut bytes = fs::read(&self.entry).ok()?;
        let length = usize::try_from(u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?)).ok()?;
        let payload_start = 8usize.checked_add(length)?;
        let header: Header = serde_json::from_slice(bytes.get(8..payload_start)?).ok()?;
        let payload = bytes.get(payload_start..)?;
        if header.schema != SCHEMA
            || header.key != self.key
            || header.payload_len != payload.len()
            || header.payload_sha256 != sha256(payload)
        {
            return None;
        }
        bytes.drain(..payload_start);
        Some(bytes)
    }

    /// Mark the entry used, which keeps it from being pruned.
    fn touch(&self) {
        let _ = fs::File::options()
            .write(true)
            .open(&self.entry)
            .and_then(|file| file.set_modified(SystemTime::now()));
    }

    /// Store `stage`, replacing the entry atomically; a stage without a faithful encoding is not stored.
    pub(super) fn store(&self, stage: &CompiledStage) {
        if let Some(payload) = stage.encode() {
            self.store_payload(&payload);
        }
    }

    /// Store a spec stage, as [`Self::store`] does.
    pub(super) fn store_spec(&self, stage: &SpecStage) {
        if let Some(payload) = stage.encode() {
            self.store_payload(&payload);
        }
    }

    fn store_payload(&self, payload: &[u8]) {
        let header = Header {
            schema: SCHEMA,
            key: self.key.clone(),
            payload_len: payload.len(),
            payload_sha256: sha256(payload),
        };
        let Ok(header) = serde_json::to_vec(&header) else {
            return;
        };
        let Some(directory) = self.entry.parent() else {
            return;
        };
        if fs::create_dir_all(directory).is_err() {
            return;
        }
        let Ok(mut temporary) = tempfile::NamedTempFile::new_in(directory) else {
            return;
        };
        let written = temporary
            .write_all(&(header.len() as u64).to_le_bytes())
            .and_then(|()| temporary.write_all(&header))
            .and_then(|()| temporary.write_all(payload));
        if written.is_ok() {
            let _ = temporary.persist(&self.entry);
        }
        self.prune();
    }

    /// Delete entries unused for [`MAX_UNUSED`], at most once per [`PRUNE_INTERVAL`].
    fn prune(&self) {
        let stamp = self.root.join("last-prune");
        let now = SystemTime::now();
        let recent = fs::metadata(&stamp)
            .and_then(|metadata| metadata.modified())
            .is_ok_and(|modified| {
                now.duration_since(modified)
                    .is_ok_and(|age| age < PRUNE_INTERVAL)
            });
        if recent || fs::write(&stamp, b"").is_err() {
            return;
        }
        let Ok(shards) = fs::read_dir(self.root.join("entries")) else {
            return;
        };
        for shard in shards.flatten() {
            let Ok(entries) = fs::read_dir(shard.path()) else {
                continue;
            };
            for entry in entries.flatten() {
                let unused = entry
                    .metadata()
                    .and_then(|metadata| metadata.modified())
                    .is_ok_and(|modified| {
                        now.duration_since(modified)
                            .is_ok_and(|age| age > MAX_UNUSED)
                    });
                if unused {
                    let _ = fs::remove_file(entry.path());
                }
            }
        }
    }
}

/// The store directory: `explicit` (from [`STAGE_CACHE_VARIABLE`]), or the per-user default; `Ok(None)` when neither can be named, and an error when the store would lie inside the input's Cargo workspace.
fn store_root(
    explicit: Option<std::ffi::OsString>,
    workspace_root: Option<&Path>,
) -> Result<Option<PathBuf>, StoreInsideWorkspace> {
    let explicit = explicit.filter(|value| !value.is_empty());
    let is_explicit = explicit.is_some();
    let root = if let Some(explicit) = explicit {
        PathBuf::from(explicit)
    } else {
        let Some(base) = std::env::var_os("XDG_CACHE_HOME")
            .map(PathBuf::from)
            .filter(|base| base.is_absolute())
            .or_else(|| {
                std::env::var_os("HOME")
                    .map(PathBuf::from)
                    .filter(|home| home.is_absolute())
                    .map(|home| home.join(".cache"))
            })
        else {
            return Ok(None);
        };
        base.join("krs").join("compiled-stages").join(LAYOUT)
    };
    let Ok(root) = std::path::absolute(root) else {
        return Ok(None);
    };
    if let Some(workspace) = workspace_root {
        let resolved = nearest_canonical(&root);
        let workspace = fs::canonicalize(workspace).unwrap_or_else(|_| workspace.to_path_buf());
        if resolved.starts_with(&workspace) {
            return Err(StoreInsideWorkspace {
                store: resolved,
                workspace,
                explicit: is_explicit,
            });
        }
    }
    Ok(Some(root))
}

/// `path` with its longest existing ancestor resolved, so a store that does not exist yet is still placed correctly.
fn nearest_canonical(path: &Path) -> PathBuf {
    let mut missing = Vec::new();
    let mut current = path;
    loop {
        if let Ok(resolved) = fs::canonicalize(current) {
            return missing
                .iter()
                .rev()
                .fold(resolved, |resolved, part| resolved.join(part));
        }
        match (current.parent(), current.file_name()) {
            (Some(parent), Some(name)) => {
                missing.push(name.to_owned());
                current = parent;
            }
            _ => return path.to_path_buf(),
        }
    }
}

fn sha256(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use krs_ir_levels::DefinitionIr;

    /// The key's digest is that of the Definition IR's canonical JSON
    /// (`RunDefinition::definition_sha256`), which is the golden text itself, so every stored
    /// entry's meaning is that of the canonical JSON.
    #[test]
    fn the_definition_digest_is_that_of_the_canonical_json() {
        let golden = include_bytes!("../../../krs-ir-levels/tests/golden/definition_foo_bar.json");
        let definition: DefinitionIr =
            krs_ir::json::from_slice(golden).expect("golden Definition IR");
        let canonical = definition.to_canonical_json().unwrap();
        assert_eq!(canonical.as_bytes(), golden);
    }

    fn key() -> Key {
        Key {
            stage_format: STAGE_FORMAT.to_owned(),
            krs_version: "0.1.0".to_owned(),
            krs: executable(&std::env::current_exe().unwrap(), true).unwrap(),
            definition_ir_sha256: "11".repeat(32),
            spec_module: None,
            hook_modules: Vec::new(),
        }
    }

    /// A key without hook modules leaves the field out, so its text has exactly the fields a key
    /// had before modules existed; one with modules names each module, in namespace order
    /// whatever order they are given in, and a changed module (a changed hook body) is another
    /// key. A spec module's key keeps the modules.
    #[test]
    fn the_key_names_the_hook_modules_and_omits_them_when_there_are_none() {
        let root = PathBuf::from("/nonexistent/stages");
        let plain = StageCache::keyed(root.clone(), key()).unwrap();
        let text = String::from_utf8(serde_json::to_vec(&plain.key).unwrap()).unwrap();
        assert!(!text.contains("hook_modules"), "{text}");
        let mut fields = serde_json::from_str::<serde_json::Map<String, serde_json::Value>>(&text)
            .unwrap()
            .keys()
            .cloned()
            .collect::<Vec<_>>();
        fields.sort();
        assert_eq!(
            fields,
            ["definition_ir_sha256", "krs", "krs_version", "stage_format"]
        );
        let unchanged = StageCache::keyed(root.clone(), key())
            .unwrap()
            .with_hook_modules(&[])
            .unwrap();
        assert_eq!(unchanged.entry, plain.entry);

        let alpha = HookModule::new("ALPHA", b"alpha".as_slice());
        let beta = HookModule::new("BETA", b"beta".as_slice());
        let keyed = |modules: &[HookModule]| {
            StageCache::keyed(root.clone(), key())
                .unwrap()
                .with_hook_modules(modules)
                .unwrap()
        };
        let both = keyed(&[beta.clone(), alpha.clone()]);
        assert_eq!(both.entry, keyed(&[alpha.clone(), beta.clone()]).entry);
        assert_ne!(both.entry, plain.entry);
        assert_eq!(
            both.key
                .hook_modules
                .iter()
                .map(|module| (module.namespace.as_str(), module.sha256.clone()))
                .collect::<Vec<_>>(),
            [("ALPHA", alpha.sha256()), ("BETA", beta.sha256())]
        );
        let changed = HookModule::new("BETA", b"beta, changed".as_slice());
        assert_ne!(keyed(&[alpha.clone(), changed]).entry, both.entry);

        let spec = both.for_spec_module("MAIN-LEMMAS").unwrap();
        assert_eq!(spec.key.hook_modules, both.key.hook_modules);
        assert_ne!(
            spec.entry,
            plain.for_spec_module("MAIN-LEMMAS").unwrap().entry
        );
    }

    #[test]
    fn an_explicit_store_is_used_outside_the_workspace_and_refused_inside_it() {
        let workspace = tempfile::tempdir().expect("temporary workspace");
        let outside = tempfile::tempdir().expect("temporary store");
        let explicit = outside.path().join("stages");
        assert_eq!(
            store_root(Some(explicit.clone().into()), Some(workspace.path())),
            Ok(Some(explicit))
        );
        let inside = workspace.path().join("target").join("stages");
        let refused = store_root(Some(inside.into()), Some(workspace.path()))
            .expect_err("a store inside the workspace is refused");
        let workspace = fs::canonicalize(workspace.path()).unwrap();
        assert_eq!(refused.store, workspace.join("target").join("stages"));
        assert_eq!(refused.workspace, workspace);
        assert!(refused.explicit);
        assert!(
            refused.message().starts_with("KRS_STAGE_CACHE_DIR names `"),
            "{}",
            refused.message()
        );
    }
}
