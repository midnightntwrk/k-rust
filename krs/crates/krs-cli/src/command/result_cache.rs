use super::output::{prepare_output, remove_other_emitted, write_output_if_different};
use super::{CommandError, CommandOutcome, CommandRequest, Counters, OutputArtifact};
use crate::{Backend, FacetSelector, KrsCfg, RegistrationMode};
use krs_compiler::ARTIFACT_MARKER_FILE;
use krs_ir::measure::CollectorReadSet;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufWriter, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::time::UNIX_EPOCH;

/// 6: the request key names `emit-k`'s artifact selection (`ir`). Writing the record without
/// first assembling it in memory leaves its format unchanged.
const SCHEMA: u32 = 6;

#[derive(Serialize)]
struct CacheRequest<'a> {
    command: &'static str,
    manifest_path: &'a [u8],
    root: &'a FacetSelector,
    dependencies: &'a [FacetSelector],
    cfg: &'a [KrsCfg],
    backend: Option<&'static str>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    partition: bool,
    registration: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    profile: Option<&'static str>,
    /// The judgements `krs check` makes beside its own under the environment
    /// (`KRS_CHECK_AGREEMENT=1`, `KRS_CHECK_EXPANDS=1`): an outcome stored without one was never
    /// judged by it, so it is not restored where the judgement is asked for.
    #[serde(skip_serializing_if = "<[_]>::is_empty")]
    judged: Vec<&'static str>,
    /// `emit-k`'s artifact selection: whether the three IRs are written (`--ir`). An outcome
    /// stored without them cannot restore them, and one stored with them would restore files
    /// the request did not ask for, so each selection is a request of its own.
    #[serde(skip_serializing_if = "Option::is_none")]
    ir: Option<bool>,
}

pub(super) struct ResultCache {
    path: PathBuf,
    collector: PathBuf,
}

#[derive(Serialize, Deserialize)]
struct Image {
    schema: u32,
    request: String,
    krs: Executable,
    collector: Executable,
    read_set: CollectorReadSet,
    counters_recorded: bool,
    counters: BTreeMap<String, u64>,
    warnings: crate::DiagnosticReports,
    stdout_len: usize,
    stdout_sha256: String,
    files: Vec<FileEntry>,
}

/// The identity of an executable file: a rebuild or reinstall changes it.
#[derive(Clone, Serialize, Deserialize, PartialEq, Eq)]
pub(super) struct Executable {
    path: PathBuf,
    dev: u64,
    ino: u64,
    size: u64,
    mtime_ns: u128,
    version: Option<String>,
}

#[derive(Serialize, Deserialize)]
struct FileEntry {
    name: String,
    len: usize,
    sha256: String,
}

impl ResultCache {
    pub(super) fn new(directory: &Path, collector: &Path, request: &CommandRequest) -> Self {
        let kind = request.command.kind().as_str();
        let partition = if request.command.partition() {
            "-partition"
        } else {
            ""
        };
        let name = match request.command.backend() {
            Some(backend) => format!("krs-result-{kind}-{}{partition}.bin", backend.as_str()),
            None => format!("krs-result-{kind}{partition}.bin"),
        };
        Self {
            path: directory.join(name),
            collector: collector.to_path_buf(),
        }
    }

    pub(super) fn restore(
        &self,
        request: &CommandRequest,
        counters: &mut Counters,
    ) -> Result<Option<CommandOutcome>, CommandError> {
        let Ok(bytes) = fs::read(&self.path) else {
            return Ok(None);
        };
        let Some((image, body)) = decode(&bytes) else {
            return Ok(None);
        };
        if image.schema != SCHEMA
            || image.request != request_key(request)
            || (counters.is_enabled() && !image.counters_recorded)
            || std::env::current_exe()
                .ok()
                .and_then(|path| executable(&path, true))
                .as_ref()
                != Some(&image.krs)
            || executable(&self.collector, false).as_ref() != Some(&image.collector)
            || !read_set_matches(&image.read_set)
        {
            return Ok(None);
        }
        let Some(stdout) = body.get(..image.stdout_len) else {
            return Ok(None);
        };
        if sha256(stdout) != image.stdout_sha256 {
            return Ok(None);
        }
        let mut tail = &body[image.stdout_len..];
        let mut files = Vec::new();
        let mut names = BTreeSet::new();
        for file in image.files {
            if !valid_name(&file.name) || !names.insert(file.name.clone()) {
                return Ok(None);
            }
            let Some(contents) = tail.get(..file.len) else {
                return Ok(None);
            };
            if sha256(contents) != file.sha256 {
                return Ok(None);
            }
            files.push((file.name, contents));
            tail = &tail[file.len..];
        }
        if !tail.is_empty() {
            return Ok(None);
        }
        if let Some(directory) = request.command.output() {
            prepare_output(directory)?;
            for (name, contents) in &files {
                write_output_if_different(directory, name, contents)?;
            }
            if let super::Command::EmitK { .. } = request.command {
                remove_other_emitted(directory, files.iter().map(|(name, _)| name.as_str()))?;
            }
        } else if !files.is_empty() {
            return Ok(None);
        }
        for (name, value) in image.counters {
            counters.set(name, value);
        }
        Ok(Some(CommandOutcome {
            stderr: Vec::new(),
            exit_code: 0,
            stdout: stdout.to_vec(),
            warnings: image.warnings,
        }))
    }

    pub(super) fn store(
        &self,
        request: &CommandRequest,
        outcome: &CommandOutcome,
        artifacts: &[OutputArtifact],
        read_set: &CollectorReadSet,
        counters: &Counters,
    ) {
        let Some(krs) = std::env::current_exe()
            .ok()
            .and_then(|path| executable(&path, true))
        else {
            return;
        };
        let Some(collector) = executable(&self.collector, false) else {
            return;
        };
        let mut files = Vec::new();
        let mut names = BTreeSet::new();
        for (name, bytes) in artifacts {
            if !valid_name(name) || !names.insert(name) {
                return;
            }
            files.push(FileEntry {
                name: name.clone(),
                len: bytes.len(),
                sha256: sha256(bytes),
            });
        }
        let image = Image {
            schema: SCHEMA,
            request: request_key(request),
            krs,
            collector,
            read_set: read_set.clone(),
            counters_recorded: counters.is_enabled(),
            counters: counters.values().clone(),
            warnings: outcome.warnings.clone(),
            stdout_len: outcome.stdout.len(),
            stdout_sha256: sha256(&outcome.stdout),
            files,
        };
        let Ok(header) = serde_json::to_vec(&image) else {
            return;
        };
        let temporary = self
            .path
            .with_extension(format!("tmp-{}", std::process::id()));
        // The record is written piece by piece from the outcome and the artifacts it copies,
        // so storing it holds no second copy of them.
        let written = fs::File::create(&temporary).and_then(|file| {
            let mut writer = BufWriter::new(file);
            writer.write_all(&(header.len() as u64).to_le_bytes())?;
            writer.write_all(&header)?;
            writer.write_all(&outcome.stdout)?;
            for (_, bytes) in artifacts {
                writer.write_all(bytes)?;
            }
            writer
                .into_inner()
                .map_err(std::io::IntoInnerError::into_error)?;
            Ok(())
        });
        if written.is_ok() {
            let _ = fs::rename(&temporary, &self.path);
        }
        let _ = fs::remove_file(temporary);
    }
}

fn decode(bytes: &[u8]) -> Option<(Image, &[u8])> {
    let length = usize::try_from(u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?)).ok()?;
    let header = bytes.get(8..8usize.checked_add(length)?)?;
    Some((
        serde_json::from_slice(header).ok()?,
        bytes.get(8 + length..)?,
    ))
}

fn request_key(request: &CommandRequest) -> String {
    let CommandRequest {
        command,
        manifest_path,
        root,
        dependencies,
        cfg,
        registration,
        no_reuse: _,
        message_format: _,
        profile,
    } = request;
    let key = CacheRequest {
        command: command.kind().as_str(),
        manifest_path: manifest_path.as_os_str().as_bytes(),
        root,
        dependencies,
        cfg,
        backend: command.backend().map(Backend::as_str),
        partition: command.partition(),
        registration: match registration {
            RegistrationMode::Inventory => "inventory",
            RegistrationMode::Explicit => "explicit",
        },
        profile: profile.map(krs_ir::RawKProfile::as_str),
        judged: match command {
            super::Command::Check { deny_assumed, .. } => [
                ("agreement", super::agreement::enabled()),
                ("expands", super::check_expands()),
                ("deny-assumed", *deny_assumed),
            ]
            .into_iter()
            .filter_map(|(judgement, enabled)| enabled.then_some(judgement))
            .collect(),
            _ => Vec::new(),
        },
        ir: match command {
            super::Command::EmitK { ir, .. } => Some(*ir),
            _ => None,
        },
    };
    serde_json::to_string(&key).expect("cache request serialization cannot fail")
}

/// What of a request selects the composition the frontend lowers, and so the prepared
/// definition ([`super::definition_cache`]): the manifest, the root facet, the dependency
/// facets (those the command line gives and those the root facet declares, which
/// [`super::composed_request`] adds), the KRS cfg values, the registration mode, and the raw-K
/// profile. The command and its options are not read by the frontend.
pub(super) fn composition_key(request: &CommandRequest) -> String {
    #[derive(Serialize)]
    struct Composition<'a> {
        manifest_path: &'a [u8],
        root: &'a FacetSelector,
        dependencies: &'a [FacetSelector],
        cfg: &'a [KrsCfg],
        registration: &'static str,
        profile: Option<&'static str>,
    }
    let CommandRequest {
        command: _,
        manifest_path,
        root,
        dependencies,
        cfg,
        registration,
        no_reuse: _,
        message_format: _,
        profile,
    } = request;
    let key = Composition {
        manifest_path: manifest_path.as_os_str().as_bytes(),
        root,
        dependencies,
        cfg,
        registration: match registration {
            RegistrationMode::Inventory => "inventory",
            RegistrationMode::Explicit => "explicit",
        },
        profile: profile.map(krs_ir::RawKProfile::as_str),
    };
    serde_json::to_string(&key).expect("composition key serialization cannot fail")
}

pub(super) fn executable(path: &Path, krs: bool) -> Option<Executable> {
    let metadata = fs::metadata(path).ok()?;
    let modified = metadata.modified().ok()?.duration_since(UNIX_EPOCH).ok()?;
    Some(Executable {
        path: path.to_path_buf(),
        dev: metadata.dev(),
        ino: metadata.ino(),
        size: metadata.len(),
        mtime_ns: modified.as_nanos(),
        version: krs.then(|| env!("CARGO_PKG_VERSION").to_owned()),
    })
}

/// Whether every file `read_set` names still has the content it had, and every path it probed
/// still resolves as it did.
pub(super) fn read_set_matches(read_set: &CollectorReadSet) -> bool {
    for (path, expected) in &read_set.files {
        let Ok(bytes) = fs::read(path) else {
            return false;
        };
        if sha256(&bytes) != *expected {
            return false;
        }
    }
    for probe in &read_set.probes {
        if fs::canonicalize(&probe.path).ok() != probe.canonical
            || probe.path.is_file() != probe.is_file
        {
            return false;
        }
    }
    if !read_set.workspace_dependencies.is_empty() {
        let mut manifests = std::collections::BTreeMap::<&Path, toml_edit::Document<String>>::new();
        for check in &read_set.workspace_dependencies {
            let document = match manifests.entry(&check.manifest) {
                std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                std::collections::btree_map::Entry::Vacant(entry) => {
                    let Ok(text) = fs::read_to_string(&check.manifest) else {
                        return false;
                    };
                    let Ok(parsed) = text.parse::<toml_edit::Document<String>>() else {
                        return false;
                    };
                    entry.insert(parsed)
                }
            };
            let Some(workspace) = document
                .get("workspace")
                .and_then(toml_edit::Item::as_table_like)
            else {
                return false;
            };
            if let Some(member) = &check.member_manifest {
                let root_dir = check.manifest.parent().unwrap_or(Path::new(""));
                if workspace_excludes(workspace, root_dir, member) {
                    return false;
                }
            }
            let current = workspace
                .get("dependencies")
                .and_then(toml_edit::Item::as_table_like)
                .and_then(|deps| deps.get(&check.key))
                .map(|dependency| {
                    dependency
                        .get("package")
                        .and_then(toml_edit::Item::as_str)
                        .unwrap_or(&check.key)
                });
            if current != check.package.as_deref() {
                return false;
            }
        }
    }
    true
}

fn workspace_excludes(
    workspace: &dyn toml_edit::TableLike,
    root: &Path,
    manifest: &Path,
) -> bool {
    let lists_package = |key: &str| {
        workspace
            .get(key)
            .and_then(toml_edit::Item::as_array)
            .is_some_and(|entries| {
                entries
                    .iter()
                    .filter_map(toml_edit::Value::as_str)
                    .any(|entry| manifest.starts_with(root.join(entry)))
            })
    };
    lists_package("exclude") && !lists_package("members")
}

pub(super) fn sha256(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}
fn valid_name(name: &str) -> bool {
    !name.is_empty() && !name.contains('/') && !name.contains('\\') && name != ARTIFACT_MARKER_FILE
}
