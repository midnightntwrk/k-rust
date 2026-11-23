//! `krs bundle`: the files a page needs to run a definition in the browser, and a loader.
//!
//! A shipped language is three things (the hook-modules design, HM-60): the generic engine
//! k-rust-wasm, the compiled definition, and the hook modules. A bundle holds each, unmodified:
//!
//! - **k-rust-wasm**: the wasm-bindgen output of `crates/k-rust-wasm` (`npm run build:wasm`, or
//!   `build:wasm:dev`, writes it to `generated/`), its module `bindings_bg.wasm` and the glue
//!   `bindings.js` generated with it, copied from the directory `--k-rust-wasm` names. The engine
//!   is one build for every language, so it is an input of the command, as a toolchain is: krs
//!   does not run wasm-pack or npm, and a page that ships several languages ships one engine.
//!   The glue is part of the engine: its import shims are generated for that module and no other.
//! - **the definition**: `definition.kore`, the KORE text a desktop `krs run`, `search` or
//!   `prove` hands its backend: the [`krs_exec::CompiledStage`] of the Definition IR, compiled
//!   by [`krs_exec::CompiledStage::compile`] as a desktop run compiles it (`exec.rs`
//!   `compiled_stage`), which `Semantics::from_stage` parses. Its main module, which a backend is
//!   created on, is in the manifest. Beside it, `rewrite-order.json` is the order in which a run
//!   tries the rewrite rules of one priority ([`krs_exec::CompiledStage::item_rewrite_order`]): a
//!   desktop run computes it from the sentences' provenance, which the KORE text does not carry,
//!   so the bundle carries it and k-rust-wasm applies it (`createBackendWasm`'s `rewriteOrder`),
//!   and a step where several rules of one priority apply takes the same rule on both hosts.
//! - **the hook modules**: the stripped bytes [`hooks_build::build_hook_modules`] builds for
//!   the definition, the bytes a desktop run loads, one per namespace, under
//!   `hooks/<NAMESPACE>.wasm`. Each one's SHA-256 is its identity (`docs/hook-module-abi.md`).
//!   A browser host may run an instrumented copy (HM-60b); the bundle ships the original, whose
//!   digest the identity is.
//!
//! Beside them, `manifest.json` ([`FORMAT`]) lists every file with its length and SHA-256, so
//! that a page checks what it loads, and `loader.js` ([`LOADER_SOURCE`]) is the page's side:
//! it reads the manifest, checks each file's digest, initializes k-rust-wasm from the checked
//! bytes, loads each hook module through the page's `HookHost`
//! (`krs/browser/worker/src/hooks.ts`), checks the identity k-rust-wasm computes against the
//! manifest, then creates the backend on the definition with the rewrite order, evaluated with
//! a table that serves the registered modules.
//!
//! The output directory is KRS-owned, as `build`'s is: an existing non-empty directory must
//! carry KRS's marker. The manifest is removed first and written last, so a directory with a
//! manifest holds the files it lists; a hook module an earlier bundle wrote that this one does
//! not is removed.

use super::output::{prepare_output, write_output, write_output_if_different};
use super::result_cache::sha256;
use super::{CommandError, CommandOutcome, hooks_build, native_command_error, require_route};
use crate::{CollectorPlan, CommandRequest, DiagnosticReports};
use krs_ir::measure::{Measurement, Timings};
use serde::Serialize;
use std::fs;
use std::io;
use std::path::Path;

/// The format of `manifest.json`; a change to the layout or to what an entry states changes it.
pub(crate) const FORMAT: &str = "krs-browser-bundle/2";

/// The manifest's file name.
const MANIFEST: &str = "manifest.json";

/// The loader's file name.
const LOADER: &str = "loader.js";

/// The loader a bundle carries, unchanged.
pub(crate) const LOADER_SOURCE: &str = include_str!("bundle/loader.js");

/// The definition's file name.
const DEFINITION: &str = "definition.kore";

/// The rewrite order's file name: a JSON array of `UNIQUE_ID`s.
const REWRITE_ORDER: &str = "rewrite-order.json";

/// The directory of the engine's two files, in the bundle.
const ENGINE_DIRECTORY: &str = "k-rust-wasm";

/// The engine's module, as wasm-pack names it under `--out-name bindings`
/// (`crates/k-rust-wasm/package.json`).
const ENGINE_WASM: &str = "bindings_bg.wasm";

/// The engine's wasm-bindgen glue, generated with [`ENGINE_WASM`].
const ENGINE_GLUE: &str = "bindings.js";

/// The directory of the hook modules, in the bundle.
const HOOKS_DIRECTORY: &str = "hooks";

/// The extension of a hook module's file.
const HOOK_EXTENSION: &str = "wasm";

/// A WebAssembly binary's preamble: the magic number and version 1.
const WASM_PREAMBLE: [u8; 8] = *b"\0asm\x01\0\0\0";

/// The engine's two files, as read from the directory `--k-rust-wasm` names.
#[derive(Debug)]
pub(super) struct Engine {
    wasm: Vec<u8>,
    glue: Vec<u8>,
}

impl Engine {
    /// The engine in `directory`: its module, which must be a WebAssembly binary, and its glue.
    ///
    /// # Errors
    ///
    /// A file that cannot be read, or a module that is not a WebAssembly binary.
    pub(super) fn read(directory: &Path) -> Result<Self, CommandError> {
        let read = |name: &str| {
            let path = directory.join(name);
            fs::read(&path).map_err(|source| CommandError::Io { path, source })
        };
        let wasm = read(ENGINE_WASM)?;
        if !wasm.starts_with(&WASM_PREAMBLE) {
            return Err(CommandError::InvalidRequest(format!(
                "`{}` is not a WebAssembly binary: --k-rust-wasm names the directory wasm-pack writes k-rust-wasm to (crates/k-rust-wasm/generated after `npm run build:wasm`)",
                directory.join(ENGINE_WASM).display()
            )));
        }
        let glue = read(ENGINE_GLUE)?;
        Ok(Self { wasm, glue })
    }
}

/// The compiled definition: the KORE text a desktop run's backend parses, its main module, and
/// the order of its rewrite rules.
#[derive(Debug)]
pub(super) struct CompiledDefinition {
    kore: String,
    main_module: String,
    /// [`krs_exec::CompiledStage::item_rewrite_order`].
    rewrite_order: Vec<String>,
    /// The SHA-256 of the Definition IR's canonical JSON it was compiled from, when it has one
    /// (the stage cache's key).
    definition_ir_sha256: Option<String>,
}

/// One file of the bundle: its path in the bundle and its bytes.
#[derive(Debug)]
struct File {
    path: String,
    bytes: Vec<u8>,
}

impl File {
    fn entry(&self) -> FileEntry<'_> {
        FileEntry {
            path: &self.path,
            sha256: sha256(&self.bytes),
            bytes: self.bytes.len(),
        }
    }
}

/// A bundle's files, before they are written.
#[derive(Debug)]
pub(super) struct Bundle {
    engine_wasm: File,
    engine_glue: File,
    definition: File,
    rewrite_order: File,
    main_module: String,
    definition_ir_sha256: Option<String>,
    /// Each module's namespace, file, and identity as the build computed it.
    hook_modules: Vec<(String, File, String)>,
    loader: File,
}

/// `manifest.json`.
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Manifest<'a> {
    format: &'static str,
    engine: EngineEntry<'a>,
    definition: DefinitionEntry<'a>,
    hook_modules: Vec<HookModuleEntry<'a>>,
    loader: FileEntry<'a>,
}

#[derive(Serialize)]
struct EngineEntry<'a> {
    wasm: FileEntry<'a>,
    glue: FileEntry<'a>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct DefinitionEntry<'a> {
    #[serde(flatten)]
    file: FileEntry<'a>,
    main_module: &'a str,
    definition_ir_sha256: Option<&'a str>,
    rewrite_order: FileEntry<'a>,
}

#[derive(Serialize)]
struct HookModuleEntry<'a> {
    namespace: &'a str,
    #[serde(flatten)]
    file: FileEntry<'a>,
}

#[derive(Serialize)]
struct FileEntry<'a> {
    path: &'a str,
    /// 64 lowercase hexadecimal digits.
    sha256: String,
    bytes: usize,
}

impl Bundle {
    /// The bundle of `engine`, `definition` and `hook_modules`.
    ///
    /// # Errors
    ///
    /// A hook module whose namespace cannot be a file name, or whose recorded identity is not
    /// the SHA-256 of its bytes.
    pub(super) fn new(
        engine: Engine,
        definition: CompiledDefinition,
        hook_modules: Vec<hooks_build::HookModule>,
    ) -> Result<Self, CommandError> {
        let hook_modules = hook_modules
            .into_iter()
            .map(|module| {
                if !file_name_segment(&module.namespace) {
                    return Err(CommandError::InvalidRequest(format!(
                        "the hook namespace `{}` cannot name a file of the bundle",
                        module.namespace
                    )));
                }
                if sha256(&module.bytes) != module.sha256 {
                    return Err(CommandError::InvalidRequest(format!(
                        "the hook module of `{}` does not have the identity its build recorded, {}",
                        module.namespace, module.sha256
                    )));
                }
                let file = File {
                    path: hook_path(&module.namespace),
                    bytes: module.bytes,
                };
                Ok((module.namespace, file, module.sha256))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut rewrite_order =
            serde_json::to_vec(&definition.rewrite_order).expect("a list of strings serializes");
        rewrite_order.push(b'\n');
        Ok(Self {
            engine_wasm: File {
                path: format!("{ENGINE_DIRECTORY}/{ENGINE_WASM}"),
                bytes: engine.wasm,
            },
            engine_glue: File {
                path: format!("{ENGINE_DIRECTORY}/{ENGINE_GLUE}"),
                bytes: engine.glue,
            },
            definition: File {
                path: DEFINITION.to_owned(),
                bytes: definition.kore.into_bytes(),
            },
            rewrite_order: File {
                path: REWRITE_ORDER.to_owned(),
                bytes: rewrite_order,
            },
            main_module: definition.main_module,
            definition_ir_sha256: definition.definition_ir_sha256,
            hook_modules,
            loader: File {
                path: LOADER.to_owned(),
                bytes: LOADER_SOURCE.as_bytes().to_vec(),
            },
        })
    }

    /// The files other than the manifest, in the order the manifest lists them.
    fn files(&self) -> impl Iterator<Item = &File> {
        [
            &self.engine_wasm,
            &self.engine_glue,
            &self.definition,
            &self.rewrite_order,
        ]
        .into_iter()
        .chain(self.hook_modules.iter().map(|(_, file, _)| file))
        .chain(std::iter::once(&self.loader))
    }

    /// `manifest.json`'s text: pretty JSON with a final newline.
    fn manifest(&self) -> String {
        let manifest = Manifest {
            format: FORMAT,
            engine: EngineEntry {
                wasm: self.engine_wasm.entry(),
                glue: self.engine_glue.entry(),
            },
            definition: DefinitionEntry {
                file: self.definition.entry(),
                main_module: &self.main_module,
                definition_ir_sha256: self.definition_ir_sha256.as_deref(),
                rewrite_order: self.rewrite_order.entry(),
            },
            hook_modules: self
                .hook_modules
                .iter()
                .map(|(namespace, file, _)| HookModuleEntry {
                    namespace,
                    file: file.entry(),
                })
                .collect(),
            loader: self.loader.entry(),
        };
        let mut text = serde_json::to_string_pretty(&manifest)
            .expect("the manifest is strings and numbers, which serialize");
        text.push('\n');
        text
    }

    /// Writes the bundle into the KRS-owned directory `output`.
    ///
    /// # Errors
    ///
    /// A directory that is not KRS's, or a filesystem failure.
    pub(super) fn write(&self, output: &Path) -> Result<(), CommandError> {
        prepare_output(output)?;
        remove_if_present(&output.join(MANIFEST))?;
        for directory in [ENGINE_DIRECTORY, HOOKS_DIRECTORY] {
            let path = output.join(directory);
            fs::create_dir_all(&path).map_err(|source| CommandError::Io { path, source })?;
        }
        for file in self.files() {
            write_output_if_different(output, &file.path, &file.bytes)?;
        }
        self.remove_other_hook_modules(&output.join(HOOKS_DIRECTORY))?;
        write_output(output, MANIFEST, self.manifest().as_bytes())
    }

    /// Removes from `directory` every hook module file this bundle does not hold: it is an
    /// earlier bundle's, and beside this manifest it would read as this definition's.
    fn remove_other_hook_modules(&self, directory: &Path) -> Result<(), CommandError> {
        let entries = fs::read_dir(directory).map_err(|source| CommandError::Io {
            path: directory.to_path_buf(),
            source,
        })?;
        for entry in entries {
            let entry = entry.map_err(|source| CommandError::Io {
                path: directory.to_path_buf(),
                source,
            })?;
            let path = entry.path();
            let is_module = path
                .extension()
                .is_some_and(|extension| extension == HOOK_EXTENSION);
            let name = entry.file_name();
            let held = self.hook_modules.iter().any(|(namespace, _, _)| {
                name.to_str() == Some(format!("{namespace}.{HOOK_EXTENSION}").as_str())
            });
            if is_module && !held {
                remove_if_present(&path)?;
            }
        }
        Ok(())
    }

    /// What `krs bundle` prints: the files written, the manifest last.
    fn stdout(&self) -> String {
        let mut written = self
            .files()
            .map(|file| file.path.as_str())
            .collect::<Vec<_>>();
        written.push(MANIFEST);
        format!("bundled {}\n", written.join(", "))
    }
}

/// A hook module's path in the bundle.
fn hook_path(namespace: &str) -> String {
    format!("{HOOKS_DIRECTORY}/{namespace}.{HOOK_EXTENSION}")
}

/// Whether `segment` is one plain file name on every host: ASCII letters, digits, `_` and `-`.
fn file_name_segment(segment: &str) -> bool {
    !segment.is_empty()
        && segment
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'-')
}

fn remove_if_present(path: &Path) -> Result<(), CommandError> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(source) => Err(CommandError::Io {
            path: path.to_path_buf(),
            source,
        }),
    }
}

/// The definition `definition` compiled as a desktop run compiles it: its stage, by
/// [`krs_exec::CompiledStage::compile`], the function `exec.rs`'s `compiled_stage` compiles with,
/// so what changes the desktop's compilation changes the bundle's.
fn compile(
    definition: &super::RunDefinition,
    timings: &mut Timings,
) -> Result<CompiledDefinition, CommandError> {
    let stage = krs_exec::CompiledStage::compile(definition.definition(), timings).map_err(
        |error| match (error, definition.source_map()) {
            (krs_exec::ExecError::Compile(error), Some(source_map)) => {
                native_command_error(source_map, error)
            }
            (krs_exec::ExecError::Compile(error), None) => CommandError::Native(error),
            (error, _) => CommandError::Exec(error),
        },
    )?;
    Ok(CompiledDefinition {
        kore: stage.definition_kore().to_owned(),
        main_module: stage.main_module().to_owned(),
        rewrite_order: stage.item_rewrite_order(),
        definition_ir_sha256: definition.definition_sha256().map(str::to_owned),
    })
}

/// `krs bundle` of `request`, whose collector `executable` Cargo has just brought up to date in
/// `collector_directory`: the engine in `k_rust_wasm` read first, then the definition prepared
/// (or restored) as the executing commands prepare it, the definition compiled, its hook
/// modules built, and the bundle written to `output`. The definition's warnings are reported with
/// the outcome or the failure.
#[expect(
    clippy::too_many_arguments,
    reason = "The bundle takes execute_composed's plan, collector and metadata, and its two paths."
)]
pub(super) fn execute(
    request: &CommandRequest,
    k_rust_wasm: &Path,
    output: &Path,
    plan: &CollectorPlan,
    collector_directory: &Path,
    executable: &Path,
    metadata: &crate::CargoMetadata,
    measurement: &mut Measurement,
) -> Result<CommandOutcome, CommandError> {
    let engine = measurement
        .timings
        .try_span("bundle.engine", |_| Engine::read(k_rust_wasm))?;
    let (definition, unstored) = super::run_definition(
        request,
        plan,
        collector_directory,
        executable,
        metadata,
        Some(plan),
        measurement,
    )?;
    if let Some(unstored) = unstored {
        unstored.store(&definition);
    }
    let warnings: DiagnosticReports = definition.warnings().clone();
    let bundled = bundle_definition(&definition, engine, plan, metadata, output, measurement);
    measurement.timings.span("release", |_| drop(definition));
    match bundled {
        Ok(stdout) => Ok(CommandOutcome {
            stdout: stdout.into_bytes(),
            stderr: Vec::new(),
            exit_code: 0,
            warnings,
        }),
        Err(error) => Err(error.warned(warnings)),
    }
}

/// The bundle of `definition` with `engine` written to `output`, and what `krs bundle` prints.
fn bundle_definition(
    definition: &super::RunDefinition,
    engine: Engine,
    plan: &CollectorPlan,
    metadata: &crate::CargoMetadata,
    output: &Path,
    measurement: &mut Measurement,
) -> Result<String, CommandError> {
    // The browser's backend is k-rust's, as the desktop run's is.
    require_route(definition.definition(), krs_k_rust::Route::NativeRust)?;
    // The compile first: it refuses what no module build would change.
    let compiled = compile(definition, &mut measurement.timings)?;
    let hook_modules =
        hooks_build::build_hook_modules(plan, definition.definition(), metadata, measurement)?;
    let bundle = Bundle::new(engine, compiled, hook_modules)?;
    measurement
        .timings
        .try_span("bundle.write", |_| bundle.write(output))?;
    for file in bundle.files() {
        measurement
            .counters
            .set(format!("bundle.bytes.{}", file.path), file.bytes.len());
    }
    Ok(bundle.stdout())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn wasm(body: &[u8]) -> Vec<u8> {
        [&WASM_PREAMBLE[..], body].concat()
    }

    fn module(namespace: &str, bytes: Vec<u8>) -> hooks_build::HookModule {
        hooks_build::HookModule {
            namespace: namespace.to_owned(),
            sha256: sha256(&bytes),
            bytes,
            #[cfg(feature = "kink")]
            path: std::path::PathBuf::new(),
        }
    }

    fn bundle(hook_modules: Vec<hooks_build::HookModule>) -> Bundle {
        Bundle::new(
            Engine {
                wasm: wasm(b"engine"),
                glue: b"export default async function init() {}\n".to_vec(),
            },
            CompiledDefinition {
                kore: "[] module MAIN endmodule []\n".to_owned(),
                main_module: "MAIN".to_owned(),
                rewrite_order: vec!["second".to_owned(), "first".to_owned()],
                definition_ir_sha256: Some("ab".repeat(32)),
            },
            hook_modules,
        )
        .expect("a valid bundle")
    }

    #[test]
    fn the_manifest_lists_every_file_with_its_digest_and_length() {
        let bundle = bundle(vec![module("PROJ", wasm(b"proj"))]);
        let manifest: serde_json::Value =
            serde_json::from_str(&bundle.manifest()).expect("the manifest is JSON");
        assert_eq!(manifest["format"], FORMAT);
        let entries = [
            (&manifest["engine"]["wasm"], &bundle.engine_wasm),
            (&manifest["engine"]["glue"], &bundle.engine_glue),
            (&manifest["definition"], &bundle.definition),
            (
                &manifest["definition"]["rewriteOrder"],
                &bundle.rewrite_order,
            ),
            (&manifest["hookModules"][0], &bundle.hook_modules[0].1),
            (&manifest["loader"], &bundle.loader),
        ];
        for (entry, file) in entries {
            assert_eq!(entry["path"], file.path.as_str());
            assert_eq!(entry["sha256"], sha256(&file.bytes));
            assert_eq!(entry["bytes"], file.bytes.len());
        }
        assert_eq!(manifest["definition"]["mainModule"], "MAIN");
        assert_eq!(
            manifest["definition"]["definitionIrSha256"],
            "ab".repeat(32)
        );
        // The order is the stage's, unchanged: a JSON array with a final newline.
        assert_eq!(bundle.rewrite_order.path, REWRITE_ORDER);
        assert_eq!(bundle.rewrite_order.bytes, b"[\"second\",\"first\"]\n");
        assert_eq!(manifest["hookModules"][0]["namespace"], "PROJ");
        assert_eq!(manifest["hookModules"][0]["path"], "hooks/PROJ.wasm");
        // The module's entry names its identity: the digest of the bytes shipped, which are the
        // bytes built.
        assert_eq!(
            manifest["hookModules"][0]["sha256"],
            bundle.hook_modules[0].2
        );
        assert!(bundle.manifest().ends_with("}\n"));
    }

    #[test]
    fn a_module_whose_identity_or_namespace_is_wrong_is_refused() {
        let engine = || Engine {
            wasm: wasm(b""),
            glue: Vec::new(),
        };
        let definition = || CompiledDefinition {
            kore: String::new(),
            main_module: "MAIN".to_owned(),
            rewrite_order: Vec::new(),
            definition_ir_sha256: None,
        };
        let mut wrong = module("PROJ", wasm(b"a"));
        wrong.sha256 = sha256(b"another module");
        assert!(Bundle::new(engine(), definition(), vec![wrong]).is_err());
        for namespace in ["", "../PROJ", "PROJ/X", "PROJ.X"] {
            assert!(
                Bundle::new(engine(), definition(), vec![module(namespace, wasm(b""))]).is_err(),
                "{namespace:?}"
            );
        }
    }

    #[test]
    fn the_engine_must_be_a_wasm_binary_beside_its_glue() {
        let directory = tempfile::tempdir().expect("a temporary directory");
        assert!(matches!(
            Engine::read(directory.path()),
            Err(CommandError::Io { .. })
        ));
        fs::write(directory.path().join(ENGINE_WASM), b"not wasm").expect("written");
        fs::write(directory.path().join(ENGINE_GLUE), b"").expect("written");
        assert!(matches!(
            Engine::read(directory.path()),
            Err(CommandError::InvalidRequest(_))
        ));
        fs::write(directory.path().join(ENGINE_WASM), wasm(b"x")).expect("written");
        let engine = Engine::read(directory.path()).expect("an engine");
        assert_eq!(engine.wasm, wasm(b"x"));
    }

    #[test]
    fn the_bundle_is_written_unchanged_and_replaces_an_earlier_one() {
        let directory = tempfile::tempdir().expect("a temporary directory");
        let output = directory.path().join("bundle");
        bundle(vec![
            module("OLD", wasm(b"old")),
            module("PROJ", wasm(b"proj")),
        ])
        .write(&output)
        .expect("written");
        assert!(output.join("hooks/OLD.wasm").is_file());
        // A file of the user's beside the modules is kept.
        fs::write(output.join("hooks/notes.txt"), b"mine").expect("written");
        let bundle = bundle(vec![module("PROJ", wasm(b"proj 2"))]);
        bundle.write(&output).expect("written");
        for file in bundle.files() {
            assert_eq!(
                fs::read(output.join(&file.path)).expect("read"),
                file.bytes,
                "{}",
                file.path
            );
        }
        assert_eq!(
            fs::read_to_string(output.join(MANIFEST)).expect("read"),
            bundle.manifest()
        );
        assert!(!output.join("hooks/OLD.wasm").exists());
        assert!(output.join("hooks/notes.txt").is_file());
        assert_eq!(
            bundle.stdout(),
            "bundled k-rust-wasm/bindings_bg.wasm, k-rust-wasm/bindings.js, definition.kore, \
             rewrite-order.json, hooks/PROJ.wasm, loader.js, manifest.json\n"
        );
    }

    #[test]
    fn a_directory_that_is_not_krs_is_not_written() {
        let directory = tempfile::tempdir().expect("a temporary directory");
        fs::write(directory.path().join("mine.txt"), b"mine").expect("written");
        assert!(matches!(
            bundle(Vec::new()).write(directory.path()),
            Err(CommandError::UnsafeOutput(_))
        ));
        assert!(!directory.path().join(MANIFEST).exists());
    }

    #[test]
    fn the_loader_reads_the_manifest_this_command_writes() {
        // The loader checks the format and reads the manifest's keys by these names.
        for name in [
            FORMAT,
            MANIFEST,
            "engine",
            "glue",
            "definition",
            "mainModule",
            "rewriteOrder",
            "hookModules",
            "namespace",
            "sha256",
            "bytes",
            "path",
        ] {
            assert!(LOADER_SOURCE.contains(name), "{name}");
        }
    }
}
