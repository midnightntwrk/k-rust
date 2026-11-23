//! `--hook-module PATH` of `krust kcompile`, `krun` and `kprove`: the hook modules a definition's
//! hook table serves beside the default table (`docs/hook-module-abi.md`).
//!
//! A module is read, validated and loaded once per command, before anything is compiled
//! ([`HookModules::load`]): the static check, one instantiation and the manifest's check
//! (`k_rust_hook_wasmtime`, "Loading"), and a namespace check against the reserved namespaces,
//! the default table's and those of the modules given before it. A module the loader refuses
//! fails the command with the loader's diagnostic.
//!
//! What a loaded module changes:
//!
//! - **emission** (`kcompile`, and `krun` and `kprove` of a source definition): the namespaces the
//!   modules serve are admitted as hooked symbols together with the default ones, or with those
//!   `--hook-namespaces` names ([`HookModules::hook_namespaces`]). The modules serve the Rust
//!   backend's table only, so another backend refuses them;
//! - **evaluation** (`krun`, `kprove`, and `kcompile`'s load-time checks, which load the definition
//!   as `krun` does): the definition is internalized with [`HookModules::table`], the default
//!   table's providers followed by one provider per module;
//! - **reports**: `krun --timings` and `kprove --timings` name each module by its identity, the
//!   SHA-256 digest of its bytes, which the validator requires to be the stripped module
//!   ([`HookModuleReport`]); `kprove` prints them before its claims, names the providers of the
//!   hooks each claim depends on after them, and binds its saved proofs to every provider's
//!   identity (`k_rust::backend::proving::ProofAssumptions::providers`), since a proof certifies a
//!   claim for the functions the providers compute.
//!
//! The KORE text names a module's namespace only, not its identity (`hook{}("NS.name")`); so a
//! compiled definition runs with whichever module serves that namespace, and the reports are
//! where the identity of the module that ran is recorded.
//!
//! The loader is the `hook-modules` feature's (`cli` enables it), and it needs wasmtime, which is
//! a desktop dependency: on a wasm target, or without the feature, a krust given `--hook-module`
//! refuses it ([`HookModules::load`]).

use std::{error::Error, path::PathBuf};

use k_rust::kompile::CompilationBackend;
use k_rust_hooks::HookTable;
use serde::Serialize;

/// One loaded hook module, as a run or proof report names it.
#[derive(Clone, Debug, Serialize)]
pub(crate) struct HookModuleReport {
    /// The path it was read from, as given on the command line.
    pub(crate) path: String,
    /// Its identity: the SHA-256 digest of its bytes, 64 lowercase hexadecimal digits.
    pub(crate) digest: String,
    /// The provider name its manifest declares.
    pub(crate) provider: String,
    /// The namespaces it serves.
    pub(crate) namespaces: Vec<String>,
}

/// The hook modules of one command, loaded, and the table that serves them.
#[derive(Default)]
pub(crate) struct HookModules {
    reports: Vec<HookModuleReport>,
    /// The default table with every module's provider registered after its providers; `None`
    /// when no module was given.
    table: Option<HookTable>,
}

impl HookModules {
    /// Reads, validates and loads each module of `paths`, in order.
    ///
    /// # Errors
    ///
    /// A file that cannot be read, or the loader's refusal of a module, naming its path; or, in a
    /// krust built without the loader, any path at all.
    pub(crate) fn load(paths: &[PathBuf]) -> Result<Self, Box<dyn Error>> {
        if paths.is_empty() {
            return Ok(Self::default());
        }
        load_modules(paths)
    }

    /// Whether no module was given.
    pub(crate) fn is_empty(&self) -> bool {
        self.reports.is_empty()
    }

    /// The modules, in the order they were given.
    pub(crate) fn reports(&self) -> &[HookModuleReport] {
        &self.reports
    }

    /// The identity of the module that serves `namespace`, if one does: the namespaces of the
    /// modules and of the default table are disjoint (`load_modules`).
    pub(crate) fn module_of(&self, namespace: &str) -> Option<String> {
        self.reports
            .iter()
            .find(|report| report.namespaces.iter().any(|served| served == namespace))
            .map(|report| report.digest.clone())
    }

    /// The identity of every provider of [`Self::table`], the default table's and the modules',
    /// sorted: what a saved proof is bound to
    /// (`k_rust::backend::proving::ProofAssumptions::providers`).
    pub(crate) fn provider_identities(&self) -> Vec<k_rust::backend::proving::ProviderIdentity> {
        k_rust::backend::proving::provider_identities(&self.table(), &|namespace| {
            self.module_of(namespace)
        })
    }

    /// Every provided hook of [`Self::table`], sorted by name, with its provider's identity.
    pub(crate) fn provided_hooks(&self) -> Vec<k_rust::backend::proving::ProvidedHook> {
        k_rust::backend::proving::provided_hooks(&self.table(), &|namespace| {
            self.module_of(namespace)
        })
    }

    /// The [`k_rust::kompile::CompileOptions::hook_namespaces`] of a compilation for `backend`
    /// whose definition's table also serves these modules: `given` (`--hook-namespaces`), or
    /// `backend`'s default when it is `None`, followed by each namespace a module serves that it
    /// lacks. With no module it is `given` unchanged.
    ///
    /// # Errors
    ///
    /// Modules given for a backend other than Rust, which has no table to serve them.
    pub(crate) fn hook_namespaces(
        &self,
        backend: CompilationBackend,
        given: Option<Vec<String>>,
    ) -> Result<Option<Vec<String>>, Box<dyn Error>> {
        if self.is_empty() {
            return Ok(given);
        }
        if backend != CompilationBackend::Rust {
            return Err(format!(
                "--hook-module requires --backend rust: a hook module serves the Rust backend's \
                 hook table, and the {backend} backend has none"
            )
            .into());
        }
        let served = self
            .reports
            .iter()
            .flat_map(|report| report.namespaces.iter().cloned());
        Ok(Some(match given {
            None => backend.admitted_hook_namespaces(served),
            Some(mut given) => {
                for namespace in served {
                    if !given.contains(&namespace) {
                        given.push(namespace);
                    }
                }
                given
            }
        }))
    }

    /// The table a definition is internalized with: the default table
    /// (`k_rust_backend::hook_table::default_table`) when no module was given, and otherwise the
    /// default table with each module's provider registered after its own.
    pub(crate) fn table(&self) -> HookTable {
        self.table
            .clone()
            .unwrap_or_else(k_rust_backend::hook_table::default_table)
    }
}

/// The loader: wasmtime, with its default [`k_rust_hook_wasmtime::Limits`].
#[cfg(all(feature = "hook-modules", not(target_family = "wasm")))]
fn load_modules(paths: &[PathBuf]) -> Result<HookModules, Box<dyn Error>> {
    use std::sync::Arc;

    use k_rust_hook_wasmtime::{HookEngine, Limits};
    use k_rust_hooks::HookProvider as _;

    let engine = HookEngine::new(Limits::default())
        .map_err(|error| format!("could not start the hook-module engine: {error}"))?;
    let mut table = k_rust_backend::hook_table::default_table();
    let mut reports = Vec::with_capacity(paths.len());
    for path in paths {
        let bytes = std::fs::read(path)
            .map_err(|error| format!("could not read hook module `{}`: {error}", path.display()))?;
        // A module may not serve a namespace the default table or an earlier module serves: the
        // table refuses a name two providers give, not a namespace two providers serve.
        let loaded = table.namespaces().map(str::to_owned).collect::<Vec<_>>();
        let provider = engine
            .load(&bytes, &loaded)
            .map_err(|error| format!("hook module `{}` is refused: {error}", path.display()))?;
        let manifest = provider.manifest();
        reports.push(HookModuleReport {
            path: path.display().to_string(),
            digest: provider.identity().to_string(),
            provider: manifest.provider.clone(),
            namespaces: manifest.namespaces.clone(),
        });
        table
            .register(Arc::new(provider))
            .map_err(|error| format!("hook module `{}` is refused: {error}", path.display()))?;
    }
    Ok(HookModules {
        reports,
        table: Some(table),
    })
}

/// No loader in this build: a path is refused.
#[cfg(not(all(feature = "hook-modules", not(target_family = "wasm"))))]
fn load_modules(_paths: &[PathBuf]) -> Result<HookModules, Box<dyn Error>> {
    Err(
        "--hook-module is not supported by this krust: it was built without the `hook-modules` \
         feature, or for a target wasmtime does not run on"
            .into(),
    )
}
