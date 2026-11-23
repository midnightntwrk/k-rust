//! The hook modules a definition is compiled and run with (hook-modules HM-41c).
//!
//! A hook module computes the values of the hooks of the namespaces it serves
//! (`docs/hook-module-abi.md`). Two things depend on it, and both must see the same modules, or a
//! run is of another definition than the one its keys name:
//!
//! - the compile: a hook of a namespace the compile does not admit is emitted as an unhooked
//!   function, which no table serves. [`HookModules::compile_options`] admits every namespace
//!   the modules serve beside the backend's own;
//! - every load of a compiled side: the side's KORE names a module's hooks by namespace only, so
//!   it is evaluated with the table the side is loaded with. [`HookModules::table`] is the
//!   default table followed by one provider per module, and every backend and internalized
//!   definition kink builds for a side takes it ([`crate::ValidatedDefinition::backend`],
//!   [`crate::ValidatedDefinition::internalize_for_source_execution`]).
//!
//! A [`crate::NativeValidator`] bound with modules ([`crate::NativeValidator::bind_with_hook_modules`])
//! compiles every side (the baseline and each mutant) with those options and gives each the
//! modules, so no side compiled for a flow with modules is loaded with the default table.
//!
//! The modules are loaded once, by the host that admits the flow, through k-rust's loader
//! ([`k_rust::hook_module_loader::HookModuleLoader`]: the validator's static check and identity,
//! one instantiation, the manifest's check); this crate only carries the result.

use std::{fmt, sync::Arc};

use k_rust::{
    hook_module_loader::{HookModuleLoader, LoadedHookModule},
    kompile::{CompilationBackend, CompileOptions},
};
use k_rust_hooks::HookTable;

/// Loaded hook modules and the table that serves them: the default table followed by one
/// provider per module, in the order loaded.
///
/// Two values are equal when they name the same modules in the same order: the table is a
/// function of them (the default table of this k-rust, then each module's provider, which a
/// module's identity, the SHA-256 of its bytes, determines).
#[derive(Clone)]
pub struct HookModules {
    table: Arc<HookTable>,
    modules: Arc<[LoadedHookModule]>,
}

impl HookModules {
    /// The modules `loader` loaded and its table, or `None` when it loaded none: a side without
    /// modules is compiled and loaded exactly as before modules existed.
    pub fn of(loader: HookModuleLoader) -> Option<Self> {
        let (table, modules) = loader.into_parts();
        if modules.is_empty() {
            return None;
        }
        Some(Self {
            table: Arc::new(table),
            modules: modules.into(),
        })
    }

    /// The table a side is loaded with.
    pub fn table(&self) -> &HookTable {
        &self.table
    }

    /// The modules, in the order loaded.
    pub fn modules(&self) -> &[LoadedHookModule] {
        &self.modules
    }

    /// `options` admitting every namespace a module serves: its `hook_namespaces`, or the
    /// backend's default namespaces when it states none, followed by each module namespace it
    /// lacks.
    ///
    /// # Errors
    ///
    /// `options` lowers for a backend other than k-rust's: a module serves k-rust's hook table,
    /// which no other backend has.
    pub fn compile_options(&self, mut options: CompileOptions) -> Result<CompileOptions, String> {
        if options.backend != CompilationBackend::Rust {
            return Err(format!(
                "hook modules serve the Rust backend's hook table, and the {} backend has none",
                options.backend
            ));
        }
        let served = self
            .modules
            .iter()
            .flat_map(|module| module.namespaces.iter().cloned());
        options.hook_namespaces = Some(match options.hook_namespaces.take() {
            None => options.backend.admitted_hook_namespaces(served),
            Some(mut given) => {
                for namespace in served {
                    if !given.contains(&namespace) {
                        given.push(namespace);
                    }
                }
                given
            }
        });
        Ok(options)
    }
}

impl PartialEq for HookModules {
    fn eq(&self, other: &Self) -> bool {
        self.modules == other.modules
    }
}

impl Eq for HookModules {}

impl fmt::Debug for HookModules {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("HookModules")
            .field("modules", &self.modules)
            .finish_non_exhaustive()
    }
}
