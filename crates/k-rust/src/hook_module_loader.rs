//! The hook-module loader a host shares with `krust --hook-module`: modules read by the host,
//! validated and loaded with wasmtime one after another, each provider registered in a table that
//! starts as the default table (`k_rust_backend::hook_table::default_table`).
//!
//! [`HookModuleLoader::load`] takes one module's bytes through the ABI's loading steps
//! (`k_rust_hook_wasmtime`, "Loading": the validator's static check and identity, one
//! instantiation, the manifest's check) and refuses a module that serves a namespace the table
//! already serves, the default table's or an earlier module's: the table refuses a name two
//! providers give, not a namespace two providers serve. [`HookModuleLoader::table`] is then the
//! table a definition is internalized with
//! (`BackendDefinition::internalize_with_hook_table`, `Backend::from_definition_with_hook_table`).
//!
//! A host embedding k-rust (kink) loads the modules a flow names through this type, so a module
//! is admitted by the same steps whichever host runs it. The loader needs the `hook-modules`
//! feature and a target wasmtime runs on; otherwise [`HookModuleLoader::new`] refuses.

use k_rust_hooks::HookTable;

/// One module [`HookModuleLoader::load`] loaded.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoadedHookModule {
    /// Its identity: the SHA-256 digest of its bytes, 64 lowercase hexadecimal digits
    /// (`k_rust_hook_validate::Identity`; the validator admits only stripped bytes, so this is the
    /// digest of the file the module was read from).
    pub identity: String,
    /// The provider name its manifest declares.
    pub provider: String,
    /// The namespaces it serves.
    pub namespaces: Vec<String>,
}

/// The modules loaded so far and the table that serves them.
pub struct HookModuleLoader {
    #[cfg(all(feature = "hook-modules", not(target_family = "wasm")))]
    engine: k_rust_hook_wasmtime::HookEngine,
    table: HookTable,
    modules: Vec<LoadedHookModule>,
}

impl HookModuleLoader {
    /// A loader whose table is the default table, with wasmtime's default
    /// `k_rust_hook_wasmtime::Limits`.
    ///
    /// # Errors
    ///
    /// The engine could not start; or this build has no loader (no `hook-modules` feature, or a
    /// target wasmtime does not run on).
    pub fn new() -> Result<Self, String> {
        #[cfg(all(feature = "hook-modules", not(target_family = "wasm")))]
        {
            let engine =
                k_rust_hook_wasmtime::HookEngine::new(k_rust_hook_wasmtime::Limits::default())
                    .map_err(|error| format!("could not start the hook-module engine: {error}"))?;
            Ok(Self {
                engine,
                table: k_rust_backend::hook_table::default_table(),
                modules: Vec::new(),
            })
        }
        #[cfg(not(all(feature = "hook-modules", not(target_family = "wasm"))))]
        {
            Err(
                "this build of k-rust has no hook-module loader: it was built without the \
                 `hook-modules` feature, or for a target wasmtime does not run on"
                    .into(),
            )
        }
    }

    /// Validates and loads the module `bytes`, and registers its provider after every provider
    /// of the table.
    ///
    /// # Errors
    ///
    /// The loader's refusal (`k_rust_hook_wasmtime::LoadError`, including a namespace the table
    /// already serves) or the table's (a name another provider gives); the table is then
    /// unchanged.
    pub fn load(&mut self, bytes: &[u8]) -> Result<LoadedHookModule, String> {
        #[cfg(all(feature = "hook-modules", not(target_family = "wasm")))]
        {
            use k_rust_hooks::HookProvider as _;
            let loaded = self
                .table
                .namespaces()
                .map(str::to_owned)
                .collect::<Vec<_>>();
            let provider = self
                .engine
                .load(bytes, &loaded)
                .map_err(|error| error.to_string())?;
            let manifest = provider.manifest();
            let module = LoadedHookModule {
                identity: provider.identity().to_string(),
                provider: manifest.provider.clone(),
                namespaces: manifest.namespaces.clone(),
            };
            self.table
                .register(std::sync::Arc::new(provider))
                .map_err(|error| error.to_string())?;
            self.modules.push(module.clone());
            Ok(module)
        }
        #[cfg(not(all(feature = "hook-modules", not(target_family = "wasm"))))]
        {
            let _ = bytes;
            Err("this build of k-rust has no hook-module loader".into())
        }
    }

    /// The default table with each loaded module's provider registered after its own, in the
    /// order the modules were loaded.
    pub fn table(&self) -> &HookTable {
        &self.table
    }

    /// The modules loaded, in order: the providers [`Self::table`] registered after the default
    /// table's.
    pub fn modules(&self) -> &[LoadedHookModule] {
        &self.modules
    }

    /// [`Self::table`], taken.
    pub fn into_table(self) -> HookTable {
        self.table
    }

    /// [`Self::table`] and [`Self::modules`], taken together: the table is the default table
    /// followed by exactly these modules' providers.
    pub fn into_parts(self) -> (HookTable, Vec<LoadedHookModule>) {
        (self.table, self.modules)
    }
}
