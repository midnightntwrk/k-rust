//! A package's hook modules (`docs/hook-module-abi.md`): the wasm modules that compute its project
//! hooks, carried by the compiled stage and served through wasmtime where the build has it.
//!
//! A [`HookModule`] is the bytes `krs` built from a package's hooks crate, the namespace the
//! package declares for them, and their identity (the SHA-256 of the bytes). The stage carries
//! its modules ([`crate::CompiledStage::with_hook_modules`]), so every backend a
//! [`crate::Semantics`] builds from the stage, the definition's and each author spec module's,
//! evaluates the same hooks.
//!
//! [`hook_table`] loads them: each module is checked statically and compiled by
//! `k_rust_hook_wasmtime::HookEngine::load`, refused when it serves a namespace another
//! provider of the table serves (the default table's included) or a reserved one, and refused
//! when the namespaces its manifest declares are not exactly the one the package declares, or
//! when the loaded bytes are not the ones the identity names. Every refusal is the command's
//! failure, with the loader's diagnostic. [`require_modules`] refuses a stage that carries no
//! module of a namespace whose project hooks its Definition IR names: such a definition is never
//! loaded without the module that computes its hooks, where their applications would be left
//! unevaluated.
//!
//! A build without a hook provider (krs-exec without its `wasmtime-hook-modules` feature, or for
//! a wasm32 target, where wasmtime does not build) refuses every stage that carries a module,
//! naming the module's namespace, as the load's failure: a declared hook is never skipped. A
//! stage that carries none loads with the default table, as in any build.

use std::fmt;
use std::sync::Arc;

use k_rust_hook_validate::Identity;
use k_rust_hooks::HookTable;

use krs_ir_levels::{DefinitionIr, DefinitionSentence};

use crate::ExecError;

/// One hook module of a package: the bytes a host loads, the namespace the package declares
/// they serve, and their identity.
#[derive(Clone, PartialEq, Eq)]
pub struct HookModule {
    namespace: String,
    bytes: Arc<[u8]>,
    identity: Identity,
}

impl fmt::Debug for HookModule {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("HookModule")
            .field("namespace", &self.namespace)
            .field("identity", &self.identity.to_string())
            .field("len", &self.bytes.len())
            .finish()
    }
}

impl HookModule {
    /// The module `bytes`, which the package declares serve `namespace`; its identity is the
    /// SHA-256 of `bytes`.
    #[must_use]
    pub fn new(namespace: impl Into<String>, bytes: impl Into<Arc<[u8]>>) -> Self {
        let bytes = bytes.into();
        Self {
            namespace: namespace.into(),
            identity: Identity::of(&bytes),
            bytes,
        }
    }

    /// The namespace the package declares the module serves.
    #[must_use]
    pub fn namespace(&self) -> &str {
        &self.namespace
    }

    /// The module's bytes.
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The module's identity, the SHA-256 of its bytes: what a cache key and a report name it by.
    #[must_use]
    pub const fn identity(&self) -> Identity {
        self.identity
    }

    /// The identity as 64 lowercase hexadecimal digits.
    #[must_use]
    pub fn sha256(&self) -> String {
        self.identity.to_string()
    }
}

/// The hook table a definition whose project hooks `modules` compute is evaluated with: the
/// default table, with one provider per module registered in it. `None` for no module, where the
/// definition is loaded with the default table exactly as it always was.
///
/// # Errors
///
/// [`ExecError::Backend`] naming the module, its namespace and identity, with the loader's
/// diagnostic, when a module is refused (`k_rust_hook_wasmtime::LoadError`: the static check,
/// compilation, the manifest, or a namespace another provider or module serves), when its
/// manifest serves other namespaces than the one the package declares, or when the table refuses
/// it ([`k_rust_hooks::TableError`]). In a build without a hook provider, naming the first
/// module, which no provider can load.
pub(crate) fn hook_table(modules: &[HookModule]) -> Result<Option<HookTable>, ExecError> {
    if modules.is_empty() {
        return Ok(None);
    }
    provided_table(modules).map(Some)
}

/// The default table with one wasmtime provider per module of `modules`, as [`hook_table`]
/// describes.
#[cfg(all(feature = "wasmtime-hook-modules", not(target_arch = "wasm32")))]
fn provided_table(modules: &[HookModule]) -> Result<HookTable, ExecError> {
    use k_rust::k_rust_backend::hook_table::default_table;
    use k_rust_hook_wasmtime::{HookEngine, Limits};
    use k_rust_hooks::HookProvider;

    let engine = HookEngine::new(Limits::default()).map_err(|error| {
        ExecError::Backend(format!(
            "the hook-module engine cannot be configured: {error}"
        ))
    })?;
    let mut table = default_table();
    for module in modules {
        let refused = |cause: &dyn fmt::Display| {
            ExecError::Backend(format!(
                "the hook module of the namespace `{}` ({}) is refused: {cause}",
                module.namespace, module.identity
            ))
        };
        // The namespaces already served, the default table's and earlier modules': the table
        // refuses a name two providers give, not a namespace two providers serve.
        let loaded = table.namespaces().map(str::to_owned).collect::<Vec<_>>();
        let provider = engine
            .load(&module.bytes, &loaded)
            .map_err(|error| refused(&error))?;
        if provider.identity() != module.identity {
            return Err(refused(&format_args!(
                "the loaded module's identity is {}",
                provider.identity()
            )));
        }
        let namespaces = &provider.manifest().namespaces;
        if namespaces.len() != 1 || namespaces[0] != module.namespace {
            return Err(refused(&format_args!(
                "its manifest serves {}, and the package declares its hooks crate serves `{}`",
                namespaces
                    .iter()
                    .map(|namespace| format!("`{namespace}`"))
                    .collect::<Vec<_>>()
                    .join(", "),
                module.namespace
            )));
        }
        table
            .register(Arc::new(provider))
            .map_err(|error| refused(&error))?;
    }
    Ok(table)
}

/// The refusal of `modules`, which are not empty, in a build without a hook provider: the first
/// module names the stage's failure to load.
#[cfg(not(all(feature = "wasmtime-hook-modules", not(target_arch = "wasm32"))))]
fn provided_table(modules: &[HookModule]) -> Result<HookTable, ExecError> {
    let module = &modules[0];
    Err(ExecError::Backend(format!(
        "the hook module of the namespace `{}` ({}) cannot be loaded: no hook provider is available in this build (krs-exec is built without its `wasmtime-hook-modules` feature, or for a wasm32 target)",
        module.namespace, module.identity
    )))
}

/// Refuses `definition` loaded with `modules` when one of its productions names a project hook
/// (`hook = my_hooks::f`) of a namespace no module of `modules` serves.
///
/// # Errors
///
/// [`ExecError::Backend`] naming the first such hook.
pub(crate) fn require_modules(
    definition: &DefinitionIr,
    modules: &[HookModule],
) -> Result<(), ExecError> {
    let unserved = definition
        .modules()
        .iter()
        .flat_map(krs_ir_levels::DefinitionModule::sentences)
        .filter_map(|sentence| match sentence {
            DefinitionSentence::Production(production) => Some(production.attributes()),
            _ => None,
        })
        .flatten()
        .find_map(|attribute| match attribute {
            krs_ir::ProductionAttribute::ProjectHook {
                namespace, name, ..
            } if !modules.iter().any(|module| module.namespace == *namespace) => {
                Some((namespace, name))
            }
            _ => None,
        });
    match unserved {
        None => Ok(()),
        Some((namespace, name)) => Err(ExecError::Backend(format!(
            "the definition names the project hook `{namespace}.{name}`, and no hook module of the namespace `{namespace}` is loaded with it: this command does not build the package's hook modules, so it cannot evaluate the definition"
        ))),
    }
}

#[cfg(test)]
mod tests;
