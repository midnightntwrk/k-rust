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
//! A build without a hook provider (krs-exec without its `hook-modules` feature, or for
//! a wasm target, where wasmtime does not build) refuses every stage that carries a module,
//! naming the module's namespace, as the load's failure: a declared hook is never skipped. A
//! stage that carries none loads with the default table, as in any build.
//!
//! # Where a module's provider comes from
//!
//! The stage's modules are the authority on what the definition's project hooks are: each is a
//! namespace the package declares and the identity of the bytes that compute it. A provider is
//! only a way to evaluate one of them, and every provider is bound by one procedure
//! ([`hook_table`] and [`supplied_hook_table`] differ only in where the providers come from):
//! for each module the stage carries, in the stage's order, exactly one provider is bound;
//! it must be the module's (its identity is the module's), its manifest must serve exactly the
//! namespace the package declares, that namespace must be neither reserved
//! ([`RESERVED_NAMESPACES`]) nor one the table already serves, and the table must accept it.
//!
//! - The build's own source ([`hook_table`]): wasmtime loads the module's bytes, so the identity
//!   is that of the bytes it compiled; or, without a provider, the first module is refused.
//! - A host's source ([`supplied_hook_table`]): providers the host already holds, each with the
//!   identity of the module it evaluates ([`HookModuleProvider`]), such as the browser's, which
//!   the page validated, metered and registered. krs-exec has no bytes to compare a supplied
//!   provider with, so its identity is the host's statement of which module it evaluates; the
//!   binding checks that statement against the stage, and the namespaces against the manifest.
//!   A supplied provider that no module of the stage names is not registered: the table is
//!   built from the stage's modules, so what the definition evaluates never depends on what
//!   else the host holds.

use std::fmt;
use std::sync::Arc;

use k_rust_hook_validate::{Identity, RESERVED_NAMESPACES, check_namespaces};
use k_rust_hooks::{HookProvider, HookTable};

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

/// A provider a host supplies for one hook module: the identity of the module it evaluates and
/// the provider ([`crate::Semantics::from_stage_with_providers`]).
///
/// The identity is the host's statement that the provider evaluates the module of that identity
/// (the SHA-256 of its bytes): the browser's provider, for one, has it from the bytes the page
/// validated before it instantiated them (`k_rust_wasm::hooks::BrowserProvider::identity`).
/// krs-exec binds the provider to the stage's module of that identity and checks its manifest
/// against the namespace the package declares; it cannot check the statement itself, since the
/// provider holds no bytes it could digest.
#[derive(Clone)]
pub struct HookModuleProvider {
    identity: Identity,
    provider: Arc<dyn HookProvider>,
}

impl fmt::Debug for HookModuleProvider {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let manifest = self.provider.manifest();
        formatter
            .debug_struct("HookModuleProvider")
            .field("identity", &self.identity.to_string())
            .field("provider", &manifest.provider)
            .field("namespaces", &manifest.namespaces)
            .finish()
    }
}

impl HookModuleProvider {
    /// `provider`, which evaluates the hook module whose identity is `identity`.
    #[must_use]
    pub fn new(identity: Identity, provider: Arc<dyn HookProvider>) -> Self {
        Self { identity, provider }
    }

    /// The identity of the module it evaluates.
    #[must_use]
    pub const fn identity(&self) -> Identity {
        self.identity
    }

    /// The provider.
    #[must_use]
    pub fn provider(&self) -> &Arc<dyn HookProvider> {
        &self.provider
    }
}

/// Why a source gives no provider for a module.
enum Unbound {
    /// No provider can evaluate the module here (`cannot be loaded: …`).
    Unavailable(String),
    /// The module, or the provider offered for it, is refused (`is refused: …`).
    Refused(String),
}

/// A source of providers for a stage's hook modules (module documentation, "Where a module's
/// provider comes from").
trait ProviderSource {
    /// The provider of `module`, with the identity of the module it evaluates; `served` are the
    /// namespaces the table already serves.
    fn provider(
        &self,
        module: &HookModule,
        served: &[String],
    ) -> Result<(Identity, Arc<dyn HookProvider>), Unbound>;
}

/// The hook table a definition whose project hooks `modules` compute is evaluated with: the
/// default table, with one provider per module registered in it, from the build's own source:
/// wasmtime, which loads each module's bytes. `None` for no module, where the definition is
/// loaded with the default table exactly as it always was.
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
    bind(modules, &built_source()?).map(Some)
}

/// [`hook_table`] with the providers a host supplied, `providers`, in place of the build's own
/// source: each module is evaluated by the one supplied provider of its identity, and a supplied
/// provider no module names is not registered. `None` for no module.
///
/// # Errors
///
/// [`ExecError::Backend`] naming the module, its namespace and identity, when the host supplied
/// no provider of its identity (naming a supplied provider's identity when one serves the
/// module's namespace), or more than one, when the provider's manifest serves other namespaces
/// than the one the package declares, when it serves a reserved namespace or one the table
/// already serves, or when the table refuses it ([`k_rust_hooks::TableError`]).
pub(crate) fn supplied_hook_table(
    modules: &[HookModule],
    providers: &[HookModuleProvider],
) -> Result<Option<HookTable>, ExecError> {
    if modules.is_empty() {
        return Ok(None);
    }
    bind(modules, &Supplied(providers)).map(Some)
}

/// The default table with one provider of `source` per module of `modules`, each checked as the
/// module documentation's "Where a module's provider comes from" states.
fn bind(modules: &[HookModule], source: &impl ProviderSource) -> Result<HookTable, ExecError> {
    let mut table = k_rust::k_rust_backend::hook_table::default_table();
    for module in modules {
        let refused = |cause: &dyn fmt::Display| {
            ExecError::Backend(format!(
                "the hook module of the namespace `{}` ({}) is refused: {cause}",
                module.namespace, module.identity
            ))
        };
        // The namespaces already served, the default table's and earlier modules': the table
        // refuses a name two providers give, not a namespace two providers serve.
        let served = table.namespaces().map(str::to_owned).collect::<Vec<_>>();
        let (identity, provider) =
            source
                .provider(module, &served)
                .map_err(|unbound| match unbound {
                    Unbound::Unavailable(cause) => ExecError::Backend(format!(
                        "the hook module of the namespace `{}` ({}) cannot be loaded: {cause}",
                        module.namespace, module.identity
                    )),
                    Unbound::Refused(cause) => refused(&cause),
                })?;
        if identity != module.identity {
            return Err(refused(&format_args!(
                "the loaded module's identity is {identity}"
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
        // A loader checks this before it gives the provider (wasmtime's does); a supplied
        // provider was checked against the namespaces of its host's own table, not this one.
        check_namespaces(namespaces, &RESERVED_NAMESPACES, &served)
            .map_err(|collision| refused(&collision))?;
        table.register(provider).map_err(|error| refused(&error))?;
    }
    Ok(table)
}

/// The build's own source: wasmtime, which loads each module's bytes.
#[cfg(all(feature = "hook-modules", not(target_family = "wasm")))]
struct Wasmtime(k_rust_hook_wasmtime::HookEngine);

#[cfg(all(feature = "hook-modules", not(target_family = "wasm")))]
impl ProviderSource for Wasmtime {
    fn provider(
        &self,
        module: &HookModule,
        served: &[String],
    ) -> Result<(Identity, Arc<dyn HookProvider>), Unbound> {
        let provider = self
            .0
            .load(&module.bytes, served)
            .map_err(|error| Unbound::Refused(error.to_string()))?;
        Ok((provider.identity(), Arc::new(provider)))
    }
}

/// The build's own source of providers, for a stage that carries a module.
#[cfg(all(feature = "hook-modules", not(target_family = "wasm")))]
fn built_source() -> Result<Wasmtime, ExecError> {
    use k_rust_hook_wasmtime::{HookEngine, Limits};

    HookEngine::new(Limits::default())
        .map(Wasmtime)
        .map_err(|error| {
            ExecError::Backend(format!(
                "the hook-module engine cannot be configured: {error}"
            ))
        })
}

/// The source of a build without a hook provider: the first module names the stage's failure to
/// load.
#[cfg(not(all(feature = "hook-modules", not(target_family = "wasm"))))]
struct Unavailable;

#[cfg(not(all(feature = "hook-modules", not(target_family = "wasm"))))]
impl ProviderSource for Unavailable {
    fn provider(
        &self,
        _module: &HookModule,
        _served: &[String],
    ) -> Result<(Identity, Arc<dyn HookProvider>), Unbound> {
        Err(Unbound::Unavailable(
            "no hook provider is available in this build (krs-exec is built without its `hook-modules` feature, or for a wasm target)".to_owned(),
        ))
    }
}

/// The build's own source of providers, for a stage that carries a module.
#[cfg(not(all(feature = "hook-modules", not(target_family = "wasm"))))]
#[expect(
    clippy::unnecessary_wraps,
    reason = "The signature is the one the wasmtime build's source has, whose engine may fail."
)]
fn built_source() -> Result<Unavailable, ExecError> {
    Ok(Unavailable)
}

/// A host's source: the providers it supplied.
struct Supplied<'a>(&'a [HookModuleProvider]);

impl ProviderSource for Supplied<'_> {
    fn provider(
        &self,
        module: &HookModule,
        _served: &[String],
    ) -> Result<(Identity, Arc<dyn HookProvider>), Unbound> {
        let mut bound = self
            .0
            .iter()
            .filter(|supplied| supplied.identity == module.identity);
        match (bound.next(), bound.count()) {
            (Some(supplied), 0) => Ok((supplied.identity, Arc::clone(&supplied.provider))),
            (Some(_), others) => Err(Unbound::Refused(format!(
                "the host supplied {} providers of its identity, and one module is evaluated by exactly one",
                others + 1
            ))),
            (None, _) => {
                // A provider of another module that serves the namespace: the host holds
                // another build of the package's hooks crate than the stage's.
                let others = self
                    .0
                    .iter()
                    .filter(|supplied| {
                        supplied
                            .provider
                            .manifest()
                            .namespaces
                            .contains(&module.namespace)
                    })
                    .map(|supplied| supplied.identity.to_string())
                    .collect::<Vec<_>>();
                if others.is_empty() {
                    Err(Unbound::Unavailable(
                        "the host supplied no hook provider of its identity".to_owned(),
                    ))
                } else {
                    Err(Unbound::Refused(format!(
                        "the host supplied no hook provider of its identity, and its provider serving `{}` evaluates the module {}",
                        module.namespace,
                        others.join(", ")
                    )))
                }
            }
        }
    }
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
