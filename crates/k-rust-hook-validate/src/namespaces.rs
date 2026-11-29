//! The namespace check of a decoded manifest, shared by both loaders.
//!
//! `docs/hook-module-abi.md`, "Loading", step 5: a module serving a namespace of KCore's
//! registry, of the host's builtins, of the K library k-rust ships, or of another loaded provider
//! is refused. The manifest is
//! decoded after the first instantiation, so this is the loader's check, not [`crate::validate`]'s;
//! it lives here so that the desktop and browser loaders refuse alike.

use std::collections::BTreeSet;
use std::fmt;

/// The hook namespaces k-rust's backend evaluates itself: the namespaces `HookName::kind`
/// (`crates/k-rust-backend/src/term/names.rs`) maps to a builtin `HookNamespace`.
///
/// The crypto family (`KRYPTO`, `HASH`, `SECP256K1`, which `HookName::kind` maps to
/// `HookNamespace::Plugin` when the default hook table serves it) is not here: a
/// provider serves it (the native `k-rust-hooks-krypto`, or KRYPTO's hook module), so a module
/// serving it collides only with a loaded provider that already does.
pub const K_RUST_BUILTIN_NAMESPACES: [&str; 13] = [
    "INT",
    "BOOL",
    "KEQUAL",
    "IO",
    "LIST",
    "MAP",
    "SET",
    "BYTES",
    "FLOAT",
    "MINT",
    "STRING",
    "SUBSTITUTION",
    "JSON",
];

/// The namespaces of KCore's registry of interpreted hooks: those of the `hook{}` attributes
/// `regHookNames` lists (`kcore/kcore-spec/KcoreSpec/FixedSignature.lean`).
pub const KCORE_REGISTRY_NAMESPACES: [&str; 10] = [
    "BOOL", "BYTES", "FLOAT", "INT", "KEQUAL", "LIST", "MAP", "RANGEMAP", "SET", "STRING",
];

/// The other namespaces of the `hook(..)` attributes in the K sources k-rust ships
/// (`crates/k-rust/builtin`, which `k_rust::builtin::embedded` serves to a definition that requires
/// them): those that neither [`K_RUST_BUILTIN_NAMESPACES`] nor [`KCORE_REGISTRY_NAMESPACES`]
/// lists, sorted.
///
/// Each names hooked sorts or symbols that one of those files declares, for the operations the
/// file documents: `BUFFER` (`domains.md`, the string buffer), `FFI` (`ffi.md`), `K`
/// (`kast.md`, the sorts `K` and `KItem`), `KREFLECTION` (`domains.md`), `KVAR`
/// (`substitution.md`, the sort of binder variables), `RAT` (`rat.md`), `TIMER` (`timer.md`) and
/// `UNIFICATION` (`unification.k`). Their meaning is k-rust's to give, so a module serving one of
/// them would answer for symbols of k-rust's own library. (Moved: `JSON` (`json.md`) was here
/// until the backend evaluated its hooks; it is in [`K_RUST_BUILTIN_NAMESPACES`] now.)
pub const K_RUST_LIBRARY_NAMESPACES: [&str; 8] = [
    "BUFFER",
    "FFI",
    "K",
    "KREFLECTION",
    "KVAR",
    "RAT",
    "TIMER",
    "UNIFICATION",
];

/// The namespaces no hook module may serve: [`K_RUST_BUILTIN_NAMESPACES`],
/// [`KCORE_REGISTRY_NAMESPACES`] and [`K_RUST_LIBRARY_NAMESPACES`], sorted and without
/// repetition. Every one of them is the namespace of a `hook(..)` attribute in the K sources
/// k-rust ships.
pub const RESERVED_NAMESPACES: [&str; 22] = [
    "BOOL",
    "BUFFER",
    "BYTES",
    "FFI",
    "FLOAT",
    "INT",
    "IO",
    "JSON",
    "K",
    "KEQUAL",
    "KREFLECTION",
    "KVAR",
    "LIST",
    "MAP",
    "MINT",
    "RANGEMAP",
    "RAT",
    "SET",
    "STRING",
    "SUBSTITUTION",
    "TIMER",
    "UNIFICATION",
];

/// A namespace a manifest may not serve.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum NamespaceCollision {
    /// The host reserves it.
    Reserved {
        /// The namespace.
        namespace: String,
    },
    /// A loaded provider already serves it.
    Loaded {
        /// The namespace.
        namespace: String,
    },
}

impl fmt::Display for NamespaceCollision {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Reserved { namespace } => write!(
                f,
                "the manifest serves the namespace {namespace}, which the host reserves"
            ),
            Self::Loaded { namespace } => write!(
                f,
                "the manifest serves the namespace {namespace}, which a loaded provider already serves"
            ),
        }
    }
}

impl std::error::Error for NamespaceCollision {}

/// Checks a manifest's `declared` namespaces against the `reserved` ones (a host passes
/// [`RESERVED_NAMESPACES`]) and those the `loaded` providers serve.
///
/// # Errors
///
/// The first declared namespace, in the manifest's order, that is reserved or loaded; a
/// reserved one is reported as reserved even when a provider serves it too.
pub fn check_namespaces<D, L>(
    declared: &[D],
    reserved: &[&str],
    loaded: impl IntoIterator<Item = L>,
) -> Result<(), NamespaceCollision>
where
    D: AsRef<str>,
    L: AsRef<str>,
{
    let loaded: BTreeSet<String> = loaded
        .into_iter()
        .map(|namespace| namespace.as_ref().to_owned())
        .collect();
    for namespace in declared.iter().map(AsRef::as_ref) {
        if reserved.contains(&namespace) {
            return Err(NamespaceCollision::Reserved {
                namespace: namespace.into(),
            });
        }
        if loaded.contains(namespace) {
            return Err(NamespaceCollision::Loaded {
                namespace: namespace.into(),
            });
        }
    }
    Ok(())
}
