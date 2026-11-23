//! The browser provider of hook modules (HM-60a): a [`HookProvider`] whose module runs in the
//! page's own WebAssembly engine.
//!
//! k-rust-wasm cannot host a wasm runtime of its own at the engine's speed (D4), so the page holds
//! the compiled modules and k-rust-wasm holds what the ABI's host decides
//! (`docs/hook-module-abi.md`): the static check and the identity before anything is
//! instantiated, the manifest's decoding and validation, the namespace check, the request's
//! encoding, the single poll per call, and the outcome's decoding and checks. The JS side is
//! `krs/browser/worker/src/hooks.ts`.
//!
//! # Loading
//!
//! 1. [`validate_hook_module`] (`validateHookModule`) runs [`k_rust_hook_validate::validate`] on
//!    the module's bytes under [`MEMORY_CAP_BYTES`] and records the identity as validated. It
//!    returns the identity and the bytes the page instantiates (`instantiation_bytes`).
//! 2. The page compiles those bytes (asynchronously, at load), instantiates them once and calls
//!    `manifest`, and passes the [reply](#replies) to [`register_hook_module`]
//!    (`registerHookModule`).
//! 3. `registerHookModule` refuses an identity it did not validate, decodes the manifest
//!    ([`decode_manifest`]), validates it ([`Manifest::validate`]) and checks its namespaces
//!    ([`check_namespaces`]) against [`RESERVED_NAMESPACES`], the default table's namespaces and
//!    those of the modules already registered. Then the module is served by a [`BrowserProvider`]
//!    ([`registered_providers`]).
//!
//! The diagnostics are worded as the desktop provider's (`k-rust-hook-wasmtime`'s `LoadError`),
//! so that a module refused on both hosts is refused with the same text.
//!
//! # Evaluating
//!
//! [`BrowserProvider::evaluate`] polls the host's [`StopPoll`] once, encodes the request
//! ([`encode_request`]), and calls the imported `kRustHooks.callHook(module, entry, args)`
//! synchronously: `module` is the identity in hexadecimal, `entry` the entry's index (for the
//! page's diagnostics), and `args` the whole encoded request, entry index included, which the page
//! writes into a fresh instance's memory unchanged. The page answers with a reply; the outcome's
//! bytes are decoded ([`decode_outcome`]) and checked against the entry
//! ([`Entry::check_outcome`]) here, as on the desktop.
//!
//! # Replies
//!
//! The page's answer to a call of `manifest` or `evaluate` is a byte string, a tag and its body:
//!
//! | tag | meaning | body |
//! |---|---|---|
//! | `0x00` | the call returned a span that lies in memory | the span's bytes |
//! | `0x01` | instantiation or a call of the module trapped | a UTF-8 message |
//! | `0x02` | the call failed without a trap (a span or an `alloc` address outside memory, an unknown module, a missing export) | a UTF-8 message |
//! | `0x03` | the engine exhausted a resource | one byte: `0x00` fuel, `0x01` memory, `0x02` time, `0x03` stack |
//!
//! A trap and a failure are both [`Outcome::Failed`] naming the module (a trap is a defect of
//! the module, never `\bottom`); an exhausted resource is a stop, reported through
//! [`StopPoll::exhausted`]. A reply that is none of these, or a throw from the page's host, is a
//! failure too.
//!
//! # The metering seam (HM-60b)
//!
//! A browser engine meters no fuel. HM-60b instruments a module with a fuel counter before the
//! page instantiates it; `instantiation_bytes` is where its instrumented bytes replace the
//! original. The identity stays the SHA-256 of the original, validated bytes: the instrumented
//! module is how this host meters the module the identity names. Its exhaustion reaches this
//! crate as a reply of tag `0x03` with the fuel byte, which the page's side decides on.
//!
//! # What the page cannot observe
//!
//! The page cannot intercept a `memory.grow`, so it mirrors the desktop's memory cap after the
//! fact: a call after which the memory exceeds the cap is a memory stop, whatever the module did
//! next (the desktop would have refused the growth). A growth the engine refuses leaves the
//! memory under the cap and is not observed: one the engine's own allocation failed, and one past
//! the engine's maximum (4 GiB of 32-bit memory at most) by a module that declares no maximum, in
//! a single `memory.grow` the desktop refuses for its cap. The desktop stops there; this host
//! gives what the module does with the refusal (`-1`): typically a trap, so `Failed`, or an
//! outcome if the module recovers. A table growth is not observed at all.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt;
use std::sync::Arc;

use k_rust::k_rust_backend::hook_table::default_table_namespaces;
use k_rust_hook_validate::{
    Identity, Limits, RESERVED_NAMESPACES, ValidatedModule, check_namespaces,
};
use k_rust_hooks::{
    Entry, EntryDefect, EntryIndex, Exhausted, HookProvider, Manifest, Outcome, Reading, StopPoll,
    Stopped,
};
use k_rust_hooks_abi::{decode_manifest, decode_outcome, encode_request};
use serde::Serialize;
use wasm_bindgen::prelude::*;

/// The memory cap in bytes: a module declaring a larger minimum or maximum is refused, and a
/// call after which the memory exceeds it is a memory stop. The desktop provider's default
/// (`k_rust_hook_wasmtime::Limits::default`, 256 MiB), which this crate cannot depend on, so that
/// a module refused on the desktop for its memory is refused here with the same diagnostic.
pub const MEMORY_CAP_BYTES: u64 = 256 << 20;

/// The reply tags (crate documentation, "Replies").
mod tag {
    pub const RETURNED: u8 = 0x00;
    pub const TRAPPED: u8 = 0x01;
    pub const FAILED: u8 = 0x02;
    pub const EXHAUSTED: u8 = 0x03;
}

#[wasm_bindgen]
extern "C" {
    /// The page's call of a module: `module`'s identity in hexadecimal, the entry's index, and
    /// the encoded request. `krs/browser/worker/src/hooks.ts` installs it as
    /// `globalThis.kRustHooks.callHook`. It must not call back into k-rust-wasm: it runs inside
    /// one of its exports.
    #[wasm_bindgen(catch, js_namespace = kRustHooks, js_name = callHook)]
    fn call_hook(module: &str, entry: u32, args: &[u8]) -> Result<Vec<u8>, JsValue>;
}

/// The page's answer to a call (crate documentation, "Replies").
#[derive(Debug, Eq, PartialEq)]
enum Reply<'a> {
    Returned(&'a [u8]),
    Trapped(String),
    Failed(String),
    Exhausted(Exhausted),
}

/// Reads a reply; `Err` names what is wrong with it.
fn read_reply(bytes: &[u8]) -> Result<Reply<'_>, String> {
    let text = |body: &[u8]| String::from_utf8_lossy(body).into_owned();
    match bytes.split_first() {
        Some((&tag::RETURNED, body)) => Ok(Reply::Returned(body)),
        Some((&tag::TRAPPED, body)) => Ok(Reply::Trapped(text(body))),
        Some((&tag::FAILED, body)) => Ok(Reply::Failed(text(body))),
        Some((&tag::EXHAUSTED, [resource])) => match resource {
            0x00 => Ok(Reply::Exhausted(Exhausted::Fuel)),
            0x01 => Ok(Reply::Exhausted(Exhausted::Memory)),
            0x02 => Ok(Reply::Exhausted(Exhausted::Time)),
            0x03 => Ok(Reply::Exhausted(Exhausted::Stack)),
            other => Err(format!(
                "the page's host replied an unknown resource {other:#04x}"
            )),
        },
        Some((&tag::EXHAUSTED, _)) => {
            Err("the page's host replied an exhaustion without exactly one resource byte".into())
        }
        Some((other, _)) => Err(format!(
            "the page's host replied an unknown tag {other:#04x}"
        )),
        None => Err("the page's host replied nothing".into()),
    }
}

/// How a call ended other than with its result.
enum Ended {
    Exhausted(Exhausted),
    Failed(String),
}

/// The span's bytes of a reply, or how the call ended otherwise.
fn returned(bytes: &[u8]) -> Result<&[u8], Ended> {
    match read_reply(bytes).map_err(Ended::Failed)? {
        Reply::Returned(span) => Ok(span),
        // The page's message already names what trapped (`evaluate trapped: …`).
        Reply::Trapped(message) | Reply::Failed(message) => Err(Ended::Failed(message)),
        Reply::Exhausted(resource) => Err(Ended::Exhausted(resource)),
    }
}

/// The bytes the page instantiates for a module that passed the static check: the module's own
/// bytes. HM-60b's fuel instrumentation replaces them here (crate documentation, "The metering
/// seam"); the identity remains that of `bytes`.
fn instantiation_bytes(bytes: &[u8], _validated: &ValidatedModule) -> Vec<u8> {
    bytes.to_vec()
}

/// The modules this instance of k-rust-wasm validated and has not registered yet, and those it
/// serves. The page's wasm instance runs on one thread.
#[derive(Default)]
struct Registry {
    validated: BTreeMap<Identity, ValidatedModule>,
    registered: BTreeMap<Identity, Arc<BrowserProvider>>,
}

thread_local! {
    static REGISTRY: RefCell<Registry> = RefCell::default();
}

/// A module that passed the static check, and the bytes the page instantiates for it.
#[wasm_bindgen(js_name = ValidatedHookModule)]
pub struct ValidatedHookModule {
    identity: Identity,
    bytes: Vec<u8>,
}

#[wasm_bindgen(js_class = ValidatedHookModule)]
impl ValidatedHookModule {
    /// The module's identity: the SHA-256 of the bytes validated, in lowercase hexadecimal.
    #[wasm_bindgen(getter)]
    pub fn identity(&self) -> String {
        self.identity.to_string()
    }

    /// The bytes the page compiles and instantiates (the validated bytes, until HM-60b's
    /// instrumentation replaces them).
    #[wasm_bindgen(getter)]
    pub fn bytes(&self) -> Vec<u8> {
        self.bytes.clone()
    }

    /// The memory cap the page applies after each call ([`MEMORY_CAP_BYTES`]).
    #[wasm_bindgen(getter, js_name = memoryCapBytes)]
    pub fn memory_cap_bytes(&self) -> f64 {
        // 2^28, exact in an f64.
        MEMORY_CAP_BYTES as f64
    }
}

/// Loading steps 1 and 2: the static check and the identity of a module, before the page
/// instantiates it.
///
/// # Errors
///
/// The validator's refusal, worded as the desktop's (`the module is refused: …`).
#[wasm_bindgen(js_name = validateHookModule)]
pub fn validate_hook_module(bytes: &[u8]) -> Result<ValidatedHookModule, JsError> {
    let validated = k_rust_hook_validate::validate(
        bytes,
        &Limits {
            memory_cap_bytes: MEMORY_CAP_BYTES,
        },
    )
    .map_err(|refusal| JsError::new(&format!("the module is refused: {refusal}")))?;
    let instantiated = instantiation_bytes(bytes, &validated);
    REGISTRY.with_borrow_mut(|registry| {
        registry.validated.insert(validated.identity, validated);
    });
    Ok(ValidatedHookModule {
        identity: validated.identity,
        bytes: instantiated,
    })
}

/// What a registered module serves, for the page.
#[derive(Serialize)]
struct Registered<'a> {
    identity: String,
    provider: &'a str,
    namespaces: &'a [String],
    entries: Vec<&'a str>,
}

/// Loading steps 4 and 5: the manifest the page read from the module `identity` validated
/// (its reply to one call of `manifest`), decoded, validated and checked against the namespaces
/// already served. Returns, as JSON, the identity, the provider's name, its namespaces and its
/// entries' names.
///
/// # Errors
///
/// An identity this instance did not validate or already serves, a manifest reply that is not
/// a returned span (`reading the manifest: …`), or the manifest's or its namespaces' refusal,
/// worded as the desktop's.
#[wasm_bindgen(js_name = registerHookModule)]
pub fn register_hook_module(identity: &str, manifest_reply: &[u8]) -> Result<String, JsError> {
    let identity = Identity::from_hex(identity)
        .ok_or_else(|| JsError::new(&format!("{identity:?} is not a module identity")))?;
    REGISTRY.with_borrow_mut(|registry| {
        let validated = *registry.validated.get(&identity).ok_or_else(|| {
            JsError::new(&format!(
                "the module {identity} was not validated by validateHookModule"
            ))
        })?;
        let manifest = match returned(manifest_reply) {
            Ok(bytes) => decode_manifest(bytes)
                .map_err(|error| JsError::new(&format!("the manifest does not decode: {error}")))?,
            Err(Ended::Failed(cause)) => {
                return Err(JsError::new(&format!("reading the manifest: {cause}")));
            }
            Err(Ended::Exhausted(resource)) => {
                return Err(JsError::new(&format!(
                    "reading the manifest exhausted {resource:?}"
                )));
            }
        };
        manifest
            .validate()
            .map_err(|error| JsError::new(&format!("the manifest is invalid: {error}")))?;
        let loaded: Vec<String> = default_table_namespaces()
            .map(str::to_owned)
            .chain(
                registry
                    .registered
                    .values()
                    .flat_map(|provider| provider.manifest.namespaces.iter().cloned()),
            )
            .collect();
        check_namespaces(&manifest.namespaces, &RESERVED_NAMESPACES, &loaded)
            .map_err(|collision| JsError::new(&collision.to_string()))?;
        let provider = Arc::new(BrowserProvider {
            identity,
            module: identity.to_string(),
            validated,
            manifest,
        });
        let description = serde_json::to_string(&Registered {
            identity: provider.module.clone(),
            provider: &provider.manifest.provider,
            namespaces: &provider.manifest.namespaces,
            entries: provider
                .manifest
                .entries
                .iter()
                .map(|entry| entry.name.as_str())
                .collect(),
        })
        .map_err(|error| JsError::new(&error.to_string()))?;
        registry.validated.remove(&identity);
        registry.registered.insert(identity, provider);
        Ok(description)
    })
}

/// The registered modules' providers, in identity order: what a hook table of this instance
/// registers (the wiring into a backend's table is not part of HM-60a).
pub fn registered_providers() -> Vec<Arc<BrowserProvider>> {
    REGISTRY.with_borrow(|registry| registry.registered.values().cloned().collect())
}

/// A hook module served by the page's WebAssembly engine.
///
/// It holds no JS value, only what the static check found and the manifest, so it is
/// `Send + Sync` as [`HookProvider`] requires.
pub struct BrowserProvider {
    identity: Identity,
    /// The identity in hexadecimal: the page's key for the module.
    module: String,
    validated: ValidatedModule,
    manifest: Manifest,
}

impl fmt::Debug for BrowserProvider {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("BrowserProvider")
            .field("identity", &self.identity)
            .field("manifest", &self.manifest)
            .finish_non_exhaustive()
    }
}

impl BrowserProvider {
    /// The module's identity, the SHA-256 digest of the bytes validated.
    #[must_use]
    pub fn identity(&self) -> Identity {
        self.identity
    }

    /// What the static check found.
    #[must_use]
    pub fn validated(&self) -> &ValidatedModule {
        &self.validated
    }

    /// `Outcome::Failed`, naming the module.
    fn failed(&self, cause: impl fmt::Display) -> Outcome {
        Outcome::Failed(format!(
            "hook module {} ({}): {cause}",
            self.manifest.provider, self.identity
        ))
    }

    /// Evaluating steps 2 to 6, through the page.
    fn call(
        &self,
        declared: &Entry,
        entry: EntryIndex,
        readings: &[Reading],
    ) -> Result<Outcome, Ended> {
        let request = encode_request(entry, readings)
            .map_err(|error| Ended::Failed(format!("the request does not encode: {error}")))?;
        // `encode_request` refuses an index above u32::MAX, so this conversion holds.
        let index = u32::try_from(entry.0)
            .map_err(|_| Ended::Failed(format!("the entry index {} exceeds u32::MAX", entry.0)))?;
        let reply = call_hook(&self.module, index, &request).map_err(|thrown| {
            Ended::Failed(format!("the page's host threw: {}", thrown_text(&thrown)))
        })?;
        let bytes = returned(&reply)?;
        let outcome = decode_outcome(bytes)
            .map_err(|error| Ended::Failed(format!("the outcome does not decode: {error}")))?;
        declared.check_outcome(&outcome).map_err(|defect| {
            Ended::Failed(format!(
                "the outcome of {} is not one its entry admits: {}",
                declared.name,
                defect_text(&defect)
            ))
        })?;
        Ok(outcome)
    }
}

impl HookProvider for BrowserProvider {
    fn manifest(&self) -> &Manifest {
        &self.manifest
    }

    fn evaluate(
        &self,
        entry: EntryIndex,
        readings: &[Reading],
        poll: &mut dyn StopPoll,
    ) -> Result<Outcome, Stopped> {
        poll.check()?;
        let Some(declared) = self.manifest.entries.get(entry.0) else {
            return Ok(self.failed(format_args!("no entry at index {}", entry.0)));
        };
        match self.call(declared, entry, readings) {
            Ok(outcome) => Ok(outcome),
            Err(Ended::Exhausted(resource)) => Err(poll.exhausted(resource)),
            Err(Ended::Failed(cause)) => Ok(self.failed(cause)),
        }
    }
}

/// A thrown JS value as text: its string, or an error's message.
fn thrown_text(thrown: &JsValue) -> String {
    thrown.as_string().unwrap_or_else(|| format!("{thrown:?}"))
}

/// The desktop provider's wording of an entry defect.
fn defect_text(defect: &EntryDefect) -> String {
    match defect {
        EntryDefect::ValueOfAnotherKind => "a value not of the entry's result kind".into(),
        EntryDefect::ArgumentOutOfRange(index) => {
            format!("the argument alternative {index}, beyond the entry's parameters")
        }
        EntryDefect::UndeclaredClass(class) => format!("the undeclared chosen class {class:?}"),
        other => format!("{other:?}"),
    }
}

#[cfg(test)]
mod tests {
    use super::{Exhausted, Reply, read_reply};

    #[test]
    fn replies_read_by_their_tag() {
        assert_eq!(read_reply(&[0x00, 7, 8]), Ok(Reply::Returned(&[7, 8])));
        assert_eq!(read_reply(&[0x00]), Ok(Reply::Returned(&[])));
        assert_eq!(read_reply(b"\x01boom"), Ok(Reply::Trapped("boom".into())));
        assert_eq!(read_reply(b"\x02gone"), Ok(Reply::Failed("gone".into())));
        assert_eq!(
            read_reply(&[0x03, 0x00]),
            Ok(Reply::Exhausted(Exhausted::Fuel))
        );
        assert_eq!(
            read_reply(&[0x03, 0x01]),
            Ok(Reply::Exhausted(Exhausted::Memory))
        );
        assert_eq!(
            read_reply(&[0x03, 0x02]),
            Ok(Reply::Exhausted(Exhausted::Time))
        );
        assert_eq!(
            read_reply(&[0x03, 0x03]),
            Ok(Reply::Exhausted(Exhausted::Stack))
        );
    }

    #[test]
    fn malformed_replies_are_refused() {
        assert!(read_reply(&[]).is_err());
        assert!(read_reply(&[0x04]).is_err());
        assert!(read_reply(&[0x03]).is_err());
        assert!(read_reply(&[0x03, 0x00, 0x00]).is_err());
        assert!(read_reply(&[0x03, 0x04]).is_err());
    }
}
