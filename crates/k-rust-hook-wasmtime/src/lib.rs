//! The wasmtime provider of hook modules, for desktop builds (HM-21b).
//!
//! [`WasmProvider`] serves a hook module (`docs/hook-module-abi.md`) as a [`HookProvider`]: the
//! host registers it in its hook table like a native provider, and every evaluation runs the
//! module's `evaluate` export under wasmtime with Cranelift.
//!
//! # Loading
//!
//! [`WasmProvider::load`] (or [`HookEngine::load`], which shares one engine between modules)
//! follows the ABI's loading steps:
//!
//! 1. the static check and the identity ([`k_rust_hook_validate::validate`], with the memory cap
//!    of [`Limits`]);
//! 2. compilation with Cranelift, under an engine whose features are the ABI's closed set
//!    ([`HookEngine::new`]);
//! 3. one instantiation under the call limits, a call of `manifest`, and the decoding of its span
//!    ([`k_rust_hooks_abi::decode_manifest`]);
//! 4. [`Manifest::validate`], then [`check_namespaces`] against [`RESERVED_NAMESPACES`] and the
//!    namespaces the host's other providers serve: `HookTable::register` refuses a name two
//!    providers give, not a namespace two providers serve, so a loader refuses that itself.
//!
//! Every failure refuses the module with a [`LoadError`]. At load there is no run and no
//! [`StopPoll`], so an exhausted resource refuses the module too ([`LoadError::Exhausted`]).
//!
//! # Evaluating
//!
//! [`HookProvider::evaluate`] polls the host's [`StopPoll`] once, then runs the call in a fresh
//! [`Store`] and instance, which it drops afterwards: no state of an earlier call (memory,
//! globals, tables, the allocator's bookkeeping) is visible to a later one, whatever the module
//! does. It writes the encoded request through `alloc`, calls `evaluate`, reads the returned span
//! after checking it lies in memory, decodes the outcome and checks it against its entry
//! ([`Entry::check_outcome`]). The ABI lets a host that discards the instance skip the `dealloc`
//! calls, and this one does.
//!
//! A call ends in one of three ways (the ABI's "Outcomes, failures and stops"):
//!
//! - an outcome, when everything above succeeds;
//! - [`Outcome::Failed`], naming the module by its provider name and identity, when the module
//!   traps, returns an `alloc` address or a span outside its memory, returns bytes that do not
//!   decode, or returns an outcome its entry does not admit;
//! - a stop, reported through [`StopPoll::exhausted`]:
//!   - [`Exhausted::Memory`] when the host refused a growth during the call (its memory cap, its
//!     table cap, or an allocation of its own that failed), whatever the module did next. It is
//!     checked first: a module whose allocation fails typically traps, and one that recovers
//!     returns a value that depends on the cap;
//!   - [`Exhausted::Fuel`] when the call's fuel ran out;
//!   - [`Exhausted::Stack`] when the engine's stack limit was reached.
//!
//! A growth past the module's own declared maximum fails on every host, so it is the module's
//! behaviour, not a stop. The fuel budget covers the whole call (`alloc` and `evaluate`).
//! wasmtime counts fuel per WebAssembly operator, so where a module stops does not depend on the
//! machine; it is a stop, never an outcome, so no outcome depends on the budget.
//!
//! # Concurrency
//!
//! The provider holds only immutable, shareable state (the compiled module, its pre-resolved
//! instantiation, the manifest), so it is `Send + Sync` without a lock, and evaluations on
//! several threads run in parallel, each in its own store.

use std::fmt;
use std::sync::Arc;

use k_rust_hook_validate::{
    Identity, NamespaceCollision, RESERVED_NAMESPACES, Refusal, ValidatedModule, check_namespaces,
};
use k_rust_hooks::{
    Entry, EntryDefect, EntryIndex, Exhausted, HookProvider, Manifest, ManifestError, Outcome,
    Reading, StopPoll, Stopped,
};
use k_rust_hooks_abi::{
    DecodeError, Span, decode_manifest, decode_outcome, encode_request, export,
};
use wasmtime::{
    Config, Engine, Instance, InstancePre, Linker, Memory, Module, OptLevel, ResourceLimiter,
    Store, Trap, WasmFeatures,
};

/// The ABI's closed feature set (`docs/hook-module-abi.md`, "Features") in wasmtime's
/// `WasmFeatures` (another wasmparser version's type than `k_rust_hook_validate::FEATURES`):
/// mutable globals, sign extension, multiple values, bulk memory and reference types beyond the
/// 1.0 core. `FLOATS` is not in it.
///
/// `k_rust_hook_validate::FEATURES` also has `GC_TYPES`, wasmparser's gate on `externref`; this
/// engine cannot have it, since wasmtime is built without its `gc` feature, so a module that
/// uses `externref` passes the static check and fails to compile ([`LoadError::Compile`]).
const ABI_FEATURES: WasmFeatures = WasmFeatures::MUTABLE_GLOBAL
    .union(WasmFeatures::SIGN_EXTENSION)
    .union(WasmFeatures::MULTI_VALUE)
    .union(WasmFeatures::BULK_MEMORY)
    .union(WasmFeatures::REFERENCE_TYPES);

/// The host's limits on a module: the static check's memory cap and the per-call budgets.
///
/// They are the host's, not the ABI's: no outcome depends on them, since exhausting any of them
/// is a stop.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Limits {
    /// The fuel (wasmtime's operator budget) of one call: `alloc` and `evaluate` together, or
    /// `manifest` at load.
    pub fuel: u64,
    /// The memory cap in bytes: a module declaring a larger minimum or maximum is refused at load,
    /// and a `memory.grow` past it is refused during a call ([`Exhausted::Memory`]).
    pub memory_cap_bytes: u64,
    /// The cap on a table's elements: a `table.grow` past it is refused during a call
    /// ([`Exhausted::Memory`], since a table's elements are host memory), and a module whose
    /// table starts larger is refused at load ([`LoadError::Exhausted`]).
    pub table_elements_cap: u64,
    /// The engine's WebAssembly stack in bytes (`Config::max_wasm_stack`); reaching it is
    /// [`Exhausted::Stack`]. The thread that calls [`HookProvider::evaluate`] needs this much
    /// native stack beyond its own use.
    pub max_wasm_stack_bytes: usize,
}

impl Default for Limits {
    /// 10^9 fuel (in the order of a second of compiled code), a 256 MiB memory cap, 2^20 table
    /// elements and wasmtime's default 512 KiB stack.
    fn default() -> Self {
        Self {
            fuel: 1_000_000_000,
            memory_cap_bytes: 256 << 20,
            table_elements_cap: 1 << 20,
            max_wasm_stack_bytes: 512 << 10,
        }
    }
}

/// A wasmtime engine configured for hook modules, with the limits its modules run under.
///
/// Cloning it shares the engine. Loading several modules with one engine shares the compiler and
/// its configuration; each module is still its own [`WasmProvider`].
#[derive(Clone)]
pub struct HookEngine {
    engine: Engine,
    limits: Limits,
}

impl fmt::Debug for HookEngine {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("HookEngine")
            .field("limits", &self.limits)
            .finish_non_exhaustive()
    }
}

impl HookEngine {
    /// An engine for hook modules under `limits`.
    ///
    /// Cranelift at `OptLevel::Speed`, fuel metering on, the stack limit of `limits`, no wasm
    /// backtraces, and exactly the ABI's closed feature set (`ABI_FEATURES`), every other
    /// feature off, floats included: no SIMD, threads, 64-bit or multiple memories, tail calls,
    /// exceptions, GC, custom page sizes or wide arithmetic. The static check refuses those
    /// already; the engine refusing them too keeps compiled code from depending on them. NaN
    /// canonicalisation is off and irrelevant, since a hook module contains no float instruction. There is no WASI and
    /// no component model: the crate does not enable them, and a module has no import to bind.
    ///
    /// Each instance's memory reserves the memory cap of `limits` of address space (plus
    /// wasmtime's guard region), not wasmtime's default of 4 GiB: no memory grows past the cap,
    /// so it never moves, and evaluations running in parallel under an address-space limit
    /// (`RLIMIT_AS`) do not fail to map their memories, which the host would report as
    /// [`Exhausted::Memory`], a stop that depends on how many other evaluations are live. The
    /// price is an explicit bounds check on memory accesses, which a 4 GiB reservation elides.
    ///
    /// # Errors
    ///
    /// wasmtime's refusal of the configuration (a stack limit of zero, for example).
    pub fn new(limits: Limits) -> Result<Self, LoadError> {
        let mut config = Config::new();
        config
            .cranelift_opt_level(OptLevel::Speed)
            .cranelift_nan_canonicalization(false)
            .consume_fuel(true)
            .max_wasm_stack(limits.max_wasm_stack_bytes)
            .memory_reservation(limits.memory_cap_bytes)
            .wasm_backtrace_max_frames(None)
            .wasm_features(WasmFeatures::all().difference(ABI_FEATURES), false)
            .wasm_features(ABI_FEATURES, true);
        let engine = Engine::new(&config).map_err(|error| LoadError::Engine(error.to_string()))?;
        Ok(Self { engine, limits })
    }

    /// The limits its modules run under.
    #[must_use]
    pub fn limits(&self) -> &Limits {
        &self.limits
    }

    /// Loads the module `bytes`, refusing it when it serves a namespace of `loaded` (the
    /// namespaces the host's other providers serve) or of [`RESERVED_NAMESPACES`].
    ///
    /// # Errors
    ///
    /// The first [`LoadError`] of the loading steps (crate documentation, "Loading").
    pub fn load<L: AsRef<str>>(
        &self,
        bytes: &[u8],
        loaded: impl IntoIterator<Item = L>,
    ) -> Result<WasmProvider, LoadError> {
        let validated = k_rust_hook_validate::validate(
            bytes,
            &k_rust_hook_validate::Limits {
                memory_cap_bytes: self.limits.memory_cap_bytes,
            },
        )
        .map_err(LoadError::Refused)?;
        let module = Module::from_binary(&self.engine, bytes)
            .map_err(|error| LoadError::Compile(error.to_string()))?;
        let pre = Linker::new(&self.engine)
            .instantiate_pre(&module)
            .map_err(|error| LoadError::Compile(error.to_string()))?;
        let manifest = read_manifest(&pre, &self.limits).map_err(|ended| match ended {
            Ended::Exhausted(resource) => LoadError::Exhausted(resource),
            Ended::Failed(cause) => LoadError::Failed(cause),
        })?;
        let manifest = decode_manifest(&manifest).map_err(LoadError::UndecodableManifest)?;
        manifest.validate().map_err(LoadError::InvalidManifest)?;
        check_namespaces(&manifest.namespaces, &RESERVED_NAMESPACES, loaded)
            .map_err(LoadError::Namespace)?;
        Ok(WasmProvider {
            inner: Arc::new(Inner {
                pre,
                limits: self.limits,
                validated,
                manifest,
            }),
        })
    }
}

/// A hook module served through wasmtime.
///
/// Cloning it shares the compiled module.
#[derive(Clone)]
pub struct WasmProvider {
    inner: Arc<Inner>,
}

struct Inner {
    pre: InstancePre<CallState>,
    limits: Limits,
    validated: ValidatedModule,
    manifest: Manifest,
}

impl fmt::Debug for WasmProvider {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("WasmProvider")
            .field("identity", &self.inner.validated.identity)
            .field("limits", &self.inner.limits)
            .field("manifest", &self.inner.manifest)
            .finish_non_exhaustive()
    }
}

impl WasmProvider {
    /// Loads `bytes` in an engine of its own under `limits` ([`HookEngine::new`], then
    /// [`HookEngine::load`]).
    ///
    /// # Errors
    ///
    /// The engine's or the loading's [`LoadError`].
    pub fn load<L: AsRef<str>>(
        bytes: &[u8],
        limits: Limits,
        loaded: impl IntoIterator<Item = L>,
    ) -> Result<Self, LoadError> {
        HookEngine::new(limits)?.load(bytes, loaded)
    }

    /// The module's identity, the SHA-256 digest of the bytes loaded: what a report or a cache
    /// key names the module by.
    #[must_use]
    pub fn identity(&self) -> Identity {
        self.inner.validated.identity
    }

    /// What the static check found: the identity, the memory's declared limits, the exports.
    #[must_use]
    pub fn validated(&self) -> &ValidatedModule {
        &self.inner.validated
    }

    /// The limits its calls run under.
    #[must_use]
    pub fn limits(&self) -> &Limits {
        &self.inner.limits
    }
}

impl HookProvider for WasmProvider {
    fn manifest(&self) -> &Manifest {
        &self.inner.manifest
    }

    fn evaluate(
        &self,
        entry: EntryIndex,
        readings: &[Reading],
        poll: &mut dyn StopPoll,
    ) -> Result<Outcome, Stopped> {
        poll.check()?;
        let inner = &*self.inner;
        let Some(declared) = inner.manifest.entries.get(entry.0) else {
            return Ok(inner.failed(format_args!("no entry at index {}", entry.0)));
        };
        match inner.evaluate(declared, entry, readings) {
            Ok(outcome) => Ok(outcome),
            Err(Ended::Exhausted(resource)) => Err(poll.exhausted(resource)),
            Err(Ended::Failed(cause)) => Ok(inner.failed(cause)),
        }
    }
}

impl Inner {
    /// `Outcome::Failed`, naming the module.
    fn failed(&self, cause: impl fmt::Display) -> Outcome {
        Outcome::Failed(format!(
            "hook module {} ({}): {cause}",
            self.manifest.provider, self.validated.identity
        ))
    }

    /// Evaluating steps 2 to 6, in a fresh instance.
    fn evaluate(
        &self,
        declared: &Entry,
        entry: EntryIndex,
        readings: &[Reading],
    ) -> Result<Outcome, Ended> {
        let request = encode_request(entry, readings)
            .map_err(|error| Ended::Failed(format!("the request does not encode: {error}")))?;
        let len = u32::try_from(request.len())
            .map_err(|_| Ended::Failed("the request exceeds 4 GiB".into()))?;
        let (mut store, instance, memory) = instantiate(&self.pre, &self.limits)?;
        let alloc = instance
            .get_typed_func::<i32, i32>(&mut store, export::ALLOC)
            .map_err(|error| Ended::Failed(error.to_string()))?;
        let evaluate = instance
            .get_typed_func::<(i32, i32), i64>(&mut store, export::EVALUATE)
            .map_err(|error| Ended::Failed(error.to_string()))?;
        let ptr = alloc.call(&mut store, len.cast_signed());
        let ptr = settled(&store, export::ALLOC, ptr)?.cast_unsigned();
        if !within(&store, memory, ptr, len) {
            return Err(Ended::Failed(format!(
                "alloc({len}) returned {ptr}, a buffer outside memory ({} bytes)",
                memory.data_size(&store)
            )));
        }
        memory.data_mut(&mut store)[ptr as usize..][..request.len()].copy_from_slice(&request);
        let bits = evaluate.call(&mut store, (ptr.cast_signed(), len.cast_signed()));
        let bits = settled(&store, export::EVALUATE, bits)?;
        let bytes = read_span(&store, memory, export::EVALUATE, bits)?;
        let outcome = decode_outcome(&bytes)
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

/// How a call ended other than with its result.
enum Ended {
    Exhausted(Exhausted),
    Failed(String),
}

/// A fresh store under `limits`, and an instance of `pre` in it with its memory.
fn instantiate(
    pre: &InstancePre<CallState>,
    limits: &Limits,
) -> Result<(Store<CallState>, Instance, Memory), Ended> {
    let mut store = Store::new(pre.module().engine(), CallState::new(limits));
    store.limiter(|state| state);
    store
        .set_fuel(limits.fuel)
        .map_err(|error| Ended::Failed(format!("setting the fuel: {error}")))?;
    // Instantiation runs no module code (a module has no start function). A trap here is the
    // module's (a segment outside its memory or table); any other error is the host's: an
    // allocation of the instance's memory or tables that failed, a stop like a refused growth.
    let instance = match pre.instantiate(&mut store) {
        Err(error) if !store.data().refused && error.downcast_ref::<Trap>().is_none() => {
            return Err(Ended::Exhausted(Exhausted::Memory));
        }
        instance => settled(&store, "instantiation", instance)?,
    };
    let memory = instance
        .get_memory(&mut store, export::MEMORY)
        .ok_or_else(|| Ended::Failed("no memory export".into()))?;
    Ok((store, instance, memory))
}

/// Loading step 3: one instantiation, `manifest`, and the bytes of its span.
fn read_manifest(pre: &InstancePre<CallState>, limits: &Limits) -> Result<Vec<u8>, Ended> {
    let (mut store, instance, memory) = instantiate(pre, limits)?;
    let manifest = instance
        .get_typed_func::<(), i64>(&mut store, export::MANIFEST)
        .map_err(|error| Ended::Failed(error.to_string()))?;
    let bits = manifest.call(&mut store, ());
    let bits = settled(&store, export::MANIFEST, bits)?;
    read_span(&store, memory, export::MANIFEST, bits)
}

/// The result of `what` (a call or the instantiation), read with the host's refusal of a growth
/// first: a refused growth is a stop whatever the module did after it.
fn settled<R>(
    store: &Store<CallState>,
    what: &str,
    result: wasmtime::Result<R>,
) -> Result<R, Ended> {
    if store.data().refused {
        return Err(Ended::Exhausted(Exhausted::Memory));
    }
    result.map_err(|error| match error.downcast_ref::<Trap>() {
        Some(Trap::OutOfFuel) => Ended::Exhausted(Exhausted::Fuel),
        Some(Trap::StackOverflow) => Ended::Exhausted(Exhausted::Stack),
        // The trap's own description only: the error's context chain is host detail.
        Some(trap) => Ended::Failed(format!("{what} trapped: {trap}")),
        None if error.is::<wasmtime::OutOfMemory>() => Ended::Exhausted(Exhausted::Memory),
        None => Ended::Failed(format!("{what} failed: {error}")),
    })
}

/// Whether the `len` bytes at `ptr` lie in `memory` as it is now.
fn within(store: &Store<CallState>, memory: Memory, ptr: u32, len: u32) -> bool {
    u64::from(ptr) + u64::from(len) <= memory.data_size(store) as u64
}

/// The bytes of the span `bits` that `name` returned, checked to lie in memory.
fn read_span(
    store: &Store<CallState>,
    memory: Memory,
    name: &str,
    bits: i64,
) -> Result<Vec<u8>, Ended> {
    let span = Span::from_bits(bits.cast_unsigned());
    if !within(store, memory, span.ptr, span.len) {
        return Err(Ended::Failed(format!(
            "{name} returned the span of {} bytes at {}, outside memory ({} bytes)",
            span.len,
            span.ptr,
            memory.data_size(store)
        )));
    }
    Ok(memory.data(store)[span.ptr as usize..][..span.len as usize].to_vec())
}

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

/// A store's state: the caps, and whether the host refused a growth.
struct CallState {
    memory_cap_bytes: u64,
    table_elements_cap: u64,
    /// The host refused a growth: its cap, or an allocation of its own that failed.
    refused: bool,
    /// The last memory growth was within the module's declared maximum and the cap, and was
    /// allowed: if it then fails, the host's allocation failed.
    growth_allowed: bool,
}

impl CallState {
    fn new(limits: &Limits) -> Self {
        Self {
            memory_cap_bytes: limits.memory_cap_bytes,
            table_elements_cap: limits.table_elements_cap,
            refused: false,
            growth_allowed: false,
        }
    }
}

impl ResourceLimiter for CallState {
    fn memory_growing(
        &mut self,
        _current: usize,
        desired: usize,
        maximum: Option<usize>,
    ) -> wasmtime::Result<bool> {
        // `maximum` is the memory's declared maximum. A growth past it fails on every host
        // (wasmtime refuses it after this returns), so it is the module's behaviour, not a stop.
        if maximum.is_some_and(|maximum| desired > maximum) {
            self.growth_allowed = false;
            return Ok(true);
        }
        if desired as u64 > self.memory_cap_bytes {
            self.refused = true;
            self.growth_allowed = false;
            return Ok(false);
        }
        self.growth_allowed = true;
        Ok(true)
    }

    fn memory_grow_failed(&mut self, _error: wasmtime::Error) -> wasmtime::Result<()> {
        // Called after a refusal by the declared maximum (not a stop) or after an allowed growth
        // whose allocation failed (the host's memory, a stop).
        if std::mem::take(&mut self.growth_allowed) {
            self.refused = true;
        }
        Ok(())
    }

    fn table_growing(
        &mut self,
        _current: usize,
        desired: usize,
        maximum: Option<usize>,
    ) -> wasmtime::Result<bool> {
        if maximum.is_some_and(|maximum| desired > maximum) {
            return Ok(true);
        }
        if desired as u64 > self.table_elements_cap {
            self.refused = true;
            return Ok(false);
        }
        Ok(true)
    }

    fn table_grow_failed(&mut self, error: wasmtime::Error) -> wasmtime::Result<()> {
        if error.is::<wasmtime::OutOfMemory>() {
            self.refused = true;
        }
        Ok(())
    }
}

/// Why a module was not loaded.
#[derive(Debug)]
pub enum LoadError {
    /// wasmtime refused the engine's configuration.
    Engine(String),
    /// The static check refused the module.
    Refused(Refusal),
    /// wasmtime refused to compile or prepare the module (a module the static check accepts and
    /// this engine does not support, such as one using `externref` without wasmtime's `gc`).
    Compile(String),
    /// Instantiating it or calling `manifest` trapped, failed, or returned a span outside memory.
    Failed(String),
    /// Instantiating it or calling `manifest` exhausted a resource under the call limits.
    Exhausted(Exhausted),
    /// The manifest's bytes do not decode.
    UndecodableManifest(DecodeError),
    /// The manifest is invalid ([`Manifest::validate`]).
    InvalidManifest(ManifestError),
    /// The manifest serves a reserved namespace or one another provider serves.
    Namespace(NamespaceCollision),
}

impl fmt::Display for LoadError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Engine(cause) => write!(formatter, "the engine configuration: {cause}"),
            Self::Refused(refusal) => write!(formatter, "the module is refused: {refusal}"),
            Self::Compile(cause) => write!(formatter, "the module does not compile: {cause}"),
            Self::Failed(cause) => write!(formatter, "reading the manifest: {cause}"),
            Self::Exhausted(resource) => {
                write!(formatter, "reading the manifest exhausted {resource:?}")
            }
            Self::UndecodableManifest(error) => {
                write!(formatter, "the manifest does not decode: {error}")
            }
            Self::InvalidManifest(error) => write!(formatter, "the manifest is invalid: {error}"),
            Self::Namespace(collision) => write!(formatter, "{collision}"),
        }
    }
}

impl std::error::Error for LoadError {}

#[cfg(test)]
mod tests;
