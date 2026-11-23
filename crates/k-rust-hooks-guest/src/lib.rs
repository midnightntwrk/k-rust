//! The guest side of the hook-module ABI, version 1: the exports that make a
//! [`HookProvider`] a hook module.
//!
//! `docs/hook-module-abi.md` is the normative description of the ABI. A hook module is a
//! `cdylib` built for `wasm32-unknown-unknown` that exports `memory`, `alloc`, `dealloc`,
//! `manifest` and `evaluate`; [`export_hook_module!`] emits the last four over a function that
//! builds the provider (Rust's default memory export is the fifth):
//!
//! ```ignore
//! k_rust_hooks_guest::export_hook_module!(k_rust_hooks_krypto::provider);
//! ```
//!
//! The macro is invoked once per module, over the module's whole provider: the five exports
//! are the module's, not an entry's. A generator that emits one item per hook function (KRS's
//! `#[k::hook_fn]`) assembles the entries into one provider function and invokes the macro on
//! it, or calls [`export`]'s functions from exports of its own.
//!
//! # What the exports do
//!
//! - `alloc(len)` and `dealloc(ptr, len)` are [`alloc`] and [`dealloc`]: the global allocator at
//!   the layout of `len` bytes, so a span's buffer (allocated exactly at its length) is freed by
//!   `dealloc(span.ptr, span.len)`, and `alloc(0)` is a dangling address `dealloc(_, 0)` accepts.
//! - `manifest()` builds the provider, encodes its manifest ([`manifest_bytes`]) and returns its
//!   span. A manifest the ABI cannot encode traps (a panic, under `panic = "abort"`): the host
//!   refuses the module.
//! - `evaluate(ptr, len)` builds the provider, reads the request at `ptr` without freeing or
//!   writing it, and returns the span of the encoded outcome ([`evaluate_bytes`]). Every
//!   defect the glue can see is an encoded [`Outcome::Failed`], never a trap: a request that
//!   does not decode, one that breaks the host's preconditions (an entry index outside the
//!   manifest, a reading count other than the entry's arity, a top-level `Mismatch`, a reading
//!   that does not conform to its parameter's kind), a provider that returns [`Stopped`](k_rust_hooks::Stopped)
//!   (nothing in a module raises a stop), and an outcome the ABI cannot encode.
//!
//! The glue keeps no state between calls: every call builds the provider anew from the module's
//! code and reads nothing a previous call left, the manifest included. The provider function
//! must therefore be deterministic, which a function of the module's code alone is. The
//! allocator's own bookkeeping survives a call (its free lists decide the addresses of later
//! buffers), but no outcome or manifest byte depends on it.
//!
//! Inside a module the provider is evaluated with [`NeverStop`]: a module imports nothing, so it
//! cannot reach the host's poll. The host polls once before each call and meters the module's
//! fuel, which is its stop inside a call.
//!
//! # Building a module
//!
//! The exports exist only on `wasm32` targets, since a span carries a 32-bit address; on any
//! other target the macro only checks that its argument builds a provider, so a module crate
//! still builds and checks natively. A module is built for `wasm32-unknown-unknown` with
//! `panic = "abort"` (a panic is then a trap, which the host reads as a failure) and shipped
//! stripped (`wasm-tools strip --all`). `tests/module/check.sh` builds this crate's
//! `toy_module` example that way and checks it against the module rules: no imports, no
//! floats, no start function, no custom sections, the five exports at their types.
//!
//! The glue and the codec contain no floating-point code: `Int`s cross the boundary as
//! two's-complement bytes, and the glue formats only its own messages and the `Display` of the
//! codec's errors. A provider must likewise keep `BigInt`'s radix conversions off its paths:
//! with num-bigint's `std` feature (on in the workspace), formatting a `BigInt` in decimal
//! (`Display`, `Debug`, `to_string`, `to_str_radix` at a radix that is not a power of two, and so
//! the `Debug` of a [`Value`](k_rust_hooks::Value)) and parsing one (`parse_bytes`,
//! `from_str_radix`, likewise) estimate the digit count in `f64`, which the module rule refuses.

use std::alloc::Layout;
use std::fmt;

use k_rust_hooks::{HookProvider, Manifest, NeverStop, Outcome, Reading};
use k_rust_hooks_abi::{EncodeError, decode_request, encode_manifest, encode_outcome};

/// The interface a module's provider implements, re-exported so a module names the same crate
/// instance as its glue.
pub use k_rust_hooks;
/// The encoding the glue uses, re-exported for modules and generators.
pub use k_rust_hooks_abi;

#[cfg(test)]
mod tests;

/// Emits the hook-module exports `alloc`, `dealloc`, `manifest` and `evaluate` over a
/// provider.
///
/// The argument is an expression of a type that implements `Fn() -> P` for a
/// [`HookProvider`] `P`: a path to a function (`k_rust_hooks_krypto::provider`) or a closure.
/// It is called once in each call of `manifest` and of `evaluate`, so it must give the same
/// provider every time; nothing it builds outlives the call.
///
/// Invoke it once, at the module crate's top level. On `wasm32` targets it emits the exports,
/// under their ABI names (`#[unsafe(export_name = ..)]`, on items no other code can name); on
/// other targets it emits only a type check of the argument.
#[macro_export]
macro_rules! export_hook_module {
    ($provider:expr $(,)?) => {
        #[cfg(target_arch = "wasm32")]
        const _: () = {
            #[unsafe(export_name = "alloc")]
            extern "C" fn k_rust_hooks_guest_alloc(len: usize) -> *mut u8 {
                $crate::alloc(len)
            }

            /// # Safety
            ///
            /// The ABI's: `ptr` and `len` were handed out together, and are freed once.
            #[unsafe(export_name = "dealloc")]
            unsafe extern "C" fn k_rust_hooks_guest_dealloc(ptr: *mut u8, len: usize) {
                // SAFETY: the caller's contract.
                unsafe { $crate::dealloc(ptr, len) }
            }

            #[unsafe(export_name = "manifest")]
            extern "C" fn k_rust_hooks_guest_manifest() -> u64 {
                $crate::export::manifest($provider)
            }

            /// # Safety
            ///
            /// The ABI's: the `len` bytes at `ptr` are the module's memory, written by the host.
            #[unsafe(export_name = "evaluate")]
            unsafe extern "C" fn k_rust_hooks_guest_evaluate(ptr: *const u8, len: usize) -> u64 {
                // SAFETY: the caller's contract.
                unsafe { $crate::export::evaluate($provider, ptr, len) }
            }
        };
        #[cfg(not(target_arch = "wasm32"))]
        const _: fn() = || $crate::export::check(&$provider);
    };
}

/// A buffer of `len` bytes, for `alloc`: the global allocator's allocation at the layout of
/// `len` bytes, or for `len == 0` a dangling address that [`dealloc`] accepts with length 0.
///
/// # Panics
///
/// If `len` exceeds `isize::MAX`; an allocation the allocator refuses aborts. In a module
/// either is a trap, which the ABI asks of a module that cannot allocate.
#[must_use]
pub fn alloc(len: usize) -> *mut u8 {
    if len == 0 {
        return std::ptr::NonNull::<u8>::dangling().as_ptr();
    }
    let layout = layout(len);
    // SAFETY: `layout` has a nonzero size.
    let ptr = unsafe { std::alloc::alloc(layout) };
    if ptr.is_null() {
        std::alloc::handle_alloc_error(layout);
    }
    ptr
}

/// Frees a buffer [`alloc`] or a returned span handed out, for `dealloc`.
///
/// # Safety
///
/// `ptr` and `len` must have been handed out together, by [`alloc`] or as the address and
/// length of a buffer [`into_raw`] gave, and the buffer must not be freed again.
pub unsafe fn dealloc(ptr: *mut u8, len: usize) {
    if len != 0 {
        // SAFETY: the caller's contract: `ptr` was allocated at this layout.
        unsafe { std::alloc::dealloc(ptr, layout(len)) }
    }
}

fn layout(len: usize) -> Layout {
    let Ok(layout) = Layout::array::<u8>(len) else {
        panic!("a buffer of {len} bytes exceeds isize::MAX");
    };
    layout
}

/// `bytes` as a buffer of exactly its length, which `dealloc(ptr, len)` frees: its address and
/// its length. The caller owns the buffer.
#[must_use]
pub fn into_raw(bytes: Vec<u8>) -> (*mut u8, usize) {
    let len = bytes.len();
    // A boxed slice is allocated at the layout of its length (none when empty), the layout
    // `dealloc` frees.
    let ptr = Box::into_raw(bytes.into_boxed_slice()).cast::<u8>();
    (ptr, len)
}

/// The provider's encoded manifest, what `manifest` returns.
///
/// # Errors
///
/// What the ABI cannot encode in the manifest ([`encode_manifest`]).
pub fn manifest_bytes<P: HookProvider + ?Sized>(provider: &P) -> Result<Vec<u8>, EncodeError> {
    encode_manifest(provider.manifest())
}

/// The outcome of the encoded request `request`, what `evaluate` encodes: the provider's
/// outcome, or [`Outcome::Failed`] for a request that does not decode or breaks the host's
/// preconditions, and for a provider that stops.
pub fn outcome_of<P: HookProvider + ?Sized>(provider: &P, request: &[u8]) -> Outcome {
    let manifest = provider.manifest();
    let request = match decode_request(request) {
        Ok(request) => request,
        Err(error) => {
            return failed(
                manifest,
                format_args!("the request does not decode: {error}"),
            );
        }
    };
    let Some(entry) = manifest.entries.get(request.entry.0) else {
        return failed(
            manifest,
            format_args!(
                "a request of entry {}, where the manifest has {}",
                request.entry.0,
                manifest.entries.len()
            ),
        );
    };
    if request.readings.len() != entry.arity() {
        return failed(
            manifest,
            format_args!(
                "{}: {} readings for {} parameters",
                entry.name,
                request.readings.len(),
                entry.arity()
            ),
        );
    }
    for (position, (reading, kind)) in request.readings.iter().zip(&entry.parameters).enumerate() {
        if matches!(reading, Reading::Mismatch) {
            return failed(
                manifest,
                format_args!(
                    "{}: argument {position} is a top-level mismatch, whose outcome the host applies",
                    entry.name
                ),
            );
        }
        if !reading.conforms(kind, &entry.requirements) {
            return failed(
                manifest,
                format_args!(
                    "{}: argument {position} is not a reading of its parameter's kind",
                    entry.name
                ),
            );
        }
    }
    match provider.evaluate(request.entry, &request.readings, &mut NeverStop) {
        Ok(outcome) => outcome,
        Err(_stopped) => failed(
            manifest,
            format_args!(
                "{}: the provider stopped, but nothing in a module raises a stop",
                entry.name
            ),
        ),
    }
}

/// The encoded outcome of the encoded request `request`, what `evaluate` returns: always the
/// encoding of an outcome ([`outcome_of`]), [`Outcome::Failed`] when the ABI cannot encode the
/// provider's.
pub fn evaluate_bytes<P: HookProvider + ?Sized>(provider: &P, request: &[u8]) -> Vec<u8> {
    let manifest = provider.manifest();
    encode_outcome(&outcome_of(provider, request)).unwrap_or_else(|error| {
        encode_failed(&failed(
            manifest,
            format_args!("the outcome cannot be encoded: {error}"),
        ))
    })
}

fn failed(manifest: &Manifest, message: fmt::Arguments<'_>) -> Outcome {
    Outcome::Failed(format!("{}: {message}", manifest.provider))
}

/// The message of [`FAILED_UNENCODABLE`].
const UNENCODABLE: &[u8; 41] = b"the failure message exceeds the ABI limit";

/// The encoding of `Failed` with [`UNENCODABLE`]: tag `0x05`, then the message as `bytes`.
const FAILED_UNENCODABLE: [u8; 46] = {
    let mut bytes = [0; 46];
    bytes[0] = 0x05;
    let length = (UNENCODABLE.len() as u32).to_le_bytes();
    let mut index = 0;
    while index < 4 {
        bytes[1 + index] = length[index];
        index += 1;
    }
    let mut index = 0;
    while index < UNENCODABLE.len() {
        bytes[5 + index] = UNENCODABLE[index];
        index += 1;
    }
    bytes
};

/// `outcome`, a `Failed`, encoded; a fixed `Failed` when its message is too long to encode.
fn encode_failed(outcome: &Outcome) -> Vec<u8> {
    encode_outcome(outcome).unwrap_or_else(|_| FAILED_UNENCODABLE.to_vec())
}

/// The bodies of the exports [`export_hook_module!`] emits, for a generator that writes its own
/// `extern "C"` items. They take the function that builds the provider and build it once per
/// call.
///
/// [`manifest`](export::manifest) and [`evaluate`](export::evaluate) return a span's bits
/// ([`Span::to_bits`](k_rust_hooks_abi::Span::to_bits)), which hold a 32-bit address: they are
/// for `wasm32` targets, and panic where an address does not fit.
pub mod export {
    use k_rust_hooks::HookProvider;
    use k_rust_hooks_abi::Span;

    use crate::{evaluate_bytes, into_raw, manifest_bytes};

    /// The body of `manifest() -> i64`: the span of the provider's encoded manifest.
    ///
    /// # Panics
    ///
    /// If the ABI cannot encode the manifest (a trap in a module: the host refuses it), or the
    /// buffer's address does not fit 32 bits (not on `wasm32`).
    pub fn manifest<P: HookProvider>(provider: impl FnOnce() -> P) -> u64 {
        let provider = provider();
        match manifest_bytes(&provider) {
            Ok(bytes) => span(bytes),
            Err(error) => panic!(
                "{}: the manifest cannot be encoded: {error}",
                provider.manifest().provider
            ),
        }
    }

    /// The body of `evaluate(ptr: i32, len: i32) -> i64`: the span of the encoded outcome of the
    /// request in the `len` bytes at `ptr`, which it neither frees nor writes.
    ///
    /// # Safety
    ///
    /// For `len > 0`, the `len` bytes at `ptr` must be initialised memory the call may read.
    ///
    /// # Panics
    ///
    /// If the buffer's address does not fit 32 bits (not on `wasm32`).
    pub unsafe fn evaluate<P: HookProvider>(
        provider: impl FnOnce() -> P,
        ptr: *const u8,
        len: usize,
    ) -> u64 {
        let request = if len == 0 {
            &[][..]
        } else {
            // SAFETY: the caller's contract.
            unsafe { std::slice::from_raw_parts(ptr, len) }
        };
        span(evaluate_bytes(&provider(), request))
    }

    /// Checks, at compile time only, that `provider` builds a provider: what
    /// [`export_hook_module!`](crate::export_hook_module) emits off `wasm32`.
    pub fn check<P: HookProvider, F: FnOnce() -> P>(_provider: &F) {}

    /// The span of `bytes` as a buffer the host owns.
    fn span(bytes: Vec<u8>) -> u64 {
        let (ptr, len) = into_raw(bytes);
        let (Ok(ptr), Ok(len)) = (u32::try_from(ptr.addr()), u32::try_from(len)) else {
            panic!("a span outside a 32-bit memory");
        };
        Span { ptr, len }.to_bits()
    }
}
