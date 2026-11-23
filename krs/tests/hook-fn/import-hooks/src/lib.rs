//! A hooks crate for the `hook-fn` package's semantics whose module imports a function: its
//! `add_one` adds an offset read from the host. A hook module imports nothing, since its outcome
//! must be a function of its arguments alone, so the hook loader refuses the module krs builds
//! from this crate.
//!
//! Only the module build (`--cfg krs_hook_module`) declares the import, which the wasm32 link
//! leaves to the host by its explicit import module. The native build, which the package's
//! collector links and which reads each entry's signature without calling it, defines the
//! function instead, so that link has no undefined symbol to resolve.

use num_bigint::BigInt;

#[cfg(krs_hook_module)]
#[link(wasm_import_module = "host")]
unsafe extern "C" {
    /// An offset the host would supply: the module's one import.
    safe fn host_offset() -> u32;
}

/// The native build's stand-in for the import, never called.
#[cfg(not(krs_hook_module))]
const fn host_offset() -> u32 {
    0
}

/// `n` plus the host's offset.
#[k::hook_fn]
pub fn add_one(n: &BigInt) -> BigInt {
    n + host_offset()
}

/// Half of `n` where `n` is even, as the package's own hooks crate computes it: the semantics
/// names both entries, so this crate gives both.
#[k::hook_fn]
pub fn half(n: &BigInt) -> Option<BigInt> {
    (n % 2u32 == BigInt::from(0u32)).then(|| n / 2u32)
}
