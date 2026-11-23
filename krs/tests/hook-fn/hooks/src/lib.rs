//! The `hook-fn` package's hooks crate: the two functions its semantics names with
//! `hook = language_hooks::..`, which krs builds into the package's hook module.

use num_bigint::BigInt;

/// `n` plus one. The result type is a value, so the entry is defined on every argument.
#[k::hook_fn]
pub fn add_one(n: &BigInt) -> BigInt {
    n + 1u32
}

/// Half of `n` where `n` is even. The result type is an `Option`, so the entry is partial:
/// `None`, at every odd `n`, states that the application has no value.
#[k::hook_fn]
pub fn half(n: &BigInt) -> Option<BigInt> {
    (n % 2u32 == BigInt::from(0u32)).then(|| n / 2u32)
}
