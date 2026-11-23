//! The backend's end-to-end tests of the `KRYPTO`, `HASH` and `SECP256K1` hooks.
//!
//! The hooks are evaluated by `k_rust_hooks_krypto`'s provider, which the default hook table
//! holds (`crate::default_hooks`, feature `krypto`). Their contract is `docs/compatibility.md`,
//! "Cryptographic hooks". The class of an open value comes with the provider's outcome
//! (`crate::hook_table`), on every route that classifies one (`super::evaluate_composed`,
//! `super::withheld_in_proof`, through `super::HookOutcome::Served`): the ECDSA failure value is a
//! chosen value, and the BN128 `\bottom` of a non-point or of pairing lists of different lengths
//! is undescribed, both `outside-domain`, the one class their entries declare. No arm of
//! `super::chosen_value` names them.

// Test-only for k-rust's build identity too, whose scan (`crates/k-rust/build/source_digest.rs`)
// reads the test attribute only on a line of its own.
#[cfg(test)]
#[cfg(feature = "krypto")]
mod tests;
