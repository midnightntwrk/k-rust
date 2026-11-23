//! k-rust's `KRYPTO`, `HASH` and `SECP256K1` hooks as a hook module.
//!
//! The module is [`k_rust_hooks_krypto::provider`] behind the exports of
//! `docs/hook-module-abi.md` (`memory`, `alloc`, `dealloc`, `manifest`, `evaluate`), which
//! [`k_rust_hooks_guest::export_hook_module!`] emits. Its manifest names the provider
//! `k-rust-hooks-krypto`, declares the namespaces `KRYPTO`, `HASH` and `SECP256K1`, and lists the
//! provider's 15 entries, whose names and aliases are the 20 hooks of k-rust's crypto contract.
//! The entries, their outcomes and the reasons for them are the provider crate's; this crate
//! adds nothing to them.
//!
//! Built for `wasm32-unknown-unknown` by `tests/module/check.sh` (the release profile with
//! `panic = "abort"`, fat LTO and one codegen unit, every machine-specific path remapped, then
//! `wasm-tools strip --all`), it imports nothing and contains no floating-point instruction; the
//! stripped bytes are the module a host loads and the bytes its identity digests. On other
//! targets the crate only checks that the provider function builds a provider.

k_rust_hooks_guest::export_hook_module!(k_rust_hooks_krypto::provider);
