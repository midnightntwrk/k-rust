//! The digest entries: `KRYPTO.keccak256`, `sha256`, `sha3256`, `ripemd160` (hex `String`
//! results, aliases `HASH.keccak256`, `HASH.sha256`, `HASH.sha3_256`, `HASH.ripemd160`) and
//! `KRYPTO.keccak256raw`, `sha256raw`, `sha512_256raw`, `ripemd160raw` (`Bytes` results).
//!
//! A stub until HM-10b1 fills it (`k_rust_hooks::krypto_mapping`, "Digests").

use k_rust_hooks::FnEntry;

/// The digest entries.
pub(crate) fn entries() -> Vec<FnEntry> {
    Vec::new()
}
