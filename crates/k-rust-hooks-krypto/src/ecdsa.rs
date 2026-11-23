//! The ECDSA entries: `KRYPTO.ecdsaPubKey` and `KRYPTO.ecdsaRecover` (alias
//! `SECP256K1.ecdsaRecover`), whose failure values outside the documented inputs are chosen
//! values of class `outside-domain`.
//!
//! A stub until HM-10b1 fills it (`k_rust_hooks::krypto_mapping`, "ECDSA").

use k_rust_hooks::FnEntry;

/// The ECDSA entries.
pub(crate) fn entries() -> Vec<FnEntry> {
    Vec::new()
}
