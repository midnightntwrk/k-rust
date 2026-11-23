//! k-rust's `KRYPTO`, `HASH` and `SECP256K1` hooks as a hook provider.
//!
//! The `KRYPTO` hooks are declared by blockchain-k-plugin `plugin/krypto.md`; the `HASH` and
//! `SECP256K1` names are k-rust's aliases of their `KRYPTO` spellings, and `KRYPTO.sha3256`
//! (alias `HASH.sha3_256`) is the plugin's SHA3-256 hex hook under a name the plugin does not
//! use. Their contract is `docs/compatibility.md`, "Cryptographic hooks". The entries and
//! outcomes are those `k_rust_hooks::krypto_mapping` lists.
//!
//! The crate depends only on the interface and the crypto crates, so it builds natively for
//! the backend's default table and as a wasm module. Each module owns its entries:
//! - `digest`: the hex and raw digests (`KRYPTO` and `HASH` spellings);
//! - `ecdsa`: `ecdsaPubKey` and `ecdsaRecover` (`KRYPTO` and `SECP256K1` spellings);
//! - `bn128`: the alt_bn128 validity, sum, product and pairing, through constructor
//!   requirements.
//!
//! This file assembles them and needs no edit when a module gains entries.

use k_rust_hooks::{FnEntry, FnProvider};

mod bn128;
mod digest;
mod ecdsa;

/// The provider's name in manifests and reports.
pub const PROVIDER: &str = "k-rust-hooks-krypto";

/// The namespaces the provider serves.
pub const NAMESPACES: [&str; 3] = ["KRYPTO", "HASH", "SECP256K1"];

/// Every entry, with its evaluation: the digests, then ECDSA, then BN128.
#[must_use]
pub fn entries() -> Vec<FnEntry> {
    let mut entries = digest::entries();
    entries.extend(ecdsa::entries());
    entries.extend(bn128::entries());
    entries
}

/// The provider.
///
/// # Panics
///
/// If the entries do not form a valid manifest, which the crate's tests rule out.
#[must_use]
pub fn provider() -> FnProvider {
    FnProvider::new(PROVIDER, NAMESPACES, entries())
        .expect("KRYPTO's entries form a valid manifest")
}

#[cfg(test)]
mod tests {
    use k_rust_hooks::{HookProvider, HookTable};
    use std::sync::Arc;

    /// The names k-rust's crypto contract covers (kink-native's `K_RUST_CRYPTO_CONTRACT_HOOKS`
    /// at `fa837730b`).
    const CRYPTO_CONTRACT_HOOKS: [&str; 20] = [
        "HASH.keccak256",
        "HASH.ripemd160",
        "HASH.sha256",
        "HASH.sha3_256",
        "KRYPTO.bn128add",
        "KRYPTO.bn128ate",
        "KRYPTO.bn128g2valid",
        "KRYPTO.bn128mul",
        "KRYPTO.bn128valid",
        "KRYPTO.ecdsaPubKey",
        "KRYPTO.ecdsaRecover",
        "KRYPTO.keccak256",
        "KRYPTO.keccak256raw",
        "KRYPTO.ripemd160",
        "KRYPTO.ripemd160raw",
        "KRYPTO.sha256",
        "KRYPTO.sha256raw",
        "KRYPTO.sha3256",
        "KRYPTO.sha512_256raw",
        "SECP256K1.ecdsaRecover",
    ];

    #[test]
    fn the_provider_registers_and_serves_only_crypto_contract_names() {
        let provider = super::provider();
        assert_eq!(provider.manifest().namespaces, super::NAMESPACES);
        let mut table = HookTable::new();
        table
            .register(Arc::new(provider))
            .expect("the provider registers in an empty table");
        let unknown: Vec<&str> = table
            .names()
            .filter(|name| !CRYPTO_CONTRACT_HOOKS.contains(name))
            .collect();
        assert!(
            unknown.is_empty(),
            "names outside the contract: {unknown:?}"
        );
    }
}
