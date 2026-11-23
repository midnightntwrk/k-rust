//! The alt_bn128 entries: `KRYPTO.bn128valid`, `bn128g2valid`, `bn128add`, `bn128mul` and
//! `bn128ate`, whose points are constructor requirements (`G1Point(Int, Int)`,
//! `G2Point(Int, Int, Int, Int)`) of each entry.
//!
//! A stub until HM-10c1 fills it (`k_rust_hooks::krypto_mapping`, "BN128").

use k_rust_hooks::FnEntry;

/// The BN128 entries.
pub(crate) fn entries() -> Vec<FnEntry> {
    Vec::new()
}
