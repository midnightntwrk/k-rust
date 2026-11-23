//! What the backend's open-value classifier (`super::chosen_value`) reads of the `KRYPTO`
//! hooks' values.
//!
//! The `KRYPTO`, `HASH` and `SECP256K1` hooks are evaluated by `k_rust_hooks_krypto`'s provider,
//! which the default hook table holds (`crate::default_hooks`, feature `krypto`). Their contract
//! is `docs/compatibility.md`, "Cryptographic hooks". Where the evaluation composes a served
//! hook's outcome (`super::evaluate_composed`), the class of an open value comes with the
//! outcome (`crate::hook_table`): the ECDSA failure value is a chosen value, and the BN128
//! `\bottom` of a non-point is undescribed, both `outside-domain`. Every route that classifies
//! an evaluator's outcome by itself (`super::withheld_in_proof`, a constant fold's
//! `super::chosen_value`) reads it from the outcome: the `\bottom` by `chosen_value`'s arm, and
//! the ECDSA failure value by its length ([`is_failure_value`]).

use super::bytes;
use crate::term::Term;

/// Whether `value`, the evaluator's value of `ecdsaRecover` or `ecdsaPubKey` (`hook`), is the
/// value it gives outside the documented domain (`super::chosen_value`, `OutsideDomain`).
///
/// `ECDSARecover` "takes a 32-character byte string of a message, v, r, s of the signed message
/// and returns the 64-character public key used to sign the message", and `ECDSAPubKey` "takes a
/// 32-character byte string of a private key, and returns the 64 byte hex-encoded public key"
/// (`krypto.md`:80-82): the description gives a value only where a key exists, and says nothing
/// elsewhere. The evaluator (`k_rust_hooks_krypto`'s `ecdsa` module, served by the default
/// table) returns a key exactly on the documented inputs (`ecdsa_recover` accepts only a 32-byte
/// hash, `v` of 27 or 28 and 32-byte `r` and `s` from which a key is recovered;
/// `ecdsa_public_key` only a 32-byte secret in `[1, n)`), where every model gives that key, and
/// its failure value everywhere else: the empty `Bytes`, which no 64-byte key is, and the empty
/// `String`, which no 128-digit hex key is. So the value decides the class: a value of another
/// length than a key's is no key. The other model's failure values its chosen outcome offers
/// (`failure_value`, sampled by the host under a `choice_sampling` seed) are of such a length
/// too.
pub(super) fn is_failure_value(hook: &str, value: &Term) -> bool {
    match hook {
        "KRYPTO.ecdsaPubKey" => {
            super::string::read_string(value).is_some_and(|key| key.len() != 2 * KEY_BYTES)
        }
        _ => bytes::read_bytes(value).is_some_and(|key| key.len() != KEY_BYTES),
    }
}

/// The bytes of an uncompressed secp256k1 public key without its SEC1 tag: two 32-byte
/// coordinates.
const KEY_BYTES: usize = 64;

// Test-only for k-rust's build identity too, whose scan (`crates/k-rust/build/source_digest.rs`)
// reads the test attribute only on a line of its own.
#[cfg(test)]
#[cfg(feature = "krypto")]
mod tests;
