//! The ECDSA entries: `KRYPTO.ecdsaPubKey` and `KRYPTO.ecdsaRecover` (alias
//! `SECP256K1.ecdsaRecover`), whose failure values outside the documented inputs are chosen
//! values of class `outside-domain`.
//!
//! `ECDSARecover` "takes a 32-character byte string of a message, v, r, s of the signed message
//! and returns the 64-character public key used to sign the message", and `ECDSAPubKey` "takes a
//! 32-character byte string of a private key, and returns the 64 byte hex-encoded public key"
//! (blockchain-k-plugin `krypto.md`:80-82): the description gives a value only where a key
//! exists and says nothing elsewhere, so there every value of the result sort is a model's. The
//! evaluators give the key on the documented inputs and a chosen failure value everywhere else
//! (`k_rust_hooks::krypto_mapping`, "ECDSA").

use k_rust_hooks::num_bigint::BigInt;
use k_rust_hooks::num_traits::ToPrimitive;
use k_rust_hooks::{
    Alternative, BuiltinSort, ChosenClass, Entry, FnEntry, Kind, Outcome, Reading, StopPoll,
    Stopped, Value,
};
use k256::ecdsa::{RecoveryId, Signature, VerifyingKey};
use k256::elliptic_curve::sec1::ToSec1Point;

use crate::digest::{hex_output, read_bytes};

/// The ECDSA entries: `ecdsaPubKey`, then `ecdsaRecover`.
pub(crate) fn entries() -> Vec<FnEntry> {
    let bytes = || Kind::Sort(BuiltinSort::Bytes);
    vec![
        FnEntry::new(
            Entry::new(
                "KRYPTO.ecdsaPubKey",
                vec![bytes()],
                Kind::Sort(BuiltinSort::String),
            )
            .chosen(ChosenClass::OutsideDomain),
            ecdsa_public_key,
        ),
        FnEntry::new(
            Entry::new(
                "KRYPTO.ecdsaRecover",
                vec![bytes(), Kind::Sort(BuiltinSort::Int), bytes(), bytes()],
                bytes(),
            )
            .alias("SECP256K1.ecdsaRecover")
            .chosen(ChosenClass::OutsideDomain),
            ecdsa_recover,
        ),
    ]
}

/// The hex public key of a secret: the 64 bytes of the uncompressed secp256k1 point without its
/// SEC1 tag. The host gives exactly one reading; another number gives no outcome.
fn ecdsa_public_key(readings: &[Reading], _poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    let [secret] = readings else {
        return Ok(Outcome::NotApplicable);
    };
    let Some(secret) = read_bytes(secret) else {
        return Ok(Outcome::NotApplicable);
    };
    let secret = if secret.len() == 32 {
        k256::SecretKey::from_slice(secret).ok()
    } else {
        None
    };
    let encoded = secret
        .map(|secret| secret.public_key().to_sec1_point(false))
        .and_then(|point| point.as_bytes().get(1..).map(hex_output));
    Ok(encoded.map_or_else(
        || failure_value(Value::String(String::new()), Value::String("00".into())),
        |encoded| Outcome::Value(Value::String(encoded)),
    ))
}

/// k-rust's failure value of `ecdsaRecover` or `ecdsaPubKey`, `failure`, outside the documented
/// domain, chosen (class `outside-domain`) with `other` as another model's: the description
/// gives no value there, so every value of the sort is a model's, and both are of a length no
/// key has, so a value of a key's length is never a failure value.
fn failure_value(failure: Value, other: Value) -> Outcome {
    Outcome::Chosen {
        value: failure,
        class: ChosenClass::OutsideDomain,
        alternatives: vec![Alternative::Value(other)],
    }
}

/// The public key that signed a 32-byte message hash with `v` (27 or 28), `r` and `s`. The host
/// gives exactly four readings; another number gives no outcome.
fn ecdsa_recover(readings: &[Reading], _poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    let [message_hash, v, r, s] = readings else {
        return Ok(Outcome::NotApplicable);
    };
    let Some(message_hash) = read_bytes(message_hash) else {
        return Ok(Outcome::NotApplicable);
    };
    let Some(v) = read_int(v) else {
        return Ok(Outcome::NotApplicable);
    };
    let Some(r) = read_bytes(r) else {
        return Ok(Outcome::NotApplicable);
    };
    let Some(s) = read_bytes(s) else {
        return Ok(Outcome::NotApplicable);
    };

    let Some(v) = v.to_u8().filter(|v| matches!(v, 27 | 28)) else {
        return Ok(failed_recovery());
    };
    let Some(recovery_id) = v
        .checked_sub(27)
        .and_then(|id| RecoveryId::try_from(id).ok())
    else {
        return Ok(failed_recovery());
    };
    let Ok(message_hash): Result<[u8; 32], _> = message_hash.try_into() else {
        return Ok(failed_recovery());
    };
    let Ok(r): Result<[u8; 32], _> = r.try_into() else {
        return Ok(failed_recovery());
    };
    let Ok(s): Result<[u8; 32], _> = s.try_into() else {
        return Ok(failed_recovery());
    };
    let mut signature_bytes = [0_u8; 64];
    signature_bytes[..32].copy_from_slice(&r);
    signature_bytes[32..].copy_from_slice(&s);
    let Ok(signature) = Signature::from_slice(&signature_bytes) else {
        return Ok(failed_recovery());
    };
    let Ok(key) = VerifyingKey::recover_from_prehash(&message_hash, &signature, recovery_id) else {
        return Ok(failed_recovery());
    };
    let encoded = key.to_sec1_point(false);
    let Some(coordinates) = encoded.as_bytes().get(1..) else {
        return Ok(failed_recovery());
    };
    Ok(Outcome::Value(Value::Bytes(coordinates.to_vec())))
}

/// k-rust's `ecdsaRecover` outside the documented domain: the empty `Bytes`, or `[0]` in another
/// model ([`failure_value`]).
fn failed_recovery() -> Outcome {
    failure_value(Value::Bytes(Vec::new()), Value::Bytes(vec![0]))
}

/// The `Int` value a reading holds, if it holds one.
fn read_int(reading: &Reading) -> Option<&BigInt> {
    match reading {
        Reading::Value(Value::Int(value)) => Some(value),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use k_rust_hooks::num_bigint::BigInt;
    use k_rust_hooks::{
        Alternative, BuiltinSort, ChosenClass, Entry, Exhausted, Kind, NeverStop, Outcome, Reading,
        StopPoll, Stopped, Value,
    };
    use k256::ecdsa::SigningKey;
    use sha2::{Digest, Sha256};
    use sha3::Keccak256;

    use super::entries;

    /// The bytes of an uncompressed secp256k1 public key without its SEC1 tag.
    const KEY_BYTES: usize = 64;

    /// The outcome of the ECDSA entry that serves `hook` (by name or alias) on `readings`.
    fn evaluate(hook: &str, readings: &[Reading]) -> Result<Outcome, Stopped> {
        evaluate_with(hook, readings, &mut NeverStop)
    }

    fn evaluate_with(
        hook: &str,
        readings: &[Reading],
        poll: &mut dyn StopPoll,
    ) -> Result<Outcome, Stopped> {
        let entry = entries()
            .into_iter()
            .find(|entry| entry.entry.names().any(|name| name == hook))
            .unwrap_or_else(|| panic!("no ECDSA entry serves {hook}"));
        (entry.evaluate)(readings, poll)
    }

    fn bytes(value: &[u8]) -> Reading {
        Reading::Value(Value::Bytes(value.to_vec()))
    }

    fn int(value: impl Into<BigInt>) -> Reading {
        Reading::Value(Value::Int(value.into()))
    }

    fn string(value: &str) -> Outcome {
        Outcome::Value(Value::String(value.into()))
    }

    /// `ecdsaPubKey`'s outcome outside the documented domain.
    fn no_public_key() -> Outcome {
        Outcome::Chosen {
            value: Value::String(String::new()),
            class: ChosenClass::OutsideDomain,
            alternatives: vec![Alternative::Value(Value::String("00".into()))],
        }
    }

    /// `ecdsaRecover`'s outcome outside the documented domain.
    fn no_recovered_key() -> Outcome {
        Outcome::Chosen {
            value: Value::Bytes(Vec::new()),
            class: ChosenClass::OutsideDomain,
            alternatives: vec![Alternative::Value(Value::Bytes(vec![0]))],
        }
    }

    /// Counts the polls an evaluation makes, and never stops it.
    #[derive(Default)]
    struct CountingPoll {
        polls: usize,
    }

    impl StopPoll for CountingPoll {
        fn check(&mut self) -> Result<(), Stopped> {
            self.polls += 1;
            Ok(())
        }

        fn exhausted(&mut self, _resource: Exhausted) -> Stopped {
            Stopped::raised()
        }
    }

    const CURVE_ORDER: [u8; 32] = [
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xfe, 0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36,
        0x41, 0x41,
    ];

    /// The ECDSA rows of `k_rust_hooks::krypto_mapping`'s entry table, transcribed from the
    /// KRYPTO mapping test (`krypto_entries` in `k-rust-hooks/src/tests.rs`).
    fn spec_entries() -> Vec<Entry> {
        let sort = Kind::Sort;
        vec![
            Entry::new(
                "KRYPTO.ecdsaPubKey",
                vec![sort(BuiltinSort::Bytes)],
                sort(BuiltinSort::String),
            )
            .chosen(ChosenClass::OutsideDomain),
            Entry::new(
                "KRYPTO.ecdsaRecover",
                vec![
                    sort(BuiltinSort::Bytes),
                    sort(BuiltinSort::Int),
                    sort(BuiltinSort::Bytes),
                    sort(BuiltinSort::Bytes),
                ],
                sort(BuiltinSort::Bytes),
            )
            .alias("SECP256K1.ecdsaRecover")
            .chosen(ChosenClass::OutsideDomain),
        ]
    }

    #[test]
    fn the_entries_are_the_specs() {
        let entries: Vec<Entry> = entries().into_iter().map(|entry| entry.entry).collect();
        assert_eq!(entries, spec_entries());
    }

    /// A symbolic argument at any position reads `Opaque`, and the evaluator gives no outcome.
    #[test]
    fn symbolic_arguments_stay_not_applicable_for_every_hook() {
        assert_eq!(
            evaluate("KRYPTO.ecdsaPubKey", &[Reading::Opaque]),
            Ok(Outcome::NotApplicable)
        );

        for hook in ["KRYPTO.ecdsaRecover", "SECP256K1.ecdsaRecover"] {
            for position in 0..4 {
                let mut arguments = [bytes(&[1; 32]), int(27), bytes(&[1; 32]), bytes(&[1; 32])];
                arguments[position] = Reading::Opaque;
                assert_eq!(
                    evaluate(hook, &arguments),
                    Ok(Outcome::NotApplicable),
                    "{hook}, symbolic position {position}"
                );
            }
        }
    }

    #[test]
    fn derives_the_uncompressed_public_key_without_its_prefix() {
        let mut secret = [0_u8; 32];
        secret[31] = 1;
        let expected = concat!(
            "79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798",
            "483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8"
        );

        assert_eq!(
            evaluate("KRYPTO.ecdsaPubKey", &[bytes(&secret)]),
            Ok(string(expected))
        );
        assert_eq!(
            evaluate("KRYPTO.ecdsaPubKey", &[bytes(&[0; 32])]),
            Ok(no_public_key())
        );
    }

    #[test]
    fn invalid_concrete_secrets_yield_the_empty_public_key() {
        for (name, secret) in [
            ("empty", vec![]),
            ("31 bytes", vec![1; 31]),
            ("zero scalar", vec![0; 32]),
            ("33 bytes", vec![1; 33]),
            ("curve order", CURVE_ORDER.to_vec()),
        ] {
            assert_eq!(
                evaluate("KRYPTO.ecdsaPubKey", &[bytes(&secret)]),
                Ok(no_public_key()),
                "{name}"
            );
        }
    }

    #[test]
    fn recovers_a_public_key_from_a_prehash_signature() {
        let mut secret = [0_u8; 32];
        secret[31] = 1;
        let signing_key = SigningKey::from_slice(&secret).expect("valid secret key");
        let message_hash = Sha256::digest(b"k-rust recovery test");
        let (signature, recovery_id) = signing_key.sign_prehash_recoverable(&message_hash);
        let signature = signature.to_bytes();
        let arguments = [
            bytes(&message_hash),
            int(27 + recovery_id.to_byte()),
            bytes(&signature[..32]),
            bytes(&signature[32..]),
        ];
        let public_key = signing_key.verifying_key().to_sec1_point(false);

        assert_eq!(
            evaluate("KRYPTO.ecdsaRecover", &arguments),
            Ok(Outcome::Value(Value::Bytes(
                public_key.as_bytes()[1..].to_vec()
            )))
        );
        assert_eq!(
            evaluate("SECP256K1.ecdsaRecover", &arguments),
            Ok(Outcome::Value(Value::Bytes(
                public_key.as_bytes()[1..].to_vec()
            )))
        );
    }

    /// The concrete arguments outside the documented domain, each with its name.
    /// A case's name, then the message hash, `v`, `r` and `s`.
    type Recovery = (&'static str, Vec<u8>, BigInt, Vec<u8>, Vec<u8>);

    fn invalid_recoveries() -> Vec<Recovery> {
        let hash = vec![1_u8; 32];
        let scalar = vec![1_u8; 32];
        vec![
            (
                "negative v",
                hash.clone(),
                (-1).into(),
                scalar.clone(),
                scalar.clone(),
            ),
            (
                "v = 26",
                hash.clone(),
                26.into(),
                scalar.clone(),
                scalar.clone(),
            ),
            (
                "v = 29",
                hash.clone(),
                29.into(),
                scalar.clone(),
                scalar.clone(),
            ),
            (
                "v = 30",
                hash.clone(),
                30.into(),
                scalar.clone(),
                scalar.clone(),
            ),
            (
                "v >= 256",
                hash.clone(),
                256.into(),
                scalar.clone(),
                scalar.clone(),
            ),
            (
                "31-byte hash",
                vec![1; 31],
                27.into(),
                scalar.clone(),
                scalar.clone(),
            ),
            (
                "33-byte hash",
                vec![1; 33],
                27.into(),
                scalar.clone(),
                scalar.clone(),
            ),
            (
                "31-byte r",
                hash.clone(),
                27.into(),
                vec![1; 31],
                scalar.clone(),
            ),
            (
                "33-byte zero-prefixed r",
                hash.clone(),
                27.into(),
                [vec![0], scalar.clone()].concat(),
                scalar.clone(),
            ),
            (
                "31-byte s",
                hash.clone(),
                27.into(),
                scalar.clone(),
                vec![1; 31],
            ),
            (
                "33-byte s",
                hash.clone(),
                27.into(),
                scalar.clone(),
                vec![1; 33],
            ),
            (
                "zero r",
                hash.clone(),
                27.into(),
                vec![0; 32],
                scalar.clone(),
            ),
            (
                "s at curve order",
                hash,
                27.into(),
                scalar,
                CURVE_ORDER.to_vec(),
            ),
        ]
    }

    #[test]
    fn invalid_concrete_recoveries_return_empty_bytes() {
        for (name, hash, v, r, s) in invalid_recoveries() {
            let arguments = [bytes(&hash), int(v), bytes(&r), bytes(&s)];
            assert_eq!(
                evaluate("KRYPTO.ecdsaRecover", &arguments),
                Ok(no_recovered_key()),
                "{name}"
            );
        }

        let symbolic = [
            bytes(&[1; 32]),
            Reading::Opaque,
            bytes(&[1; 32]),
            bytes(&[1; 32]),
        ];
        assert_eq!(
            evaluate("KRYPTO.ecdsaRecover", &symbolic),
            Ok(Outcome::NotApplicable)
        );
    }

    /// `SECP256K1.ecdsaRecover` is k-rust's name for `KRYPTO.ecdsaRecover`: the same function on
    /// the documented domain and the same failure value, the empty `Bytes`, outside it.
    #[test]
    fn secp256k1_alias_agrees_with_its_krypto_spelling() {
        let mut secret = [0_u8; 32];
        secret[31] = 7;
        let signing_key = SigningKey::from_slice(&secret).expect("valid secret key");
        let message_hash = Keccak256::digest(b"k-rust alias test");
        let (signature, recovery_id) = signing_key.sign_prehash_recoverable(&message_hash);
        let signature = signature.to_bytes();
        let recovery = |v: BigInt| {
            [
                bytes(&message_hash),
                int(v),
                bytes(&signature[..32]),
                bytes(&signature[32..]),
            ]
        };
        let public_key = signing_key.verifying_key().to_sec1_point(false);

        let valid = recovery((27 + recovery_id.to_byte()).into());
        assert_eq!(
            evaluate("SECP256K1.ecdsaRecover", &valid),
            Ok(Outcome::Value(Value::Bytes(
                public_key.as_bytes()[1..].to_vec()
            )))
        );
        assert_eq!(
            evaluate("SECP256K1.ecdsaRecover", &valid),
            evaluate("KRYPTO.ecdsaRecover", &valid)
        );

        let invalid_v = recovery(29.into());
        assert_eq!(
            evaluate("SECP256K1.ecdsaRecover", &invalid_v),
            Ok(no_recovered_key())
        );
        assert_eq!(
            evaluate("SECP256K1.ecdsaRecover", &invalid_v),
            evaluate("KRYPTO.ecdsaRecover", &invalid_v)
        );
    }

    /// Every outcome on the documented inputs is a key, of a key's length (64 bytes, 128 hex
    /// digits), and every chosen value and alternative outside them is of another length, so a
    /// reader that tells a failure by its length (the backend's open-value classifier until it
    /// reads the outcome's class) agrees with the outcome. Neither evaluator polls.
    #[test]
    fn keys_and_failure_values_differ_in_length_and_nothing_polls() {
        let key_length = |hook: &str, value: &Value| match (hook, value) {
            ("KRYPTO.ecdsaPubKey", Value::String(key)) => key.len() == 2 * KEY_BYTES,
            ("KRYPTO.ecdsaRecover", Value::Bytes(key)) => key.len() == KEY_BYTES,
            _ => panic!("{hook}: a value of another sort, {value:?}"),
        };

        let mut secret = [0_u8; 32];
        secret[31] = 1;
        let signing_key = SigningKey::from_slice(&secret).expect("valid secret key");
        let message_hash = Sha256::digest(b"k-rust recovery test");
        let (signature, recovery_id) = signing_key.sign_prehash_recoverable(&message_hash);
        let signature = signature.to_bytes();

        let mut cases: Vec<(&str, Vec<Reading>)> = vec![
            ("KRYPTO.ecdsaPubKey", vec![bytes(&secret)]),
            ("KRYPTO.ecdsaPubKey", vec![bytes(&[0; 32])]),
            ("KRYPTO.ecdsaPubKey", vec![bytes(&CURVE_ORDER)]),
            ("KRYPTO.ecdsaPubKey", vec![bytes(&[])]),
            (
                "KRYPTO.ecdsaRecover",
                vec![
                    bytes(&message_hash),
                    int(27 + recovery_id.to_byte()),
                    bytes(&signature[..32]),
                    bytes(&signature[32..]),
                ],
            ),
        ];
        cases.extend(invalid_recoveries().into_iter().map(|(_, hash, v, r, s)| {
            (
                "KRYPTO.ecdsaRecover",
                vec![bytes(&hash), int(v), bytes(&r), bytes(&s)],
            )
        }));

        let (mut keys, mut failures) = (0, 0);
        for (hook, readings) in cases {
            let mut poll = CountingPoll::default();
            match evaluate_with(hook, &readings, &mut poll) {
                Ok(Outcome::Value(value)) => {
                    assert!(key_length(hook, &value), "{hook}: {value:?}");
                    keys += 1;
                }
                Ok(Outcome::Chosen {
                    value,
                    class: ChosenClass::OutsideDomain,
                    alternatives,
                }) => {
                    assert!(!key_length(hook, &value), "{hook}: {value:?}");
                    for alternative in alternatives {
                        let Alternative::Value(alternative) = alternative else {
                            panic!("{hook}: an argument alternative");
                        };
                        assert!(!key_length(hook, &alternative), "{hook}: {alternative:?}");
                    }
                    failures += 1;
                }
                other => panic!("{hook}: {other:?}"),
            }
            assert_eq!(poll.polls, 0, "{hook}");
        }
        assert_eq!((keys, failures), (2, 16));
    }
}
