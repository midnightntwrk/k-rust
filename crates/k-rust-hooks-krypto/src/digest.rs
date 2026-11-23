//! The digest entries: `KRYPTO.keccak256`, `sha256`, `sha3256`, `ripemd160` (hex `String`
//! results, aliases `HASH.keccak256`, `HASH.sha256`, `HASH.sha3_256`, `HASH.ripemd160`) and
//! `KRYPTO.keccak256raw`, `sha256raw`, `sha512_256raw`, `ripemd160raw` (`Bytes` results).
//!
//! Each digest is the value of a named standard hash function of its `Bytes` argument, so it is
//! defined on every `Bytes` value; a hex output writes it as two lowercase hexadecimal digits per
//! byte (`k_rust_hooks::krypto_mapping`, "Digests").

use k_rust_hooks::{
    BuiltinSort, Definedness, Entry, Evaluator, FnEntry, Kind, Outcome, Reading, StopPoll, Stopped,
    Value,
};
use ripemd::Ripemd160;
use sha2::{Digest, Sha256, Sha512_256};
use sha3::{Keccak256, Sha3_256};

/// The digest entries: the four hex digests, then the four raw ones.
pub(crate) fn entries() -> Vec<FnEntry> {
    vec![
        hex_entry("KRYPTO.keccak256", "HASH.keccak256", hash_hex::<Keccak256>),
        hex_entry("KRYPTO.sha256", "HASH.sha256", hash_hex::<Sha256>),
        hex_entry("KRYPTO.sha3256", "HASH.sha3_256", hash_hex::<Sha3_256>),
        hex_entry("KRYPTO.ripemd160", "HASH.ripemd160", hash_hex::<Ripemd160>),
        raw_entry("KRYPTO.keccak256raw", hash_raw::<Keccak256>),
        raw_entry("KRYPTO.sha256raw", hash_raw::<Sha256>),
        raw_entry("KRYPTO.sha512_256raw", hash_raw::<Sha512_256>),
        raw_entry("KRYPTO.ripemd160raw", hash_raw::<Ripemd160>),
    ]
}

/// A digest of a `Bytes` argument with a `result`, defined on every argument.
fn digest_entry(name: &str, result: BuiltinSort) -> Entry {
    Entry::new(
        name,
        vec![Kind::Sort(BuiltinSort::Bytes)],
        Kind::Sort(result),
    )
    .definedness(Definedness::OnEveryArgument)
}

fn hex_entry(name: &str, alias: &str, evaluate: Evaluator) -> FnEntry {
    FnEntry::new(
        digest_entry(name, BuiltinSort::String).alias(alias),
        evaluate,
    )
}

fn raw_entry(name: &str, evaluate: Evaluator) -> FnEntry {
    FnEntry::new(digest_entry(name, BuiltinSort::Bytes), evaluate)
}

fn hash_hex<D>(readings: &[Reading], poll: &mut dyn StopPoll) -> Result<Outcome, Stopped>
where
    D: Digest,
{
    let Some(digest) = digest::<D>(readings, poll)? else {
        return Ok(Outcome::NotApplicable);
    };
    Ok(Outcome::Value(Value::String(hex_output(&digest))))
}

/// The hex `String` of a hook with a hex output: two hexadecimal digits per byte, the more
/// significant first, the letter digits lowercase (AM-2 of `docs/amendments.md`).
pub(crate) fn hex_output(input: &[u8]) -> String {
    let mut encoded = String::with_capacity(input.len() * 2);
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for byte in input {
        encoded.push(char::from(HEX[usize::from(byte >> 4)]));
        encoded.push(char::from(HEX[usize::from(byte & 0x0f)]));
    }
    encoded
}

fn hash_raw<D>(readings: &[Reading], poll: &mut dyn StopPoll) -> Result<Outcome, Stopped>
where
    D: Digest,
{
    let Some(digest) = digest::<D>(readings, poll)? else {
        return Ok(Outcome::NotApplicable);
    };
    Ok(Outcome::Value(Value::Bytes(digest)))
}

/// The digest of the one argument, or `None` when it is not a `Bytes` value (it reads
/// `Opaque`). The host gives exactly one reading, its arity check coming first; any other
/// number gives `None` too. Polls before each 64 KiB chunk, so never on an empty input.
fn digest<D>(readings: &[Reading], poll: &mut dyn StopPoll) -> Result<Option<Vec<u8>>, Stopped>
where
    D: Digest,
{
    let [input] = readings else {
        return Ok(None);
    };
    let Some(input) = read_bytes(input) else {
        return Ok(None);
    };
    let mut digest = D::new();
    for chunk in input.chunks(64 * 1024) {
        poll.check()?;
        digest.update(chunk);
    }
    Ok(Some(digest.finalize().to_vec()))
}

/// The `Bytes` value a reading holds, if it holds one.
pub(crate) fn read_bytes(reading: &Reading) -> Option<&[u8]> {
    match reading {
        Reading::Value(Value::Bytes(bytes)) => Some(bytes),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use k_rust_hooks::{
        BuiltinSort, Definedness, Entry, Exhausted, Kind, NeverStop, Outcome, Reading, StopPoll,
        Stopped, Value,
    };

    use super::entries;

    /// The outcome of the digest entry that serves `hook` (by name or alias) on `readings`.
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
            .unwrap_or_else(|| panic!("no digest entry serves {hook}"));
        (entry.evaluate)(readings, poll)
    }

    fn bytes(value: &[u8]) -> Reading {
        Reading::Value(Value::Bytes(value.to_vec()))
    }

    fn string(value: &str) -> Outcome {
        Outcome::Value(Value::String(value.into()))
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

    /// A poll that has stopped: a cancelled run.
    struct Cancelled;

    impl StopPoll for Cancelled {
        fn check(&mut self) -> Result<(), Stopped> {
            Err(Stopped::raised())
        }

        fn exhausted(&mut self, _resource: Exhausted) -> Stopped {
            Stopped::raised()
        }
    }

    /// The digest rows of `k_rust_hooks::krypto_mapping`'s entry table, transcribed from the
    /// KRYPTO mapping test (`krypto_entries` in `k-rust-hooks/src/tests.rs`).
    fn spec_entries() -> Vec<Entry> {
        let digest = |name: &str, alias: Option<&str>, result: BuiltinSort| {
            let entry = Entry::new(
                name,
                vec![Kind::Sort(BuiltinSort::Bytes)],
                Kind::Sort(result),
            )
            .definedness(Definedness::OnEveryArgument);
            match alias {
                Some(alias) => entry.alias(alias),
                None => entry,
            }
        };
        vec![
            digest(
                "KRYPTO.keccak256",
                Some("HASH.keccak256"),
                BuiltinSort::String,
            ),
            digest("KRYPTO.sha256", Some("HASH.sha256"), BuiltinSort::String),
            digest("KRYPTO.sha3256", Some("HASH.sha3_256"), BuiltinSort::String),
            digest(
                "KRYPTO.ripemd160",
                Some("HASH.ripemd160"),
                BuiltinSort::String,
            ),
            digest("KRYPTO.keccak256raw", None, BuiltinSort::Bytes),
            digest("KRYPTO.sha256raw", None, BuiltinSort::Bytes),
            digest("KRYPTO.sha512_256raw", None, BuiltinSort::Bytes),
            digest("KRYPTO.ripemd160raw", None, BuiltinSort::Bytes),
        ]
    }

    #[test]
    fn the_entries_are_the_specs() {
        let entries: Vec<Entry> = entries().into_iter().map(|entry| entry.entry).collect();
        assert_eq!(entries, spec_entries());
    }

    #[test]
    fn pinned_hash_hooks_match_standard_empty_vectors() {
        let empty = bytes(&[]);
        let cases = [
            (
                "KRYPTO.keccak256",
                "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470",
            ),
            (
                "KRYPTO.sha256",
                "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            ),
            (
                "KRYPTO.sha3256",
                "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a",
            ),
            (
                "KRYPTO.ripemd160",
                "9c1185a5c5e9fc54612808977ee8f548b2258d31",
            ),
        ];

        for (hook, expected) in cases {
            assert_eq!(
                evaluate(hook, std::slice::from_ref(&empty)),
                Ok(string(expected))
            );
        }
    }

    #[test]
    fn hash_hooks_match_standard_nonempty_vectors() {
        let abc = bytes(b"abc");
        let cases = [
            (
                "KRYPTO.keccak256",
                "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45",
            ),
            (
                "KRYPTO.sha256",
                "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            ),
            (
                "KRYPTO.sha3256",
                "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532",
            ),
            (
                "KRYPTO.ripemd160",
                "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc",
            ),
        ];

        for (hook, expected) in cases {
            assert_eq!(
                evaluate(hook, std::slice::from_ref(&abc)),
                Ok(string(expected))
            );
        }
    }

    #[test]
    fn keccak256raw_returns_the_raw_digest_bytes() {
        let cases: [(&[u8], [u8; 32]); 2] = [
            (
                b"",
                [
                    0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c, 0x92, 0x7e, 0x7d, 0xb2, 0xdc,
                    0xc7, 0x03, 0xc0, 0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b, 0x7b, 0xfa,
                    0xd8, 0x04, 0x5d, 0x85, 0xa4, 0x70,
                ],
            ),
            (
                b"abc",
                [
                    0x4e, 0x03, 0x65, 0x7a, 0xea, 0x45, 0xa9, 0x4f, 0xc7, 0xd4, 0x7b, 0xa8, 0x26,
                    0xc8, 0xd6, 0x67, 0xc0, 0xd1, 0xe6, 0xe3, 0x3a, 0x64, 0xa0, 0x36, 0xec, 0x44,
                    0xf5, 0x8f, 0xa1, 0x2d, 0x6c, 0x45,
                ],
            ),
        ];

        for (input, expected) in cases {
            assert_eq!(
                evaluate("KRYPTO.keccak256raw", &[bytes(input)]),
                Ok(Outcome::Value(Value::Bytes(expected.to_vec())))
            );
        }
    }

    #[test]
    fn hash_namespace_aliases_agree_with_their_krypto_spelling() {
        let abc = bytes(b"abc");
        for (alias, canonical) in [
            ("HASH.keccak256", "KRYPTO.keccak256"),
            ("HASH.sha256", "KRYPTO.sha256"),
            ("HASH.sha3_256", "KRYPTO.sha3256"),
            ("HASH.ripemd160", "KRYPTO.ripemd160"),
        ] {
            assert_eq!(
                evaluate(alias, std::slice::from_ref(&abc)),
                evaluate(canonical, std::slice::from_ref(&abc)),
                "{alias}"
            );
        }
    }

    /// A symbolic `Bytes` argument reads `Opaque`, and the digest gives no outcome.
    #[test]
    fn symbolic_arguments_stay_not_applicable_for_every_hook() {
        for hook in [
            "KRYPTO.keccak256",
            "HASH.keccak256",
            "KRYPTO.keccak256raw",
            "KRYPTO.sha256",
            "KRYPTO.sha256raw",
            "HASH.sha256",
            "KRYPTO.sha3256",
            "HASH.sha3_256",
            "KRYPTO.sha512_256raw",
            "KRYPTO.ripemd160",
            "KRYPTO.ripemd160raw",
            "HASH.ripemd160",
        ] {
            assert_eq!(
                evaluate(hook, &[Reading::Opaque]),
                Ok(Outcome::NotApplicable),
                "{hook}"
            );
        }
    }

    /// A `String` literal and a non-domain `Bytes` term both read `Opaque` at a `Bytes`
    /// parameter; a value of another sort, which the host never gives there, is no input either.
    #[test]
    fn wrong_sort_and_non_domain_values_are_not_applicable() {
        for reading in [Reading::Opaque, Reading::Value(Value::String("abc".into()))] {
            assert_eq!(
                evaluate("KRYPTO.keccak256", &[reading]),
                Ok(Outcome::NotApplicable)
            );
        }
    }

    #[test]
    fn raw_hash_hooks_return_bytes() {
        let empty = bytes(&[]);
        let cases = [
            (
                "KRYPTO.sha256raw",
                &[
                    0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99,
                    0x6f, 0xb9, 0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95,
                    0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55,
                ][..],
            ),
            (
                "KRYPTO.ripemd160raw",
                &[
                    0x9c, 0x11, 0x85, 0xa5, 0xc5, 0xe9, 0xfc, 0x54, 0x61, 0x28, 0x08, 0x97, 0x7e,
                    0xe8, 0xf5, 0x48, 0xb2, 0x25, 0x8d, 0x31,
                ][..],
            ),
            (
                "KRYPTO.sha512_256raw",
                &[
                    0xc6, 0x72, 0xb8, 0xd1, 0xef, 0x56, 0xed, 0x28, 0xab, 0x87, 0xc3, 0x62, 0x2c,
                    0x51, 0x14, 0x06, 0x9b, 0xdd, 0x3a, 0xd7, 0xb8, 0xf9, 0x73, 0x74, 0x98, 0xd0,
                    0xc0, 0x1e, 0xce, 0xf0, 0x96, 0x7a,
                ][..],
            ),
        ];

        for (hook, expected) in cases {
            assert_eq!(
                evaluate(hook, std::slice::from_ref(&empty)),
                Ok(Outcome::Value(Value::Bytes(expected.to_vec()))),
                "{hook}"
            );
        }
    }

    #[test]
    fn digests_are_interruptible() {
        assert_eq!(
            evaluate_with("KRYPTO.keccak256", &[bytes(b"abc")], &mut Cancelled),
            Err(Stopped::raised())
        );
    }

    /// A digest polls once before each 64 KiB chunk of its input: never on an empty input or on
    /// an argument it cannot read, once up to 64 KiB, twice just past it.
    #[test]
    fn digests_poll_once_per_64_kib_chunk() {
        let chunk = 64 * 1024;
        for hook in ["KRYPTO.keccak256", "HASH.ripemd160", "KRYPTO.sha512_256raw"] {
            for (reading, polls) in [
                (bytes(&[]), 0),
                (Reading::Opaque, 0),
                (bytes(&[7]), 1),
                (bytes(&vec![7; chunk]), 1),
                (bytes(&vec![7; chunk + 1]), 2),
                (bytes(&vec![7; 3 * chunk]), 3),
            ] {
                let mut poll = CountingPoll::default();
                evaluate_with(hook, &[reading], &mut poll).expect("never stops");
                assert_eq!(poll.polls, polls, "{hook}");
            }
        }
    }

    /// Every hex output is two lowercase hexadecimal digits per digest byte, most significant
    /// digit first: the hex form of a digest is the lowercase hex of its raw form, and the hex
    /// forms without a raw evaluator (`sha3256` and the `HASH` aliases) are lowercase too.
    #[test]
    fn hex_digests_are_two_lowercase_hex_digits_per_byte() {
        let all_bytes: Vec<u8> = (0..=255).collect();
        let inputs: [&[u8]; 4] = [b"", b"abc", &[0xff; 200], &all_bytes];
        let read_hex = |hook: &str, input: &[u8]| -> String {
            match evaluate(hook, &[bytes(input)]) {
                Ok(Outcome::Value(Value::String(value))) => value,
                other => panic!("{hook}: {other:?}"),
            }
        };
        let is_lowercase_hex = |text: &str| {
            text.bytes()
                .all(|digit| matches!(digit, b'0'..=b'9' | b'a'..=b'f'))
        };

        for (hex_hook, raw_hook) in [
            ("KRYPTO.keccak256", "KRYPTO.keccak256raw"),
            ("KRYPTO.sha256", "KRYPTO.sha256raw"),
            ("KRYPTO.ripemd160", "KRYPTO.ripemd160raw"),
        ] {
            for input in inputs {
                let raw = match evaluate(raw_hook, &[bytes(input)]) {
                    Ok(Outcome::Value(Value::Bytes(value))) => value,
                    other => panic!("{raw_hook}: {other:?}"),
                };
                let hex = read_hex(hex_hook, input);
                assert_eq!(hex.len(), 2 * raw.len(), "{hex_hook}");
                assert!(is_lowercase_hex(&hex), "{hex_hook}: {hex}");
                let expected: String = raw.iter().map(|byte| format!("{byte:02x}")).collect();
                assert_eq!(hex, expected, "{hex_hook} is the hex of {raw_hook}");
            }
        }

        for (hook, digest_length) in [
            ("KRYPTO.sha3256", 32),
            ("HASH.keccak256", 32),
            ("HASH.sha256", 32),
            ("HASH.sha3_256", 32),
            ("HASH.ripemd160", 20),
        ] {
            for input in inputs {
                let hex = read_hex(hook, input);
                assert_eq!(hex.len(), 2 * digest_length, "{hook}");
                assert!(is_lowercase_hex(&hex), "{hook}: {hex}");
            }
        }
    }

    /// The hash hooks take a `Bytes` argument: a `String` literal reads `Opaque` there, so the
    /// evaluator has no input to hash and the application is not evaluated.
    #[test]
    fn a_hash_hook_on_a_string_argument_is_not_evaluated() {
        for hook in [
            "HASH.keccak256",
            "HASH.sha256",
            "HASH.sha3_256",
            "HASH.ripemd160",
        ] {
            assert_eq!(
                evaluate(hook, &[Reading::Opaque]),
                Ok(Outcome::NotApplicable),
                "{hook}"
            );
        }
    }
}
