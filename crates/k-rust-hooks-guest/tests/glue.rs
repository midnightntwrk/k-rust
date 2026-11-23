//! The glue's evaluation path, natively: request bytes in, outcome bytes out, over the toy
//! module's provider (the same code `tests/module/check.sh` builds as a module) and providers
//! that misbehave.

#[path = "../examples/toy_module.rs"]
mod toy;

use k_rust_hooks_guest::k_rust_hooks::num_bigint::BigInt;
use k_rust_hooks_guest::k_rust_hooks::{
    BuiltinSort, Entry, EntryIndex, FnEntry, FnProvider, HookProvider, Kind, ListReading, Manifest,
    Outcome, Reading, RequirementIndex, StopPoll, Stopped, Undefinedness, Value,
};
use k_rust_hooks_guest::k_rust_hooks_abi::{
    ABI_VERSION, MANIFEST_MAGIC, MAX_DEPTH, decode_manifest, decode_outcome, encode_request,
};
use k_rust_hooks_guest::{evaluate_bytes, manifest_bytes, outcome_of};

const ADD: usize = 0;
const MUL: usize = 1;
const DIV: usize = 2;
const REVERSE: usize = 3;
const SWAP: usize = 4;

fn int(value: impl Into<BigInt>) -> Value {
    Value::Int(value.into())
}

fn request(entry: usize, readings: &[Reading]) -> Vec<u8> {
    encode_request(EntryIndex(entry), readings).expect("an encodable request")
}

/// What `evaluate` returns on `readings` of the toy's `entry`, decoded.
fn evaluate(entry: usize, readings: &[Reading]) -> Outcome {
    decode_outcome(&evaluate_bytes(&toy::provider(), &request(entry, readings)))
        .expect("evaluate gives an encoded outcome")
}

/// The message of a `Failed` outcome, or a panic.
fn failure(outcome: Outcome) -> String {
    match outcome {
        Outcome::Failed(message) => message,
        other => panic!("expected Failed, got {other:?}"),
    }
}

#[test]
fn the_manifest_is_the_providers_encoded() {
    let provider = toy::provider();
    let bytes = manifest_bytes(&provider).expect("an encodable manifest");
    assert_eq!(bytes[..4], MANIFEST_MAGIC);
    assert_eq!(bytes[4..8], ABI_VERSION.to_le_bytes());
    let manifest = decode_manifest(&bytes).expect("a decodable manifest");
    assert_eq!(&manifest, provider.manifest());
    manifest.validate().expect("a valid manifest");
    let names: Vec<&str> = manifest.entries.iter().map(|e| e.name.as_str()).collect();
    assert_eq!(
        names,
        ["TOY.add", "TOY.mul", "TOY.div", "TOY.reverse", "TOY.swap"]
    );
    // Built anew on every call, and the same bytes each time.
    assert_eq!(manifest_bytes(&toy::provider()), Ok(bytes));
}

#[test]
fn entries_compute_on_their_readings() {
    let big = BigInt::from(1) << 100u32;
    let value = |v| Reading::Value(v);
    assert_eq!(
        evaluate(ADD, &[value(int(2)), value(int(3))]),
        Outcome::Value(int(5))
    );
    assert_eq!(
        evaluate(MUL, &[value(Value::Int(big.clone())), value(int(-3))]),
        Outcome::Value(Value::Int(&big * -3))
    );
    assert_eq!(
        evaluate(DIV, &[value(Value::Int(big.clone())), value(int(-7))]),
        Outcome::Value(Value::Int(&big / -7))
    );
    assert_eq!(
        evaluate(DIV, &[value(int(1)), value(int(0))]),
        Outcome::Undefined(Undefinedness::Stated)
    );
    assert_eq!(
        evaluate(REVERSE, &[value(Value::Bytes(vec![1, 2, 3]))]),
        Outcome::Value(Value::Bytes(vec![3, 2, 1]))
    );
    let pair = |a, b| Value::Constructed {
        requirement: RequirementIndex(0),
        fields: vec![int(a), int(b)],
    };
    assert_eq!(
        evaluate(SWAP, &[value(pair(1, 2))]),
        Outcome::Value(pair(2, 1))
    );
    assert_eq!(
        evaluate(ADD, &[value(int(2)), Reading::Opaque]),
        Outcome::NotApplicable
    );
    assert_eq!(evaluate(SWAP, &[Reading::Opaque]), Outcome::NotApplicable);
}

#[test]
fn evaluation_reads_nothing_an_earlier_call_left() {
    let provider = toy::provider();
    let first = request(ADD, &[Reading::Value(int(40)), Reading::Value(int(2))]);
    let second = request(REVERSE, &[Reading::Value(Value::Bytes(vec![9; 100]))]);
    let a = evaluate_bytes(&provider, &first);
    let _ = evaluate_bytes(&provider, &second);
    assert_eq!(evaluate_bytes(&provider, &first), a);
    assert_eq!(evaluate_bytes(&toy::provider(), &first), a);
}

#[test]
fn a_request_that_does_not_decode_is_failed() {
    let valid = request(ADD, &[Reading::Opaque, Reading::Opaque]);
    let mut trailing = valid.clone();
    trailing.push(0);
    let mut unknown_tag = valid.clone();
    *unknown_tag.last_mut().expect("a reading") = 0x7f;
    for bytes in [
        vec![],
        valid[..valid.len() - 1].to_vec(),
        trailing,
        unknown_tag,
    ] {
        let message =
            failure(decode_outcome(&evaluate_bytes(&toy::provider(), &bytes)).expect("an outcome"));
        assert!(
            message.starts_with("toy: the request does not decode: at byte "),
            "{message}"
        );
    }
}

#[test]
fn a_request_breaking_the_hosts_preconditions_is_failed() {
    let provider = toy::provider();
    let failed =
        |entry, readings: &[Reading]| failure(outcome_of(&provider, &request(entry, readings)));
    assert_eq!(
        failed(5, &[]),
        "toy: a request of entry 5, where the manifest has 5"
    );
    assert_eq!(
        failed(ADD, &[Reading::Opaque]),
        "toy: TOY.add: 1 readings for 2 parameters"
    );
    assert_eq!(
        failed(SWAP, &[Reading::Mismatch]),
        "toy: TOY.swap: argument 0 is a top-level mismatch, whose outcome the host applies"
    );
    let not_of_kind = "toy: TOY.add: argument 1 is not a reading of its parameter's kind";
    for reading in [
        Reading::Value(Value::Bool(true)),
        Reading::Mismatch,
        Reading::Value(Value::List(vec![])),
        Reading::List(ListReading {
            elements: vec![],
            complete: true,
        }),
    ] {
        // A Mismatch at an Int parameter is caught as a top-level mismatch first.
        let expected = if reading == Reading::Mismatch {
            "toy: TOY.add: argument 1 is a top-level mismatch, whose outcome the host applies"
        } else {
            not_of_kind
        };
        assert_eq!(failed(ADD, &[Reading::Opaque, reading]), expected);
    }
    // A constructed value at another requirement, or with fields of other sorts.
    for value in [
        Value::Constructed {
            requirement: RequirementIndex(1),
            fields: vec![int(1), int(2)],
        },
        Value::Constructed {
            requirement: RequirementIndex(0),
            fields: vec![int(1), Value::Bool(false)],
        },
    ] {
        assert_eq!(
            failed(SWAP, &[Reading::Value(value)]),
            "toy: TOY.swap: argument 0 is not a reading of its parameter's kind"
        );
    }
}

/// A provider with one entry `BAD.f()`, evaluated by `evaluate`.
fn bad(evaluate: fn(&[Reading], &mut dyn StopPoll) -> Result<Outcome, Stopped>) -> FnProvider {
    let entry = Entry::new("BAD.f", vec![], Kind::Sort(BuiltinSort::Int));
    FnProvider::new("bad", ["BAD"], [FnEntry::new(entry, evaluate)]).expect("a valid manifest")
}

#[test]
fn a_provider_that_stops_is_failed() {
    let provider = bad(|_, poll| {
        poll.check()?;
        Err(Stopped::raised())
    });
    assert_eq!(
        failure(decode_outcome(&evaluate_bytes(&provider, &request(0, &[]))).expect("an outcome")),
        "bad: BAD.f: the provider stopped, but nothing in a module raises a stop"
    );
}

#[test]
fn an_outcome_the_abi_cannot_encode_is_failed() {
    let provider = bad(|_, _| {
        let mut value = Value::List(vec![]);
        for _ in 0..MAX_DEPTH {
            value = Value::List(vec![value]);
        }
        Ok(Outcome::Value(value))
    });
    assert_eq!(
        failure(decode_outcome(&evaluate_bytes(&provider, &request(0, &[]))).expect("an outcome")),
        format!("bad: the outcome cannot be encoded: nesting deeper than {MAX_DEPTH} levels")
    );
}

#[test]
fn the_glue_takes_any_provider() {
    // `dyn HookProvider` and a provider that is not an FnProvider.
    struct Fixed(Manifest);
    impl HookProvider for Fixed {
        fn manifest(&self) -> &Manifest {
            &self.0
        }
        fn evaluate(
            &self,
            _entry: EntryIndex,
            _readings: &[Reading],
            _poll: &mut dyn StopPoll,
        ) -> Result<Outcome, Stopped> {
            Ok(Outcome::Value(int(7)))
        }
    }
    let fixed = Fixed(bad(|_, _| Ok(Outcome::NotApplicable)).manifest().clone());
    let provider: &dyn HookProvider = &fixed;
    assert_eq!(
        decode_outcome(&evaluate_bytes(provider, &request(0, &[]))),
        Ok(Outcome::Value(int(7)))
    );
}
