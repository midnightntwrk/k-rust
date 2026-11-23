use k_rust_hooks::num_bigint::BigInt;
use k_rust_hooks::{
    Alternative, BuiltinSort, ChosenClass, ConstructorRequirement, Definedness, Entry, EntryIndex,
    Kind, ListReading, Manifest, Outcome, Reading, RequirementIndex, Undefinedness, Value,
};

use crate::{
    ABI_VERSION, DecodeDefect, DecodeError, EncodeError, Item, MANIFEST_MAGIC, MAX_DEPTH, Request,
    Span, decode_alternative, decode_entry, decode_kind, decode_manifest, decode_outcome,
    decode_reading, decode_request, decode_value, encode_alternative, encode_entry, encode_kind,
    encode_manifest, encode_outcome, encode_reading, encode_request, encode_value,
};

use BuiltinSort::{Bool, Bytes, Int, String as Str};

// ---------------------------------------------------------------------------------------------
// The corpus: what KRYPTO's entries read and build (k-rust-hooks' `krypto_mapping` table)
// ---------------------------------------------------------------------------------------------

fn int(value: i128) -> Value {
    Value::Int(BigInt::from(value))
}

fn big(decimal: &str) -> BigInt {
    decimal.parse().expect("a decimal integer")
}

fn sort(sort: BuiltinSort) -> Kind {
    Kind::Sort(sort)
}

fn c(index: usize) -> Kind {
    Kind::Constructor(RequirementIndex(index))
}

fn g1() -> ConstructorRequirement {
    ConstructorRequirement::new("G1Point", [Int, Int])
}

fn g2() -> ConstructorRequirement {
    ConstructorRequirement::new("G2Point", [Int, Int, Int, Int])
}

fn undescribed(alternatives: Vec<Alternative>) -> Outcome {
    Outcome::Undefined(Undefinedness::Undescribed { alternatives })
}

/// The BN128 base field modulus.
fn field_modulus() -> BigInt {
    big("21888242871839275222246405745257275088696311161910543131049434066645106171627")
}

/// A G1 value at requirement `requirement`.
fn g1_value(requirement: usize, x: BigInt, y: BigInt) -> Value {
    Value::Constructed {
        requirement: RequirementIndex(requirement),
        fields: vec![Value::Int(x), Value::Int(y)],
    }
}

/// The G2 generator, at requirement `requirement`.
fn g2_generator(requirement: usize) -> Value {
    Value::Constructed {
        requirement: RequirementIndex(requirement),
        fields: [
            "10857046999023057135944570762232829481370756359578518086990519993285655852781",
            "11559732032986387107991004021392285783925812861821192530917403151452391805634",
            "8495653923123431417604973247489272438418190587263600148770280649306958101930",
            "4082367875863433681332203403145435568316851327593401208105741076214120093531",
        ]
        .into_iter()
        .map(|field| Value::Int(big(field)))
        .collect(),
    }
}

/// The values KRYPTO's entries read (arguments) and build (results and alternatives), and the
/// edge cases of each encoding.
fn values() -> Vec<Value> {
    let p = field_modulus();
    let two_256: BigInt = BigInt::from(1_u8) << 256_u32;
    vec![
        // Int: zero, signs, byte boundaries, the recovery ids, field-sized and wider integers.
        int(0),
        int(1),
        int(-1),
        int(27),
        int(28),
        int(127),
        int(128),
        int(-128),
        int(-129),
        int(255),
        int(256),
        int(-256),
        int(i128::from(i64::MIN)),
        int(i128::MAX),
        int(i128::MIN),
        Value::Int(p.clone()),
        Value::Int(-p.clone()),
        Value::Int(p.clone() - 1),
        Value::Int(two_256.clone()),
        Value::Int(-two_256.clone()),
        Value::Int(two_256.clone() - 1),
        Value::Int((BigInt::from(1_u8) << 1000_u32) + 1),
        Value::Int(-(BigInt::from(1_u8) << 1000_u32)),
        // Bool: validity and pairing results.
        Value::Bool(false),
        Value::Bool(true),
        // Bytes: empty (a failed recovery), one byte (its alternative), a hash, a key, a digest
        // input of several 64 KiB chunks.
        Value::Bytes(Vec::new()),
        Value::Bytes(vec![0]),
        Value::Bytes(vec![0xab; 32]),
        Value::Bytes((0..=255).collect()),
        Value::Bytes((0..64).collect()),
        Value::Bytes((0..200_000_u32).map(|byte| (byte % 251) as u8).collect()),
        // String: hex digests, a public key, the failure value and its alternative, non-ASCII.
        Value::String(String::new()),
        Value::String("00".into()),
        Value::String("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470".into()),
        Value::String("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798".repeat(2)),
        Value::String("ünï €ode 🦀".into()),
        // Constructed: G1 and G2 points, the point at infinity, a non-point's coordinates.
        g1_value(0, BigInt::from(1), BigInt::from(2)),
        g1_value(0, BigInt::from(0), BigInt::from(0)),
        g1_value(0, p.clone(), -BigInt::from(1)),
        g2_generator(1),
        Value::Constructed {
            requirement: RequirementIndex(7),
            fields: Vec::new(),
        },
        // List: empty, of points, nested (the interface admits any nesting).
        Value::List(Vec::new()),
        Value::List(vec![
            g1_value(0, BigInt::from(1), BigInt::from(2)),
            g1_value(0, BigInt::from(0), BigInt::from(0)),
        ]),
        Value::List(vec![
            Value::List(vec![int(1), Value::Bool(true)]),
            Value::List(vec![]),
        ]),
    ]
}

fn readings() -> Vec<Reading> {
    let point = g1_value(0, BigInt::from(1), BigInt::from(2));
    let mut readings: Vec<Reading> = values().into_iter().map(Reading::Value).collect();
    readings.extend([
        Reading::Mismatch,
        Reading::Opaque,
        // A complete list of points: a pairing's ground argument.
        Reading::List(ListReading {
            elements: vec![
                Reading::Value(point.clone()),
                Reading::Value(g2_generator(1)),
            ],
            complete: true,
        }),
        // Empty lists, complete and not.
        Reading::List(ListReading {
            elements: Vec::new(),
            complete: true,
        }),
        Reading::List(ListReading {
            elements: Vec::new(),
            complete: false,
        }),
        // An incomplete list with a mismatching and an opaque element.
        Reading::List(ListReading {
            elements: vec![
                Reading::Value(point.clone()),
                Reading::Mismatch,
                Reading::Opaque,
            ],
            complete: false,
        }),
        // A complete list with a nested mismatch.
        Reading::List(ListReading {
            elements: vec![Reading::Mismatch],
            complete: true,
        }),
        // A list of lists (an element kind `List(..)`), with a mismatch two levels down.
        Reading::List(ListReading {
            elements: vec![Reading::List(ListReading {
                elements: vec![Reading::Mismatch, Reading::Value(point)],
                complete: true,
            })],
            complete: false,
        }),
    ]);
    readings
}

fn outcomes() -> Vec<Outcome> {
    let mut outcomes: Vec<Outcome> = values().into_iter().map(Outcome::Value).collect();
    outcomes.extend([
        Outcome::Undefined(Undefinedness::Stated),
        undescribed(Vec::new()),
        // A sum or a product on a non-point.
        undescribed(vec![Alternative::Argument(0)]),
        // A pairing on a non-point element.
        undescribed(vec![Alternative::Value(Value::Bool(false))]),
        undescribed(vec![
            Alternative::Argument(3),
            Alternative::Value(int(-5)),
            Alternative::Argument(0),
        ]),
        // ecdsaPubKey and ecdsaRecover outside their domain.
        Outcome::Chosen {
            value: Value::String(String::new()),
            class: ChosenClass::OutsideDomain,
            alternatives: vec![Alternative::Value(Value::String("00".into()))],
        },
        Outcome::Chosen {
            value: Value::Bytes(Vec::new()),
            class: ChosenClass::OutsideDomain,
            alternatives: vec![Alternative::Value(Value::Bytes(vec![0]))],
        },
        Outcome::Chosen {
            value: g1_value(0, BigInt::from(1), BigInt::from(2)),
            class: ChosenClass::OutsideDomain,
            alternatives: vec![Alternative::Argument(1)],
        },
        Outcome::Chosen {
            value: Value::Bool(true),
            class: ChosenClass::OutsideDomain,
            alternatives: Vec::new(),
        },
        Outcome::NotApplicable,
        Outcome::Failed(String::new()),
        Outcome::Failed("k-rust-hooks-krypto: wasm trap: unreachable ✗".into()),
    ]);
    outcomes
}

fn alternatives() -> Vec<Alternative> {
    let mut alternatives: Vec<Alternative> = values().into_iter().map(Alternative::Value).collect();
    alternatives.extend([
        Alternative::Argument(0),
        Alternative::Argument(3),
        Alternative::Argument(u32::MAX as usize),
    ]);
    alternatives
}

fn kinds() -> Vec<Kind> {
    vec![
        sort(Int),
        sort(Bool),
        sort(Bytes),
        sort(Str),
        c(0),
        c(1),
        Kind::List(Box::new(c(0))),
        Kind::List(Box::new(Kind::List(Box::new(sort(Bytes))))),
    ]
}

/// KRYPTO's manifest: the fifteen entries of `krypto_mapping`'s table, in its order.
fn krypto_manifest() -> Manifest {
    let digest = |name: &str, alias: Option<&str>, result: BuiltinSort| {
        let entry = Entry::new(name, vec![sort(Bytes)], sort(result))
            .definedness(Definedness::OnEveryArgument);
        match alias {
            Some(alias) => entry.alias(alias),
            None => entry,
        }
    };
    let validity = |name: &str, requirement: ConstructorRequirement| {
        Entry::new(name, vec![c(0)], sort(Bool))
            .requirement(requirement)
            .definedness(Definedness::OnEveryArgument)
            .on_mismatch(Outcome::Value(Value::Bool(false)))
    };
    let group = |name: &str, parameters: Vec<Kind>| {
        Entry::new(name, parameters, c(0))
            .requirement(g1())
            .on_mismatch(undescribed(vec![Alternative::Argument(0)]))
            .chosen(ChosenClass::OutsideDomain)
    };
    Manifest {
        provider: "k-rust-hooks-krypto".into(),
        namespaces: vec!["KRYPTO".into(), "HASH".into(), "SECP256K1".into()],
        entries: vec![
            digest("KRYPTO.keccak256", Some("HASH.keccak256"), Str),
            digest("KRYPTO.sha256", Some("HASH.sha256"), Str),
            digest("KRYPTO.sha3256", Some("HASH.sha3_256"), Str),
            digest("KRYPTO.ripemd160", Some("HASH.ripemd160"), Str),
            digest("KRYPTO.keccak256raw", None, Bytes),
            digest("KRYPTO.sha256raw", None, Bytes),
            digest("KRYPTO.sha512_256raw", None, Bytes),
            digest("KRYPTO.ripemd160raw", None, Bytes),
            Entry::new("KRYPTO.ecdsaPubKey", vec![sort(Bytes)], sort(Str))
                .chosen(ChosenClass::OutsideDomain),
            Entry::new(
                "KRYPTO.ecdsaRecover",
                vec![sort(Bytes), sort(Int), sort(Bytes), sort(Bytes)],
                sort(Bytes),
            )
            .alias("SECP256K1.ecdsaRecover")
            .chosen(ChosenClass::OutsideDomain),
            validity("KRYPTO.bn128valid", g1()),
            validity("KRYPTO.bn128g2valid", g2()),
            group("KRYPTO.bn128add", vec![c(0), c(0)]),
            group("KRYPTO.bn128mul", vec![c(0), sort(Int)]),
            Entry::new(
                "KRYPTO.bn128ate",
                vec![Kind::List(Box::new(c(0))), Kind::List(Box::new(c(1)))],
                sort(Bool),
            )
            .requirement(g1())
            .requirement(g2())
            .chosen(ChosenClass::OutsideDomain),
        ],
    }
}

/// A KRS-generated module's manifest: one namespace, a total and a partial entry.
fn project_manifest() -> Manifest {
    Manifest {
        provider: "my-hooks".into(),
        namespaces: vec!["MYHOOKS".into()],
        entries: vec![
            Entry::new("MYHOOKS.double", vec![sort(Int)], sort(Int))
                .definedness(Definedness::OnEveryArgument),
            Entry::new(
                "MYHOOKS.head",
                vec![Kind::List(Box::new(sort(Str)))],
                sort(Str),
            ),
        ],
    }
}

/// Requests KRYPTO's entries receive, by entry index in [`krypto_manifest`].
fn requests() -> Vec<Request> {
    let request = |entry: usize, readings: Vec<Reading>| Request {
        entry: EntryIndex(entry),
        readings,
    };
    let point = |x: i128, y: i128| Reading::Value(g1_value(0, BigInt::from(x), BigInt::from(y)));
    vec![
        request(0, vec![Reading::Value(Value::Bytes(Vec::new()))]),
        request(5, vec![Reading::Opaque]),
        request(
            9,
            vec![
                Reading::Value(Value::Bytes(vec![7; 32])),
                Reading::Value(int(28)),
                Reading::Value(Value::Bytes(vec![1; 32])),
                Reading::Opaque,
            ],
        ),
        request(12, vec![point(1, 2), Reading::Opaque]),
        request(
            13,
            vec![point(1, 2), Reading::Value(Value::Int(-field_modulus()))],
        ),
        request(
            14,
            vec![
                Reading::List(ListReading {
                    elements: vec![point(1, 2), Reading::Mismatch],
                    complete: true,
                }),
                Reading::List(ListReading {
                    elements: vec![Reading::Value(g2_generator(1))],
                    complete: false,
                }),
            ],
        ),
        request(3, Vec::new()),
    ]
}

/// Every encoding of the corpus, with a decoder that decodes it and re-encodes the result.
fn corpus() -> Vec<(String, Vec<u8>, ReEncode)> {
    let mut corpus: Vec<(String, Vec<u8>, ReEncode)> = Vec::new();
    for value in values() {
        corpus.push((
            format!("{value:?}"),
            encode_value(&value).unwrap(),
            |bytes| decode_value(bytes).map(|value| encode_value(&value).unwrap()),
        ));
    }
    for reading in readings() {
        corpus.push((
            format!("{reading:?}"),
            encode_reading(&reading).unwrap(),
            |bytes| decode_reading(bytes).map(|reading| encode_reading(&reading).unwrap()),
        ));
    }
    for outcome in outcomes() {
        corpus.push((
            format!("{outcome:?}"),
            encode_outcome(&outcome).unwrap(),
            |bytes| decode_outcome(bytes).map(|outcome| encode_outcome(&outcome).unwrap()),
        ));
    }
    for kind in kinds() {
        corpus.push((format!("{kind:?}"), encode_kind(&kind).unwrap(), |bytes| {
            decode_kind(bytes).map(|kind| encode_kind(&kind).unwrap())
        }));
    }
    for request in requests() {
        corpus.push((
            format!("{request:?}"),
            encode_request(request.entry, &request.readings).unwrap(),
            |bytes| {
                decode_request(bytes)
                    .map(|request| encode_request(request.entry, &request.readings).unwrap())
            },
        ));
    }
    for manifest in [krypto_manifest(), project_manifest()] {
        corpus.push((
            manifest.provider.clone(),
            encode_manifest(&manifest).unwrap(),
            |bytes| decode_manifest(bytes).map(|manifest| encode_manifest(&manifest).unwrap()),
        ));
    }
    corpus
}

type ReEncode = fn(&[u8]) -> Result<Vec<u8>, DecodeError>;

fn defect<T: std::fmt::Debug>(result: Result<T, DecodeError>) -> DecodeDefect {
    result.expect_err("a refused encoding").defect
}

// ---------------------------------------------------------------------------------------------
// Round trips
// ---------------------------------------------------------------------------------------------

#[test]
fn every_value_round_trips() {
    for value in values() {
        let bytes = encode_value(&value).unwrap();
        assert_eq!(decode_value(&bytes), Ok(value));
    }
}

#[test]
fn every_reading_round_trips() {
    for reading in readings() {
        let bytes = encode_reading(&reading).unwrap();
        assert_eq!(decode_reading(&bytes), Ok(reading));
    }
}

#[test]
fn every_outcome_round_trips() {
    for outcome in outcomes() {
        let bytes = encode_outcome(&outcome).unwrap();
        assert_eq!(decode_outcome(&bytes), Ok(outcome));
    }
}

#[test]
fn every_alternative_and_kind_round_trips() {
    for alternative in alternatives() {
        let bytes = encode_alternative(&alternative).unwrap();
        assert_eq!(decode_alternative(&bytes), Ok(alternative));
    }
    for kind in kinds() {
        let bytes = encode_kind(&kind).unwrap();
        assert_eq!(decode_kind(&bytes), Ok(kind));
    }
}

#[test]
fn krypto_manifest_round_trips_with_its_three_namespaces() {
    let manifest = krypto_manifest();
    manifest.validate().expect("KRYPTO's manifest is valid");
    let bytes = encode_manifest(&manifest).unwrap();
    let decoded = decode_manifest(&bytes).unwrap();
    assert_eq!(decoded.namespaces, ["KRYPTO", "HASH", "SECP256K1"]);
    assert_eq!(decoded.entries.len(), 15);
    assert_eq!(decoded, manifest);
    for entry in &manifest.entries {
        let bytes = encode_entry(entry).unwrap();
        assert_eq!(decode_entry(&bytes).as_ref(), Ok(entry));
    }
}

#[test]
fn a_single_namespace_manifest_round_trips() {
    let manifest = project_manifest();
    manifest.validate().expect("the project manifest is valid");
    let bytes = encode_manifest(&manifest).unwrap();
    assert_eq!(decode_manifest(&bytes), Ok(manifest));
}

#[test]
fn every_request_round_trips() {
    let manifest = krypto_manifest();
    for request in requests() {
        if let Some(entry) = manifest.entries.get(request.entry.0)
            && request.readings.len() == entry.arity()
        {
            for (reading, kind) in request.readings.iter().zip(&entry.parameters) {
                assert!(
                    reading.conforms(kind, &entry.requirements),
                    "{reading:?} at {kind:?}"
                );
            }
        }
        let bytes = encode_request(request.entry, &request.readings).unwrap();
        assert_eq!(decode_request(&bytes), Ok(request));
    }
}

/// The encoding of an `Int` against an independent computation from `i128`'s two's complement.
#[test]
fn ints_are_their_shortest_twos_complement() {
    let mut samples: Vec<i128> = (-70_000..70_000).step_by(7).collect();
    for shift in 0..127 {
        let power = 1_i128 << shift;
        samples.extend([power - 1, power, power + 1, -power - 1, -power, -power + 1]);
    }
    samples.extend([i128::MIN, i128::MAX, 0, 1, -1]);
    for sample in samples {
        let mut expected: Vec<u8> = sample.to_be_bytes().to_vec();
        while expected.len() > 1
            && ((expected[0] == 0 && expected[1] & 0x80 == 0)
                || (expected[0] == 0xff && expected[1] & 0x80 != 0))
        {
            expected.remove(0);
        }
        if sample == 0 {
            expected.clear();
        }
        let length = u32::try_from(expected.len()).unwrap().to_le_bytes();
        let mut encoding = vec![0x00];
        encoding.extend_from_slice(&length);
        encoding.extend_from_slice(&expected);
        assert_eq!(encode_value(&int(sample)).unwrap(), encoding, "{sample}");
        assert_eq!(decode_value(&encoding), Ok(int(sample)), "{sample}");
    }
}

// ---------------------------------------------------------------------------------------------
// The encodings `docs/hook-module-abi.md` gives as examples
// ---------------------------------------------------------------------------------------------

#[test]
fn the_documented_examples_hold() {
    let value = |value: Value| encode_value(&value).unwrap();
    assert_eq!(value(int(0)), [0x00, 0, 0, 0, 0]);
    assert_eq!(value(int(-1)), [0x00, 1, 0, 0, 0, 0xff]);
    assert_eq!(value(int(128)), [0x00, 2, 0, 0, 0, 0x00, 0x80]);
    assert_eq!(value(int(-129)), [0x00, 2, 0, 0, 0, 0xff, 0x7f]);
    assert_eq!(value(Value::Bool(true)), [0x01, 0x01]);
    assert_eq!(value(Value::Bytes(Vec::new())), [0x02, 0, 0, 0, 0]);
    assert_eq!(
        value(Value::String("ab".into())),
        [0x03, 2, 0, 0, 0, b'a', b'b']
    );
    assert_eq!(
        value(g1_value(0, BigInt::from(1), BigInt::from(2))),
        [
            0x04, 0, 0, 0, 0, 2, 0, 0, 0, //
            0x00, 1, 0, 0, 0, 0x01, //
            0x00, 1, 0, 0, 0, 0x02,
        ]
    );
    assert_eq!(value(Value::List(Vec::new())), [0x05, 0, 0, 0, 0]);

    let reading = |reading: Reading| encode_reading(&reading).unwrap();
    assert_eq!(reading(Reading::Mismatch), [0x01]);
    assert_eq!(reading(Reading::Opaque), [0x02]);
    assert_eq!(
        reading(Reading::Value(Value::Bool(false))),
        [0x00, 0x01, 0x00]
    );
    assert_eq!(
        reading(Reading::List(ListReading {
            elements: vec![Reading::Opaque],
            complete: false,
        })),
        [0x03, 0x00, 1, 0, 0, 0, 0x02]
    );

    let outcome = |outcome: Outcome| encode_outcome(&outcome).unwrap();
    assert_eq!(outcome(Outcome::Undefined(Undefinedness::Stated)), [0x01]);
    assert_eq!(
        outcome(undescribed(vec![Alternative::Argument(0)])),
        [0x02, 1, 0, 0, 0, 0x01, 0, 0, 0, 0]
    );
    assert_eq!(
        outcome(Outcome::Chosen {
            value: Value::String(String::new()),
            class: ChosenClass::OutsideDomain,
            alternatives: vec![Alternative::Value(Value::String("00".into()))],
        }),
        [
            0x03, 0x03, 0, 0, 0, 0, 0x00, 1, 0, 0, 0, //
            0x00, 0x03, 2, 0, 0, 0, b'0', b'0',
        ]
    );
    assert_eq!(outcome(Outcome::NotApplicable), [0x04]);
    assert_eq!(
        outcome(Outcome::Failed("x".into())),
        [0x05, 1, 0, 0, 0, b'x']
    );

    assert_eq!(
        encode_request(EntryIndex(2), &[Reading::Opaque]).unwrap(),
        [2, 0, 0, 0, 1, 0, 0, 0, 0x02]
    );

    let manifest = encode_manifest(&Manifest {
        provider: "p".into(),
        namespaces: vec!["NS".into()],
        entries: vec![Entry::new("NS.f", vec![sort(Int)], sort(Bool))],
    })
    .unwrap();
    assert_eq!(
        manifest,
        [
            0x00, b'k', b'h', b'm', 1, 0, 0, 0, // header
            1, 0, 0, 0, b'p', // provider
            1, 0, 0, 0, 2, 0, 0, 0, b'N', b'S', // namespaces
            1, 0, 0, 0, // one entry
            4, 0, 0, 0, b'N', b'S', b'.', b'f', // name
            0, 0, 0, 0, // aliases
            0, 0, 0, 0, // requirements
            1, 0, 0, 0, 0x00, 0x00, // parameters: Sort(Int)
            0x00, 0x01, // result: Sort(Bool)
            0x01, // Partial
            0x00, // no mismatch outcome
            0, 0, 0, 0, // no chosen classes
        ]
    );
    assert_eq!(&manifest[..4], &MANIFEST_MAGIC);
    assert_eq!(ABI_VERSION, 1);
}

#[test]
fn a_span_packs_ptr_low_and_len_high() {
    let span = Span {
        ptr: 0x1234_5678,
        len: 0x9abc_def0,
    };
    assert_eq!(span.to_bits(), 0x9abc_def0_1234_5678);
    assert_eq!(Span::from_bits(span.to_bits()), span);
    assert_eq!(
        Span::from_bits(u64::MAX),
        Span {
            ptr: u32::MAX,
            len: u32::MAX
        }
    );
}

// ---------------------------------------------------------------------------------------------
// Canonicity and refusals
// ---------------------------------------------------------------------------------------------

#[test]
fn a_redundant_int_byte_is_refused() {
    for bytes in [
        &[0x00, 1, 0, 0, 0, 0x00][..],         // zero as one byte
        &[0x00, 2, 0, 0, 0, 0x00, 0x7f],       // 127 with a sign byte
        &[0x00, 2, 0, 0, 0, 0xff, 0x80],       // -128 with a sign byte
        &[0x00, 3, 0, 0, 0, 0x00, 0x00, 0x80], // 128 with two
        &[0x00, 2, 0, 0, 0, 0xff, 0xff],       // -1 in two bytes
    ] {
        assert_eq!(
            defect(decode_value(bytes)),
            DecodeDefect::NonCanonicalInt,
            "{bytes:x?}"
        );
    }
    // The shortest forms of the same boundaries are accepted.
    assert_eq!(decode_value(&[0x00, 1, 0, 0, 0, 0x7f]), Ok(int(127)));
    assert_eq!(decode_value(&[0x00, 1, 0, 0, 0, 0x80]), Ok(int(-128)));
    assert_eq!(decode_value(&[0x00, 2, 0, 0, 0, 0x00, 0x80]), Ok(int(128)));
}

#[test]
fn flags_other_than_zero_and_one_are_refused() {
    assert_eq!(
        defect(decode_value(&[0x01, 0x02])),
        DecodeDefect::UnknownTag {
            item: Item::Flag,
            tag: 2
        }
    );
    assert_eq!(
        defect(decode_reading(&[0x03, 0xff, 0, 0, 0, 0])),
        DecodeDefect::UnknownTag {
            item: Item::Flag,
            tag: 0xff
        }
    );
}

#[test]
fn unknown_tags_are_refused_with_their_item() {
    let cases: [(&[u8], Item, u8); 6] = [
        (&[0x06], Item::Value, 0x06),
        (&[0x04], Item::Reading, 0x04),
        (&[0x06], Item::Outcome, 0x06),
        (&[0x02], Item::Alternative, 0x02),
        (&[0x03], Item::Kind, 0x03),
        (&[0x00, 0x04], Item::BuiltinSort, 0x04),
    ];
    for (index, (bytes, item, tag)) in cases.into_iter().enumerate() {
        let result = match index {
            0 => decode_value(bytes).map(drop),
            1 => decode_reading(bytes).map(drop),
            2 => decode_outcome(bytes).map(drop),
            3 => decode_alternative(bytes).map(drop),
            _ => decode_kind(bytes).map(drop),
        };
        assert_eq!(defect(result), DecodeDefect::UnknownTag { item, tag });
    }
    // A chosen class this version does not know.
    assert_eq!(
        defect(decode_outcome(&[0x03, 0x01, 0x00, 0x07, 0, 0, 0, 0])),
        DecodeDefect::UnknownTag {
            item: Item::ChosenClass,
            tag: 0x07
        }
    );
}

#[test]
fn malformed_utf8_and_trailing_bytes_are_refused() {
    assert_eq!(
        defect(decode_value(&[0x03, 2, 0, 0, 0, 0xc3, 0x28])),
        DecodeDefect::InvalidUtf8
    );
    assert_eq!(
        decode_outcome(&[0x04, 0x00]),
        Err(DecodeError {
            offset: 1,
            defect: DecodeDefect::TrailingBytes
        })
    );
    assert_eq!(defect(decode_value(&[])), DecodeDefect::UnexpectedEnd);
}

#[test]
fn a_manifest_of_another_version_or_without_the_magic_is_refused() {
    let mut bytes = encode_manifest(&project_manifest()).unwrap();
    bytes[4] = 2;
    assert_eq!(
        decode_manifest(&bytes),
        Err(DecodeError {
            offset: 4,
            defect: DecodeDefect::UnsupportedVersion(2)
        })
    );
    // The version is read before the body: a version-2 header on garbage is still a version
    // refusal.
    assert_eq!(
        defect(decode_manifest(&[0x00, b'k', b'h', b'm', 2, 0, 0, 0, 0xff])),
        DecodeDefect::UnsupportedVersion(2)
    );
    assert_eq!(
        defect(decode_manifest(b"\0asm\x01\0\0\0")),
        DecodeDefect::BadMagic
    );
    assert_eq!(defect(decode_manifest(b"\0kh")), DecodeDefect::BadMagic);
}

#[test]
fn a_length_or_count_beyond_the_input_is_refused_before_allocation() {
    // u32::MAX bytes, elements, fields, readings, entries announced in a few bytes.
    let cases: [&[u8]; 4] = [
        &[0x02, 0xff, 0xff, 0xff, 0xff],
        &[0x05, 0xff, 0xff, 0xff, 0xff, 0x01, 0x01],
        &[0x04, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff],
        &[0x03, 0x01, 0xff, 0xff, 0xff, 0xff, 0x01],
    ];
    assert_eq!(defect(decode_value(cases[0])), DecodeDefect::UnexpectedEnd);
    assert_eq!(defect(decode_value(cases[1])), DecodeDefect::UnexpectedEnd);
    assert_eq!(defect(decode_value(cases[2])), DecodeDefect::UnexpectedEnd);
    assert_eq!(
        defect(decode_reading(cases[3])),
        DecodeDefect::UnexpectedEnd
    );
    assert_eq!(
        defect(decode_request(&[0, 0, 0, 0, 0xff, 0xff, 0xff, 0x7f])),
        DecodeDefect::UnexpectedEnd
    );
}

/// Every proper prefix of every encoding in the corpus is refused.
#[test]
fn every_truncation_is_refused() {
    for (name, bytes, decode) in corpus() {
        let step = if bytes.len() > 4096 { 997 } else { 1 };
        for len in (0..bytes.len()).step_by(step) {
            assert!(decode(&bytes[..len]).is_err(), "{name}: prefix {len}");
        }
    }
}

/// Every single-byte change of an encoding in the corpus is refused or is itself the one
/// encoding of what it decodes to: there is no second spelling of any value.
#[test]
fn every_single_byte_change_is_refused_or_canonical() {
    for (name, bytes, decode) in corpus() {
        if bytes.len() > 4096 {
            continue;
        }
        for position in 0..bytes.len() {
            let original = bytes[position];
            for replacement in [
                0x00,
                0x01,
                0x02,
                0x03,
                0x05,
                0x7f,
                0x80,
                0xff,
                original ^ 0x01,
                original ^ 0x80,
                original.wrapping_add(1),
                original.wrapping_sub(1),
            ] {
                if replacement == original {
                    continue;
                }
                let mut changed = bytes.clone();
                changed[position] = replacement;
                if let Ok(again) = decode(&changed) {
                    assert_eq!(again, changed, "{name}: byte {position} = {replacement:#x}");
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Depth
// ---------------------------------------------------------------------------------------------

fn nested_list(depth: usize) -> Value {
    let mut value = int(1);
    for _ in 1..depth {
        value = Value::List(vec![value]);
    }
    value
}

fn nested_list_kind(depth: usize) -> Kind {
    let mut kind = sort(Int);
    for _ in 1..depth {
        kind = Kind::List(Box::new(kind));
    }
    kind
}

#[test]
fn nesting_up_to_the_limit_round_trips_and_beyond_it_is_refused() {
    let deepest = nested_list(MAX_DEPTH);
    let bytes = encode_value(&deepest).unwrap();
    assert_eq!(decode_value(&bytes), Ok(deepest.clone()));
    assert_eq!(
        encode_value(&nested_list(MAX_DEPTH + 1)),
        Err(EncodeError::TooDeep)
    );
    assert_eq!(
        encode_outcome(&Outcome::Value(nested_list(MAX_DEPTH + 1))),
        Err(EncodeError::TooDeep)
    );

    let kind = nested_list_kind(MAX_DEPTH);
    assert_eq!(decode_kind(&encode_kind(&kind).unwrap()), Ok(kind));
    assert_eq!(
        encode_kind(&nested_list_kind(MAX_DEPTH + 1)),
        Err(EncodeError::TooDeep)
    );

    // One level deeper, written by hand.
    let mut deeper = Vec::new();
    for _ in 0..MAX_DEPTH {
        deeper.extend_from_slice(&[0x05, 1, 0, 0, 0]);
    }
    deeper.extend_from_slice(&[0x01, 0x01]);
    assert_eq!(defect(decode_value(&deeper)), DecodeDefect::TooDeep);
}

#[test]
fn a_reading_nests_its_value_at_its_own_depth() {
    let mut reading = Reading::Value(nested_list(MAX_DEPTH - 1));
    reading = Reading::List(ListReading {
        elements: vec![reading],
        complete: true,
    });
    let bytes = encode_reading(&reading).unwrap();
    assert_eq!(decode_reading(&bytes), Ok(reading.clone()));
    let too_deep = Reading::List(ListReading {
        elements: vec![reading],
        complete: true,
    });
    assert_eq!(encode_reading(&too_deep), Err(EncodeError::TooDeep));
}

/// Adversarial nesting far past the limit is refused without exhausting the stack.
#[test]
fn deep_adversarial_nesting_is_refused_not_overflowed() {
    let mut bytes = Vec::new();
    for _ in 0..200_000 {
        bytes.extend_from_slice(&[0x05, 1, 0, 0, 0]);
    }
    assert_eq!(defect(decode_value(&bytes)), DecodeDefect::TooDeep);
    let kinds = vec![0x02; 200_000];
    assert_eq!(defect(decode_kind(&kinds)), DecodeDefect::TooDeep);
    let mut readings = Vec::new();
    for _ in 0..200_000 {
        readings.extend_from_slice(&[0x03, 0x01, 1, 0, 0, 0]);
    }
    assert_eq!(defect(decode_reading(&readings)), DecodeDefect::TooDeep);
}

// ---------------------------------------------------------------------------------------------
// Encoding limits
// ---------------------------------------------------------------------------------------------

#[cfg(target_pointer_width = "64")]
#[test]
fn an_index_above_u32_is_an_encode_error() {
    let index = u32::MAX as usize + 1;
    assert_eq!(
        encode_alternative(&Alternative::Argument(index)),
        Err(EncodeError::IndexTooLarge(index))
    );
    assert_eq!(
        encode_value(&Value::Constructed {
            requirement: RequirementIndex(index),
            fields: Vec::new()
        }),
        Err(EncodeError::IndexTooLarge(index))
    );
    assert_eq!(
        encode_request(EntryIndex(index), &[]),
        Err(EncodeError::IndexTooLarge(index))
    );
}
