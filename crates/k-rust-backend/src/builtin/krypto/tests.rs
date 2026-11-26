//! The tests of the evaluator `krypto.rs` held before `KRYPTO` moved onto the default hook table
//! (`crate::default_hooks`), now of the default table end to end: each application is served by
//! the host (`crate::hook_table`), which reads its terms and maps the provider's outcome to the
//! backend's result, and each expected result is the one the evaluator gave.

use std::sync::Arc;

use num_bigint::BigInt;
use sha2::{Digest, Sha256};
use sha3::Keccak256;

use crate::builtin::{BuiltinResult, Undefinedness, bytes};
use crate::hook_table::{HookHost, context_free, default_table};
use crate::term::{Sort, Term, TermKind};
use crate::{
    builtin::HookResult,
    stop::{CancellationToken, StopCause, Unwind},
    term::{CollectionSymbols, FunctionType, ListDefinition, Symbol, SymbolType, Variable},
};

/// Evaluates in a definition whose point constructors are `Lblg1Point`/`Lblg2Point`, the
/// Kore names the `symbol(g1Point)`/`symbol(g2Point)` attributes give at blockchain-k-plugin
/// `207ae512`. The other `G1Point`/`G2Point` constructor fixtures below have other signatures.
fn evaluate(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    evaluate_in(&[g1_symbol(), g2_symbol()], hook, arguments)
}

/// Evaluates in a definition that declares `symbols`: the default table with its constructor
/// requirements resolved among them, as a definition loading it resolves them.
fn evaluate_in(
    symbols: &[Arc<Symbol>],
    hook: &str,
    arguments: &[Term],
) -> HookResult<BuiltinResult> {
    served(
        &HookHost::resolve(default_table(), symbols.iter()),
        hook,
        arguments,
    )
}

/// The application of `hook` to `arguments` by `host`'s table, which serves it.
fn served(host: &HookHost, hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    crate::hook_table::evaluate(host, hook, arguments, &mut None)
        .unwrap_or_else(|| panic!("the default table serves {hook}"))
}

/// Evaluates with no definition at hand: the context-free host, every requirement unidentified.
fn evaluate_without_definition(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    served(context_free(), hook, arguments)
}

fn string(value: &str) -> BuiltinResult {
    BuiltinResult::Value(Term::string(value))
}

fn decimal(value: &str) -> BigInt {
    BigInt::parse_bytes(value.as_bytes(), 10).expect("decimal curve fixture")
}

fn hex_coordinate(value: &str) -> BigInt {
    BigInt::parse_bytes(value.as_bytes(), 16).expect("hexadecimal curve fixture")
}

fn g1_symbol() -> Arc<Symbol> {
    Arc::new(Symbol::constructor(
        "Lblg1Point",
        vec![Sort::simple("SortInt"), Sort::simple("SortInt")],
        Sort::simple("SortG1Point"),
    ))
}

fn g1_point(symbol: &Arc<Symbol>, x: BigInt, y: BigInt) -> Term {
    Term::application(
        symbol.clone(),
        Vec::new(),
        vec![super::super::int_term(x), super::super::int_term(y)],
    )
}

fn g2_symbol() -> Arc<Symbol> {
    Arc::new(Symbol::constructor(
        "Lblg2Point",
        vec![Sort::simple("SortInt"); 4],
        Sort::simple("SortG2Point"),
    ))
}

fn g2_point(symbol: &Arc<Symbol>, coordinates: [BigInt; 4]) -> Term {
    Term::application(
        symbol.clone(),
        Vec::new(),
        coordinates
            .into_iter()
            .map(super::super::int_term)
            .collect(),
    )
}

fn g2_generator(symbol: &Arc<Symbol>) -> Term {
    g2_point(
        symbol,
        [
            decimal(
                "10857046999023057135944570762232829481370756359578518086990519993285655852781",
            ),
            decimal(
                "11559732032986387107991004021392285783925812861821192530917403151452391805634",
            ),
            decimal("8495653923123431417604973247489272438418190587263600148770280649306958101930"),
            decimal("4082367875863433681332203403145435568316851327593401208105741076214120093531"),
        ],
    )
}

fn point_list(items: Vec<Term>) -> Term {
    Term::list(
        Arc::new(ListDefinition {
            symbols: CollectionSymbols {
                unit: "Lbl'Stop'List".into(),
                element: "LblListItem".into(),
                concat: "Lbl'Unds'List'Unds'".into(),
            },
            element_sort: Sort::simple("SortKItem"),
            list_sort: "SortList".into(),
            set_kind: crate::term::SetSortKind::Library,
        }),
        items,
        None,
    )
}

#[test]
fn pinned_hash_hooks_match_standard_empty_vectors() {
    let empty = bytes::bytes_term(&[]);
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
    let abc = bytes::bytes_term(b"abc");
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
                0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c, 0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7,
                0x03, 0xc0, 0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b, 0x7b, 0xfa, 0xd8, 0x04,
                0x5d, 0x85, 0xa4, 0x70,
            ],
        ),
        (
            b"abc",
            [
                0x4e, 0x03, 0x65, 0x7a, 0xea, 0x45, 0xa9, 0x4f, 0xc7, 0xd4, 0x7b, 0xa8, 0x26, 0xc8,
                0xd6, 0x67, 0xc0, 0xd1, 0xe6, 0xe3, 0x3a, 0x64, 0xa0, 0x36, 0xec, 0x44, 0xf5, 0x8f,
                0xa1, 0x2d, 0x6c, 0x45,
            ],
        ),
    ];

    for (input, expected) in cases {
        assert_eq!(
            evaluate("KRYPTO.keccak256raw", &[bytes::bytes_term(input)]),
            Ok(BuiltinResult::Value(bytes::bytes_term(&expected)))
        );
    }
}

#[test]
fn hash_namespace_aliases_agree_with_their_krypto_spelling() {
    let abc = bytes::bytes_term(b"abc");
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

#[test]
fn symbolic_arguments_stay_not_applicable_for_every_hook() {
    let symbolic_bytes = || Term::variable(Variable::new("Bytes", Sort::simple("SortBytes")));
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
        "KRYPTO.ecdsaPubKey",
    ] {
        assert_eq!(
            evaluate(hook, &[symbolic_bytes()]),
            Ok(BuiltinResult::NotApplicable)
        );
    }

    let concrete_bytes = bytes::bytes_term(&[1; 32]);
    let concrete_v = super::super::int_term(27.into());
    let symbolic_int = Term::variable(Variable::new("V", Sort::simple("SortInt")));
    for hook in ["KRYPTO.ecdsaRecover", "SECP256K1.ecdsaRecover"] {
        for position in 0..4 {
            let mut arguments = [
                concrete_bytes.clone(),
                concrete_v.clone(),
                concrete_bytes.clone(),
                concrete_bytes.clone(),
            ];
            arguments[position] = if position == 1 {
                symbolic_int.clone()
            } else {
                symbolic_bytes()
            };
            assert_eq!(
                evaluate(hook, &arguments),
                Ok(BuiltinResult::NotApplicable),
                "{hook}, symbolic position {position}"
            );
        }
    }
}

#[test]
fn wrong_sort_and_non_domain_values_are_not_applicable() {
    let sort_bytes = Sort::simple("SortBytes");
    let non_domain = Term::application(
        Arc::new(Symbol::constructor("bytes", vec![], sort_bytes)),
        vec![],
        vec![],
    );
    let cases = [
        Term::raw_domain_value(Sort::simple("SortString"), "abc"),
        non_domain,
    ];

    for argument in cases {
        assert_eq!(
            evaluate("KRYPTO.keccak256", &[argument]),
            Ok(BuiltinResult::NotApplicable)
        );
    }
}

#[test]
fn raw_hash_hooks_return_bytes() {
    let empty = bytes::bytes_term(&[]);
    let cases = [
        (
            "KRYPTO.sha256raw",
            &[
                0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f,
                0xb9, 0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b,
                0x78, 0x52, 0xb8, 0x55,
            ][..],
        ),
        (
            "KRYPTO.ripemd160raw",
            &[
                0x9c, 0x11, 0x85, 0xa5, 0xc5, 0xe9, 0xfc, 0x54, 0x61, 0x28, 0x08, 0x97, 0x7e, 0xe8,
                0xf5, 0x48, 0xb2, 0x25, 0x8d, 0x31,
            ][..],
        ),
        (
            "KRYPTO.sha512_256raw",
            &[
                0xc6, 0x72, 0xb8, 0xd1, 0xef, 0x56, 0xed, 0x28, 0xab, 0x87, 0xc3, 0x62, 0x2c, 0x51,
                0x14, 0x06, 0x9b, 0xdd, 0x3a, 0xd7, 0xb8, 0xf9, 0x73, 0x74, 0x98, 0xd0, 0xc0, 0x1e,
                0xce, 0xf0, 0x96, 0x7a,
            ][..],
        ),
    ];

    for (hook, expected) in cases {
        assert_eq!(
            evaluate(hook, std::slice::from_ref(&empty)),
            Ok(BuiltinResult::Value(bytes::bytes_term(expected))),
            "{hook}"
        );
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
        evaluate("KRYPTO.ecdsaPubKey", &[bytes::bytes_term(&secret)]),
        Ok(string(expected))
    );
    assert_eq!(
        evaluate("KRYPTO.ecdsaPubKey", &[bytes::bytes_term(&[0; 32])]),
        Ok(string(""))
    );
}

#[test]
fn invalid_concrete_secrets_yield_the_empty_public_key() {
    let curve_order = [
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xfe, 0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36,
        0x41, 0x41,
    ];
    for (name, secret) in [
        ("empty", vec![]),
        ("31 bytes", vec![1; 31]),
        ("zero scalar", vec![0; 32]),
        ("33 bytes", vec![1; 33]),
        ("curve order", curve_order.to_vec()),
    ] {
        assert_eq!(
            evaluate("KRYPTO.ecdsaPubKey", &[bytes::bytes_term(&secret)]),
            Ok(string("")),
            "{name}"
        );
    }
}

#[test]
fn digests_are_interruptible() {
    let token = CancellationToken::new();
    token.cancel();

    match token.scope(|| evaluate("KRYPTO.keccak256", &[bytes::bytes_term(b"abc")])) {
        Err(Unwind::Stop(stop)) => assert!(matches!(stop.into_cause(), StopCause::Cancelled)),
        other => panic!("{other:?}"),
    }
}

#[test]
fn recovers_a_public_key_from_a_prehash_signature() {
    use k256::ecdsa::SigningKey;

    let mut secret = [0_u8; 32];
    secret[31] = 1;
    let signing_key = SigningKey::from_slice(&secret).expect("valid secret key");
    let message_hash = Sha256::digest(b"k-rust recovery test");
    let (signature, recovery_id) = signing_key.sign_prehash_recoverable(&message_hash);
    let signature = signature.to_bytes();
    let arguments = [
        bytes::bytes_term(&message_hash),
        super::super::int_term((27 + recovery_id.to_byte()).into()),
        bytes::bytes_term(&signature[..32]),
        bytes::bytes_term(&signature[32..]),
    ];
    let public_key = signing_key.verifying_key().to_sec1_point(false);

    assert_eq!(
        evaluate("KRYPTO.ecdsaRecover", &arguments),
        Ok(BuiltinResult::Value(bytes::bytes_term(
            &public_key.as_bytes()[1..]
        )))
    );
    assert_eq!(
        evaluate("SECP256K1.ecdsaRecover", &arguments),
        Ok(BuiltinResult::Value(bytes::bytes_term(
            &public_key.as_bytes()[1..]
        )))
    );
}

#[test]
fn invalid_concrete_recoveries_return_empty_bytes() {
    let hash = vec![1_u8; 32];
    let scalar = vec![1_u8; 32];
    let curve_order = vec![
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xfe, 0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36,
        0x41, 0x41,
    ];
    let cases = vec![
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
        ("s at curve order", hash, 27.into(), scalar, curve_order),
    ];
    let empty = BuiltinResult::Value(bytes::bytes_term(&[]));

    for (name, hash, v, r, s) in cases {
        let arguments = [
            bytes::bytes_term(&hash),
            super::super::int_term(v),
            bytes::bytes_term(&r),
            bytes::bytes_term(&s),
        ];
        assert_eq!(
            evaluate("KRYPTO.ecdsaRecover", &arguments),
            Ok(empty.clone()),
            "{name}"
        );
    }

    let symbolic = [
        bytes::bytes_term(&[1; 32]),
        Term::variable(crate::term::Variable::new("V", Sort::simple("SortInt"))),
        bytes::bytes_term(&[1; 32]),
        bytes::bytes_term(&[1; 32]),
    ];
    assert_eq!(
        evaluate("KRYPTO.ecdsaRecover", &symbolic),
        Ok(BuiltinResult::NotApplicable)
    );
}

/// `SECP256K1.ecdsaRecover` is k-rust's name for `KRYPTO.ecdsaRecover`: the same function on
/// the documented domain and the same failure value, the empty `Bytes`, outside it.
#[test]
fn secp256k1_alias_agrees_with_its_krypto_spelling() {
    use k256::ecdsa::SigningKey;

    let mut secret = [0_u8; 32];
    secret[31] = 7;
    let signing_key = SigningKey::from_slice(&secret).expect("valid secret key");
    let message_hash = Keccak256::digest(b"k-rust alias test");
    let (signature, recovery_id) = signing_key.sign_prehash_recoverable(&message_hash);
    let signature = signature.to_bytes();
    let recovery = |v: BigInt| {
        [
            bytes::bytes_term(&message_hash),
            super::super::int_term(v),
            bytes::bytes_term(&signature[..32]),
            bytes::bytes_term(&signature[32..]),
        ]
    };
    let public_key = signing_key.verifying_key().to_sec1_point(false);

    let valid = recovery((27 + recovery_id.to_byte()).into());
    assert_eq!(
        evaluate("SECP256K1.ecdsaRecover", &valid),
        Ok(BuiltinResult::Value(bytes::bytes_term(
            &public_key.as_bytes()[1..]
        )))
    );
    assert_eq!(
        evaluate("SECP256K1.ecdsaRecover", &valid),
        evaluate("KRYPTO.ecdsaRecover", &valid)
    );

    let invalid_v = recovery(29.into());
    assert_eq!(
        evaluate("SECP256K1.ecdsaRecover", &invalid_v),
        Ok(BuiltinResult::Value(bytes::bytes_term(&[])))
    );
    assert_eq!(
        evaluate("SECP256K1.ecdsaRecover", &invalid_v),
        evaluate("KRYPTO.ecdsaRecover", &invalid_v)
    );
}

/// Every hex output is two lowercase hexadecimal digits per digest byte, most significant
/// digit first: the hex form of a digest is the lowercase hex of its raw form, and the hex
/// forms without a raw evaluator (`sha3256` and the `HASH` aliases) are lowercase too.
#[test]
fn hex_digests_are_two_lowercase_hex_digits_per_byte() {
    let all_bytes: Vec<u8> = (0..=255).collect();
    let inputs: [&[u8]; 4] = [b"", b"abc", &[0xff; 200], &all_bytes];
    let read_hex = |hook: &str, input: &[u8]| -> String {
        match evaluate(hook, &[bytes::bytes_term(input)]) {
            Ok(BuiltinResult::Value(value)) => super::super::string::read_string(&value)
                .unwrap_or_else(|| panic!("{hook} gives a String"))
                .to_owned(),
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
            let raw = match evaluate(raw_hook, &[bytes::bytes_term(input)]) {
                Ok(BuiltinResult::Value(value)) => {
                    bytes::read_bytes(&value).expect("a raw digest is Bytes")
                }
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

/// The hash hooks take a `Bytes` argument: at a declaration with a `String` argument the
/// evaluator has no input to hash, so the application is not evaluated.
#[test]
fn a_hash_hook_on_a_string_argument_is_not_evaluated() {
    for hook in [
        "HASH.keccak256",
        "HASH.sha256",
        "HASH.sha3_256",
        "HASH.ripemd160",
    ] {
        assert_eq!(
            evaluate(hook, &[Term::string("abc")]),
            Ok(BuiltinResult::NotApplicable),
            "{hook}"
        );
    }
}

#[test]
fn validates_concrete_bn128_g1_points() {
    let symbol = g1_symbol();
    let field_modulus =
        decimal("21888242871839275222246405745257275088696311157297823662689037894645226208583");

    for (name, point, expected) in [
        ("infinity", g1_point(&symbol, 0.into(), 0.into()), true),
        ("generator", g1_point(&symbol, 1.into(), 2.into()), true),
        ("off curve", g1_point(&symbol, 1.into(), 3.into()), false),
        (
            "out of field",
            g1_point(&symbol, field_modulus, 2.into()),
            false,
        ),
    ] {
        assert_eq!(
            evaluate("KRYPTO.bn128valid", &[point]),
            Ok(BuiltinResult::Value(super::super::bool_term(expected))),
            "{name}"
        );
    }

    let symbolic = Term::application(
        symbol,
        Vec::new(),
        vec![
            Term::variable(Variable::new("X", Sort::simple("SortInt"))),
            super::super::int_term(2.into()),
        ],
    );
    assert_eq!(
        evaluate("KRYPTO.bn128valid", &[symbolic]),
        Ok(BuiltinResult::NotApplicable)
    );
}

#[test]
fn validates_concrete_bn128_g2_points_and_subgroup() {
    let symbol = g2_symbol();
    let generator = g2_generator(&symbol);
    let infinity = g2_point(&symbol, std::array::from_fn(|_| 0.into()));
    let off_curve = g2_point(
        &symbol,
        [
            decimal(
                "10857046999023057135944570762232829481370756359578518086990519993285655852781",
            ),
            decimal(
                "11559732032986387107991004021392285783925812861821192530917403151452391805634",
            ),
            decimal("8495653923123431417604973247489272438418190587263600148770280649306958101931"),
            decimal("4082367875863433681332203403145435568316851327593401208105741076214120093531"),
        ],
    );
    let out_of_field = g2_point(
        &symbol,
        [
            decimal(
                "21888242871839275222246405745257275088696311157297823662689037894645226208583",
            ),
            0.into(),
            0.into(),
            0.into(),
        ],
    );
    // ethereum/execution-specs' `one_point_not_in_subgroup` vector is encoded
    // imaginary-first for calldata. The K production is c0-first, so each Fq2
    // pair is reversed here.
    let non_subgroup = g2_point(
        &symbol,
        [
            8.into(),
            0.into(),
            hex_coordinate("2588360d269af2cd3e0803839ea274c2b8f062a6308e8da85fd774c26f1bcb87"),
            hex_coordinate("00d3270b7da683f988d3889abcdad9776ecd45abaca689f1118c3fd33404b439"),
        ],
    );

    for (name, point, expected) in [
        ("generator", generator, true),
        ("infinity", infinity, true),
        ("off curve", off_curve, false),
        ("out of field", out_of_field, false),
        ("outside the order-r subgroup", non_subgroup, false),
    ] {
        assert_eq!(
            evaluate("KRYPTO.bn128g2valid", &[point]),
            Ok(BuiltinResult::Value(super::super::bool_term(expected))),
            "{name}"
        );
    }
}

#[test]
fn orders_g2_coordinates_as_the_k_production_declares() {
    let symbol = g2_symbol();
    let calldata_order = g2_point(
        &symbol,
        [
            decimal(
                "11559732032986387107991004021392285783925812861821192530917403151452391805634",
            ),
            decimal(
                "10857046999023057135944570762232829481370756359578518086990519993285655852781",
            ),
            decimal("4082367875863433681332203403145435568316851327593401208105741076214120093531"),
            decimal("8495653923123431417604973247489272438418190587263600148770280649306958101930"),
        ],
    );

    assert_eq!(
        evaluate("KRYPTO.bn128g2valid", &[g2_generator(&symbol)]),
        Ok(BuiltinResult::Value(super::super::bool_term(true)))
    );
    assert_eq!(
        evaluate("KRYPTO.bn128g2valid", &[calldata_order]),
        Ok(BuiltinResult::Value(super::super::bool_term(false)))
    );
}

#[test]
fn adds_concrete_bn128_g1_points() {
    let symbol = g1_symbol();
    let left = g1_point(
        &symbol,
        hex_coordinate("18b18acfb4c2c30276db5411368e7185b311dd124691610c5d3b74034e093dc9"),
        hex_coordinate("063c909c4720840cb5134cb9f59fa749755796819658d32efc0d288198f37266"),
    );
    let right = g1_point(
        &symbol,
        hex_coordinate("07c2b7f58a84bd6145f00c9c2bc0bb1a187f20ff2c92963a88019e7c6a014eed"),
        hex_coordinate("06614e20c147e940f2d70da3f74c9a17df361706a4485c742bd6788478fa17d7"),
    );
    let expected = g1_point(
        &symbol,
        hex_coordinate("2243525c5efd4b9c3d3c45ac0ca3fe4dd85e830a4ce6b65fa1eeaee202839703"),
        hex_coordinate("301d1d33be6da8e509df21cc35964723180eed7532537db9ae5e7d48f195c915"),
    );

    assert_eq!(
        evaluate("KRYPTO.bn128add", &[left, right]),
        Ok(BuiltinResult::Value(expected))
    );

    let infinity = g1_point(&symbol, 0.into(), 0.into());
    assert_eq!(
        evaluate("KRYPTO.bn128add", &[infinity.clone(), infinity.clone()]),
        Ok(BuiltinResult::Value(infinity))
    );
    assert_eq!(
        evaluate(
            "KRYPTO.bn128add",
            &[
                g1_point(&symbol, 1.into(), 3.into()),
                g1_point(&symbol, 1.into(), 2.into()),
            ],
        ),
        Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
    );

    // Another `G1Point` constructor is not the point notation.
    let alternate_symbol = constructor_symbol("LblalternateG1Point", 3, "SortG1Point");
    assert_eq!(
        evaluate(
            "KRYPTO.bn128add",
            &[
                g1_point(&symbol, 1.into(), 2.into()),
                applied(&alternate_symbol, vec![int(1), int(2), int(0)]),
            ],
        ),
        Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
    );

    let symbolic = Term::variable(Variable::new("P", Sort::simple("SortG1Point")));
    assert_eq!(
        evaluate(
            "KRYPTO.bn128add",
            &[symbolic, g1_point(&symbol, 1.into(), 2.into())],
        ),
        Ok(BuiltinResult::NotApplicable)
    );
}

#[test]
fn multiplies_concrete_bn128_g1_points_with_reduced_scalars() {
    let symbol = g1_symbol();
    let generator = g1_point(&symbol, 1.into(), 2.into());
    let doubled = g1_point(
        &symbol,
        hex_coordinate("030644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd3"),
        hex_coordinate("15ed738c0e0a7c92e7845f96b2ae9c0a68a6a449e3538fc7ff3ebf7a5a18a2c4"),
    );
    let group_order =
        decimal("21888242871839275222246405745257275088548364400416034343698204186575808495617");

    assert_eq!(
        evaluate(
            "KRYPTO.bn128mul",
            &[generator.clone(), super::super::int_term(2.into())],
        ),
        Ok(BuiltinResult::Value(doubled.clone()))
    );
    assert_eq!(
        evaluate(
            "KRYPTO.bn128mul",
            &[generator.clone(), super::super::int_term(0.into())],
        ),
        Ok(BuiltinResult::Value(g1_point(&symbol, 0.into(), 0.into())))
    );
    assert_eq!(
        evaluate(
            "KRYPTO.bn128mul",
            &[
                g1_point(&symbol, 1.into(), 3.into()),
                super::super::int_term(2.into()),
            ],
        ),
        Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
    );
    assert_eq!(
        evaluate(
            "KRYPTO.bn128mul",
            &[generator.clone(), super::super::int_term((-1).into()),],
        ),
        Ok(BuiltinResult::Value(g1_point(
            &symbol,
            1.into(),
            decimal(
                "21888242871839275222246405745257275088696311157297823662689037894645226208581",
            ),
        )))
    );
    assert_eq!(
        evaluate(
            "KRYPTO.bn128mul",
            &[
                generator.clone(),
                super::super::int_term(group_order.clone()),
            ],
        ),
        Ok(BuiltinResult::Value(g1_point(&symbol, 0.into(), 0.into())))
    );
    assert_eq!(
        evaluate(
            "KRYPTO.bn128mul",
            &[generator.clone(), super::super::int_term(&group_order + 2),],
        ),
        Ok(BuiltinResult::Value(doubled))
    );

    let max_scalar = (BigInt::from(1) << 256) - 1;
    let max_reduced = &max_scalar % &group_order;
    assert_eq!(
        evaluate(
            "KRYPTO.bn128mul",
            &[generator.clone(), super::super::int_term(max_scalar),],
        ),
        evaluate(
            "KRYPTO.bn128mul",
            &[generator.clone(), super::super::int_term(max_reduced)],
        )
    );

    let two_to_256 = BigInt::from(1) << 256;
    let two_to_256_reduced = &two_to_256 % &group_order;
    assert_eq!(
        evaluate(
            "KRYPTO.bn128mul",
            &[generator.clone(), super::super::int_term(two_to_256)],
        ),
        evaluate(
            "KRYPTO.bn128mul",
            &[
                generator.clone(),
                super::super::int_term(two_to_256_reduced)
            ],
        )
    );

    let field_modulus =
        decimal("21888242871839275222246405745257275088696311157297823662689037894645226208583");
    let negated_doubled = g1_point(
        &symbol,
        hex_coordinate("030644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd3"),
        &field_modulus
            - hex_coordinate("15ed738c0e0a7c92e7845f96b2ae9c0a68a6a449e3538fc7ff3ebf7a5a18a2c4"),
    );
    assert_eq!(
        evaluate(
            "KRYPTO.bn128mul",
            &[
                generator.clone(),
                super::super::int_term(-(&group_order + BigInt::from(2)))
            ],
        ),
        Ok(BuiltinResult::Value(negated_doubled))
    );

    let large_negative = -(BigInt::from(1) << 300_usize);
    let large_negative_residue = ((&large_negative % &group_order) + &group_order) % &group_order;
    assert!(large_negative_residue.sign() != num_bigint::Sign::Minus);
    assert_eq!(
        evaluate(
            "KRYPTO.bn128mul",
            &[generator.clone(), super::super::int_term(large_negative)],
        ),
        evaluate(
            "KRYPTO.bn128mul",
            &[
                generator.clone(),
                super::super::int_term(large_negative_residue)
            ],
        )
    );

    let symbolic_scalar = Term::variable(Variable::new("S", Sort::simple("SortInt")));
    assert_eq!(
        evaluate("KRYPTO.bn128mul", &[generator, symbolic_scalar]),
        Ok(BuiltinResult::NotApplicable)
    );
}

#[test]
fn evaluates_concrete_bn128_pairing_products() {
    let g1 = g1_symbol();
    let g2 = g2_symbol();
    let generator_g1 = g1_point(&g1, 1.into(), 2.into());
    let generator_g2 = g2_generator(&g2);
    let injected_generator_g1 = Term::injection(
        Sort::simple("SortG1Point"),
        Sort::simple("SortKItem"),
        generator_g1.clone(),
    );
    let injected_generator_g2 = Term::injection(
        Sort::simple("SortG2Point"),
        Sort::simple("SortKItem"),
        generator_g2.clone(),
    );

    assert_eq!(
        evaluate(
            "KRYPTO.bn128ate",
            &[point_list(Vec::new()), point_list(Vec::new())],
        ),
        Ok(BuiltinResult::Value(super::super::bool_term(true)))
    );
    assert_eq!(
        evaluate(
            "KRYPTO.bn128ate",
            &[
                point_list(vec![injected_generator_g1]),
                point_list(vec![injected_generator_g2]),
            ],
        ),
        Ok(BuiltinResult::Value(super::super::bool_term(false)))
    );

    let negative_generator_g1 = g1_point(
        &g1,
        1.into(),
        decimal("21888242871839275222246405745257275088696311157297823662689037894645226208581"),
    );
    assert_eq!(
        evaluate(
            "KRYPTO.bn128ate",
            &[
                point_list(vec![generator_g1, negative_generator_g1]),
                point_list(vec![generator_g2.clone(), generator_g2]),
            ],
        ),
        Ok(BuiltinResult::Value(super::super::bool_term(true)))
    );
}

#[test]
fn rejects_malformed_concrete_bn128_pairing_arguments() {
    let g1 = g1_symbol();
    let g2 = g2_symbol();
    assert_eq!(
        evaluate(
            "KRYPTO.bn128ate",
            &[
                point_list(vec![g1_point(&g1, 1.into(), 2.into())]),
                point_list(Vec::new()),
            ],
        ),
        Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
    );
    assert_eq!(
        evaluate(
            "KRYPTO.bn128ate",
            &[
                point_list(vec![g1_point(&g1, 1.into(), 3.into())]),
                point_list(vec![g2_generator(&g2)]),
            ],
        ),
        Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
    );
    assert_eq!(
        evaluate(
            "KRYPTO.bn128ate",
            &[
                point_list(vec![Term::raw_domain_value(
                    Sort::simple("SortKItem"),
                    "malformed",
                )]),
                point_list(vec![g2_generator(&g2)]),
            ],
        ),
        Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
    );

    let definition = match point_list(Vec::new()).kind() {
        TermKind::List { definition, .. } => definition.clone(),
        _ => unreachable!(),
    };
    let opaque = Term::list(
        definition,
        Vec::new(),
        Some((
            Term::variable(Variable::new("REST", Sort::simple("SortList"))),
            Vec::new(),
        )),
    );
    assert_eq!(
        evaluate("KRYPTO.bn128ate", &[opaque, point_list(Vec::new())]),
        Ok(BuiltinResult::NotApplicable)
    );

    let symbolic_element = Term::variable(Variable::new("P", Sort::simple("SortG1Point")));
    assert_eq!(
        evaluate(
            "KRYPTO.bn128ate",
            &[
                point_list(vec![symbolic_element]),
                point_list(vec![g2_generator(&g2)]),
            ],
        ),
        Ok(BuiltinResult::NotApplicable)
    );
}

fn function_symbol(name: &str, argument_sorts: Vec<Sort>, result_sort: &str) -> Arc<Symbol> {
    let mut symbol = Symbol::constructor(name, argument_sorts, Sort::simple(result_sort));
    symbol
        .attributes
        .set_symbol_type(SymbolType::Function(FunctionType::Partial));
    Arc::new(symbol)
}

fn constructor_symbol(name: &str, arity: usize, result_sort: &str) -> Arc<Symbol> {
    Arc::new(Symbol::constructor(
        name,
        vec![Sort::simple("SortInt"); arity],
        Sort::simple(result_sort),
    ))
}

fn applied(symbol: &Arc<Symbol>, arguments: Vec<Term>) -> Term {
    Term::application(symbol.clone(), Vec::new(), arguments)
}

fn int(value: i64) -> Term {
    super::super::int_term(value.into())
}

fn g1_variable() -> Term {
    Term::variable(Variable::new("P", Sort::simple("SortG1Point")))
}

fn list_with_rest(heads: Vec<Term>) -> Term {
    let definition = match point_list(Vec::new()).kind() {
        TermKind::List { definition, .. } => definition.clone(),
        _ => unreachable!(),
    };
    Term::list(
        definition,
        heads,
        Some((
            Term::variable(Variable::new("REST", Sort::simple("SortList"))),
            Vec::new(),
        )),
    )
}

fn boolean(value: bool) -> HookResult<BuiltinResult> {
    Ok(BuiltinResult::Value(super::super::bool_term(value)))
}

#[test]
fn constructor_terms_other_than_the_point_constructors_are_not_points() {
    let alt = constructor_symbol("Lblalt", 3, "SortG1Point");
    let alt4 = constructor_symbol("Lblalt4", 5, "SortG2Point");
    let alt_generator = || applied(&alt, vec![int(1), int(2), int(0)]);
    let alt4_generator = match g2_generator(&g2_symbol()).kind() {
        TermKind::Application { arguments, .. } => {
            applied(&alt4, arguments.iter().cloned().chain([int(0)]).collect())
        }
        _ => unreachable!(),
    };

    assert_eq!(
        evaluate("KRYPTO.bn128valid", &[alt_generator()]),
        boolean(false)
    );
    assert_eq!(
        evaluate("KRYPTO.bn128add", &[alt_generator(), alt_generator()]),
        Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
    );
    assert_eq!(
        evaluate("KRYPTO.bn128mul", &[alt_generator(), int(2)]),
        Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
    );
    assert_eq!(
        evaluate("KRYPTO.bn128g2valid", &[alt4_generator]),
        boolean(false)
    );
    // A G1 point is not a G2 point, and neither is a domain value.
    assert_eq!(
        evaluate(
            "KRYPTO.bn128g2valid",
            &[g1_point(&g1_symbol(), 0.into(), 0.into())]
        ),
        boolean(false)
    );
    assert_eq!(evaluate("KRYPTO.bn128valid", &[int(0)]), boolean(false));
}

#[test]
fn arguments_the_call_cannot_see_leave_it_unevaluated() {
    let generator = || g1_point(&g1_symbol(), 1.into(), 2.into());
    let f2 = function_symbol("Lblf2", vec![Sort::simple("SortInt"); 2], "SortG1Point");
    let f0 = function_symbol("Lblf0", Vec::new(), "SortG1Point");
    let h = function_symbol("Lblh", Vec::new(), "SortInt");
    let l = function_symbol("Lbll", Vec::new(), "SortList");

    for (name, point) in [
        ("f(1,2)", applied(&f2, vec![int(1), int(2)])),
        ("f()", applied(&f0, Vec::new())),
        (
            "g1Point(h(),2)",
            applied(&g1_symbol(), vec![applied(&h, Vec::new()), int(2)]),
        ),
    ] {
        assert_eq!(
            evaluate("KRYPTO.bn128valid", std::slice::from_ref(&point)),
            Ok(BuiltinResult::NotApplicable),
            "{name}"
        );
        assert_eq!(
            evaluate("KRYPTO.bn128add", &[point, generator()]),
            Ok(BuiltinResult::NotApplicable),
            "{name}"
        );
    }
    assert_eq!(
        evaluate("KRYPTO.bn128mul", &[generator(), applied(&h, Vec::new())]),
        Ok(BuiltinResult::NotApplicable)
    );
    assert_eq!(
        evaluate(
            "KRYPTO.bn128ate",
            &[applied(&l, Vec::new()), point_list(Vec::new())]
        ),
        Ok(BuiltinResult::NotApplicable)
    );
    assert_eq!(
        evaluate(
            "KRYPTO.bn128g2valid",
            &[applied(
                &function_symbol("Lblg", Vec::new(), "SortG2Point"),
                Vec::new()
            )]
        ),
        Ok(BuiltinResult::NotApplicable)
    );
}

#[test]
fn a_non_point_argument_is_bottom_whatever_the_opaque_ones_are() {
    let alt = constructor_symbol("Lblalt", 3, "SortG1Point");
    let alt_generator = || applied(&alt, vec![int(1), int(2), int(0)]);
    let off_curve = || g1_point(&g1_symbol(), 1.into(), 3.into());
    let scalar = Term::variable(Variable::new("N", Sort::simple("SortInt")));

    for non_point in [alt_generator(), off_curve()] {
        assert_eq!(
            evaluate("KRYPTO.bn128add", &[g1_variable(), non_point.clone()]),
            Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
        );
        assert_eq!(
            evaluate("KRYPTO.bn128add", &[non_point, g1_variable()]),
            Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
        );
    }
    assert_eq!(
        evaluate("KRYPTO.bn128mul", &[alt_generator(), scalar]),
        Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
    );

    let q = || g2_generator(&g2_symbol());
    assert_eq!(
        evaluate(
            "KRYPTO.bn128ate",
            &[list_with_rest(vec![alt_generator()]), point_list(vec![q()])]
        ),
        Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
    );
    assert_eq!(
        evaluate(
            "KRYPTO.bn128ate",
            &[point_list(vec![g1_variable()]), point_list(vec![q(), q()])]
        ),
        Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
    );
    // A non-point G2 element after an opaque G1 element.
    assert_eq!(
        evaluate(
            "KRYPTO.bn128ate",
            &[
                point_list(vec![g1_variable()]),
                point_list(vec![g1_point(&g1_symbol(), 1.into(), 2.into())])
            ]
        ),
        Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
    );
    // Unknown length with only valid or opaque elements stays unevaluated.
    assert_eq!(
        evaluate(
            "KRYPTO.bn128ate",
            &[
                list_with_rest(vec![g1_point(&g1_symbol(), 1.into(), 2.into())]),
                point_list(vec![q(), q()])
            ]
        ),
        Ok(BuiltinResult::NotApplicable)
    );
}

/// The Kore labels blockchain-k-plugin `651a2db5` (the pinned KEVM's plugin) compiles its point
/// productions to: they carry no `symbol` attribute, so the names are generated.
const GENERATED_G1_POINT: &str =
    "Lbl'LParUndsCommUndsRParUnds'KRYPTO'Unds'G1Point'Unds'Int'Unds'Int";
const GENERATED_G2_POINT: &str = "Lbl'LParUnds'x'UndsCommUnds'x'UndsRParUnds'KRYPTO'Unds'G2Point'Unds'Int'Unds'Int'Unds'Int'Unds'Int";

fn with_head(symbol: &Arc<Symbol>, term: Term) -> Term {
    match term.kind() {
        TermKind::Application { arguments, .. } => applied(symbol, arguments.clone()),
        _ => unreachable!("point fixtures are applications"),
    }
}

#[test]
fn the_point_constructor_is_identified_by_its_signature_not_its_name() {
    let alt = constructor_symbol("Lblalt", 3, "SortG1Point");
    let f2 = function_symbol("Lblf2", vec![Sort::simple("SortInt"); 2], "SortG1Point");
    for (g1, g2) in [
        (
            constructor_symbol(GENERATED_G1_POINT, 2, "SortG1Point"),
            constructor_symbol(GENERATED_G2_POINT, 4, "SortG2Point"),
        ),
        (g1_symbol(), g2_symbol()),
    ] {
        // Neither another `G1Point` constructor nor a function with the point signature
        // makes the point notation ambiguous.
        let definition = [g1.clone(), g2.clone(), alt.clone(), f2.clone()];
        let evaluate = |hook: &str, arguments: &[Term]| evaluate_in(&definition, hook, arguments);
        let generator = || g1_point(&g1, 1.into(), 2.into());
        let negated = g1_point(
            &g1,
            1.into(),
            decimal(
                "21888242871839275222246405745257275088696311157297823662689037894645226208581",
            ),
        );
        let doubled = g1_point(
            &g1,
            hex_coordinate("030644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd3"),
            hex_coordinate("15ed738c0e0a7c92e7845f96b2ae9c0a68a6a449e3538fc7ff3ebf7a5a18a2c4"),
        );
        let q = || with_head(&g2, g2_generator(&g2_symbol()));
        let name = &g1.name;

        assert_eq!(
            evaluate("KRYPTO.bn128valid", &[generator()]),
            boolean(true),
            "{name}"
        );
        assert_eq!(
            evaluate("KRYPTO.bn128valid", &[g1_point(&g1, 1.into(), 3.into())]),
            boolean(false),
            "{name}"
        );
        assert_eq!(
            evaluate("KRYPTO.bn128g2valid", &[q()]),
            boolean(true),
            "{name}"
        );
        assert_eq!(
            evaluate("KRYPTO.bn128add", &[generator(), generator()]),
            Ok(BuiltinResult::Value(doubled.clone())),
            "{name}"
        );
        assert_eq!(
            evaluate("KRYPTO.bn128mul", &[generator(), int(2)]),
            Ok(BuiltinResult::Value(doubled)),
            "{name}"
        );
        assert_eq!(
            evaluate(
                "KRYPTO.bn128ate",
                &[
                    point_list(vec![generator(), negated]),
                    point_list(vec![q(), q()])
                ]
            ),
            boolean(true),
            "{name}"
        );

        // A different `G1Point` constructor is not a point; a function application may be.
        assert_eq!(
            evaluate(
                "KRYPTO.bn128valid",
                &[applied(&alt, vec![int(1), int(2), int(0)])]
            ),
            boolean(false),
            "{name}"
        );
        assert_eq!(
            evaluate("KRYPTO.bn128valid", &[applied(&f2, vec![int(1), int(2)])]),
            Ok(BuiltinResult::NotApplicable),
            "{name}"
        );
    }
}

#[test]
fn several_constructors_with_the_point_signature_identify_none() {
    let alternate = constructor_symbol("LblalternateG1Point", 2, "SortG1Point");
    let alt = constructor_symbol("Lblalt", 3, "SortG1Point");
    let definition = [g1_symbol(), alternate.clone(), g2_symbol()];
    let evaluate = |hook: &str, arguments: &[Term]| evaluate_in(&definition, hook, arguments);
    let generator = || g1_point(&g1_symbol(), 1.into(), 2.into());
    let alt_generator = || applied(&alt, vec![int(1), int(2), int(0)]);

    // Either candidate may be the declared point notation or not.
    for candidate in [generator(), g1_point(&alternate, 1.into(), 2.into())] {
        assert_eq!(
            evaluate("KRYPTO.bn128valid", std::slice::from_ref(&candidate)),
            Ok(BuiltinResult::NotApplicable)
        );
        assert_eq!(
            evaluate("KRYPTO.bn128add", &[candidate.clone(), candidate]),
            Ok(BuiltinResult::NotApplicable)
        );
    }
    // A constructor without the point signature is still not a point, and G2 is unaffected.
    assert_eq!(
        evaluate("KRYPTO.bn128valid", &[alt_generator()]),
        boolean(false)
    );
    assert_eq!(
        evaluate("KRYPTO.bn128add", &[generator(), alt_generator()]),
        Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))
    );
    assert_eq!(
        evaluate("KRYPTO.bn128g2valid", &[g2_generator(&g2_symbol())]),
        boolean(true)
    );

    // With no definition at hand the point notation is not identified either.
    assert_eq!(
        evaluate_without_definition("KRYPTO.bn128valid", &[generator()]),
        Ok(BuiltinResult::NotApplicable)
    );
    assert_eq!(
        evaluate_without_definition("KRYPTO.bn128valid", &[alt_generator()]),
        boolean(false)
    );

    // A definition with no constructor of the point signature writes no point.
    assert_eq!(
        evaluate_in(&[g2_symbol()], "KRYPTO.bn128valid", &[generator()]),
        boolean(false)
    );
}

#[test]
fn interrupted_bn128_pairing_stops_before_the_product() {
    let g1 = g1_symbol();
    let g2 = g2_symbol();
    let token = CancellationToken::new();
    token.cancel();

    let g1s = point_list(vec![
        g1_point(&g1, 1.into(), 2.into()),
        g1_point(&g1, 1.into(), 2.into()),
    ]);
    let g2s = point_list(vec![g2_generator(&g2), g2_generator(&g2)]);
    match token.scope(|| evaluate("KRYPTO.bn128ate", &[g1s, g2s])) {
        Err(Unwind::Stop(stop)) => assert!(matches!(stop.into_cause(), StopCause::Cancelled)),
        other => panic!("{other:?}"),
    }
}
