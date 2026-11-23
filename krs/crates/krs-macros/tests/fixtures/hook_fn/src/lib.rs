//! Hook functions of every signature `#[k::hook_fn]` accepts.
//!
//! Natively the tests read each marker's descriptor; under `--cfg krs_hook_module` they evaluate
//! each function through its adapter, and the crate invokes the guest glue once over a provider
//! of all of them, as the wrapper krs generates over a hooks crate does.

#![deny(missing_docs, warnings)]

use num_bigint::BigInt;

/// The concatenation of two byte strings.
#[must_use]
#[k::hook_fn]
pub fn concat(left: &[u8], right: Vec<u8>) -> Vec<u8> {
    let mut bytes = left.to_vec();
    bytes.extend(right);
    bytes
}

/// The byte at an index, as an integer; none past the end.
#[must_use]
#[k::hook_fn]
pub fn byte_at(bytes: &[u8], index: &BigInt) -> Option<BigInt> {
    let index = usize::try_from(index).ok()?;
    bytes.get(index).map(|byte| BigInt::from(*byte))
}

/// The negation of an integer.
#[must_use]
#[k::hook_fn]
pub fn negate(value: BigInt) -> BigInt {
    -value
}

/// The negation of a Boolean.
#[must_use]
#[k::hook_fn]
pub fn not(value: bool) -> bool {
    !value
}

/// A string in upper case.
#[must_use]
#[k::hook_fn]
pub fn shout(text: &str) -> String {
    text.to_uppercase()
}

/// A string with a mark appended.
#[must_use]
#[k::hook_fn]
pub fn mark(text: String) -> String {
    text + "!"
}

/// The length of each byte string of a list.
#[must_use]
#[k::hook_fn]
pub fn lengths(items: Vec<&[u8]>) -> Vec<BigInt> {
    items
        .into_iter()
        .map(|item| BigInt::from(item.len()))
        .collect()
}

/// A list of lists of Booleans, each negated.
#[must_use]
#[k::hook_fn]
pub fn invert(rows: Vec<Vec<bool>>) -> Vec<Vec<bool>> {
    rows.into_iter()
        .map(|row| row.into_iter().map(|value| !value).collect())
        .collect()
}

/// A constant of no arguments.
#[must_use]
#[k::hook_fn]
pub const fn yes() -> bool {
    true
}

/// An entry whose `cfg` holds on every target the fixture builds for; written after the
/// attribute, so the attribute sees it and repeats it on what it emits.
#[must_use]
#[k::hook_fn]
#[cfg(not(target_os = "none"))]
pub fn configured(value: bool) -> bool {
    value
}

/// Hook functions below the crate root.
pub mod codec {
    use k::{Alternative, ChosenClass, HookOutcome};

    /// A byte string read as UTF-8: the text when it is, a value the description leaves open
    /// otherwise.
    #[must_use]
    #[k::hook_fn]
    pub fn decode(bytes: &[u8]) -> HookOutcome<String> {
        match std::str::from_utf8(bytes) {
            Ok(text) => HookOutcome::Value(text.to_owned()),
            Err(_) => HookOutcome::Chosen {
                value: String::new(),
                class: ChosenClass::OutsideDomain,
                alternatives: vec![Alternative::Value("\u{fffd}".to_owned())],
            },
        }
    }
}

/// The provider of every entry, as the wrapper krs generates over a hooks crate builds it.
#[cfg(krs_hook_module)]
#[must_use]
pub fn provider() -> k::module::k_rust_hooks::FnProvider {
    use k::module::HookModuleFn;
    k::module::provider(
        "krs_macros_hook_fn",
        "FIXTURE",
        [
            <concat as HookModuleFn>::fn_entry,
            <byte_at as HookModuleFn>::fn_entry,
            <negate as HookModuleFn>::fn_entry,
            <not as HookModuleFn>::fn_entry,
            <shout as HookModuleFn>::fn_entry,
            <mark as HookModuleFn>::fn_entry,
            <lengths as HookModuleFn>::fn_entry,
            <invert as HookModuleFn>::fn_entry,
            <yes as HookModuleFn>::fn_entry,
            <configured as HookModuleFn>::fn_entry,
            <codec::decode as HookModuleFn>::fn_entry,
        ],
    )
}

#[cfg(krs_hook_module)]
k::module::k_rust_hooks_guest::export_hook_module!(provider);

#[cfg(all(test, not(krs_hook_module)))]
mod descriptors {
    use k::{BuiltinSort, ChosenClass, Definedness, HookEntry, HookFn, HookSignature, Kind};

    fn sort(sort: BuiltinSort) -> Kind {
        Kind::Sort(sort)
    }

    fn list(element: Kind) -> Kind {
        Kind::List(Box::new(element))
    }

    fn signature(parameters: Vec<Kind>, result: Kind, definedness: Definedness) -> HookSignature {
        HookSignature {
            requirements: Vec::new(),
            parameters,
            result,
            definedness,
            chosen_classes: Vec::new(),
        }
    }

    #[test]
    fn an_entry_names_its_function_package_and_path() {
        let HookEntry {
            name,
            signature: _,
            package,
            rust_path,
        } = <super::codec::decode as HookFn>::entry();
        assert_eq!(name, "decode");
        assert_eq!(rust_path, "krs_macros_hook_fn::codec::decode");
        assert_eq!(package.name, "krs-macros-hook-fn");
        assert_eq!(package.version, "0.0.0");
        assert_eq!(package.manifest_dir, env!("CARGO_MANIFEST_DIR"));
        assert_eq!(
            <super::yes as HookFn>::entry().rust_path,
            "krs_macros_hook_fn::yes"
        );
        assert_eq!(<super::concat as HookFn>::entry().validate(), Ok(()));
    }

    #[test]
    fn the_signature_is_read_from_the_rust_types() {
        use BuiltinSort::{Bool, Bytes, Int, String};
        use Definedness::{OnEveryArgument, Partial};
        let cases = [
            (
                <super::concat as HookFn>::entry(),
                signature(vec![sort(Bytes), sort(Bytes)], sort(Bytes), OnEveryArgument),
            ),
            (
                <super::byte_at as HookFn>::entry(),
                signature(vec![sort(Bytes), sort(Int)], sort(Int), Partial),
            ),
            (
                <super::negate as HookFn>::entry(),
                signature(vec![sort(Int)], sort(Int), OnEveryArgument),
            ),
            (
                <super::not as HookFn>::entry(),
                signature(vec![sort(Bool)], sort(Bool), OnEveryArgument),
            ),
            (
                <super::shout as HookFn>::entry(),
                signature(vec![sort(String)], sort(String), OnEveryArgument),
            ),
            (
                <super::mark as HookFn>::entry(),
                signature(vec![sort(String)], sort(String), OnEveryArgument),
            ),
            (
                <super::lengths as HookFn>::entry(),
                signature(vec![list(sort(Bytes))], list(sort(Int)), OnEveryArgument),
            ),
            (
                <super::invert as HookFn>::entry(),
                signature(
                    vec![list(list(sort(Bool)))],
                    list(list(sort(Bool))),
                    OnEveryArgument,
                ),
            ),
            (
                <super::yes as HookFn>::entry(),
                signature(Vec::new(), sort(Bool), OnEveryArgument),
            ),
            (
                <super::configured as HookFn>::entry(),
                signature(vec![sort(Bool)], sort(Bool), OnEveryArgument),
            ),
            (
                <super::codec::decode as HookFn>::entry(),
                HookSignature {
                    chosen_classes: vec![ChosenClass::OutsideDomain],
                    ..signature(vec![sort(Bytes)], sort(String), Partial)
                },
            ),
        ];
        for (entry, expected) in cases {
            assert_eq!(entry.signature, expected, "{}", entry.name);
        }
    }
}

#[cfg(all(test, krs_hook_module))]
mod evaluation {
    use k::module::HookModuleFn;
    use k::module::k_rust_hooks::num_bigint::BigInt;
    use k::module::k_rust_hooks::{
        Alternative, ChosenClass, EntryIndex, HookProvider, ListReading, NeverStop, Outcome,
        Reading, Undefinedness, Value,
    };

    fn evaluate<F: HookModuleFn>(readings: &[Reading]) -> Outcome {
        F::evaluate(readings, &mut NeverStop).expect("nothing in a module stops")
    }

    fn bytes(value: &[u8]) -> Reading {
        Reading::Value(Value::Bytes(value.to_vec()))
    }

    fn int(value: i64) -> Reading {
        Reading::Value(Value::Int(BigInt::from(value)))
    }

    fn list(elements: Vec<Reading>) -> Reading {
        Reading::List(ListReading {
            elements,
            complete: true,
        })
    }

    #[test]
    fn a_function_is_called_on_its_readings() {
        assert_eq!(
            evaluate::<super::concat>(&[bytes(b"ab"), bytes(b"c")]),
            Outcome::Value(Value::Bytes(b"abc".to_vec()))
        );
        assert_eq!(
            evaluate::<super::negate>(&[int(3)]),
            Outcome::Value(Value::Int(BigInt::from(-3)))
        );
        assert_eq!(
            evaluate::<super::shout>(&[Reading::Value(Value::String("a".into()))]),
            Outcome::Value(Value::String("A".into()))
        );
        assert_eq!(
            evaluate::<super::lengths>(&[list(vec![bytes(b"ab"), bytes(b"")])]),
            Outcome::Value(Value::List(vec![
                Value::Int(BigInt::from(2)),
                Value::Int(BigInt::from(0))
            ]))
        );
        assert_eq!(
            evaluate::<super::invert>(&[list(vec![list(vec![Reading::Value(Value::Bool(true))])])]),
            Outcome::Value(Value::List(vec![Value::List(vec![Value::Bool(false)])]))
        );
        assert_eq!(
            evaluate::<super::yes>(&[]),
            Outcome::Value(Value::Bool(true))
        );
    }

    #[test]
    fn the_result_type_gives_the_outcome() {
        assert_eq!(
            evaluate::<super::byte_at>(&[bytes(b"a"), int(0)]),
            Outcome::Value(Value::Int(BigInt::from(97)))
        );
        assert_eq!(
            evaluate::<super::byte_at>(&[bytes(b"a"), int(1)]),
            Outcome::Undefined(Undefinedness::Stated)
        );
        assert_eq!(
            evaluate::<super::codec::decode>(&[bytes(&[0xff])]),
            Outcome::Chosen {
                value: Value::String(String::new()),
                class: ChosenClass::OutsideDomain,
                alternatives: vec![Alternative::Value(Value::String("\u{fffd}".into()))],
            }
        );
    }

    #[test]
    fn an_argument_without_a_value_gives_no_outcome() {
        assert_eq!(
            evaluate::<super::byte_at>(&[bytes(b"a"), Reading::Opaque]),
            Outcome::NotApplicable
        );
        assert_eq!(
            evaluate::<super::lengths>(&[Reading::List(ListReading {
                elements: vec![bytes(b"a")],
                complete: false,
            })]),
            Outcome::NotApplicable
        );
        assert!(matches!(
            evaluate::<super::not>(&[int(1)]),
            Outcome::Failed(_)
        ));
        assert!(matches!(evaluate::<super::not>(&[]), Outcome::Failed(_)));
    }

    #[test]
    fn the_provider_serves_every_entry_in_the_namespace() {
        let provider = super::provider();
        let manifest = provider.manifest();
        assert_eq!(manifest.namespaces, ["FIXTURE"]);
        assert_eq!(
            manifest
                .entries
                .iter()
                .map(|entry| entry.name.as_str())
                .collect::<Vec<_>>(),
            [
                "FIXTURE.concat",
                "FIXTURE.byte_at",
                "FIXTURE.negate",
                "FIXTURE.not",
                "FIXTURE.shout",
                "FIXTURE.mark",
                "FIXTURE.lengths",
                "FIXTURE.invert",
                "FIXTURE.yes",
                "FIXTURE.configured",
                "FIXTURE.decode",
            ]
        );
        assert_eq!(
            provider.evaluate(
                EntryIndex(3),
                &[Reading::Value(Value::Bool(false))],
                &mut NeverStop
            ),
            Ok(Outcome::Value(Value::Bool(true)))
        );
    }
}
