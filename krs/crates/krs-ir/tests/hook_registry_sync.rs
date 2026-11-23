//! The hook registry must equal k-rust's `hook-capabilities.toml` at the pin.

use std::collections::BTreeMap;
use std::path::Path;

use krs_ir::hook_registry::{
    HOOK_REGISTRY, NativeHookCapability, PROVIDED_NAMESPACES, catalogued_hook, registered_hook,
};

fn names(item: &toml_edit::Item) -> Vec<String> {
    item.as_array()
        .expect("a hook list is an array")
        .iter()
        .map(|value| value.as_str().expect("a hook name is a string").to_owned())
        .collect()
}

fn grouped(item: Option<&toml_edit::Item>) -> Vec<String> {
    item.and_then(toml_edit::Item::as_array_of_tables)
        .map(|tables| {
            tables
                .iter()
                .flat_map(|table| names(table.get("hooks").expect("a hook group lists hooks")))
                .collect()
        })
        .unwrap_or_default()
}

#[test]
fn registry_matches_k_rust_hook_capabilities() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../crates/k-rust/tests/fixtures/hook-capabilities.toml");
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("read {}: {error}", path.display()));
    let document: toml_edit::Document<String> =
        toml_edit::Document::parse(text).expect("hook-capabilities.toml parses");
    let root = document.as_table();
    assert_eq!(
        root.get("version").and_then(toml_edit::Item::as_integer),
        Some(2),
        "the registry mirrors manifest version 2"
    );
    let crypto = root
        .get("crypto")
        .and_then(toml_edit::Item::as_table)
        .expect("the pin classifies crypto hooks");
    let arities = crypto
        .get("arities")
        .and_then(toml_edit::Item::as_table)
        .expect("the pin lists crypto arities");
    let mut expected = BTreeMap::new();
    let mut add = |name: String, capability, arity: Option<u8>| {
        assert!(
            expected.insert(name.clone(), (capability, arity)).is_none(),
            "{name} is classified twice"
        );
    };
    for name in names(&root["implemented"]) {
        add(name, NativeHookCapability::Implemented, None);
    }
    for name in names(&root["execution_only"]) {
        add(name, NativeHookCapability::ExecutionOnly, None);
    }
    for name in grouped(root.get("equation_defined")) {
        add(name, NativeHookCapability::EquationDefined, None);
    }
    for name in grouped(root.get("unsupported")) {
        add(name, NativeHookCapability::Unsupported, None);
    }
    let arity = |name: &str| {
        let value = arities
            .get(name)
            .and_then(toml_edit::Item::as_integer)
            .unwrap_or_else(|| panic!("{name} has a crypto arity"));
        Some(u8::try_from(value).expect("crypto arities are small"))
    };
    for name in names(&crypto["implemented"]) {
        let arity = arity(&name);
        add(name, NativeHookCapability::Implemented, arity);
    }
    for name in grouped(crypto.get("unsupported")) {
        let arity = arity(&name);
        add(name, NativeHookCapability::Unsupported, arity);
    }
    let actual = HOOK_REGISTRY
        .iter()
        .map(|hook| (hook.name.to_owned(), (hook.capability, hook.crypto_arity)))
        .collect::<BTreeMap<_, _>>();
    assert_eq!(
        actual.len(),
        HOOK_REGISTRY.len(),
        "the registry names each hook once"
    );
    assert_eq!(
        actual, expected,
        "crates/krs-ir/src/hook_registry.rs differs from the pinned hook-capabilities.toml"
    );
    assert!(
        HOOK_REGISTRY
            .windows(2)
            .all(|pair| pair[0].name < pair[1].name),
        "the registry is sorted by name for binary search"
    );
}

/// The pin's crypto hooks, which carry an arity, are exactly the hooks a provider serves, so a
/// caller asking either question gets one answer.
#[test]
fn the_crypto_hooks_are_the_provided_ones() {
    for hook in HOOK_REGISTRY {
        assert_eq!(
            hook.is_plugin(),
            hook.crypto_arity.is_some(),
            "{}",
            hook.name
        );
        assert_eq!(
            hook.is_plugin(),
            PROVIDED_NAMESPACES.contains(&hook.namespace()),
            "{}",
            hook.name
        );
    }
}

#[test]
fn every_catalogued_hook_is_registered() {
    for operation in krs_ir::HookOperation::ALL {
        let name = operation.spec().k_hook;
        assert!(
            registered_hook(name).is_some(),
            "{name} is not in the registry"
        );
        assert_eq!(catalogued_hook(name), Some(operation));
    }
}

#[test]
fn lookups_find_registered_names_only() {
    let keccak = registered_hook("KRYPTO.keccak256").expect("KRYPTO.keccak256 is pinned");
    assert_eq!(keccak.capability, NativeHookCapability::Implemented);
    assert_eq!(keccak.crypto_arity, Some(1));
    assert_eq!(keccak.namespace(), "KRYPTO");
    assert_eq!(catalogued_hook("KRYPTO.keccak256"), None);
    assert_eq!(
        registered_hook("IO.write").map(|hook| hook.capability),
        Some(NativeHookCapability::ExecutionOnly)
    );
    assert!(registered_hook("KRYPTO.keccak").is_none());
    assert!(
        registered_hook("INT.Int").is_none(),
        "sort hooks are not function hooks"
    );
}

/// The hook catalog's rows are entries of k-rust-hooks-krypto: each row's names and signature
/// are the entry's, and its production signature is the one the entry's kinds determine.
mod catalog_entries {
    use std::collections::BTreeSet;

    use k_rust_hooks_krypto::k_rust_hooks::{
        BuiltinSort as EntrySort, ChosenClass, Definedness, Entry, Kind,
    };
    use krs_ir::hook_registry::{HOOK_REGISTRY, NativeHookCapability};
    use krs_ir::{
        Bn128PointSignature, BuiltinSort, HookChosenClass, HookConstructorRequirement,
        HookDefinedness, HookFunctionSignature, HookKind, HookOperation, HookPointConstructor,
        HookPointSortSource, HookSignature, HookSort, HookSortConstraint,
    };

    /// The entries the catalog does not name: KRS reaches them only through a quoted hook.
    /// A new entry of the provider fails [`every_entry_is_catalogued_or_listed_here`] until it
    /// is catalogued or listed here.
    const UNCATALOGUED: [&str; 6] = [
        "KRYPTO.ecdsaPubKey",
        "KRYPTO.keccak256",
        "KRYPTO.ripemd160",
        "KRYPTO.sha256",
        "KRYPTO.sha3256",
        "KRYPTO.sha512_256raw",
    ];

    fn entries() -> Vec<Entry> {
        k_rust_hooks_krypto::entries()
            .into_iter()
            .map(|entry| entry.entry)
            .collect()
    }

    fn entry_of(operation: HookOperation, entries: &[Entry]) -> Entry {
        let name = operation.spec().entry.name;
        entries
            .iter()
            .find(|entry| entry.name == name)
            .unwrap_or_else(|| panic!("{operation:?} names {name}, which is no entry's name"))
            .clone()
    }

    fn sort(sort: EntrySort) -> HookSort {
        match sort {
            EntrySort::Int => HookSort::Int,
            EntrySort::Bool => HookSort::Bool,
            EntrySort::Bytes => HookSort::Bytes,
            EntrySort::String => HookSort::String,
        }
    }

    fn kind(kind: &Kind) -> HookKind {
        match kind {
            Kind::Sort(builtin) => HookKind::Sort(sort(*builtin)),
            Kind::Constructor(index) => HookKind::Constructor(index.0),
            Kind::List(element) => HookKind::List(Box::new(self::kind(element))),
        }
    }

    /// The entry's signature in the terms a project hook's descriptor carries.
    fn signature(entry: &Entry) -> HookFunctionSignature {
        HookFunctionSignature {
            requirements: entry
                .requirements
                .iter()
                .map(|requirement| HookConstructorRequirement {
                    sort: requirement.sort.clone(),
                    fields: requirement.fields.iter().copied().map(sort).collect(),
                })
                .collect(),
            parameters: entry.parameters.iter().map(kind).collect(),
            result: kind(&entry.result),
            definedness: match entry.definedness {
                Definedness::OnEveryArgument => HookDefinedness::OnEveryArgument,
                Definedness::Partial => HookDefinedness::Partial,
            },
            chosen_classes: entry
                .chosen_classes
                .iter()
                .map(|class| match class {
                    ChosenClass::OutsideDomain => HookChosenClass::OutsideDomain,
                })
                .collect(),
        }
    }

    /// A production signature with owned argument lists, so a derived one compares with a row's.
    #[derive(Debug, PartialEq)]
    enum Production {
        Builtin {
            result: BuiltinSort,
            arguments: Vec<BuiltinSort>,
            points: Vec<HookPointConstructor>,
        },
        DeclaredPoint {
            result: HookSortConstraint,
            arguments: Vec<HookSortConstraint>,
            points: Vec<HookPointConstructor>,
        },
    }

    fn production(signature: HookSignature) -> Production {
        match signature {
            HookSignature::Builtin {
                result_sort,
                argument_sorts,
                point_constructors,
            } => Production::Builtin {
                result: result_sort,
                arguments: argument_sorts.to_vec(),
                points: point_constructors.to_vec(),
            },
            HookSignature::DeclaredPoint {
                result_sort,
                argument_sorts,
                point_constructors,
            } => Production::DeclaredPoint {
                result: result_sort,
                arguments: argument_sorts.to_vec(),
                points: point_constructors.to_vec(),
            },
        }
    }

    /// The production signature an entry's kinds determine.
    ///
    /// - A `Sort` kind is that builtin sort, and a `List` kind is K's `List`, which carries no
    ///   element sort.
    /// - A `Constructor` kind is a sort the definition declares, the requirement's sort; where
    ///   the result is that requirement's too, an argument at it is the result's sort.
    /// - A requirement is checked at the result when the result is written with it, else at the
    ///   first argument when that one is, else (only inside a list) by its sort's name.
    /// - The signature is `Builtin` exactly when no argument and not the result is a
    ///   constructor term.
    fn derived_production(entry: &Entry) -> Production {
        let builtin = |builtin: EntrySort| match builtin {
            EntrySort::Int => BuiltinSort::Int,
            EntrySort::Bool => BuiltinSort::Bool,
            EntrySort::Bytes => BuiltinSort::Bytes,
            EntrySort::String => BuiltinSort::String,
        };
        let points = entry
            .requirements
            .iter()
            .enumerate()
            .map(|(index, requirement)| {
                let written_with = |kind: Option<&Kind>| {
                    matches!(kind, Some(Kind::Constructor(at)) if at.0 == index)
                };
                let source = if written_with(Some(&entry.result)) {
                    HookPointSortSource::Result
                } else if written_with(entry.parameters.first()) {
                    HookPointSortSource::FirstArgument
                } else {
                    HookPointSortSource::Named
                };
                let signature = [Bn128PointSignature::G1, Bn128PointSignature::G2]
                    .into_iter()
                    .find(|signature| {
                        signature.sort_name() == requirement.sort
                            && signature.arity() == requirement.fields.len()
                            && requirement.fields.iter().all(|field| *field == EntrySort::Int)
                    })
                    .unwrap_or_else(|| {
                        panic!("{}: the catalog states no constructor {requirement:?}", entry.name)
                    });
                HookPointConstructor { signature, source }
            })
            .collect();
        let constructed = std::iter::once(&entry.result)
            .chain(&entry.parameters)
            .any(|kind| matches!(kind, Kind::Constructor(_)));
        if !constructed {
            let of = |kind: &Kind| match kind {
                Kind::Sort(sort) => builtin(*sort),
                Kind::List(_) => BuiltinSort::List,
                Kind::Constructor(_) => unreachable!("no kind is a constructor term"),
            };
            return Production::Builtin {
                result: of(&entry.result),
                arguments: entry.parameters.iter().map(of).collect(),
                points,
            };
        }
        let constraint = |kind: &Kind, at_result: bool| match kind {
            Kind::Sort(sort) => HookSortConstraint::Builtin(builtin(*sort)),
            Kind::List(_) => HookSortConstraint::Builtin(BuiltinSort::List),
            Kind::Constructor(_) if !at_result && *kind == entry.result => {
                HookSortConstraint::Result
            }
            Kind::Constructor(_) => HookSortConstraint::Declared,
        };
        Production::DeclaredPoint {
            result: constraint(&entry.result, true),
            arguments: entry
                .parameters
                .iter()
                .map(|kind| constraint(kind, false))
                .collect(),
            points,
        }
    }

    #[test]
    fn the_catalog_names_the_krypto_provider() {
        assert_eq!(krs_ir::HOOK_CATALOG_PROVIDER, k_rust_hooks_krypto::PROVIDER);
    }

    #[test]
    fn every_catalogued_hook_is_its_entry() {
        let entries = entries();
        for operation in HookOperation::ALL {
            let spec = operation.spec();
            let entry = entry_of(operation, &entries);
            assert_eq!(
                spec.k_hook, entry.name,
                "{operation:?} emits the entry's name"
            );
            assert_eq!(
                spec.entry.names().collect::<Vec<_>>(),
                entry.names().collect::<Vec<_>>(),
                "{operation:?}'s names"
            );
            assert_eq!(spec.entry.arity(), entry.arity(), "{operation:?}'s arity");
            assert_eq!(
                spec.entry.signature(),
                signature(&entry),
                "{operation:?}'s signature"
            );
            assert_eq!(
                production(spec.signature),
                derived_production(&entry),
                "{operation:?}'s production signature"
            );
        }
    }

    #[test]
    fn every_entry_is_catalogued_or_listed_here() {
        let catalogued = HookOperation::ALL
            .iter()
            .map(|operation| operation.spec().entry.name)
            .collect::<BTreeSet<_>>();
        assert_eq!(
            catalogued.len(),
            HookOperation::ALL.len(),
            "no two catalogued hooks name one entry"
        );
        let uncatalogued = entries()
            .into_iter()
            .map(|entry| entry.name)
            .filter(|name| !catalogued.contains(name.as_str()))
            .collect::<BTreeSet<_>>();
        assert_eq!(
            uncatalogued,
            UNCATALOGUED.iter().map(|name| (*name).to_owned()).collect()
        );
    }

    #[test]
    fn the_provided_namespaces_are_the_provider_s() {
        assert_eq!(
            krs_ir::hook_registry::PROVIDED_NAMESPACES
                .into_iter()
                .collect::<BTreeSet<_>>(),
            k_rust_hooks_krypto::NAMESPACES.into_iter().collect()
        );
        assert!(
            krs_ir::hook_registry::PROVIDED_NAMESPACES.is_sorted(),
            "the provided namespaces are sorted"
        );
    }

    #[test]
    fn the_registry_s_crypto_hooks_are_the_provider_s_names() {
        let entries = entries();
        let mut served = std::collections::BTreeMap::new();
        for entry in &entries {
            for name in entry.names() {
                served.insert(name.to_owned(), entry.arity());
            }
        }
        let implemented = HOOK_REGISTRY
            .iter()
            .filter(|hook| hook.is_plugin() && hook.capability == NativeHookCapability::Implemented)
            .map(|hook| {
                (
                    hook.name.to_owned(),
                    usize::from(hook.crypto_arity.expect("a plugin hook has an arity")),
                )
            })
            .collect::<std::collections::BTreeMap<_, _>>();
        assert_eq!(implemented, served);
        let namespaces = HOOK_REGISTRY
            .iter()
            .filter(|hook| hook.is_plugin())
            .map(krs_ir::hook_registry::RegisteredHook::namespace)
            .collect::<BTreeSet<_>>();
        assert_eq!(
            namespaces,
            k_rust_hooks_krypto::NAMESPACES.into_iter().collect()
        );
    }
}
