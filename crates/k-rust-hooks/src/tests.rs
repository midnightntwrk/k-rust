use std::sync::Arc;

use num_bigint::BigInt;

use crate::{
    Alternative, BuiltinSort, ChosenClass, ConstructorRequirement, Definedness, Entry, EntryDefect,
    EntryIndex, Exhausted, FnEntry, FnProvider, HookProvider, HookTable, Kind, ListReading,
    ManifestError, NeverStop, Outcome, Reading, RequirementIndex, StopPoll, Stopped, TableError,
    Undefinedness, Value,
};

use BuiltinSort::{Bool, Bytes, Int, String as Str};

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

fn undescribed(alternative: Alternative) -> Outcome {
    Outcome::Undefined(Undefinedness::Undescribed {
        alternatives: vec![alternative],
    })
}

fn not_applicable(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    Ok(Outcome::NotApplicable)
}

fn constant_true(_: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    Ok(Outcome::Value(Value::Bool(true)))
}

/// Polls once per reading, then gives the number of readings.
fn polls_per_reading(readings: &[Reading], poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    for _ in readings {
        poll.check()?;
    }
    Ok(Outcome::Value(Value::Int(BigInt::from(readings.len()))))
}

fn entry(name: &str, evaluate: crate::Evaluator) -> FnEntry {
    FnEntry::new(Entry::new(name, vec![sort(Bytes)], sort(Str)), evaluate)
}

fn provider(name: &str, namespaces: &[&str], entries: Vec<FnEntry>) -> Arc<dyn HookProvider> {
    Arc::new(FnProvider::new(name, namespaces.iter().copied(), entries).expect("a valid manifest"))
}

/// The fifteen entries of `krypto_mapping`'s table, with placeholder evaluators.
fn krypto_entries() -> Vec<FnEntry> {
    let digest = |name: &str, alias: Option<&str>, result: BuiltinSort| {
        let entry = Entry::new(name, vec![sort(Bytes)], sort(result))
            .definedness(Definedness::OnEveryArgument);
        FnEntry::new(
            match alias {
                Some(alias) => entry.alias(alias),
                None => entry,
            },
            not_applicable,
        )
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
            .on_mismatch(undescribed(Alternative::Argument(0)))
            .chosen(ChosenClass::OutsideDomain)
    };
    vec![
        digest("KRYPTO.keccak256", Some("HASH.keccak256"), Str),
        digest("KRYPTO.sha256", Some("HASH.sha256"), Str),
        digest("KRYPTO.sha3256", Some("HASH.sha3_256"), Str),
        digest("KRYPTO.ripemd160", Some("HASH.ripemd160"), Str),
        digest("KRYPTO.keccak256raw", None, Bytes),
        digest("KRYPTO.sha256raw", None, Bytes),
        digest("KRYPTO.sha512_256raw", None, Bytes),
        digest("KRYPTO.ripemd160raw", None, Bytes),
        FnEntry::new(
            Entry::new("KRYPTO.ecdsaPubKey", vec![sort(Bytes)], sort(Str))
                .chosen(ChosenClass::OutsideDomain),
            not_applicable,
        ),
        FnEntry::new(
            Entry::new(
                "KRYPTO.ecdsaRecover",
                vec![sort(Bytes), sort(Int), sort(Bytes), sort(Bytes)],
                sort(Bytes),
            )
            .alias("SECP256K1.ecdsaRecover")
            .chosen(ChosenClass::OutsideDomain),
            not_applicable,
        ),
        FnEntry::new(validity("KRYPTO.bn128valid", g1()), not_applicable),
        FnEntry::new(validity("KRYPTO.bn128g2valid", g2()), not_applicable),
        FnEntry::new(group("KRYPTO.bn128add", vec![c(0), c(0)]), not_applicable),
        FnEntry::new(
            group("KRYPTO.bn128mul", vec![c(0), sort(Int)]),
            not_applicable,
        ),
        FnEntry::new(
            Entry::new(
                "KRYPTO.bn128ate",
                vec![Kind::List(Box::new(c(0))), Kind::List(Box::new(c(1)))],
                sort(Bool),
            )
            .requirement(g1())
            .requirement(g2())
            .chosen(ChosenClass::OutsideDomain),
            not_applicable,
        ),
    ]
}

/// kink-native's `K_RUST_CRYPTO_CONTRACT_HOOKS` at `fa837730b`, sorted.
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
fn the_krypto_mapping_entries_are_a_valid_manifest_serving_the_twenty_names() {
    let mut table = HookTable::new();
    table
        .register(provider(
            "krypto",
            &["KRYPTO", "HASH", "SECP256K1"],
            krypto_entries(),
        ))
        .expect("the mapping's entries register");
    assert_eq!(table.names().collect::<Vec<_>>(), CRYPTO_CONTRACT_HOOKS);
    assert_eq!(
        table.namespaces().collect::<Vec<_>>(),
        ["HASH", "KRYPTO", "SECP256K1"]
    );
}

#[test]
fn an_alias_is_served_by_the_entry_of_its_name() {
    let mut table = HookTable::new();
    table
        .register(provider(
            "krypto",
            &["KRYPTO", "HASH", "SECP256K1"],
            krypto_entries(),
        ))
        .expect("registers");
    for (name, alias) in [
        ("KRYPTO.keccak256", "HASH.keccak256"),
        ("KRYPTO.sha3256", "HASH.sha3_256"),
        ("KRYPTO.ecdsaRecover", "SECP256K1.ecdsaRecover"),
    ] {
        let by_name = table.lookup(name).expect("the name is served");
        let by_alias = table.lookup(alias).expect("the alias is served");
        assert_eq!(by_name.index(), by_alias.index());
        assert_eq!(by_alias.entry().name, name);
        assert!(Arc::ptr_eq(by_name.provider(), by_alias.provider()));
    }
    assert!(table.lookup("KRYPTO.sha3").is_none());
    assert!(table.serves_namespace_of("KRYPTO.sha3"));
    assert!(!table.serves_namespace_of("INT.add"));
    assert!(!table.serves_namespace_of("KRYPTO"));
}

#[test]
fn a_second_provider_of_a_served_name_is_refused_and_the_table_is_unchanged() {
    let mut table = HookTable::new();
    table
        .register(provider(
            "first",
            &["HASH"],
            vec![entry("HASH.keccak256", constant_true)],
        ))
        .expect("registers");
    let before: Vec<String> = table.names().map(String::from).collect();
    let refused = table.register(provider(
        "second",
        &["HASH", "MY"],
        vec![
            entry("MY.fresh", not_applicable),
            entry("HASH.keccak256", not_applicable),
        ],
    ));
    assert_eq!(
        refused,
        Err(TableError::NameCollision {
            name: "HASH.keccak256".into(),
            registered: "first".into(),
            refused: "second".into(),
        })
    );
    assert_eq!(table.names().map(String::from).collect::<Vec<_>>(), before);
    assert!(table.lookup("MY.fresh").is_none());
    assert!(!table.serves_namespace("MY"));
    assert_eq!(table.providers().count(), 1);
}

#[test]
fn an_alias_colliding_with_a_registered_name_is_refused() {
    let mut table = HookTable::new();
    table
        .register(provider(
            "first",
            &["HASH"],
            vec![entry("HASH.keccak256", constant_true)],
        ))
        .expect("registers");
    let refused = table.register(provider(
        "second",
        &["KRYPTO", "HASH"],
        vec![FnEntry::new(
            Entry::new("KRYPTO.keccak256", vec![sort(Bytes)], sort(Str)).alias("HASH.keccak256"),
            not_applicable,
        )],
    ));
    assert!(matches!(
        refused,
        Err(TableError::NameCollision { name, .. }) if name == "HASH.keccak256"
    ));
}

#[test]
fn two_providers_of_one_namespace_with_distinct_names_coexist() {
    let mut table = HookTable::new();
    for (provider_name, hook) in [("a", "MY.f"), ("b", "MY.g")] {
        table
            .register(provider(
                provider_name,
                &["MY"],
                vec![entry(hook, constant_true)],
            ))
            .expect("distinct names register");
    }
    assert_eq!(table.names().collect::<Vec<_>>(), ["MY.f", "MY.g"]);
}

#[test]
fn a_reserved_namespace_is_refused() {
    let mut table = HookTable::with_reserved_namespaces(["INT", "BOOL"]);
    let refused = table.register(provider(
        "p",
        &["INT"],
        vec![entry("INT.add", constant_true)],
    ));
    assert_eq!(
        refused,
        Err(TableError::ReservedNamespace {
            provider: "p".into(),
            namespace: "INT".into(),
        })
    );
    assert!(table.is_empty());
}

#[test]
fn a_malformed_manifest_is_refused_at_registration() {
    struct Unchecked(crate::Manifest);
    impl HookProvider for Unchecked {
        fn manifest(&self) -> &crate::Manifest {
            &self.0
        }
        fn evaluate(
            &self,
            _: EntryIndex,
            _: &[Reading],
            _: &mut dyn StopPoll,
        ) -> Result<Outcome, Stopped> {
            Ok(Outcome::NotApplicable)
        }
    }
    let mut table = HookTable::new();
    let refused = table.register(Arc::new(Unchecked(crate::Manifest {
        provider: "p".into(),
        namespaces: vec!["MY".into()],
        entries: vec![Entry::new("OTHER.f", vec![], sort(Int))],
    })));
    assert_eq!(
        refused,
        Err(TableError::Manifest {
            provider: "p".into(),
            error: ManifestError::NameOutsideNamespaces {
                name: "OTHER.f".into()
            },
        })
    );
    assert!(table.is_empty());
}

fn defect(entry: Entry) -> Result<(), ManifestError> {
    FnProvider::new("p", ["MY"], [FnEntry::new(entry, not_applicable)]).map(|_| ())
}

fn entry_defect(entry: Entry) -> EntryDefect {
    match defect(entry) {
        Err(ManifestError::Entry { defect, .. }) => defect,
        other => panic!("expected an entry defect, got {other:?}"),
    }
}

#[test]
fn manifests_are_validated() {
    assert_eq!(
        defect(Entry::new("MY", vec![], sort(Int))),
        Err(ManifestError::NameOutsideNamespaces { name: "MY".into() })
    );
    assert_eq!(
        FnProvider::new(
            "p",
            ["MY"],
            [
                entry("MY.f", not_applicable),
                FnEntry::new(
                    Entry::new("MY.g", vec![], sort(Int)).alias("MY.f"),
                    not_applicable
                ),
            ],
        )
        .map(|_| ()),
        Err(ManifestError::DuplicateName("MY.f".into()))
    );
    assert_eq!(
        FnProvider::new("p", ["MY.X"], [entry("MY.f", not_applicable)]).map(|_| ()),
        Err(ManifestError::MalformedNamespace("MY.X".into()))
    );
}

#[test]
fn entries_are_validated() {
    let point = || Entry::new("MY.f", vec![c(0)], sort(Bool)).requirement(g1());
    assert_eq!(
        entry_defect(Entry::new("MY.f", vec![c(0)], sort(Bool))),
        EntryDefect::UnknownRequirement(RequirementIndex(0))
    );
    assert_eq!(
        entry_defect(Entry::new(
            "MY.f",
            vec![Kind::List(Box::new(c(1)))],
            sort(Bool)
        )),
        EntryDefect::UnknownRequirement(RequirementIndex(1))
    );
    assert_eq!(entry_defect(point()), EntryDefect::MissingMismatchOutcome);
    // A list parameter never reads `Mismatch` at the top level, so no outcome is declared for it.
    assert_eq!(
        entry_defect(
            Entry::new("MY.f", vec![Kind::List(Box::new(c(0)))], sort(Bool))
                .requirement(g1())
                .on_mismatch(Outcome::Value(Value::Bool(false)))
        ),
        EntryDefect::UnusedMismatchOutcome
    );
    assert_eq!(
        entry_defect(
            Entry::new("MY.f", vec![sort(Int)], sort(Bool))
                .on_mismatch(Outcome::Value(Value::Bool(false)))
        ),
        EntryDefect::UnusedMismatchOutcome
    );
    assert_eq!(
        entry_defect(point().on_mismatch(Outcome::Value(Value::Int(BigInt::from(0))))),
        EntryDefect::ValueOfAnotherKind
    );
    assert_eq!(
        entry_defect(
            point()
                .on_mismatch(undescribed(Alternative::Argument(1)))
                .chosen(ChosenClass::OutsideDomain)
        ),
        EntryDefect::ArgumentOutOfRange(1)
    );
    assert_eq!(
        entry_defect(point().on_mismatch(undescribed(Alternative::Argument(0)))),
        EntryDefect::UndeclaredClass(ChosenClass::OutsideDomain)
    );
    assert_eq!(
        entry_defect(
            point()
                .on_mismatch(Outcome::Undefined(Undefinedness::Stated))
                .definedness(Definedness::OnEveryArgument)
        ),
        EntryDefect::MismatchContradictsDefinedness
    );
    assert_eq!(
        defect(
            point()
                .on_mismatch(Outcome::Value(Value::Bool(false)))
                .definedness(Definedness::OnEveryArgument)
        ),
        Ok(())
    );
}

#[test]
fn a_fn_provider_evaluates_by_entry_index_and_fails_outside_it() {
    let provider = FnProvider::new(
        "p",
        ["MY"],
        [entry("MY.f", not_applicable), entry("MY.g", constant_true)],
    )
    .expect("valid");
    let mut poll = NeverStop;
    assert_eq!(
        provider.evaluate(EntryIndex(1), &[], &mut poll),
        Ok(Outcome::Value(Value::Bool(true)))
    );
    assert_eq!(
        provider.evaluate(EntryIndex(0), &[], &mut poll),
        Ok(Outcome::NotApplicable)
    );
    assert!(matches!(
        provider.evaluate(EntryIndex(2), &[], &mut poll),
        Ok(Outcome::Failed(_))
    ));
}

/// Stops at its `limit`-th check, counting every check.
struct Bounded {
    checks: usize,
    limit: usize,
}

impl StopPoll for Bounded {
    fn check(&mut self) -> Result<(), Stopped> {
        self.checks += 1;
        if self.checks >= self.limit {
            Err(Stopped::raised())
        } else {
            Ok(())
        }
    }
    fn exhausted(&mut self, _resource: Exhausted) -> Stopped {
        Stopped::raised()
    }
}

#[test]
fn a_stop_is_returned_through_the_table_and_polls_are_counted() {
    let mut table = HookTable::new();
    table
        .register(provider(
            "p",
            &["MY"],
            vec![entry("MY.count", polls_per_reading)],
        ))
        .expect("registers");
    let served = table.lookup("MY.count").expect("served");
    let readings = vec![Reading::Opaque; 3];
    let mut unbounded = Bounded {
        checks: 0,
        limit: usize::MAX,
    };
    assert_eq!(
        served.evaluate(&readings, &mut unbounded),
        Ok(Outcome::Value(Value::Int(BigInt::from(3))))
    );
    assert_eq!(unbounded.checks, 3);
    let mut bounded = Bounded {
        checks: 0,
        limit: 2,
    };
    assert_eq!(
        served.evaluate(&readings, &mut bounded),
        Err(Stopped::raised())
    );
    assert_eq!(bounded.checks, 2);
}

#[test]
fn values_conform_to_their_kinds() {
    let requirements = [g1(), g2()];
    let point = |requirement: usize, fields: Vec<Value>| Value::Constructed {
        requirement: RequirementIndex(requirement),
        fields,
    };
    let int = |value: i64| Value::Int(BigInt::from(value));
    assert!(point(0, vec![int(1), int(2)]).conforms(&c(0), &requirements));
    assert!(point(1, vec![int(1), int(2), int(3), int(4)]).conforms(&c(1), &requirements));
    assert!(!point(0, vec![int(1), int(2)]).conforms(&c(1), &requirements));
    assert!(!point(0, vec![int(1)]).conforms(&c(0), &requirements));
    assert!(!point(0, vec![int(1), Value::Bool(true)]).conforms(&c(0), &requirements));
    assert!(!point(2, vec![]).conforms(&c(2), &requirements));
    assert!(Value::Bytes(vec![1]).conforms(&sort(Bytes), &requirements));
    assert!(!Value::Bytes(vec![1]).conforms(&sort(Str), &requirements));
    let list = Kind::List(Box::new(c(0)));
    assert!(Value::List(vec![point(0, vec![int(0), int(0)])]).conforms(&list, &requirements));
    assert!(!Value::List(vec![int(0)]).conforms(&list, &requirements));
    assert!(Value::List(vec![]).conforms(&list, &requirements));
}

#[test]
fn readings_take_the_forms_their_kinds_admit() {
    let requirements = [g1()];
    let list = Kind::List(Box::new(c(0)));
    // `Mismatch` only at a constructor requirement, top-level or as an element.
    assert!(Reading::Mismatch.conforms(&c(0), &requirements));
    assert!(!Reading::Mismatch.conforms(&sort(Int), &requirements));
    assert!(!Reading::Mismatch.conforms(&list, &requirements));
    assert!(
        Reading::List(ListReading {
            elements: vec![Reading::Mismatch, Reading::Opaque],
            complete: false,
        })
        .conforms(&list, &requirements)
    );
    // `Opaque` everywhere.
    for kind in [sort(Int), c(0), list.clone()] {
        assert!(Reading::Opaque.conforms(&kind, &requirements));
    }
    // A list arrives element-wise, never as a list value.
    assert!(!Reading::Value(Value::List(vec![])).conforms(&list, &requirements));
    assert!(
        !Reading::List(ListReading {
            elements: vec![],
            complete: true,
        })
        .conforms(&c(0), &requirements)
    );
}

#[test]
fn a_list_reading_is_ground_only_when_complete_and_all_values() {
    let one = Value::Int(BigInt::from(1));
    let ground = ListReading {
        elements: vec![Reading::Value(one.clone())],
        complete: true,
    };
    assert_eq!(ground.values(), Some(vec![&one]));
    let unseen_tail = ListReading {
        complete: false,
        ..ground.clone()
    };
    assert_eq!(unseen_tail.values(), None);
    let opaque_element = ListReading {
        elements: vec![Reading::Value(one), Reading::Opaque],
        complete: true,
    };
    assert_eq!(opaque_element.values(), None);
    assert_eq!(
        ListReading {
            elements: vec![],
            complete: true
        }
        .values(),
        Some(vec![])
    );
}

#[test]
fn outcomes_carry_their_class_and_alternatives() {
    let chosen = Outcome::Chosen {
        value: Value::Bytes(vec![]),
        class: ChosenClass::OutsideDomain,
        alternatives: vec![Alternative::Value(Value::Bytes(vec![0]))],
    };
    assert_eq!(chosen.chosen_class(), Some(ChosenClass::OutsideDomain));
    assert_eq!(
        chosen.alternatives(),
        [Alternative::Value(Value::Bytes(vec![0]))]
    );
    let bottom = undescribed(Alternative::Argument(0));
    assert_eq!(bottom.chosen_class(), Some(ChosenClass::OutsideDomain));
    assert_eq!(bottom.alternatives(), [Alternative::Argument(0)]);
    for determined in [
        Outcome::Value(Value::Bool(true)),
        Outcome::Undefined(Undefinedness::Stated),
        Outcome::NotApplicable,
        Outcome::Failed("trap".into()),
    ] {
        assert_eq!(determined.chosen_class(), None);
        assert!(determined.alternatives().is_empty());
    }
    assert_eq!(ChosenClass::OutsideDomain.name(), "outside-domain");
}

/// The KRYPTO provider's manifest has exactly the mapping's entries, in order: the spec in this
/// file is the one the provider implements, not a copy of it. The provider links this crate's
/// library, a different crate instance from this test's, so the entries are compared by their
/// `Debug` form, which prints every field.
#[test]
fn the_krypto_provider_serves_the_mapping_entries() {
    use k_rust_hooks_krypto::k_rust_hooks::HookProvider as _;
    let provider = k_rust_hooks_krypto::provider();
    let spec: Vec<Entry> = krypto_entries().into_iter().map(|e| e.entry).collect();
    assert_eq!(
        format!("{:#?}", provider.manifest().entries),
        format!("{spec:#?}")
    );
}
