//! The mirror-drift test: every mirror type of krs-hooks maps onto k-rust-hooks' type and back.
//!
//! The forward maps (`super`) match every mirror variant and destructure every mirror struct;
//! the backward maps here match every interface variant and destructure every interface struct,
//! with no `..`. So a variant or a field added on either side fails to compile here or in
//! `super`, and the round trips below fail for a variant mapped to another. The one exception
//! is `ChosenClass`, which k-rust-hooks declares `#[non_exhaustive]`: its backward map needs a
//! wildcard arm, so a class added there fails only `every_interface_class` (once listed).

use super::k_rust_hooks as interface;
use super::{
    arity, chosen, chosen_class, defined, definedness, entry, kind, partial, provider, read,
    requirement, sort,
};
use crate::{
    Alternative, BuiltinSort, ChosenClass, ConstructorRequirement, Definedness, HookEntry,
    HookEntryDefect, HookOutcome, HookPackage, HookSignature, Kind, RequirementIndex,
};
use interface::num_bigint::BigInt;
use interface::{ListReading, NeverStop, Outcome, Reading, Undefinedness, Value};

fn sort_back(sort: interface::BuiltinSort) -> BuiltinSort {
    match sort {
        interface::BuiltinSort::Int => BuiltinSort::Int,
        interface::BuiltinSort::Bool => BuiltinSort::Bool,
        interface::BuiltinSort::Bytes => BuiltinSort::Bytes,
        interface::BuiltinSort::String => BuiltinSort::String,
    }
}

fn kind_back(kind: &interface::Kind) -> Kind {
    match kind {
        interface::Kind::Sort(builtin) => Kind::Sort(sort_back(*builtin)),
        interface::Kind::Constructor(interface::RequirementIndex(index)) => {
            Kind::Constructor(RequirementIndex(*index))
        }
        interface::Kind::List(element) => Kind::List(Box::new(kind_back(element))),
    }
}

fn requirement_back(requirement: &interface::ConstructorRequirement) -> (String, Vec<BuiltinSort>) {
    let interface::ConstructorRequirement { sort, fields } = requirement;
    (
        sort.clone(),
        fields.iter().copied().map(sort_back).collect(),
    )
}

fn definedness_back(definedness: interface::Definedness) -> Definedness {
    match definedness {
        interface::Definedness::OnEveryArgument => Definedness::OnEveryArgument,
        interface::Definedness::Partial => Definedness::Partial,
    }
}

fn class_back(class: interface::ChosenClass) -> ChosenClass {
    match class {
        interface::ChosenClass::OutsideDomain => ChosenClass::OutsideDomain,
        // `#[non_exhaustive]` upstream: a class k-rust-hooks adds lands here.
        other => panic!("krs-hooks mirrors no chosen class `{}`", other.name()),
    }
}

/// Every mirror sort. The match fails to compile when a sort is added; add it to the list too.
fn every_sort() -> Vec<BuiltinSort> {
    let every = vec![
        BuiltinSort::Int,
        BuiltinSort::Bool,
        BuiltinSort::Bytes,
        BuiltinSort::String,
    ];
    for sort in &every {
        match sort {
            BuiltinSort::Int | BuiltinSort::Bool | BuiltinSort::Bytes | BuiltinSort::String => {}
        }
    }
    every
}

fn every_interface_sort() -> Vec<interface::BuiltinSort> {
    let every = vec![
        interface::BuiltinSort::Int,
        interface::BuiltinSort::Bool,
        interface::BuiltinSort::Bytes,
        interface::BuiltinSort::String,
    ];
    for sort in &every {
        match sort {
            interface::BuiltinSort::Int
            | interface::BuiltinSort::Bool
            | interface::BuiltinSort::Bytes
            | interface::BuiltinSort::String => {}
        }
    }
    every
}

fn every_definedness() -> Vec<Definedness> {
    let every = vec![Definedness::OnEveryArgument, Definedness::Partial];
    for definedness in &every {
        match definedness {
            Definedness::OnEveryArgument | Definedness::Partial => {}
        }
    }
    every
}

fn every_interface_definedness() -> Vec<interface::Definedness> {
    let every = vec![
        interface::Definedness::OnEveryArgument,
        interface::Definedness::Partial,
    ];
    for definedness in &every {
        match definedness {
            interface::Definedness::OnEveryArgument | interface::Definedness::Partial => {}
        }
    }
    every
}

fn every_class() -> Vec<ChosenClass> {
    let every = vec![ChosenClass::OutsideDomain];
    for class in &every {
        match class {
            ChosenClass::OutsideDomain => {}
        }
    }
    every
}

/// k-rust-hooks' classes, as far as an exhaustive match outside that crate can see them.
fn every_interface_class() -> Vec<interface::ChosenClass> {
    vec![interface::ChosenClass::OutsideDomain]
}

/// A kind of every variant, nested.
fn every_kind() -> Vec<Kind> {
    let mut every: Vec<Kind> = every_sort().into_iter().map(Kind::Sort).collect();
    every.push(Kind::Constructor(RequirementIndex(1)));
    every.push(Kind::List(Box::new(Kind::List(Box::new(
        Kind::Constructor(RequirementIndex(0)),
    )))));
    for kind in &every {
        match kind {
            Kind::Sort(_) | Kind::Constructor(_) | Kind::List(_) => {}
        }
    }
    every
}

#[test]
fn every_mirror_type_maps_onto_the_interface_and_back() {
    for builtin in every_sort() {
        assert_eq!(sort_back(sort(builtin)), builtin);
    }
    for builtin in every_interface_sort() {
        assert_eq!(sort(sort_back(builtin)), builtin);
    }
    for value in every_definedness() {
        assert_eq!(definedness_back(definedness(value)), value);
    }
    for value in every_interface_definedness() {
        assert_eq!(definedness(definedness_back(value)), value);
    }
    for class in every_class() {
        assert_eq!(class_back(chosen_class(class)), class);
    }
    for class in every_interface_class() {
        assert_eq!(chosen_class(class_back(class)), class);
    }
    for value in every_kind() {
        assert_eq!(kind_back(&kind(&value)), value);
        assert_eq!(kind(&kind_back(&kind(&value))), kind(&value));
    }
    let mirror = ConstructorRequirement {
        sort: "G1Point",
        fields: every_sort(),
    };
    assert_eq!(
        requirement_back(&requirement(&mirror)),
        ("G1Point".to_owned(), every_sort())
    );
}

fn signature() -> HookSignature {
    HookSignature {
        requirements: vec![
            ConstructorRequirement {
                sort: "G1Point",
                fields: vec![BuiltinSort::Int, BuiltinSort::Int],
            },
            ConstructorRequirement {
                sort: "Pair",
                fields: vec![BuiltinSort::Bytes, BuiltinSort::Bool],
            },
        ],
        parameters: every_kind(),
        result: Kind::List(Box::new(Kind::Sort(BuiltinSort::String))),
        definedness: Definedness::Partial,
        chosen_classes: every_class(),
    }
}

#[test]
fn an_entry_carries_every_part_of_the_signature_and_no_more() {
    let interface::Entry {
        name,
        aliases,
        requirements,
        parameters,
        result,
        definedness,
        mismatch,
        chosen_classes,
    } = entry("MYHOOKS", "f", &signature());
    let mirror = signature();
    assert_eq!(name, "MYHOOKS.f");
    // A descriptor has neither: they are the serving module's, not the signature's.
    assert!(aliases.is_empty());
    assert_eq!(mismatch, None);
    assert_eq!(
        requirements
            .iter()
            .map(requirement_back)
            .collect::<Vec<_>>(),
        mirror
            .requirements
            .iter()
            .map(|requirement| (requirement.sort.to_owned(), requirement.fields.clone()))
            .collect::<Vec<_>>()
    );
    assert_eq!(
        parameters.iter().map(kind_back).collect::<Vec<_>>(),
        mirror.parameters
    );
    assert_eq!(kind_back(&result), mirror.result);
    assert_eq!(definedness_back(definedness), mirror.definedness);
    assert_eq!(
        chosen_classes
            .into_iter()
            .map(class_back)
            .collect::<Vec<_>>(),
        mirror.chosen_classes
    );
}

fn bytes(value: &[u8]) -> Reading {
    Reading::Value(Value::Bytes(value.to_vec()))
}

#[test]
fn a_reading_gives_its_argument_or_the_outcome_without_one() {
    assert_eq!(read::<&[u8]>("f", 0, &bytes(b"ab")), Ok(&b"ab"[..]));
    assert_eq!(read::<Vec<u8>>("f", 0, &bytes(b"ab")), Ok(b"ab".to_vec()));
    let int = Reading::Value(Value::Int(BigInt::from(7)));
    assert_eq!(read::<BigInt>("f", 0, &int), Ok(BigInt::from(7)));
    assert_eq!(
        read::<String>("f", 0, &Reading::Value(Value::String("s".into()))),
        Ok("s".to_owned())
    );
    assert_eq!(
        read::<bool>("f", 0, &Reading::Value(Value::Bool(true))),
        Ok(true)
    );
    assert_eq!(
        read::<bool>("f", 0, &Reading::Opaque),
        Err(Outcome::NotApplicable)
    );
    assert_eq!(
        read::<bool>("f", 1, &int),
        Err(Outcome::Failed(
            "f: argument 1 is not a reading of its parameter's kind".into()
        ))
    );
    let list = |complete, elements| Reading::List(ListReading { elements, complete });
    assert_eq!(
        read::<Vec<&[u8]>>("f", 0, &list(true, vec![bytes(b"a"), bytes(b"")])),
        Ok(vec![&b"a"[..], &b""[..]])
    );
    assert_eq!(
        read::<Vec<Vec<u8>>>("f", 0, &list(false, vec![bytes(b"a")])),
        Err(Outcome::NotApplicable)
    );
    assert_eq!(
        read::<Vec<Vec<u8>>>("f", 0, &list(true, vec![Reading::Opaque])),
        Err(Outcome::NotApplicable)
    );
    // `Vec<u8>` is `Bytes`, never a list.
    assert!(matches!(
        read::<Vec<u8>>("f", 0, &list(true, Vec::new())),
        Err(Outcome::Failed(_))
    ));
}

#[test]
fn a_result_gives_its_outcome() {
    assert_eq!(defined(true), Outcome::Value(Value::Bool(true)));
    assert_eq!(
        defined(vec![vec![1_u8], vec![]]),
        Outcome::Value(Value::List(vec![
            Value::Bytes(vec![1]),
            Value::Bytes(Vec::new())
        ]))
    );
    assert_eq!(
        partial::<String>(None),
        Outcome::Undefined(Undefinedness::Stated)
    );
    assert_eq!(
        partial(Some(BigInt::from(-1))),
        Outcome::Value(Value::Int(BigInt::from(-1)))
    );
    assert_eq!(
        chosen(
            "f",
            2,
            HookOutcome::Chosen {
                value: false,
                class: ChosenClass::OutsideDomain,
                alternatives: vec![Alternative::Value(true), Alternative::Argument(1)],
            }
        ),
        Outcome::Chosen {
            value: Value::Bool(false),
            class: interface::ChosenClass::OutsideDomain,
            alternatives: vec![
                interface::Alternative::Value(Value::Bool(true)),
                interface::Alternative::Argument(1),
            ],
        }
    );
    assert_eq!(
        chosen::<bool>(
            "f",
            2,
            HookOutcome::Undescribed {
                alternatives: vec![Alternative::Argument(2)]
            }
        ),
        Outcome::Failed("f: an alternative names argument 2 of 2".into())
    );
    assert_eq!(
        chosen::<bool>(
            "f",
            0,
            HookOutcome::Undescribed {
                alternatives: vec![]
            }
        ),
        Outcome::Undefined(Undefinedness::Undescribed {
            alternatives: Vec::new()
        })
    );
    assert_eq!(
        chosen::<bool>("f", 0, HookOutcome::Undefined),
        Outcome::Undefined(Undefinedness::Stated)
    );
    assert_eq!(
        arity("f", 2, 1),
        Outcome::Failed("f: 1 readings for 2 parameters".into())
    );
}

/// The shape `#[k::hook_fn]` emits, written by hand.
struct Swap;

impl super::HookModuleFn for Swap {
    const NAME: &'static str = "swap";

    fn signature() -> HookSignature {
        HookSignature {
            requirements: Vec::new(),
            parameters: vec![Kind::Sort(BuiltinSort::Bytes)],
            result: Kind::Sort(BuiltinSort::Bytes),
            definedness: Definedness::OnEveryArgument,
            chosen_classes: Vec::new(),
        }
    }

    fn evaluate(
        readings: &[Reading],
        _poll: &mut dyn interface::StopPoll,
    ) -> Result<Outcome, interface::Stopped> {
        Ok(super::evaluate(|| {
            let [argument] = readings else {
                return Err(arity(Self::NAME, 1, readings.len()));
            };
            let bytes: &[u8] = read(Self::NAME, 0, argument)?;
            Ok(defined(bytes.iter().rev().copied().collect::<Vec<u8>>()))
        }))
    }
}

#[test]
fn a_provider_serves_the_listed_entries() {
    use interface::HookProvider;
    let provider = provider(
        "my_hooks",
        "MYHOOKS",
        [<Swap as super::HookModuleFn>::fn_entry],
    );
    let manifest = provider.manifest();
    assert_eq!(manifest.namespaces, ["MYHOOKS"]);
    assert_eq!(manifest.entries[0].name, "MYHOOKS.swap");
    assert_eq!(
        provider.evaluate(interface::EntryIndex(0), &[bytes(b"ab")], &mut NeverStop),
        Ok(Outcome::Value(Value::Bytes(b"ba".to_vec())))
    );
    assert_eq!(
        provider.evaluate(interface::EntryIndex(0), &[], &mut NeverStop),
        Ok(Outcome::Failed("swap: 0 readings for 1 parameters".into()))
    );
}

fn hook_entry(name: &'static str, signature: HookSignature) -> HookEntry {
    HookEntry {
        name,
        signature,
        package: HookPackage {
            name: "my-hooks",
            version: "0.1.0",
            manifest_dir: "/my-hooks",
        },
        rust_path: "my_hooks::f",
    }
}

#[test]
fn an_entry_is_validated_where_its_types_cannot_check_it() {
    assert_eq!(hook_entry("f", signature()).validate(), Ok(()));
    assert_eq!(
        hook_entry("", signature()).validate(),
        Err(HookEntryDefect::EmptyName)
    );
    assert_eq!(
        hook_entry("NS.f", signature()).validate(),
        Err(HookEntryDefect::QualifiedName)
    );
    let mut nested = signature();
    nested.result = Kind::List(Box::new(Kind::Constructor(RequirementIndex(2))));
    assert_eq!(
        hook_entry("f", nested).validate(),
        Err(HookEntryDefect::UnknownRequirement(RequirementIndex(2)))
    );
}
