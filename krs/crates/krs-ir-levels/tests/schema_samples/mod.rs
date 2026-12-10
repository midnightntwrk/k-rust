//! Exhaustive typed examples for serde-reflection unsupported shapes.
use krs_ir::measure::*;
use krs_ir::wire::*;
use krs_ir::*;
use krs_ir_levels::*;
use serde::{Serialize, de::DeserializeOwned};
use std::collections::{BTreeMap, BTreeSet};

trait Sample: Sized {
    fn samples() -> Vec<Self>;
    fn first() -> Self {
        Self::samples().into_iter().next().unwrap()
    }
}
fn sample<T: Sample>() -> T {
    T::first()
}
fn sample_origin(key: &str) -> NodeOrigin {
    NodeOrigin::new(SourceMapKey::new(key).unwrap(), sample::<OriginStack>())
}
fn checked_samples<T>(
    values: Vec<T>,
    count: usize,
    name: &str,
    variant_index: impl Fn(&T) -> usize,
) -> Vec<T> {
    let mut seen = vec![false; count];
    for value in &values {
        seen[variant_index(value)] = true;
    }
    assert!(
        seen.into_iter().all(std::convert::identity),
        "{name} variant coverage"
    );
    values
}
macro_rules! sample_primitive {
    ($($ty:ty => $value:expr),* $(,)?) => {
        $(
            impl Sample for $ty {
                fn samples() -> Vec<Self> {
                    vec![$value]
                }
            }
        )*
    };
}
sample_primitive!(
    String => "sample".to_owned(),
    bool => true,
    u8 => 1,
    u16 => 1,
    u32 => 1,
    u64 => 1,
    usize => 1,
    i8 => 1,
    i16 => 1,
    i32 => 1,
    i64 => 1,
    f64 => 1.0,
);
impl<T: Sample> Sample for Option<T> {
    fn samples() -> Vec<Self> {
        vec![Some(sample::<T>())]
    }
}
impl<T: Sample> Sample for Vec<T> {
    fn samples() -> Vec<Self> {
        vec![vec![sample::<T>()]]
    }
}
impl<T: Sample> Sample for Box<T> {
    fn samples() -> Vec<Self> {
        vec![Box::new(sample::<T>())]
    }
}
impl<T: Sample + Ord> Sample for BTreeSet<T> {
    fn samples() -> Vec<Self> {
        vec![BTreeSet::from([sample::<T>()])]
    }
}
impl<K: Sample + Ord, V: Sample> Sample for BTreeMap<K, V> {
    fn samples() -> Vec<Self> {
        vec![BTreeMap::from([(sample::<K>(), sample::<V>())])]
    }
}
impl<A: Sample, B: Sample> Sample for (A, B) {
    fn samples() -> Vec<Self> {
        vec![(sample::<A>(), sample::<B>())]
    }
}
impl<A: Sample, B: Sample, C: Sample> Sample for (A, B, C) {
    fn samples() -> Vec<Self> {
        vec![(sample::<A>(), sample::<B>(), sample::<C>())]
    }
}
impl Sample for std::path::PathBuf {
    fn samples() -> Vec<Self> {
        vec!["src/lib.rs".into()]
    }
}

impl Sample for BuiltinOperation {
    fn samples() -> Vec<Self> {
        vec![Self::IntAdd]
    }
}
impl Sample for BuiltinOperator {
    fn samples() -> Vec<Self> {
        vec![Self::Add]
    }
}
impl Sample for krs_ir::ListNotation {
    fn samples() -> Vec<Self> {
        vec![Self::Cons]
    }
}
impl Sample for krs_ir::CollectionMethod {
    fn samples() -> Vec<Self> {
        vec![Self::Index]
    }
}
impl Sample for BuiltinSort {
    fn samples() -> Vec<Self> {
        vec![Self::KSequence]
    }
}
impl Sample for CellCollectionType {
    fn samples() -> Vec<Self> {
        vec![Self::Map, Self::List, Self::Set]
    }
}
impl Sample for CellMultiplicity {
    fn samples() -> Vec<Self> {
        vec![Self::Star, Self::Optional]
    }
}
impl Sample for InstanceOrdering {
    fn samples() -> Vec<Self> {
        vec![Self::Unordered, Self::List]
    }
}
impl Sample for InstanceDelimiter {
    fn samples() -> Vec<Self> {
        vec![Self::Brace, Self::Bracket]
    }
}
impl Sample for DescriptorCellInitial {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
        }]
    }
}
impl Sample for DescriptorInitializerAbsent {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
        }]
    }
}
impl Sample for ProtocolInstanceRest {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Exact,
                Self::Open,
                Self::Update {
                    label: sample::<String>(),
                },
            ],
            3,
            "ProtocolInstanceRest",
            |value| match value {
                Self::Exact => 0,
                Self::Open => 1,
                Self::Update { .. } => 2,
            },
        )
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolRuleInstanceField<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            field: sample::<String>(),
            value: ProtocolRuleStateTerm::Term(sample::<T>()),
        }]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolRuleInstance<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            label: Some(sample::<String>()),
            head: Some(sample::<T>()),
            fields: sample::<Vec<ProtocolRuleInstanceField<T>>>(),
            rest: sample::<ProtocolInstanceRest>(),
        }]
    }
}
impl Sample for ProtocolRecordRest {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![Self::Exact, Self::Open],
            2,
            "ProtocolRecordRest",
            |value| match value {
                Self::Exact => 0,
                Self::Open => 1,
            },
        )
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolRuleRecord<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            head: sample::<T>(),
            fields: sample::<Vec<ProtocolRuleInstanceField<T>>>(),
            rest: ProtocolRecordRest::Open,
        }]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolRuleInstances<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            delimiter: sample::<InstanceDelimiter>(),
            front: sample::<Vec<ProtocolRuleInstance<T>>>(),
            rest: sample::<ProtocolRuleFrame>(),
            back: sample::<Vec<ProtocolRuleInstance<T>>>(),
        }]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for Presence<T> {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Present {
                    term: sample::<T>(),
                },
                Self::Absent,
            ],
            2,
            "Presence",
            |value| match value {
                Self::Present { .. } => 0,
                Self::Absent => 1,
            },
        )
    }
}
impl Sample for CellClauseKind {
    fn samples() -> Vec<Self> {
        vec![Self::Content, Self::Whole]
    }
}
impl Sample for CellStream {
    fn samples() -> Vec<Self> {
        vec![Self::Stdin]
    }
}
impl Sample for DescriptorCellStream {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            value: sample::<CellStream>(),
        }]
    }
}
impl Sample for DescriptorCellExit {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
        }]
    }
}
impl Sample for DescriptorCellUnobservable {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
        }]
    }
}
impl Sample for CellWrapper {
    fn samples() -> Vec<Self> {
        vec![Self::Cell]
    }
}
impl Sample for ClaimModality {
    fn samples() -> Vec<Self> {
        vec![Self::AllPaths]
    }
}
impl Sample for HeadRuleComputationCell {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            name: sample::<String>(),
            result_key: Some(sample::<ProvenanceKey>()),
        }]
    }
}
impl Sample for DescriptorComputationCell {
    fn samples() -> Vec<Self> {
        vec![Self {
            cell: sample::<DescriptorCellIdentity>(),
            key: Some(sample::<ProvenanceKey>()),
            result_key: Some(sample::<ProvenanceKey>()),
        }]
    }
}
impl Sample for HeadRuleClaim {
    fn samples() -> Vec<Self> {
        vec![Self {
            modality_key: sample::<ProvenanceKey>(),
            modality: sample::<ClaimModality>(),
            circularity_key: Some(sample::<ProvenanceKey>()),
            trusted_key: Some(sample::<ProvenanceKey>()),
            pattern: Some(sample::<PatternDecl>()),
        }]
    }
}
impl Sample for PatternDecl {
    fn samples() -> Vec<Self> {
        vec![
            Self {
                id: "dispatch-request".to_owned(),
                name: "dispatch_request".to_owned(),
                step: 2,
                unless: true,
                binders: vec!["before".to_owned()],
                note: Some("a note".to_owned()),
                programs: Some(vec!["scheduled/dispatch-request".to_owned()]),
                expect: None,
            },
            Self {
                id: "never".to_owned(),
                name: "never".to_owned(),
                step: 1,
                unless: false,
                binders: Vec::new(),
                note: None,
                programs: None,
                expect: Some(sample::<PatternExpect>()),
            },
        ]
    }
}
impl Sample for PatternExpect {
    fn samples() -> Vec<Self> {
        vec![Self::No]
    }
}
impl Sample for CollectorMeasureDocument {
    fn samples() -> Vec<Self> {
        vec![Self {
            schema: sample::<String>(),
            started_unix_seconds: sample::<f64>(),
            spans: sample::<Vec<Span>>(),
            counters: sample::<BTreeMap<String, u64>>(),
        }]
    }
}
impl Sample for CollectorPathProbe {
    fn samples() -> Vec<Self> {
        vec![Self {
            path: sample::<std::path::PathBuf>(),
            canonical: sample::<Option<std::path::PathBuf>>(),
            is_file: sample::<bool>(),
        }]
    }
}
impl Sample for CollectorWorkspaceDependencyCheck {
    fn samples() -> Vec<Self> {
        vec![Self {
            manifest: sample::<std::path::PathBuf>(),
            member_manifest: sample::<Option<std::path::PathBuf>>(),
            key: sample::<String>(),
            package: sample::<Option<String>>(),
        }]
    }
}
impl Sample for CollectorReadSet {
    fn samples() -> Vec<Self> {
        vec![Self {
            files: sample::<Vec<(std::path::PathBuf, String)>>(),
            probes: sample::<Vec<CollectorPathProbe>>(),
            workspace_dependencies: sample::<Vec<CollectorWorkspaceDependencyCheck>>(),
        }]
    }
}
impl Sample for CountersDocument {
    fn samples() -> Vec<Self> {
        vec![Self {
            schema: sample::<String>(),
            command: sample::<String>(),
            status: sample::<String>(),
            counters: sample::<BTreeMap<String, u64>>(),
        }]
    }
}
impl<S: Sample + Clone + Serialize + DeserializeOwned> Sample for GeneratedOperation<S> {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::SortPredicate(sample::<S>()),
                Self::SortProjection(sample::<S>()),
                Self::TokenToString(sample::<S>()),
                Self::TokenFromString(sample::<S>()),
            ],
            4,
            "GeneratedOperation",
            |value| match value {
                Self::SortPredicate(..) => 0,
                Self::SortProjection(..) => 1,
                Self::TokenToString(..) => 2,
                Self::TokenFromString(..) => 3,
            },
        )
    }
}
impl Sample for SortTestKind {
    fn samples() -> Vec<Self> {
        vec![Self::Predicate, Self::Projection]
    }
}
impl Sample for DescriptorApplicationHeadClass {
    fn samples() -> Vec<Self> {
        vec![Self::Applied]
    }
}
impl Sample for DescriptorAssociativitySentence {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            associativity: sample::<GroupAssociativity>(),
            groups: sample::<Vec<DescriptorGroupReference>>(),
        }]
    }
}
impl Sample for DescriptorLexical {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            name: sample::<String>(),
            regex_key: sample::<ProvenanceKey>(),
            regex: sample::<String>(),
        }]
    }
}
impl Sample for DescriptorSpecModuleName {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            value: sample::<String>(),
        }]
    }
}
impl Sample for DescriptorModuleImport {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            path: sample::<String>(),
        }]
    }
}
impl Sample for DescriptorLayoutRegex {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            regex: sample::<String>(),
        }]
    }
}
impl Sample for DescriptorCellColor {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            value: sample::<String>(),
        }]
    }
}
impl Sample for DescriptorCellDeclarationReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            declaration: sample::<StableItemId>(),
        }]
    }
}
impl Sample for DescriptorCellIdentity {
    fn samples() -> Vec<Self> {
        vec![Self {
            owner: sample::<StableItemId>(),
            field: sample::<String>(),
        }]
    }
}
impl Sample for DescriptorCellMultiplicity {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            value: sample::<String>(),
        }]
    }
}
impl Sample for DescriptorCellName {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            value: sample::<String>(),
        }]
    }
}
impl Sample for DescriptorCellReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            cell: sample::<DescriptorCellIdentity>(),
        }]
    }
}
impl Sample for DescriptorCellType {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            value: DescriptorCellCollectionType::Map,
        }]
    }
}
impl Sample for DescriptorConfigurationReference {
    fn samples() -> Vec<Self> {
        vec![
            Self {
                key: sample::<ProvenanceKey>(),
                configuration: sample::<StableItemId>(),
                subject: None,
            },
            Self {
                key: sample::<ProvenanceKey>(),
                configuration: sample::<StableItemId>(),
                subject: Some(sample::<DescriptorSubject>()),
            },
        ]
    }
}
impl Sample for DescriptorSubject {
    fn samples() -> Vec<Self> {
        vec![Self::Group {
            declaration: sample::<StableItemId>(),
        }]
    }
}
impl Sample for DescriptorContextAliasReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            alias: sample::<StableItemId>(),
        }]
    }
}
impl Sample for DescriptorFieldReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            field: sample::<ProductionFieldId>(),
        }]
    }
}
impl Sample for DescriptorColorEntry {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            value: sample::<String>(),
        }]
    }
}
impl Sample for DescriptorGroupReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            group: sample::<ProductionGroupId>(),
        }]
    }
}
impl Sample for DescriptorKSequenceNotation {
    fn samples() -> Vec<Self> {
        vec![Self::Comma]
    }
}
impl Sample for DescriptorLexicalPrecedence {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            value: sample::<u32>(),
        }]
    }
}
impl Sample for DescriptorPrecedenceChain {
    fn samples() -> Vec<Self> {
        let first = sample::<DescriptorGroupReference>();
        let mut second = first.clone();
        second.group = ProductionGroupId::new("second").unwrap();
        second.key = ProvenanceKey::new(ProvenanceRole::PrecedenceGroupReference, 1);
        vec![Self::new(sample::<ProvenanceKey>(), vec![first, second]).unwrap()]
    }
}

impl Sample for DescriptorRuleLabel {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            name: sample::<String>(),
        }]
    }
}
impl Sample for DescriptorRulePriority {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            value: sample::<u32>(),
        }]
    }
}
impl Sample for DescriptorNondetGroup {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            name: sample::<String>(),
        }]
    }
}
impl Sample for DescriptorSkippedOperand {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            reason: sample::<String>(),
        }]
    }
}
impl Sample for SemanticNondetGroup {
    fn samples() -> Vec<Self> {
        vec![Self::new(sample::<NodeOrigin>(), sample::<String>())]
    }
}
impl Sample for DescriptorSimplification {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            priority: sample::<Option<DescriptorSimplificationPriority>>(),
            restriction: sample::<Option<DescriptorMatchRestriction>>(),
        }]
    }
}
impl Sample for DescriptorEquationAttributes {
    fn samples() -> Vec<Self> {
        vec![Self {
            restriction: sample::<DescriptorMatchRestriction>(),
        }]
    }
}
impl Sample for DescriptorMatchRestriction {
    fn samples() -> Vec<Self> {
        vec![Self {
            concrete: sample::<Option<DescriptorRestriction>>(),
            symbolic: sample::<Option<DescriptorRestriction>>(),
            smt_lemma: sample::<Option<ProvenanceKey>>(),
        }]
    }
}
impl Sample for DescriptorRestriction {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            variables: sample::<Vec<DescriptorRestrictionVariable>>(),
        }]
    }
}
impl Sample for DescriptorRestrictionVariable {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            name: sample::<String>(),
        }]
    }
}
impl Sample for IrMatchRestriction {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<Option<IrRestriction>>(),
            sample::<Option<IrRestriction>>(),
            sample::<Option<NodeOrigin>>(),
        )]
    }
}
impl Sample for IrRestriction {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<NodeOrigin>(),
            sample::<Vec<IrRestrictionVariable>>(),
        )]
    }
}
impl Sample for IrRestrictionVariable {
    fn samples() -> Vec<Self> {
        vec![Self::new(sample::<NodeOrigin>(), sample::<SemanticId>())]
    }
}
impl Sample for DescriptorUnboundVariables {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            variables: sample::<Vec<DescriptorUnboundVariable>>(),
        }]
    }
}
impl Sample for DescriptorUnboundVariable {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            name: sample::<String>(),
        }]
    }
}
impl Sample for IrUnboundVariables {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<NodeOrigin>(),
            sample::<Vec<IrUnboundVariable>>(),
        )]
    }
}
impl Sample for IrUnboundVariable {
    fn samples() -> Vec<Self> {
        vec![
            Self::new(sample::<NodeOrigin>(), Some(sample::<SemanticId>())),
            Self::new(sample::<NodeOrigin>(), None),
        ]
    }
}
impl Sample for DescriptorSimplificationPriority {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            value: sample::<u32>(),
        }]
    }
}
impl Sample for GroupAssociativity {
    fn samples() -> Vec<Self> {
        vec![Self::Left]
    }
}
impl Sample for HookOperation {
    fn samples() -> Vec<Self> {
        vec![Self::KryptoKeccak256Raw]
    }
}
impl Sample for ItemKind {
    fn samples() -> Vec<Self> {
        vec![Self::Sort]
    }
}
impl Sample for ListOperation {
    fn samples() -> Vec<Self> {
        vec![Self::Empty]
    }
}
impl Sample for MapOperation {
    fn samples() -> Vec<Self> {
        vec![Self::Empty]
    }
}
impl Sample for RangedOriginKind {
    fn samples() -> Vec<Self> {
        vec![Self::Authored]
    }
}
impl Sample for SentenceKind {
    fn samples() -> Vec<Self> {
        vec![Self::Transition]
    }
}
impl Sample for MlConnective {
    fn samples() -> Vec<Self> {
        vec![Self::Equals]
    }
}
impl Sample for SetOperation {
    fn samples() -> Vec<Self> {
        vec![Self::Empty]
    }
}
impl Sample for TokenOperation {
    fn samples() -> Vec<Self> {
        vec![Self::ToString]
    }
}
impl Sample for SortDescriptor {
    fn samples() -> Vec<Self> {
        vec![Self {
            parents: sample::<BTreeSet<DescriptorSortParent>>(),
        }]
    }
}
impl Sample for DescriptorSortParent {
    fn samples() -> Vec<Self> {
        vec![Self {
            sort: sample::<StableItemId>(),
            key: ProvenanceRole::SortParent.key(0),
        }]
    }
}
impl Sample for Span {
    fn samples() -> Vec<Self> {
        vec![Self {
            id: sample::<String>(),
            seconds: sample::<f64>(),
            depth: sample::<u8>(),
        }]
    }
}
impl Sample for StrictnessKind {
    fn samples() -> Vec<Self> {
        vec![Self::Strict]
    }
}
impl Sample for IntLiterals {
    fn samples() -> Vec<Self> {
        vec![Self::Unsigned]
    }
}
impl Sample for ModuleRole {
    fn samples() -> Vec<Self> {
        vec![Self::ProgramSyntax]
    }
}
impl Sample for PackageSettings {
    fn samples() -> Vec<Self> {
        vec![Self {
            package: sample::<PackageId>(),
            crate_name: Some("schema_language".to_owned()),
            int_literals: IntLiterals::Unsigned,
            allow_raw_k: true,
            profile: RawKProfile::Strict,
            hooks: Some(sample::<HooksSettings>()),
        }]
    }
}
impl Sample for HooksSettings {
    fn samples() -> Vec<Self> {
        vec![Self {
            crate_name: "schema_hooks".to_owned(),
            namespace: "SCHEMAHOOKS".to_owned(),
        }]
    }
}
impl Sample for HookSlot {
    fn samples() -> Vec<Self> {
        vec![Self(sample::<usize>())]
    }
}
impl Sample for WireHookReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            slot: sample::<HookSlot>(),
            authored_path: "schema_hooks::f".to_owned(),
        }]
    }
}
impl Sample for DescriptorHookReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            package: sample::<HookPackageName>(),
            rust_path: "schema_hooks::f".to_owned(),
            namespace: "SCHEMAHOOKS".to_owned(),
            name: "f".to_owned(),
            signature: sample::<HookFunctionSignature>(),
        }]
    }
}
impl Sample for HookPackageName {
    fn samples() -> Vec<Self> {
        vec![Self {
            cargo_name: "schema-hooks".to_owned(),
            cargo_version: "0.1.0".to_owned(),
        }]
    }
}
impl Sample for HookFunctionSignature {
    fn samples() -> Vec<Self> {
        vec![Self {
            requirements: sample::<Vec<HookConstructorRequirement>>(),
            parameters: HookKind::samples(),
            result: sample::<HookKind>(),
            definedness: sample::<HookDefinedness>(),
            chosen_classes: sample::<Vec<HookChosenClass>>(),
        }]
    }
}
impl Sample for HookKind {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Sort(sample::<HookSort>()),
                Self::Constructor(0),
                Self::List(Box::new(Self::Sort(HookSort::Int))),
            ],
            3,
            "HookKind",
            |value| match value {
                Self::Sort(_) => 0,
                Self::Constructor(_) => 1,
                Self::List(_) => 2,
            },
        )
    }
}
impl Sample for HookSort {
    fn samples() -> Vec<Self> {
        vec![Self::Bytes, Self::Int, Self::Bool, Self::String]
    }
}
impl Sample for HookConstructorRequirement {
    fn samples() -> Vec<Self> {
        vec![Self {
            sort: "G1Point".to_owned(),
            fields: vec![HookSort::Int, HookSort::Int],
        }]
    }
}
impl Sample for HookDefinedness {
    fn samples() -> Vec<Self> {
        vec![Self::Partial, Self::OnEveryArgument]
    }
}
impl Sample for HookChosenClass {
    fn samples() -> Vec<Self> {
        vec![Self::OutsideDomain]
    }
}
impl Sample for RawSentenceKind {
    fn samples() -> Vec<Self> {
        vec![Self::Rule]
    }
}
impl Sample for krs_ir::EndClass {
    fn samples() -> Vec<Self> {
        vec![Self::Finished, Self::Refused]
    }
}
impl Sample for krs_ir::EndRole {
    fn samples() -> Vec<Self> {
        vec![Self::Holds, Self::Reason]
    }
}
impl Sample for krs_ir::EndForm {
    fn samples() -> Vec<Self> {
        vec![Self::Clause, Self::Constructor]
    }
}
impl Sample for RawSentence {
    fn samples() -> Vec<Self> {
        vec![Self {
            origin: sample::<NodeOrigin>(),
            kind: RawSentenceKind::Rule,
            text: sample::<String>(),
            line: 1,
            column: 1,
            text_start: Some(krs_ir::Position::new(1, 14).expect("a one-based position")),
            builtin_sorts: BTreeSet::from([BuiltinSort::Int]),
        }]
    }
}
impl Sample for SymbolKind {
    fn samples() -> Vec<Self> {
        vec![Self::Sort]
    }
}
impl Sample for TimingsDocument {
    fn samples() -> Vec<Self> {
        vec![Self {
            schema: sample::<String>(),
            command: sample::<String>(),
            status: sample::<String>(),
            failed_span: sample::<Option<String>>(),
            total_wall_seconds: sample::<f64>(),
            attributed_seconds: sample::<f64>(),
            unattributed_seconds: sample::<f64>(),
            spans: sample::<Vec<Span>>(),
        }]
    }
}
impl Sample for InsertedNode {
    fn samples() -> Vec<Self> {
        vec![
            Self::DefinednessTest,
            Self::LookupGuard,
            Self::GeneratedBinder,
            Self::CellFrame,
            Self::LocalFunction,
        ]
    }
}
impl Sample for TransformationOriginKind {
    fn samples() -> Vec<Self> {
        vec![Self::GeneratedDescriptor]
    }
}
impl Sample for WireApplicationReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            target: TargetSlot(sample::<usize>()),
            authored_path: sample::<String>(),
        }]
    }
}
impl Sample for WireCellIdentity {
    fn samples() -> Vec<Self> {
        vec![Self {
            owner: TypeSlot(sample::<usize>()),
            field: TypeSlot(sample::<usize>()),
        }]
    }
}
impl Sample for WireCellReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            cell: sample::<WireCellIdentity>(),
        }]
    }
}
impl Sample for WireCellDeclarationReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            declaration: sample::<WireTypeReference>(),
        }]
    }
}
impl Sample for WireSortDescriptor {
    fn samples() -> Vec<Self> {
        vec![Self {
            parents: sample::<Vec<WireSortReference>>(),
        }]
    }
}
impl Sample for WireConfigurationReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            configuration: sample::<WireTypeReference>(),
        }]
    }
}
impl Sample for WireConstructorDescriptor {
    fn samples() -> Vec<Self> {
        vec![Self {
            parameters: Vec::new(),
            sort: sample::<WireSortReference>(),
            fields: sample::<Vec<WireConstructorFieldDescriptor>>(),
            arguments: sample::<Vec<WireConstructorSortArgument>>(),
        }]
    }
}
impl Sample for WireConstructorFieldDescriptor {
    fn samples() -> Vec<Self> {
        vec![Self {
            name: sample::<String>(),
            sort: sample::<WireSortReference>(),
            arguments: sample::<Vec<WireConstructorSortArgument>>(),
        }]
    }
}
impl Sample for WireContextAliasReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            slot: ItemSlot(sample::<usize>()),
        }]
    }
}
impl Sample for WireHeadRuleCellReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            name: sample::<String>(),
        }]
    }
}
impl Sample for WireSortReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            target: sample::<WireTypeReference>(),
        }]
    }
}
impl Sample for WireTypeReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            slot: TypeSlot(sample::<usize>()),
            authored_path: sample::<String>(),
        }]
    }
}
impl<F: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolCellDeclaration<F> {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            fields: sample::<Vec<F>>(),
        }]
    }
}
impl<
    S: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for ProtocolConfigurationVariable<S, T>
{
    fn samples() -> Vec<Self> {
        let variable = Self {
            binding_key: sample::<ProvenanceKey>(),
            binding: sample::<String>(),
            external_name_key: sample::<ProvenanceKey>(),
            external_name: sample::<String>(),
            sort: sample::<S>(),
            arguments: sample::<Vec<ProtocolSortArgument<S>>>(),
            main_key: sample::<Option<ProvenanceKey>>(),
            main_candidate: sample::<bool>(),
            default: None,
        };
        vec![
            variable.clone(),
            // An input with a declared default.
            Self {
                default: Some(sample::<T>()),
                ..variable
            },
        ]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolInitializerTerm<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            term: sample::<T>(),
        }]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolKSequenceItem<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            value: sample::<ProtocolInitializerTerm<T>>(),
        }]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolKSequence<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            payload_key: sample::<ProvenanceKey>(),
            dot_k_key: sample::<Option<ProvenanceKey>>(),
            notation: sample::<DescriptorKSequenceNotation>(),
            items: sample::<Vec<ProtocolKSequenceItem<T>>>(),
        }]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolMapItem<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            key_key: sample::<ProvenanceKey>(),
            key: sample::<ProtocolInitializerTerm<T>>(),
            value_key: sample::<ProvenanceKey>(),
            value: sample::<ProtocolInitializerTerm<T>>(),
        }]
    }
}
impl<
    O: Sample + Clone + Serialize + DeserializeOwned,
    V: Sample + Clone + Serialize + DeserializeOwned,
    C: Sample + Clone + Serialize + DeserializeOwned,
> Sample for ProtocolConfigurationInitializer<O, V, C>
{
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            owner_key: sample::<ProvenanceKey>(),
            owner: sample::<O>(),
            variables: sample::<Vec<V>>(),
            body_key: sample::<ProvenanceKey>(),
            cells: sample::<Vec<C>>(),
        }]
    }
}
impl<S: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolTypedBinding<S> {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            name: sample::<String>(),
            sort: sample::<S>(),
        }]
    }
}
impl<S: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolHeadRuleBinding<S> {
    fn samples() -> Vec<Self> {
        vec![Self {
            name: sample::<String>(),
            refinement: sample::<Option<S>>(),
        }]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolHeadRuleMapEntry<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            key_key: sample::<ProvenanceKey>(),
            key: sample::<T>(),
            value_key: sample::<ProvenanceKey>(),
            value_binding: sample::<String>(),
        }]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolHeadRuleSplice<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            payload_key: sample::<Option<ProvenanceKey>>(),
            items: sample::<Vec<ProtocolHeadRuleSpliceItem<T>>>(),
        }]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolHeadRuleSpliceItem<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<Option<ProvenanceKey>>(),
            value: sample::<T>(),
        }]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolRuleKSequenceItem<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            value: sample::<T>(),
        }]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolRuleMapItem<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            key_key: sample::<ProvenanceKey>(),
            key: sample::<T>(),
            value_key: sample::<ProvenanceKey>(),
            value: sample::<T>(),
        }]
    }
}
impl<
    D: Sample + Clone + Serialize + DeserializeOwned,
    S: Sample + Clone + Serialize + DeserializeOwned,
> Sample for ApplicationRef<D, S>
{
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Declared(sample::<D>()),
                Self::Builtin(sample::<BuiltinOperation>()),
                Self::Generated(GeneratedOperation::SortPredicate(sample::<S>())),
                Self::Generated(GeneratedOperation::SortProjection(sample::<S>())),
                Self::Generated(GeneratedOperation::TokenToString(sample::<S>())),
                Self::Generated(GeneratedOperation::TokenFromString(sample::<S>())),
            ],
            3,
            "ApplicationRef",
            |value| match value {
                Self::Declared(..) => 0,
                Self::Builtin(..) => 1,
                Self::Generated(..) => 2,
            },
        )
    }
}
impl Sample for CellAttribute {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Color {
                    origin: sample::<NodeOrigin>(),
                    value: sample::<CellColor>(),
                },
                Self::Multiplicity {
                    origin: sample::<NodeOrigin>(),
                    value: sample::<CellMultiplicity>(),
                },
                Self::CollectionType {
                    origin: sample::<NodeOrigin>(),
                    value: sample::<CellCollectionType>(),
                },
                Self::Stream {
                    origin: sample::<NodeOrigin>(),
                    value: sample::<CellStream>(),
                },
                Self::Exit {
                    origin: sample::<NodeOrigin>(),
                },
                Self::Initial {
                    origin: sample::<NodeOrigin>(),
                },
                Self::Unobservable {
                    origin: sample::<NodeOrigin>(),
                },
            ],
            7,
            "CellAttribute",
            |value| match value {
                Self::Color { .. } => 0,
                Self::Multiplicity { .. } => 1,
                Self::CollectionType { .. } => 2,
                Self::Stream { .. } => 3,
                Self::Exit { .. } => 4,
                Self::Initial { .. } => 5,
                Self::Unobservable { .. } => 6,
            },
        )
    }
}
impl Sample for CellContentFrame {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Exact,
                Self::KSequenceTail {
                    origin: sample::<NodeOrigin>(),
                    binding: sample::<Option<SemanticId>>(),
                },
                Self::MapRemainder {
                    origin: sample::<NodeOrigin>(),
                    binding: sample::<Option<SemanticId>>(),
                },
                Self::ListRemainder {
                    origin: sample::<NodeOrigin>(),
                },
                Self::MovedMapRemainder {
                    origin: sample::<NodeOrigin>(),
                    binding: sample::<SemanticId>(),
                },
            ],
            5,
            "CellContentFrame",
            |value| match value {
                Self::Exact => 0,
                Self::KSequenceTail { .. } => 1,
                Self::MapRemainder { .. } => 2,
                Self::ListRemainder { .. } => 3,
                Self::MovedMapRemainder { .. } => 4,
            },
        )
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for CellPost<T> {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Preserve,
                Self::Replace {
                    term: sample::<T>(),
                },
                Self::Local,
            ],
            3,
            "CellPost",
            |value| match value {
                Self::Preserve => 0,
                Self::Replace { .. } => 1,
                Self::Local => 2,
            },
        )
    }
}
impl Sample for ConfigurationRoot {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::GeneratedTop,
                Self::Named {
                    origin: sample::<NodeOrigin>(),
                    name: sample::<String>(),
                },
            ],
            2,
            "ConfigurationRoot",
            |value| match value {
                Self::GeneratedTop => 0,
                Self::Named { .. } => 1,
            },
        )
    }
}
impl Sample for DefinitionSentence {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::SyntaxSort(sample::<SyntaxSortSentence>()),
                Self::Subsort(sample::<SubsortSentence>()),
                Self::Production(sample::<ProductionSentence>()),
                Self::Precedence(sample::<PrecedenceRelation>()),
                Self::Associativity(sample::<GroupAssociativitySentence>()),
                Self::Configuration(sample::<ConfigurationSentence>()),
                Self::ContextAlias(sample::<ContextAliasSentence>()),
                Self::Rule(sample::<RuleSentence>()),
                Self::Lexical(sample::<LexicalSentence>()),
                Self::Layout(sample::<LayoutSentence>()),
                Self::Raw(sample::<RawSentence>()),
            ],
            11,
            "DefinitionSentence",
            |value| match value {
                Self::SyntaxSort(..) => 0,
                Self::Subsort(..) => 1,
                Self::Production(..) => 2,
                Self::Precedence(..) => 3,
                Self::Associativity(..) => 4,
                Self::Configuration(..) => 5,
                Self::ContextAlias(..) => 6,
                Self::Rule(..) => 7,
                Self::Lexical(..) => 8,
                Self::Layout(..) => 9,
                Self::Raw(..) => 10,
            },
        )
    }
}
impl Sample for DefinitionSortRef {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Declared(sample::<SymbolId>()),
                Self::Builtin(sample::<BuiltinSort>()),
                Self::Cell(sample::<SymbolId>()),
                Self::LeafCell(sample::<SymbolId>()),
                Self::CellCollection(sample::<SymbolId>()),
                Self::Parameter(krs_ir_levels::SortParameterId::new("S")),
            ],
            6,
            "DefinitionSortRef",
            |value| match value {
                Self::Declared(..) => 0,
                Self::Builtin(..) => 1,
                Self::Cell(..) => 2,
                Self::LeafCell(..) => 3,
                Self::CellCollection(..) => 4,
                Self::Parameter(..) => 5,
            },
        )
    }
}
impl Sample for DefinitionTermKind {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Variable {
                    variable: sample::<SemanticId>(),
                },
                Self::Application {
                    head_instance_fixed: false,
                    instance: Vec::new(),
                    application: sample::<DefinitionApplicationRef>(),
                    arguments: sample::<Vec<DefinitionTerm>>(),
                },
                Self::Token {
                    value: sample::<String>(),
                },
                Self::KSequence {
                    item_sort: sample::<DefinitionSortRef>(),
                    items: sample::<Vec<DefinitionTerm>>(),
                },
                Self::Map(Box::new(MapOperands::Items(NonEmpty::new(
                    MapEntry {
                        key: sample::<DefinitionTerm>(),
                        value: sample::<DefinitionTerm>(),
                    },
                    Vec::new(),
                )))),
                Self::Map(Box::new(MapOperands::ItemsWithRest {
                    items: NonEmpty::new(
                        MapEntry {
                            key: sample::<DefinitionTerm>(),
                            value: sample::<DefinitionTerm>(),
                        },
                        Vec::new(),
                    ),
                    rest: sample::<DefinitionTerm>(),
                })),
                Self::List(Box::new(ListOperands::Item {
                    element: sample::<DefinitionTerm>(),
                })),
                Self::Set(Box::new(SetOperands::Item {
                    element: sample::<DefinitionTerm>(),
                })),
                Self::Cell {
                    cell: sample::<SymbolId>(),
                    children: sample::<Vec<DefinitionTerm>>(),
                },
                Self::Rewrite {
                    from: sample::<Box<DefinitionTerm>>(),
                    to: sample::<Box<DefinitionTerm>>(),
                },
                Self::As {
                    alias: sample::<SemanticId>(),
                    pattern: sample::<Box<DefinitionTerm>>(),
                },
                Self::Or {
                    alternatives: AtLeastTwo::new(
                        sample::<DefinitionTerm>(),
                        sample::<DefinitionTerm>(),
                        Vec::new(),
                    ),
                },
                Self::Matches {
                    subject: sample::<Box<DefinitionTerm>>(),
                    pattern: sample::<Box<DefinitionTerm>>(),
                    binds: vec![sample::<SemanticId>()],
                },
                Self::Let {
                    pattern: sample::<Box<DefinitionTerm>>(),
                    value: sample::<Box<DefinitionTerm>>(),
                    body: sample::<Box<DefinitionTerm>>(),
                    binds: vec![sample::<SemanticId>()],
                },
            ],
            13,
            "DefinitionTermKind",
            |value| match value {
                Self::Variable { .. } => 0,
                Self::Application { .. } => 1,
                Self::Token { .. } => 2,
                Self::KSequence { .. } => 3,
                Self::Map(_) => 4,
                Self::List(_) => 5,
                Self::Set(_) => 6,
                Self::Cell { .. } => 7,
                Self::Rewrite { .. } => 8,
                Self::As { .. } => 9,
                Self::Or { .. } => 10,
                Self::Matches { .. } => 11,
                Self::Let { .. } => 12,
            },
        )
    }
}
impl Sample for DescriptorApplicationRef {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Declared(sample::<StableItemId>()),
                Self::Builtin(sample::<BuiltinOperation>()),
                Self::Map(TermMapOperation::Update),
                Self::List(sample::<ListOperation>()),
                Self::Set(sample::<SetOperation>()),
                Self::Ml(sample::<MlConnective>()),
                Self::Operator(sample::<BuiltinOperator>()),
                Self::ListNotation(sample::<krs_ir::ListNotation>()),
                Self::CollectionMethod(sample::<krs_ir::CollectionMethod>()),
                Self::Token(sample::<TokenOperation>()),
            ],
            10,
            "DescriptorApplicationRef",
            |value| match value {
                Self::Declared(..) => 0,
                Self::Builtin(..) => 1,
                Self::Map(..) => 2,
                Self::List(..) => 3,
                Self::Set(..) => 4,
                Self::Ml(..) => 5,
                Self::Operator(..) => 6,
                Self::ListNotation(..) => 7,
                Self::CollectionMethod(..) => 8,
                Self::Token(..) => 9,
            },
        )
    }
}
impl Sample for DescriptorConfigurationRoot {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::GeneratedTop,
                Self::Named {
                    key: sample::<ProvenanceKey>(),
                    name: sample::<String>(),
                },
            ],
            2,
            "DescriptorConfigurationRoot",
            |value| match value {
                Self::GeneratedTop => 0,
                Self::Named { .. } => 1,
            },
        )
    }
}
impl Sample for DescriptorLiteral {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Int(sample::<String>()),
                Self::Bool(sample::<bool>()),
                Self::String(sample::<String>()),
                Self::Float(sample::<String>()),
            ],
            4,
            "DescriptorLiteral",
            |value| match value {
                Self::Int(..) => 0,
                Self::Bool(..) => 1,
                Self::String(..) => 2,
                Self::Float(..) => 3,
            },
        )
    }
}
impl Sample for DescriptorPayload {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Sort(sample::<SortDescriptor>()),
                Self::Constructor(sample::<ConstructorDescriptor>()),
                Self::Grammar(sample::<Box<GrammarDescriptor>>()),
                Self::StructuredRule(sample::<Box<StructuredRuleDescriptor>>()),
                Self::FixedConfiguration(sample::<Box<DescriptorFixedConfiguration>>()),
                Self::Cell(sample::<Box<DescriptorCellDeclaration>>()),
                Self::ConfigurationRule(sample::<Box<DescriptorConfigurationRule>>()),
                Self::HeadRule(sample::<Box<crate::DescriptorHeadRule>>()),
                Self::ContextAlias(sample::<Box<DescriptorContextAlias>>()),
                Self::Constant(sample::<Box<ConstantDescriptor>>()),
            ],
            10,
            "DescriptorPayload",
            |value| match value {
                Self::Sort(..) => 0,
                Self::Constructor(..) => 1,
                Self::Grammar(..) => 2,
                Self::StructuredRule(..) => 3,
                Self::FixedConfiguration(..) => 4,
                Self::Cell(..) => 5,
                Self::ConfigurationRule(..) => 6,
                Self::HeadRule(..) => 7,
                Self::ContextAlias(..) => 8,
                Self::Constant(..) => 9,
            },
        )
    }
}
impl Sample for ConstantDescriptor {
    fn samples() -> Vec<Self> {
        vec![Self {
            sort: sample::<DescriptorSortReference>(),
            value_key: sample::<ProvenanceKey>(),
            value: sample::<DescriptorTerm>(),
        }]
    }
}
impl Sample for WireConstant {
    fn samples() -> Vec<Self> {
        vec![Self {
            sort: sample::<WireSortReference>(),
            value_key: sample::<ProvenanceKey>(),
            value: sample::<WireTerm>(),
        }]
    }
}
impl Sample for DescriptorProductionAttribute {
    #[expect(
        clippy::too_many_lines,
        reason = "One sample per production-attribute variant."
    )]
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Documentation {
                    key: sample::<ProvenanceKey>(),
                    text: sample::<String>(),
                },
                Self::Function {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Total {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Hook {
                    key: sample::<ProvenanceKey>(),
                    operation: sample::<HookOperation>(),
                },
                Self::Alias {
                    key: sample::<ProvenanceKey>(),
                    recursive: sample::<Option<ProvenanceKey>>(),
                },
                Self::Token {
                    key: sample::<ProvenanceKey>(),
                    lexical_precedence: sample::<Option<DescriptorLexicalPrecedence>>(),
                },
                Self::Group {
                    reference: sample::<DescriptorGroupReference>(),
                },
                Self::Bracket {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Avoid {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Format {
                    key: sample::<ProvenanceKey>(),
                    fragments: sample::<Vec<DescriptorFormatFragment>>(),
                },
                Self::Strictness {
                    key: sample::<ProvenanceKey>(),
                    kind: sample::<StrictnessKind>(),
                    using: sample::<Option<DescriptorContextAliasReference>>(),
                    fields: sample::<Vec<DescriptorFieldReference>>(),
                    result_sort: sample::<Box<DescriptorSortReference>>(),
                },
                Self::Internal {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Program {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Color {
                    key: sample::<ProvenanceKey>(),
                    value: sample::<String>(),
                },
                Self::Colors {
                    key: sample::<ProvenanceKey>(),
                    values: sample::<Vec<DescriptorColorEntry>>(),
                },
                Self::Prefer {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Overload {
                    target: sample::<DescriptorApplicationReference>(),
                },
                Self::Memo {
                    key: sample::<ProvenanceKey>(),
                },
                Self::ListCons {
                    key: sample::<ProvenanceKey>(),
                    separator_key: sample::<ProvenanceKey>(),
                    separator: sample::<String>(),
                    non_empty: sample::<Option<ProvenanceKey>>(),
                    terminator: sample::<DescriptorApplicationReference>(),
                },
                Self::ListTerminator {
                    cons: sample::<DescriptorApplicationReference>(),
                },
                Self::ConsList {
                    key: sample::<ProvenanceKey>(),
                    empty: sample::<DescriptorApplicationReference>(),
                },
                Self::RawHook {
                    key: sample::<ProvenanceKey>(),
                    namespace: sample::<String>(),
                    name: sample::<String>(),
                },
                Self::FreshGenerator {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Smtlib {
                    key: sample::<ProvenanceKey>(),
                    symbol: sample::<String>(),
                },
                Self::SmtHook {
                    key: sample::<ProvenanceKey>(),
                    template: sample::<Vec<DescriptorSmtFragment>>(),
                },
                Self::Desugar {
                    key: sample::<ProvenanceKey>(),
                    recursive: sample::<Option<ProvenanceKey>>(),
                },
                Self::Underspecified {
                    key: sample::<ProvenanceKey>(),
                    reason: sample::<String>(),
                },
                Self::SkippedOperand {
                    key: sample::<ProvenanceKey>(),
                    reason: sample::<String>(),
                },
                Self::Assumed {
                    key: sample::<ProvenanceKey>(),
                    reason: sample::<String>(),
                },
                Self::End {
                    key: sample::<ProvenanceKey>(),
                    class: krs_ir::EndClass::Refused,
                    role: krs_ir::EndRole::Reason,
                    form: krs_ir::EndForm::Constructor,
                    item: sample::<String>(),
                },
                Self::ProjectHook {
                    function: sample::<DescriptorHookReference>(),
                },
            ],
            31,
            "DescriptorProductionAttribute",
            |value| match value {
                Self::Documentation { .. } => 0,
                Self::Function { .. } => 1,
                Self::Total { .. } => 2,
                Self::Hook { .. } => 3,
                Self::Alias { .. } => 4,
                Self::Token { .. } => 5,
                Self::Group { .. } => 6,
                Self::Bracket { .. } => 7,
                Self::Avoid { .. } => 8,
                Self::Format { .. } => 9,
                Self::Strictness { .. } => 10,
                Self::Internal { .. } => 11,
                Self::Program { .. } => 12,
                Self::Color { .. } => 13,
                Self::Colors { .. } => 14,
                Self::Prefer { .. } => 15,
                Self::Overload { .. } => 16,
                Self::Memo { .. } => 17,
                Self::ListCons { .. } => 18,
                Self::ListTerminator { .. } => 19,
                Self::RawHook { .. } => 20,
                Self::FreshGenerator { .. } => 21,
                Self::Smtlib { .. } => 22,
                Self::SmtHook { .. } => 23,
                Self::Desugar { .. } => 24,
                Self::Underspecified { .. } => 25,
                Self::SkippedOperand { .. } => 27,
                Self::Assumed { .. } => 28,
                Self::ConsList { .. } => 26,
                Self::End { .. } => 29,
                Self::ProjectHook { .. } => 30,
            },
        )
    }
}
impl Sample for DescriptorProductionItem {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Terminal {
                    key: sample::<ProvenanceKey>(),
                    text: sample::<String>(),
                },
                Self::NonTerminal {
                    key: sample::<ProvenanceKey>(),
                    field_key: sample::<ProvenanceKey>(),
                    declaration_key: sample::<Option<ProvenanceKey>>(),
                    field: sample::<ProductionFieldId>(),
                    sort: sample::<Box<DescriptorSortReference>>(),
                },
                Self::RegexTerminal {
                    key: sample::<ProvenanceKey>(),
                    precede_regex: sample::<Option<String>>(),
                    regex: sample::<String>(),
                    follow_regex: sample::<Option<String>>(),
                },
            ],
            3,
            "DescriptorProductionItem",
            |value| match value {
                Self::Terminal { .. } => 0,
                Self::NonTerminal { .. } => 1,
                Self::RegexTerminal { .. } => 2,
            },
        )
    }
}
impl Sample for DescriptorProductionOwner {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Constructor {
                    constructor: sample::<DescriptorApplicationReference>(),
                },
                Self::TokenSort {
                    sort: sample::<DescriptorSortReference>(),
                },
                Self::BracketSort {
                    sort: sample::<DescriptorSortReference>(),
                },
            ],
            3,
            "DescriptorProductionOwner",
            |value| match value {
                Self::Constructor { .. } => 0,
                Self::TokenSort { .. } => 1,
                Self::BracketSort { .. } => 2,
            },
        )
    }
}
impl Sample for DescriptorSortRef {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Declared(sample::<StableItemId>()),
                Self::Builtin(sample::<BuiltinSort>()),
                Self::Cell(sample::<StableItemId>()),
                Self::LeafCell(sample::<DescriptorCellIdentity>()),
                Self::CellCollection(sample::<DescriptorCellIdentity>()),
                Self::Parameter("S".to_owned()),
            ],
            6,
            "DescriptorSortRef",
            |value| match value {
                Self::Declared(..) => 0,
                Self::Builtin(..) => 1,
                Self::Cell(..) => 2,
                Self::LeafCell(..) => 3,
                Self::CellCollection(..) => 4,
                Self::Parameter(..) => 5,
            },
        )
    }
}
impl Sample for DescriptorTerm {
    #[expect(
        clippy::too_many_lines,
        reason = "One sample per descriptor-term variant."
    )]
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Variable {
                    key: sample::<ProvenanceKey>(),
                    path_key: sample::<ProvenanceKey>(),
                    name: sample::<String>(),
                },
                Self::Application {
                    instance: Vec::new(),
                    head_class: sample::<DescriptorApplicationHeadClass>(),
                    reference: sample::<DescriptorApplicationReference>(),
                    path_key: sample::<ProvenanceKey>(),
                    arguments: sample::<Vec<DescriptorTermArgument>>().try_into().unwrap(),
                    update: Some(Box::new(sample::<DescriptorTerm>())),
                    open: true,
                },
                Self::Literal {
                    key: sample::<ProvenanceKey>(),
                    literal: sample::<DescriptorLiteral>(),
                },
                Self::Wildcard {
                    key: sample::<ProvenanceKey>(),
                },
                Self::BuiltinToken {
                    key: sample::<ProvenanceKey>(),
                    sort: sample::<BuiltinSort>(),
                    value: sample::<String>(),
                },
                Self::Anonymous {
                    key: sample::<ProvenanceKey>(),
                    sort: sample::<DescriptorSortReference>(),
                    spelling_key: sample::<ProvenanceKey>(),
                    spelling: sample::<String>(),
                },
                Self::OrBool {
                    key: sample::<ProvenanceKey>(),
                    arguments: AtLeastTwo::new(
                        sample::<DescriptorTerm>(),
                        sample::<DescriptorTerm>(),
                        Vec::new(),
                    ),
                },
                Self::Cell {
                    key: sample::<ProvenanceKey>(),
                    path_key: sample::<ProvenanceKey>(),
                    declaration: sample::<StableItemId>(),
                    fields: sample::<Vec<DescriptorCellTermField>>(),
                    open: true,
                    update: Some(Box::new(sample::<DescriptorTerm>())),
                },
                Self::Lexeme {
                    key: sample::<ProvenanceKey>(),
                    sort: sample::<DescriptorSortReference>(),
                    text: sample::<String>(),
                },
                Self::SortTest {
                    key: sample::<ProvenanceKey>(),
                    kind: SortTestKind::Predicate,
                    sort: sample::<DescriptorSortReference>(),
                    operand: Box::new(sample::<DescriptorTerm>()),
                },
                Self::SortTest {
                    key: sample::<ProvenanceKey>(),
                    kind: SortTestKind::Projection,
                    sort: sample::<DescriptorSortReference>(),
                    operand: Box::new(sample::<DescriptorTerm>()),
                },
                Self::As {
                    key: sample::<ProvenanceKey>(),
                    binding_key: sample::<ProvenanceKey>(),
                    name: sample::<String>(),
                    pattern: Box::new(sample::<DescriptorTerm>()),
                },
                Self::Or {
                    key: sample::<ProvenanceKey>(),
                    alternatives: AtLeastTwo::new(
                        sample::<DescriptorTerm>(),
                        sample::<DescriptorTerm>(),
                        Vec::new(),
                    ),
                },
                Self::Matches {
                    key: sample::<ProvenanceKey>(),
                    subject: Box::new(sample::<DescriptorTerm>()),
                    pattern: Box::new(sample::<DescriptorTerm>()),
                },
                Self::Let {
                    key: sample::<ProvenanceKey>(),
                    pattern: Box::new(sample::<DescriptorTerm>()),
                    sort: Some(sample::<DescriptorSortReference>()),
                    value: Box::new(sample::<DescriptorTerm>()),
                    body: Box::new(sample::<DescriptorTerm>()),
                },
                Self::Let {
                    key: sample::<ProvenanceKey>(),
                    pattern: Box::new(sample::<DescriptorTerm>()),
                    sort: None,
                    value: Box::new(sample::<DescriptorTerm>()),
                    body: Box::new(sample::<DescriptorTerm>()),
                },
                Self::Closure {
                    key: sample::<ProvenanceKey>(),
                    binder_key: sample::<ProvenanceKey>(),
                    name: sample::<String>(),
                    sort: sample::<DescriptorSortReference>(),
                    body: Box::new(sample::<DescriptorTerm>()),
                },
                Self::Rewrite {
                    key: sample::<ProvenanceKey>(),
                    from_key: sample::<ProvenanceKey>(),
                    to_key: sample::<ProvenanceKey>(),
                    from: Box::new(sample::<DescriptorTerm>()),
                    to: Some(Box::new(sample::<DescriptorTerm>())),
                },
                Self::Rewrite {
                    key: sample::<ProvenanceKey>(),
                    from_key: sample::<ProvenanceKey>(),
                    to_key: sample::<ProvenanceKey>(),
                    from: Box::new(sample::<DescriptorTerm>()),
                    to: None,
                },
                Self::KeptRest {
                    key: sample::<ProvenanceKey>(),
                },
                Self::MapEntries {
                    key: sample::<ProvenanceKey>(),
                    entries: sample::<Vec<DescriptorMapTermEntry>>(),
                    rest: Some(Box::new(sample::<DescriptorTerm>())),
                },
            ],
            18,
            "DescriptorTerm",
            |value| match value {
                Self::Variable { .. } => 0,
                Self::Application { .. } => 1,
                Self::Literal { .. } => 2,
                Self::Wildcard { .. } => 3,
                Self::BuiltinToken { .. } => 4,
                Self::Anonymous { .. } => 5,
                Self::OrBool { .. } => 6,
                Self::Cell { .. } => 7,
                Self::Lexeme { .. } => 8,
                Self::SortTest { .. } => 9,
                Self::As { .. } => 10,
                Self::Or { .. } => 11,
                Self::Matches { .. } => 12,
                Self::Let { .. } => 13,
                Self::Closure { .. } => 14,
                Self::Rewrite { .. } => 15,
                Self::KeptRest { .. } => 16,
                Self::MapEntries { .. } => 17,
            },
        )
    }
    // Recursive DescriptorTerm variants need a terminal first sample.
    fn first() -> Self {
        Self::Variable {
            key: sample::<ProvenanceKey>(),
            path_key: sample::<ProvenanceKey>(),
            name: sample::<String>(),
        }
    }
}
impl Sample for DescriptorTermArgument {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Positional {
                    value: sample::<Box<DescriptorTerm>>(),
                },
                Self::Named {
                    key: sample::<ProvenanceKey>(),
                    field: sample::<ProductionFieldId>(),
                    value: sample::<Box<DescriptorTerm>>(),
                },
            ],
            2,
            "DescriptorTermArgument",
            |value| match value {
                Self::Positional { .. } => 0,
                Self::Named { .. } => 1,
            },
        )
    }
}
impl<
    S: Sample + Clone + Serialize + DeserializeOwned,
    C: Sample + Clone + Serialize + DeserializeOwned,
> Sample for FixedCellContent<S, C>
{
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Term {
                    sort: sample::<S>(),
                    arguments: sample::<Vec<CellSortArgument<S>>>(),
                },
                Self::Children {
                    children: sample::<Vec<FixedCell<S, C>>>(),
                },
            ],
            2,
            "FixedCellContent",
            |value| match value {
                Self::Term { .. } => 0,
                Self::Children { .. } => 1,
            },
        )
    }
    // Children contain FixedCellContent again, so start with a term.
    fn first() -> Self {
        Self::Term {
            sort: sample::<S>(),
            arguments: Vec::new(),
        }
    }
}
/// A cell's element type with a nested one, as in `Map<Int, Set<Int>>`.
impl<S: Sample + Clone + Serialize + DeserializeOwned> Sample for CellSortArgument<S> {
    fn samples() -> Vec<Self> {
        vec![Self {
            sort: sample::<S>(),
            arguments: vec![Self {
                sort: sample::<S>(),
                arguments: Vec::new(),
            }],
        }]
    }
}
impl<
    C: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for FixedInitializerContent<C, T>
{
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Term {
                    term: sample::<T>(),
                },
                Self::Children {
                    children: sample::<Vec<FixedInitializerCell<C, T>>>(),
                },
            ],
            2,
            "FixedInitializerContent",
            |value| match value {
                Self::Term { .. } => 0,
                Self::Children { .. } => 1,
            },
        )
    }
    // Children contain FixedInitializerContent again, so start with a term.
    fn first() -> Self {
        Self::Term {
            term: sample::<T>(),
        }
    }
}
impl Sample for FormatFragment {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Literal(sample::<String>()),
                Self::Item(sample::<u16>()),
                Self::Newline,
                Self::Indent,
                Self::Dedent,
                Self::ColorNext,
                Self::ColorReset,
            ],
            7,
            "FormatFragment",
            |value| match value {
                Self::Literal(..) => 0,
                Self::Item(..) => 1,
                Self::Newline => 2,
                Self::Indent => 3,
                Self::Dedent => 4,
                Self::ColorNext => 5,
                Self::ColorReset => 6,
            },
        )
    }
}
impl Sample for GrammarDescriptor {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Production(sample::<DescriptorProduction>()),
                Self::Subsort {
                    key: sample::<ProvenanceKey>(),
                    subsort: sample::<DescriptorSortReference>(),
                    supersort: sample::<DescriptorSortReference>(),
                },
                Self::Precedence {
                    key: sample::<ProvenanceKey>(),
                    chains: sample::<Vec<DescriptorPrecedenceChain>>(),
                    prune_empty_groups: true,
                },
                Self::Associativity {
                    key: sample::<ProvenanceKey>(),
                    sentences: sample::<Vec<DescriptorAssociativitySentence>>(),
                    prune_empty_groups: true,
                },
                Self::Tokens {
                    productions: vec![sample::<DescriptorProduction>()],
                },
                Self::Lexical {
                    lexicals: sample::<Vec<DescriptorLexical>>(),
                },
                Self::Layout {
                    regexes: sample::<Vec<DescriptorLayoutRegex>>(),
                },
                Self::RawSentence {
                    key: sample::<ProvenanceKey>(),
                    kind: sample::<RawSentenceKind>(),
                    text: sample::<String>(),
                    line: sample::<u32>(),
                    column: sample::<u32>(),
                    text_start: Some(krs_ir::Position::new(1, 14).expect("a one-based position")),
                },
                Self::SpecModule {
                    key: sample::<ProvenanceKey>(),
                    name: Some(sample::<DescriptorSpecModuleName>()),
                    imports: sample::<Vec<DescriptorModuleImport>>(),
                },
            ],
            9,
            "GrammarDescriptor",
            |value| match value {
                Self::Production(..) => 0,
                Self::Subsort { .. } => 1,
                Self::Precedence { .. } => 2,
                Self::Associativity { .. } => 3,
                Self::Tokens { .. } => 4,
                Self::Lexical { .. } => 5,
                Self::Layout { .. } => 6,
                Self::RawSentence { .. } => 7,
                Self::SpecModule { .. } => 8,
            },
        )
    }
}
impl<S: Sample + Clone + Serialize + DeserializeOwned> Sample for GrammarProductionItemKind<S> {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Terminal {
                    text: sample::<String>(),
                },
                Self::NonTerminal {
                    field: sample::<ProductionFieldId>(),
                    sort: sample::<S>(),
                },
                Self::RegexTerminal {
                    precede_regex: sample::<Option<String>>(),
                    regex: sample::<String>(),
                    follow_regex: sample::<Option<String>>(),
                },
            ],
            3,
            "GrammarProductionItemKind",
            |value| match value {
                Self::Terminal { .. } => 0,
                Self::NonTerminal { .. } => 1,
                Self::RegexTerminal { .. } => 2,
            },
        )
    }
}
impl Sample for OriginFrame {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Ranged {
                    kind: sample::<RangedOriginKind>(),
                    range: sample::<SourceRange>(),
                    item: sample::<Option<StableItemId>>(),
                    label: sample::<Option<String>>(),
                },
                Self::Transformation {
                    kind: sample::<TransformationOriginKind>(),
                    item: sample::<Option<StableItemId>>(),
                    label: sample::<Option<String>>(),
                },
                Self::Inserted {
                    kind: sample::<InsertedNode>(),
                    anchor: Some(sample::<SourceRange>()),
                },
                Self::Inserted {
                    kind: sample::<InsertedNode>(),
                    anchor: None,
                },
                Self::AuthoredItem {
                    range: sample::<SourceRange>(),
                    start: krs_ir::Position::new(1, 1).expect("a one-based position"),
                    end: krs_ir::Position::new(2, 5).expect("a one-based position"),
                },
            ],
            4,
            "OriginFrame",
            |value| match value {
                Self::Ranged { .. } => 0,
                Self::Transformation { .. } => 1,
                Self::Inserted { .. } => 2,
                Self::AuthoredItem { .. } => 3,
            },
        )
    }
}
impl<
    S: Sample + Clone + Serialize + DeserializeOwned,
    D: Sample + Clone + Serialize + DeserializeOwned,
> Sample for ProductionAttribute<S, D>
{
    #[expect(
        clippy::too_many_lines,
        reason = "One sample per production-attribute variant."
    )]
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Documentation {
                    origin: sample::<NodeOrigin>(),
                    text: sample::<String>(),
                },
                Self::Function {
                    origin: sample::<NodeOrigin>(),
                },
                Self::Total {
                    origin: sample::<NodeOrigin>(),
                },
                Self::Hook {
                    origin: sample::<NodeOrigin>(),
                    operation: sample::<HookOperation>(),
                },
                Self::Alias {
                    origin: sample::<NodeOrigin>(),
                    recursive: true,
                },
                Self::Token {
                    origin: sample::<NodeOrigin>(),
                    lexical_precedence: sample::<Option<u32>>(),
                },
                Self::Group {
                    origin: sample::<NodeOrigin>(),
                    group: sample::<ProductionGroupId>(),
                },
                Self::Bracket {
                    origin: sample::<NodeOrigin>(),
                },
                Self::Avoid {
                    origin: sample::<NodeOrigin>(),
                },
                Self::Format {
                    origin: sample::<NodeOrigin>(),
                    fragments: sample::<Vec<FormatFragment>>(),
                },
                Self::Strictness {
                    origin: sample::<NodeOrigin>(),
                    kind: sample::<StrictnessKind>(),
                    using: sample::<Option<ProductionContextAliasReference>>(),
                    fields: sample::<Vec<ProductionFieldReference>>(),
                    result_sort: sample::<ProductionResultSort<S>>(),
                },
                Self::Internal {
                    origin: sample::<NodeOrigin>(),
                },
                Self::Program {
                    origin: sample::<NodeOrigin>(),
                },
                Self::Color {
                    origin: sample::<NodeOrigin>(),
                    value: sample::<String>(),
                },
                Self::Colors {
                    origin: sample::<NodeOrigin>(),
                    values: sample::<Vec<String>>(),
                },
                Self::Prefer {
                    origin: sample::<NodeOrigin>(),
                },
                Self::Overload {
                    origin: sample::<NodeOrigin>(),
                    target: sample::<D>(),
                },
                Self::Private {
                    origin: sample::<NodeOrigin>(),
                },
                Self::Memo {
                    origin: sample::<NodeOrigin>(),
                },
                Self::ListCons {
                    origin: sample::<NodeOrigin>(),
                    separator: sample::<String>(),
                    non_empty: sample::<bool>(),
                    terminator: sample::<D>(),
                },
                Self::ListTerminator {
                    origin: sample::<NodeOrigin>(),
                    cons: sample::<D>(),
                },
                Self::RawHook {
                    origin: sample::<NodeOrigin>(),
                    namespace: sample::<String>(),
                    name: sample::<String>(),
                },
                Self::FreshGenerator {
                    origin: sample::<NodeOrigin>(),
                },
                Self::Smtlib {
                    origin: sample::<NodeOrigin>(),
                    symbol: sample::<String>(),
                },
                Self::SmtHook {
                    origin: sample::<NodeOrigin>(),
                    template: sample::<Vec<SmtFragment>>(),
                },
                Self::Desugar {
                    origin: sample::<NodeOrigin>(),
                    recursive: true,
                },
                Self::Underspecified {
                    origin: sample::<NodeOrigin>(),
                    reason: sample::<String>(),
                },
                Self::SkippedOperand {
                    origin: sample::<NodeOrigin>(),
                    reason: sample::<String>(),
                },
                Self::Assumed {
                    origin: sample::<NodeOrigin>(),
                    reason: sample::<String>(),
                },
                Self::End {
                    origin: sample::<NodeOrigin>(),
                    class: krs_ir::EndClass::Refused,
                    role: krs_ir::EndRole::Reason,
                    form: krs_ir::EndForm::Constructor,
                    item: sample::<String>(),
                },
                Self::ProjectHook {
                    origin: sample::<NodeOrigin>(),
                    package: sample::<HookPackageName>(),
                    rust_path: sample::<String>(),
                    namespace: sample::<String>(),
                    name: sample::<String>(),
                    signature: sample::<HookFunctionSignature>(),
                },
                Self::TokenHook {
                    origin: sample::<NodeOrigin>(),
                    operation: sample::<TokenOperation>(),
                },
            ],
            32,
            "ProductionAttribute",
            |value| match value {
                Self::Documentation { .. } => 0,
                Self::Function { .. } => 1,
                Self::Total { .. } => 2,
                Self::Hook { .. } => 3,
                Self::Alias { .. } => 4,
                Self::Token { .. } => 5,
                Self::Group { .. } => 6,
                Self::Bracket { .. } => 7,
                Self::Avoid { .. } => 8,
                Self::Format { .. } => 9,
                Self::Strictness { .. } => 10,
                Self::Internal { .. } => 11,
                Self::Program { .. } => 12,
                Self::Color { .. } => 13,
                Self::Colors { .. } => 14,
                Self::Prefer { .. } => 15,
                Self::Overload { .. } => 16,
                Self::Private { .. } => 17,
                Self::Memo { .. } => 18,
                Self::ListCons { .. } => 19,
                Self::ListTerminator { .. } => 20,
                Self::RawHook { .. } => 21,
                Self::FreshGenerator { .. } => 22,
                Self::Smtlib { .. } => 23,
                Self::SmtHook { .. } => 24,
                Self::Desugar { .. } => 25,
                Self::Underspecified { .. } => 26,
                Self::SkippedOperand { .. } => 27,
                Self::Assumed { .. } => 28,
                Self::End { .. } => 29,
                Self::ProjectHook { .. } => 30,
                Self::TokenHook { .. } => 31,
            },
        )
    }
}
/// A constructor field's element type with a nested one, as in
/// `Map<Int, Set<Int>>`.
impl Sample for WireConstructorSortArgument {
    fn samples() -> Vec<Self> {
        vec![Self {
            sort: sample::<WireSortReference>(),
            arguments: vec![Self {
                sort: sample::<WireSortReference>(),
                arguments: Vec::new(),
            }],
        }]
    }
}
/// A descriptor element type with a nested one, as in `Map<Int, Set<Int>>`.
impl Sample for ConstructorSortArgumentDescriptor {
    fn samples() -> Vec<Self> {
        vec![Self {
            sort: sample::<DescriptorSortReference>(),
            arguments: vec![Self {
                sort: sample::<DescriptorSortReference>(),
                arguments: Vec::new(),
            }],
        }]
    }
}
/// A collection argument with a nested argument, as in `Map<Int, Set<Int>>`.
impl<S: Sample> Sample for ProtocolSortArgument<S> {
    fn samples() -> Vec<Self> {
        vec![Self {
            sort: sample::<S>(),
            arguments: vec![Self {
                sort: sample::<S>(),
                arguments: Vec::new(),
            }],
        }]
    }
}
impl<
    S: Sample + Clone + Serialize + DeserializeOwned,
    N: Sample + Clone + Serialize + DeserializeOwned,
> Sample for ProtocolCellContent<S, N>
{
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Leaf {
                    wrapper_key: sample::<ProvenanceKey>(),
                    wrapper: sample::<CellWrapper>(),
                    sort: sample::<S>(),
                    arguments: sample::<Vec<ProtocolSortArgument<S>>>(),
                },
                Self::Nested {
                    declaration: sample::<N>(),
                },
            ],
            2,
            "ProtocolCellContent",
            |value| match value {
                Self::Leaf { .. } => 0,
                Self::Nested { .. } => 1,
            },
        )
    }
}
impl<S: Sample + Clone + Serialize + DeserializeOwned> Sample
    for ProtocolContextAliasBindingKind<S>
{
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Here,
                Self::Term {
                    sort: sample::<S>(),
                },
                Self::KSequenceFrame,
                Self::MapFrame,
                Self::ConfigurationFrame,
            ],
            5,
            "ProtocolContextAliasBindingKind",
            |value| match value {
                Self::Here => 0,
                Self::Term { .. } => 1,
                Self::KSequenceFrame => 2,
                Self::MapFrame => 3,
                Self::ConfigurationFrame => 4,
            },
        )
    }
}
impl<
    I: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for ProtocolHeadRuleExtra<I, T>
{
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::HaveMap {
                    cell: sample::<I>(),
                    entries: sample::<Vec<ProtocolHeadRuleMapEntry<T>>>(),
                    rest_key: Some(sample::<ProvenanceKey>()),
                },
                Self::HaveMap {
                    cell: sample::<I>(),
                    entries: sample::<Vec<ProtocolHeadRuleMapEntry<T>>>(),
                    rest_key: None,
                },
                Self::UpdateMap {
                    cell: sample::<I>(),
                    base_binding: sample::<String>(),
                    update: sample::<T>(),
                },
                Self::RewriteCell {
                    cell: sample::<I>(),
                    result_key: Some(sample::<ProvenanceKey>()),
                    before: sample::<T>(),
                    after: Some(sample::<T>()),
                },
                Self::RewriteCell {
                    cell: sample::<I>(),
                    result_key: None,
                    before: sample::<T>(),
                    after: None,
                },
                Self::RewriteState {
                    cell: sample::<I>(),
                    result_key: Some(sample::<ProvenanceKey>()),
                    before: ProtocolRuleStateTerm::Absent,
                    after: Some(ProtocolRuleStateTerm::Present {
                        value: Box::new(ProtocolRuleStateTerm::Term(sample::<T>())),
                    }),
                },
                Self::RewriteList {
                    cell: sample::<I>(),
                    result_key: Some(sample::<ProvenanceKey>()),
                    before: ProtocolHeadRuleList {
                        items: vec![sample::<T>()],
                        rest: ProtocolHeadRuleListRest::Shared(None),
                        back: Vec::new(),
                    },
                    after: Some(ProtocolHeadRuleList {
                        items: Vec::new(),
                        rest: ProtocolHeadRuleListRest::Shared(None),
                        back: vec![sample::<T>()],
                    }),
                },
                Self::RewriteList {
                    cell: sample::<I>(),
                    result_key: Some(sample::<ProvenanceKey>()),
                    before: ProtocolHeadRuleList {
                        items: vec![sample::<T>()],
                        rest: ProtocolHeadRuleListRest::Term(sample::<T>()),
                        back: vec![sample::<T>()],
                    },
                    after: Some(ProtocolHeadRuleList {
                        items: vec![sample::<T>()],
                        rest: ProtocolHeadRuleListRest::Exact,
                        back: Vec::new(),
                    }),
                },
            ],
            5,
            "ProtocolHeadRuleExtra",
            |value| match value {
                Self::HaveMap { .. } => 0,
                Self::UpdateMap { .. } => 1,
                Self::RewriteCell { .. } => 2,
                Self::RewriteState { .. } => 3,
                Self::RewriteList { .. } => 4,
            },
        )
    }
}
impl<
    S: Sample + Clone + Serialize + DeserializeOwned,
    I: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for ProtocolHeadRuleBracketAlternative<S, I, T>
{
    fn samples() -> Vec<Self> {
        vec![Self {
            bindings: sample::<Vec<ProtocolHeadRuleBinding<S>>>(),
            extra: ProtocolHeadRuleExtra::RewriteState {
                cell: sample::<I>(),
                result_key: Some(sample::<ProvenanceKey>()),
                before: ProtocolRuleStateTerm::Instances(sample()),
                after: Some(ProtocolRuleStateTerm::Instances(sample())),
            },
        }]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolHeadRuleHead<T> {
    fn samples() -> Vec<Self> {
        vec![
            Self {
                items: vec![sample::<T>()],
                exact: false,
                tail_key: Some(sample::<ProvenanceKey>()),
                result: Some(sample::<ProtocolHeadRuleResult<T>>()),
            },
            Self {
                items: vec![sample::<T>()],
                exact: false,
                tail_key: None,
                result: None,
            },
            Self {
                items: Vec::new(),
                exact: true,
                tail_key: None,
                result: None,
            },
        ]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolHeadRuleResult<T> {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Replace(sample::<T>()),
                Self::Splice(sample::<ProtocolHeadRuleSplice<T>>()),
                Self::Erase,
            ],
            3,
            "ProtocolHeadRuleResult",
            |value| match value {
                Self::Replace(..) => 0,
                Self::Splice(..) => 1,
                Self::Erase => 2,
            },
        )
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolHeadRuleListRest<T> {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Exact,
                Self::Shared(Some(sample::<ProvenanceKey>())),
                Self::Shared(None),
                Self::Term(sample::<T>()),
            ],
            3,
            "ProtocolHeadRuleListRest",
            |value| match value {
                Self::Exact => 0,
                Self::Shared(..) => 1,
                Self::Term(..) => 2,
            },
        )
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolHeadRuleList<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            items: vec![sample::<T>()],
            rest: sample::<ProtocolHeadRuleListRest<T>>(),
            back: Vec::new(),
        }]
    }
}
impl<
    I: Sample + Clone + Serialize + DeserializeOwned,
    N: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for ProtocolInitializerCellContent<I, N, T>
{
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Leaf {
                    constructor_key: sample::<ProvenanceKey>(),
                    wrapper: sample::<CellWrapper>(),
                    value: sample::<T>(),
                },
                Self::NeutralLeaf {
                    constructor_key: sample::<ProvenanceKey>(),
                    value: sample::<T>(),
                },
                Self::Nested {
                    declaration: sample::<N>(),
                    children: sample::<Vec<ProtocolInitializerCell<I, N, T>>>(),
                },
            ],
            3,
            "ProtocolInitializerCellContent",
            |value| match value {
                Self::Leaf { .. } => 0,
                Self::NeutralLeaf { .. } => 1,
                Self::Nested { .. } => 2,
            },
        )
    }
    // Nested cells contain ProtocolInitializerCellContent again.
    fn first() -> Self {
        Self::Leaf {
            constructor_key: sample::<ProvenanceKey>(),
            wrapper: sample::<CellWrapper>(),
            value: sample::<T>(),
        }
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolInitializerStateTerm<T> {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Term(sample::<ProtocolInitializerTerm<T>>()),
                Self::KSequence(sample::<ProtocolKSequence<T>>()),
                Self::Map(sample::<ProtocolMap<T>>()),
            ],
            3,
            "ProtocolInitializerStateTerm",
            |value| match value {
                Self::Term(..) => 0,
                Self::KSequence(..) => 1,
                Self::Map(..) => 2,
            },
        )
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolMapBody<T> {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Empty {
                    explicit_dot: sample::<bool>(),
                },
                Self::Items {
                    items: sample::<Vec<ProtocolMapItem<T>>>(),
                },
                Self::Update {
                    base_key: sample::<ProvenanceKey>(),
                    base: sample::<ProtocolInitializerTerm<T>>(),
                    key_key: sample::<ProvenanceKey>(),
                    key: sample::<ProtocolInitializerTerm<T>>(),
                    value_key: sample::<ProvenanceKey>(),
                    value: sample::<ProtocolInitializerTerm<T>>(),
                },
            ],
            3,
            "ProtocolMapBody",
            |value| match value {
                Self::Empty { .. } => 0,
                Self::Items { .. } => 1,
                Self::Update { .. } => 2,
            },
        )
    }
}
impl<S: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolRuleBindingKind<S> {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Term {
                    sort: sample::<S>(),
                },
                Self::KSequenceFrame,
                Self::MapFrame,
                Self::ConfigurationFrame,
                Self::InstancesFrame,
            ],
            5,
            "ProtocolRuleBindingKind",
            |value| match value {
                Self::Term { .. } => 0,
                Self::KSequenceFrame => 1,
                Self::MapFrame => 2,
                Self::ConfigurationFrame => 3,
                Self::InstancesFrame => 4,
            },
        )
    }
}
impl Sample for ProtocolRuleFrame {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Exact,
                Self::Anonymous {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Bind {
                    key: sample::<ProvenanceKey>(),
                    binding: sample::<String>(),
                },
                Self::Reuse {
                    key: sample::<ProvenanceKey>(),
                    binding: sample::<String>(),
                },
            ],
            4,
            "ProtocolRuleFrame",
            |value| match value {
                Self::Exact => 0,
                Self::Anonymous { .. } => 1,
                Self::Bind { .. } => 2,
                Self::Reuse { .. } => 3,
            },
        )
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolRuleMapBody<T> {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Empty {
                    explicit_dot: sample::<bool>(),
                },
                Self::Items {
                    items: sample::<Vec<ProtocolRuleMapItem<T>>>(),
                    remainder: sample::<ProtocolRuleFrame>(),
                },
                Self::Update {
                    base_key: sample::<ProvenanceKey>(),
                    base: sample::<T>(),
                    key_key: sample::<ProvenanceKey>(),
                    key: sample::<T>(),
                    value_key: sample::<ProvenanceKey>(),
                    value: sample::<T>(),
                },
            ],
            3,
            "ProtocolRuleMapBody",
            |value| match value {
                Self::Empty { .. } => 0,
                Self::Items { .. } => 1,
                Self::Update { .. } => 2,
            },
        )
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolRuleStateTerm<T> {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Term(sample::<T>()),
                Self::KSequence(sample::<ProtocolRuleKSequence<T>>()),
                Self::Map(sample::<ProtocolRuleMap<T>>()),
                Self::Group(sample::<T>()),
                Self::Record(sample::<ProtocolRuleRecord<T>>()),
                Self::Present {
                    value: Box::new(Self::Term(sample::<T>())),
                },
                Self::Absent,
                Self::Instances(sample::<ProtocolRuleInstances<T>>()),
            ],
            8,
            "ProtocolRuleStateTerm",
            |value| match value {
                Self::Term(..) => 0,
                Self::KSequence(..) => 1,
                Self::Map(..) => 2,
                Self::Group(..) => 3,
                Self::Record(..) => 4,
                Self::Present { .. } => 5,
                Self::Absent => 6,
                Self::Instances(..) => 7,
            },
        )
    }
}
impl Sample for RustVisibility {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Inherited,
                Self::Public,
                Self::Restricted {
                    path: sample::<String>(),
                    explicit_in: sample::<bool>(),
                },
            ],
            3,
            "RustVisibility",
            |value| match value {
                Self::Inherited => 0,
                Self::Public => 1,
                Self::Restricted { .. } => 2,
            },
        )
    }
}
impl Sample for SemanticSortRef {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Declared(sample::<StableItemId>()),
                Self::Builtin(sample::<BuiltinSort>()),
                Self::Cell(sample::<StableItemId>()),
                Self::LeafCell(sample::<SemanticId>()),
                Self::CellCollection(sample::<SemanticId>()),
                Self::Parameter(krs_ir_levels::SortParameterId::new("S")),
            ],
            6,
            "SemanticSortRef",
            |value| match value {
                Self::Declared(..) => 0,
                Self::Builtin(..) => 1,
                Self::Cell(..) => 2,
                Self::LeafCell(..) => 3,
                Self::CellCollection(..) => 4,
                Self::Parameter(..) => 5,
            },
        )
    }
}
impl Sample for SemanticTermKind {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Variable {
                    variable: sample::<SemanticId>(),
                },
                Self::Application {
                    head_instance_fixed: false,
                    instance: Vec::new(),
                    application: sample::<SemanticApplicationRef>(),
                    arguments: sample::<Vec<SemanticTerm>>(),
                },
                Self::Token {
                    value: sample::<String>(),
                },
                Self::KSequence {
                    item_sort: sample::<SemanticSortRef>(),
                    items: sample::<Vec<SemanticTerm>>(),
                },
                Self::Map(Box::new(MapOperands::Items(NonEmpty::new(
                    MapEntry {
                        key: sample::<SemanticTerm>(),
                        value: sample::<SemanticTerm>(),
                    },
                    Vec::new(),
                )))),
                Self::Map(Box::new(MapOperands::ItemsWithRest {
                    items: NonEmpty::new(
                        MapEntry {
                            key: sample::<SemanticTerm>(),
                            value: sample::<SemanticTerm>(),
                        },
                        Vec::new(),
                    ),
                    rest: sample::<SemanticTerm>(),
                })),
                Self::List(Box::new(ListOperands::Item {
                    element: sample::<SemanticTerm>(),
                })),
                Self::Set(Box::new(SetOperands::Item {
                    element: sample::<SemanticTerm>(),
                })),
                Self::Cell {
                    cell: sample::<SemanticId>(),
                    children: sample::<Vec<SemanticTerm>>(),
                },
                Self::Rewrite {
                    from: sample::<Box<SemanticTerm>>(),
                    to: sample::<Box<SemanticTerm>>(),
                },
                Self::As {
                    alias: sample::<SemanticId>(),
                    pattern: sample::<Box<SemanticTerm>>(),
                },
                Self::Or {
                    alternatives: AtLeastTwo::new(
                        sample::<SemanticTerm>(),
                        sample::<SemanticTerm>(),
                        Vec::new(),
                    ),
                },
                Self::Matches {
                    subject: sample::<Box<SemanticTerm>>(),
                    pattern: sample::<Box<SemanticTerm>>(),
                    binds: vec![sample::<SemanticId>()],
                },
                Self::Let {
                    pattern: sample::<Box<SemanticTerm>>(),
                    value: sample::<Box<SemanticTerm>>(),
                    body: sample::<Box<SemanticTerm>>(),
                    binds: vec![sample::<SemanticId>()],
                },
            ],
            13,
            "SemanticTermKind",
            |value| match value {
                Self::Variable { .. } => 0,
                Self::Application { .. } => 1,
                Self::Token { .. } => 2,
                Self::KSequence { .. } => 3,
                Self::Map(_) => 4,
                Self::List(_) => 5,
                Self::Set(_) => 6,
                Self::Cell { .. } => 7,
                Self::Rewrite { .. } => 8,
                Self::As { .. } => 9,
                Self::Or { .. } => 10,
                Self::Matches { .. } => 11,
                Self::Let { .. } => 12,
            },
        )
    }
}
impl Sample for WireGrammarDescriptor {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Production(sample::<WireProduction>()),
                Self::Subsort {
                    key: sample::<ProvenanceKey>(),
                    subsort: sample::<WireSortReference>(),
                    supersort: sample::<WireSortReference>(),
                },
                Self::Precedence {
                    key: sample::<ProvenanceKey>(),
                    chains: sample::<Vec<DescriptorPrecedenceChain>>(),
                    prune_empty_groups: true,
                },
                Self::Associativity {
                    key: sample::<ProvenanceKey>(),
                    sentences: sample::<Vec<DescriptorAssociativitySentence>>(),
                    prune_empty_groups: true,
                },
                Self::Tokens {
                    productions: vec![sample::<WireProduction>()],
                },
                Self::Lexical {
                    lexicals: sample::<Vec<DescriptorLexical>>(),
                },
                Self::Layout {
                    regexes: sample::<Vec<DescriptorLayoutRegex>>(),
                },
                Self::RawSentence {
                    key: sample::<ProvenanceKey>(),
                    kind: sample::<RawSentenceKind>(),
                    text: sample::<String>(),
                    line: sample::<u32>(),
                    column: sample::<u32>(),
                    text_start: Some(krs_ir::Position::new(1, 14).expect("a one-based position")),
                },
                Self::SpecModule {
                    key: sample::<ProvenanceKey>(),
                    name: Some(sample::<DescriptorSpecModuleName>()),
                    imports: sample::<Vec<DescriptorModuleImport>>(),
                },
            ],
            9,
            "WireGrammarDescriptor",
            |value| match value {
                Self::Production(..) => 0,
                Self::Subsort { .. } => 1,
                Self::Precedence { .. } => 2,
                Self::Associativity { .. } => 3,
                Self::Tokens { .. } => 4,
                Self::Lexical { .. } => 5,
                Self::Layout { .. } => 6,
                Self::RawSentence { .. } => 7,
                Self::SpecModule { .. } => 8,
            },
        )
    }
}
impl Sample for WireProductionAttribute {
    #[expect(
        clippy::too_many_lines,
        reason = "One sample per production-attribute variant."
    )]
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Documentation {
                    key: sample::<ProvenanceKey>(),
                    text: sample::<String>(),
                },
                Self::Function {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Total {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Hook {
                    key: sample::<ProvenanceKey>(),
                    operation: sample::<HookOperation>(),
                },
                Self::Alias {
                    key: sample::<ProvenanceKey>(),
                    recursive: sample::<Option<ProvenanceKey>>(),
                },
                Self::Token {
                    key: sample::<ProvenanceKey>(),
                    lexical_precedence: sample::<Option<DescriptorLexicalPrecedence>>(),
                },
                Self::Group {
                    reference: sample::<DescriptorGroupReference>(),
                },
                Self::Bracket {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Avoid {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Format {
                    key: sample::<ProvenanceKey>(),
                    fragments: sample::<Vec<DescriptorFormatFragment>>(),
                },
                Self::Strictness {
                    key: sample::<ProvenanceKey>(),
                    kind: sample::<StrictnessKind>(),
                    using: sample::<Option<WireContextAliasReference>>(),
                    fields: sample::<Vec<DescriptorFieldReference>>(),
                    result_sort: sample::<Box<WireSortReference>>(),
                },
                Self::Internal {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Program {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Color {
                    key: sample::<ProvenanceKey>(),
                    value: sample::<String>(),
                },
                Self::Colors {
                    key: sample::<ProvenanceKey>(),
                    values: sample::<Vec<DescriptorColorEntry>>(),
                },
                Self::Prefer {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Overload {
                    target: sample::<WireApplicationReference>(),
                },
                Self::Memo {
                    key: sample::<ProvenanceKey>(),
                },
                Self::ListCons {
                    key: sample::<ProvenanceKey>(),
                    separator_key: sample::<ProvenanceKey>(),
                    separator: sample::<String>(),
                    non_empty: sample::<Option<ProvenanceKey>>(),
                    terminator: sample::<WireApplicationReference>(),
                },
                Self::ListTerminator {
                    cons: sample::<WireApplicationReference>(),
                },
                Self::ConsList {
                    key: sample::<ProvenanceKey>(),
                    empty: sample::<WireApplicationReference>(),
                },
                Self::RawHook {
                    key: sample::<ProvenanceKey>(),
                    namespace: sample::<String>(),
                    name: sample::<String>(),
                },
                Self::FreshGenerator {
                    key: sample::<ProvenanceKey>(),
                },
                Self::Smtlib {
                    key: sample::<ProvenanceKey>(),
                    symbol: sample::<String>(),
                },
                Self::SmtHook {
                    key: sample::<ProvenanceKey>(),
                    template: sample::<Vec<DescriptorSmtFragment>>(),
                },
                Self::Desugar {
                    key: sample::<ProvenanceKey>(),
                    recursive: sample::<Option<ProvenanceKey>>(),
                },
                Self::Underspecified {
                    key: sample::<ProvenanceKey>(),
                    reason: sample::<String>(),
                },
                Self::SkippedOperand {
                    key: sample::<ProvenanceKey>(),
                    reason: sample::<String>(),
                },
                Self::Assumed {
                    key: sample::<ProvenanceKey>(),
                    reason: sample::<String>(),
                },
                Self::End {
                    key: sample::<ProvenanceKey>(),
                    class: krs_ir::EndClass::Refused,
                    role: krs_ir::EndRole::Reason,
                    form: krs_ir::EndForm::Constructor,
                    item: sample::<String>(),
                },
                Self::ProjectHook {
                    function: sample::<WireHookReference>(),
                },
            ],
            31,
            "WireProductionAttribute",
            |value| match value {
                Self::Documentation { .. } => 0,
                Self::Function { .. } => 1,
                Self::Total { .. } => 2,
                Self::Hook { .. } => 3,
                Self::Alias { .. } => 4,
                Self::Token { .. } => 5,
                Self::Group { .. } => 6,
                Self::Bracket { .. } => 7,
                Self::Avoid { .. } => 8,
                Self::Format { .. } => 9,
                Self::Strictness { .. } => 10,
                Self::Internal { .. } => 11,
                Self::Program { .. } => 12,
                Self::Color { .. } => 13,
                Self::Colors { .. } => 14,
                Self::Prefer { .. } => 15,
                Self::Overload { .. } => 16,
                Self::Memo { .. } => 17,
                Self::ListCons { .. } => 18,
                Self::ListTerminator { .. } => 19,
                Self::RawHook { .. } => 20,
                Self::FreshGenerator { .. } => 21,
                Self::Smtlib { .. } => 22,
                Self::SmtHook { .. } => 23,
                Self::Desugar { .. } => 24,
                Self::Underspecified { .. } => 25,
                Self::SkippedOperand { .. } => 27,
                Self::Assumed { .. } => 28,
                Self::ConsList { .. } => 26,
                Self::End { .. } => 29,
                Self::ProjectHook { .. } => 30,
            },
        )
    }
}
impl Sample for WireProductionItem {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Terminal {
                    key: sample::<ProvenanceKey>(),
                    text: sample::<String>(),
                },
                Self::NonTerminal {
                    key: sample::<ProvenanceKey>(),
                    field_key: sample::<ProvenanceKey>(),
                    declaration_key: sample::<Option<ProvenanceKey>>(),
                    field: sample::<ProductionFieldId>(),
                    sort: sample::<Box<WireSortReference>>(),
                },
                Self::RegexTerminal {
                    key: sample::<ProvenanceKey>(),
                    precede_regex: sample::<Option<String>>(),
                    regex: sample::<String>(),
                    follow_regex: sample::<Option<String>>(),
                },
            ],
            3,
            "WireProductionItem",
            |value| match value {
                Self::Terminal { .. } => 0,
                Self::NonTerminal { .. } => 1,
                Self::RegexTerminal { .. } => 2,
            },
        )
    }
}
impl Sample for WireProductionOwner {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Constructor {
                    constructor: sample::<WireApplicationReference>(),
                },
                Self::TokenSort {
                    sort: sample::<WireSortReference>(),
                },
                Self::BracketSort {
                    sort: sample::<WireSortReference>(),
                },
            ],
            3,
            "WireProductionOwner",
            |value| match value {
                Self::Constructor { .. } => 0,
                Self::TokenSort { .. } => 1,
                Self::BracketSort { .. } => 2,
            },
        )
    }
}
impl Sample for WireTerm {
    #[expect(
        clippy::too_many_lines,
        reason = "One sample per descriptor-term variant."
    )]
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Variable {
                    key: sample::<ProvenanceKey>(),
                    path_key: sample::<ProvenanceKey>(),
                    name: sample::<String>(),
                },
                Self::Application {
                    instance: Vec::new(),
                    head_class: sample::<DescriptorApplicationHeadClass>(),
                    reference: sample::<WireApplicationReference>(),
                    path_key: sample::<ProvenanceKey>(),
                    arguments: sample::<Vec<WireTermArgument>>().try_into().unwrap(),
                    update: Some(Box::new(sample::<WireTerm>())),
                    open: true,
                },
                Self::Literal {
                    key: sample::<ProvenanceKey>(),
                    literal: sample::<DescriptorLiteral>(),
                },
                Self::Wildcard {
                    key: sample::<ProvenanceKey>(),
                },
                Self::BuiltinToken {
                    key: sample::<ProvenanceKey>(),
                    sort: sample::<BuiltinSort>(),
                    value: sample::<String>(),
                },
                Self::Anonymous {
                    key: sample::<ProvenanceKey>(),
                    sort: sample::<WireSortReference>(),
                    spelling_key: sample::<ProvenanceKey>(),
                    spelling: sample::<String>(),
                },
                Self::OrBool {
                    key: sample::<ProvenanceKey>(),
                    arguments: AtLeastTwo::new(
                        sample::<WireTerm>(),
                        sample::<WireTerm>(),
                        Vec::new(),
                    ),
                },
                Self::Cell {
                    key: sample::<ProvenanceKey>(),
                    path_key: sample::<ProvenanceKey>(),
                    declaration: sample::<WireTypeReference>(),
                    fields: sample::<Vec<WireCellTermField>>(),
                    open: true,
                    update: Some(Box::new(sample::<WireTerm>())),
                },
                Self::Lexeme {
                    key: sample::<ProvenanceKey>(),
                    sort: sample::<WireSortReference>(),
                    text: sample::<String>(),
                },
                Self::SortTest {
                    key: sample::<ProvenanceKey>(),
                    kind: SortTestKind::Predicate,
                    sort: sample::<WireSortReference>(),
                    operand: Box::new(sample::<WireTerm>()),
                },
                Self::SortTest {
                    key: sample::<ProvenanceKey>(),
                    kind: SortTestKind::Projection,
                    sort: sample::<WireSortReference>(),
                    operand: Box::new(sample::<WireTerm>()),
                },
                Self::As {
                    key: sample::<ProvenanceKey>(),
                    binding_key: sample::<ProvenanceKey>(),
                    name: sample::<String>(),
                    pattern: Box::new(sample::<WireTerm>()),
                },
                Self::Or {
                    key: sample::<ProvenanceKey>(),
                    alternatives: AtLeastTwo::new(
                        sample::<WireTerm>(),
                        sample::<WireTerm>(),
                        Vec::new(),
                    ),
                },
                Self::Matches {
                    key: sample::<ProvenanceKey>(),
                    subject: Box::new(sample::<WireTerm>()),
                    pattern: Box::new(sample::<WireTerm>()),
                },
                Self::Let {
                    key: sample::<ProvenanceKey>(),
                    pattern: Box::new(sample::<WireTerm>()),
                    sort: Some(sample::<WireSortReference>()),
                    value: Box::new(sample::<WireTerm>()),
                    body: Box::new(sample::<WireTerm>()),
                },
                Self::Let {
                    key: sample::<ProvenanceKey>(),
                    pattern: Box::new(sample::<WireTerm>()),
                    sort: None,
                    value: Box::new(sample::<WireTerm>()),
                    body: Box::new(sample::<WireTerm>()),
                },
                Self::Closure {
                    key: sample::<ProvenanceKey>(),
                    binder_key: sample::<ProvenanceKey>(),
                    name: sample::<String>(),
                    sort: sample::<WireSortReference>(),
                    body: Box::new(sample::<WireTerm>()),
                },
                Self::Rewrite {
                    key: sample::<ProvenanceKey>(),
                    from_key: sample::<ProvenanceKey>(),
                    to_key: sample::<ProvenanceKey>(),
                    from: Box::new(sample::<WireTerm>()),
                    to: Some(Box::new(sample::<WireTerm>())),
                },
                Self::Rewrite {
                    key: sample::<ProvenanceKey>(),
                    from_key: sample::<ProvenanceKey>(),
                    to_key: sample::<ProvenanceKey>(),
                    from: Box::new(sample::<WireTerm>()),
                    to: None,
                },
                Self::KeptRest {
                    key: sample::<ProvenanceKey>(),
                },
                Self::MapEntries {
                    key: sample::<ProvenanceKey>(),
                    entries: sample::<Vec<WireMapTermEntry>>(),
                    rest: Some(Box::new(sample::<WireTerm>())),
                },
            ],
            18,
            "WireTerm",
            |value| match value {
                Self::Variable { .. } => 0,
                Self::Application { .. } => 1,
                Self::Literal { .. } => 2,
                Self::Wildcard { .. } => 3,
                Self::BuiltinToken { .. } => 4,
                Self::Anonymous { .. } => 5,
                Self::OrBool { .. } => 6,
                Self::Cell { .. } => 7,
                Self::Lexeme { .. } => 8,
                Self::SortTest { .. } => 9,
                Self::As { .. } => 10,
                Self::Or { .. } => 11,
                Self::Matches { .. } => 12,
                Self::Let { .. } => 13,
                Self::Closure { .. } => 14,
                Self::Rewrite { .. } => 15,
                Self::KeptRest { .. } => 16,
                Self::MapEntries { .. } => 17,
            },
        )
    }
    // Recursive WireTerm variants need a terminal first sample.
    fn first() -> Self {
        Self::Variable {
            key: sample::<ProvenanceKey>(),
            path_key: sample::<ProvenanceKey>(),
            name: sample::<String>(),
        }
    }
}
impl Sample for WireTermArgument {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Positional {
                    value: sample::<Box<WireTerm>>(),
                },
                Self::Named {
                    key: sample::<ProvenanceKey>(),
                    field: sample::<ProductionFieldId>(),
                    value: sample::<Box<WireTerm>>(),
                },
            ],
            2,
            "WireTermArgument",
            |value| match value {
                Self::Positional { .. } => 0,
                Self::Named { .. } => 1,
            },
        )
    }
}
impl Sample for Descriptor {
    fn samples() -> Vec<Self> {
        // The sample payload, a sort, anchors its declaration (the sample
        // key) and its parent reference.
        let payload = sample::<DescriptorPayload>();
        let primary = sample::<ProvenanceKey>();
        let mut keys = krs_ir::testing::declaration_keys(&payload);
        keys.insert(primary.clone());
        let provenance = DescriptorProvenance::new(
            primary,
            keys.into_iter()
                .map(|key| DescriptorNodeOrigin::new(key, sample::<OriginStack>()))
                .collect(),
        )
        .unwrap();
        vec![krs_ir::testing::descriptor(
            sample::<StableItemId>(),
            sample::<BTreeMap<String, Option<String>>>(),
            provenance,
            payload,
        )]
    }
}
impl Sample for DefinitionRuleBody {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Term(sample::<IrRewrite<DefinitionLevel>>()),
                Self::Configuration(
                    sample::<FixedConfigurationRewrite<SymbolId, DefinitionTerm>>(),
                ),
            ],
            2,
            "DefinitionRuleBody",
            |value| match value {
                Self::Term(..) => 0,
                Self::Configuration(..) => 1,
            },
        )
    }
}
impl Sample for SemanticRuleBody {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Term(sample::<IrRewrite<SemanticLevel>>()),
                Self::Configuration(
                    sample::<FixedConfigurationRewrite<SemanticId, SemanticTerm>>(),
                ),
            ],
            2,
            "SemanticRuleBody",
            |value| match value {
                Self::Term(..) => 0,
                Self::Configuration(..) => 1,
            },
        )
    }
}
impl Sample for ConstructorDescriptor {
    fn samples() -> Vec<Self> {
        vec![Self {
            parameters: Vec::new(),
            sort: sample::<DescriptorSortRef>(),
            fields: sample::<Vec<ConstructorFieldDescriptor>>(),
            arguments: sample::<Vec<ConstructorSortArgumentDescriptor>>(),
        }]
    }
}
impl Sample for ConstructorFieldDescriptor {
    fn samples() -> Vec<Self> {
        vec![Self {
            name: sample::<String>(),
            sort: DescriptorSortReference {
                key: ProvenanceRole::ConstructorFieldSort.key(0),
                sort: sample::<DescriptorSortRef>(),
            },
            arguments: sample::<Vec<ConstructorSortArgumentDescriptor>>(),
        }]
    }
}
impl Sample for ContextAliasSentence {
    fn samples() -> Vec<Self> {
        vec![
            Self::new(
                sample::<NodeOrigin>(),
                sample::<StableItemId>(),
                sample::<NodeOrigin>(),
                sample::<String>(),
                sample::<NodeOrigin>(),
                sample::<SemanticId>(),
                sample::<Vec<DefinitionVariable>>(),
                sample::<FixedConfigurationPattern<SymbolId, DefinitionTerm>>(),
            )
            .with_result(Some(IrEvaluationResult::new(
                sample::<NodeOrigin>(),
                sample::<DefinitionSortRef>(),
            ))),
        ]
    }
}
impl Sample for DefinitionClaim {
    fn samples() -> Vec<Self> {
        vec![
            Self::new(
                sample::<NodeOrigin>(),
                sample::<crate::ClaimModality>(),
                sample::<Option<NodeOrigin>>(),
                sample::<Vec<DefinitionScopedBinder>>(),
            )
            .with_pattern(Some(sample::<PatternDecl>())),
        ]
    }
}
impl Sample for DefinitionEvaluationStep {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<NodeOrigin>(),
            sample::<EvaluationKind>(),
            sample::<NodeOrigin>(),
            sample::<SemanticId>(),
            Some(IrEvaluationResult::new(
                sample::<NodeOrigin>(),
                sample::<DefinitionSortRef>(),
            )),
        )]
    }
}
impl Sample for IrEvaluationResult<SemanticLevel> {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<NodeOrigin>(),
            sample::<SemanticSortRef>(),
        )]
    }
}
impl Sample for SemanticEvaluationStep {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<NodeOrigin>(),
            sample::<EvaluationKind>(),
            sample::<NodeOrigin>(),
            sample::<SemanticId>(),
            Some(IrEvaluationResult::new(
                sample::<NodeOrigin>(),
                sample::<SemanticSortRef>(),
            )),
        )]
    }
}
impl Sample for DefinitionScopedBinder {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<NodeOrigin>(),
            sample::<NodeOrigin>(),
            sample::<SemanticId>(),
            sample::<NodeOrigin>(),
            sample::<DefinitionSortRef>(),
        )]
    }
}
impl Sample for DefinitionModule {
    fn samples() -> Vec<Self> {
        let cell = SymbolId::new("definition.cell").unwrap();
        let sort = DefinitionSortRef::Builtin(BuiltinSort::Int);
        let configuration = FixedConfiguration::new(
            sample_origin("definition.configuration"),
            SemanticId::new("definition.configuration").unwrap(),
            ConfigurationRoot::GeneratedTop,
            vec![
                FixedCell::leaf(
                    sample_origin("definition.cell"),
                    cell.clone(),
                    "cell",
                    vec![],
                    sort.clone(),
                )
                .unwrap()
                .with_field("cell"),
            ],
            sample_origin("definition.initializer"),
            SemanticId::new("definition.initializer").unwrap(),
            vec![],
            vec![FixedInitializerCell::term(
                sample_origin("definition.initializer.cell"),
                cell,
                DefinitionTerm::token(sample_origin("definition.token"), sort, "1").unwrap(),
            )],
        )
        .unwrap();
        vec![Self::new(
            sample_origin("definition.module"),
            sample::<ModuleId>(),
            vec![],
            vec![],
            vec![DefinitionSentence::Configuration(configuration)],
        )]
    }
}
impl Sample for DefinitionRuleCondition {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<NodeOrigin>(),
            sample::<DefinitionTerm>(),
        )]
    }
}
impl Sample for DefinitionVariable {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<SemanticId>(),
            sample::<DefinitionSortRef>(),
        )]
    }
}
impl Sample for DescriptorApplicationReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            application: sample::<DescriptorApplicationRef>(),
        }]
    }
}
impl Sample for DescriptorCellTermField {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            field: sample::<ProductionFieldId>(),
            value: sample::<Box<DescriptorTerm>>(),
        }]
    }
}
impl Sample for DescriptorMapTermEntry {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<Box<DescriptorTerm>>(),
            value: sample::<Box<DescriptorTerm>>(),
        }]
    }
}
impl Sample for DescriptorClaim {
    fn samples() -> Vec<Self> {
        vec![Self {
            declaration_key: sample::<ProvenanceKey>(),
            modality_key: sample::<ProvenanceKey>(),
            modality: sample::<ClaimModality>(),
            circularity_key: sample::<Option<ProvenanceKey>>(),
            trusted_key: sample::<Option<ProvenanceKey>>(),
            universals: sample::<Vec<DescriptorClaimBinder>>(),
            existentials: sample::<Vec<DescriptorClaimBinder>>(),
            ensures: sample::<Option<DescriptorRuleCondition>>(),
            or_bool_keys: sample::<Vec<ProvenanceKey>>(),
            pattern: Some(sample::<PatternDecl>()),
        }]
    }
}
impl Sample for DescriptorClaimBinder {
    fn samples() -> Vec<Self> {
        vec![Self {
            declaration_key: sample::<ProvenanceKey>(),
            name_key: sample::<ProvenanceKey>(),
            name: sample::<String>(),
            sort: sample::<DescriptorSortReference>(),
        }]
    }
}
impl Sample for EvaluationKind {
    fn samples() -> Vec<Self> {
        vec![Self::Heat]
    }
}
impl Sample for DescriptorEvaluationStep {
    fn samples() -> Vec<Self> {
        vec![Self {
            kind: sample::<EvaluationKind>(),
            key: sample::<ProvenanceKey>(),
            hole_key: sample::<ProvenanceKey>(),
            hole: sample::<String>(),
            result: sample::<Option<DescriptorSortReference>>(),
        }]
    }
}
impl Sample for WireEvaluationStep {
    fn samples() -> Vec<Self> {
        vec![Self {
            kind: sample::<EvaluationKind>(),
            key: sample::<ProvenanceKey>(),
            hole_key: sample::<ProvenanceKey>(),
            hole: sample::<String>(),
            result: sample::<Option<WireSortReference>>(),
        }]
    }
}
impl Sample for DescriptorConfigurationRule {
    fn samples() -> Vec<Self> {
        vec![Self {
            sentence_kind: sample::<ConfigurationSentenceKind>(),
            label: sample::<Option<DescriptorRuleLabel>>(),
            priority: sample::<Option<crate::DescriptorRulePriority>>(),
            nondet: sample::<Option<DescriptorNondetGroup>>(),
            skipped_operand: sample::<Option<DescriptorSkippedOperand>>(),
            requires: sample::<Option<DescriptorRuleCondition>>(),
            claim: sample::<Option<DescriptorClaim>>(),
            pattern_key: sample::<ProvenanceKey>(),
            subject_configuration: sample::<DescriptorConfigurationReference>(),
            result_key: Some(sample::<ProvenanceKey>()),
            result_configuration: Some(sample::<DescriptorConfigurationReference>()),
            bindings: sample::<Vec<DescriptorRuleBinding>>(),
            subject: sample::<DescriptorRuleCells>(),
            result: Some(sample::<DescriptorRuleCells>()),
            existentials: sample(),
            ensures: sample(),
            fresh: sample(),
            evaluation: sample(),
        }]
    }
}
impl Sample for DescriptorContextAlias {
    fn samples() -> Vec<Self> {
        vec![Self {
            declaration_key: sample::<ProvenanceKey>(),
            name_key: sample::<ProvenanceKey>(),
            name: sample::<String>(),
            here_key: sample::<ProvenanceKey>(),
            here: sample::<String>(),
            pattern_key: sample::<ProvenanceKey>(),
            configuration: sample::<DescriptorConfigurationReference>(),
            bindings: sample::<Vec<ProtocolContextAliasBinding<DescriptorSortReference>>>(),
            pattern: sample::<DescriptorRuleCells>(),
            result: sample::<Option<DescriptorSortReference>>(),
        }]
    }
}
impl Sample for DescriptorFunctionContext {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            configuration: sample::<DescriptorConfigurationReference>(),
            bindings: sample::<Vec<ProtocolRuleBinding<DescriptorSortReference>>>(),
            cells: sample::<DescriptorRuleCells>(),
        }]
    }
}
impl Sample for WireFunctionContext {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            configuration: sample::<WireConfigurationReference>(),
            bindings: sample::<Vec<ProtocolRuleBinding<WireSortReference>>>(),
            cells: sample::<WireRuleCells>(),
        }]
    }
}
impl Sample for SemanticFunctionContext {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<NodeOrigin>(),
            sample::<FixedConfigurationPattern<SemanticId, SemanticTerm>>(),
        )]
    }
}
impl Sample for DefinitionFunctionContext {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<NodeOrigin>(),
            sample::<FixedConfigurationPattern<SymbolId, DefinitionTerm>>(),
        )]
    }
}
impl Sample for DescriptorFixedConfiguration {
    fn samples() -> Vec<Self> {
        vec![Self {
            root: sample::<DescriptorConfigurationRoot>(),
            declaration: sample::<DescriptorConfigurationDeclaration>(),
            initializer: sample::<DescriptorConfigurationInitializer>(),
        }]
    }
}
impl Sample for DescriptorFormatFragment {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            fragment: sample::<FormatFragment>(),
        }]
    }
}
impl Sample for DescriptorSmtFragment {
    fn samples() -> Vec<Self> {
        vec![
            Self {
                key: None,
                fragment: SmtFragment::Text(sample::<String>()),
            },
            Self {
                key: Some(sample::<ProvenanceKey>()),
                fragment: SmtFragment::Field(sample::<ProductionFieldId>()),
            },
        ]
    }
}
impl Sample for SmtFragment {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Text(sample::<String>()),
                Self::Field(sample::<ProductionFieldId>()),
            ],
            2,
            "SmtFragment",
            |value| match value {
                Self::Text(..) => 0,
                Self::Field(..) => 1,
            },
        )
    }
}
impl Sample for DescriptorHeadRule {
    fn samples() -> Vec<Self> {
        vec![Self {
            sentence_kind: sample::<SentenceKind>(),
            label: sample::<Option<DescriptorRuleLabel>>(),
            priority: sample::<Option<DescriptorRulePriority>>(),
            nondet: sample::<Option<DescriptorNondetGroup>>(),
            skipped_operand: sample::<Option<DescriptorSkippedOperand>>(),
            pattern_key: sample::<ProvenanceKey>(),
            result_key: sample::<ProvenanceKey>(),
            head_sort: sample::<Option<DescriptorSortReference>>(),
            configuration: sample::<StableItemId>(),
            configuration_key: sample::<Option<ProvenanceKey>>(),
            subject: Some(sample::<DescriptorSubject>()),
            result_type_key: sample::<ProvenanceKey>(),
            computation_cell: sample::<Option<DescriptorComputationCell>>(),
            bindings: sample::<Vec<DescriptorHeadRuleBinding>>(),
            head: sample::<Option<ProtocolHeadRuleHead<DescriptorTerm>>>(),
            requires: sample::<Option<DescriptorRuleCondition>>(),
            extras: sample::<Vec<DescriptorHeadRuleExtra>>(),
            existentials: sample(),
            ensures: sample(),
            fresh: sample(),
            evaluation: sample(),
            claim: Some(sample::<HeadRuleClaim>()),
        }]
    }
}
impl Sample for DescriptorNodeOrigin {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            origin: sample::<OriginStack>(),
        }]
    }
}
impl Sample for DescriptorProduction {
    fn samples() -> Vec<Self> {
        vec![Self {
            parameters: Vec::new(),
            key: sample::<ProvenanceKey>(),
            template_key: sample::<Option<ProvenanceKey>>(),
            owner: sample::<DescriptorProductionOwner>(),
            result_sort: sample::<DescriptorSortReference>(),
            items: sample::<Vec<DescriptorProductionItem>>(),
            attributes: sample::<Vec<DescriptorProductionAttribute>>(),
        }]
    }
}
impl Sample for DescriptorRuleCondition {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            term: sample::<DescriptorTerm>(),
        }]
    }
}
impl Sample for DescriptorSortReference {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            sort: sample::<DescriptorSortRef>(),
        }]
    }
}
impl<
    C: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for FixedCellClause<C, T>
{
    fn samples() -> Vec<Self> {
        vec![
            Self::new(
                sample::<NodeOrigin>(),
                sample::<C>(),
                sample::<T>(),
                sample::<CellPost<T>>(),
                sample::<CellContentFrame>(),
            ),
            Self::whole(
                sample::<NodeOrigin>(),
                sample::<C>(),
                sample::<T>(),
                sample::<CellPost<T>>(),
            ),
        ]
    }
}
impl<
    C: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for OptionalCellClause<C, T>
{
    fn samples() -> Vec<Self> {
        vec![
            Self::new(
                sample::<NodeOrigin>(),
                sample::<C>(),
                CellClauseKind::Content,
                Presence::Present {
                    term: sample::<T>(),
                },
                Some(Presence::Absent),
                sample::<CellContentFrame>(),
            ),
            Self::new(
                sample::<NodeOrigin>(),
                sample::<C>(),
                CellClauseKind::Whole,
                Presence::Absent,
                Some(Presence::Present {
                    term: sample::<T>(),
                }),
                CellContentFrame::Exact,
            ),
        ]
    }
}
impl<
    C: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for InstanceChild<C, T>
{
    fn samples() -> Vec<Self> {
        vec![
            Self::new(
                sample::<NodeOrigin>(),
                sample::<C>(),
                CellClauseKind::Content,
                sample::<T>(),
                sample::<CellContentFrame>(),
            ),
            Self::new(
                sample::<NodeOrigin>(),
                sample::<C>(),
                CellClauseKind::Whole,
                sample::<T>(),
                CellContentFrame::Exact,
            ),
        ]
    }
}
impl<
    C: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for InstanceClause<C, T>
{
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Kept {
                    origin: sample::<NodeOrigin>(),
                    label: Some(sample::<String>()),
                    children: sample::<Vec<FixedCellClause<C, T>>>(),
                    open: true,
                },
                Self::Removed {
                    origin: sample::<NodeOrigin>(),
                    label: None,
                    children: sample::<Vec<InstanceChild<C, T>>>(),
                    open: false,
                },
                Self::Created {
                    origin: sample::<NodeOrigin>(),
                    children: sample::<Vec<InstanceChild<C, T>>>(),
                    defaults: true,
                },
            ],
            3,
            "InstanceClause",
            |value| match value {
                Self::Kept { .. } => 0,
                Self::Removed { .. } => 1,
                Self::Created { .. } => 2,
            },
        )
    }
}
impl<
    C: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for InstancesClause<C, T>
{
    fn samples() -> Vec<Self> {
        vec![
            Self::new(
                sample::<NodeOrigin>(),
                sample::<C>(),
                InstanceOrdering::Unordered,
                sample::<Vec<InstanceClause<C, T>>>(),
                Vec::new(),
                true,
            ),
            Self::new(
                sample::<NodeOrigin>(),
                sample::<C>(),
                InstanceOrdering::List,
                Vec::new(),
                sample::<Vec<InstanceClause<C, T>>>(),
                true,
            ),
        ]
    }
}
impl<
    C: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for ConfigurationClause<C, T>
{
    fn samples() -> Vec<Self> {
        let mut values = sample::<Vec<FixedCellClause<C, T>>>()
            .into_iter()
            .map(Self::Fixed)
            .collect::<Vec<_>>();
        values.extend(
            sample::<Vec<OptionalCellClause<C, T>>>()
                .into_iter()
                .map(Self::Optional),
        );
        values.extend(
            sample::<Vec<InstancesClause<C, T>>>()
                .into_iter()
                .map(Self::Instances),
        );
        checked_samples(values, 3, "ConfigurationClause", |value| match value {
            Self::Fixed(_) => 0,
            Self::Optional(_) => 1,
            Self::Instances(_) => 2,
        })
    }
}
impl<
    C: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for FixedCellPattern<C, T>
{
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<NodeOrigin>(),
            sample::<C>(),
            sample::<T>(),
            sample::<CellContentFrame>(),
        )]
    }
}
impl<
    S: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for FixedConfigurationVariable<S, T>
{
    fn samples() -> Vec<Self> {
        let variable = || {
            Self::new(
                sample::<NodeOrigin>(),
                sample::<SemanticId>(),
                sample::<String>(),
                sample::<S>(),
                sample::<bool>(),
            )
            .unwrap()
        };
        vec![
            variable(),
            // A collection-typed variable, `xs: Map<Int, Set<Int>>`.
            variable().with_arguments(sample::<Vec<CellSortArgument<S>>>()),
            // An input with a declared default.
            variable().with_default(sample::<T>()),
        ]
    }
}
impl Sample for GroupAssociativitySentence {
    fn samples() -> Vec<Self> {
        vec![
            Self::new(
                sample::<NodeOrigin>(),
                sample::<GroupAssociativity>(),
                sample::<Vec<ProductionGroupId>>(),
            )
            .unwrap(),
        ]
    }
}
impl Sample for LexicalSentence {
    fn samples() -> Vec<Self> {
        vec![Self::new(sample::<NodeOrigin>(), "Alpha", "[a-zA-Z]").unwrap()]
    }
}
impl Sample for LayoutSentence {
    fn samples() -> Vec<Self> {
        vec![Self::new(sample::<NodeOrigin>(), "[\\ \\n]").unwrap()]
    }
}
impl Sample for PrecedenceRelation {
    fn samples() -> Vec<Self> {
        vec![
            Self::new(
                sample::<NodeOrigin>(),
                sample::<Vec<ProductionGroupId>>(),
                sample::<Vec<ProductionGroupId>>(),
            )
            .unwrap(),
        ]
    }
}
impl Sample for ProductionContextAliasReference {
    fn samples() -> Vec<Self> {
        vec![Self::new(sample::<NodeOrigin>(), sample::<StableItemId>())]
    }
}
impl Sample for ProductionFieldReference {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<NodeOrigin>(),
            sample::<ProductionFieldId>(),
        )]
    }
}
impl Sample for ProductionGroupIdentity {
    fn samples() -> Vec<Self> {
        vec![
            Self::new(
                sample::<NodeOrigin>(),
                sample::<ProductionGroupId>(),
                sample::<String>(),
            )
            .unwrap(),
        ]
    }
}
impl<S: Sample + Clone + Serialize + DeserializeOwned> Sample for ProductionResultSort<S> {
    fn samples() -> Vec<Self> {
        vec![Self::new(sample::<NodeOrigin>(), sample::<S>())]
    }
}
impl<
    I: Sample + Clone + Serialize + DeserializeOwned,
    S: Sample + Clone + Serialize + DeserializeOwned,
    N: Sample + Clone + Serialize + DeserializeOwned,
> Sample for ProtocolCellField<I, S, N>
{
    fn samples() -> Vec<Self> {
        vec![Self {
            reference: sample::<I>(),
            rust_field: sample::<String>(),
            emitted_name: sample::<Option<DescriptorCellName>>(),
            color: sample::<Option<DescriptorCellColor>>(),
            multiplicity: sample::<Option<DescriptorCellMultiplicity>>(),
            cell_type: sample::<Option<DescriptorCellType>>(),
            stream: sample::<Option<DescriptorCellStream>>(),
            exit: sample::<Option<DescriptorCellExit>>(),
            initial: sample::<Option<DescriptorCellInitial>>(),
            unobservable: sample::<Option<DescriptorCellUnobservable>>(),
            content: sample::<ProtocolCellContent<S, N>>(),
        }]
    }
}
impl<S: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolContextAliasBinding<S> {
    fn samples() -> Vec<Self> {
        vec![Self {
            name: sample::<String>(),
            kind: sample::<ProtocolContextAliasBindingKind<S>>(),
        }]
    }
}
impl<
    I: Sample + Clone + Serialize + DeserializeOwned,
    N: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for ProtocolInitializerCell<I, N, T>
{
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            field: sample::<I>(),
            content: sample::<ProtocolInitializerCellContent<I, N, T>>(),
            absent: Some(sample::<DescriptorInitializerAbsent>()),
        }]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolMap<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            payload_key: sample::<ProvenanceKey>(),
            body: sample::<ProtocolMapBody<T>>(),
        }]
    }
}
impl<S: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolRuleBinding<S> {
    fn samples() -> Vec<Self> {
        vec![Self {
            name: sample::<String>(),
            kind: sample::<ProtocolRuleBindingKind<S>>(),
        }]
    }
}
impl<
    I: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for ProtocolRuleCell<I, T>
{
    fn samples() -> Vec<Self> {
        vec![
            Self {
                field: sample::<I>(),
                wrapper_key: Some(sample::<ProvenanceKey>()),
                wrapper: Some(sample::<CellWrapper>()),
                value: sample::<ProtocolRuleStateTerm<T>>(),
            },
            Self {
                field: sample::<I>(),
                wrapper_key: None,
                wrapper: None,
                value: ProtocolRuleStateTerm::Group(sample::<T>()),
            },
        ]
    }
}
impl<
    I: Sample + Clone + Serialize + DeserializeOwned,
    T: Sample + Clone + Serialize + DeserializeOwned,
> Sample for ProtocolRuleCells<I, T>
{
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            cells: sample::<Vec<ProtocolRuleCell<I, T>>>(),
            remainder: sample::<ProtocolRuleFrame>(),
        }]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolRuleKSequence<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            payload_key: sample::<ProvenanceKey>(),
            dot_k_key: sample::<Option<ProvenanceKey>>(),
            notation: sample::<DescriptorKSequenceNotation>(),
            items: sample::<Vec<ProtocolRuleKSequenceItem<T>>>(),
            tail: sample::<ProtocolRuleFrame>(),
        }]
    }
}
impl<T: Sample + Clone + Serialize + DeserializeOwned> Sample for ProtocolRuleMap<T> {
    fn samples() -> Vec<Self> {
        vec![Self {
            payload_key: sample::<ProvenanceKey>(),
            body: sample::<ProtocolRuleMapBody<T>>(),
        }]
    }
}
impl Sample for SemanticClaim {
    fn samples() -> Vec<Self> {
        vec![
            Self::new(
                sample::<NodeOrigin>(),
                sample::<crate::ClaimModality>(),
                sample::<Option<NodeOrigin>>(),
                sample::<Vec<SemanticScopedBinder>>(),
            )
            .with_pattern(Some(sample::<PatternDecl>())),
        ]
    }
}
impl Sample for SemanticScopedBinder {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<NodeOrigin>(),
            sample::<NodeOrigin>(),
            sample::<SemanticId>(),
            sample::<NodeOrigin>(),
            sample::<SemanticSortRef>(),
        )]
    }
}
impl Sample for SemanticContextAlias {
    fn samples() -> Vec<Self> {
        vec![
            Self::new(
                sample::<NodeOrigin>(),
                sample::<StableItemId>(),
                sample::<NodeOrigin>(),
                sample::<String>(),
                sample::<NodeOrigin>(),
                sample::<SemanticId>(),
                sample::<Vec<SemanticVariable>>(),
                sample::<FixedConfigurationPattern<SemanticId, SemanticTerm>>(),
            )
            .with_result(Some(sample::<IrEvaluationResult<SemanticLevel>>())),
        ]
    }
}
impl Sample for SemanticRuleCondition {
    fn samples() -> Vec<Self> {
        vec![Self::new(sample::<NodeOrigin>(), sample::<SemanticTerm>())]
    }
}
impl Sample for SemanticRuleLabel {
    fn samples() -> Vec<Self> {
        vec![Self::new(sample::<NodeOrigin>(), sample::<String>()).unwrap()]
    }
}
impl Sample for IrRulePriority {
    fn samples() -> Vec<Self> {
        vec![Self::owise(sample::<NodeOrigin>())]
    }
}
impl Sample for IrSimplification {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<NodeOrigin>(),
            sample::<Option<IrSimplificationPriority>>(),
        )]
    }
}
impl Sample for IrSimplificationPriority {
    fn samples() -> Vec<Self> {
        vec![Self::new(sample::<NodeOrigin>(), sample::<u32>())]
    }
}
impl Sample for SemanticSubsort {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<NodeOrigin>(),
            sample::<SemanticSortRef>(),
            sample::<SemanticSortRef>(),
        )]
    }
}
impl Sample for SemanticVariable {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<SemanticId>(),
            sample::<SemanticSortRef>(),
        )]
    }
}
impl Sample for StructuredRuleDescriptor {
    fn samples() -> Vec<Self> {
        vec![Self {
            sentence_kind: sample::<SentenceKind>(),
            label: sample::<Option<DescriptorRuleLabel>>(),
            requires: sample::<Option<DescriptorRuleCondition>>(),
            priority: sample::<Option<DescriptorRulePriority>>(),
            nondet: sample::<Option<DescriptorNondetGroup>>(),
            skipped_operand: sample::<Option<DescriptorSkippedOperand>>(),
            anywhere: sample::<Option<ProvenanceKey>>(),
            simplification: sample::<Option<DescriptorSimplification>>(),
            pattern_key: sample::<ProvenanceKey>(),
            typed_bindings: sample::<Vec<DescriptorTypedBinding>>(),
            result_key: Some(sample::<ProvenanceKey>()),
            subject_sort: sample::<DescriptorSortReference>(),
            result_sort: Some(sample::<DescriptorSortReference>()),
            bindings: sample::<Vec<String>>(),
            subject: sample::<DescriptorTerm>(),
            result: Some(sample::<DescriptorTerm>()),
            existentials: sample(),
            ensures: sample(),
            fresh: sample(),
            equation: sample::<Option<DescriptorEquationAttributes>>(),
            unbound_variables: sample::<Option<DescriptorUnboundVariables>>(),
            function_context: sample(),
            predicate: false,
            evaluation: sample(),
        }]
    }
}
impl Sample for SubsortSentence {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<NodeOrigin>(),
            sample::<DefinitionSortRef>(),
            sample::<DefinitionSortRef>(),
        )]
    }
}
impl Sample for SyntaxSortSentence {
    fn samples() -> Vec<Self> {
        vec![Self::new(sample::<NodeOrigin>(), sample::<SymbolIdentity>()).unwrap()]
    }
}
impl Sample for WireCellTermField {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            field: sample::<ProductionFieldId>(),
            value: sample::<Box<WireTerm>>(),
        }]
    }
}
impl Sample for WireMapTermEntry {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<Box<WireTerm>>(),
            value: sample::<Box<WireTerm>>(),
        }]
    }
}
impl Sample for WireHeadRule {
    fn samples() -> Vec<Self> {
        vec![Self {
            sentence_kind: sample::<SentenceKind>(),
            label: sample::<Option<DescriptorRuleLabel>>(),
            priority: sample::<Option<DescriptorRulePriority>>(),
            nondet: sample::<Option<DescriptorNondetGroup>>(),
            skipped_operand: sample::<Option<DescriptorSkippedOperand>>(),
            pattern_key: sample::<ProvenanceKey>(),
            result_key: sample::<ProvenanceKey>(),
            head_sort: sample::<Option<WireSortReference>>(),
            configuration: sample::<Option<WireConfigurationReference>>(),
            result_type_key: sample::<ProvenanceKey>(),
            computation_cell: sample::<Option<HeadRuleComputationCell>>(),
            bindings: sample::<Vec<WireHeadRuleBinding>>(),
            head: sample::<Option<WireHeadRuleHead>>(),
            requires: sample::<Option<WireRuleCondition>>(),
            extras: sample::<Vec<WireHeadRuleExtra>>(),
            existentials: sample(),
            ensures: sample(),
            fresh: sample(),
            evaluation: sample(),
            bracket_alternative: sample(),
            claim: Some(sample::<HeadRuleClaim>()),
        }]
    }
}
impl Sample for WirePayload {
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Constructor(sample::<WireConstructorDescriptor>()),
                Self::Grammar(sample::<Box<WireGrammarDescriptor>>()),
                Self::StructuredRule(sample::<Box<WireStructuredRule>>()),
                Self::HeadRule(sample::<Box<WireHeadRule>>()),
                Self::Sort(sample::<WireSortDescriptor>()),
                Self::FixedConfiguration(sample::<Box<WireFixedConfiguration>>()),
                Self::Cell(sample::<Box<WireCellDeclaration>>()),
                Self::ConfigurationRule(sample::<Box<WireConfigurationRule>>()),
                Self::ContextAlias(sample::<Box<WireContextAlias>>()),
                Self::Constant(sample::<Box<WireConstant>>()),
            ],
            10,
            "WirePayload",
            |value| match value {
                Self::Constructor(..) => 0,
                Self::Grammar(..) => 1,
                Self::StructuredRule(..) => 2,
                Self::HeadRule(..) => 3,
                Self::Sort(..) => 4,
                Self::FixedConfiguration(..) => 5,
                Self::Cell(..) => 6,
                Self::ConfigurationRule(..) => 7,
                Self::ContextAlias(..) => 8,
                Self::Constant(..) => 9,
            },
        )
    }
}
impl Sample for WireFixedConfiguration {
    fn samples() -> Vec<Self> {
        vec![Self {
            root: sample::<DescriptorConfigurationRoot>(),
            declaration: sample::<WireConfigurationDeclaration>(),
            initializer: sample::<WireConfigurationInitializer>(),
        }]
    }
}
impl Sample for WireClaim {
    fn samples() -> Vec<Self> {
        vec![Self {
            declaration_key: sample::<ProvenanceKey>(),
            modality_key: sample::<ProvenanceKey>(),
            modality: sample::<ClaimModality>(),
            circularity_key: sample::<Option<ProvenanceKey>>(),
            trusted_key: sample::<Option<ProvenanceKey>>(),
            universals: sample::<Vec<WireClaimBinder>>(),
            existentials: sample::<Vec<WireClaimBinder>>(),
            ensures: sample::<Option<WireRuleCondition>>(),
            or_bool_keys: sample::<Vec<ProvenanceKey>>(),
            pattern: None,
        }]
    }
}
impl Sample for WireClaimBinder {
    fn samples() -> Vec<Self> {
        vec![Self {
            declaration_key: sample::<ProvenanceKey>(),
            name_key: sample::<ProvenanceKey>(),
            name: sample::<String>(),
            sort: sample::<WireSortReference>(),
        }]
    }
}
impl Sample for WireConfigurationRule {
    fn samples() -> Vec<Self> {
        vec![Self {
            sentence_kind: sample::<ConfigurationSentenceKind>(),
            label: sample::<Option<DescriptorRuleLabel>>(),
            priority: sample::<Option<DescriptorRulePriority>>(),
            nondet: sample::<Option<DescriptorNondetGroup>>(),
            skipped_operand: sample::<Option<DescriptorSkippedOperand>>(),
            requires: sample::<Option<WireRuleCondition>>(),
            claim: sample::<Option<WireClaim>>(),
            pattern_key: sample::<ProvenanceKey>(),
            subject_configuration: sample::<WireConfigurationReference>(),
            result_key: Some(sample::<ProvenanceKey>()),
            result_configuration: Some(sample::<WireConfigurationReference>()),
            bindings: sample::<Vec<ProtocolRuleBinding<WireSortReference>>>(),
            subject: sample::<WireRuleCells>(),
            result: Some(sample::<WireRuleCells>()),
            existentials: sample(),
            ensures: sample(),
            fresh: sample(),
            evaluation: sample(),
        }]
    }
}
impl Sample for WireContextAlias {
    fn samples() -> Vec<Self> {
        vec![Self {
            declaration_key: sample::<ProvenanceKey>(),
            name_key: sample::<ProvenanceKey>(),
            name: sample::<String>(),
            here_key: sample::<ProvenanceKey>(),
            here: sample::<String>(),
            pattern_key: sample::<ProvenanceKey>(),
            configuration: sample::<WireConfigurationReference>(),
            bindings: sample::<Vec<ProtocolContextAliasBinding<WireSortReference>>>(),
            pattern: sample::<WireRuleCells>(),
            result: sample::<Option<WireSortReference>>(),
        }]
    }
}
impl Sample for WireProduction {
    fn samples() -> Vec<Self> {
        vec![Self {
            parameters: Vec::new(),
            key: sample::<ProvenanceKey>(),
            template_key: sample::<Option<ProvenanceKey>>(),
            owner: sample::<WireProductionOwner>(),
            result_sort: sample::<WireSortReference>(),
            items: sample::<Vec<WireProductionItem>>(),
            attributes: sample::<Vec<WireProductionAttribute>>(),
        }]
    }
}
impl Sample for WireRuleCondition {
    fn samples() -> Vec<Self> {
        vec![Self {
            key: sample::<ProvenanceKey>(),
            term: sample::<WireTerm>(),
        }]
    }
}
impl Sample for WireStructuredRule {
    fn samples() -> Vec<Self> {
        vec![Self {
            sentence_kind: sample::<SentenceKind>(),
            label: sample::<Option<DescriptorRuleLabel>>(),
            requires: sample::<Option<WireRuleCondition>>(),
            priority: sample::<Option<DescriptorRulePriority>>(),
            nondet: sample::<Option<DescriptorNondetGroup>>(),
            skipped_operand: sample::<Option<DescriptorSkippedOperand>>(),
            anywhere: sample::<Option<ProvenanceKey>>(),
            simplification: sample::<Option<DescriptorSimplification>>(),
            pattern_key: sample::<ProvenanceKey>(),
            typed_bindings: sample::<Vec<WireTypedBinding>>(),
            result_key: Some(sample::<ProvenanceKey>()),
            subject_sort: sample::<WireSortReference>(),
            result_sort: Some(sample::<WireSortReference>()),
            bindings: sample::<Vec<String>>(),
            subject: sample::<WireTerm>(),
            result: Some(sample::<WireTerm>()),
            existentials: sample(),
            ensures: sample(),
            fresh: sample(),
            equation: sample::<Option<DescriptorEquationAttributes>>(),
            unbound_variables: sample::<Option<DescriptorUnboundVariables>>(),
            function_context: sample(),
            predicate: false,
            evaluation: sample(),
        }]
    }
}

mod manual;

fn insert<T: Sample + Serialize + DeserializeOwned + Send + PartialEq + std::fmt::Debug>(
    corpus: &mut BTreeMap<&'static str, Vec<serde_json::Value>>,
    name: &'static str,
) {
    let values: Vec<_> = T::samples()
        .iter()
        .map(|sample| {
            let json = assert_renders(name, sample);
            let decoded = assert_round_trips(name, sample);
            assert_eq!(
                serde_json::to_value(decoded).unwrap(),
                json,
                "{name} round trip"
            );
            json
        })
        .collect();
    assert!(!values.is_empty());
    assert!(corpus.insert(name, values).is_none());
}

/// Inserts the samples of a wire-stage shape, which has no equality: its round trip is
/// checked on its encoding, decoded and encoded again.
fn insert_wire<T: Sample + Serialize + DeserializeOwned>(
    corpus: &mut BTreeMap<&'static str, Vec<serde_json::Value>>,
    name: &'static str,
) {
    let values: Vec<_> = T::samples()
        .iter()
        .map(|sample| {
            let json = assert_renders(name, sample);
            let decoded: T = serde_json::from_value(json.clone()).unwrap();
            assert_eq!(
                serde_json::to_value(decoded).unwrap(),
                json,
                "{name} round trip"
            );
            json
        })
        .collect();
    assert!(!values.is_empty());
    assert!(corpus.insert(name, values).is_none());
}

/// Renders `sample` with the canonical encoder every KRS artifact is written with
/// ([`krs_ir::json::write_canonical`]) and returns the JSON it rendered, which is
/// the JSON `serde_json::to_value` makes of it.
pub(super) fn assert_renders<T: Serialize>(name: &str, sample: &T) -> serde_json::Value {
    let text = krs_ir::json::to_canonical_string(sample)
        .unwrap_or_else(|error| panic!("{name} sample does not render: {error}"));
    let json: serde_json::Value = serde_json::from_str(&text).unwrap();
    assert_eq!(
        json,
        serde_json::to_value(sample).unwrap(),
        "{name} rendering"
    );
    json
}

/// Decodes `sample`'s canonical encoding, from its text and from its `serde_json::Value` (which
/// orders object keys), and asserts that both decode to `sample` itself: the encoding loses
/// nothing of the in-memory value.
pub(super) fn assert_round_trips<T>(name: &str, sample: &T) -> T
where
    T: Serialize + DeserializeOwned + Send + PartialEq + std::fmt::Debug,
{
    let text = krs_ir::json::to_canonical_string(sample).unwrap();
    let decoded: T = krs_ir::json::from_slice(text.as_bytes())
        .unwrap_or_else(|error| panic!("{name} sample does not decode: {error}"));
    assert_eq!(&decoded, sample, "{name} decodes to a different value");
    let reordered: T = serde_json::from_value(serde_json::to_value(sample).unwrap())
        .unwrap_or_else(|error| panic!("{name} sample value does not decode: {error}"));
    assert_eq!(
        &reordered, sample,
        "{name} value decodes to a different value"
    );
    decoded
}

/// Checks that each of `fields` is required in the samples of `T` that
/// `variant` selects (a tag and its value, or every sample): the sample
/// deserializes, and without the field it does not.
fn required<T: Sample + Serialize + DeserializeOwned>(
    variant: Option<(&str, &str)>,
    fields: &[&str],
) {
    let samples = T::samples()
        .iter()
        .map(|sample| serde_json::to_value(sample).unwrap())
        .filter(|json| variant.is_none_or(|(tag, value)| json[tag] == value))
        .collect::<Vec<_>>();
    assert!(
        !samples.is_empty(),
        "{} {variant:?}",
        std::any::type_name::<T>()
    );
    for json in samples {
        assert!(
            serde_json::from_value::<T>(json.clone()).is_ok(),
            "{} sample does not deserialize",
            std::any::type_name::<T>()
        );
        for field in fields {
            let mut without = json.clone();
            assert!(
                without.as_object_mut().unwrap().remove(*field).is_some(),
                "{} has no field {field}",
                std::any::type_name::<T>()
            );
            assert!(
                serde_json::from_value::<T>(without).is_err(),
                "{}.{field} must be required",
                std::any::type_name::<T>()
            );
        }
    }
}

/// Checks that the key fields of the shapes the registry cannot trace are
/// required. A sample serializes a field and an optional field that holds a
/// value alike, so the pinned samples alone would not show a key field
/// becoming optional.
pub fn assert_required_key_fields() {
    required::<ProtocolMap<DescriptorTerm>>(None, &["payload_key"]);
    required::<ProtocolRuleKSequence<DescriptorTerm>>(None, &["payload_key"]);
    required::<ProtocolRuleMap<DescriptorTerm>>(None, &["payload_key"]);
    required::<ConstantDescriptor>(None, &["value_key"]);
    // A resolved constructor field has a sort, keyed at its authored type.
    required::<ConstructorFieldDescriptor>(None, &["sort"]);
    required::<DescriptorSortReference>(None, &["key"]);
    required::<WireConstant>(None, &["value_key"]);
    for term in [
        |variant, fields| required::<DescriptorTerm>(variant, fields),
        |variant, fields| required::<WireTerm>(variant, fields),
    ] {
        term(Some(("term_kind", "anonymous")), &["spelling_key"]);
        term(Some(("term_kind", "cell")), &["path_key"]);
    }
    required::<DescriptorHeadRule>(None, &["result_type_key"]);
    required::<WireHeadRule>(None, &["result_type_key"]);
}

fn insert_tagged(corpus: &mut BTreeMap<&'static str, Vec<serde_json::Value>>) {
    insert::<ApplicationRef<StableItemId, SemanticSortRef>>(corpus, "ApplicationRef");
    insert::<CellAttribute>(corpus, "CellAttribute");
    insert::<CellContentFrame>(corpus, "CellContentFrame");
    insert::<CellPost<SemanticTerm>>(corpus, "CellPost");
    insert::<ConfigurationRoot>(corpus, "ConfigurationRoot");
    insert::<DefinitionSentence>(corpus, "DefinitionSentence");
    insert::<DefinitionSortRef>(corpus, "DefinitionSortRef");
    insert::<DefinitionTermKind>(corpus, "DefinitionTermKind");
    insert::<DescriptorApplicationRef>(corpus, "DescriptorApplicationRef");
    insert::<DescriptorConfigurationRoot>(corpus, "DescriptorConfigurationRoot");
    insert::<DescriptorSubject>(corpus, "DescriptorSubject");
    insert::<DescriptorLiteral>(corpus, "DescriptorLiteral");
    insert::<DescriptorPayload>(corpus, "DescriptorPayload");
    insert::<DescriptorProductionAttribute>(corpus, "DescriptorProductionAttribute");
    insert::<DescriptorProductionItem>(corpus, "DescriptorProductionItem");
    insert::<DescriptorProductionOwner>(corpus, "DescriptorProductionOwner");
    insert::<DescriptorSortRef>(corpus, "DescriptorSortRef");
    insert::<DescriptorTerm>(corpus, "DescriptorTerm");
    insert::<DescriptorTermArgument>(corpus, "DescriptorTermArgument");
    insert::<FixedCellContent<SemanticSortRef, SemanticId>>(corpus, "FixedCellContent");
    insert::<FixedInitializerContent<SemanticId, SemanticTerm>>(corpus, "FixedInitializerContent");
    insert::<FormatFragment>(corpus, "FormatFragment");
    insert::<SmtFragment>(corpus, "SmtFragment");
    insert::<GrammarDescriptor>(corpus, "GrammarDescriptor");
    insert::<GrammarProductionItemKind<SemanticSortRef>>(corpus, "GrammarProductionItemKind");
    insert::<OriginFrame>(corpus, "OriginFrame");
    insert::<ProductionAttribute<SemanticSortRef, StableItemId>>(corpus, "ProductionAttribute");
    insert::<ProtocolCellContent<DescriptorSortReference, DescriptorCellDeclarationReference>>(
        corpus,
        "ProtocolCellContent",
    );
    insert::<ProtocolContextAliasBindingKind<DescriptorSortReference>>(
        corpus,
        "ProtocolContextAliasBindingKind",
    );
    insert::<ProtocolHeadRuleExtra<DescriptorCellReference, DescriptorTerm>>(
        corpus,
        "ProtocolHeadRuleExtra",
    );
    insert::<ProtocolHeadRuleResult<DescriptorTerm>>(corpus, "ProtocolHeadRuleResult");
    insert_wire::<WireHeadRuleBracketAlternative>(corpus, "ProtocolHeadRuleBracketAlternative");
    insert::<ProtocolHeadRuleHead<DescriptorTerm>>(corpus, "ProtocolHeadRuleHead");
    insert::<ProtocolHeadRuleList<DescriptorTerm>>(corpus, "ProtocolHeadRuleList");
    insert::<ProtocolHeadRuleListRest<DescriptorTerm>>(corpus, "ProtocolHeadRuleListRest");
    insert::<
        ProtocolInitializerCellContent<
            DescriptorCellReference,
            DescriptorCellDeclarationReference,
            DescriptorInitializerStateTerm,
        >,
    >(corpus, "ProtocolInitializerCellContent");
    insert::<ProtocolInitializerStateTerm<DescriptorTerm>>(corpus, "ProtocolInitializerStateTerm");
    insert::<ProtocolMapBody<DescriptorTerm>>(corpus, "ProtocolMapBody");
    insert::<ProtocolRuleBindingKind<DescriptorSortReference>>(corpus, "ProtocolRuleBindingKind");
    insert::<ProtocolRuleFrame>(corpus, "ProtocolRuleFrame");
    insert::<ProtocolRuleMapBody<DescriptorTerm>>(corpus, "ProtocolRuleMapBody");
    insert::<ProtocolRuleStateTerm<DescriptorTerm>>(corpus, "ProtocolRuleStateTerm");
    insert::<RustVisibility>(corpus, "RustVisibility");
    insert::<SemanticSortRef>(corpus, "SemanticSortRef");
    insert::<SemanticTermKind>(corpus, "SemanticTermKind");
    insert_wire::<WireGrammarDescriptor>(corpus, "WireGrammarDescriptor");
    insert_wire::<WireProductionAttribute>(corpus, "WireProductionAttribute");
    insert_wire::<WireProductionItem>(corpus, "WireProductionItem");
    insert_wire::<WireProductionOwner>(corpus, "WireProductionOwner");
    insert_wire::<WireTerm>(corpus, "WireTerm");
    insert_wire::<WireTermArgument>(corpus, "WireTermArgument");
}

fn insert_structural(corpus: &mut BTreeMap<&'static str, Vec<serde_json::Value>>) {
    insert::<DescriptorPrecedenceChain>(corpus, "DescriptorPrecedenceChain");
    insert::<DescriptorCellType>(corpus, "DescriptorCellType");
    insert::<Arguments<DescriptorStage>>(corpus, "Arguments");
    insert::<AtLeastTwo<String>>(corpus, "AtLeastTwo");
    insert::<ConfigurationSentenceKind>(corpus, "ConfigurationSentenceKind");
    insert::<IrMatchRestriction>(corpus, "IrMatchRestriction");
    insert::<IrRestriction>(corpus, "IrRestriction");
    insert::<IrRestrictionVariable>(corpus, "IrRestrictionVariable");
    insert::<IrUnboundVariables>(corpus, "IrUnboundVariables");
    insert::<IrUnboundVariable>(corpus, "IrUnboundVariable");
    insert::<IrEvaluationResult<SemanticLevel>>(corpus, "IrEvaluationResult");
    insert::<IrRewrite<SemanticLevel>>(corpus, "IrRewrite");
    insert::<TermMapOperation>(corpus, "TermMapOperation");
    insert::<PackageCrateName>(corpus, "PackageCrateName");
    insert::<DefinitionTerm>(corpus, "DefinitionTerm");
    insert::<Descriptor>(corpus, "Descriptor");
    insert::<GrammarProductionItem<SemanticSortRef>>(corpus, "GrammarProductionItem");
    insert::<SemanticTerm>(corpus, "SemanticTerm");
    insert::<DefinitionRuleBody>(corpus, "DefinitionRuleBody");
    insert::<SemanticRuleBody>(corpus, "SemanticRuleBody");
    insert::<IrMlKind<SemanticLevel>>(corpus, "IrMlKind");
    insert::<DefinitionMlPredicate>(corpus, "DefinitionMlPredicate");
    insert::<SemanticMlPredicate>(corpus, "SemanticMlPredicate");
    insert::<DefinitionCondition>(corpus, "DefinitionCondition");
    insert::<SemanticCondition>(corpus, "SemanticCondition");
    insert::<IrPredicateRewrite<SemanticLevel>>(corpus, "IrPredicateRewrite");
    insert::<DefinitionIr>(corpus, "DefinitionIr");
    insert::<DescriptorBundle>(corpus, "DescriptorBundle");
    insert::<DescriptorProvenance>(corpus, "DescriptorProvenance");
    insert::<OriginStack>(corpus, "OriginStack");
    insert::<SemanticTheory>(corpus, "SemanticTheory");
}

fn insert_transitive_first(corpus: &mut BTreeMap<&'static str, Vec<serde_json::Value>>) {
    insert::<ConstructorDescriptor>(corpus, "ConstructorDescriptor");
    insert::<ConstructorFieldDescriptor>(corpus, "ConstructorFieldDescriptor");
    insert::<ConstructorSortArgumentDescriptor>(corpus, "ConstructorSortArgumentDescriptor");
    insert::<ContextAliasSentence>(corpus, "ContextAliasSentence");
    insert::<DefinitionClaim>(corpus, "DefinitionClaim");
    insert::<DefinitionScopedBinder>(corpus, "DefinitionScopedBinder");
    insert::<DefinitionEvaluationStep>(corpus, "DefinitionEvaluationStep");
    insert::<DefinitionModule>(corpus, "DefinitionModule");
    insert::<DefinitionRuleCondition>(corpus, "DefinitionRuleCondition");
    insert::<DefinitionRulePriority>(corpus, "DefinitionRulePriority");
    insert::<DefinitionSimplification>(corpus, "DefinitionSimplification");
    insert::<DefinitionSimplificationPriority>(corpus, "DefinitionSimplificationPriority");
    insert::<DefinitionVariable>(corpus, "DefinitionVariable");
    insert::<DescriptorApplicationReference>(corpus, "DescriptorApplicationReference");
    insert::<DescriptorCellTermField>(corpus, "DescriptorCellTermField");
    insert::<DescriptorMapTermEntry>(corpus, "DescriptorMapTermEntry");
    insert::<DescriptorClaim>(corpus, "DescriptorClaim");
    insert::<DescriptorClaimBinder>(corpus, "DescriptorClaimBinder");
    insert::<DescriptorEvaluationStep>(corpus, "DescriptorEvaluationStep");
    insert::<DescriptorConfigurationReference>(corpus, "DescriptorConfigurationReference");
    insert::<DescriptorConfigurationRule>(corpus, "DescriptorConfigurationRule");
    insert::<DescriptorContextAlias>(corpus, "DescriptorContextAlias");
    insert::<ConstantDescriptor>(corpus, "ConstantDescriptor");
    insert::<DescriptorFunctionContext>(corpus, "DescriptorFunctionContext");
    insert::<DescriptorDeclaration>(corpus, "DescriptorDeclaration");
    insert::<DescriptorFixedConfiguration>(corpus, "DescriptorFixedConfiguration");
    insert::<DescriptorFormatFragment>(corpus, "DescriptorFormatFragment");
    insert::<DescriptorSmtFragment>(corpus, "DescriptorSmtFragment");
    insert::<DescriptorHeadRule>(corpus, "DescriptorHeadRule");
    insert::<DescriptorNodeOrigin>(corpus, "DescriptorNodeOrigin");
    insert::<DescriptorProduction>(corpus, "DescriptorProduction");
    insert::<DescriptorRuleCondition>(corpus, "DescriptorRuleCondition");
    insert::<DescriptorSortReference>(corpus, "DescriptorSortReference");
    insert::<FixedCell<SemanticSortRef, SemanticId>>(corpus, "FixedCell");
    insert::<FixedCellClause<SemanticId, SemanticTerm>>(corpus, "FixedCellClause");
    insert::<FixedCellPattern<SemanticId, SemanticTerm>>(corpus, "FixedCellPattern");
    insert::<FixedConfiguration<SemanticSortRef, SemanticId, SemanticTerm>>(
        corpus,
        "FixedConfiguration",
    );
    insert::<FixedConfigurationPattern<SemanticId, SemanticTerm>>(
        corpus,
        "FixedConfigurationPattern",
    );
    insert::<FixedConfigurationRewrite<SemanticId, SemanticTerm>>(
        corpus,
        "FixedConfigurationRewrite",
    );
    insert::<FixedConfigurationVariable<SemanticSortRef>>(corpus, "FixedConfigurationVariable");
    insert::<ConfigurationClause<SemanticId, SemanticTerm>>(corpus, "ConfigurationClause");
    insert::<Presence<SemanticTerm>>(corpus, "Presence");
    insert::<OptionalCellClause<SemanticId, SemanticTerm>>(corpus, "OptionalCellClause");
    insert::<InstanceChild<SemanticId, SemanticTerm>>(corpus, "InstanceChild");
    insert::<InstanceClause<SemanticId, SemanticTerm>>(corpus, "InstanceClause");
    insert::<InstancesClause<SemanticId, SemanticTerm>>(corpus, "InstancesClause");
    insert::<ProtocolInstanceRest>(corpus, "ProtocolInstanceRest");
    insert::<ProtocolRuleInstance<DescriptorTerm>>(corpus, "ProtocolRuleInstance");
    insert::<ProtocolRuleInstanceField<DescriptorTerm>>(corpus, "ProtocolRuleInstanceField");
    insert::<ProtocolRuleInstances<DescriptorTerm>>(corpus, "ProtocolRuleInstances");
    insert::<ProtocolRecordRest>(corpus, "ProtocolRecordRest");
    insert::<ProtocolRuleRecord<DescriptorTerm>>(corpus, "ProtocolRuleRecord");
    insert::<FixedInitializerCell<SemanticId, SemanticTerm>>(corpus, "FixedInitializerCell");
    insert::<GeneratedOperation<SemanticSortRef>>(corpus, "GeneratedOperation");
    insert::<GroupAssociativitySentence>(corpus, "GroupAssociativitySentence");
    insert::<LayoutSentence>(corpus, "LayoutSentence");
    insert::<LexicalSentence>(corpus, "LexicalSentence");
    insert::<NodeOrigin>(corpus, "NodeOrigin");
    insert::<PrecedenceRelation>(corpus, "PrecedenceRelation");
    insert::<RawSentence>(corpus, "RawSentence");
    insert::<ProductionContextAliasReference>(corpus, "ProductionContextAliasReference");
}

fn insert_transitive_rest(corpus: &mut BTreeMap<&'static str, Vec<serde_json::Value>>) {
    insert::<ProductionFieldReference>(corpus, "ProductionFieldReference");
    insert::<ProductionGroupIdentity>(corpus, "ProductionGroupIdentity");
    insert::<ProductionResultSort<SemanticSortRef>>(corpus, "ProductionResultSort");
    insert::<ProductionSentence>(corpus, "ProductionSentence");
    insert::<
        ProtocolCellField<
            DescriptorCellReference,
            DescriptorSortReference,
            DescriptorCellDeclarationReference,
        >,
    >(corpus, "ProtocolCellField");
    insert::<ProtocolContextAliasBinding<DescriptorSortReference>>(
        corpus,
        "ProtocolContextAliasBinding",
    );
    insert::<
        ProtocolInitializerCell<
            DescriptorCellReference,
            DescriptorCellDeclarationReference,
            DescriptorInitializerStateTerm,
        >,
    >(corpus, "ProtocolInitializerCell");
    insert::<ProtocolMap<DescriptorTerm>>(corpus, "ProtocolMap");
    insert::<ProtocolRuleBinding<DescriptorSortReference>>(corpus, "ProtocolRuleBinding");
    insert::<ProtocolRuleCell<DescriptorCellReference, DescriptorTerm>>(corpus, "ProtocolRuleCell");
    insert::<ProtocolRuleCells<DescriptorCellReference, DescriptorTerm>>(
        corpus,
        "ProtocolRuleCells",
    );
    insert::<ProtocolRuleKSequence<DescriptorTerm>>(corpus, "ProtocolRuleKSequence");
    insert::<ProtocolRuleMap<DescriptorTerm>>(corpus, "ProtocolRuleMap");
    insert::<RuleSentence>(corpus, "RuleSentence");
    insert::<SemanticClaim>(corpus, "SemanticClaim");
    insert::<SemanticScopedBinder>(corpus, "SemanticScopedBinder");
    insert::<SemanticEvaluationStep>(corpus, "SemanticEvaluationStep");
    insert::<SemanticContextAlias>(corpus, "SemanticContextAlias");
    insert::<SemanticFunctionContext>(corpus, "SemanticFunctionContext");
    insert::<DefinitionFunctionContext>(corpus, "DefinitionFunctionContext");
    insert::<SemanticModule>(corpus, "SemanticModule");
    insert::<SemanticProduction>(corpus, "SemanticProduction");
    insert::<SemanticRule>(corpus, "SemanticRule");
    insert::<SemanticRuleCondition>(corpus, "SemanticRuleCondition");
    insert::<SemanticRuleLabel>(corpus, "SemanticRuleLabel");
    insert::<SemanticRulePriority>(corpus, "SemanticRulePriority");
    insert::<SemanticNondetGroup>(corpus, "SemanticNondetGroup");
    insert::<SemanticSimplification>(corpus, "SemanticSimplification");
    insert::<SemanticSimplificationPriority>(corpus, "SemanticSimplificationPriority");
    insert::<SemanticSort>(corpus, "SemanticSort");
    insert::<SemanticSubsort>(corpus, "SemanticSubsort");
    insert::<SemanticVariable>(corpus, "SemanticVariable");
    insert::<StructuredRuleDescriptor>(corpus, "StructuredRuleDescriptor");
    insert::<SubsortSentence>(corpus, "SubsortSentence");
    insert::<SyntaxSortSentence>(corpus, "SyntaxSortSentence");
    insert_wire::<WireCellTermField>(corpus, "WireCellTermField");
    insert_wire::<WireMapTermEntry>(corpus, "WireMapTermEntry");
    insert_wire::<WireFixedConfiguration>(corpus, "WireFixedConfiguration");
    insert_wire::<WireClaim>(corpus, "WireClaim");
    insert_wire::<WireConfigurationRule>(corpus, "WireConfigurationRule");
    insert_wire::<WireContextAlias>(corpus, "WireContextAlias");
    insert_wire::<WireConstant>(corpus, "WireConstant");
    insert_wire::<WireFunctionContext>(corpus, "WireFunctionContext");
    insert_wire::<WireHeadRule>(corpus, "WireHeadRule");
    insert_wire::<WirePayload>(corpus, "WirePayload");
    // The original payload samples must remain byte-identical; new kinds are pinned through their wire aliases.
    // All payload samples above still undergo variant-coverage and round-trip checks.
    corpus.get_mut("WirePayload").unwrap().truncate(4);
    insert_wire::<WireProduction>(corpus, "WireProduction");
    insert_wire::<WireRuleCondition>(corpus, "WireRuleCondition");
    insert_wire::<WireStructuredRule>(corpus, "WireStructuredRule");
}

pub(super) fn corpus() -> BTreeMap<&'static str, Vec<serde_json::Value>> {
    let mut corpus = BTreeMap::new();
    insert_tagged(&mut corpus);
    insert_structural(&mut corpus);
    insert_transitive_first(&mut corpus);
    insert_transitive_rest(&mut corpus);
    corpus
}

impl<L: IrLevel> Sample for IrMlKind<L>
where
    IrTerm<L>: Sample,
    IrScopedBinder<L>: Sample,
    L::Sort: Sample,
{
    fn samples() -> Vec<Self> {
        let leaf = || Box::new(IrMlPredicate::new(sample::<NodeOrigin>(), Self::Top));
        checked_samples(
            vec![
                Self::Top,
                Self::Bottom,
                Self::Not { operand: leaf() },
                Self::And {
                    left: leaf(),
                    right: leaf(),
                },
                Self::Or {
                    left: leaf(),
                    right: leaf(),
                },
                Self::Implies {
                    left: leaf(),
                    right: leaf(),
                },
                Self::Equals {
                    operand_sort: sample::<L::Sort>(),
                    left: Box::new(sample::<IrTerm<L>>()),
                    right: Box::new(sample::<IrTerm<L>>()),
                },
                Self::Ceil {
                    operand_sort: sample::<L::Sort>(),
                    term: Box::new(sample::<IrTerm<L>>()),
                },
                Self::Exists {
                    binder: sample::<IrScopedBinder<L>>(),
                    body: leaf(),
                },
            ],
            9,
            "IrMlKind",
            |value| match value {
                Self::Top => 0,
                Self::Bottom => 1,
                Self::Not { .. } => 2,
                Self::And { .. } => 3,
                Self::Or { .. } => 4,
                Self::Implies { .. } => 5,
                Self::Equals { .. } => 6,
                Self::Ceil { .. } => 7,
                Self::Exists { .. } => 8,
            },
        )
    }
}
impl<L: IrLevel> Sample for IrMlPredicate<L>
where
    IrMlKind<L>: Sample,
{
    fn samples() -> Vec<Self> {
        sample::<Vec<IrMlKind<L>>>()
            .into_iter()
            .map(|kind| Self::new(sample::<NodeOrigin>(), kind))
            .collect()
    }
}
impl<L: IrLevel> Sample for IrPredicateRewrite<L>
where
    IrMlPredicate<L>: Sample,
{
    fn samples() -> Vec<Self> {
        let predicate = sample::<IrMlPredicate<L>>();
        vec![Self::new(
            sample::<NodeOrigin>(),
            predicate.clone(),
            predicate,
        )]
    }
}
impl<L: IrLevel> Sample for IrCondition<L>
where
    IrRuleCondition<L>: Sample,
    IrMlPredicate<L>: Sample,
{
    fn samples() -> Vec<Self> {
        checked_samples(
            vec![
                Self::Bool(sample::<IrRuleCondition<L>>()),
                Self::Predicate(sample::<IrMlPredicate<L>>()),
            ],
            2,
            "IrCondition",
            |value| match value {
                Self::Bool(..) => 0,
                Self::Predicate(..) => 1,
            },
        )
    }
}
impl<L: IrLevel> Sample for IrRewrite<L>
where
    IrTerm<L>: Sample,
    L::Sort: Sample,
{
    fn samples() -> Vec<Self> {
        let from = sample::<IrTerm<L>>();
        vec![Self::new(
            from.origin().clone(),
            from.sort().clone(),
            from.clone(),
            from,
        )]
    }
}
impl Sample for ConfigurationSentenceKind {
    fn samples() -> Vec<Self> {
        vec![Self::Transition, Self::Equation, Self::Claim]
    }
}

impl Sample for Arguments<DescriptorStage> {
    fn samples() -> Vec<Self> {
        vec![sample::<Vec<DescriptorTermArgument>>().try_into().unwrap()]
    }
}
impl Sample for AtLeastTwo<String> {
    fn samples() -> Vec<Self> {
        vec![Self::new(
            sample::<String>(),
            sample::<String>(),
            Vec::new(),
        )]
    }
}
impl Sample for TermMapOperation {
    fn samples() -> Vec<Self> {
        Self::ALL.to_vec()
    }
}
