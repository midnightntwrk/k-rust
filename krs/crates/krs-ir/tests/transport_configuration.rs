//! Configuration transport contract tests.

use std::any::TypeId;
use std::collections::{BTreeMap, BTreeSet};

use krs_ir::testing;
use krs_ir::transport::detail::{StateTermReason, TransportField};
use krs_ir::{
    BuiltinOperation, BuiltinSort, CellWrapper, DescriptorApplicationHeadClass,
    DescriptorApplicationRef, DescriptorApplicationReference, DescriptorBundle,
    DescriptorCellField, DescriptorCellIdentity, DescriptorCellReference,
    DescriptorConfigurationDeclaration, DescriptorConfigurationInitializer,
    DescriptorConfigurationReference, DescriptorConfigurationRoot, DescriptorConfigurationRule,
    DescriptorConfigurationVariable, DescriptorContextAlias, DescriptorFixedConfiguration,
    DescriptorInitializerCell, DescriptorKSequenceNotation, DescriptorLiteral,
    DescriptorNodeOrigin, DescriptorPayload, DescriptorProvenance, DescriptorRuleBinding,
    DescriptorRuleCells, DescriptorRuleCondition, DescriptorSortRef, DescriptorSortReference,
    DescriptorTerm, DescriptorTermArgument, HostBuiltinRegistry, HostBuiltinRegistryError,
    HostCellIdentity, HostCellReference, HostConfigurationReference, HostConfigurationRule,
    HostRuleCells, HostSortReference, HostTerm, HostTypeKey, HostTypeReference, InstanceDelimiter,
    ItemKind, OriginStack, PackageId, ProtocolCellContent, ProtocolContextAliasBinding,
    ProtocolContextAliasBindingKind, ProtocolInitializerCellContent, ProtocolInitializerStateTerm,
    ProtocolInitializerTerm, ProtocolKSequence, ProtocolKSequenceItem, ProtocolMap,
    ProtocolMapBody, ProtocolRuleBinding, ProtocolRuleBindingKind, ProtocolRuleCell,
    ProtocolRuleFrame, ProtocolRuleInstances, ProtocolRuleKSequence, ProtocolRuleKSequenceItem,
    ProtocolRuleMap, ProtocolRuleMapBody, ProtocolRuleMapItem, ProtocolRuleStateTerm,
    ProvenanceKey, ProvenanceRole, SentenceKind, StableItemId, StateTransportError,
};

fn package() -> PackageId {
    testing::package("IMP", "imp-semantics")
}

fn item(name: &str, kind: ItemKind) -> StableItemId {
    testing::item_in(package(), "calc", name, kind)
}

fn key(role: ProvenanceRole, ordinal: u32) -> ProvenanceKey {
    ProvenanceKey::new(role, ordinal)
}

fn sort(role: ProvenanceRole, ordinal: u32, sort: BuiltinSort) -> DescriptorSortReference {
    DescriptorSortReference {
        key: key(role, ordinal),
        sort: DescriptorSortRef::Builtin(sort),
    }
}

fn cell_field(
    owner: &StableItemId,
    ordinal: u32,
    name: &str,
    wrapper: CellWrapper,
    content_sort: BuiltinSort,
) -> DescriptorCellField {
    DescriptorCellField {
        reference: DescriptorCellReference {
            key: key(ProvenanceRole::ConfigurationField, ordinal),
            cell: DescriptorCellIdentity {
                owner: owner.clone(),
                field: name.into(),
            },
        },
        rust_field: name.into(),
        emitted_name: None,
        color: None,
        multiplicity: None,
        cell_type: None,
        stream: None,
        exit: None,
        initial: None,
        unobservable: None,
        content: ProtocolCellContent::Leaf {
            wrapper_key: key(ProvenanceRole::ConfigurationCellWrapper, ordinal),
            wrapper,
            sort: sort(
                ProvenanceRole::ConfigurationCellContent,
                ordinal,
                content_sort,
            ),
            arguments: Vec::new(),
        },
    }
}

fn variable(
    ordinal: u32,
    binding: &str,
    external_name: &str,
    sort_value: BuiltinSort,
    main: bool,
) -> DescriptorConfigurationVariable {
    DescriptorConfigurationVariable {
        binding_key: key(ProvenanceRole::ConfigurationVariable, ordinal),
        binding: binding.into(),
        external_name_key: key(ProvenanceRole::ConfigurationVariableName, ordinal),
        external_name: external_name.into(),
        sort: sort(
            ProvenanceRole::ConfigurationVariableType,
            ordinal,
            sort_value,
        ),
        arguments: Vec::new(),
        main_key: main.then(|| key(ProvenanceRole::ConfigurationVariableMain, ordinal)),
        main_candidate: false,
        default: None,
    }
}

fn variable_term(
    term_ordinal: u32,
    path_ordinal: u32,
    name: &str,
) -> ProtocolInitializerTerm<DescriptorTerm> {
    let path_key = key(ProvenanceRole::InitializerTermPath, path_ordinal);
    ProtocolInitializerTerm {
        key: key(ProvenanceRole::InitializerTerm, term_ordinal),
        term: DescriptorTerm::Variable {
            key: path_key.clone(),
            path_key,
            name: name.into(),
        },
    }
}

fn fixed_configuration() -> (StableItemId, DescriptorFixedConfiguration) {
    let owner = item("Calc", ItemKind::Configuration);
    let k = cell_field(&owner, 0, "k", CellWrapper::KCell, BuiltinSort::KSequence);
    let env = cell_field(&owner, 1, "env", CellWrapper::Cell, BuiltinSort::Map);
    let k_identity = k.reference.cell.clone();
    let env_identity = env.reference.cell.clone();
    let declaration = DescriptorConfigurationDeclaration {
        key: key(ProvenanceRole::ConfigurationDeclaration, 0),
        fields: vec![k, env],
    };
    let initializer = DescriptorConfigurationInitializer {
        key: key(ProvenanceRole::InitializerDeclaration, 0),
        owner_key: key(ProvenanceRole::InitializerResultType, 0),
        owner: owner.clone(),
        variables: vec![
            variable(0, "pgm", "$PGM", BuiltinSort::KSequence, true),
            variable(1, "env", "$ENV", BuiltinSort::Map, false),
        ],
        body_key: key(ProvenanceRole::InitializerBody, 0),
        cells: vec![
            DescriptorInitializerCell {
                absent: None,
                key: key(ProvenanceRole::InitializerCell, 0),
                field: DescriptorCellReference {
                    key: key(ProvenanceRole::InitializerField, 0),
                    cell: k_identity,
                },
                content: ProtocolInitializerCellContent::Leaf {
                    constructor_key: key(ProvenanceRole::InitializerCellConstructor, 0),
                    wrapper: CellWrapper::KCell,
                    value: ProtocolInitializerStateTerm::KSequence(ProtocolKSequence {
                        payload_key: key(ProvenanceRole::KSequencePayload, 0),
                        dot_k_key: None,
                        notation: DescriptorKSequenceNotation::Comma,
                        items: vec![ProtocolKSequenceItem {
                            key: key(ProvenanceRole::KSequenceItem, 0),
                            value: variable_term(0, 0, "pgm"),
                        }],
                    }),
                },
            },
            DescriptorInitializerCell {
                absent: None,
                key: key(ProvenanceRole::InitializerCell, 1),
                field: DescriptorCellReference {
                    key: key(ProvenanceRole::InitializerField, 1),
                    cell: env_identity,
                },
                content: ProtocolInitializerCellContent::Leaf {
                    constructor_key: key(ProvenanceRole::InitializerCellConstructor, 1),
                    wrapper: CellWrapper::Cell,
                    value: ProtocolInitializerStateTerm::Map(ProtocolMap {
                        payload_key: key(ProvenanceRole::MapPayload, 0),
                        body: ProtocolMapBody::Empty {
                            explicit_dot: false,
                        },
                    }),
                },
            },
        ],
    };
    (
        owner,
        DescriptorFixedConfiguration {
            root: DescriptorConfigurationRoot::GeneratedTop,
            declaration,
            initializer,
        },
    )
}

#[test]
fn fixed_configuration_validates_exact_closed_provenance() {
    let (owner, configuration) = fixed_configuration();
    configuration.validate(&owner).unwrap();
    let expected = configuration.expected_provenance_keys(&owner).unwrap();
    configuration
        .validate_complete_provenance(
            &owner,
            &key(ProvenanceRole::ConfigurationDeclaration, 0),
            &expected,
        )
        .unwrap();
    assert!(expected.contains(&key(ProvenanceRole::ConfigurationVariableType, 1)));
    assert!(expected.contains(&key(ProvenanceRole::KSequenceItem, 0)));
    assert_eq!(
        serde_json::to_value(&configuration).unwrap()["root"]["root_kind"],
        "generated_top"
    );
}

#[test]
fn fixed_configuration_rejects_wrong_keys_duplicates_and_tree_drift() {
    let (owner, configuration) = fixed_configuration();

    // The first field defines that key already.
    let mut repeated_key = configuration.clone();
    repeated_key.declaration.fields[1].reference.key = key(ProvenanceRole::ConfigurationField, 0);
    assert!(matches!(
        repeated_key.validate(&owner),
        Err(StateTransportError::DuplicateProvenance(repeated))
            if repeated == key(ProvenanceRole::ConfigurationField, 0)
    ));
    let mut wrong_key = configuration.clone();
    wrong_key.declaration.fields[1].reference.key = key(ProvenanceRole::ConfigurationCellName, 1);
    assert!(matches!(
        wrong_key.validate(&owner),
        Err(StateTransportError::UnexpectedProvenance {
            expected: ProvenanceRole::ConfigurationField,
            ..
        })
    ));

    let mut duplicate_external = configuration.clone();
    duplicate_external.initializer.variables[1].external_name = "$PGM".into();
    assert_eq!(
        duplicate_external.validate(&owner),
        Err(StateTransportError::DuplicateValue(
            TransportField::ExternalConfigurationVariableNames
        ))
    );

    // A struct literal's field order has no meaning: the cells match their declared fields
    // by identity, in any order.
    let mut reordered = configuration.clone();
    reordered.initializer.cells.swap(0, 1);
    assert_eq!(reordered.validate(&owner), Ok(()));
    // A declared field left out is located at the struct literal, and a field written twice at
    // its second cell.
    let mut missing = configuration.clone();
    missing.initializer.cells.pop();
    assert_eq!(
        missing.validate(&owner),
        Err(StateTransportError::InitializerDeclarationMismatch {
            at: key(ProvenanceRole::InitializerBody, 0)
        })
    );
    let mut repeated_field = configuration.clone();
    repeated_field.initializer.cells[1].field.cell =
        repeated_field.initializer.cells[0].field.cell.clone();
    assert_eq!(
        repeated_field.validate(&owner),
        Err(StateTransportError::InitializerDeclarationMismatch {
            at: key(ProvenanceRole::InitializerCell, 1)
        })
    );

    let expected = configuration.expected_provenance_keys(&owner).unwrap();
    let mut actual = expected.clone();
    actual.insert(key(ProvenanceRole::StableSymbol, 0));
    assert_eq!(
        configuration.validate_complete_provenance(
            &owner,
            &key(ProvenanceRole::ConfigurationDeclaration, 0),
            &actual,
        ),
        Err(StateTransportError::ExtraProvenance(key(
            ProvenanceRole::StableSymbol,
            0
        )))
    );
}

#[test]
fn nested_cell_identity_is_owner_qualified() {
    let left = item("LeftFrame", ItemKind::Cell);
    let right = item("RightFrame", ItemKind::Cell);
    let left_field = cell_field(&left, 0, "env", CellWrapper::Cell, BuiltinSort::Map);
    let right_field = cell_field(&right, 0, "env", CellWrapper::Cell, BuiltinSort::Map);
    assert_ne!(left_field.reference.cell, right_field.reference.cell);

    DescriptorConfigurationDeclaration {
        key: key(ProvenanceRole::ConfigurationDeclaration, 0),
        fields: vec![left_field],
    }
    .validate(&left)
    .unwrap();
}

struct Marker<const N: usize>;

fn marker<const N: usize>() -> TypeId {
    TypeId::of::<Marker<N>>()
}

macro_rules! markers {
    ($($index:literal)*) => {
        [$(marker::<$index> as fn() -> TypeId),*]
    };
}

fn keys<const N: usize>(offset: usize) -> [HostTypeKey; N] {
    let table = markers!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63 64 65 66 67 68 69 70 71 72 73 74 75 76 77 78 79 80 81 82 83 84 85 86 87 88 89 90 91 92 93 94 95 96 97 98 99 100 101 102 103 104 105 106 107 108 109 110 111 112 113 114 115 116 117 118 119 120 121 122 123 124 125 126 127 128 129 130 131 132 133 134 135 136 137 138 139 140 141 142 143 144 145 146 147 148 149 150 151 152 153 154 155 156 157 158 159 160 161 162 163 164 165 166 167 168 169 170 171 172 173 174 175 176 177 178 179 180 181 182 183 184 185 186 187 188 189 190 191 192 193 194 195 196 197 198 199 200 201 202 203 204 205 206 207 208 209 210 211 212 213 214 215 216 217 218 219 220 221 222 223);
    std::array::from_fn(|index| HostTypeKey(table[offset + index]))
}

#[test]
fn builtin_registry_resolves_map_and_id() {
    let operations_offset = BuiltinSort::ALL.len();
    let map_offset = operations_offset + krs_ir::BuiltinOperation::ALL.len();
    let list_offset = map_offset + krs_ir::TermMapOperation::ALL.len();
    let set_offset = list_offset + krs_ir::ListOperation::ALL.len();
    let registry = HostBuiltinRegistry {
        sorts: keys(0),
        operations: keys(operations_offset),
        map_operations: keys(map_offset),
        list_operations: keys(list_offset),
        set_operations: keys(set_offset),
        ml_connectives: keys(set_offset + krs_ir::SetOperation::ALL.len()),
        operators: keys(
            set_offset + krs_ir::SetOperation::ALL.len() + krs_ir::MlConnective::ALL.len(),
        ),
        list_notation: keys(
            set_offset
                + krs_ir::SetOperation::ALL.len()
                + krs_ir::MlConnective::ALL.len()
                + krs_ir::BuiltinOperator::ALL.len(),
        ),
        collection_methods: keys(
            set_offset
                + krs_ir::SetOperation::ALL.len()
                + krs_ir::MlConnective::ALL.len()
                + krs_ir::BuiltinOperator::ALL.len()
                + krs_ir::ListNotation::ALL.len(),
        ),
        token_operations: keys(
            set_offset
                + krs_ir::SetOperation::ALL.len()
                + krs_ir::MlConnective::ALL.len()
                + krs_ir::BuiltinOperator::ALL.len()
                + krs_ir::ListNotation::ALL.len()
                + krs_ir::CollectionMethod::ALL.len(),
        ),
    };
    registry.validate().unwrap();

    assert_eq!(registry.resolve_sort(marker::<3>()), Some(BuiltinSort::Map));
    assert_eq!(registry.resolve_sort(marker::<4>()), Some(BuiltinSort::Id));

    let mut collision = registry.clone();
    collision.sorts[3] = collision.sorts[4];
    assert_eq!(
        collision.validate(),
        Err(HostBuiltinRegistryError::ReusedRustType)
    );
}

#[test]
fn primary_key_is_configuration_declaration() {
    let (owner, configuration) = fixed_configuration();
    let actual: BTreeSet<_> = configuration.expected_provenance_keys(&owner).unwrap();
    assert!(matches!(
        configuration.validate_complete_provenance(
            &owner,
            &key(ProvenanceRole::InitializerDeclaration, 0),
            &actual,
        ),
        Err(StateTransportError::MismatchedProvenance { .. })
    ));
    // A primary of the declaration's role is still the declaration's key.
    let error = configuration
        .validate_complete_provenance(
            &owner,
            &key(ProvenanceRole::ConfigurationDeclaration, 1),
            &actual,
        )
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "expected provenance key `configuration_declaration#0`, found `configuration_declaration#1`"
    );
}

fn side_role(side: &str, left: ProvenanceRole, right: ProvenanceRole) -> ProvenanceRole {
    match side {
        "left" => left,
        "right" => right,
        _ => panic!("invalid test rule side"),
    }
}

fn rule_variable(side: &str, ordinal: u32, name: &str) -> DescriptorTerm {
    let key = key(
        side_role(
            side,
            ProvenanceRole::RuleLeftReference,
            ProvenanceRole::RuleRightReference,
        ),
        ordinal,
    );
    DescriptorTerm::Variable {
        key: key.clone(),
        path_key: key,
        name: name.into(),
    }
}

fn rule_cell(
    owner: &StableItemId,
    side: &str,
    ordinal: u32,
    name: &str,
    wrapper: CellWrapper,
    value: ProtocolRuleStateTerm<DescriptorTerm>,
) -> ProtocolRuleCell<DescriptorCellReference, DescriptorTerm> {
    ProtocolRuleCell {
        field: DescriptorCellReference {
            key: key(
                side_role(
                    side,
                    ProvenanceRole::RuleLeftCellsField,
                    ProvenanceRole::RuleRightCellsField,
                ),
                ordinal,
            ),
            cell: DescriptorCellIdentity {
                owner: owner.clone(),
                field: name.into(),
            },
        },
        wrapper_key: Some(key(
            side_role(
                side,
                ProvenanceRole::RuleLeftCellsWrapper,
                ProvenanceRole::RuleRightCellsWrapper,
            ),
            ordinal,
        )),
        wrapper: Some(wrapper),
        value,
    }
}

fn descriptor_context_alias() -> DescriptorContextAlias {
    let configuration = item("Machine", ItemKind::Configuration);
    DescriptorContextAlias {
        declaration_key: key(ProvenanceRole::ContextAliasDeclaration, 0),
        name_key: key(ProvenanceRole::ContextAliasName, 0),
        name: "operand_eval".into(),
        here_key: key(ProvenanceRole::ContextAliasHere, 0),
        here: "site".into(),
        pattern_key: key(ProvenanceRole::RulePattern, 0),
        configuration: DescriptorConfigurationReference {
            key: key(ProvenanceRole::RuleType, 0),
            configuration: configuration.clone(),
            subject: None,
        },
        bindings: vec![
            ProtocolContextAliasBinding {
                name: "site".into(),
                kind: ProtocolContextAliasBindingKind::Here,
            },
            ProtocolContextAliasBinding {
                name: "tail".into(),
                kind: ProtocolContextAliasBindingKind::KSequenceFrame,
            },
            ProtocolContextAliasBinding {
                name: "state".into(),
                kind: ProtocolContextAliasBindingKind::ConfigurationFrame,
            },
        ],
        pattern: DescriptorRuleCells {
            key: key(ProvenanceRole::RuleLeftCellsPayload, 0),
            cells: vec![rule_cell(
                &configuration,
                "left",
                0,
                "k",
                CellWrapper::KCell,
                ProtocolRuleStateTerm::KSequence(ProtocolRuleKSequence {
                    payload_key: key(ProvenanceRole::RuleLeftKSequencePayload, 0),
                    dot_k_key: None,
                    notation: DescriptorKSequenceNotation::Comma,
                    items: vec![ProtocolRuleKSequenceItem {
                        key: key(ProvenanceRole::RuleLeftKSequenceItem, 0),
                        value: rule_variable("left", 0, "site"),
                    }],
                    tail: ProtocolRuleFrame::Bind {
                        key: key(ProvenanceRole::RuleLeftKSequenceTail, 0),
                        binding: "tail".into(),
                    },
                }),
            )],
            remainder: ProtocolRuleFrame::Bind {
                key: key(ProvenanceRole::RuleLeftCellsRemainder, 0),
                binding: "state".into(),
            },
        },
        result: None,
    }
}

#[test]
fn context_alias_protocol_rejects_lost_or_mismatched_structural_frames() {
    let alias = descriptor_context_alias();
    alias.validate(ItemKind::ContextAlias).unwrap();
    let expected = alias.expected_provenance_keys().unwrap();
    alias
        .validate_complete_provenance(
            ItemKind::ContextAlias,
            &key(ProvenanceRole::ContextAliasDeclaration, 0),
            &expected,
        )
        .unwrap();

    let mut mismatched_tail = alias.clone();
    let ProtocolRuleStateTerm::KSequence(sequence) = &mut mismatched_tail.pattern.cells[0].value
    else {
        unreachable!()
    };
    let ProtocolRuleFrame::Bind { binding, .. } = &mut sequence.tail else {
        unreachable!()
    };
    *binding = "missing_tail".into();
    assert!(matches!(
        mismatched_tail.validate(ItemKind::ContextAlias),
        Err(StateTransportError::InvalidTerm(
            StateTermReason::AliasFrameBindingMismatch
        ))
    ));

    let mut lost_configuration = alias;
    lost_configuration.pattern.remainder = ProtocolRuleFrame::Exact;
    assert!(matches!(
        lost_configuration.validate(ItemKind::ContextAlias),
        Err(StateTransportError::InvalidTerm(
            StateTermReason::AliasBindingCatalogMismatch
        ))
    ));
}

/// A `?` cell's `Some(..)` and `None` and a collection's instance list are
/// well-formed states of a context alias's one-sided pattern: the wire
/// carries them as it carries a rule's subject, and the collector and the
/// compiler answer for them at the entry. No alias binding names an
/// instances rest, so a bound one has no binding.
#[test]
fn context_alias_protocol_carries_optional_and_collection_entries() {
    let configuration = item("Machine", ItemKind::Configuration);
    let instances = |rest| {
        ProtocolRuleStateTerm::Instances(ProtocolRuleInstances {
            delimiter: InstanceDelimiter::Brace,
            front: Vec::new(),
            rest,
            back: Vec::new(),
        })
    };
    let mut alias = descriptor_context_alias();
    alias.pattern.cells.extend([
        rule_cell(
            &configuration,
            "left",
            1,
            "counter",
            CellWrapper::Cell,
            ProtocolRuleStateTerm::Present {
                value: Box::new(ProtocolRuleStateTerm::Term(rule_variable("left", 1, "x"))),
            },
        ),
        rule_cell(
            &configuration,
            "left",
            2,
            "flag",
            CellWrapper::Cell,
            ProtocolRuleStateTerm::Absent,
        ),
        rule_cell(
            &configuration,
            "left",
            3,
            "bag",
            CellWrapper::Cell,
            instances(ProtocolRuleFrame::Anonymous {
                key: key(ProvenanceRole::RuleLeftCellsInstancesRest, 0),
            }),
        ),
    ]);
    alias.validate(ItemKind::ContextAlias).unwrap();

    alias.pattern.cells[3].value = instances(ProtocolRuleFrame::Bind {
        key: key(ProvenanceRole::RuleLeftCellsInstancesRest, 0),
        binding: "instances0".into(),
    });
    assert!(matches!(
        alias.validate(ItemKind::ContextAlias),
        Err(StateTransportError::InvalidTerm(
            StateTermReason::AliasFrameBindingMismatch
        ))
    ));
}

/// Each key field of an alias has its role, each key one definition, and
/// its keys are the anchors; a cell value's path names its head.
#[test]
fn context_alias_keys_have_their_roles_and_one_definition() {
    let alias = descriptor_context_alias();
    let anchors = alias.expected_provenance_keys().unwrap();
    let check = |alias: &DescriptorContextAlias| {
        alias.validate_complete_provenance(
            ItemKind::ContextAlias,
            &key(ProvenanceRole::ContextAliasDeclaration, 0),
            &anchors,
        )
    };
    check(&alias).unwrap();

    // Swapped name and `here` keys: each field holds the other's role.
    let mut swapped = alias.clone();
    std::mem::swap(&mut swapped.name_key, &mut swapped.here_key);
    assert_eq!(
        check(&swapped),
        Err(StateTransportError::UnexpectedProvenance {
            expected: ProvenanceRole::ContextAliasName,
            actual: key(ProvenanceRole::ContextAliasHere, 0),
        })
    );

    // The tail's key repeated by the cells' remainder.
    let mut repeated = alias.clone();
    repeated.pattern.remainder = ProtocolRuleFrame::Bind {
        key: key(ProvenanceRole::RuleLeftCellsPayload, 0),
        binding: "state".into(),
    };
    assert_eq!(
        check(&repeated),
        Err(StateTransportError::UnexpectedProvenance {
            expected: ProvenanceRole::RuleLeftCellsRemainder,
            actual: key(ProvenanceRole::RuleLeftCellsPayload, 0),
        })
    );
    let mut repeated = alias.clone();
    let ProtocolRuleStateTerm::KSequence(sequence) = &mut repeated.pattern.cells[0].value else {
        unreachable!()
    };
    sequence.items.push(ProtocolRuleKSequenceItem {
        key: key(ProvenanceRole::RuleLeftKSequenceItem, 0),
        value: rule_variable("left", 1, "other"),
    });
    assert_eq!(
        check(&repeated),
        Err(StateTransportError::DuplicateProvenance(key(
            ProvenanceRole::RuleLeftKSequenceItem,
            0
        )))
    );

    // A cell value's path is its head's key.
    let mut path = alias.clone();
    let ProtocolRuleStateTerm::KSequence(sequence) = &mut path.pattern.cells[0].value else {
        unreachable!()
    };
    let DescriptorTerm::Variable { path_key, .. } = &mut sequence.items[0].value else {
        unreachable!()
    };
    *path_key = key(ProvenanceRole::RuleLeftPath, 0);
    assert_eq!(
        check(&path),
        Err(StateTransportError::MismatchedProvenance {
            expected: key(ProvenanceRole::RuleLeftReference, 0),
            actual: key(ProvenanceRole::RuleLeftPath, 0),
        })
    );

    // An anchor no node consumes.
    let mut extra = anchors.clone();
    extra.insert(key(ProvenanceRole::RuleBindingType, 0));
    assert_eq!(
        alias.validate_complete_provenance(
            ItemKind::ContextAlias,
            &key(ProvenanceRole::ContextAliasDeclaration, 0),
            &extra,
        ),
        Err(StateTransportError::ExtraProvenance(key(
            ProvenanceRole::RuleBindingType,
            0
        )))
    );
}

fn term_rule_binding(name: &str, ordinal: u32, sort: DescriptorSortRef) -> DescriptorRuleBinding {
    ProtocolRuleBinding {
        name: name.into(),
        kind: ProtocolRuleBindingKind::Term {
            sort: DescriptorSortReference {
                key: key(ProvenanceRole::RuleBindingType, ordinal),
                sort,
            },
        },
    }
}

fn frame_rule_binding(
    name: &str,
    kind: ProtocolRuleBindingKind<DescriptorSortReference>,
) -> DescriptorRuleBinding {
    ProtocolRuleBinding {
        name: name.into(),
        kind,
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "Keeps the complete two-cell rewrite legible in one fixture."
)]
fn var_configuration_rule() -> (StableItemId, DescriptorConfigurationRule) {
    let configuration = item("Machine", ItemKind::Configuration);
    let rule_id = item("var", ItemKind::Rule);
    let subject = DescriptorRuleCells {
        key: key(ProvenanceRole::RuleLeftCellsPayload, 0),
        cells: vec![
            rule_cell(
                &configuration,
                "left",
                0,
                "k",
                CellWrapper::KCell,
                ProtocolRuleStateTerm::KSequence(ProtocolRuleKSequence {
                    payload_key: key(ProvenanceRole::RuleLeftKSequencePayload, 0),
                    dot_k_key: None,
                    notation: DescriptorKSequenceNotation::Comma,
                    items: vec![ProtocolRuleKSequenceItem {
                        key: key(ProvenanceRole::RuleLeftKSequenceItem, 0),
                        value: rule_variable("left", 0, "X"),
                    }],
                    tail: ProtocolRuleFrame::Bind {
                        key: key(ProvenanceRole::RuleLeftKSequenceTail, 0),
                        binding: "tail".into(),
                    },
                }),
            ),
            rule_cell(
                &configuration,
                "left",
                1,
                "env",
                CellWrapper::Cell,
                ProtocolRuleStateTerm::Map(ProtocolRuleMap {
                    payload_key: key(ProvenanceRole::RuleLeftMapPayload, 0),
                    body: ProtocolRuleMapBody::Items {
                        items: vec![ProtocolRuleMapItem {
                            key_key: key(ProvenanceRole::RuleLeftMapKey, 0),
                            key: rule_variable("left", 1, "X"),
                            value_key: key(ProvenanceRole::RuleLeftMapValue, 0),
                            value: rule_variable("left", 2, "V"),
                        }],
                        remainder: ProtocolRuleFrame::Bind {
                            key: key(ProvenanceRole::RuleLeftMapRemainder, 0),
                            binding: "rest".into(),
                        },
                    },
                }),
            ),
        ],
        remainder: ProtocolRuleFrame::Bind {
            key: key(ProvenanceRole::RuleLeftCellsRemainder, 0),
            binding: "state".into(),
        },
    };
    let result = DescriptorRuleCells {
        key: key(ProvenanceRole::RuleRightCellsPayload, 0),
        cells: vec![rule_cell(
            &configuration,
            "right",
            0,
            "k",
            CellWrapper::KCell,
            ProtocolRuleStateTerm::KSequence(ProtocolRuleKSequence {
                payload_key: key(ProvenanceRole::RuleRightKSequencePayload, 0),
                dot_k_key: None,
                notation: DescriptorKSequenceNotation::Comma,
                items: vec![ProtocolRuleKSequenceItem {
                    key: key(ProvenanceRole::RuleRightKSequenceItem, 0),
                    value: rule_variable("right", 0, "V"),
                }],
                tail: ProtocolRuleFrame::Reuse {
                    key: key(ProvenanceRole::RuleRightKSequenceTail, 0),
                    binding: "tail".into(),
                },
            }),
        )],
        remainder: ProtocolRuleFrame::Reuse {
            key: key(ProvenanceRole::RuleRightCellsRemainder, 0),
            binding: "state".into(),
        },
    };
    (
        rule_id,
        DescriptorConfigurationRule {
            sentence_kind: krs_ir::ConfigurationSentenceKind::Transition,
            label: None,
            priority: None,
            nondet: None,
            skipped_operand: None,
            requires: None,
            claim: None,
            pattern_key: key(ProvenanceRole::RulePattern, 0),
            subject_configuration: DescriptorConfigurationReference {
                key: key(ProvenanceRole::RuleType, 0),
                configuration: configuration.clone(),
                subject: None,
            },
            result_key: Some(key(ProvenanceRole::RuleResult, 0)),
            result_configuration: Some(DescriptorConfigurationReference {
                key: key(ProvenanceRole::RuleResultType, 0),
                configuration,
                subject: None,
            }),
            bindings: vec![
                term_rule_binding("X", 0, DescriptorSortRef::Builtin(BuiltinSort::Id)),
                frame_rule_binding("tail", ProtocolRuleBindingKind::KSequenceFrame),
                term_rule_binding(
                    "V",
                    1,
                    DescriptorSortRef::Declared(item("Value", ItemKind::Sort)),
                ),
                frame_rule_binding("rest", ProtocolRuleBindingKind::MapFrame),
                frame_rule_binding("state", ProtocolRuleBindingKind::ConfigurationFrame),
            ],
            subject,
            result: Some(result),
            existentials: Vec::new(),
            ensures: None,
            fresh: Vec::new(),
            evaluation: None,
        },
    )
}

fn rule_origin(index: usize) -> OriginStack {
    let start = u32::try_from(index).unwrap();
    testing::authored_in(
        package(),
        "src/calc.rs",
        testing::digest_with("1234567890abcdef".repeat(4)),
        start,
        start + 1,
    )
}

#[test]
fn configuration_rule_round_trips_with_exact_side_specific_provenance() {
    let (rule_id, rule) = var_configuration_rule();
    rule.validate(ItemKind::Rule).unwrap();
    let expected = rule.expected_provenance_keys(ItemKind::Rule).unwrap();
    rule.validate_complete_provenance(
        ItemKind::Rule,
        &key(ProvenanceRole::RuleDeclaration, 0),
        &expected,
    )
    .unwrap();
    assert!(expected.contains(&key(ProvenanceRole::RuleBindingType, 0)));
    assert!(expected.contains(&key(ProvenanceRole::RuleBindingType, 1)));
    assert!(expected.contains(&key(ProvenanceRole::RuleLeftMapRemainder, 0)));
    assert!(expected.contains(&key(ProvenanceRole::RuleRightKSequenceTail, 0)));
    assert!(
        !expected
            .iter()
            .any(|entry| entry.role() == ProvenanceRole::RuleLeftPath)
    );

    let provenance = DescriptorProvenance::new(
        key(ProvenanceRole::RuleDeclaration, 0),
        expected
            .into_iter()
            .enumerate()
            .map(|(index, key)| DescriptorNodeOrigin::new(key, rule_origin(index)))
            .collect(),
    )
    .unwrap();
    let bundle = DescriptorBundle::new(vec![krs_ir::testing::descriptor(
        rule_id,
        BTreeMap::default(),
        provenance,
        DescriptorPayload::ConfigurationRule(Box::new(rule)),
    )])
    .unwrap();
    testing::assert_canonical_contract(&bundle);
    let json = bundle.to_canonical_json().unwrap();
    assert!(json.contains(&format!(
        "\"protocol_version\":{}",
        krs_ir::SchemaVersion::CURRENT.0
    )));
    assert!(json.contains("\"configuration_rule\""));
}

#[test]
fn configuration_rule_protocol_rejects_alias_and_simplification_at_the_boundary() {
    for (kind, reason) in [
        (
            SentenceKind::Alias,
            StateTermReason::ConfigurationStaticAlias,
        ),
        (
            SentenceKind::Simplification,
            StateTermReason::ConfigurationSimplification,
        ),
    ] {
        let expected = StateTransportError::InvalidTerm(reason);
        assert_eq!(
            krs_ir::ConfigurationSentenceKind::try_from(kind).unwrap_err(),
            expected
        );
        let (_, descriptor) = var_configuration_rule();
        let mut json = serde_json::to_value(descriptor).unwrap();
        json["sentence_kind"] = serde_json::to_value(kind).unwrap();
        let error = serde_json::from_value::<DescriptorConfigurationRule>(json).unwrap_err();
        assert!(error.to_string().contains(&expected.to_string()));
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "One literal requires term and its exact provenance checks."
)]
fn configuration_requires_is_exact_and_term_binding_only() {
    let (_, mut rule) = var_configuration_rule();
    rule.requires = Some(DescriptorRuleCondition {
        key: key(ProvenanceRole::RuleRequires, 0),
        term: DescriptorTerm::Application {
            instance: Vec::new(),
            head_class: DescriptorApplicationHeadClass::Applied,
            reference: DescriptorApplicationReference {
                key: key(ProvenanceRole::RuleRequiresApplicationHead, 0),
                application: DescriptorApplicationRef::Builtin(BuiltinOperation::IntGreater),
            },
            path_key: key(ProvenanceRole::RuleRequiresPath, 0),
            arguments: vec![
                DescriptorTermArgument::Positional {
                    value: Box::new(DescriptorTerm::Variable {
                        key: key(ProvenanceRole::RuleRequiresReference, 0),
                        path_key: key(ProvenanceRole::RuleRequiresPath, 1),
                        name: "X".into(),
                    }),
                },
                DescriptorTermArgument::Positional {
                    value: Box::new(DescriptorTerm::Literal {
                        key: key(ProvenanceRole::RuleRequiresLiteral, 0),
                        literal: DescriptorLiteral::Int("0".into()),
                    }),
                },
            ]
            .try_into()
            .unwrap(),
            update: None,
            open: false,
        },
    });

    let expected = rule.expected_provenance_keys(ItemKind::Rule).unwrap();
    assert!(expected.contains(&key(ProvenanceRole::RuleRequires, 0)));
    assert!(expected.contains(&key(ProvenanceRole::RuleRequiresPath, 0)));
    assert!(expected.contains(&key(ProvenanceRole::RuleRequiresPath, 1)));
    assert!(expected.contains(&key(ProvenanceRole::RuleRequiresApplicationHead, 0)));
    assert!(expected.contains(&key(ProvenanceRole::RuleRequiresReference, 0)));
    assert!(expected.contains(&key(ProvenanceRole::RuleRequiresLiteral, 0)));

    // A condition sees every variable the left side binds: the computation
    // and map remainders are `Tail:K` and `Rest:Map`, while the
    // configuration remainder binds no variable.
    for (remainder, accepted) in [("tail", true), ("rest", true), ("state", false)] {
        let mut structural_frame = rule.clone();
        let DescriptorTerm::Application { arguments, .. } =
            &mut structural_frame.requires.as_mut().unwrap().term
        else {
            unreachable!()
        };
        let krs_ir::Arguments::Positional(arguments) = arguments else {
            unreachable!()
        };
        let DescriptorTerm::Variable { name, .. } = arguments[0].as_mut() else {
            unreachable!()
        };
        *name = remainder.into();
        let validated = structural_frame.validate(ItemKind::Rule);
        if accepted {
            assert!(validated.is_ok(), "{remainder}: {validated:?}");
        } else {
            assert!(
                matches!(
                    validated,
                    Err(StateTransportError::InvalidTerm(
                        StateTermReason::RuleVariableBindingIsNotATerm
                    ))
                ),
                "{remainder}: {validated:?}"
            );
        }
    }

    // A result sees the same variables: the computation and map remainders
    // are terms there too, while the configuration remainder is none.
    for (remainder, accepted) in [("tail", true), ("rest", true), ("state", false)] {
        let mut remainder_in_result = rule.clone();
        let ProtocolRuleStateTerm::KSequence(sequence) =
            &mut remainder_in_result.result.as_mut().unwrap().cells[0].value
        else {
            unreachable!()
        };
        let DescriptorTerm::Variable { name, .. } = &mut sequence.items[0].value else {
            unreachable!()
        };
        *name = remainder.into();
        let validated = remainder_in_result.validate(ItemKind::Rule);
        if accepted {
            assert!(validated.is_ok(), "{remainder}: {validated:?}");
        } else {
            assert!(
                matches!(
                    validated,
                    Err(StateTransportError::InvalidTerm(
                        StateTermReason::RuleVariableBindingIsNotATerm
                    ))
                ),
                "{remainder}: {validated:?}"
            );
        }
    }

    let mut state_role_in_term = rule.clone();
    let DescriptorTerm::Application { arguments, .. } =
        &mut state_role_in_term.requires.as_mut().unwrap().term
    else {
        unreachable!()
    };
    let krs_ir::Arguments::Positional(arguments) = arguments else {
        unreachable!()
    };
    let value = &mut arguments[1];
    let DescriptorTerm::Literal {
        key: literal_key, ..
    } = value.as_mut()
    else {
        unreachable!()
    };
    *literal_key = key(ProvenanceRole::CellsPayload, 0);
    assert!(matches!(
        state_role_in_term.validate(ItemKind::Rule),
        Err(StateTransportError::UnexpectedProvenance { .. })
    ));

    let mut wrong_nested_role = rule;
    let DescriptorTerm::Application { arguments, .. } =
        &mut wrong_nested_role.requires.as_mut().unwrap().term
    else {
        unreachable!()
    };
    let krs_ir::Arguments::Positional(arguments) = arguments else {
        unreachable!()
    };
    let value = &mut arguments[1];
    let DescriptorTerm::Literal {
        key: literal_key, ..
    } = value.as_mut()
    else {
        unreachable!()
    };
    *literal_key = key(ProvenanceRole::RuleRightLiteral, 0);
    assert!(matches!(
        wrong_nested_role.validate(ItemKind::Rule),
        Err(StateTransportError::UnexpectedProvenance { .. })
    ));
}

#[test]
fn configuration_rule_rejects_binding_frame_and_provenance_drift() {
    let (_, rule) = var_configuration_rule();

    let mut wrong_order = rule.clone();
    wrong_order.bindings.swap(0, 1);
    assert!(matches!(
        wrong_order.validate(ItemKind::Rule),
        Err(StateTransportError::InvalidTerm(_))
    ));

    let mut wrong_kind = rule.clone();
    wrong_kind.bindings[1].kind = ProtocolRuleBindingKind::MapFrame;
    assert!(matches!(
        wrong_kind.validate(ItemKind::Rule),
        Err(StateTransportError::InvalidTerm(_))
    ));

    let mut wrong_sort_key = rule.clone();
    let ProtocolRuleBindingKind::Term { sort } = &mut wrong_sort_key.bindings[2].kind else {
        unreachable!()
    };
    sort.key = key(ProvenanceRole::RuleExistentialBinderSort, 0);
    assert!(matches!(
        wrong_sort_key.validate(ItemKind::Rule),
        Err(StateTransportError::UnexpectedProvenance {
            expected: ProvenanceRole::RuleBindingType,
            ..
        })
    ));

    let mut wrong_sort_kind = rule.clone();
    let ProtocolRuleBindingKind::Term { sort } = &mut wrong_sort_kind.bindings[2].kind else {
        unreachable!()
    };
    sort.sort = DescriptorSortRef::Declared(item("Machine", ItemKind::Configuration));
    assert!(matches!(
        wrong_sort_kind.validate(ItemKind::Rule),
        Err(StateTransportError::ItemKind { .. })
    ));

    // A result remainder reusing no subject frame of its kind is carried as written: whether it
    // does pairs the result with the subject, which the collector judges after the entries'
    // kinds, and the compiler pairs each frame with the subject's.
    let mut unbound_reuse = rule.clone();
    unbound_reuse.result.as_mut().unwrap().remainder = ProtocolRuleFrame::Reuse {
        key: key(ProvenanceRole::RuleRightCellsRemainder, 0),
        binding: "missing".into(),
    };
    assert_eq!(unbound_reuse.validate(ItemKind::Rule), Ok(()));

    let mut wrong_result_kind = rule.clone();
    wrong_result_kind.result.as_mut().unwrap().remainder = ProtocolRuleFrame::Reuse {
        key: key(ProvenanceRole::RuleRightCellsRemainder, 0),
        binding: "rest".into(),
    };
    assert_eq!(wrong_result_kind.validate(ItemKind::Rule), Ok(()));

    let mut wrong_side = rule;
    wrong_side.result.as_mut().unwrap().cells[0].field.key =
        key(ProvenanceRole::RuleLeftCellsField, 0);
    assert!(matches!(
        wrong_side.validate(ItemKind::Rule),
        Err(StateTransportError::UnexpectedProvenance { .. })
    ));
}

fn wildcard_configuration_rule() -> DescriptorConfigurationRule {
    let configuration = item("Machine", ItemKind::Configuration);
    DescriptorConfigurationRule {
        sentence_kind: krs_ir::ConfigurationSentenceKind::Transition,
        label: None,
        priority: None,
        nondet: None,
        skipped_operand: None,
        requires: None,
        claim: None,
        pattern_key: key(ProvenanceRole::RulePattern, 0),
        subject_configuration: DescriptorConfigurationReference {
            key: key(ProvenanceRole::RuleType, 0),
            configuration: configuration.clone(),
            subject: None,
        },
        result_key: Some(key(ProvenanceRole::RuleResult, 0)),
        result_configuration: Some(DescriptorConfigurationReference {
            key: key(ProvenanceRole::RuleResultType, 0),
            configuration: configuration.clone(),
            subject: None,
        }),
        bindings: Vec::new(),
        subject: DescriptorRuleCells {
            key: key(ProvenanceRole::RuleLeftCellsPayload, 0),
            cells: vec![rule_cell(
                &configuration,
                "left",
                0,
                "control",
                CellWrapper::Cell,
                ProtocolRuleStateTerm::Term(DescriptorTerm::Wildcard {
                    key: key(ProvenanceRole::RuleLeftWildcard, 0),
                }),
            )],
            remainder: ProtocolRuleFrame::Exact,
        },
        result: Some(DescriptorRuleCells {
            key: key(ProvenanceRole::RuleRightCellsPayload, 0),
            cells: vec![rule_cell(
                &configuration,
                "right",
                0,
                "control",
                CellWrapper::Cell,
                ProtocolRuleStateTerm::Term(DescriptorTerm::Literal {
                    key: key(ProvenanceRole::RuleRightLiteral, 0),
                    literal: DescriptorLiteral::Bool(true),
                }),
            )],
            remainder: ProtocolRuleFrame::Exact,
        }),
        existentials: Vec::new(),
        ensures: None,
        fresh: Vec::new(),
        evaluation: None,
    }
}

#[test]
fn stable_configuration_rule_accepts_only_exact_subject_wildcards() {
    let rule = wildcard_configuration_rule();
    let keys = rule.expected_provenance_keys(ItemKind::Rule).unwrap();
    assert!(keys.contains(&key(ProvenanceRole::RuleLeftWildcard, 0)));

    let mut wrong_role = rule.clone();
    let ProtocolRuleStateTerm::Term(DescriptorTerm::Wildcard { key: wildcard }) =
        &mut wrong_role.subject.cells[0].value
    else {
        unreachable!()
    };
    *wildcard = key(ProvenanceRole::RuleLeftLiteral, 0);
    assert!(matches!(
        wrong_role.validate(ItemKind::Rule),
        Err(StateTransportError::UnexpectedProvenance {
            expected: ProvenanceRole::RuleLeftWildcard,
            ..
        })
    ));

    let mut result_wildcard = rule;
    result_wildcard.result.as_mut().unwrap().cells[0].value =
        ProtocolRuleStateTerm::Term(DescriptorTerm::Wildcard {
            key: key(ProvenanceRole::RuleLeftWildcard, 0),
        });
    assert!(matches!(
        result_wildcard.validate(ItemKind::Rule),
        Err(StateTransportError::InvalidTerm(_))
    ));
}

struct HostRuleConfiguration;
struct HostRuleCellField;
struct HostRuleTermSort;

fn host_type_id<T: 'static>() -> TypeId {
    TypeId::of::<T>()
}

fn host_type_key<T: 'static>() -> HostTypeKey {
    HostTypeKey(host_type_id::<T>)
}

fn host_wildcard_configuration_rule() -> HostConfigurationRule {
    let configuration_key = host_type_key::<HostRuleConfiguration>();
    let configuration = || HostConfigurationReference {
        key: key(ProvenanceRole::RuleType, 0),
        configuration: HostTypeReference {
            key: configuration_key,
            authored_path: "Machine".into(),
        },
    };
    let host_cell = |side: &str, value| ProtocolRuleCell {
        field: HostCellReference {
            key: key(
                side_role(
                    side,
                    ProvenanceRole::RuleLeftCellsField,
                    ProvenanceRole::RuleRightCellsField,
                ),
                0,
            ),
            cell: HostCellIdentity {
                owner: configuration_key,
                field: host_type_key::<HostRuleCellField>(),
            },
        },
        wrapper_key: Some(key(
            side_role(
                side,
                ProvenanceRole::RuleLeftCellsWrapper,
                ProvenanceRole::RuleRightCellsWrapper,
            ),
            0,
        )),
        wrapper: Some(CellWrapper::Cell),
        value: ProtocolRuleStateTerm::Term(value),
    };
    HostConfigurationRule {
        sentence_kind: krs_ir::ConfigurationSentenceKind::Transition,
        label: None,
        priority: None,
        nondet: None,
        skipped_operand: None,
        requires: None,
        claim: None,
        pattern_key: key(ProvenanceRole::RulePattern, 0),
        subject_configuration: configuration(),
        result_key: Some(key(ProvenanceRole::RuleResult, 0)),
        result_configuration: Some(HostConfigurationReference {
            key: key(ProvenanceRole::RuleResultType, 0),
            ..configuration()
        }),
        bindings: Vec::new(),
        subject: HostRuleCells {
            key: key(ProvenanceRole::RuleLeftCellsPayload, 0),
            cells: vec![host_cell(
                "left",
                HostTerm::Wildcard {
                    key: key(ProvenanceRole::RuleLeftWildcard, 0),
                },
            )],
            remainder: ProtocolRuleFrame::Exact,
        },
        result: Some(HostRuleCells {
            key: key(ProvenanceRole::RuleRightCellsPayload, 0),
            cells: vec![host_cell(
                "right",
                HostTerm::Literal {
                    key: key(ProvenanceRole::RuleRightLiteral, 0),
                    literal: DescriptorLiteral::Bool(true),
                },
            )],
            remainder: ProtocolRuleFrame::Exact,
        }),
        existentials: Vec::new(),
        ensures: None,
        fresh: Vec::new(),
        evaluation: None,
    }
}

fn host_typed_configuration_rule() -> HostConfigurationRule {
    let mut rule = host_wildcard_configuration_rule();
    rule.bindings = vec![ProtocolRuleBinding {
        name: "X".into(),
        kind: ProtocolRuleBindingKind::Term {
            sort: HostSortReference {
                key: key(ProvenanceRole::RuleBindingType, 0),
                target: HostTypeReference {
                    key: host_type_key::<HostRuleTermSort>(),
                    authored_path: "Value".into(),
                },
            },
        },
    }];
    rule.subject.cells[0].value = ProtocolRuleStateTerm::Term(HostTerm::Variable {
        key: key(ProvenanceRole::RuleLeftReference, 0),
        path_key: key(ProvenanceRole::RuleLeftReference, 0),
        name: "X".into(),
    });
    rule.result.as_mut().unwrap().cells[0].value =
        ProtocolRuleStateTerm::Term(HostTerm::Variable {
            key: key(ProvenanceRole::RuleRightReference, 0),
            path_key: key(ProvenanceRole::RuleRightReference, 0),
            name: "X".into(),
        });
    rule
}

#[test]
fn host_configuration_rule_accepts_only_exact_subject_wildcards() {
    let rule = host_wildcard_configuration_rule();
    rule.validate(ItemKind::Rule).unwrap();

    let mut wrong_role = rule.clone();
    let ProtocolRuleStateTerm::Term(HostTerm::Wildcard { key: wildcard }) =
        &mut wrong_role.subject.cells[0].value
    else {
        unreachable!()
    };
    *wildcard = key(ProvenanceRole::RuleLeftLiteral, 0);
    assert!(matches!(
        wrong_role.validate(ItemKind::Rule),
        Err(StateTransportError::UnexpectedProvenance { .. })
    ));

    let mut result_wildcard = rule;
    result_wildcard.result.as_mut().unwrap().cells[0].value =
        ProtocolRuleStateTerm::Term(HostTerm::Wildcard {
            key: key(ProvenanceRole::RuleLeftWildcard, 0),
        });
    assert!(matches!(
        result_wildcard.validate(ItemKind::Rule),
        Err(StateTransportError::InvalidTerm(_))
    ));
}

#[test]
fn host_configuration_rule_requires_exact_typed_binding_catalog() {
    let rule = host_typed_configuration_rule();
    rule.validate(ItemKind::Rule).unwrap();

    let mut wrong_kind = rule.clone();
    wrong_kind.bindings[0].kind = ProtocolRuleBindingKind::KSequenceFrame;
    assert!(matches!(
        wrong_kind.validate(ItemKind::Rule),
        Err(StateTransportError::InvalidTerm(_))
    ));

    let mut wrong_sort_key = rule;
    let ProtocolRuleBindingKind::Term { sort } = &mut wrong_sort_key.bindings[0].kind else {
        unreachable!()
    };
    sort.key = key(ProvenanceRole::RuleType, 0);
    assert!(matches!(
        wrong_sort_key.validate(ItemKind::Rule),
        Err(StateTransportError::UnexpectedProvenance {
            expected: ProvenanceRole::RuleBindingType,
            ..
        })
    ));
}

#[test]
fn simultaneous_k_and_map_update_is_structured() {
    let (_, mut rule) = var_configuration_rule();
    let configuration = rule
        .result_configuration
        .as_ref()
        .unwrap()
        .configuration
        .clone();
    rule.bindings.insert(
        4,
        term_rule_binding("E", 2, DescriptorSortRef::Builtin(BuiltinSort::Map)),
    );
    rule.subject.cells.push(rule_cell(
        &configuration,
        "left",
        2,
        "map_source",
        CellWrapper::Cell,
        ProtocolRuleStateTerm::Term(rule_variable("left", 3, "E")),
    ));
    rule.result.as_mut().unwrap().cells.push(rule_cell(
        &configuration,
        "right",
        1,
        "env",
        CellWrapper::Cell,
        ProtocolRuleStateTerm::Map(ProtocolRuleMap {
            payload_key: key(ProvenanceRole::RuleRightMapPayload, 0),
            body: ProtocolRuleMapBody::Update {
                base_key: key(ProvenanceRole::RuleRightMapUpdateBase, 0),
                base: rule_variable("right", 1, "E"),
                key_key: key(ProvenanceRole::RuleRightMapKey, 0),
                key: rule_variable("right", 2, "X"),
                value_key: key(ProvenanceRole::RuleRightMapValue, 0),
                value: rule_variable("right", 3, "V"),
            },
        }),
    ));
    rule.validate(ItemKind::Rule).unwrap();
    let keys = rule.expected_provenance_keys(ItemKind::Rule).unwrap();
    assert!(keys.contains(&key(ProvenanceRole::RuleRightMapUpdateBase, 0)));
    assert!(keys.contains(&key(ProvenanceRole::RuleRightCellsField, 1)));
}

/// An empty `map![]` in a rule is a shell like any other: it defines its
/// payload key, anchored at its invocation.
#[test]
fn empty_rule_map_shell_has_its_payload_key() {
    let (_, mut rule) = var_configuration_rule();
    let configuration = rule
        .result_configuration
        .as_ref()
        .unwrap()
        .configuration
        .clone();
    rule.result.as_mut().unwrap().cells.push(rule_cell(
        &configuration,
        "right",
        1,
        "env",
        CellWrapper::Cell,
        ProtocolRuleStateTerm::Map(ProtocolRuleMap {
            payload_key: key(ProvenanceRole::RuleRightMapPayload, 0),
            body: ProtocolRuleMapBody::Empty {
                explicit_dot: false,
            },
        }),
    ));
    rule.validate(ItemKind::Rule).unwrap();
    let keys = rule.expected_provenance_keys(ItemKind::Rule).unwrap();
    assert!(keys.contains(&key(ProvenanceRole::RuleRightMapPayload, 0)));
}

#[test]
fn repeated_cell_collection_spelling_is_closed_at_the_boundary() {
    use krs_ir::transport::configuration::DescriptorCellCollectionType;

    for (spelling, collection) in [
        ("List", DescriptorCellCollectionType::List),
        ("Map", DescriptorCellCollectionType::Map),
        ("Set", DescriptorCellCollectionType::Set),
    ] {
        assert_eq!(
            DescriptorCellCollectionType::try_from(spelling.to_owned()).unwrap(),
            collection
        );
        let json = serde_json::to_string(spelling).unwrap();
        assert_eq!(serde_json::to_string(&collection).unwrap(), json);
        assert_eq!(
            serde_json::from_str::<DescriptorCellCollectionType>(&json).unwrap(),
            collection
        );
    }

    for spelling in ["", "Bag", "bag", "sample", "Other"] {
        let expected =
            StateTransportError::InvalidTerm(StateTermReason::UnsupportedRepeatedCellCollection);
        assert_eq!(
            DescriptorCellCollectionType::try_from(spelling.to_owned()).unwrap_err(),
            expected
        );
        let json = serde_json::to_string(spelling).unwrap();
        assert!(
            serde_json::from_str::<DescriptorCellCollectionType>(&json)
                .unwrap_err()
                .to_string()
                .starts_with(&expected.to_string())
        );
    }
}
