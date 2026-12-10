use super::*;
use crate::{
    DefinitionLevel, DefinitionSortRef, DefinitionTerm, DefinitionValidationError, SemanticLevel,
    SemanticSortRef, SemanticTerm, SemanticValidationError, SymbolId, SymbolKind,
};
use krs_ir::{ItemKind, testing};

/// The BN128 G1 point requirement of the catalog's KRYPTO entries: `G1Point(Int, Int)`.
fn g1_point() -> krs_ir::HookConstructorRequirement {
    krs_ir::HookConstructorRequirement {
        sort: "G1Point".to_owned(),
        fields: vec![krs_ir::HookSort::Int; 2],
    }
}

/// The BN128 G2 point requirement of the catalog's KRYPTO entries: `G2Point(Int, Int, Int, Int)`.
fn g2_point() -> krs_ir::HookConstructorRequirement {
    krs_ir::HookConstructorRequirement {
        sort: "G2Point".to_owned(),
        fields: vec![krs_ir::HookSort::Int; 4],
    }
}

fn check<L: Validation>(term: &IrTerm<L>, declarations: &Declarations<L>) -> Result<(), L::Error> {
    check_cells::<L>(term, declarations, &BTreeSet::new())
}

fn check_cells<L: Validation>(
    term: &IrTerm<L>,
    declarations: &Declarations<L>,
    cell_ids: &BTreeSet<L::Cell>,
) -> Result<(), L::Error> {
    validate_term::<L>(
        term,
        &BTreeMap::new(),
        declarations,
        &BTreeMap::new(),
        &BTreeMap::new(),
        cell_ids,
        &mut BTreeSet::new(),
    )?;
    if !L::CHECK_CELL_REFERENCES_DURING_TERM_VALIDATION {
        validate_term_cell_references::<L>(term, declarations, cell_ids)?;
    }
    Ok(())
}

#[test]
fn cell_references_keep_level_specific_checks_and_order() {
    let semantic_cell = SemanticTerm::cell(
        testing::origin("cell"),
        SemanticSortRef::int(),
        SemanticId::new("undeclared").unwrap(),
        vec![SemanticTerm::token(testing::origin("content"), SemanticSortRef::int(), "0").unwrap()],
    );
    assert_eq!(
        check::<SemanticLevel>(&semantic_cell, &BTreeMap::new()),
        Err(SemanticValidationError::DanglingCell(
            SemanticId::new("undeclared").unwrap()
        ))
    );
    let empty_semantic = SemanticTerm::cell(
        testing::origin("cell"),
        SemanticSortRef::int(),
        SemanticId::new("undeclared").unwrap(),
        Vec::new(),
    );
    assert_eq!(
        check::<SemanticLevel>(&empty_semantic, &BTreeMap::new()),
        Err(SemanticValidationError::InvalidCellFraming),
    );
    let registered = BTreeSet::from([SemanticId::new("undeclared").unwrap()]);
    assert_eq!(
        check_cells::<SemanticLevel>(&semantic_cell, &BTreeMap::new(), &registered),
        Ok(())
    );
    assert_eq!(
        check_cells::<SemanticLevel>(&empty_semantic, &BTreeMap::new(), &registered),
        Err(SemanticValidationError::InvalidCellFraming)
    );

    let id = SymbolId::new("undeclared").unwrap();
    let empty_definition = DefinitionTerm::cell(
        testing::origin("cell"),
        DefinitionSortRef::int(),
        id.clone(),
        Vec::new(),
    );
    assert_eq!(
        check::<DefinitionLevel>(&empty_definition, &BTreeMap::new()),
        Err(DefinitionValidationError::DanglingSymbol(id.clone())),
    );
    assert_eq!(
        check::<DefinitionLevel>(
            &empty_definition,
            &BTreeMap::from([(id.clone(), SymbolKind::Sort)])
        ),
        Err(DefinitionValidationError::WrongSymbolKind {
            id: id.clone(),
            expected: SymbolKind::Cell,
            actual: SymbolKind::Sort,
        }),
    );
    assert_eq!(
        check::<DefinitionLevel>(&empty_definition, &BTreeMap::from([(id, SymbolKind::Cell)])),
        Err(DefinitionValidationError::InvalidCellFraming),
    );
}

#[test]
fn applications_keep_missing_reference_and_wrong_role_errors() {
    let authored = testing::item("terms", "constructor", ItemKind::Constructor);
    let semantic = SemanticTerm::application(
        testing::origin("application"),
        SemanticSortRef::int(),
        ApplicationRef::Declared(authored.clone()),
        Vec::new(),
    );
    for declarations in [
        BTreeMap::new(),
        BTreeMap::from([(authored.clone(), ItemKind::Constructor)]),
    ] {
        assert_eq!(
            check::<SemanticLevel>(&semantic, &declarations),
            Err(SemanticValidationError::DanglingProduction(Box::new(
                authored.clone()
            ))),
        );
    }
    assert_eq!(
        check::<SemanticLevel>(
            &semantic,
            &BTreeMap::from([(authored.clone(), ItemKind::Sort)])
        ),
        Err(SemanticValidationError::WrongItemKind {
            id: Box::new(authored),
            expected: ItemKind::Constructor,
            actual: ItemKind::Sort,
        }),
    );

    let symbol = SymbolId::new("constructor").unwrap();
    let definition = DefinitionTerm::application(
        testing::origin("application"),
        DefinitionSortRef::int(),
        ApplicationRef::Declared(symbol.clone()),
        Vec::new(),
    );
    for declarations in [
        BTreeMap::new(),
        BTreeMap::from([(symbol.clone(), SymbolKind::Production)]),
    ] {
        assert_eq!(
            check::<DefinitionLevel>(&definition, &declarations),
            Err(DefinitionValidationError::DanglingSymbol(symbol.clone())),
        );
    }
    assert_eq!(
        check::<DefinitionLevel>(
            &definition,
            &BTreeMap::from([(symbol.clone(), SymbolKind::Sort)])
        ),
        Err(DefinitionValidationError::WrongSymbolKind {
            id: symbol,
            expected: SymbolKind::Production,
            actual: SymbolKind::Sort,
        }),
    );
}

#[test]
fn duplicate_term_origins_precede_dangling_sorts_and_variables() {
    fn duplicate<L: Validation>(term: &IrTerm<L>) -> Result<(), L::Error> {
        validate_term::<L>(
            term,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
            &mut BTreeSet::from([term.origin().key().clone()]),
        )
    }
    let origin = testing::origin("duplicate");
    let semantic = SemanticTerm::variable(
        origin.clone(),
        SemanticSortRef::Declared(testing::item("sorts", "Missing", ItemKind::Sort)),
        SemanticId::new("missing").unwrap(),
    );
    assert_eq!(
        duplicate::<SemanticLevel>(&semantic),
        Err(SemanticValidationError::DuplicateSourceMapKey(
            origin.key().clone()
        )),
    );
    let definition = DefinitionTerm::variable(
        origin.clone(),
        DefinitionSortRef::Declared(SymbolId::new("missing").unwrap()),
        SemanticId::new("missing").unwrap(),
    );
    assert_eq!(
        duplicate::<DefinitionLevel>(&definition),
        Err(DefinitionValidationError::DuplicateSourceMapKey(
            origin.key().clone()
        )),
    );
}

/// A level's production attribute.
type LevelAttribute<L> = ProductionAttribute<<L as IrLevel>::Sort, <L as IrLevel>::Declaration>;

fn bn128_point_check<L: Validation>(
    sorts: &BTreeMap<&L::Declaration, &str>,
    point_sort: &L::Sort,
    constructors: &[(usize, Option<LevelAttribute<L>>)],
    hook: HookOperation,
) -> Result<(), L::Error> {
    let constructor_items = constructors
        .iter()
        .map(|(arity, _)| {
            (0..*arity)
                .map(|index| {
                    GrammarProductionItem::non_terminal(
                        testing::origin("point-field"),
                        ProductionFieldId::new(format!("field{index}")).unwrap(),
                        L::builtin_sort(BuiltinSort::Int),
                    )
                })
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let constructor_attributes = constructors
        .iter()
        .map(|(_, attribute)| attribute.iter().cloned().collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let result = L::builtin_sort(BuiltinSort::Bool);
    let argument_sorts = match hook {
        HookOperation::KryptoBn128Add => vec![point_sort.clone(), point_sort.clone()],
        HookOperation::KryptoBn128Mul => {
            vec![point_sort.clone(), L::builtin_sort(BuiltinSort::Int)]
        }
        HookOperation::KryptoBn128Ate => vec![L::builtin_sort(BuiltinSort::List); 2],
        _ => vec![point_sort.clone()],
    };
    let hook_items = argument_sorts
        .into_iter()
        .enumerate()
        .map(|(index, sort)| {
            GrammarProductionItem::non_terminal(
                testing::origin("hook-point"),
                ProductionFieldId::new(format!("argument{index}")).unwrap(),
                sort,
            )
        })
        .collect::<Vec<_>>();
    let hook_attributes = vec![ProductionAttribute::Hook {
        origin: testing::origin("hook"),
        operation: hook,
    }];
    let hook_result = if matches!(
        hook,
        HookOperation::KryptoBn128Add | HookOperation::KryptoBn128Mul
    ) {
        point_sort
    } else {
        &result
    };
    let productions = constructor_items
        .iter()
        .zip(&constructor_attributes)
        .map(|(items, attributes)| ProductionView {
            result_sort: point_sort,
            items,
            attributes,
        })
        .chain(std::iter::once(ProductionView {
            result_sort: hook_result,
            items: &hook_items,
            attributes: &hook_attributes,
        }));
    validate_hook_constructor_requirements::<L>(sorts, productions)
}

#[test]
fn bn128_point_constructors_are_checked_in_both_levels() {
    let semantic_id = testing::item("points", "G1Point", ItemKind::Sort);
    let semantic_sort = SemanticSortRef::declared(semantic_id.clone());
    let definition_id = SymbolId::new("point").unwrap();
    let definition_sort = DefinitionSortRef::declared(definition_id.clone());
    for hook in [
        HookOperation::KryptoBn128Valid,
        HookOperation::KryptoBn128Add,
        HookOperation::KryptoBn128Mul,
    ] {
        assert_eq!(
            bn128_point_check::<SemanticLevel>(
                &BTreeMap::from([(&semantic_id, "G1Point")]),
                &semantic_sort,
                &[(2, None)],
                hook,
            ),
            Ok(())
        );
        assert_eq!(
            bn128_point_check::<DefinitionLevel>(
                &BTreeMap::from([(&definition_id, "G1Point")]),
                &definition_sort,
                &[(2, None)],
                hook,
            ),
            Ok(())
        );
        for (name, constructors, count) in [
            ("OtherPoint", vec![(2, None)], 1),
            ("G1Point", vec![], 0),
            ("G1Point", vec![(2, None), (2, None)], 2),
            ("G1Point", vec![(3, None)], 0),
        ] {
            assert_eq!(
                bn128_point_check::<SemanticLevel>(
                    &BTreeMap::from([(&semantic_id, name)]),
                    &semantic_sort,
                    &constructors,
                    hook,
                ),
                Err(SemanticValidationError::InvalidHookConstructorRequirement {
                    hook: hook.to_string(),
                    sort: name.to_owned(),
                    requirement: Box::new(g1_point()),
                    matching_constructors: count,
                })
            );
        }
    }
    for attribute in [
        ProductionAttribute::Function {
            origin: testing::origin("function"),
        },
        ProductionAttribute::Alias {
            origin: testing::origin("alias"),
            recursive: false,
        },
        ProductionAttribute::Bracket {
            origin: testing::origin("bracket"),
        },
        ProductionAttribute::Token {
            origin: testing::origin("token"),
            lexical_precedence: None,
        },
    ] {
        assert_eq!(
            bn128_point_check::<SemanticLevel>(
                &BTreeMap::from([(&semantic_id, "G1Point")]),
                &semantic_sort,
                &[(2, Some(attribute))],
                HookOperation::KryptoBn128Valid,
            ),
            Err(SemanticValidationError::InvalidHookConstructorRequirement {
                hook: HookOperation::KryptoBn128Valid.to_string(),
                sort: "G1Point".to_owned(),
                requirement: Box::new(g1_point()),
                matching_constructors: 0,
            })
        );
    }
}

#[test]
fn bn128_g2_and_pairing_require_the_four_integer_constructor() {
    let id = testing::item("points", "G2Point", ItemKind::Sort);
    let sort = SemanticSortRef::declared(id.clone());
    assert_eq!(
        bn128_point_check::<SemanticLevel>(
            &BTreeMap::from([(&id, "G2Point")]),
            &sort,
            &[(4, None)],
            HookOperation::KryptoBn128G2Valid,
        ),
        Ok(())
    );
    assert_eq!(
        bn128_point_check::<SemanticLevel>(
            &BTreeMap::from([(&id, "G2Point")]),
            &sort,
            &[(2, None)],
            HookOperation::KryptoBn128G2Valid,
        ),
        Err(SemanticValidationError::InvalidHookConstructorRequirement {
            hook: HookOperation::KryptoBn128G2Valid.to_string(),
            sort: "G2Point".to_owned(),
            requirement: Box::new(g2_point()),
            matching_constructors: 0,
        })
    );
    let g1_id = testing::item("points", "G1Point", ItemKind::Sort);
    let g1_sort = SemanticSortRef::declared(g1_id.clone());
    assert_eq!(
        bn128_point_check::<SemanticLevel>(
            &BTreeMap::from([(&g1_id, "G1Point"), (&id, "G2Point")]),
            &g1_sort,
            &[(2, None)],
            HookOperation::KryptoBn128Ate,
        ),
        Err(SemanticValidationError::InvalidHookConstructorRequirement {
            hook: HookOperation::KryptoBn128Ate.to_string(),
            sort: "G2Point".to_owned(),
            requirement: Box::new(g2_point()),
            matching_constructors: 0,
        })
    );
}

#[test]
fn bn128_semantic_sort_names_follow_definition_lowering() {
    let point_id = testing::item("points", "Coordinate", ItemKind::Sort);
    let point_sort = SemanticSortRef::declared(point_id.clone());
    let point = crate::SemanticProduction::new(
        testing::origin("point-production"),
        testing::item("points", "Point", ItemKind::Constructor),
        point_sort.clone(),
        (0..2)
            .map(|index| {
                GrammarProductionItem::non_terminal(
                    testing::origin(&format!("point-field-{index}")),
                    ProductionFieldId::new(format!("field{index}")).unwrap(),
                    SemanticSortRef::int(),
                )
            })
            .collect(),
        vec![],
    )
    .unwrap();
    let hook = crate::SemanticProduction::new(
        testing::origin("hook-production"),
        testing::item("points", "PointValid", ItemKind::Constructor),
        SemanticSortRef::bool(),
        vec![GrammarProductionItem::non_terminal(
            testing::origin("hook-argument"),
            ProductionFieldId::new("point").unwrap(),
            point_sort,
        )],
        vec![
            ProductionAttribute::Function {
                origin: testing::origin("function"),
            },
            ProductionAttribute::Total {
                origin: testing::origin("total"),
            },
            ProductionAttribute::Hook {
                origin: testing::origin("hook"),
                operation: HookOperation::KryptoBn128Valid,
            },
        ],
    )
    .unwrap();
    let cell_id = SemanticId::new("cell").unwrap();
    let configuration = FixedConfiguration::new(
        testing::origin("configuration"),
        SemanticId::new("configuration").unwrap(),
        krs_ir::ConfigurationRoot::GeneratedTop,
        vec![
            FixedCell::leaf(
                testing::origin("cell"),
                cell_id.clone(),
                "main",
                vec![],
                SemanticSortRef::int(),
            )
            .unwrap(),
        ],
        testing::origin("initializer"),
        SemanticId::new("initializer").unwrap(),
        vec![],
        vec![FixedInitializerCell::term(
            testing::origin("initialized-cell"),
            cell_id,
            SemanticTerm::token(testing::origin("zero"), SemanticSortRef::int(), "0").unwrap(),
        )],
    )
    .unwrap();
    let theory = |symbol| {
        crate::SemanticTheory::new(vec![crate::SemanticModule::new(
            testing::origin("module"),
            krs_ir::ModuleId::new("POINTS").unwrap(),
            vec![],
            vec![crate::SemanticSort::with_api(
                testing::origin("sort"),
                point_id.clone(),
                krs_ir::RustVisibility::Inherited,
                Some(krs_ir::ExplicitSymbol::new(symbol).unwrap()),
            )],
            vec![],
            vec![point.clone(), hook.clone()],
            vec![],
            vec![],
            Some(configuration.clone()),
            vec![],
        )])
    };
    assert!(theory("public::G1Point").is_ok());
    assert_eq!(
        theory("public::OtherPoint"),
        Err(SemanticValidationError::InvalidHookConstructorRequirement {
            hook: HookOperation::KryptoBn128Valid.to_string(),
            sort: "OtherPoint".to_owned(),
            requirement: Box::new(g1_point()),
            matching_constructors: 1,
        })
    );
}

#[test]
fn bn128_pairing_accepts_both_named_point_constructors() {
    let g1_id = testing::item("points", "G1Point", ItemKind::Sort);
    let g2_id = testing::item("points", "G2Point", ItemKind::Sort);
    let g1 = SemanticSortRef::declared(g1_id.clone());
    let g2 = SemanticSortRef::declared(g2_id.clone());
    let result = SemanticSortRef::bool();
    let items = |arity| {
        (0..arity)
            .map(|index| {
                GrammarProductionItem::non_terminal(
                    testing::origin("coordinate"),
                    ProductionFieldId::new(format!("coordinate{index}")).unwrap(),
                    SemanticSortRef::int(),
                )
            })
            .collect::<Vec<_>>()
    };
    let g1_items = items(2);
    let g2_items = items(4);
    let hook_items = (0..2)
        .map(|index| {
            GrammarProductionItem::non_terminal(
                testing::origin("hook-list"),
                ProductionFieldId::new(format!("points{index}")).unwrap(),
                SemanticSortRef::list(),
            )
        })
        .collect::<Vec<_>>();
    let attributes = vec![ProductionAttribute::Hook {
        origin: testing::origin("hook"),
        operation: HookOperation::KryptoBn128Ate,
    }];
    assert_eq!(
        validate_hook_constructor_requirements::<SemanticLevel>(
            &BTreeMap::from([(&g1_id, "G1Point"), (&g2_id, "G2Point")]),
            vec![
                ProductionView {
                    result_sort: &g1,
                    items: &g1_items,
                    attributes: &[]
                },
                ProductionView {
                    result_sort: &g2,
                    items: &g2_items,
                    attributes: &[]
                },
                ProductionView {
                    result_sort: &result,
                    items: &hook_items,
                    attributes: &attributes
                },
            ]
            .into_iter(),
        ),
        Ok(())
    );
}

#[test]
fn every_catalog_requirement_is_a_bn128_point() {
    // The diagnostic names a requirement by its shape; the catalog's are the two BN128 points,
    // whose diagnostics read `G1Point(Int, Int)` and `G2Point(Int, Int, Int, Int)`.
    for hook in HookOperation::ALL {
        for requirement in hook.spec().entry.signature().requirements {
            assert!(
                requirement == g1_point() || requirement == g2_point(),
                "{hook}: {requirement}"
            );
        }
    }
    assert_eq!(g1_point().to_string(), "G1Point(Int, Int)");
    assert_eq!(g2_point().to_string(), "G2Point(Int, Int, Int, Int)");
}

#[test]
fn every_argument_that_is_a_constructor_term_is_checked() {
    // `bn128add` takes and gives G1 points: an argument of another declared sort is refused even
    // where the result sort is G1Point.
    let g1_id = testing::item("points", "G1Point", ItemKind::Sort);
    let other_id = testing::item("points", "OtherPoint", ItemKind::Sort);
    let g1 = SemanticSortRef::declared(g1_id.clone());
    let other = SemanticSortRef::declared(other_id.clone());
    let coordinates = (0..2)
        .map(|index| {
            GrammarProductionItem::non_terminal(
                testing::origin("coordinate"),
                ProductionFieldId::new(format!("coordinate{index}")).unwrap(),
                SemanticSortRef::int(),
            )
        })
        .collect::<Vec<_>>();
    let hook_items = [g1.clone(), other.clone()]
        .into_iter()
        .enumerate()
        .map(|(index, sort)| {
            GrammarProductionItem::non_terminal(
                testing::origin("hook-argument"),
                ProductionFieldId::new(format!("argument{index}")).unwrap(),
                sort,
            )
        })
        .collect::<Vec<_>>();
    let attributes = vec![ProductionAttribute::Hook {
        origin: testing::origin("hook"),
        operation: HookOperation::KryptoBn128Add,
    }];
    let error = validate_hook_constructor_requirements::<SemanticLevel>(
        &BTreeMap::from([(&g1_id, "G1Point"), (&other_id, "OtherPoint")]),
        vec![
            ProductionView {
                result_sort: &g1,
                items: &coordinates,
                attributes: &[],
            },
            ProductionView {
                result_sort: &other,
                items: &coordinates,
                attributes: &[],
            },
            ProductionView {
                result_sort: &g1,
                items: &hook_items,
                attributes: &attributes,
            },
        ]
        .into_iter(),
    )
    .unwrap_err();
    assert_eq!(
        error,
        SemanticValidationError::InvalidHookConstructorRequirement {
            hook: HookOperation::KryptoBn128Add.to_string(),
            sort: "OtherPoint".to_owned(),
            requirement: Box::new(g1_point()),
            matching_constructors: 1,
        }
    );
    assert_eq!(
        error.to_string(),
        "hook KRYPTO.bn128add requires a unique G1Point(Int, Int) constructor; sort OtherPoint has 1 matching constructors"
    );
}

// --- Project hooks (`hook = my_hooks::f`): the requirements are the function's own, carried in
// the `ProjectHook` attribute, and the generic check applies to them as to a catalog entry's.

/// A requirement no catalog entry states: `Pair(Int, Bytes)`.
fn pair_requirement() -> krs_ir::HookConstructorRequirement {
    krs_ir::HookConstructorRequirement {
        sort: "Pair".to_owned(),
        fields: vec![krs_ir::HookSort::Int, krs_ir::HookSort::Bytes],
    }
}

/// `LANGHOOKS.first`, a function of a package's hooks crate taking a `Pair` constructor term and
/// giving an `Int`, defined on every argument.
fn first_of_pair<S, D>() -> ProductionAttribute<S, D> {
    ProductionAttribute::ProjectHook {
        origin: testing::origin("project-hook"),
        package: krs_ir::HookPackageName {
            cargo_name: "language-hooks".to_owned(),
            cargo_version: "0.1.0".to_owned(),
        },
        rust_path: "language_hooks::first".to_owned(),
        namespace: "LANGHOOKS".to_owned(),
        name: "first".to_owned(),
        signature: krs_ir::HookFunctionSignature {
            requirements: vec![pair_requirement()],
            parameters: vec![krs_ir::HookKind::Constructor(0)],
            result: krs_ir::HookKind::Sort(krs_ir::HookSort::Int),
            definedness: krs_ir::HookDefinedness::OnEveryArgument,
            chosen_classes: vec![],
        },
    }
}

/// A theory declaring the sort `points::Pair` under the explicit `symbol`, one constructor of it
/// with `fields`, and `First(p: Pair) -> Int [function, total, hook = language_hooks::first]`.
fn project_pair_theory(
    symbol: &str,
    fields: &[SemanticSortRef],
) -> Result<crate::SemanticTheory, SemanticValidationError> {
    let pair_id = testing::item("points", "Pair", ItemKind::Sort);
    let pair_sort = SemanticSortRef::declared(pair_id.clone());
    let pair = crate::SemanticProduction::new(
        testing::origin("pair-production"),
        testing::item("points", "MakePair", ItemKind::Constructor),
        pair_sort.clone(),
        fields
            .iter()
            .enumerate()
            .map(|(index, sort)| {
                GrammarProductionItem::non_terminal(
                    testing::origin(&format!("pair-field-{index}")),
                    ProductionFieldId::new(format!("field{index}")).unwrap(),
                    sort.clone(),
                )
            })
            .collect(),
        vec![],
    )?;
    let first = crate::SemanticProduction::new(
        testing::origin("first-production"),
        testing::item("points", "First", ItemKind::Constructor),
        SemanticSortRef::int(),
        vec![GrammarProductionItem::non_terminal(
            testing::origin("first-argument"),
            ProductionFieldId::new("pair").unwrap(),
            pair_sort,
        )],
        vec![
            ProductionAttribute::Function {
                origin: testing::origin("function"),
            },
            ProductionAttribute::Total {
                origin: testing::origin("total"),
            },
            first_of_pair(),
        ],
    )?;
    let cell_id = SemanticId::new("cell").unwrap();
    let configuration = FixedConfiguration::new(
        testing::origin("configuration"),
        SemanticId::new("configuration").unwrap(),
        krs_ir::ConfigurationRoot::GeneratedTop,
        vec![
            FixedCell::leaf(
                testing::origin("cell"),
                cell_id.clone(),
                "main",
                vec![],
                SemanticSortRef::int(),
            )
            .unwrap(),
        ],
        testing::origin("initializer"),
        SemanticId::new("initializer").unwrap(),
        vec![],
        vec![FixedInitializerCell::term(
            testing::origin("initialized-cell"),
            cell_id,
            SemanticTerm::token(testing::origin("zero"), SemanticSortRef::int(), "0").unwrap(),
        )],
    )
    .unwrap();
    crate::SemanticTheory::new(vec![crate::SemanticModule::new(
        testing::origin("module"),
        krs_ir::ModuleId::new("POINTS").unwrap(),
        vec![],
        vec![crate::SemanticSort::with_api(
            testing::origin("sort"),
            pair_id,
            krs_ir::RustVisibility::Inherited,
            Some(krs_ir::ExplicitSymbol::new(symbol).unwrap()),
        )],
        vec![],
        vec![pair, first],
        vec![],
        vec![],
        Some(configuration),
        vec![],
    )])
}

#[test]
fn a_project_hook_whose_constructor_requirement_is_met_is_accepted() {
    // The production's signature check takes the `Pair` argument as a declared sort, and the
    // generic check finds the one constructor of `Pair` with the fields `Int, Bytes`.
    assert!(
        project_pair_theory(
            "public::Pair",
            &[
                SemanticSortRef::int(),
                SemanticSortRef::Builtin(BuiltinSort::Bytes)
            ]
        )
        .is_ok()
    );
}

#[test]
fn a_project_hook_whose_constructor_requirement_is_not_met_is_refused_with_the_generic_diagnostic()
{
    // No constructor of `Pair` has the requirement's fields.
    let error = project_pair_theory(
        "public::Pair",
        &[SemanticSortRef::int(), SemanticSortRef::int()],
    )
    .unwrap_err();
    assert_eq!(
        error,
        SemanticValidationError::InvalidHookConstructorRequirement {
            hook: "LANGHOOKS.first".to_owned(),
            sort: "Pair".to_owned(),
            requirement: Box::new(pair_requirement()),
            matching_constructors: 0,
        }
    );
    assert_eq!(
        error.to_string(),
        "hook LANGHOOKS.first requires a unique Pair(Int, Bytes) constructor; sort Pair has 0 matching constructors"
    );
    // The production's sort has a constructor of the fields, but its name is not the
    // requirement's: the host resolves the requirement by its sort name.
    assert_eq!(
        project_pair_theory(
            "public::Other",
            &[
                SemanticSortRef::int(),
                SemanticSortRef::Builtin(BuiltinSort::Bytes)
            ]
        )
        .unwrap_err(),
        SemanticValidationError::InvalidHookConstructorRequirement {
            hook: "LANGHOOKS.first".to_owned(),
            sort: "Other".to_owned(),
            requirement: Box::new(pair_requirement()),
            matching_constructors: 1,
        }
    );
}

#[test]
fn the_generic_check_reads_a_project_hook_s_requirements_from_its_attribute() {
    let pair_id = testing::item("points", "Pair", ItemKind::Sort);
    let pair = SemanticSortRef::declared(pair_id.clone());
    let int = SemanticSortRef::int();
    let constructor = |sorts: &[SemanticSortRef]| {
        sorts
            .iter()
            .enumerate()
            .map(|(index, sort)| {
                GrammarProductionItem::non_terminal(
                    testing::origin("pair-field"),
                    ProductionFieldId::new(format!("field{index}")).unwrap(),
                    sort.clone(),
                )
            })
            .collect::<Vec<_>>()
    };
    let hook_items = constructor(std::slice::from_ref(&pair));
    let attributes = vec![first_of_pair()];
    let check = |fields: &[SemanticSortRef], copies: usize| {
        let items = constructor(fields);
        validate_hook_constructor_requirements::<SemanticLevel>(
            &BTreeMap::from([(&pair_id, "Pair")]),
            (0..copies)
                .map(|_| ProductionView {
                    result_sort: &pair,
                    items: &items,
                    attributes: &[],
                })
                .chain(std::iter::once(ProductionView {
                    result_sort: &int,
                    items: &hook_items,
                    attributes: &attributes,
                }))
                .collect::<Vec<_>>()
                .into_iter(),
        )
    };
    let fields = [
        SemanticSortRef::int(),
        SemanticSortRef::Builtin(BuiltinSort::Bytes),
    ];
    assert_eq!(check(&fields, 1), Ok(()));
    for (fields, copies, matching_constructors) in [(&fields[..], 2, 2), (&fields[..1], 1, 0)] {
        assert_eq!(
            check(fields, copies),
            Err(SemanticValidationError::InvalidHookConstructorRequirement {
                hook: "LANGHOOKS.first".to_owned(),
                sort: "Pair".to_owned(),
                requirement: Box::new(pair_requirement()),
                matching_constructors,
            })
        );
    }
}

#[test]
fn requirement_sort_sources_follow_the_kinds() {
    use krs_ir::{HookConstructorRequirement, HookFunctionSignature, HookKind, HookSort};
    let signature = HookFunctionSignature {
        requirements: vec![
            HookConstructorRequirement {
                sort: "Pair".to_owned(),
                fields: vec![HookSort::Int, HookSort::Bool],
            };
            3
        ],
        parameters: vec![
            HookKind::Sort(HookSort::Int),
            HookKind::Constructor(0),
            HookKind::List(Box::new(HookKind::List(Box::new(HookKind::Constructor(1))))),
            HookKind::Constructor(0),
        ],
        result: HookKind::Constructor(1),
        definedness: krs_ir::HookDefinedness::OnEveryArgument,
        chosen_classes: vec![],
    };
    assert_eq!(
        requirement_sort_sources(&signature, 0),
        [
            RequirementSortSource::Argument(1),
            RequirementSortSource::Argument(3)
        ]
    );
    assert_eq!(
        requirement_sort_sources(&signature, 1),
        [RequirementSortSource::Result, RequirementSortSource::Named]
    );
    assert_eq!(
        requirement_sort_sources(&signature, 2),
        [RequirementSortSource::Named]
    );
}

fn check_context_alias<L: Validation>(
    alias: &crate::IrContextAlias<L>,
    configuration: Option<&Configuration<L>>,
    declarations: &Declarations<L>,
    signatures: &Signatures<L>,
    sort_parents: &SortParents<L>,
    cell_ids: &BTreeSet<L::Cell>,
    nodes: &mut BTreeSet<SourceMapKey>,
) -> Result<(), L::Error> {
    validate_context_alias::<L>(
        alias,
        declarations,
        signatures,
        sort_parents,
        cell_ids,
        nodes,
    )?;
    if !L::CHECK_CELL_REFERENCES_DURING_TERM_VALIDATION {
        for cell in alias.body().cells() {
            validate_term_cell_references::<L>(cell.pattern(), declarations, cell_ids)?;
        }
    }
    validate_context_alias_frames::<L>(alias, configuration, declarations)
}

fn alias<L: Validation>(
    cell: L::Cell,
    pattern: IrTerm<L>,
    frame: CellContentFrame,
    variables: Vec<IrVariable<L>>,
) -> crate::IrContextAlias<L> {
    crate::IrContextAlias::new(
        testing::origin("alias"),
        testing::item("contexts", "eval", ItemKind::ContextAlias),
        testing::origin("name"),
        "eval".into(),
        testing::origin("here"),
        SemanticId::new("HERE").unwrap(),
        variables,
        krs_ir::FixedConfigurationPattern::new(
            testing::origin("pattern"),
            SemanticId::new("configuration").unwrap(),
            vec![krs_ir::FixedCellPattern::new(
                testing::origin("cell"),
                cell,
                pattern,
                frame,
            )],
            Vec::new(),
        )
        .unwrap(),
    )
}

fn alias_configuration<L: Validation>(cell: L::Cell, sort: L::Sort) -> Configuration<L> {
    FixedConfiguration::new(
        testing::origin("configuration"),
        SemanticId::new("configuration").unwrap(),
        krs_ir::ConfigurationRoot::GeneratedTop,
        vec![
            FixedCell::leaf(
                testing::origin("declared-cell"),
                cell.clone(),
                "k",
                vec![],
                sort.clone(),
            )
            .unwrap(),
        ],
        testing::origin("initializer"),
        SemanticId::new("initializer").unwrap(),
        vec![],
        vec![FixedInitializerCell::term(
            testing::origin("initialized-cell"),
            cell,
            IrTerm::<L>::token(testing::origin("zero"), sort, "0").unwrap(),
        )],
    )
    .unwrap()
}

#[expect(
    clippy::too_many_lines,
    reason = "The same acceptance and rejection cases run against both identity representations."
)]
fn context_alias_checks<L: Validation>(cell: &L::Cell, declarations: &Declarations<L>)
where
    L::Error: Eq + std::fmt::Debug,
{
    let here = SemanticId::new("HERE").unwrap();
    let tail = SemanticId::new("tail").unwrap();
    let cell_ids = BTreeSet::from([cell.clone()]);
    let check = |alias: &crate::IrContextAlias<L>| {
        let configuration = alias_configuration::<L>(
            cell.clone(),
            alias.body().cells()[0].pattern().sort().clone(),
        );
        check_context_alias::<L>(
            alias,
            Some(&configuration),
            declarations,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &cell_ids,
            &mut BTreeSet::new(),
        )
    };
    let variable = || {
        IrTerm::<L>::variable(
            testing::origin("use"),
            L::builtin_sort(BuiltinSort::Int),
            here.clone(),
        )
    };
    let variables = || {
        vec![IrVariable::<L>::new(
            here.clone(),
            L::builtin_sort(BuiltinSort::Int),
        )]
    };
    let sequence = || IrTerm::<L> {
        origin: testing::origin("sequence"),
        sort: L::builtin_sort(BuiltinSort::KSequence),
        kind: IrTermKind::KSequence {
            item_sort: L::builtin_sort(BuiltinSort::Int),
            items: vec![variable()],
        },
    };
    let frame = |binding| CellContentFrame::KSequenceTail {
        origin: testing::origin("frame"),
        binding,
    };
    let scalar_configuration =
        alias_configuration::<L>(cell.clone(), L::builtin_sort(BuiltinSort::KSequence));
    let scalar_alias = alias::<L>(
        cell.clone(),
        variable(),
        frame(Some(tail.clone())),
        vec![
            IrVariable::<L>::new(here.clone(), L::builtin_sort(BuiltinSort::Int)),
            IrVariable::<L>::new(tail.clone(), L::builtin_sort(BuiltinSort::KSequence)),
        ],
    );
    assert_eq!(
        check_context_alias::<L>(
            &scalar_alias,
            Some(&scalar_configuration),
            declarations,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &cell_ids,
            &mut BTreeSet::new(),
        ),
        Ok(())
    );
    assert_eq!(
        check(&alias::<L>(
            cell.clone(),
            variable(),
            CellContentFrame::Exact,
            variables()
        )),
        Ok(())
    );
    assert_eq!(
        check(&alias::<L>(
            cell.clone(),
            sequence(),
            frame(None),
            variables()
        )),
        Ok(())
    );
    let mut bound = variables();
    bound.push(IrVariable::<L>::new(
        tail.clone(),
        L::builtin_sort(BuiltinSort::KSequence),
    ));
    assert_eq!(
        check(&alias::<L>(
            cell.clone(),
            sequence(),
            frame(Some(tail.clone())),
            bound
        )),
        Ok(())
    );

    assert_eq!(
        check(&alias::<L>(
            cell.clone(),
            variable(),
            frame(None),
            variables()
        )),
        Err(L::error(ValidationError::ContextAliasFrameSortMismatch))
    );
    assert_eq!(
        check(&alias::<L>(
            cell.clone(),
            sequence(),
            frame(Some(tail.clone())),
            variables()
        )),
        Err(L::error(ValidationError::ContextAliasFrameBindingMismatch(
            tail.clone()
        )))
    );
    let mut wrong = variables();
    wrong.push(IrVariable::<L>::new(
        tail.clone(),
        L::builtin_sort(BuiltinSort::Int),
    ));
    assert_eq!(
        check(&alias::<L>(
            cell.clone(),
            sequence(),
            frame(Some(tail.clone())),
            wrong
        )),
        Err(L::error(ValidationError::ContextAliasFrameBindingMismatch(
            tail.clone()
        )))
    );
    let mut unused = variables();
    unused.push(IrVariable::<L>::new(
        tail,
        L::builtin_sort(BuiltinSort::Int),
    ));
    assert_eq!(
        check(&alias::<L>(
            cell.clone(),
            variable(),
            CellContentFrame::Exact,
            unused
        )),
        Err(L::error(ValidationError::ContextAliasVariableClosure))
    );

    let dangling = SemanticId::new("dangling").unwrap();
    assert_eq!(
        check(&alias::<L>(
            cell.clone(),
            IrTerm::variable(
                testing::origin("use"),
                L::builtin_sort(BuiltinSort::Int),
                dangling.clone()
            ),
            CellContentFrame::Exact,
            variables()
        )),
        Err(L::error(ValidationError::DanglingVariable(dangling)))
    );
    assert_eq!(
        check(&alias::<L>(
            cell.clone(),
            IrTerm::variable(
                testing::origin("use"),
                L::builtin_sort(BuiltinSort::Map),
                here.clone()
            ),
            CellContentFrame::Exact,
            variables()
        )),
        Err(L::error(ValidationError::VariableSortMismatch(
            here.clone()
        )))
    );

    let map_variable = || {
        IrTerm::<L>::variable(
            testing::origin("map-use"),
            L::builtin_sort(BuiltinSort::Map),
            here.clone(),
        )
    };
    let map_variables = || {
        vec![
            IrVariable::<L>::new(here.clone(), L::builtin_sort(BuiltinSort::Map)),
            IrVariable::<L>::new(
                SemanticId::new("rest").unwrap(),
                L::builtin_sort(BuiltinSort::Map),
            ),
        ]
    };
    assert_eq!(
        check(&alias::<L>(
            cell.clone(),
            map_variable(),
            CellContentFrame::MapRemainder {
                origin: testing::origin("frame"),
                binding: Some(SemanticId::new("rest").unwrap())
            },
            map_variables()
        )),
        Ok(())
    );
    assert_eq!(
        check(&alias::<L>(
            cell.clone(),
            variable(),
            CellContentFrame::MapRemainder {
                origin: testing::origin("frame"),
                binding: None
            },
            variables()
        )),
        Err(L::error(ValidationError::ContextAliasFrameSortMismatch))
    );
    // A pattern has no post-state a remainder could move into.
    assert_eq!(
        check(&alias::<L>(
            cell.clone(),
            map_variable(),
            CellContentFrame::MovedMapRemainder {
                origin: testing::origin("frame"),
                binding: SemanticId::new("rest").unwrap()
            },
            map_variables()
        )),
        Err(L::error(ValidationError::InvalidCellFraming))
    );
}

#[test]
fn context_alias_body_and_frame_checks_are_shared() {
    context_alias_checks::<SemanticLevel>(&SemanticId::new("k").unwrap(), &BTreeMap::new());
    let cell = SymbolId::new("k").unwrap();
    context_alias_checks::<DefinitionLevel>(
        &cell,
        &BTreeMap::from([(cell.clone(), SymbolKind::Cell)]),
    );
}

#[test]
fn bn128_point_coordinates_must_all_have_builtin_integer_sort() {
    let id = testing::item("points", "G1Point", ItemKind::Sort);
    let point = SemanticSortRef::declared(id.clone());
    let result = SemanticSortRef::bool();
    let attributes = vec![ProductionAttribute::Hook {
        origin: testing::origin("hook"),
        operation: HookOperation::KryptoBn128Valid,
    }];
    let hook_items = vec![GrammarProductionItem::non_terminal(
        testing::origin("hook-argument"),
        ProductionFieldId::new("point").unwrap(),
        point.clone(),
    )];
    let coordinate_items = [SemanticSortRef::int(), SemanticSortRef::bool()]
        .into_iter()
        .enumerate()
        .map(|(index, sort)| {
            GrammarProductionItem::non_terminal(
                testing::origin("coordinate"),
                ProductionFieldId::new(format!("coordinate{index}")).unwrap(),
                sort,
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        validate_hook_constructor_requirements::<SemanticLevel>(
            &BTreeMap::from([(&id, "G1Point")]),
            vec![
                ProductionView {
                    result_sort: &point,
                    items: &coordinate_items,
                    attributes: &[]
                },
                ProductionView {
                    result_sort: &result,
                    items: &hook_items,
                    attributes: &attributes
                },
            ]
            .into_iter(),
        ),
        Err(SemanticValidationError::InvalidHookConstructorRequirement {
            hook: HookOperation::KryptoBn128Valid.to_string(),
            sort: "G1Point".to_owned(),
            requirement: Box::new(g1_point()),
            matching_constructors: 0,
        })
    );
}

#[test]
fn semantic_theory_checks_alias_bodies_against_registered_cells() {
    let cell = SemanticId::new("k").unwrap();
    let configuration = FixedConfiguration::new(
        testing::origin("configuration"),
        SemanticId::new("configuration").unwrap(),
        krs_ir::ConfigurationRoot::GeneratedTop,
        vec![
            FixedCell::leaf(
                testing::origin("declared-cell"),
                cell.clone(),
                "k",
                vec![],
                SemanticSortRef::int(),
            )
            .unwrap(),
        ],
        testing::origin("initializer"),
        SemanticId::new("initializer").unwrap(),
        vec![],
        vec![FixedInitializerCell::term(
            testing::origin("initialized-cell"),
            cell.clone(),
            SemanticTerm::token(testing::origin("zero"), SemanticSortRef::int(), "0").unwrap(),
        )],
    )
    .unwrap();
    let here = SemanticId::new("HERE").unwrap();
    let valid = alias::<SemanticLevel>(
        cell,
        SemanticTerm::variable(testing::origin("use"), SemanticSortRef::int(), here.clone()),
        CellContentFrame::Exact,
        vec![crate::SemanticVariable::new(here, SemanticSortRef::int())],
    );
    let theory = |alias| {
        crate::SemanticTheory::new(vec![crate::SemanticModule::new_with_context_aliases(
            testing::origin("module"),
            krs_ir::ModuleId::new("CONTEXTS").unwrap(),
            vec![],
            vec![],
            vec![],
            vec![],
            vec![],
            vec![],
            Some(configuration.clone()),
            vec![alias],
            vec![],
        )])
    };
    assert!(theory(valid.clone()).is_ok());
    // Configuration identities share the semantic namespace but are not fixed-cell declarations.
    let not_a_cell = SemanticId::new("configuration").unwrap();
    let mut dangling_cell = valid.clone();
    dangling_cell.body = krs_ir::FixedConfigurationPattern::new(
        testing::origin("pattern"),
        not_a_cell.clone(),
        vec![krs_ir::FixedCellPattern::new(
            testing::origin("cell"),
            not_a_cell.clone(),
            valid.body.cells()[0].pattern().clone(),
            CellContentFrame::Exact,
        )],
        vec![],
    )
    .unwrap();
    assert_eq!(
        theory(dangling_cell),
        Err(SemanticValidationError::DanglingCell(not_a_cell))
    );
    let mut dangling_variable = valid;
    let variable = SemanticId::new("missing").unwrap();
    dangling_variable.body = krs_ir::FixedConfigurationPattern::new(
        testing::origin("pattern"),
        SemanticId::new("configuration").unwrap(),
        vec![krs_ir::FixedCellPattern::new(
            testing::origin("cell"),
            SemanticId::new("k").unwrap(),
            SemanticTerm::variable(
                testing::origin("use"),
                SemanticSortRef::int(),
                variable.clone(),
            ),
            CellContentFrame::Exact,
        )],
        vec![],
    )
    .unwrap();
    assert_eq!(
        theory(dangling_variable),
        Err(SemanticValidationError::DanglingVariable(variable))
    );
}

#[test]
fn semantic_sentence_errors_precede_new_cell_reference_checks() {
    let cell = SemanticId::new("k").unwrap();
    let missing = SemanticId::new("missing").unwrap();
    let configuration = alias_configuration::<SemanticLevel>(cell, SemanticSortRef::int());
    let theory = |variables| {
        let body = SemanticTerm::rewrite(
            testing::origin("rewrite"),
            SemanticSortRef::int(),
            SemanticTerm::cell(
                testing::origin("cell-use"),
                SemanticSortRef::int(),
                missing.clone(),
                vec![
                    SemanticTerm::token(testing::origin("child"), SemanticSortRef::int(), "0")
                        .unwrap(),
                ],
            ),
            SemanticTerm::token(testing::origin("result"), SemanticSortRef::int(), "0").unwrap(),
        )
        .unwrap();
        let rule = crate::SemanticRule::new(
            testing::origin("rule"),
            testing::item("rules", "step", ItemKind::Rule),
            SentenceKind::Transition,
            variables,
            body,
        )
        .unwrap();
        crate::SemanticTheory::new(vec![crate::SemanticModule::new(
            testing::origin("module"),
            krs_ir::ModuleId::new("CELLS").unwrap(),
            vec![],
            vec![],
            vec![],
            vec![],
            vec![],
            vec![],
            Some(configuration.clone()),
            vec![rule],
        )])
    };
    assert_eq!(
        theory(vec![]),
        Err(SemanticValidationError::DanglingCell(missing.clone()))
    );
    assert_eq!(
        theory(vec![crate::SemanticVariable::new(
            SemanticId::new("unused").unwrap(),
            SemanticSortRef::int()
        )]),
        Err(SemanticValidationError::VariableClosure)
    );
}

#[test]
fn cell_element_types_fit_their_collection_and_name_declared_sorts() {
    let cell_id = SemanticId::new("cell").unwrap();
    let int = || krs_ir::CellSortArgument {
        sort: SemanticSortRef::int(),
        arguments: Vec::new(),
    };
    let theory = |arguments: Vec<krs_ir::CellSortArgument<SemanticSortRef>>| {
        let configuration = FixedConfiguration::new(
            testing::origin("configuration"),
            SemanticId::new("configuration").unwrap(),
            krs_ir::ConfigurationRoot::GeneratedTop,
            vec![
                FixedCell::leaf(
                    testing::origin("cell"),
                    cell_id.clone(),
                    "env",
                    vec![],
                    SemanticSortRef::map(),
                )
                .unwrap()
                .with_arguments(arguments),
            ],
            testing::origin("initializer"),
            SemanticId::new("initializer").unwrap(),
            vec![],
            vec![FixedInitializerCell::term(
                testing::origin("initialized-cell"),
                cell_id.clone(),
                SemanticTerm::map(testing::origin("empty"), crate::MapOperands::Empty),
            )],
        )
        .unwrap();
        crate::SemanticTheory::new(vec![crate::SemanticModule::new(
            testing::origin("module"),
            krs_ir::ModuleId::new("CELLS").unwrap(),
            vec![],
            vec![],
            vec![],
            vec![],
            vec![],
            vec![],
            Some(configuration),
            vec![],
        )])
    };
    assert!(theory(Vec::new()).is_ok());
    assert!(theory(vec![int(), int()]).is_ok());
    assert_eq!(
        theory(vec![int()]),
        Err(SemanticValidationError::CellArgumentArity)
    );
    // `Int<Int>`: only a collection takes element types.
    let mut nested = int();
    nested.arguments.push(int());
    assert_eq!(
        theory(vec![int(), nested]),
        Err(SemanticValidationError::CellArgumentArity)
    );
    let undeclared = krs_ir::CellSortArgument {
        sort: SemanticSortRef::declared(testing::item("cells", "Value", ItemKind::Sort)),
        arguments: Vec::new(),
    };
    assert!(theory(vec![int(), undeclared]).is_err());
}

#[test]
fn configuration_variable_element_types_fit_their_collection_and_name_declared_sorts() {
    let cell_id = SemanticId::new("cell").unwrap();
    let int = || krs_ir::CellSortArgument {
        sort: SemanticSortRef::int(),
        arguments: Vec::new(),
    };
    let theory = |arguments: Vec<krs_ir::CellSortArgument<SemanticSortRef>>| {
        let variable = krs_ir::FixedConfigurationVariable::new(
            testing::origin("variable"),
            SemanticId::new("env").unwrap(),
            "ENV",
            SemanticSortRef::map(),
            false,
        )
        .unwrap()
        .with_arguments(arguments);
        let configuration = FixedConfiguration::new(
            testing::origin("configuration"),
            SemanticId::new("configuration").unwrap(),
            krs_ir::ConfigurationRoot::GeneratedTop,
            vec![
                FixedCell::leaf(
                    testing::origin("cell"),
                    cell_id.clone(),
                    "env",
                    vec![],
                    SemanticSortRef::map(),
                )
                .unwrap(),
            ],
            testing::origin("initializer"),
            SemanticId::new("initializer").unwrap(),
            vec![variable],
            vec![FixedInitializerCell::term(
                testing::origin("initialized-cell"),
                cell_id.clone(),
                SemanticTerm::variable(
                    testing::origin("use"),
                    SemanticSortRef::map(),
                    SemanticId::new("env").unwrap(),
                ),
            )],
        )
        .unwrap();
        crate::SemanticTheory::new(vec![crate::SemanticModule::new(
            testing::origin("module"),
            krs_ir::ModuleId::new("CELLS").unwrap(),
            vec![],
            vec![],
            vec![],
            vec![],
            vec![],
            vec![],
            Some(configuration),
            vec![],
        )])
    };
    assert!(theory(Vec::new()).is_ok());
    assert!(theory(vec![int(), int()]).is_ok());
    assert_eq!(
        theory(vec![int()]),
        Err(SemanticValidationError::CellArgumentArity)
    );
    let undeclared = krs_ir::CellSortArgument {
        sort: SemanticSortRef::declared(testing::item("cells", "Value", ItemKind::Sort)),
        arguments: Vec::new(),
    };
    assert!(theory(vec![int(), undeclared]).is_err());
}

#[test]
fn production_element_types_name_a_field_of_it_and_fit_its_sort() {
    let int = || krs_ir::CellSortArgument {
        sort: SemanticSortRef::int(),
        arguments: Vec::new(),
    };
    let cell_id = SemanticId::new("cell").unwrap();
    let configuration = FixedConfiguration::new(
        testing::origin("configuration"),
        SemanticId::new("configuration").unwrap(),
        krs_ir::ConfigurationRoot::GeneratedTop,
        vec![
            FixedCell::leaf(
                testing::origin("cell"),
                cell_id.clone(),
                "main",
                vec![],
                SemanticSortRef::int(),
            )
            .unwrap(),
        ],
        testing::origin("initializer"),
        SemanticId::new("initializer").unwrap(),
        vec![],
        vec![FixedInitializerCell::term(
            testing::origin("initialized-cell"),
            cell_id,
            SemanticTerm::token(testing::origin("zero"), SemanticSortRef::int(), "0").unwrap(),
        )],
    )
    .unwrap();
    let id = testing::item("registers", "Swap", ItemKind::Constructor);
    // `Swap(regs: Map<Int, Int>) -> Map<Int, Int>`, its field's element types stated at `field`.
    let theory = |field: &str,
                  fields: Vec<krs_ir::CellSortArgument<SemanticSortRef>>,
                  result: Vec<krs_ir::CellSortArgument<SemanticSortRef>>| {
        let production = crate::SemanticProduction::new(
            testing::origin("production"),
            id.clone(),
            SemanticSortRef::map(),
            vec![GrammarProductionItem::non_terminal(
                testing::origin("regs"),
                ProductionFieldId::new("regs").unwrap(),
                SemanticSortRef::map(),
            )],
            vec![
                ProductionAttribute::Function {
                    origin: testing::origin("function"),
                },
                ProductionAttribute::Total {
                    origin: testing::origin("total"),
                },
            ],
        )
        .unwrap()
        .with_arguments(
            BTreeMap::from([(ProductionFieldId::new(field).unwrap(), fields)]),
            result,
        );
        crate::SemanticTheory::new(vec![crate::SemanticModule::new(
            testing::origin("module"),
            krs_ir::ModuleId::new("REGISTERS").unwrap(),
            vec![],
            vec![],
            vec![],
            vec![production],
            vec![],
            vec![],
            Some(configuration.clone()),
            vec![],
        )])
    };
    assert!(theory("regs", vec![int(), int()], vec![int(), int()]).is_ok());
    let field = Err(SemanticValidationError::ProductionArgumentField(Box::new(
        id.clone(),
    )));
    assert_eq!(theory("pc", vec![int(), int()], Vec::new()), field);
    assert_eq!(theory("regs", Vec::new(), Vec::new()), field);
    assert_eq!(
        theory("regs", vec![int()], Vec::new()),
        Err(SemanticValidationError::CellArgumentArity)
    );
    assert_eq!(
        theory("regs", vec![int(), int()], vec![int()]),
        Err(SemanticValidationError::CellArgumentArity)
    );
}

/// A configuration with a map cell `env`, an optional map cell `opt`, and a Map collection `obj`
/// (in `objs`) whose instances hold a map cell `slots`.
fn moved_frame_configuration() -> Configuration<SemanticLevel> {
    let id = |name: &str| SemanticId::new(name).unwrap();
    let map_leaf = |name: &str, attributes| {
        FixedCell::leaf(
            testing::origin(&format!("{name}-cell")),
            id(name),
            name,
            attributes,
            SemanticSortRef::map(),
        )
        .unwrap()
    };
    let obj = FixedCell::nested(
        testing::origin("obj-cell"),
        id("obj"),
        "obj",
        vec![
            krs_ir::CellAttribute::multiplicity(
                testing::origin("obj-multiplicity"),
                CellMultiplicity::Star,
            ),
            krs_ir::CellAttribute::collection_type(
                testing::origin("obj-type"),
                CellCollectionType::Map,
            ),
        ],
        vec![map_leaf("slots", vec![])],
    )
    .unwrap();
    FixedConfiguration::new(
        testing::origin("configuration"),
        id("configuration"),
        krs_ir::ConfigurationRoot::GeneratedTop,
        vec![
            map_leaf("env", vec![]),
            map_leaf(
                "opt",
                vec![krs_ir::CellAttribute::multiplicity(
                    testing::origin("opt-multiplicity"),
                    CellMultiplicity::Optional,
                )],
            ),
            FixedCell::nested(
                testing::origin("objs-cell"),
                id("objs"),
                "objs",
                vec![],
                vec![obj],
            )
            .unwrap(),
        ],
        testing::origin("initializer"),
        id("initializer"),
        vec![],
        vec![],
    )
    .unwrap()
}

/// A remainder bound on the left only (`MovedMapRemainder`) has left its cell, so its clause must
/// write the cell's whole new content. Validation refuses it on a clause that rewrites in place
/// (`Local`), on a present optional cell the clause removes or leaves unchanged, on a removed
/// instance's child, and in a function context, which only reads; each beside the same clause
/// replacing the content, which validates.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "Each refusal stands beside its accepted counterpart over one configuration."
)]
fn a_moved_map_remainder_needs_the_cell_s_replaced_content() {
    let id = |name: &str| SemanticId::new(name).unwrap();
    let configuration = moved_frame_configuration();
    let scope = BTreeMap::from([
        (id("m"), SemanticSortRef::map()),
        (id("rest"), SemanticSortRef::map()),
    ]);
    let cell_ids = ["env", "opt", "objs", "obj", "slots"]
        .into_iter()
        .map(id)
        .collect::<BTreeSet<_>>();
    let map =
        |name: &str| SemanticTerm::variable(testing::origin(name), SemanticSortRef::map(), id("m"));
    let moved = || CellContentFrame::MovedMapRemainder {
        origin: testing::origin("frame"),
        binding: id("rest"),
    };
    let check = |clause: ConfigurationClause<SemanticId, SemanticTerm>| {
        let covered = match &clause {
            ConfigurationClause::Fixed(_) => "env",
            ConfigurationClause::Optional(_) => "opt",
            ConfigurationClause::Instances(_) => "slots",
        };
        let omitted = ["env", "opt", "slots"]
            .into_iter()
            .filter(|leaf| *leaf != covered)
            .map(id)
            .collect();
        let rewrite = FixedConfigurationRewrite::new(
            testing::origin("rewrite"),
            id("configuration"),
            vec![clause],
            omitted,
        )
        .unwrap();
        validate_configuration_rewrite::<SemanticLevel>(
            &rewrite,
            &configuration,
            &scope,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &cell_ids,
            &mut BTreeSet::new(),
        )
    };
    let refused = Err(SemanticLevel::error(ValidationError::InvalidCellFraming));
    let fixed = |after| {
        ConfigurationClause::Fixed(FixedCellClause::new(
            testing::origin("env-clause"),
            id("env"),
            map("before"),
            after,
            moved(),
        ))
    };
    assert_eq!(
        check(fixed(CellPost::Replace { term: map("after") })),
        Ok(())
    );
    assert_eq!(check(fixed(CellPost::Local)), refused);
    let optional = |after| {
        ConfigurationClause::Optional(OptionalCellClause::new(
            testing::origin("opt-clause"),
            id("opt"),
            CellClauseKind::Content,
            Presence::Present {
                term: map("before"),
            },
            after,
            moved(),
        ))
    };
    assert_eq!(
        check(optional(Some(Presence::Present { term: map("after") }))),
        Ok(())
    );
    assert_eq!(check(optional(Some(Presence::Absent))), refused);
    assert_eq!(check(optional(None)), refused);
    let instances = |instance| {
        ConfigurationClause::Instances(InstancesClause::new(
            testing::origin("obj-clause"),
            id("obj"),
            InstanceOrdering::Unordered,
            vec![instance],
            Vec::new(),
            true,
        ))
    };
    assert_eq!(
        check(instances(InstanceClause::Kept {
            origin: testing::origin("instance"),
            label: None,
            children: vec![FixedCellClause::new(
                testing::origin("slots-clause"),
                id("slots"),
                map("before"),
                CellPost::Replace { term: map("after") },
                moved(),
            )],
            open: true,
        })),
        Ok(())
    );
    assert_eq!(
        check(instances(InstanceClause::Removed {
            origin: testing::origin("instance"),
            label: None,
            children: vec![krs_ir::InstanceChild::new(
                testing::origin("slots-clause"),
                id("slots"),
                CellClauseKind::Content,
                map("before"),
                moved(),
            )],
            open: true,
        })),
        Err(SemanticLevel::error(ValidationError::InvalidCellFraming))
    );

    // A function context reads its cells: a remainder it binds stays in the cell.
    let int = |name: &str, value: &str| {
        SemanticTerm::token(testing::origin(name), SemanticSortRef::int(), value).unwrap()
    };
    let function_context = |frame| {
        let rewrite = SemanticTerm::rewrite(
            testing::origin("rewrite"),
            SemanticSortRef::int(),
            int("from", "0"),
            int("to", "1"),
        )
        .unwrap();
        crate::SemanticRule::new(
            testing::origin("rule"),
            testing::item("M", "f", ItemKind::Rule),
            SentenceKind::Equation,
            Vec::new(),
            rewrite,
        )
        .unwrap()
        .with_function_context(Some(crate::SemanticFunctionContext::new(
            testing::origin("context"),
            krs_ir::FixedConfigurationPattern::new(
                testing::origin("context-cells"),
                id("configuration"),
                vec![krs_ir::FixedCellPattern::new(
                    testing::origin("context-env"),
                    id("env"),
                    map("pattern"),
                    frame,
                )],
                Vec::new(),
            )
            .unwrap(),
        )))
    };
    let check_context = |rule: &crate::SemanticRule| {
        let view = SemanticLevel::rule_view(rule);
        validate_function_context::<SemanticLevel>(
            &view,
            view.function_context.unwrap(),
            Some(&configuration),
            &scope,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &cell_ids,
            &mut BTreeSet::new(),
        )
    };
    assert_eq!(
        check_context(&function_context(CellContentFrame::MapRemainder {
            origin: testing::origin("frame"),
            binding: Some(id("rest")),
        })),
        Ok(())
    );
    assert_eq!(
        check_context(&function_context(moved())),
        Err(SemanticLevel::error(ValidationError::InvalidCellFraming))
    );
}

#[test]
fn token_to_string_requires_exact_argument_sort() {
    let id_sort = SemanticSortRef::Builtin(BuiltinSort::Id);
    let str_sort = SemanticSortRef::Builtin(BuiltinSort::String);
    let bad_arg = SemanticTerm::token(testing::origin("arg"), str_sort.clone(), "abc").unwrap();
    let bad_term = SemanticTerm::application(
        testing::origin("call"),
        str_sort,
        ApplicationRef::Generated(krs_ir::GeneratedOperation::TokenToString(id_sort)),
        vec![bad_arg],
    );
    let result = validate_term::<SemanticLevel>(
        &bad_term,
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeSet::new(),
        &mut BTreeSet::new(),
    );
    assert_eq!(
        result,
        Err(SemanticValidationError::GeneratedApplicationSignature)
    );
}

#[test]
fn token_hook_and_semantic_token_ops_reject_non_token_and_spec_only_sorts() {
    let sort_id = SymbolId::new("sort.plain").unwrap();
    let sort_ref = DefinitionSortRef::declared(sort_id.clone());
    let str_ref = DefinitionSortRef::Builtin(BuiltinSort::String);
    let hook_attrs = vec![
        ProductionAttribute::Function {
            origin: testing::origin("fn"),
        },
        ProductionAttribute::Total {
            origin: testing::origin("total"),
        },
        ProductionAttribute::TokenHook {
            origin: testing::origin("tok-hook"),
            operation: krs_ir::TokenOperation::ToString,
        },
    ];
    let hook_items = vec![GrammarProductionItem::non_terminal(
        testing::origin("arg"),
        ProductionFieldId::new("arg").unwrap(),
        sort_ref.clone(),
    )];
    let token_attrs = vec![ProductionAttribute::Token {
        origin: testing::origin("tok-attr"),
        lexical_precedence: None,
    }];
    let token_items = vec![GrammarProductionItem::regex_terminal(
        testing::origin("regex"),
        None,
        "[a-z]+",
        None,
    )
    .unwrap()];
    // 1. Non-token sort (no `[token]` production at all) is rejected.
    assert_eq!(
        validate_token_hook_sorts::<DefinitionLevel>(
            vec![(
                false,
                ProductionView {
                    result_sort: &str_ref,
                    items: &hook_items,
                    attributes: &hook_attrs,
                },
            )]
            .into_iter(),
            &BTreeMap::new(),
        ),
        Err(DefinitionValidationError::InvalidFunctionProduction)
    );
    // 2. Sort whose only `[token]` production lives in a spec module (`is_spec = true`) is rejected.
    assert_eq!(
        validate_token_hook_sorts::<DefinitionLevel>(
            vec![
                (
                    true,
                    ProductionView {
                        result_sort: &sort_ref,
                        items: &token_items,
                        attributes: &token_attrs,
                    },
                ),
                (
                    false,
                    ProductionView {
                        result_sort: &str_ref,
                        items: &hook_items,
                        attributes: &hook_attrs,
                    },
                ),
            ]
            .into_iter(),
            &BTreeMap::new(),
        ),
        Err(DefinitionValidationError::InvalidFunctionProduction)
    );
    // 3. Sort with a definition-module `[token]` production (`is_spec = false`) passes.
    assert_eq!(
        validate_token_hook_sorts::<DefinitionLevel>(
            vec![
                (
                    false,
                    ProductionView {
                        result_sort: &sort_ref,
                        items: &token_items,
                        attributes: &token_attrs,
                    },
                ),
                (
                    false,
                    ProductionView {
                        result_sort: &str_ref,
                        items: &hook_items,
                        attributes: &hook_attrs,
                    },
                ),
            ]
            .into_iter(),
            &BTreeMap::new(),
        ),
        Ok(())
    );
    // 4. `TokenOperation::ToString` on a `[token]` sort with a strict subsort is rejected,
    //    while `TokenOperation::FromString` remains valid.
    let sub_ref = DefinitionSortRef::declared(SymbolId::new("sort.sub").unwrap());
    let subsort_parents = BTreeMap::from([(sub_ref, vec![sort_ref.clone()])]);
    assert_eq!(
        validate_token_hook_sorts::<DefinitionLevel>(
            vec![
                (
                    false,
                    ProductionView {
                        result_sort: &sort_ref,
                        items: &token_items,
                        attributes: &token_attrs,
                    },
                ),
                (
                    false,
                    ProductionView {
                        result_sort: &str_ref,
                        items: &hook_items,
                        attributes: &hook_attrs,
                    },
                ),
            ]
            .into_iter(),
            &subsort_parents,
        ),
        Err(DefinitionValidationError::InvalidFunctionProduction)
    );
    let from_hook_attrs = vec![
        ProductionAttribute::Function {
            origin: testing::origin("fn"),
        },
        ProductionAttribute::Total {
            origin: testing::origin("total"),
        },
        ProductionAttribute::TokenHook {
            origin: testing::origin("tok-from-hook"),
            operation: krs_ir::TokenOperation::FromString,
        },
    ];
    let from_hook_items = vec![GrammarProductionItem::non_terminal(
        testing::origin("arg"),
        ProductionFieldId::new("arg").unwrap(),
        str_ref.clone(),
    )];
    assert_eq!(
        validate_token_hook_sorts::<DefinitionLevel>(
            vec![
                (
                    false,
                    ProductionView {
                        result_sort: &sort_ref,
                        items: &token_items,
                        attributes: &token_attrs,
                    },
                ),
                (
                    false,
                    ProductionView {
                        result_sort: &sort_ref,
                        items: &from_hook_items,
                        attributes: &from_hook_attrs,
                    },
                ),
            ]
            .into_iter(),
            &subsort_parents,
        ),
        Ok(())
    );
    // 5. Semantic/Definition `GeneratedOperation::TokenToString` on a sort with strict subsorts
    //    is rejected directly in `validate_term`.
    let id_sort = SemanticSortRef::Builtin(BuiltinSort::Id);
    let str_sem = SemanticSortRef::Builtin(BuiltinSort::String);
    let sub_id = SemanticSortRef::declared(testing::item("M", "SubId", ItemKind::Sort));
    let id_parents = BTreeMap::from([(sub_id, vec![id_sort.clone()])]);
    let id_to_str = SemanticTerm::application(
        testing::origin("call"),
        str_sem,
        ApplicationRef::Generated(krs_ir::GeneratedOperation::TokenToString(id_sort.clone())),
        vec![SemanticTerm::token(testing::origin("id-val"), id_sort, "foo").unwrap()],
    );
    assert_eq!(
        validate_term::<SemanticLevel>(
            &id_to_str,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &id_parents,
            &BTreeSet::new(),
            &mut BTreeSet::new(),
        ),
        Err(SemanticValidationError::GeneratedApplicationSignature)
    );
}

#[test]
fn semantic_token_operations_reject_non_token_declared_sort() {
    let sort_id = testing::item("M", "Plain", ItemKind::Sort);
    let sort_ref = SemanticSortRef::declared(sort_id.clone());
    let str_ref = SemanticSortRef::Builtin(BuiltinSort::String);
    let str_lit = SemanticTerm::token(testing::origin("lit"), str_ref, "hello").unwrap();
    let bad_from = SemanticTerm::application(
        testing::origin("from"),
        sort_ref.clone(),
        ApplicationRef::Generated(krs_ir::GeneratedOperation::TokenFromString(sort_ref.clone())),
        vec![str_lit.clone()],
    );
    let rewrite = SemanticTerm::rewrite(
        testing::origin("rw"),
        sort_ref.clone(),
        SemanticTerm::variable(
            testing::origin("lhs"),
            sort_ref.clone(),
            SemanticId::new("x").unwrap(),
        ),
        bad_from,
    )
    .unwrap();
    let rule = crate::SemanticRule::new(
        testing::origin("rule"),
        testing::item("M", "r", ItemKind::Rule),
        SentenceKind::Transition,
        vec![crate::SemanticVariable::new(
            SemanticId::new("x").unwrap(),
            sort_ref,
        )],
        rewrite,
    )
    .unwrap();
    let module = crate::SemanticModule::new(
        testing::origin("mod"),
        krs_ir::ModuleId::new("TEST-M").unwrap(),
        Vec::new(),
        vec![crate::SemanticSort::new(testing::origin("sort"), sort_id)],
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        None,
        vec![rule],
    );
    assert_eq!(
        validate_semantic_token_operations(&[module]),
        Err(SemanticValidationError::GeneratedApplicationSignature)
    );
}
