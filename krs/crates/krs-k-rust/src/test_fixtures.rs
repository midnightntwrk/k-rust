use krs_ir::{
    ApplicationRef, ConfigurationRoot, FixedCell, FixedConfiguration, FixedConfigurationVariable,
    FixedInitializerCell, HookDefinedness, HookFunctionSignature, HookKind, HookPackageName,
    HookSort, ModuleId, NodeOrigin, ProductionFieldId, SemanticId, SentenceKind,
};
use krs_ir_levels::{
    DefinitionIr, DefinitionModule, DefinitionProductionAttribute, DefinitionSentence,
    DefinitionSortRef, DefinitionTerm, LabelId, LabelIdentity, ProductionItem as IrProductionItem,
    ProductionSentence, RuleSentence, SubsortSentence, SymbolId, SymbolIdentity, SymbolKind,
    SyntaxSortSentence,
};

pub(crate) const MODULE: &str = "KRS-ADAPTER-TEST";

pub(crate) fn smoke_definition() -> DefinitionIr {
    smoke_definition_with_cell(SentenceKind::Transition, "k")
}

pub(crate) fn smoke_definition_with_cell(rule_kind: SentenceKind, cell_name: &str) -> DefinitionIr {
    smoke_definition_of(rule_kind, cell_name, false, false)
}

/// The smoke definition whose program input `$PGM` declares the default `foo`.
pub(crate) fn smoke_definition_with_program_default() -> DefinitionIr {
    smoke_definition_of(SentenceKind::Transition, "k", true, false)
}

/// The namespace the package of [`smoke_definition_with_project_hook`] declares its hooks crate
/// serves.
pub(crate) const PROJECT_HOOK_NAMESPACE: &str = "LANGHOOKS";

/// The hook name, after the namespace, of [`smoke_definition_with_project_hook`]'s function.
pub(crate) const PROJECT_HOOK_NAME: &str = "add_one";

/// The smoke definition whose main module also declares the total function `addOne(Int) -> Int`
/// with the project hook `LANGHOOKS.add_one` (`hook = language_hooks::add_one`).
pub(crate) fn smoke_definition_with_project_hook() -> DefinitionIr {
    smoke_definition_of(SentenceKind::Transition, "k", false, true)
}

/// `addOne(n: Int) -> Int`, a total function computed by the project hook
/// `LANGHOOKS.add_one`.
pub(crate) fn project_hook_production() -> ProductionSentence {
    ProductionSentence::new(
        node("def.production.add-one"),
        symbol("production.add-one", "AddOne", SymbolKind::Production),
        DefinitionSortRef::int(),
        vec![
            IrProductionItem::terminal(node("def.production.add-one.open"), "addOne(").unwrap(),
            IrProductionItem::non_terminal(
                node("def.production.add-one.n"),
                ProductionFieldId::new("n").unwrap(),
                DefinitionSortRef::int(),
            ),
            IrProductionItem::terminal(node("def.production.add-one.close"), ")").unwrap(),
        ],
        vec![
            DefinitionProductionAttribute::Function {
                origin: node("def.production.add-one.function"),
            },
            DefinitionProductionAttribute::Total {
                origin: node("def.production.add-one.total"),
            },
            DefinitionProductionAttribute::ProjectHook {
                origin: node("def.production.add-one.hook"),
                package: HookPackageName {
                    cargo_name: "language-hooks".to_owned(),
                    cargo_version: "0.1.0".to_owned(),
                },
                rust_path: "language_hooks::add_one".to_owned(),
                namespace: PROJECT_HOOK_NAMESPACE.to_owned(),
                name: PROJECT_HOOK_NAME.to_owned(),
                signature: HookFunctionSignature {
                    requirements: Vec::new(),
                    parameters: vec![HookKind::Sort(HookSort::Int)],
                    result: HookKind::Sort(HookSort::Int),
                    definedness: HookDefinedness::OnEveryArgument,
                    chosen_classes: Vec::new(),
                },
            },
        ],
    )
    .unwrap()
}

#[expect(
    clippy::too_many_lines,
    reason = "Builds the complete adapter smoke definition with shared cell configuration."
)]
fn smoke_definition_of(
    rule_kind: SentenceKind,
    cell_name: &str,
    program_default: bool,
    project_hook: bool,
) -> DefinitionIr {
    let k_item = SymbolId::new("sort.kitem").unwrap();
    let k_result = SymbolId::new("sort.kresult").unwrap();
    let value = SymbolId::new("sort.value").unwrap();
    let foo = SymbolId::new("production.foo").unwrap();
    let bar = SymbolId::new("production.bar").unwrap();
    let syntax_id = ModuleId::new("SMOKE-SYNTAX").unwrap();
    let main_id = ModuleId::new("SMOKE").unwrap();
    let syntax = DefinitionModule::new(
        node("def.module.syntax"),
        syntax_id.clone(),
        Vec::new(),
        Vec::new(),
        vec![
            DefinitionSentence::Production(
                ProductionSentence::new(
                    node("def.production.bar"),
                    symbol("production.bar", "Lblbar", SymbolKind::Production),
                    DefinitionSortRef::declared(value.clone()),
                    vec![
                        IrProductionItem::terminal(node("def.production.bar.item"), "bar").unwrap(),
                    ],
                    Vec::new(),
                )
                .unwrap(),
            ),
            DefinitionSentence::Production(
                ProductionSentence::new(
                    node("def.production.foo"),
                    symbol("production.foo", "Lblfoo", SymbolKind::Production),
                    DefinitionSortRef::declared(value.clone()),
                    vec![
                        IrProductionItem::terminal(node("def.production.foo.item"), "foo").unwrap(),
                    ],
                    Vec::new(),
                )
                .unwrap(),
            ),
            DefinitionSentence::SyntaxSort(
                SyntaxSortSentence::new(
                    node("def.sort.kitem"),
                    symbol("sort.kitem", "KItem", SymbolKind::Sort),
                )
                .unwrap(),
            ),
            DefinitionSentence::SyntaxSort(
                SyntaxSortSentence::new(
                    node("def.sort.kresult"),
                    symbol("sort.kresult", "KResult", SymbolKind::Sort),
                )
                .unwrap(),
            ),
            DefinitionSentence::SyntaxSort(
                SyntaxSortSentence::new(
                    node("def.sort.value"),
                    symbol("sort.value", "Value", SymbolKind::Sort),
                )
                .unwrap(),
            ),
            DefinitionSentence::Subsort(SubsortSentence::new(
                node("def.subsort.kresult-kitem"),
                DefinitionSortRef::declared(k_result.clone()),
                DefinitionSortRef::declared(k_item.clone()),
            )),
            DefinitionSentence::Subsort(SubsortSentence::new(
                node("def.subsort.value-kresult"),
                DefinitionSortRef::declared(value.clone()),
                DefinitionSortRef::declared(k_result),
            )),
        ],
    );
    let configuration = {
        let cell = SymbolId::new("cell.k").unwrap();
        let program = semantic_id("program");
        let initializer_body = DefinitionTerm::k_sequence(
            node("def.term.init.sequence"),
            DefinitionSortRef::declared(k_item.clone()),
            vec![DefinitionTerm::variable(
                node("def.term.init.program"),
                DefinitionSortRef::declared(value.clone()),
                program.clone(),
            )],
        );
        DefinitionSentence::Configuration(
            FixedConfiguration::new(
                node("def.configuration"),
                semantic_id("configuration.machine"),
                ConfigurationRoot::GeneratedTop,
                vec![
                    FixedCell::leaf(
                        node("def.cell.k"),
                        cell.clone(),
                        cell_name,
                        Vec::new(),
                        DefinitionSortRef::k_sequence(),
                    )
                    .unwrap(),
                ],
                node("def.initializer"),
                semantic_id("initializer.machine"),
                vec![{
                    let variable = FixedConfigurationVariable::new(
                        node("def.initializer.program"),
                        program,
                        "PGM",
                        DefinitionSortRef::declared(value.clone()),
                        true,
                    )
                    .unwrap();
                    if program_default {
                        variable.with_default(DefinitionTerm::application(
                            node("def.initializer.program.default"),
                            DefinitionSortRef::declared(value.clone()),
                            ApplicationRef::Declared(foo.clone()),
                            Vec::new(),
                        ))
                    } else {
                        variable
                    }
                }],
                vec![FixedInitializerCell::term(
                    node("def.initializer.cell"),
                    cell,
                    initializer_body,
                )],
            )
            .unwrap(),
        )
    };
    let rewrite = DefinitionTerm::rewrite(
        node("def.term.rule.rewrite"),
        DefinitionSortRef::declared(value.clone()),
        DefinitionTerm::application(
            node("def.term.rule.foo"),
            DefinitionSortRef::declared(value.clone()),
            ApplicationRef::Declared(foo),
            Vec::new(),
        ),
        DefinitionTerm::application(
            node("def.term.rule.bar"),
            DefinitionSortRef::declared(value.clone()),
            ApplicationRef::Declared(bar),
            Vec::new(),
        ),
    )
    .unwrap();
    let rule = DefinitionSentence::Rule(
        RuleSentence::new(
            node("def.rule.foo-to-bar"),
            LabelIdentity::new(
                LabelId::new("rule.foo-to-bar").unwrap(),
                "ORG-EXAMPLE-SMOKE.rules.foo-to-bar",
            )
            .unwrap(),
            rule_kind,
            Vec::new(),
            rewrite,
        )
        .unwrap(),
    );
    let mut main_sentences = vec![configuration, rule];
    if project_hook {
        main_sentences.push(DefinitionSentence::Production(project_hook_production()));
    }
    let main = DefinitionModule::new(
        node("def.module.main"),
        main_id.clone(),
        vec![syntax_id],
        Vec::new(),
        main_sentences,
    );
    DefinitionIr::new(main_id, vec![main, syntax]).unwrap()
}

pub(crate) fn symbol(id: &str, emitted_name: &str, kind: SymbolKind) -> SymbolIdentity {
    SymbolIdentity::new(SymbolId::new(id).unwrap(), emitted_name, kind).unwrap()
}

pub(crate) fn node(key: &str) -> NodeOrigin {
    krs_ir::testing::origin(key)
}

pub(crate) fn semantic_id(value: &str) -> SemanticId {
    SemanticId::new(value).unwrap()
}
