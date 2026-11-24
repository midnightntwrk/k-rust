//! Providers a host supplies ([`crate::Semantics::from_stage_with_providers`]): a stage with a
//! project hook configures, runs and reads the successor its hook computes through a supplied
//! provider, in every build (the native analogue of the browser's), and each provider that is
//! not the module's is refused at load.
//!
//! The stage's module is a hand-written hook module serving `LANGHOOKS.add_one`, which answers 42
//! whatever its argument. In every build the host's provider is a [`FnProvider`] computing
//! `n + 1`, the function the package's hook names, which the test host states evaluates that
//! module: krs-exec cannot check the statement (the provider holds no bytes), so the two need
//! agree only where the tests compare them, at 41, and `go(99)` shows the argument reaching the
//! provider. The wasmtime build also supplies the provider that loads the module's own bytes,
//! whose identity is theirs.

use std::sync::{Arc, OnceLock};

use k_rust_hooks::num_bigint::BigInt;
use k_rust_hooks::{
    Entry, EntryIndex, FnEntry, FnProvider, HookProvider, Manifest, Outcome, Reading, StopPoll,
    Stopped, Value,
};
use krs_ir::measure::Timings;
use krs_ir::{
    ApplicationRef, ConfigurationRoot, FixedCell, FixedConfiguration, FixedConfigurationVariable,
    FixedInitializerCell, HookDefinedness, HookFunctionSignature, HookKind, HookPackageName,
    HookSort, ModuleId, NodeOrigin, ProductionFieldId, SemanticId, SentenceKind,
};
use krs_ir_levels::{
    DefinitionIr, DefinitionModule, DefinitionProductionAttribute, DefinitionSentence,
    DefinitionSortRef, DefinitionTerm, DefinitionVariable, LabelId, LabelIdentity, ProductionItem,
    ProductionSentence, RuleSentence, SymbolId, SymbolIdentity, SymbolKind, SyntaxSortSentence,
};

use super::{INT, module_in, module_serving};
use crate::hooks::{HookModule, HookModuleProvider, supplied_hook_table};
use crate::{
    BackendOptions, CompiledStage, ConfigInputs, ConfigValue, ExecError, RunOptions, Semantics,
    View,
};

/// The namespace the package declares its hooks crate serves.
const NAMESPACE: &str = "LANGHOOKS";

/// The hook the definition's `addOne` names.
const HOOK: &str = "LANGHOOKS.add_one";

fn node(key: &str) -> NodeOrigin {
    krs_ir::testing::origin(key)
}

fn symbol(id: &str, name: &str, kind: SymbolKind) -> SymbolIdentity {
    SymbolIdentity::new(SymbolId::new(id).unwrap(), name, kind).unwrap()
}

/// A definition whose program `go(N)` steps to `addOne(N)`, the total function `addOne(Int) ->
/// Int` whose project hook is `LANGHOOKS.add_one` (`hook = language_hooks::add_one`).
#[expect(
    clippy::too_many_lines,
    reason = "One hand-built definition: sorts, productions, configuration and the rule."
)]
fn definition() -> DefinitionIr {
    let k_item = DefinitionSortRef::declared(SymbolId::new("sort.kitem").unwrap());
    let cmd = DefinitionSortRef::declared(SymbolId::new("sort.cmd").unwrap());
    let go = SymbolId::new("production.go").unwrap();
    let add_one = SymbolId::new("production.add-one").unwrap();
    let sort = |key: &str, id: &str, name: &str| {
        DefinitionSentence::SyntaxSort(
            SyntaxSortSentence::new(node(key), symbol(id, name, SymbolKind::Sort)).unwrap(),
        )
    };
    let unary = |key: &str, open: &str| {
        vec![
            ProductionItem::terminal(node(&format!("{key}.open")), open).unwrap(),
            ProductionItem::non_terminal(
                node(&format!("{key}.n")),
                ProductionFieldId::new("n").unwrap(),
                DefinitionSortRef::int(),
            ),
            ProductionItem::terminal(node(&format!("{key}.close")), ")").unwrap(),
        ]
    };
    let syntax_sentences = vec![
        sort("def.sort.kitem", "sort.kitem", "KItem"),
        sort("def.sort.cmd", "sort.cmd", "Cmd"),
        DefinitionSentence::Production(
            ProductionSentence::new(
                node("def.production.go"),
                symbol("production.go", "Lblgo", SymbolKind::Production),
                cmd.clone(),
                unary("def.production.go", "go("),
                Vec::new(),
            )
            .unwrap(),
        ),
        DefinitionSentence::Production(
            ProductionSentence::new(
                node("def.production.add-one"),
                symbol("production.add-one", "AddOne", SymbolKind::Production),
                DefinitionSortRef::int(),
                unary("def.production.add-one", "addOne("),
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
                        namespace: NAMESPACE.to_owned(),
                        name: "add_one".to_owned(),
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
            .unwrap(),
        ),
    ];
    let syntax_id = ModuleId::new("HOOKED-SYNTAX").unwrap();
    let syntax = DefinitionModule::new(
        node("def.module.syntax"),
        syntax_id.clone(),
        Vec::new(),
        Vec::new(),
        syntax_sentences,
    );

    let k_cell = SymbolId::new("cell.k").unwrap();
    let program = SemanticId::new("program").unwrap();
    let configuration = DefinitionSentence::Configuration(
        FixedConfiguration::new(
            node("def.configuration"),
            SemanticId::new("configuration.machine").unwrap(),
            ConfigurationRoot::GeneratedTop,
            vec![
                FixedCell::leaf(
                    node("def.cell.k"),
                    k_cell.clone(),
                    "k",
                    Vec::new(),
                    DefinitionSortRef::k_sequence(),
                )
                .unwrap(),
            ],
            node("def.initializer"),
            SemanticId::new("initializer.machine").unwrap(),
            vec![
                FixedConfigurationVariable::new(
                    node("def.initializer.program"),
                    program.clone(),
                    "PGM",
                    cmd.clone(),
                    true,
                )
                .unwrap(),
            ],
            vec![FixedInitializerCell::term(
                node("def.initializer.cell"),
                k_cell,
                DefinitionTerm::k_sequence(
                    node("def.term.init.sequence"),
                    k_item.clone(),
                    vec![DefinitionTerm::variable(
                        node("def.term.init.program"),
                        cmd.clone(),
                        program,
                    )],
                ),
            )],
        )
        .unwrap(),
    );
    let n = SemanticId::new("N").unwrap();
    let argument =
        |key: &str| DefinitionTerm::variable(node(key), DefinitionSortRef::int(), n.clone());
    let rewrite = DefinitionTerm::rewrite(
        node("def.term.rule.rewrite"),
        k_item,
        DefinitionTerm::application(
            node("def.term.rule.go"),
            cmd,
            ApplicationRef::Declared(go),
            vec![argument("def.term.rule.go.n")],
        ),
        DefinitionTerm::application(
            node("def.term.rule.add-one"),
            DefinitionSortRef::int(),
            ApplicationRef::Declared(add_one),
            vec![argument("def.term.rule.add-one.n")],
        ),
    )
    .unwrap();
    let rule = DefinitionSentence::Rule(
        RuleSentence::new(
            node("def.rule.go"),
            LabelIdentity::new(
                LabelId::new("rule.go").unwrap(),
                "ORG-EXAMPLE-HOOKED.rules.go",
            )
            .unwrap(),
            SentenceKind::Transition,
            vec![DefinitionVariable::new(n, DefinitionSortRef::int())],
            rewrite,
        )
        .unwrap(),
    );
    let main_id = ModuleId::new("HOOKED").unwrap();
    let main = DefinitionModule::new(
        node("def.module.main"),
        main_id.clone(),
        vec![syntax_id],
        Vec::new(),
        vec![configuration, rule],
    );
    DefinitionIr::new(main_id, vec![main, syntax]).unwrap()
}

/// The definition and its stage, without hook modules, compiled once per test process.
fn compiled() -> &'static (DefinitionIr, CompiledStage) {
    static COMPILED: OnceLock<(DefinitionIr, CompiledStage)> = OnceLock::new();
    COMPILED.get_or_init(|| {
        on_a_large_stack(|| {
            let definition = definition();
            let stage = CompiledStage::compile(&definition, &mut Timings::disabled())
                .unwrap_or_else(|error| panic!("{error}"));
            (definition, stage)
        })
    })
}

/// `work`, on a thread with the stack every krs-exec operation needs.
fn on_a_large_stack<T: Send>(work: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn_scoped(scope, work)
            .unwrap()
            .join()
            .unwrap()
    })
}

/// The stage's module: a hook module serving `LANGHOOKS.add_one`, which answers 42.
fn module() -> HookModule {
    HookModule::new(
        NAMESPACE,
        module_serving(
            NAMESPACE,
            HOOK,
            &Outcome::Value(Value::Int(BigInt::from(42))),
            "",
        ),
    )
}

/// `n + 1` on an `Int` argument; no outcome on an argument the host cannot read.
#[expect(
    clippy::unnecessary_wraps,
    reason = "An `Evaluator`: a provider that never polls still returns its type."
)]
fn add_one(readings: &[Reading], _poll: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
    Ok(match readings {
        [Reading::Value(Value::Int(n))] => Outcome::Value(Value::Int(n + 1)),
        _ => Outcome::NotApplicable,
    })
}

/// A provider serving `namespace` with the one entry `entry(Int) -> Int`, computing `n + 1`.
fn provider_serving(namespace: &str, entry: &str) -> Arc<dyn HookProvider> {
    Arc::new(
        FnProvider::new(
            "language-hooks",
            [namespace],
            [FnEntry::new(Entry::new(entry, vec![INT], INT), add_one)],
        )
        .unwrap(),
    )
}

/// The host's provider of `module`: the package's hook, computed natively.
fn supplied(module: &HookModule) -> HookModuleProvider {
    HookModuleProvider::new(module.identity(), provider_serving(NAMESPACE, HOOK))
}

/// The stage with `module`, loaded with `providers`.
fn load(module: &HookModule, providers: &[HookModuleProvider]) -> Result<Semantics, ExecError> {
    let (definition, stage) = compiled();
    Semantics::from_stage_with_providers(
        definition,
        stage.clone().with_hook_modules(vec![module.clone()]),
        None,
        BackendOptions::DEFAULT,
        providers,
        &mut Timings::disabled(),
    )
}

/// The `k` cell after running the program `go(argument)`.
fn successor(semantics: &mut Semantics, argument: u32) -> crate::Value {
    let state = semantics
        .configure(&ConfigInputs {
            variables: vec![(
                "PGM".to_owned(),
                ConfigValue::from(format!("go({argument})").as_str()),
            )],
            ..ConfigInputs::default()
        })
        .unwrap_or_else(|error| panic!("{error}"));
    let report = semantics
        .run(&state, RunOptions::default())
        .unwrap_or_else(|error| panic!("{error}"));
    let View::State(view) = semantics
        .view(&report.state)
        .unwrap_or_else(|error| panic!("{error}"))
    else {
        panic!("the run's end is a state");
    };
    view.value("k").unwrap_or_else(|error| panic!("{error}"))
}

/// The `k` cell holding exactly the `Int` `n`: the program was consumed, and its successor is
/// the hook's value.
fn holding(n: i64) -> crate::Value {
    crate::Value::Seq(vec![n.into()])
}

fn refusal(module: &HookModule, providers: &[HookModuleProvider]) -> String {
    on_a_large_stack(|| match load(module, providers) {
        Err(ExecError::Backend(message)) => message,
        Err(other) => panic!("expected a backend error, got {other}"),
        Ok(_) => panic!("expected a refusal"),
    })
}

/// Through a supplied provider, the typed run evaluates the project hook: `go(41)` ends with 42
/// in `k`, and `go(99)` with 100, so the argument reaches the provider. A provider of another
/// stage's module, which no module of this stage names, is not registered and changes nothing.
#[test]
fn a_supplied_provider_evaluates_the_stages_project_hook() {
    let module = module();
    let unused = HookModuleProvider::new(
        HookModule::new("UNUSED", b"another stage's module".as_slice()).identity(),
        provider_serving("UNUSED", "UNUSED.f"),
    );
    on_a_large_stack(|| {
        let mut semantics =
            load(&module, &[unused, supplied(&module)]).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(successor(&mut semantics, 41), holding(42));
        assert_eq!(successor(&mut semantics, 99), holding(100));
        assert_eq!(semantics.hook_modules(), std::slice::from_ref(&module));
    });
}

/// The build's own provider gives the same successor from the stage alone: wasmtime runs the
/// module's bytes, which answer 42 at 41 as the supplied provider does.
#[cfg(all(feature = "hook-modules", not(target_family = "wasm")))]
#[test]
fn the_builds_provider_gives_the_same_successor() {
    let module = module();
    on_a_large_stack(|| {
        let (definition, stage) = compiled();
        let mut semantics = Semantics::from_stage(
            definition,
            stage.clone().with_hook_modules(vec![module]),
            None,
            &mut Timings::disabled(),
        )
        .unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(successor(&mut semantics, 41), holding(42));
    });
}

/// A supplied provider that loaded the module's own bytes, whose identity is the digest of what
/// it runs, gives the successor through the typed loader as the build's provider does.
#[cfg(all(feature = "hook-modules", not(target_family = "wasm")))]
#[test]
fn a_supplied_provider_of_the_modules_own_bytes_gives_the_successor() {
    use k_rust_hook_wasmtime::{Limits, WasmProvider};

    let module = module();
    let provider = WasmProvider::load(
        module.bytes(),
        Limits::default(),
        std::iter::empty::<&str>(),
    )
    .unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(provider.identity(), module.identity());
    let supplied = HookModuleProvider::new(provider.identity(), Arc::new(provider));
    on_a_large_stack(|| {
        let mut semantics = load(&module, &[supplied]).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(successor(&mut semantics, 41), holding(42));
    });
}

/// A provider whose manifest the table refuses: it serves the namespace, and names an entry of
/// another one.
struct Malformed(Manifest);

impl HookProvider for Malformed {
    fn manifest(&self) -> &Manifest {
        &self.0
    }

    fn evaluate(
        &self,
        _entry: EntryIndex,
        _readings: &[Reading],
        _poll: &mut dyn StopPoll,
    ) -> Result<Outcome, Stopped> {
        Ok(Outcome::NotApplicable)
    }
}

/// The table's refusal of a supplied provider (here a malformed manifest, which only the table
/// validates for a supplied provider) refuses the load, naming the module and the table's cause.
#[test]
fn a_supplied_provider_the_table_refuses_is_refused_at_load() {
    let module = module();
    let malformed = HookModuleProvider::new(
        module.identity(),
        Arc::new(Malformed(Manifest {
            provider: "malformed".into(),
            namespaces: vec![NAMESPACE.into()],
            entries: vec![Entry::new("OTHER.f", vec![INT], INT)],
        })),
    );
    let message = refusal(&module, &[malformed]);
    assert!(
        message.starts_with(&format!(
            "the hook module of the namespace `LANGHOOKS` ({}) is refused: malformed: ",
            module.identity()
        )),
        "{message}"
    );
}

/// Without the provider of its identity, the stage is refused at load, naming the module.
#[test]
fn a_stage_without_its_supplied_provider_is_refused_at_load() {
    let module = module();
    assert_eq!(
        refusal(&module, &[]),
        format!(
            "the hook module of the namespace `LANGHOOKS` ({}) cannot be loaded: the host supplied no hook provider of its identity",
            module.identity()
        )
    );
}

/// A provider of another module serving the namespace (another build of the hooks crate) is
/// refused, naming both identities.
#[test]
fn a_supplied_provider_of_another_identity_is_refused_at_load() {
    let module = module();
    let stale = HookModule::new(
        NAMESPACE,
        module_serving(
            NAMESPACE,
            HOOK,
            &Outcome::Value(Value::Int(BigInt::from(0))),
            "",
        ),
    );
    assert_ne!(stale.identity(), module.identity());
    assert_eq!(
        refusal(&module, &[supplied(&stale)]),
        format!(
            "the hook module of the namespace `LANGHOOKS` ({}) is refused: the host supplied no hook provider of its identity, and its provider serving `LANGHOOKS` evaluates the module {}",
            module.identity(),
            stale.identity()
        )
    );
}

/// The provider of the module's identity whose manifest serves another namespace than the
/// package declares is refused.
#[test]
fn a_supplied_provider_serving_another_namespace_is_refused_at_load() {
    let module = module();
    let other = HookModuleProvider::new(module.identity(), provider_serving("OTHER", "OTHER.f"));
    assert_eq!(
        refusal(&module, &[other]),
        format!(
            "the hook module of the namespace `LANGHOOKS` ({}) is refused: its manifest serves `OTHER`, and the package declares its hooks crate serves `LANGHOOKS`",
            module.identity()
        )
    );
}

/// Two providers of one identity are refused: a module is evaluated by exactly one.
#[test]
fn two_supplied_providers_of_one_identity_are_refused() {
    let module = module();
    let message = match supplied_hook_table(
        std::slice::from_ref(&module),
        &[supplied(&module), supplied(&module)],
    ) {
        Err(ExecError::Backend(message)) => message,
        other => panic!("expected a refusal, got {other:?}"),
    };
    assert_eq!(
        message,
        format!(
            "the hook module of the namespace `LANGHOOKS` ({}) is refused: the host supplied 2 providers of its identity, and one module is evaluated by exactly one",
            module.identity()
        )
    );
}

/// A supplied provider is checked against the namespaces of the table it joins: a reserved
/// one, and one an earlier module or the default table serves, are refused, even where the table
/// itself would accept the provider (it gives no name already served).
#[test]
fn a_supplied_provider_serving_a_reserved_or_served_namespace_is_refused() {
    let refused =
        |modules: &[HookModule], providers: &[HookModuleProvider]| match supplied_hook_table(
            modules, providers,
        ) {
            Err(ExecError::Backend(message)) => message,
            other => panic!("expected a refusal, got {other:?}"),
        };
    let value = Outcome::Value(Value::Int(BigInt::from(0)));

    let int = HookModule::new("INT", module_in("INT", &value, ""));
    let message = refused(
        std::slice::from_ref(&int),
        &[HookModuleProvider::new(
            int.identity(),
            provider_serving("INT", "INT.successor"),
        )],
    );
    assert!(
        message.ends_with("the manifest serves the namespace INT, which the host reserves"),
        "{message}"
    );

    if k_rust::k_rust_backend::hook_table::default_table_namespaces().any(|ns| ns == "KRYPTO") {
        let krypto = HookModule::new("KRYPTO", module_in("KRYPTO", &value, ""));
        let message = refused(
            std::slice::from_ref(&krypto),
            &[HookModuleProvider::new(
                krypto.identity(),
                provider_serving("KRYPTO", "KRYPTO.notADefaultName"),
            )],
        );
        assert!(
            message.ends_with(
                "the manifest serves the namespace KRYPTO, which a loaded provider already serves"
            ),
            "{message}"
        );
    }
}

/// The table serves the stage's modules and the default table's names only; a stage without a
/// module loads with the default table whatever the host supplies.
#[test]
fn only_the_stages_modules_are_registered() {
    let module = module();
    let unused = HookModuleProvider::new(
        HookModule::new("UNUSED", b"another stage's module".as_slice()).identity(),
        provider_serving("UNUSED", "UNUSED.f"),
    );
    let table = supplied_hook_table(
        std::slice::from_ref(&module),
        &[supplied(&module), unused.clone()],
    )
    .unwrap()
    .expect("a table for one module");
    assert!(table.lookup(HOOK).is_some());
    assert!(table.lookup("UNUSED.f").is_none());
    assert!(!table.serves_namespace("UNUSED"));
    for name in k_rust::k_rust_backend::hook_table::default_table_names() {
        assert!(table.lookup(name).is_some(), "{name}");
    }
    assert!(supplied_hook_table(&[], &[unused]).unwrap().is_none());
}
