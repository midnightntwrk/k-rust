//! Tests for the adapter boundary.
//!
//! `prepared_with_structured_injection_for_test` is deliberately test-only.
//! It proves that structured sentences can reach the compiler after a parsed
//! bootstrap has established `LoadedDefinition` invariants; it is not a
//! supported substitute for an upstream structured preparation API.

use k_rust::{
    builtin,
    definition::{Attributes, ProductionItem, Sentence},
    kast::{Label, Sort, Term},
    kompile::CompilationBackend,
    kore::parser::parse_definition,
    outer::{LoadOptions, ResolvedSource, load_with_options},
};
use krs_ir::SentenceKind;

use crate::{
    Backend, CapabilityAvailability, CompileOptions, FRONTEND_CAPABILITIES, FRONTEND_PIN,
    LoadedDefinition, adapt_definition, admitted_hook_namespaces, compile_definition,
    compile_loaded_definition, prepare_definition, project_hook_namespaces,
    test_fixtures::{
        MODULE, PROJECT_HOOK_NAME, PROJECT_HOOK_NAMESPACE, smoke_definition,
        smoke_definition_with_cell, smoke_definition_with_project_hook,
    },
};

fn truth() -> Term {
    Term::Token {
        token: "true".into(),
        sort: Sort::new("Bool"),
    }
}

fn constructor(label: &str, terminal: &str) -> Sentence {
    Sentence::Production {
        label: Some(Label::new(label)),
        parameters: Vec::new(),
        sort: Sort::new("Exp"),
        items: vec![ProductionItem::Terminal(terminal.into())],
        attributes: Attributes::default(),
    }
}

fn transition(left: &str, right: &str) -> Sentence {
    Sentence::Rule {
        body: Term::Rewrite {
            left: Box::new(Term::apply(left, Vec::new())),
            right: Box::new(Term::apply(right, Vec::new())),
        },
        requires: truth(),
        ensures: truth(),
        attributes: Attributes::default(),
    }
}

fn prepared_with_structured_injection_for_test(
    sentences: impl IntoIterator<Item = Sentence>,
) -> LoadedDefinition {
    let entry = ResolvedSource::new(
        "krs://adapter-test.k",
        r#"
            requires "domains.md"

            module KRS-ADAPTER-TEST
              imports DOMAINS
              syntax Bool ::= r"true" [token]
              syntax Exp ::= "foo" [symbol(foo)]
              configuration <k> foo </k>
            endmodule
        "#,
    );
    let mut resolver = |_: &str, required: &str| {
        builtin::embedded(required).ok_or_else(|| format!("missing source {required}"))
    };
    let options = LoadOptions {
        excluded_module_attributes: vec![
            CompilationBackend::Llvm.excluded_module_attribute().into(),
        ],
        ..LoadOptions::default()
    };
    let mut parts = load_with_options(entry, MODULE, &mut resolver, &options)
        .expect("test bootstrap must be preparable")
        .into_parts();
    parts
        .definition
        .modules
        .iter_mut()
        .find(|module| module.name == MODULE)
        .expect("test bootstrap module must exist")
        .local_sentences
        .extend(sentences.into_iter().map(std::sync::Arc::new));
    LoadedDefinition::from_loaded_parts(parts).expect("structured test injection must resolve")
}

#[test]
fn pin_and_portable_capabilities_are_explicit() {
    let capabilities = std::hint::black_box(FRONTEND_CAPABILITIES);
    assert_eq!(FRONTEND_PIN.k_version, "7.1.337");
    assert!(capabilities.supports_backend(Backend::Llvm));
    assert!(capabilities.supports_backend(Backend::Haskell));
    assert_eq!(
        matches!(capabilities.z3_inference, CapabilityAvailability::Available),
        k_rust::Z3_INFERENCE
    );
    assert!(matches!(
        capabilities.structured_definition_preparation,
        CapabilityAvailability::Available
    ));
}

#[test]
fn permanent_structured_compile_uses_the_pinned_compatibility_layer() {
    let artifacts = compile_definition(&smoke_definition(), CompileOptions::default())
        .expect("permanent compilation uses public pinned preparation primitives");
    assert!(!artifacts.definition_kore.is_empty());
    assert!(!artifacts.syntax_definition_kore.is_empty());
}

/// An input's default is lowered to KORE in the compile result, keyed by the input's K name, and
/// the compiled definition is the one without the default: K's configuration declares none.
#[test]
fn an_input_s_default_is_in_the_compile_result_and_not_in_the_definition() {
    let plain = compile_definition(&smoke_definition(), CompileOptions::default()).unwrap();
    assert!(plain.input_defaults().is_empty());
    let defaulted = compile_definition(
        &crate::test_fixtures::smoke_definition_with_program_default(),
        CompileOptions::default(),
    )
    .unwrap();
    assert_eq!(defaulted.definition_kore, plain.definition_kore);
    let defaults = defaulted
        .input_defaults()
        .iter()
        .map(|(name, pattern)| (name.as_str(), pattern.to_string()))
        .collect::<Vec<_>>();
    // The production's own symbol, which the compiled definition declares.
    assert_eq!(defaults, [("PGM", "LblLblfoo{}()".to_owned())]);
    assert!(defaulted.definition_kore.contains("symbol LblLblfoo{}()"));
}

#[test]
fn only_the_haskell_backend_proves_claims() {
    for backend in Backend::ALL {
        assert_eq!(backend.proves_claims(), backend == Backend::Haskell);
    }
}

#[test]
fn permanent_structured_compile_replaces_the_bootstrap_default_configuration() {
    let definition = smoke_definition_with_cell(SentenceKind::Transition, "instrs");
    let adapted = adapt_definition(&definition).unwrap();
    let loaded = prepare_definition(adapted.definition, Backend::Llvm).unwrap();
    assert!(
        loaded
            .definition()
            .modules
            .iter()
            .all(|module| module.name != "DEFAULT-CONFIGURATION")
    );
    assert!(loaded.definition().modules.iter().all(|module| {
        module
            .imports
            .iter()
            .all(|import| import.name != "DEFAULT-CONFIGURATION")
    }));

    let artifacts = compile_definition(&definition, CompileOptions::default())
        .expect("the authored <instrs> configuration must replace the bootstrap <k> configuration");
    assert!(artifacts.definition_kore.contains("instrs"));
    assert!(!artifacts.definition_kore.contains("Lbl'-LT-'k'-GT-'"));
}

#[test]
fn compile_definition_reparses_both_kore_artifacts() {
    let artifacts = compile_definition(&smoke_definition(), CompileOptions::default())
        .expect("the smoke IR must compile through the native route");
    parse_definition(&artifacts.definition_kore).unwrap();
    parse_definition(&artifacts.syntax_definition_kore).unwrap();
    assert!(artifacts.definition_kore.contains("Lblfoo"));
    assert!(artifacts.definition_kore.contains("Lblbar"));
    assert!(artifacts.definition_kore.contains("initKCell"));
    let checkout = env!("CARGO_MANIFEST_DIR");
    assert!(!artifacts.definition_kore.contains(checkout));
    assert!(!artifacts.syntax_definition_kore.contains(checkout));
}

#[test]
fn structured_constructor_and_rule_reach_reparsable_kore() {
    let loaded = prepared_with_structured_injection_for_test([
        constructor("bar", "bar"),
        transition("foo", "bar"),
    ]);

    let artifacts = compile_loaded_definition(&loaded, CompileOptions::default())
        .expect("structured sentences must compile");

    parse_definition(&artifacts.definition_kore).expect("definition KORE must reparse");
    parse_definition(&artifacts.syntax_definition_kore)
        .expect("syntax definition KORE must reparse");
    assert!(artifacts.definition_kore.contains("foo"));
    assert!(artifacts.definition_kore.contains("bar"));
}

#[test]
fn frontend_failures_retain_stage_and_structured_diagnostics() {
    let loaded = prepared_with_structured_injection_for_test([transition("foo", "missing")]);

    let error = compile_loaded_definition(&loaded, CompileOptions::default())
        .expect_err("an undefined label must be rejected");

    assert_eq!(error.stage(), "definition checks");
    assert!(
        error
            .diagnostics()
            .iter()
            .any(|diagnostic| diagnostic.code.as_str() == "UndefinedKLabel")
    );
    assert!(!error.message().is_empty());
}

#[test]
fn the_route_table_runs_ground_and_wide_floats_only_on_java_k() {
    for feature in ["GroundFloatFolding", "FloatPrecisionBeyondBinary64"] {
        for route in crate::Route::ALL {
            let availability = crate::route_capability(feature, route);
            assert_eq!(
                matches!(availability, CapabilityAvailability::Unavailable(_)),
                matches!(
                    route,
                    crate::Route::NativeRust | crate::Route::NativeLlvm | crate::Route::Browser
                ),
                "{feature} on {}",
                route.name()
            );
        }
    }
}

#[test]
fn the_route_table_refuses_console_io_only_in_the_browser() {
    for route in crate::Route::ALL {
        assert_eq!(
            matches!(
                crate::route_capability("ConsoleIO", route),
                CapabilityAvailability::Unavailable(_)
            ),
            route == crate::Route::Browser,
            "ConsoleIO on {}",
            route.name()
        );
    }
}

#[test]
fn the_route_table_refuses_anywhere_rules_only_on_the_java_haskell_reference() {
    for route in crate::Route::ALL {
        assert_eq!(crate::Route::from_name(route.name()), Some(route));
        let availability = crate::route_capability("AnywhereRule", route);
        assert_eq!(
            matches!(availability, CapabilityAvailability::Unavailable(_)),
            route == crate::Route::JavaHaskellReference,
            "{}",
            route.name()
        );
    }
    assert_eq!(
        crate::route_capability("NoSuchFeature", crate::Route::JavaHaskellReference),
        CapabilityAvailability::Available
    );
    assert_eq!(
        crate::Route::native(Backend::Llvm),
        crate::Route::NativeLlvm
    );
    assert_eq!(
        crate::Route::native(Backend::Haskell),
        crate::Route::NativeRust
    );
}

#[test]
fn the_route_table_refuses_rule_existentials_only_on_concrete_routes() {
    for route in crate::Route::ALL {
        assert_eq!(
            matches!(
                crate::route_capability("RuleExistential", route),
                CapabilityAvailability::Unavailable(_)
            ),
            matches!(
                route,
                crate::Route::NativeLlvm | crate::Route::JavaLlvmReference
            ),
            "RuleExistential on {}",
            route.name()
        );
    }
}

#[test]
fn the_route_table_reserves_user_algebraic_matching_on_every_route() {
    for route in crate::Route::ALL {
        assert!(
            matches!(
                crate::route_capability("UserAlgebraicMatching", route),
                CapabilityAvailability::Unavailable(_)
            ),
            "UserAlgebraicMatching on {}",
            route.name()
        );
    }
}

#[test]
fn the_route_table_refuses_direct_console_writes_without_console_state() {
    for route in crate::Route::ALL {
        assert_eq!(
            matches!(
                crate::route_capability("ConsoleWriteHook", route),
                CapabilityAvailability::Unavailable(_)
            ),
            matches!(route, crate::Route::NativeRust | crate::Route::Browser),
            "ConsoleWriteHook on {}",
            route.name()
        );
    }
}

#[test]
fn the_route_table_refuses_partial_equation_restrictions_only_on_the_java_frontend_routes() {
    for route in crate::Route::ALL {
        assert_eq!(
            matches!(
                crate::route_capability("PartialEquationRestriction", route),
                CapabilityAvailability::Unavailable(_)
            ),
            matches!(
                route,
                crate::Route::JavaLlvmReference | crate::Route::JavaHaskellReference
            ),
            "PartialEquationRestriction on {}",
            route.name()
        );
    }
}

#[test]
fn the_route_table_refuses_k_token_regexes_at_another_precedence_only_on_the_java_frontend_routes()
{
    for route in crate::Route::ALL {
        assert_eq!(
            matches!(
                crate::route_capability("KTokenRegexOtherPrecedence", route),
                CapabilityAvailability::Unavailable(_)
            ),
            matches!(
                route,
                crate::Route::JavaLlvmReference | crate::Route::JavaHaskellReference
            ),
            "KTokenRegexOtherPrecedence on {}",
            route.name()
        );
    }
}

#[test]
fn the_route_table_refuses_unicode_regex_properties_only_on_the_java_frontend_routes() {
    for route in crate::Route::ALL {
        assert_eq!(
            matches!(
                crate::route_capability("UnicodeRegexProperty", route),
                CapabilityAvailability::Unavailable(_)
            ),
            matches!(
                route,
                crate::Route::JavaLlvmReference | crate::Route::JavaHaskellReference
            ),
            "UnicodeRegexProperty on {}",
            route.name()
        );
    }
}

#[test]
fn the_route_table_refuses_start_of_input_regex_anchors_only_on_the_java_frontend_routes() {
    for route in crate::Route::ALL {
        assert_eq!(
            matches!(
                crate::route_capability("StartOfInputRegexAnchor", route),
                CapabilityAvailability::Unavailable(_)
            ),
            matches!(
                route,
                crate::Route::JavaLlvmReference | crate::Route::JavaHaskellReference
            ),
            "StartOfInputRegexAnchor on {}",
            route.name()
        );
    }
}

#[test]
fn the_registry_plugin_hooks_are_the_namespaces_each_backend_admits() {
    let plugin: std::collections::BTreeSet<_> = krs_ir::hook_registry::HOOK_REGISTRY
        .iter()
        .filter(|hook| hook.is_plugin())
        .map(|hook| hook.namespace().to_owned())
        .collect();
    let haskell: std::collections::BTreeSet<_> = CompilationBackend::Rust
        .default_hook_namespaces()
        .into_iter()
        .collect();
    assert_eq!(
        plugin, haskell,
        "the raw-hook note's plugin set on `--backend haskell`"
    );
    assert_eq!(
        krs_ir::hook_registry::PROVIDED_NAMESPACES
            .into_iter()
            .map(str::to_owned)
            .collect::<std::collections::BTreeSet<_>>(),
        haskell,
        "the namespaces krs-ir's registry calls provided are the default table's"
    );
    assert!(
        CompilationBackend::Llvm
            .default_hook_namespaces()
            .is_empty(),
        "the raw-hook note says `--backend llvm` admits no plugin hook namespace"
    );
}

/// The namespaces a compile admits are the backend's default list (the namespaces its default
/// hook table serves, [`CompilationBackend::default_hook_namespaces`]) followed by the
/// definition's project-hook namespaces on the k-rust backend, whose table also serves the
/// package's hook modules; LLVM's table serves no hook module, so it admits its default alone.
/// A definition without a project hook admits exactly the default list, so its KORE is the one
/// the default admission emitted.
#[test]
fn a_compile_admits_the_default_namespaces_and_the_project_hook_namespaces() {
    let project = project_hook_namespaces(&smoke_definition_with_project_hook());
    assert_eq!(
        project,
        std::collections::BTreeSet::from([PROJECT_HOOK_NAMESPACE.to_owned()])
    );
    let mut expected = CompilationBackend::Rust.default_hook_namespaces();
    assert!(!expected.is_empty(), "the default table serves namespaces");
    assert!(
        !expected
            .iter()
            .any(|namespace| namespace == PROJECT_HOOK_NAMESPACE)
    );
    expected.push(PROJECT_HOOK_NAMESPACE.to_owned());
    assert_eq!(
        admitted_hook_namespaces(Backend::Haskell, &project),
        expected
    );
    assert_eq!(
        admitted_hook_namespaces(Backend::Llvm, &project),
        CompilationBackend::Llvm.default_hook_namespaces()
    );

    let none = project_hook_namespaces(&smoke_definition());
    assert!(none.is_empty());
    assert_eq!(
        admitted_hook_namespaces(Backend::Haskell, &none),
        CompilationBackend::Rust.default_hook_namespaces()
    );
    assert_eq!(
        admitted_hook_namespaces(Backend::Llvm, &none),
        CompilationBackend::Llvm.default_hook_namespaces()
    );
}

/// On the k-rust backend a project hook's function is a hooked symbol whose `hook` is
/// `NS.name` in the namespace its package's hook module serves, so the table that loads the
/// module evaluates it; the frontend does not warn that the namespace is unadmitted. No other
/// attribute names the module: its identity is the stage's and the reports', not the KORE's.
#[test]
fn a_project_hook_is_emitted_as_a_hooked_symbol_of_its_namespace() {
    use k_rust::kore::ast::Sentence as KoreSentence;

    let artifacts = compile_definition(
        &smoke_definition_with_project_hook(),
        CompileOptions {
            backend: Backend::Haskell,
            ..CompileOptions::default()
        },
    )
    .expect("the project-hook smoke IR must compile on the k-rust backend");
    let hook = format!("hook{{}}(\"{PROJECT_HOOK_NAMESPACE}.{PROJECT_HOOK_NAME}\")");
    let kore = parse_definition(&artifacts.definition_kore).unwrap();
    let declarations = kore
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            KoreSentence::SymbolDeclaration {
                hooked, attributes, ..
            } => {
                let attributes = attributes
                    .0
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>();
                attributes.contains(&hook).then_some((*hooked, attributes))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(declarations.len(), 1, "{}", artifacts.definition_kore);
    let (hooked, attributes) = &declarations[0];
    assert!(*hooked, "{attributes:?}");
    assert!(
        attributes
            .iter()
            .any(|attribute| attribute == "function{}()"),
        "{attributes:?}"
    );
    assert!(
        !attributes
            .iter()
            .any(|attribute| attribute.starts_with("hookModule")),
        "{attributes:?}"
    );
    assert!(
        !artifacts
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains(PROJECT_HOOK_NAMESPACE)),
        "{:?}",
        artifacts.diagnostics
    );
}

mod proof_builtin_context {
    use super::*;
    use krs_ir::{ApplicationRef, BuiltinOperation, BuiltinSort, ModuleId, testing::origin};
    use krs_ir_levels::{
        DefinitionIr, DefinitionModule, DefinitionSentence, DefinitionSortRef, DefinitionTerm,
        LabelId, LabelIdentity, RuleSentence,
    };

    fn spec(name: &str, main: &ModuleId, string_theory: bool) -> DefinitionModule {
        let key = |part: &str| origin(&format!("{name}-{part}"));
        let token = |part: &str, sort, text| {
            DefinitionTerm::token(key(part), DefinitionSortRef::Builtin(sort), text).unwrap()
        };
        let (sort, expression) = if string_theory {
            (
                BuiltinSort::Int,
                DefinitionTerm::application(
                    key("operation"),
                    DefinitionSortRef::Builtin(BuiltinSort::Int),
                    ApplicationRef::Builtin(BuiltinOperation::StringLength),
                    vec![token("string", BuiltinSort::String, "text")],
                ),
            )
        } else {
            (
                BuiltinSort::Bool,
                DefinitionTerm::application(
                    key("operation"),
                    DefinitionSortRef::Builtin(BuiltinSort::Bool),
                    ApplicationRef::Builtin(BuiltinOperation::IntGreaterEqual),
                    vec![
                        token("left", BuiltinSort::Int, "0"),
                        token("right", BuiltinSort::Int, "0"),
                    ],
                ),
            )
        };
        let rhs = token("result", sort, if string_theory { "0" } else { "true" });
        let body = DefinitionTerm::rewrite(
            key("rewrite"),
            DefinitionSortRef::Builtin(sort),
            expression,
            rhs,
        )
        .unwrap();
        // Deliberately an authored transition: adaptation must keep it in the specification,
        // where the native proof-module check must still reject it.
        let rule = RuleSentence::new(
            key("rule"),
            LabelIdentity::new(
                LabelId::new(format!("{name}-rule")).unwrap(),
                format!("{name}.test"),
            )
            .unwrap(),
            SentenceKind::Transition,
            vec![],
            body,
        )
        .unwrap();
        DefinitionModule::new(
            key("module"),
            ModuleId::new(name).unwrap(),
            vec![main.clone()],
            vec![],
            vec![DefinitionSentence::Rule(rule)],
        )
        .into_spec()
    }

    fn definition() -> DefinitionIr {
        let base = smoke_definition();
        let mut modules = base.modules().to_vec();
        modules.push(spec("PROOF", base.main_module(), false));
        modules.push(spec("UNSELECTED", base.main_module(), true));
        DefinitionIr::new(base.main_module().clone(), modules).unwrap()
    }

    #[test]
    fn only_selected_spec_builtin_dependencies_enter_the_proof_definition_context() {
        let ir = definition();
        let ordinary = adapt_definition(&ir).unwrap();
        let main_imports = |definition: &crate::NativeDefinition| {
            definition
                .modules
                .iter()
                .find(|module| module.name == "SMOKE")
                .unwrap()
                .imports
                .iter()
                .map(|import| import.name.clone())
                .collect::<std::collections::BTreeSet<_>>()
        };
        assert!(!main_imports(&ordinary.definition).contains("INT"));
        let proof = crate::adapt_spec_definition(&ir, "PROOF").unwrap();
        let imports = main_imports(&proof.definition);
        assert!(imports.contains("INT"));
        assert!(!imports.contains("STRING"));
        assert!(
            !proof
                .definition
                .modules
                .iter()
                .any(|module| module.name == "UNSELECTED")
        );
        assert!(
            proof
                .definition
                .modules
                .iter()
                .find(|module| module.name == "PROOF")
                .unwrap()
                .local_sentences
                .iter()
                .all(|sentence| matches!(sentence.as_ref(), Sentence::Rule { .. }))
        );
    }

    #[test]
    fn a_specification_cannot_shadow_a_catalog_builtin_module() {
        let base = smoke_definition();
        let mut modules = base.modules().to_vec();
        modules.push(spec("INT", base.main_module(), false));
        let ir = DefinitionIr::new(base.main_module().clone(), modules).unwrap();
        let error = crate::compile_spec_definition_with_context_timed(
            &ir,
            "INT",
            CompileOptions {
                backend: Backend::Haskell,
                ..CompileOptions::default()
            },
            &mut krs_ir::measure::Timings::default(),
        )
        .unwrap_err();
        assert!(
            format!("{error:?}").contains("DuplicateModule"),
            "{error:?}"
        );
    }

    #[test]
    fn authored_rules_in_the_specification_are_still_rejected() {
        let ir = definition();
        let error = crate::compile_spec_definition_with_context_timed(
            &ir,
            "PROOF",
            CompileOptions {
                backend: Backend::Haskell,
                ..CompileOptions::default()
            },
            &mut krs_ir::measure::Timings::default(),
        )
        .unwrap_err();
        assert!(
            format!("{error:?}").contains("ProofModuleRule"),
            "{error:?}"
        );
    }
}
