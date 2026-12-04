use std::collections::{BTreeMap, BTreeSet};

use k_rust::{
    builtin::embedded,
    outer::{LoadOptions, ResolvedSource, load_structured, load_with_options},
};
use k_rust::{
    definition::{
        AttributeKey, Attributes, CheckMode, Definition, FlatImport, FlatModule, ProductionItem,
        Sentence,
    },
    diagnostic::DiagnosticCode,
    kast::{Label, Sort, Term},
    kompile::{CompilationBackend, CompileOptions, compile_loaded_definition},
    kore::parser::parse_definition,
    outer::{InputAddressing, LoadedDefinition, LoadedParts},
    provenance::{InputAddress, InputSpace},
};
use serde_json::json;

#[test]
fn reference_bracket_symbol_fixture_matches_k_parsed_json() {
    // reference: kompile test.k --backend haskell --emit-json
    let source = include_str!("../fixtures/reference/outer/bracket-symbol/test.k");
    let expected: serde_json::Value = serde_json::from_str(include_str!(
        "../fixtures/reference/outer/bracket-symbol/bracket-label.json"
    ))
    .unwrap();
    let parsed = k_rust::outer::parse("bracket-symbol.k", source).unwrap();
    let definition = k_rust::outer::lower(&parsed, "BRACKET-SYMBOL").unwrap();
    let actual = definition
        .main_module()
        .unwrap()
        .local_sentences
        .iter()
        .find_map(|sentence| match &**sentence {
            Sentence::Production { attributes, .. }
                if attributes.get_str("symbol") == Some("paren") =>
            {
                attributes.get("bracketLabel")
            }
            _ => None,
        })
        .expect("the reference bracket production should be lowered");

    assert_eq!(actual, &expected);
}

#[test]
fn hand_built_definition_conforms_to_the_complete_public_compiler_pipeline() {
    assert_compiles_on_both_backends(hand_built(structured_definition(false)), |artifacts| {
        assert!(artifacts.definition_kore.contains("SortExp"));
        assert_eq!(artifacts.macros_kore, "\n");
    });
}

#[test]
fn unsupported_existential_claim_names_its_structured_input_sentence() {
    let mut definition = structured_definition(false);
    let index = u32::try_from(definition.modules[0].local_sentences.len()).unwrap();
    definition.modules[0].local_sentences.push(
        Sentence::Claim {
            body: Term::Rewrite {
                left: Box::new(Term::Token {
                    token: "0".into(),
                    sort: Sort::new("Int"),
                }),
                right: Box::new(Term::variable("?X")),
            },
            requires: Term::Token {
                token: "true".into(),
                sort: Sort::new("Bool"),
            },
            ensures: Term::Token {
                token: "true".into(),
                sort: Sort::new("Bool"),
            },
            attributes: Attributes::default(),
        }
        .into(),
    );
    let loaded = load_structured(
        definition,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            excluded_module_attributes: vec![
                CompilationBackend::Llvm.excluded_module_attribute().into(),
            ],
            ..LoadOptions::default()
        },
    )
    .unwrap();
    let error = compile_loaded_definition(
        &loaded,
        CompileOptions {
            backend: CompilationBackend::Llvm,
            check_mode: CheckMode::Proof {
                definition_module: "MAIN".into(),
            },
            ..CompileOptions::default()
        },
    )
    .expect_err("an existential variable is unsupported by the concrete backend");
    let diagnostics = error
        .diagnostics
        .iter()
        .filter(|diagnostic| diagnostic.code == DiagnosticCode::UnsupportedExistentialVariable)
        .collect::<Vec<_>>();
    assert_eq!(diagnostics.len(), 1, "{error:#?}");
    assert_eq!(
        diagnostics[0].input_addresses,
        vec![InputAddress::new(InputSpace::Structured, "MAIN", index)]
    );

    assert_eq!(loaded.addressing(), InputAddressing::Structured);
    let compile_loaded = loaded.with_definition(loaded.definition().clone()).unwrap();
    assert_eq!(compile_loaded.addressing(), InputAddressing::Compile);
    let error = compile_loaded_definition(
        &compile_loaded,
        CompileOptions {
            backend: CompilationBackend::Llvm,
            check_mode: CheckMode::Proof {
                definition_module: "MAIN".into(),
            },
            ..CompileOptions::default()
        },
    )
    .expect_err("the re-resolved definition has the same unsupported claim");
    let diagnostic = error
        .diagnostics
        .iter()
        .find(|diagnostic| diagnostic.code == DiagnosticCode::UnsupportedExistentialVariable)
        .expect("the claim diagnostic survives compile restamping");
    assert_eq!(
        diagnostic.input_addresses,
        vec![InputAddress::new(InputSpace::Compile, "MAIN", index)]
    );
}

#[test]
fn structured_configuration_compiles_through_the_public_pipeline() {
    // A hand-built configuration is expanded only by a loader route.
    let loaded = load_structured(structured_definition(true), &LoadOptions::default())
        .unwrap_or_else(|error| panic!("structured loading failed: {error}"));
    assert_compiles_on_both_backends(loaded, |artifacts| {
        assert!(
            artifacts.definition_kore.contains("'-LT-'top'-GT-'"),
            "{}",
            artifacts.definition_kore
        );
        assert!(
            artifacts
                .definition_kore
                .contains("LblinitGeneratedTopCell"),
            "{}",
            artifacts.definition_kore
        );
        // The initializer's `$PGM` key is injected into `KItem` along a declared subsort.
        assert!(
            artifacts
                .definition_kore
                .contains("[subsort{SortKConfigVar{}, SortKItem{}}()]"),
            "{}",
            artifacts.definition_kore
        );
    });
}

// The configuration initializer looks `$PGM` up in the configuration map, whose keys are `KItem`s,
// so the lookup injects the `KConfigVar` token into `KItem`. A definition that does not declare
// `KConfigVar` below `KItem` has no such embedding, and the initializer is rejected as ill-sorted
// instead of being emitted with an injection outside the subsort order.
#[test]
fn structured_configuration_without_the_config_variable_subsort_is_rejected() {
    let mut definition = structured_definition(true);
    let declares_config_variable = |sentence: &Sentence| {
        match sentence {
        Sentence::SyntaxSort { sort, .. } => sort.name == "KConfigVar",
        Sentence::Production { items, .. } => items.iter().any(|item| {
            matches!(item, ProductionItem::NonTerminal { sort, .. } if sort.name == "KConfigVar")
        }),
        _ => false,
    }
    };
    definition.modules[0]
        .local_sentences
        .retain(|sentence| !declares_config_variable(sentence));
    // A hand-built configuration is expanded only by a loader route.
    let loaded = load_structured(definition, &LoadOptions::default())
        .unwrap_or_else(|error| panic!("structured loading failed: {error}"));

    for backend in [CompilationBackend::Rust, CompilationBackend::Llvm] {
        let error = compile_loaded_definition(
            &loaded,
            CompileOptions {
                backend,
                ..CompileOptions::default()
            },
        )
        .expect_err("the $PGM lookup has no KConfigVar-to-KItem embedding");
        assert_eq!(error.stage, "add sort injections", "{error}");
        assert!(
            error
                .message
                .contains("has sort KConfigVar, which is not a subsort of the sort KItem"),
            "{error}"
        );
    }
}

#[test]
fn load_structured_compiles_an_authored_instrs_configuration() {
    for backend in [CompilationBackend::Rust, CompilationBackend::Llvm] {
        let loaded = load_structured(
            structured_definition_with_configuration_cell("instrs"),
            &LoadOptions {
                implicit_sources: vec![embedded("prelude.md").unwrap()],
                excluded_module_attributes: vec![backend.excluded_module_attribute().into()],
                ..LoadOptions::default()
            },
        )
        .unwrap_or_else(|error| panic!("{backend} rejected structured loading: {error}"));

        assert!(loaded.definition().modules.iter().all(|module| {
            module.name != "DEFAULT-CONFIGURATION"
                && module
                    .imports
                    .iter()
                    .all(|import| import.name != "DEFAULT-CONFIGURATION")
        }));

        let artifacts = compile_loaded_definition(
            &loaded,
            CompileOptions {
                backend,
                ..CompileOptions::default()
            },
        )
        .unwrap_or_else(|error| panic!("{backend} rejected structured input: {error:#?}"));
        assert!(artifacts.definition_kore.contains("instrs"));
        assert!(!artifacts.definition_kore.contains("Lbl'-LT-'k'-GT-'"));
    }
}

/// (d) A structured definition without spans or labels: after configuration expansion and every
/// pass, each authored rule names its own structured address, and (c) two equal authored rules
/// keep both addresses under their one UNIQUE_ID.
#[test]
fn structured_rules_carry_their_structured_addresses_through_every_pass() {
    let mut definition = structured_definition_with_configuration_cell("k");
    let configuration_index = definition.modules[0]
        .local_sentences
        .iter()
        .position(|sentence| matches!(**sentence, Sentence::Configuration { .. }))
        .unwrap();
    let constant = |name: &str| Sentence::Production {
        label: Some(Label::new(name)),
        parameters: Vec::new(),
        sort: Sort::new("Exp"),
        items: vec![
            ProductionItem::Terminal(name.into()),
            ProductionItem::Terminal("(".into()),
            ProductionItem::Terminal(")".into()),
        ],
        attributes: Attributes::default(),
    };
    let rule = |name: &str| Sentence::Rule {
        body: Term::Rewrite {
            left: Box::new(Term::apply(name, Vec::new())),
            right: Box::new(Term::Token {
                token: "1".into(),
                sort: Sort::new("Int"),
            }),
        },
        requires: truth(),
        ensures: truth(),
        attributes: Attributes::default(),
    };
    let main = &mut definition.modules[0].local_sentences;
    main.extend(
        [
            constant("a"),
            constant("b"),
            rule("a"),
            rule("b"),
            rule("a"),
        ]
        .map(std::sync::Arc::new),
    );
    let first = u32::try_from(main.len() - 3).unwrap();
    let address = |index| InputAddress::new(InputSpace::Structured, "MAIN", index);
    let configuration = address(u32::try_from(configuration_index).unwrap());
    let (a_first, b, a_second) = (address(first), address(first + 1), address(first + 2));

    let loaded = load_structured(
        definition,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            ..LoadOptions::default()
        },
    )
    .unwrap_or_else(|error| panic!("structured loading failed: {error}"));
    let artifacts = compile_loaded_definition(&loaded, CompileOptions::default())
        .unwrap_or_else(|error| panic!("structured compilation failed: {error:#?}"));

    let authored = [a_first.clone(), b.clone(), a_second.clone()];
    let mut ids = BTreeMap::<InputAddress, Vec<String>>::new();
    let mut a_addresses = Vec::new();
    for module in &artifacts.execution_definition.modules {
        for sentence in &module.local_sentences {
            let Sentence::Rule { attributes, .. } = &**sentence else {
                continue;
            };
            let addresses = attributes.input_addresses();
            if !addresses.iter().any(|address| authored.contains(address)) {
                continue;
            }
            assert!(
                addresses.iter().all(|address| authored.contains(address)),
                "an authored rule names another sentence: {addresses:?}"
            );
            if addresses.contains(&b) {
                assert_eq!(addresses, std::slice::from_ref(&b));
            } else {
                a_addresses.extend(addresses.iter().cloned());
            }
            for address in addresses {
                ids.entry(address.clone())
                    .or_default()
                    .push(attributes.string(AttributeKey::UniqueId).unwrap().into());
            }
        }
    }
    assert_eq!(a_addresses, [a_first.clone(), a_second.clone()]);
    assert_eq!(ids[&b].len(), 1);
    let a_ids = ids[&a_first]
        .iter()
        .chain(&ids[&a_second])
        .collect::<BTreeSet<_>>();
    assert_eq!(a_ids.len(), 1, "equal rules share one UNIQUE_ID");
    assert!(!a_ids.contains(&ids[&b][0]));
    let a_id = a_ids.into_iter().next().unwrap();
    let a_provenance = &artifacts.sentence_provenance[a_id.as_str()];
    assert_eq!(
        a_provenance.input_addresses,
        [a_first.clone(), a_second.clone()]
    );
    assert_eq!(
        a_provenance.input_sentence_kinds[&a_first],
        k_rust::provenance::InputSentenceKind::Rule
    );
    assert_eq!(
        a_provenance.input_sentence_kinds[&a_second],
        k_rust::provenance::InputSentenceKind::Rule
    );
    let b_provenance = &artifacts.sentence_provenance[&ids[&b][0]];
    assert_eq!(b_provenance.input_addresses, std::slice::from_ref(&b));
    assert_eq!(
        b_provenance.input_sentence_kinds[&b],
        k_rust::provenance::InputSentenceKind::Rule
    );
    assert!(artifacts.sentence_provenance.values().any(|provenance| {
        provenance.input_sentence_kinds.get(&configuration)
            == Some(&k_rust::provenance::InputSentenceKind::Configuration)
    }));
}

/// Review round 1: structured addresses are trusted only in the loaded definition
/// `load_structured` returned. Relinked with a rebuilt resolution after its rules were
/// rearranged, every sentence is addressed by its position in the definition being compiled.
#[test]
fn rearranged_structured_input_is_addressed_in_the_compiled_definition() {
    let mut definition = structured_definition_with_configuration_cell("k");
    let constant = |name: &str| Sentence::Production {
        label: Some(Label::new(name)),
        parameters: Vec::new(),
        sort: Sort::new("Exp"),
        items: vec![
            ProductionItem::Terminal(name.into()),
            ProductionItem::Terminal("(".into()),
            ProductionItem::Terminal(")".into()),
        ],
        attributes: Attributes::default(),
    };
    let rule = |name: &str, value: &str| Sentence::Rule {
        body: Term::Rewrite {
            left: Box::new(Term::apply(name, Vec::new())),
            right: Box::new(Term::Token {
                token: value.into(),
                sort: Sort::new("Int"),
            }),
        },
        requires: truth(),
        ensures: truth(),
        attributes: Attributes::default(),
    };
    definition.modules[0].local_sentences.extend(
        [constant("a"), constant("b"), rule("a", "1"), rule("b", "2")].map(std::sync::Arc::new),
    );
    let loaded = load_structured(
        definition,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            ..LoadOptions::default()
        },
    )
    .unwrap_or_else(|error| panic!("structured loading failed: {error}"));
    let mut rearranged = loaded.definition().clone();
    let main = rearranged
        .modules
        .iter_mut()
        .find(|module| module.name == "MAIN")
        .unwrap();
    let rules = main
        .local_sentences
        .iter()
        .enumerate()
        .filter(|(_, sentence)| matches!(&***sentence, Sentence::Rule { .. }))
        .filter(|(_, sentence)| {
            sentence
                .attributes()
                .input_addresses()
                .iter()
                .all(|address| address.input == InputSpace::Structured)
        })
        .map(|(index, _)| index)
        .collect::<Vec<_>>();
    let [.., first, second] = rules.as_slice() else {
        panic!("expected the two authored rules: {rules:?}");
    };
    main.local_sentences.swap(*first, *second);
    let authored = [*first, *second]
        .map(|index| InputAddress::new(InputSpace::Compile, "MAIN", u32::try_from(index).unwrap()));
    let relinked = loaded.with_definition(rearranged).unwrap();
    let artifacts = compile_loaded_definition(&relinked, CompileOptions::default())
        .unwrap_or_else(|error| panic!("relinked compilation failed: {error:#?}"));
    for module in &artifacts.execution_definition.modules {
        for sentence in &module.local_sentences {
            assert!(
                sentence
                    .attributes()
                    .input_addresses()
                    .iter()
                    .all(|address| address.input == InputSpace::Compile),
                "{sentence:?}"
            );
        }
    }
    for address in authored {
        let carriers = artifacts
            .execution_definition
            .modules
            .iter()
            .flat_map(|module| &module.local_sentences)
            .filter(|sentence| sentence.attributes().input_addresses().contains(&address))
            .collect::<Vec<_>>();
        assert!(
            matches!(carriers.as_slice(), [rule] if matches!(&***rule, Sentence::Rule { .. })),
            "{address:?}: {carriers:?}"
        );
    }
}

fn truth() -> Term {
    Term::Token {
        token: "true".into(),
        sort: Sort::new("Bool"),
    }
}

/// `syntax Int ::= "<name>(" <Collection> "," <Key> ")" [function, symbol(<name>)]`
fn collection_function(name: &str, collection: &str, key: &str) -> Sentence {
    Sentence::Production {
        label: Some(Label::new(name)),
        parameters: Vec::new(),
        sort: Sort::new("Int"),
        items: vec![
            ProductionItem::Terminal(format!("{name}(")),
            ProductionItem::NonTerminal {
                sort: Sort::new(collection),
                name: None,
            },
            ProductionItem::Terminal(",".into()),
            ProductionItem::NonTerminal {
                sort: Sort::new(key),
                name: None,
            },
            ProductionItem::Terminal(")".into()),
        ],
        attributes: Attributes::new(BTreeMap::from([("function".into(), json!(""))])),
    }
}

/// `rule <name>(C, K) => <read>(<lookup>(C, K))`, where `read` is `project:Int` (the projection
/// `{C[K]}:>Int`) or `#SemanticCastToInt` (the cast `C[K]:Int`).
fn lookup_equation(read: &str, name: &str, lookup: &str, collection: &str, key: &str) -> Sentence {
    let variable = |name: &str, sort: &str| Term::Variable {
        name: name.into(),
        sort: Some(Sort::new(sort)),
    };
    let arguments = || vec![variable("C", collection), variable("K", key)];
    Sentence::Rule {
        body: Term::Rewrite {
            left: Box::new(Term::apply(name, arguments())),
            right: Box::new(Term::apply(read, vec![Term::apply(lookup, arguments())])),
        },
        requires: truth(),
        ensures: truth(),
        attributes: Attributes::default(),
    }
}

/// The patterns of the equation axioms whose left side applies `name`.
fn equation_patterns(definition_kore: &str, name: &str) -> Vec<String> {
    let head = format!("\\equals{{SortInt{{}}, R}}(Lbl{name}{{}}(");
    parse_definition(definition_kore)
        .unwrap()
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            k_rust::kore::ast::Sentence::Axiom { pattern, .. } => {
                Some(k_rust::kore::printer::Printer::pretty(usize::MAX).print_pattern(pattern))
            }
            _ => None,
        })
        .filter(|pattern| pattern.contains(&head))
        .collect()
}

#[test]
// A lookup gives a `KItem`, which may be no `Int`. Its projection to `Int` is a function
// application inside the equation of `f`; the semantic cast `C[K]:Int`, which computes nothing,
// is rejected, as source text rejects it.
fn a_projection_equation_is_an_equation_of_its_function_and_a_cast_is_rejected() {
    for (name, lookup, collection, key) in [
        ("f", "List:get", "List", "Int"),
        ("g", "Map:lookup", "Map", "KItem"),
    ] {
        let lookup_production = Sentence::Production {
            label: Some(Label::new(lookup)),
            parameters: Vec::new(),
            sort: Sort::new("KItem"),
            items: vec![
                ProductionItem::NonTerminal {
                    sort: Sort::new(collection),
                    name: None,
                },
                ProductionItem::Terminal("[".into()),
                ProductionItem::NonTerminal {
                    sort: Sort::new(key),
                    name: None,
                },
                ProductionItem::Terminal("]".into()),
            ],
            attributes: Attributes::new(BTreeMap::from([("function".into(), json!(""))])),
        };
        let definition = |read: &str| Definition {
            main_module: "MAIN".into(),
            modules: vec![FlatModule {
                name: "MAIN".into(),
                imports: Vec::new(),
                local_sentences: vec![
                    Sentence::Production {
                        label: None,
                        parameters: Vec::new(),
                        sort: Sort::new("Int"),
                        items: vec![ProductionItem::regex("[0-9]+")],
                        attributes: Attributes::new(BTreeMap::from([("token".into(), json!(""))])),
                    },
                    Sentence::SyntaxSort {
                        parameters: Vec::new(),
                        sort: Sort::new(collection),
                        attributes: Attributes::default(),
                    },
                    lookup_production.clone(),
                    collection_function(name, collection, key),
                    lookup_equation(read, name, lookup, collection, key),
                ]
                .into_iter()
                .map(std::sync::Arc::new)
                .collect(),
                attributes: Attributes::default(),
            }],
            attributes: Attributes::default(),
        };
        assert_compiles_on_both_backends(hand_built(definition("project:Int")), |artifacts| {
            let equations = equation_patterns(&artifacts.definition_kore, name);
            assert_eq!(equations.len(), 1, "{equations:#?}");
            assert!(
                equations[0].contains("\\and{SortInt{}}(Lblproject'Coln'Int{}("),
                "{}",
                equations[0]
            );
        });
        let cast = hand_built(definition("#SemanticCastToInt"));
        for backend in [CompilationBackend::Rust, CompilationBackend::Llvm] {
            let error = compile_loaded_definition(
                &cast,
                CompileOptions {
                    backend,
                    ..CompileOptions::default()
                },
            )
            .expect_err("a cast below its operand's sort is rejected");
            assert!(
                error.stage == "add sort injections"
                    && error
                        .message
                        .contains("to sort Int lies strictly below its sort KItem"),
                "{backend} {lookup}: {error}"
            );
        }
    }
}

/// A structured projection equation of `name` over `lookup` emits the equation the source
/// projection cast `source_rule` emits, on `backend`.
fn assert_projection_equation_matches_the_source_projection_cast(
    backend: CompilationBackend,
    (name, lookup, collection, key, source_rule): (&str, &str, &str, &str, &str),
) {
    let options = LoadOptions {
        implicit_sources: vec![embedded("prelude.md").unwrap()],
        excluded_module_attributes: vec![backend.excluded_module_attribute().into()],
        ..LoadOptions::default()
    };
    let compile_options = || CompileOptions {
        backend,
        ..CompileOptions::default()
    };
    let structured = load_structured(
        Definition {
            main_module: "MAIN".into(),
            modules: vec![FlatModule {
                name: "MAIN".into(),
                imports: vec![k_rust::definition::FlatImport {
                    name: "DOMAINS".into(),
                    public: true,
                }],
                local_sentences: vec![
                    collection_function(name, collection, key),
                    lookup_equation("project:Int", name, lookup, collection, key),
                ]
                .into_iter()
                .map(std::sync::Arc::new)
                .collect(),
                attributes: Attributes::default(),
            }],
            attributes: Attributes::default(),
        },
        &options,
    )
    .unwrap_or_else(|error| panic!("{backend} rejected structured loading: {error}"));
    let structured = compile_loaded_definition(&structured, compile_options())
        .unwrap_or_else(|error| panic!("{backend} rejected {lookup}: {error}"));

    let source = format!(
        "module MAIN\n  imports DOMAINS\n  syntax Int ::= \"{name}(\" {collection} \",\" {key} \")\" [function, symbol({name})]\n  {source_rule}\nendmodule\n"
    );
    let mut resolver = |_: &str, required: &str| {
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let from_source = load_with_options(
        ResolvedSource::new("source.k", &source),
        "MAIN",
        &mut resolver,
        &options,
    )
    .unwrap_or_else(|error| panic!("{backend} rejected source loading: {error}"));
    let from_source = compile_loaded_definition(&from_source, compile_options())
        .unwrap_or_else(|error| panic!("{backend} rejected {source_rule}: {error}"));

    let structured = equation_patterns(&structured.definition_kore, name);
    let from_source = equation_patterns(&from_source.definition_kore, name);
    assert_eq!(structured.len(), 1, "{backend} {lookup}: {structured:#?}");
    assert_eq!(structured, from_source, "{backend} {lookup}");
}

/// One test per lookup and backend.
mod load_structured_projection_equation_matches_the_source_projection_cast {
    use super::{
        CompilationBackend, assert_projection_equation_matches_the_source_projection_cast,
    };

    const LIST_GET: (&str, &str, &str, &str, &str) = (
        "f",
        "List:get",
        "List",
        "Int",
        "rule f(C, K) => {C[K]}:>Int",
    );
    const MAP_LOOKUP: (&str, &str, &str, &str, &str) = (
        "g",
        "Map:lookup",
        "Map",
        "KItem",
        "rule g(C, K) => {C[K]}:>Int",
    );

    #[test]
    fn list_get_rust() {
        assert_projection_equation_matches_the_source_projection_cast(
            CompilationBackend::Rust,
            LIST_GET,
        );
    }

    #[test]
    fn list_get_llvm() {
        assert_projection_equation_matches_the_source_projection_cast(
            CompilationBackend::Llvm,
            LIST_GET,
        );
    }

    #[test]
    fn map_lookup_rust() {
        assert_projection_equation_matches_the_source_projection_cast(
            CompilationBackend::Rust,
            MAP_LOOKUP,
        );
    }

    #[test]
    fn map_lookup_llvm() {
        assert_projection_equation_matches_the_source_projection_cast(
            CompilationBackend::Llvm,
            MAP_LOOKUP,
        );
    }
}

#[test]
fn a_labelled_token_production_is_not_a_constructor_and_the_definition_loads() {
    // A `token` production's terms are domain values of its sort, so its symbol must not claim a
    // term-algebra element distinct from them: no `constructor` attribute and no no-confusion
    // axiom, whether or not the sort is hooked.
    for hooked in [false, true] {
        assert_compiles_on_both_backends(
            hand_built(labelled_token_definition(hooked)),
            |artifacts| {
                let declaration = artifacts
                    .definition_kore
                    .lines()
                    .find(|line| line.contains("symbol LblstrLit{}()"))
                    .unwrap_or_else(|| {
                        panic!("hooked={hooked}: the labelled token symbol is declared")
                    });
                assert!(declaration.contains("token{}()"), "{declaration}");
                assert!(!declaration.contains("constructor{}()"), "{declaration}");
                // No-confusion axioms are the `\not` (distinct heads) and `\implies` (injectivity)
                // axioms carrying the `constructor` marker.
                for axiom in artifacts.definition_kore.split("axiom{").skip(1) {
                    let no_confusion = axiom.contains("constructor{}()")
                        && (axiom.contains("\\not{") || axiom.contains("\\implies{"));
                    assert!(
                        !(no_confusion
                            && (axiom.contains("LblstrLit") || axiom.contains("LblidLit"))),
                        "hooked={hooked}: a no-confusion axiom mentions a token symbol: axiom{{{axiom}"
                    );
                }
                let parsed = parse_definition(&artifacts.definition_kore).unwrap();
                k_rust_backend::definition::BackendDefinition::internalize(&parsed, "MAIN")
                    .unwrap_or_else(|error| {
                        panic!("hooked={hooked}: backend load failed: {error}")
                    });
            },
        );
    }
}

fn labelled_token_definition(hooked: bool) -> Definition {
    let mut local_sentences = Vec::new();
    if hooked {
        local_sentences.push(Sentence::SyntaxSort {
            parameters: Vec::new(),
            sort: Sort::new("Str"),
            attributes: Attributes::new(BTreeMap::from([("hook".into(), json!("STRING.String"))])),
        });
    }
    // Two labelled token productions on one sort: were they constructors, their pair would get a
    // no-confusion axiom.
    for (label, regex) in [("strLit", "[a-z]+"), ("idLit", "[A-Z]+")] {
        local_sentences.push(Sentence::Production {
            label: Some(Label::new(label)),
            parameters: Vec::new(),
            sort: Sort::new("Str"),
            items: vec![ProductionItem::regex(regex)],
            attributes: Attributes::new(BTreeMap::from([("token".into(), json!(""))])),
        });
    }
    local_sentences.push(Sentence::Production {
        label: Some(Label::new("wrap")),
        parameters: Vec::new(),
        sort: Sort::new("Exp"),
        items: vec![
            ProductionItem::Terminal("wrap(".into()),
            ProductionItem::NonTerminal {
                sort: Sort::new("Str"),
                name: None,
            },
            ProductionItem::Terminal(")".into()),
        ],
        attributes: Attributes::default(),
    });
    Definition {
        main_module: "MAIN".into(),
        modules: vec![FlatModule {
            name: "MAIN".into(),
            imports: Vec::new(),
            local_sentences: local_sentences
                .into_iter()
                .map(std::sync::Arc::new)
                .collect(),
            attributes: Attributes::default(),
        }],
        attributes: Attributes::default(),
    }
}

/// A bracket's `label` names its syntax-module symbol and the tag its priority and associativity groups use, so a structured bracket labelled `paren` without a `symbol` attribute is declared with the relations that name `paren`, as the source form `[bracket, symbol(paren)]` is.
#[test]
fn structured_labelled_bracket_declares_its_syntax_relations() {
    let mut definition = structured_definition(false);
    let exp = || ProductionItem::NonTerminal {
        sort: Sort::new("Exp"),
        name: None,
    };
    let sentences = &mut definition.modules[0].local_sentences;
    sentences.push(std::sync::Arc::new(Sentence::Production {
        label: Some(Label::new("paren")),
        parameters: Vec::new(),
        sort: Sort::new("Exp"),
        items: vec![
            ProductionItem::Terminal("(".into()),
            exp(),
            ProductionItem::Terminal(")".into()),
        ],
        attributes: Attributes::new(BTreeMap::from([
            ("bracket".into(), json!("")),
            ("format".into(), json!("%1 %2 %3")),
        ])),
    }));
    sentences.push(std::sync::Arc::new(Sentence::Production {
        label: Some(Label::new("plus")),
        parameters: Vec::new(),
        sort: Sort::new("Exp"),
        items: vec![exp(), ProductionItem::Terminal("+".into()), exp()],
        attributes: Attributes::default(),
    }));
    sentences.push(std::sync::Arc::new(Sentence::SyntaxPriority {
        priorities: vec![vec!["paren".into()], vec!["plus".into()]],
        attributes: Attributes::default(),
    }));

    for backend in [CompilationBackend::Rust, CompilationBackend::Llvm] {
        let loaded = load_structured(
            definition.clone(),
            &LoadOptions {
                implicit_sources: vec![embedded("prelude.md").unwrap()],
                excluded_module_attributes: vec![backend.excluded_module_attribute().into()],
                ..LoadOptions::default()
            },
        )
        .unwrap_or_else(|error| panic!("{backend} rejected structured loading: {error}"));
        let artifacts = compile_loaded_definition(
            &loaded,
            CompileOptions {
                backend,
                ..CompileOptions::default()
            },
        )
        .unwrap_or_else(|error| panic!("{backend} rejected structured input: {error:#?}"));

        let syntax = &artifacts.syntax_definition_kore;
        let declaration = syntax
            .find("symbol Lblparen{}(")
            .map(|start| {
                let rest = &syntax[start..];
                &rest[..rest
                    .find("\n  ]")
                    .expect("the declaration's attributes close")]
            })
            .unwrap_or_else(|| {
                panic!(
                    "{backend}: `paren` is not declared in the syntax module:\n{}",
                    syntax
                )
            });
        for attribute in ["bracket{}()", "format{}(", "left{}(", "right{}("] {
            assert!(
                declaration.contains(attribute),
                "{backend}: missing `{attribute}` in {declaration}"
            );
        }
        assert!(
            declaration.contains("priorities{}(Lblplus{}())"),
            "{backend}: `paren` does not carry its priority over `plus`: {declaration}"
        );
    }
}

/// A structured definition importing prelude modules loads through `load_structured` and
/// compiles on both backends to the same `definition.kore` in either build. The snapshot is the
/// digest of each backend's `definition.kore`, recorded by the z3-inference build and asserted
/// by the portable build.
#[test]
fn structured_definition_importing_the_prelude_compiles_to_the_same_kore_in_both_builds() {
    let mut definition = structured_definition(false);
    definition.modules[0].imports = ["INT", "BOOL", "MAP", "LIST", "SET"]
        .into_iter()
        .map(|name| FlatImport {
            name: name.into(),
            public: false,
        })
        .collect();
    for backend in [CompilationBackend::Rust, CompilationBackend::Llvm] {
        let excluded = backend.excluded_module_attribute();
        let loaded = load_structured(
            definition.clone(),
            &LoadOptions {
                implicit_sources: vec![embedded("prelude.md").unwrap()],
                excluded_module_attributes: vec![excluded.into()],
                ..LoadOptions::default()
            },
        )
        .unwrap_or_else(|error| panic!("{backend} rejected structured loading: {error}"));
        let artifacts = compile_loaded_definition(
            &loaded,
            CompileOptions {
                backend,
                ..CompileOptions::default()
            },
        )
        .unwrap_or_else(|error| panic!("{backend} rejected structured input: {error:#?}"));
        assert!(parse_definition(&artifacts.definition_kore).is_ok());
        let digest = artifact_digest(
            &format!("structured-prelude-{backend}.kore"),
            &artifacts.definition_kore,
        );
        insta::with_settings!({
            description => format!(
                "definition.kore of a structured MAIN importing INT, BOOL, MAP, LIST, SET with the embedded prelude, {backend} backend ({excluded} excluded)"
            ),
            omit_expression => true,
            prepend_module_to_snapshot => true,
            snapshot_suffix => backend.to_string(),
        }, {
            insta::assert_debug_snapshot!("structured_prelude_definition_kore", digest);
        });
    }
}

/// The size and SHA-256 of a large artifact. The artifact itself is written under the test
/// binary's temporary directory, where a mismatch can be diffed against the other build's copy.
#[derive(Debug)]
#[allow(dead_code)]
struct ArtifactDigest {
    bytes: usize,
    sha256: String,
}

fn artifact_digest(name: &str, text: &str) -> ArtifactDigest {
    use sha2::Digest;
    // A rerun under a type-inference mode writes its own copy.
    let mode = std::env::var("KRUST_TYPE_INFERENCE_MODE").map_or(String::new(), |mode| mode + "-");
    let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(mode + name);
    std::fs::write(&path, text).unwrap();
    eprintln!("{name}: {}", path.display());
    ArtifactDigest {
        bytes: text.len(),
        sha256: sha2::Sha256::digest(text.as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect(),
    }
}

/// `definition`, which has no configuration, as a loaded definition with no source files.
fn hand_built(definition: Definition) -> LoadedDefinition {
    LoadedDefinition::from_loaded_parts(LoadedParts {
        files: Vec::new(),
        source_table: Default::default(),
        definition,
        diagnostics: Vec::new(),
    })
    .unwrap_or_else(|error| panic!("the hand-built definition is at the loaded stage: {error}"))
}

fn assert_compiles_on_both_backends(
    loaded: LoadedDefinition,
    assert_artifacts: impl Fn(&k_rust::kompile::CompiledKoreArtifacts),
) {
    for backend in [CompilationBackend::Rust, CompilationBackend::Llvm] {
        let artifacts = compile_loaded_definition(
            &loaded,
            CompileOptions {
                backend,
                ..CompileOptions::default()
            },
        )
        .unwrap_or_else(|error| panic!("{backend} rejected structured input: {error:#?}"));

        assert!(parse_definition(&artifacts.definition_kore).is_ok());
        assert!(parse_definition(&artifacts.syntax_definition_kore).is_ok());
        assert_artifacts(&artifacts);
    }
}

/// A label parameter on a structured configuration is rejected by `load_structured` itself,
/// on the caller's configuration sentence: expansion recognizes the cell wrapper by name and
/// would replace a `#configCell{Nat}` before compilation could see it, and a parameter on the
/// content would move into a generated initializer rule.
#[test]
fn structured_configuration_label_parameters_are_rejected_on_the_callers_sentence() {
    use k_rust::kompile::SortInjectionError;
    use k_rust::outer::LoadError;
    let configuration_index = |definition: &Definition| {
        definition.modules[0]
            .local_sentences
            .iter()
            .position(|sentence| matches!(&**sentence, Sentence::Configuration { .. }))
            .unwrap()
    };
    for (label, parameters) in [("#configCell", "Nat"), ("#SemanticCastToExp", "Int")] {
        let mut definition = structured_definition(true);
        let index = configuration_index(&definition);
        let Sentence::Configuration { body, .. } =
            k_rust::definition::sentence_mut(&mut definition.modules[0].local_sentences[index])
        else {
            unreachable!()
        };
        fn write(term: &mut Term, label: &str, parameters: &str) {
            if let Term::Apply {
                label: applied,
                arguments,
            } = term
            {
                if applied.name == label {
                    applied.parameters = vec![Sort::new(parameters)];
                }
                for argument in arguments {
                    write(argument, label, parameters);
                }
            }
        }
        write(body, label, parameters);
        let error = load_structured(definition, &LoadOptions::default())
            .expect_err("a written label parameter is rejected");
        let LoadError::LabelParameters(SortInjectionError::Sentence {
            module,
            sentence,
            error,
            ..
        }) = &error
        else {
            panic!("{label}: {error}")
        };
        assert_eq!((module.as_str(), *sentence), ("MAIN", index), "{error}");
        assert_eq!(
            **error,
            SortInjectionError::LabelParameters {
                label: label.to_owned(),
                parameters: vec![Sort::new(parameters)],
            }
        );
    }
}

fn structured_definition(with_configuration: bool) -> Definition {
    structured_definition_with_optional_configuration_cell(
        with_configuration.then_some("top"),
        with_configuration,
    )
}

fn structured_definition_with_configuration_cell(cell: &str) -> Definition {
    structured_definition_with_optional_configuration_cell(Some(cell), false)
}

fn structured_definition_with_optional_configuration_cell(
    configuration_cell: Option<&str>,
    declare_map_lookup: bool,
) -> Definition {
    let mut local_sentences = vec![
        Sentence::Production {
            label: None,
            parameters: Vec::new(),
            sort: Sort::new("Int"),
            items: vec![ProductionItem::regex("[0-9]+")],
            attributes: Attributes::new(BTreeMap::from([("token".into(), json!(""))])),
        },
        Sentence::Production {
            label: None,
            parameters: Vec::new(),
            sort: Sort::new("Exp"),
            items: vec![ProductionItem::NonTerminal {
                sort: Sort::new("Int"),
                name: None,
            }],
            attributes: Attributes::default(),
        },
    ];
    if declare_map_lookup {
        // Configuration initializers read their variables from the configuration map, keyed by
        // the configuration variable as a `KItem`. Structured callers currently supply that
        // builtin closure themselves; these minimal declarations (the `KConfigVar` sort below
        // `KItem`, `Map`, and `Map:lookup`) are the only prelude contract this fixture needs.
        local_sentences.push(Sentence::SyntaxSort {
            parameters: Vec::new(),
            sort: Sort::new("KConfigVar"),
            attributes: Attributes::new(BTreeMap::from([("token".into(), json!(""))])),
        });
        local_sentences.push(Sentence::Production {
            label: None,
            parameters: Vec::new(),
            sort: Sort::new("KItem"),
            items: vec![ProductionItem::NonTerminal {
                sort: Sort::new("KConfigVar"),
                name: None,
            }],
            attributes: Attributes::default(),
        });
        local_sentences.push(Sentence::SyntaxSort {
            parameters: Vec::new(),
            sort: Sort::new("Map"),
            attributes: Attributes::default(),
        });
        local_sentences.push(Sentence::Production {
            label: Some(Label::new("Map:lookup")),
            parameters: Vec::new(),
            sort: Sort::new("KItem"),
            items: vec![
                ProductionItem::NonTerminal {
                    sort: Sort::new("Map"),
                    name: None,
                },
                ProductionItem::NonTerminal {
                    sort: Sort::new("KItem"),
                    name: None,
                },
            ],
            attributes: Attributes::new(BTreeMap::from([("function".into(), json!(""))])),
        });
    }
    if let Some(configuration_cell) = configuration_cell {
        local_sentences.push(Sentence::Configuration {
            body: config_cell(
                configuration_cell,
                Term::apply(
                    "#SemanticCastToExp",
                    vec![Term::Token {
                        token: "$PGM".into(),
                        sort: Sort::new("KConfigVar"),
                    }],
                ),
            ),
            ensures: Term::Token {
                token: "true".into(),
                sort: Sort::new("Bool"),
            },
            attributes: Attributes::default(),
        });
    }

    Definition {
        main_module: "MAIN".into(),
        modules: vec![FlatModule {
            name: "MAIN".into(),
            imports: Vec::new(),
            local_sentences: local_sentences
                .into_iter()
                .map(std::sync::Arc::new)
                .collect(),
            attributes: Attributes::default(),
        }],
        attributes: Attributes::default(),
    }
}

fn config_cell(name: &str, contents: Term) -> Term {
    let cell_name = || Term::Token {
        token: name.into(),
        sort: Sort::new("#CellName"),
    };
    Term::apply(
        "#configCell",
        vec![
            cell_name(),
            Term::apply("#cellPropertyListTerminator", vec![]),
            contents,
            cell_name(),
        ],
    )
}

// A bracket production only groups program text: the parsers erase it before a term exists, so
// its label names the syntax-module symbol and the priority tag, never a semantic symbol.

#[test]
fn structured_labelled_bracket_is_declared_only_in_the_syntax_module() {
    let loaded = load_structured(
        labelled_bracket_structured_definition(),
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            ..LoadOptions::default()
        },
    )
    .unwrap_or_else(|error| panic!("load_structured rejected the definition: {error}"));
    assert_labelled_bracket_is_syntax_only(&loaded);
}

#[test]
fn source_labelled_bracket_is_declared_only_in_the_syntax_module() {
    assert_labelled_bracket_is_syntax_only(&loaded_source(LABELLED_BRACKET_SOURCE));
}

#[test]
fn labelled_bracket_stays_out_of_the_backend_constructor_domain() {
    use k_rust_backend::{
        definition::BackendDefinition,
        rule::Predicate,
        simplify::{SimplificationOptions, simplify_predicates_with_solver},
        smt::NoSolver,
        term::{Sort as BackendSort, Term as BackendTerm, Variable},
    };

    let artifacts = compile_loaded_definition(
        &loaded_source(LABELLED_BRACKET_SOURCE),
        CompileOptions::default(),
    )
    .expect("the definition should compile");
    // The named field generates no projection through the bracket either.
    assert!(
        !artifacts.definition_kore.contains("Lblshade"),
        "definition.kore mentions the bracket symbol:\n{}",
        artifacts.definition_kore
    );
    let syntax = parse_definition(&artifacts.definition_kore).expect("definition.kore parses");
    let definition =
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition.kore internalizes");
    let color = BackendTerm::variable(Variable::new("X", BackendSort::simple("SortColor")));
    let excluded = |name: &str| {
        let constructor = definition
            .admit_unverified(
                &k_rust::kore::parser::parse_pattern(&format!("Lbl{name}{{}}()")).unwrap(),
                &[],
            )
            .internalize_term()
            .unwrap();
        Predicate::Not(std::sync::Arc::new(Predicate::Equals(
            color.clone(),
            constructor,
        )))
    };

    // `red` and `blue` are every term of `Color`; the bracket `shade` adds none.
    let simplified = simplify_predicates_with_solver(
        &definition,
        &[excluded("red"), excluded("blue")],
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("no stop is armed")
    .expect("the exclusions should simplify");
    assert_eq!(simplified, vec![Predicate::False]);
    let simplified = simplify_predicates_with_solver(
        &definition,
        &[excluded("red")],
        &[],
        SimplificationOptions::default(),
        &NoSolver,
    )
    .expect("no stop is armed")
    .expect("the exclusion should simplify");
    assert_ne!(simplified, vec![Predicate::False]);
}

const LABELLED_BRACKET_SOURCE: &str = r#"
module MAIN
  syntax Int ::= r"[0-9]+" [token]
  syntax Exp ::= Int
               | "(" Exp ")" [bracket, symbol(paren)]
               > Exp "*" Exp [symbol(mul), left]
               > Exp "+" Exp [symbol(plus), left]
  syntax Color ::= "red" [symbol(red)]
                 | "blue" [symbol(blue)]
                 | "[" inner: Color "]" [bracket, symbol(shade)]
endmodule
"#;

fn loaded_source(source: &str) -> LoadedDefinition {
    let parsed = k_rust::outer::parse("labelled-bracket.k", source).expect("source parses");
    let definition = k_rust::outer::lower(&parsed, "MAIN").expect("source lowers");
    hand_built(definition)
}

/// The production shape a structured client sends for a bracket: a label plus `bracket`.
fn labelled_bracket_structured_definition() -> Definition {
    let production = |label: Option<&str>, sort: &str, items, attributes: &[(&str, &str)]| {
        std::sync::Arc::new(Sentence::Production {
            label: label.map(Label::new),
            parameters: Vec::new(),
            sort: Sort::new(sort),
            items,
            attributes: Attributes::new(
                attributes
                    .iter()
                    .map(|(key, value)| ((*key).to_owned(), json!(value)))
                    .collect(),
            ),
        })
    };
    let exp = || ProductionItem::NonTerminal {
        sort: Sort::new("Exp"),
        name: None,
    };
    let terminal = |text: &str| ProductionItem::Terminal(text.into());
    Definition {
        main_module: "MAIN".into(),
        modules: vec![FlatModule {
            name: "MAIN".into(),
            imports: Vec::new(),
            local_sentences: vec![
                production(
                    None,
                    "Int",
                    vec![ProductionItem::regex("[0-9]+")],
                    &[("token", "")],
                ),
                production(
                    None,
                    "Exp",
                    vec![ProductionItem::NonTerminal {
                        sort: Sort::new("Int"),
                        name: None,
                    }],
                    &[],
                ),
                production(
                    Some("paren"),
                    "Exp",
                    vec![terminal("("), exp(), terminal(")")],
                    &[("bracket", ""), ("format", "%1%2%3")],
                ),
                production(
                    Some("plus"),
                    "Exp",
                    vec![exp(), terminal("+"), exp()],
                    &[("left", "")],
                ),
                production(
                    Some("mul"),
                    "Exp",
                    vec![exp(), terminal("*"), exp()],
                    &[("left", "")],
                ),
                std::sync::Arc::new(Sentence::SyntaxPriority {
                    priorities: vec![vec!["mul".into()], vec!["plus".into()]],
                    attributes: Attributes::default(),
                }),
            ],
            attributes: Attributes::default(),
        }],
        attributes: Attributes::default(),
    }
}

fn assert_labelled_bracket_is_syntax_only(loaded: &LoadedDefinition) {
    for backend in [CompilationBackend::Rust, CompilationBackend::Llvm] {
        let artifacts = compile_loaded_definition(
            loaded,
            CompileOptions {
                backend,
                ..CompileOptions::default()
            },
        )
        .unwrap_or_else(|error| panic!("{backend} rejected the definition: {error:#?}"));

        // No declaration and no axiom of the semantic module mentions the bracket.
        assert!(
            !artifacts.definition_kore.contains("Lblparen"),
            "{backend}: definition.kore mentions the bracket symbol:\n{}",
            artifacts.definition_kore
        );
        assert!(
            artifacts.definition_kore.contains("symbol Lblmul{}"),
            "{backend}: definition.kore lost a real constructor"
        );

        let syntax = parse_definition(&artifacts.syntax_definition_kore)
            .expect("syntaxDefinition.kore parses");
        let declarations = syntax
            .modules
            .iter()
            .flat_map(|module| &module.sentences)
            .filter_map(|sentence| match sentence {
                k_rust::kore::ast::Sentence::SymbolDeclaration {
                    symbol, attributes, ..
                } if symbol.name == "Lblparen" => Some(attributes),
                _ => None,
            })
            .collect::<Vec<_>>();
        let [attributes] = declarations.as_slice() else {
            panic!("{backend}: syntaxDefinition.kore declares the bracket {declarations:?}");
        };
        let names = attributes
            .0
            .iter()
            .filter_map(|attribute| match attribute {
                k_rust::kore::ast::Pattern::Application { symbol, .. } => {
                    Some(symbol.name.as_str())
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        for retained in ["bracket", "format", "terminals"] {
            assert!(
                names.contains(&retained),
                "{backend}: the syntax-module bracket lost `{retained}`: {names:?}"
            );
        }
    }

    let token = |value: &str| Term::Token {
        token: value.into(),
        sort: Sort::new("Int"),
    };
    let parsed = k_rust::inner::ProgramParser::new(loaded.definition(), "MAIN")
        .expect("program parser")
        .parse(&Sort::new("Exp"), "(1 + 2) * 3")
        .expect("the program parses");
    assert_eq!(
        parsed.typed_term(),
        &Term::apply(
            "mul",
            vec![
                Term::apply("plus", vec![token("1"), token("2")]),
                token("3")
            ]
        )
    );
}
