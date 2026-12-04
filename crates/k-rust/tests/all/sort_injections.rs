use std::sync::Arc;

use indoc::indoc;
use k_rust::definition::{
    Attributes, Definition, FlatImport, FlatModule, LOCATION_ATTRIBUTE, ProductionItem,
    ResolvedDefinition, SOURCE_ATTRIBUTE, Sentence,
};
use k_rust::inner::{ParseError, RuleError, resolve_rule_bubbles};
use k_rust::kast::{Label, ProductionIdentity, Sort, Term, TermMetadata};
use k_rust::kompile::{
    SortInjectionError, SortInjector, add_sort_injections_to_definition, generate_sort_projections,
    term_to_kore_from_resolved,
};
use k_rust::kore::printer::Printer;
use k_rust::provenance::{GeneratingPass, ORIGIN_ATTRIBUTE};
use serde_json::json;

mod sentence_variables {
    use indoc::indoc;
    use k_rust::builtin;
    use k_rust::definition::CheckMode;
    use k_rust::kompile::{
        CompilationBackend, CompileError, CompileOptions, CompiledKoreArtifacts,
        compile_loaded_definition,
    };
    use k_rust::outer::{LoadOptions, ResolvedSource, load_for_compilation};

    fn compile(
        source: &str,
        main_module: &str,
        check_mode: CheckMode,
    ) -> Result<CompiledKoreArtifacts, CompileError> {
        let mut resolver = |_: &str, required: &str| {
            builtin::embedded(required).ok_or_else(|| required.to_owned())
        };
        let loaded = load_for_compilation(
            ResolvedSource::new("sentence-variables.k", source.to_owned()),
            main_module,
            Some("MAIN"),
            &mut resolver,
            &LoadOptions {
                implicit_sources: vec![builtin::embedded("prelude.md").unwrap()],
                excluded_module_attributes: vec![
                    CompilationBackend::Rust
                        .excluded_module_attribute()
                        .to_owned(),
                ],
                configuration_module: match &check_mode {
                    CheckMode::Definition => None,
                    CheckMode::Proof { definition_module } => Some(definition_module.clone()),
                },
                ..LoadOptions::default()
            },
        )
        .unwrap_or_else(|error| panic!("the inline definition loads: {error}"))
        .0;
        compile_loaded_definition(
            &loaded,
            CompileOptions {
                check_mode,
                ..CompileOptions::default()
            },
        )
    }

    fn assert_undetermined(
        source: &str,
        main_module: &str,
        check_mode: CheckMode,
        sentence: &str,
        label: &str,
        parameter: &str,
        phantom: bool,
    ) {
        let error = compile(source, main_module, check_mode)
            .expect_err("the sentence must reject its undetermined label instance");
        assert_eq!(error.stage, "add sort injections", "{error}");
        if !phantom {
            assert_eq!(
                error.message,
                r#"sentence-variables.k:7: (origin: concretize-cells) the instance of `wrap(_)_MAIN_Foo_S` in ``wrap(_)_MAIN_Foo_S`{#SortParam{Q3}}(`undef()_MAIN_S`{#SortParam{Q3}}(.KList))` is not determined: its sort parameter S is fixed neither by its arguments nor by its position, so sort injection left the sentence sort variable #SortParam{Q3} in it, and only the sort of a predicate may stay a sort variable; add a sort cast that fixes it"#
            );
        }
        let line = source
            .lines()
            .position(|line| line.trim_start().starts_with(sentence))
            .unwrap()
            + 1;
        for expected in [
            format!("sentence-variables.k:{line}: "),
            format!("the instance of `{label}"),
            format!("sort parameter {parameter}"),
        ] {
            assert!(error.message.contains(&expected), "{expected}: {error}");
        }
        assert_eq!(
            error
                .message
                .contains("occurs in neither its argument sorts nor its result sort"),
            phantom,
            "{error}"
        );
        if phantom {
            assert!(error.message.contains("no sort cast can fix it"), "{error}");
            assert!(!error.message.contains("add a sort cast"), "{error}");
        } else {
            assert!(
                error
                    .message
                    .contains("only the sort of a predicate may stay a sort variable"),
                "{error}"
            );
        }
    }

    #[test]
    fn sentence_sort_variables_reject_a_phantom_instance_in_a_rule() {
        let source = indoc! {r#"
            requires "domains.md"
            module MAIN
              imports INT
              syntax {W} Foo ::= tag(Int)
              syntax Foo ::= "g"
              rule <k> tag(1) => g ... </k>
            endmodule
        "#};
        assert_undetermined(
            source,
            "MAIN",
            CheckMode::Definition,
            "rule <k>",
            "tag",
            "W",
            true,
        );
    }

    #[test]
    fn sentence_sort_variables_reject_a_phantom_instance_at_the_spec_claim_line() {
        let source = indoc! {r#"
            requires "domains.md"
            module MAIN
              imports INT
              syntax {W} Foo ::= tag(Int)
              syntax Foo ::= "g"
            endmodule
            module SPEC
              imports MAIN
              claim <k> tag(1) => g ... </k>
            endmodule
        "#};
        assert_undetermined(
            source,
            "SPEC",
            CheckMode::Proof {
                definition_module: "MAIN".to_owned(),
            },
            "claim <k>",
            "tag",
            "W",
            true,
        );
    }

    #[test]
    fn sentence_sort_variables_reject_a_phantom_instance_in_an_equation() {
        let source = indoc! {r#"
            requires "domains.md"
            module MAIN
              imports INT
              syntax {S} Int ::= size() [function, total]
              rule size() => 0
            endmodule
        "#};
        assert_undetermined(
            source,
            "MAIN",
            CheckMode::Definition,
            "rule size",
            "size",
            "S",
            true,
        );
    }

    #[test]
    fn sentence_sort_variables_reject_a_phantom_instance_in_a_macro() {
        let source = indoc! {r#"
            requires "domains.md"
            module MAIN
              imports INT
              syntax {W} Foo ::= tag(Int)
              syntax Foo ::= "g" | m() [macro]
              rule m() => tag(1)
            endmodule
        "#};
        assert_undetermined(
            source,
            "MAIN",
            CheckMode::Definition,
            "rule m",
            "tag",
            "W",
            true,
        );
    }

    const BARE_CHAIN: &str = indoc! {r#"
        requires "domains.md"
        module MAIN
          imports INT
          syntax {S} S ::= undef() [function, total]
          syntax {S} Foo ::= wrap(S)
          syntax Foo ::= "a"
          rule <k> a => wrap(undef()) ... </k>
        endmodule
    "#};

    #[test]
    fn sentence_sort_variables_reject_the_outer_undetermined_instance() {
        assert_undetermined(
            BARE_CHAIN,
            "MAIN",
            CheckMode::Definition,
            "rule <k>",
            "wrap",
            "S",
            false,
        );
    }

    #[test]
    fn sentence_sort_variables_control_a_cast_fixes_both_instances() {
        let source = BARE_CHAIN.replace("wrap(undef())", "wrap(undef():Int)");
        let artifacts = compile(&source, "MAIN", CheckMode::Definition).unwrap();
        let kore: String = artifacts.definition_kore.split_whitespace().collect();
        assert!(
            kore.contains("Lblwrap'LParUndsRParUnds'MAIN'Unds'Foo'Unds'S{SortInt{}}(Lblundef'LParRParUnds'MAIN'Unds'S{SortInt{}}())"),
            "{kore}"
        );
    }

    #[test]
    fn sentence_sort_variables_keep_a_declared_q0_sort_concrete() {
        let source = indoc! {r#"
            requires "domains.md"
            module MAIN
              imports INT
              imports BOOL
              syntax Q0 ::= "q"
              syntax Bool ::= isq(Q0) [function, total]
              rule isq(_) => true
              rule {isq(X:Q0) #Equals true} => #Top [simplification]
            endmodule
        "#};
        let artifacts = compile(source, "MAIN", CheckMode::Definition).unwrap();
        let kore: String = artifacts.definition_kore.split_whitespace().collect();
        assert!(kore.contains("VarX:SortQ0{}"), "{kore}");
        assert!(!kore.contains("VarX:Q0"), "{kore}");
        let predicate_axiom = kore.split("axiom{R,Q0}").skip(1).any(|axiom| {
            axiom
                .split("axiom{")
                .next()
                .unwrap()
                .contains("\\equals{SortBool{},Q0}")
        });
        assert!(predicate_axiom, "{kore}");
    }

    #[test]
    fn sentence_sort_variables_control_predicate_sorts_remain_bound() {
        let source = indoc! {r#"
            requires "domains.md"
            module MAIN
              imports INT
              imports BOOL
              syntax Int ::= f(Int) [function, total]
              rule f(X) => X +Int 1
              rule {f(X) #Equals 1} => {X #Equals 0} [simplification]
            endmodule
        "#};
        let artifacts = compile(source, "MAIN", CheckMode::Definition).unwrap();
        let kore: String = artifacts.definition_kore.split_whitespace().collect();
        let predicate_axiom = kore.split("axiom{R,Q0}").skip(1).any(|axiom| {
            axiom
                .split("axiom{")
                .next()
                .unwrap()
                .contains("\\equals{SortInt{},Q0}")
        });
        assert!(predicate_axiom, "{kore}");
    }
}

fn lowered(source: &str) -> Definition {
    let parsed = k_rust::outer::parse("injections.k", source).expect("definition should parse");
    let definition = k_rust::outer::lower(&parsed, "MAIN").expect("definition should lower");
    resolve_rule_bubbles(&definition).expect("rule bubbles should resolve")
}

#[derive(Debug)]
#[allow(dead_code)]
struct InjectionSummary {
    injected: String,
    kore: String,
}

macro_rules! injection_snapshot {
    ($name:ident, $source:expr) => {
        #[test]
        fn $name() {
            let source = indoc!($source);
            let definition = generate_sort_projections(&lowered(source))
                .expect("sort projections should generate");
            let resolved = ResolvedDefinition::resolve(&definition).expect("definition should resolve");
            let injector = SortInjector::new(&resolved, "MAIN").expect("injector should build");
            let summaries = definition
                .main_module()
                .expect("main module should exist")
                .local_sentences
                .iter()
                .filter(|sentence| {
                    matches!(&***sentence, Sentence::Rule { .. } | Sentence::Claim { .. })
                        && sentence.attributes().get("projection").is_none()
                })
                .map(|sentence| {
                    let injected = injector
                        .inject_sentence(sentence)
                        .expect("sort injections should succeed");
                    let body = match &injected {
                        Sentence::Rule { body, .. } | Sentence::Claim { body, .. } => body,
                        _ => unreachable!(),
                    };
                    let kore = term_to_kore_from_resolved(&resolved, "MAIN", body)
                        .expect("injected term should convert to KORE");
                    InjectionSummary {
                        injected: body.to_string(),
                        kore: Printer::pretty(100).print_pattern(&kore),
                    }
                })
                .collect::<Vec<_>>();
            insta::with_settings!({
                description => format!("K definition:\n\n{source}"),
                omit_expression => true,
                prepend_module_to_snapshot => true,
            }, {
                insta::assert_debug_snapshot!(summaries);
            });
        }
    };
}

#[test]
fn reference_constructor_arguments_inject_only_a_strict_subsort() {
    // reference: kast --definition ref --module MAIN --sort Box --output kore -e 'box(small)'
    let definition = lowered(include_str!(
        "../fixtures/reference/injections/arguments/test.k"
    ));
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    for (argument, expected) in [
        (
            "small",
            include_str!("../fixtures/reference/injections/arguments/subsort.kore"),
        ),
        (
            "large",
            include_str!("../fixtures/reference/injections/arguments/exact-sort.kore"),
        ),
    ] {
        let term = Term::apply("box", vec![Term::apply(argument, vec![])]);
        let injected = injector.inject_at_top(&term).unwrap();
        let actual = term_to_kore_from_resolved(&resolved, "MAIN", &injected).unwrap();
        let expected = k_rust::kore::parser::parse_pattern(expected).unwrap();
        assert_eq!(actual, expected, "argument {argument}");
    }
}

#[test]
fn recovers_a_stale_catalog_identity_for_a_unique_label() {
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax A ::= "a" [symbol(a)]
          syntax B ::= "b" [symbol(b)]
        endmodule
    "#});
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let module = resolved.module_id("MAIN").unwrap();
    let catalog = resolved.production_catalog(module);
    let stale = catalog.productions_for(&k_rust::definition::LabelHead::new("b"))[0];
    let term = Term::apply("a", Vec::new()).with_metadata(TermMetadata {
        span: None,
        production: Some(ProductionIdentity::from_hex(&format!("{:032x}", stale.0)).unwrap()),
        sort: None,
        origin: None,
    });
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();

    assert_eq!(
        injector.inject_at_top(&term).unwrap().to_string(),
        "a(.KList)"
    );
}

#[test]
fn stale_catalog_identity_uses_metadata_sort_to_disambiguate_a_label() {
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax A ::= "a" [symbol(choice)]
          syntax B ::= "b" [symbol(choice)]
          syntax Stale ::= "stale" [symbol(stale)]
        endmodule
    "#});
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let module = resolved.module_id("MAIN").unwrap();
    let catalog = resolved.production_catalog(module);
    let stale = catalog.productions_for(&k_rust::definition::LabelHead::new("stale"))[0];
    let term = Term::apply("choice", Vec::new()).with_metadata(TermMetadata {
        span: None,
        production: Some(ProductionIdentity::from_hex(&format!("{:032x}", stale.0)).unwrap()),
        sort: Some(Sort::new("A")),
        origin: None,
    });
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();

    assert_eq!(
        injector.inject_at_top(&term).unwrap().to_string(),
        "choice(.KList)"
    );
}

#[test]
fn config_dependent_sort_predicate_is_rejected_with_a_replacement_hint() {
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax Bool
          syntax Exp
          syntax Bool ::= isExp(Exp) [function, symbol(isExp)]
        endmodule
    "#});
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let term = Term::apply(
        "isExp",
        vec![Term::variable("X"), Term::variable("THIS_CONFIGURATION")],
    );
    let error = injector
        .inject_at_top(&term)
        .expect_err("configuration-dependent predicates must be rejected");
    assert_eq!(
        error.to_string(),
        "Invalid sort predicate isExp that depends directly or indirectly on the current configuration. Is it possible to replace the sort predicate with a regular function?"
    );
}

#[test]
fn reconstructs_a_singleton_user_list_for_generated_terms() {
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax Item ::= "item" [symbol(item)]
          syntax Items ::= List{Item, ""} [symbol(items), terminator-symbol(.Items)]
        endmodule
    "#});
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let item = Term::Variable {
        name: "X".into(),
        sort: Some(Sort::new("Item")),
    };

    let injected = injector.inject(&item, &Sort::new("Items")).unwrap();

    assert_eq!(injected.to_string(), "items(X,`.Items`(.KList))");
}

injection_snapshot!(
    inserts_subsort_injections_in_production_arguments,
    r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax Exp ::= Int
          syntax Stmt ::= "print" Exp [symbol(print)]

          rule print 1 => print 2
        endmodule
    "#
);

#[cfg(feature = "z3-inference")]
#[test]
fn semantic_casts_instantiate_parametric_production_results() {
    let source = indoc! {r#"
        module MAIN
          syntax A ::= "a" [symbol(a)]
          syntax B ::= "b" [symbol(b)]
          syntax C ::= A | B
          syntax D ::= A | B
          syntax {S} S ::= "pair(" S "," S ")" [symbol(pair)]

          rule pair(a, b):C => pair(a, b):C
        endmodule
    "#};
    let definition = k_rust::kompile::resolve_semantic_casts(&lowered(source)).unwrap();
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let rule = definition
        .main_module()
        .unwrap()
        .local_sentences
        .iter()
        .find(|sentence| matches!(&***sentence, Sentence::Rule { .. }))
        .unwrap();
    let injected = injector.inject_sentence(rule).unwrap();
    let Sentence::Rule { body, .. } = injected else {
        unreachable!()
    };
    let rendered = body.to_string();

    assert_eq!(rendered.matches("pair{C}").count(), 2, "{rendered}");
    assert_eq!(rendered.matches("inj{A,C}").count(), 2, "{rendered}");
    assert_eq!(rendered.matches("inj{B,C}").count(), 2, "{rendered}");
}

// `use(X:Value)` with `MInt{8} < Value` has no instantiation of `W` under which `Value <= MInt{W}`:
// the only declared instance, `MInt{8}`, lies below `Value`. `inj{Value, MInt{8}}` would not embed
// `Value` in `MInt{8}` (the definition declares no such subsort), so the term is ill-sorted and the
// injector rejects it instead of building that injection.
#[test]
fn parametric_argument_above_every_declared_instance_is_rejected() {
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax MInt{8}
          syntax Value ::= MInt{8}
          syntax Result
          syntax {W} Result ::= "use(" MInt{W} ")" [symbol(use)]
        endmodule
    "#});
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let term = Term::apply(
        "use",
        vec![Term::Variable {
            name: "X".into(),
            sort: Some(Sort::new("Value")),
        }],
    );

    let error = injector.inject(&term, &Sort::new("Result")).unwrap_err();

    assert!(
        matches!(
            &error,
            // No instance of `MInt{W}` lies at or above `Value`, so `W` stays a sort variable and
            // no declared instance of `MInt{W}` admits the argument.
            SortInjectionError::IllSortedTerm(mismatch)
                if mismatch.found == Sort::new("Value") && mismatch.required.name == "MInt"
        ),
        "{error}"
    );
}

// An argument whose sort is declared below `MInt{8}` fits `MInt{W}` at `W = 8`: the instance is
// found above the argument's sort and the argument is injected upward into it.
#[test]
fn parametric_argument_below_a_declared_instance_instantiates_it() {
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax MInt{8}
          syntax Byte
          syntax MInt{8} ::= Byte
          syntax Result
          syntax {W} Result ::= "use(" MInt{W} ")" [symbol(use)]
        endmodule
    "#});
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let term = Term::apply(
        "use",
        vec![Term::Variable {
            name: "X".into(),
            sort: Some(Sort::new("Byte")),
        }],
    );

    let injected = injector.inject(&term, &Sort::new("Result")).unwrap();
    let Term::Apply { label, arguments } = injected.unannotated() else {
        panic!("expected the parametric use application");
    };

    assert_eq!(label.parameters, vec![Sort::new("8")]);
    assert!(
        matches!(
            arguments.as_slice(),
            [Term::Apply { label, .. }]
                if label.name == "inj"
                    && label.parameters == vec![Sort::new("Byte"), Sort::with_parameters("MInt", vec![Sort::new("8")])]
        ),
        "{injected}"
    );
}

fn use_injector(source: &str) -> (Definition, ResolvedDefinition) {
    let definition = lowered(source);
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    (definition, resolved)
}

fn use_of(sort: Sort) -> Term {
    Term::apply(
        "use",
        vec![Term::Variable {
            name: "X".into(),
            sort: Some(sort),
        }],
    )
}

fn mint(width: &str) -> Sort {
    Sort::with_parameters("MInt", vec![Sort::new(width)])
}

// An argument that is itself an instance of `MInt{W}` fixes `W` exactly, even when a larger
// declared instance lies above it: `MInt{8}` needs no injection and gives `use{8}`.
#[test]
fn parametric_argument_that_is_an_instance_binds_it_exactly() {
    let (_, resolved) = use_injector(indoc! {r#"
        module MAIN
          syntax MInt{8}
          syntax MInt{16}
          syntax MInt{16} ::= MInt{8}
          syntax Result
          syntax {W} Result ::= "use(" MInt{W} ")" [symbol(use)]
        endmodule
    "#});
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();

    let injected = injector
        .inject(&use_of(mint("8")), &Sort::new("Result"))
        .unwrap();
    let Term::Apply { label, arguments } = injected.unannotated() else {
        panic!("expected the parametric use application");
    };

    assert_eq!(label.parameters, vec![Sort::new("8")], "{injected}");
    assert!(
        matches!(arguments.as_slice(), [Term::Variable { .. }]),
        "{injected}"
    );
}

// The least instance above the argument is chosen, not an upper bound of every instance above it:
// with `Byte < MInt{8} < MInt{16}`, `use(X:Byte)` is `use{8}` with `inj{Byte, MInt{8}}`.
#[test]
fn parametric_argument_instantiates_the_least_instance_above_it() {
    let (_, resolved) = use_injector(indoc! {r#"
        module MAIN
          syntax MInt{8}
          syntax MInt{16}
          syntax Byte
          syntax MInt{8} ::= Byte
          syntax MInt{16} ::= MInt{8}
          syntax Result
          syntax {W} Result ::= "use(" MInt{W} ")" [symbol(use)]
        endmodule
    "#});
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();

    let injected = injector
        .inject(&use_of(Sort::new("Byte")), &Sort::new("Result"))
        .unwrap();
    let Term::Apply { label, arguments } = injected.unannotated() else {
        panic!("expected the parametric use application");
    };

    assert_eq!(label.parameters, vec![Sort::new("8")], "{injected}");
    assert!(
        matches!(
            arguments.as_slice(),
            [Term::Apply { label, .. }]
                if label.name == "inj" && label.parameters == vec![Sort::new("Byte"), mint("8")]
        ),
        "{injected}"
    );
}

// `Byte` lies below both `MInt{8}` and `MInt{16}`, which are incomparable: no instance fits it most
// tightly, so the instantiation is ambiguous rather than an upper bound of `8` and `16`.
#[test]
fn parametric_argument_with_incomparable_least_instances_is_ambiguous() {
    let (_, resolved) = use_injector(indoc! {r#"
        module MAIN
          syntax MInt{8}
          syntax MInt{16}
          syntax Byte
          syntax MInt{8} ::= Byte
          syntax MInt{16} ::= Byte
          syntax Result
          syntax {W} Result ::= "use(" MInt{W} ")" [symbol(use)]
        endmodule
    "#});
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();

    let error = injector
        .inject(&use_of(Sort::new("Byte")), &Sort::new("Result"))
        .unwrap_err();

    assert!(
        matches!(
            &error,
            SortInjectionError::AmbiguousInstance(ambiguity)
                if ambiguity.arguments == vec![Sort::new("Byte")]
                    && ambiguity.candidates == vec![vec![mint("16")], vec![mint("8")]]
        ),
        "{error}"
    );
}

#[test]
fn independent_parameters_report_ambiguity_without_a_cross_product_search() {
    let mut source = String::from("module MAIN\n  syntax Byte\n");
    for index in 0..10 {
        source.push_str(&format!(
            "  syntax MInt{{{index}}}\n  syntax MInt{{{index}}} ::= Byte\n"
        ));
    }
    source.push_str(
        "  syntax Result\n  syntax {A,B,C,D,E,F} Result ::= \"six(\" MInt{A} \",\" MInt{B} \",\" MInt{C} \",\" MInt{D} \",\" MInt{E} \",\" MInt{F} \")\" [symbol(six)]\nendmodule\n",
    );
    let (_, resolved) = use_injector(&source);
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let arguments = (0..6)
        .map(|index| Term::Variable {
            name: format!("X{index}"),
            sort: Some(Sort::new("Byte")),
        })
        .collect();
    let error = injector
        .inject(&Term::apply("six", arguments), &Sort::new("Result"))
        .unwrap_err();

    assert!(
        matches!(&error, SortInjectionError::AmbiguousInstance(ambiguity)
            if ambiguity.arguments == vec![Sort::new("Byte"); 6]
                && ambiguity.candidates.len() >= 2),
        "{error}"
    );
}

const TWO_WIDTHS: &str = indoc! {r#"
    module MAIN
      syntax MInt{8}
      syntax MInt{16}
      syntax Byte
      syntax MInt{8} ::= Byte
      syntax MInt{16} ::= Byte
      syntax MInt{16} ::= MInt{8}
      syntax Result
      syntax {W} Result ::= "use2(" MInt{W} "," MInt{W} ")" [symbol(use2)]
    endmodule
"#};

fn use2_of(left: Sort, right: Sort) -> Term {
    Term::apply(
        "use2",
        vec![
            Term::Variable {
                name: "X".into(),
                sort: Some(left),
            },
            Term::Variable {
                name: "Y".into(),
                sort: Some(right),
            },
        ],
    )
}

fn injected_use2(left: Sort, right: Sort) -> Result<Term, SortInjectionError> {
    let (_, resolved) = use_injector(TWO_WIDTHS);
    SortInjector::new(&resolved, "MAIN")
        .unwrap()
        .inject(&use2_of(left, right), &Sort::new("Result"))
}

// One parameter shared by two arguments is instantiated for both at once: `use2(X:MInt{8},
// Y:MInt{16})` is well sorted at `W = 16`, where the first argument is injected upward.
#[test]
fn shared_parameter_is_instantiated_jointly_over_the_arguments() {
    let injected = injected_use2(mint("8"), mint("16")).unwrap();
    let Term::Apply { label, arguments } = injected.unannotated() else {
        panic!("expected the parametric use2 application");
    };

    assert_eq!(label.parameters, vec![Sort::new("16")], "{injected}");
    assert!(
        matches!(
            arguments.as_slice(),
            [Term::Apply { label, .. }, Term::Variable { .. }]
                if label.name == "inj" && label.parameters == vec![mint("8"), mint("16")]
        ),
        "{injected}"
    );
}

// Alone, `Byte` would take its least instance `MInt{8}`; a second argument of sort `MInt{16}` rules
// out `W = 8`, so the joint instantiation is `W = 16` for both arguments.
#[test]
fn later_argument_selects_the_instance_for_an_earlier_one() {
    let injected = injected_use2(Sort::new("Byte"), mint("16")).unwrap();
    let Term::Apply { label, .. } = injected.unannotated() else {
        panic!("expected the parametric use2 application");
    };

    assert_eq!(label.parameters, vec![Sort::new("16")], "{injected}");
}

// Without `MInt{8} < MInt{16}`, `Byte` has two incomparable least instances; a second argument of
// sort `MInt{8}` resolves the choice, while two `Byte` arguments leave it ambiguous.
#[test]
fn joint_ambiguity_is_resolved_by_another_argument_or_reported() {
    let source = TWO_WIDTHS.replace("  syntax MInt{16} ::= MInt{8}\n", "");
    assert_ne!(source, TWO_WIDTHS);
    let (_, resolved) = use_injector(&source);
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();

    let resolved_by_second = injector
        .inject(&use2_of(Sort::new("Byte"), mint("8")), &Sort::new("Result"))
        .unwrap();
    let Term::Apply { label, .. } = resolved_by_second.unannotated() else {
        panic!("expected the parametric use2 application");
    };
    assert_eq!(
        label.parameters,
        vec![Sort::new("8")],
        "{resolved_by_second}"
    );

    let error = injector
        .inject(
            &use2_of(Sort::new("Byte"), Sort::new("Byte")),
            &Sort::new("Result"),
        )
        .unwrap_err();
    assert!(
        matches!(
            &error,
            SortInjectionError::AmbiguousInstance(ambiguity)
                if ambiguity.candidates
                    == vec![vec![mint("16"), mint("16")], vec![mint("8"), mint("8")]]
        ),
        "{error}"
    );
}

// The exact assignment is only a first try: `make(X:MInt{8})` at an `R{16}` position would be
// `W = 8` exactly, but `R{8}` does not fit the position, while `W = 16` fits both the argument
// (through `MInt{8} < MInt{16}`) and the position.
#[test]
fn position_constraint_overrides_the_exact_argument_instance() {
    let (_, resolved) = use_injector(indoc! {r#"
        module MAIN
          syntax MInt{8}
          syntax MInt{16}
          syntax MInt{16} ::= MInt{8}
          syntax R{8}
          syntax R{16}
          syntax {W} R{W} ::= "make(" MInt{W} ")" [symbol(make)]
        endmodule
    "#});
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let term = Term::apply(
        "make",
        vec![Term::Variable {
            name: "X".into(),
            sort: Some(mint("8")),
        }],
    );

    let injected = injector
        .inject(&term, &Sort::with_parameters("R", vec![Sort::new("16")]))
        .unwrap();
    let Term::Apply { label, arguments } = injected.unannotated() else {
        panic!("expected the parametric make application");
    };

    assert_eq!(label.parameters, vec![Sort::new("16")], "{injected}");
    assert!(
        matches!(
            arguments.as_slice(),
            [Term::Apply { label, .. }]
                if label.name == "inj" && label.parameters == vec![mint("8"), mint("16")]
        ),
        "{injected}"
    );
}

// All parameters are solved together: `Byte` alone fits `Pair{W, T}` at two incomparable
// instances, but `Box{W}` at `Box{A}` fixes `W = A` and the whole-sort argument fixes `T = Int`.
#[test]
fn whole_and_nested_parameters_are_solved_together() {
    let (_, resolved) = use_injector(indoc! {r#"
        module MAIN
          syntax A
          syntax B
          syntax Int
          syntax Byte
          syntax Pair{A, Int}
          syntax Pair{B, Int}
          syntax Pair{A, Int} ::= Byte
          syntax Pair{B, Int} ::= Byte
          syntax Box{A}
          syntax Box{B}
          syntax Result
          syntax {W, T} Result ::= "f(" Pair{W, T} "," Box{W} "," T ")" [symbol(f)]
        endmodule
    "#});
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let variable = |name: &str, sort: Sort| Term::Variable {
        name: name.into(),
        sort: Some(sort),
    };
    let pair_a_int = Sort::with_parameters("Pair", vec![Sort::new("A"), Sort::new("Int")]);
    let term = Term::apply(
        "f",
        vec![
            variable("X", Sort::new("Byte")),
            variable("Y", Sort::with_parameters("Box", vec![Sort::new("A")])),
            variable("Z", Sort::new("Int")),
        ],
    );

    let injected = injector.inject(&term, &Sort::new("Result")).unwrap();
    let Term::Apply { label, arguments } = injected.unannotated() else {
        panic!("expected the parametric f application");
    };

    assert_eq!(
        label.parameters,
        vec![Sort::new("A"), Sort::new("Int")],
        "{injected}"
    );
    assert!(
        matches!(
            arguments.as_slice(),
            [Term::Apply { label, .. }, Term::Variable { .. }, Term::Variable { .. }]
                if label.name == "inj" && label.parameters == vec![Sort::new("Byte"), pair_a_int.clone()]
        ),
        "{injected}"
    );
}

fn nat_as_definition() -> ResolvedDefinition {
    ResolvedDefinition::resolve(&lowered(indoc! {r#"
        module MAIN
          syntax Nat ::= "z" [symbol(z)]
          syntax Bool ::= "t" [symbol(t)]
        endmodule
    "#}))
    .unwrap()
}

fn as_pattern(alias_sort: Option<&str>) -> Term {
    Term::As {
        pattern: Box::new(Term::apply("z", vec![])),
        alias: Box::new(Term::Variable {
            name: "X".into(),
            sort: alias_sort.map(Sort::new),
        }),
    }
    .with_metadata(TermMetadata {
        sort: Some(Sort::new("Nat")),
        ..TermMetadata::default()
    })
}

// The alias of `(z #as X):Nat` names a `Nat`: a sortless `X` takes that sort, `X:Nat` is kept, and
// `X:Bool` is rejected instead of being retyped to `Nat`.
#[test]
fn sorted_alias_of_a_cast_as_pattern_must_fit_the_cast() {
    let resolved = nat_as_definition();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let alias_sort = |injected: &Term| match injected.unannotated() {
        Term::As { alias, .. } => match alias.unannotated() {
            Term::Variable { sort, .. } => sort.clone(),
            other => panic!("alias is not a variable: {other}"),
        },
        other => panic!("expected an as-pattern: {other}"),
    };

    for alias in [None, Some("Nat")] {
        let injected = injector
            .inject(&as_pattern(alias), &Sort::new("Nat"))
            .unwrap();
        assert_eq!(alias_sort(&injected), Some(Sort::new("Nat")), "{injected}");
    }
    let error = injector
        .inject(&as_pattern(Some("Bool")), &Sort::new("Nat"))
        .unwrap_err();
    assert!(
        matches!(&error, SortInjectionError::IllSortedTerm(mismatch)
            if mismatch.found == Sort::new("Bool") && mismatch.required == Sort::new("Nat")),
        "{error}"
    );
}

fn sort_variable(name: &str) -> Sort {
    Sort::with_parameters("#SortParam", vec![Sort::new(name)])
}

fn sorted_variable(sort: Sort) -> Term {
    Term::Variable {
        name: "X".into(),
        sort: Some(sort),
    }
}

// While constructing a sort, the injector admits `MInt{Q} <= KItem` and reflexivity, but not
// `MInt{Q} <= MInt{8}` from the single witness `Q = 8`. A sentence keeping a sort variable
// outside a whole predicate-sort argument is rejected after injection, so the emitted theory
// never needs the subsort `MInt{Q} < KItem`.
#[test]
fn sort_with_a_sort_variable_is_below_only_what_every_instance_is_below() {
    let (_, resolved) = use_injector(indoc! {r#"
        module MAIN
          syntax MInt{8}
        endmodule
    "#});
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let parametric = Sort::with_parameters("MInt", vec![sort_variable("Q")]);

    let error = injector
        .inject(&sorted_variable(parametric.clone()), &mint("8"))
        .unwrap_err();
    assert!(
        matches!(&error, SortInjectionError::IllSortedTerm(mismatch)
            if mismatch.found == parametric && mismatch.required == mint("8")),
        "{error}"
    );
    let bare = injector
        .inject(&sorted_variable(sort_variable("Q")), &mint("8"))
        .unwrap_err();
    assert!(
        matches!(bare, SortInjectionError::IllSortedTerm(_)),
        "{bare}"
    );

    injector
        .inject(&sorted_variable(parametric.clone()), &parametric)
        .unwrap();
    let to_kitem = injector
        .inject(&sorted_variable(parametric.clone()), &Sort::new("KItem"))
        .unwrap();
    assert!(
        matches!(to_kitem.unannotated(), Term::Apply { label, .. }
            if label.name == "inj" && label.parameters == vec![parametric.clone(), Sort::new("KItem")]),
        "{to_kitem}"
    );
}

// One sort variable occurring twice stands for one sort: `Pair{Q, Q}` has no instance
// `Pair{A, B}` with `A` and `B` distinct, and `Pair{Q, Q}` and `Pair{Q, R}` are different sorts.
#[test]
fn repeated_sort_variable_is_one_sort() {
    let (_, resolved) = use_injector(indoc! {r#"
        module MAIN
          syntax A
          syntax B
          syntax Pair{A, B}
        endmodule
    "#});
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let pair = |left: Sort, right: Sort| Sort::with_parameters("Pair", vec![left, right]);
    let diagonal = pair(sort_variable("Q"), sort_variable("Q"));

    for expected in [
        pair(Sort::new("A"), Sort::new("B")),
        pair(sort_variable("Q"), sort_variable("R")),
    ] {
        let error = injector
            .inject(&sorted_variable(diagonal.clone()), &expected)
            .unwrap_err();
        assert!(
            matches!(error, SortInjectionError::IllSortedTerm(_)),
            "{expected}: {error}"
        );
    }
    injector
        .inject(&sorted_variable(diagonal.clone()), &diagonal)
        .unwrap();
}

fn cast_to(sort: &str, term: Term) -> Term {
    term.with_metadata(TermMetadata {
        sort: Some(Sort::new(sort)),
        ..TermMetadata::default()
    })
}

fn sequence_definition() -> (Definition, ResolvedDefinition) {
    let definition = generate_sort_projections(&lowered(indoc! {r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax KItem ::= Int
          syntax K ::= KItem
        endmodule
    "#}))
    .expect("sort projections should generate");
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    (definition, resolved)
}

// A cast on a K sequence compares the target with the sequence's own sort `K` like any other
// operand: `Int < K`, so the sequence may denote a value outside `Int`, and the cast, which
// computes nothing, is rejected rather than read through `project:Int`.
#[test]
fn cast_of_a_k_sequence_below_k_is_rejected() {
    let (_, resolved) = sequence_definition();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let sequence = cast_to(
        "Int",
        Term::Sequence(vec![Term::Token {
            token: "1".into(),
            sort: Sort::new("Int"),
        }]),
    );

    let error = injector.inject(&sequence, &Sort::new("Int")).unwrap_err();

    assert!(
        matches!(&error, SortInjectionError::CastBelowOperand(mismatch)
            if mismatch.found == Sort::new("K") && mismatch.required == Sort::new("Int")),
        "{error}"
    );
}

// `KConfigVar` is neither above nor below `K` here, so a K sequence cast to it is rejected.
#[test]
fn cast_of_a_k_sequence_to_an_incomparable_sort_is_rejected() {
    let (_, resolved) = sequence_definition();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let sequence = cast_to("KConfigVar", Term::Sequence(Vec::new()));

    let error = injector
        .inject(&sequence, &Sort::new("KConfigVar"))
        .unwrap_err();

    assert!(
        matches!(&error, SortInjectionError::IncomparableCast(mismatch)
            if mismatch.found == Sort::new("K") && mismatch.required == Sort::new("KConfigVar")),
        "{error}"
    );
}

// Here `KConfigVar < KItem < K`, so a K sequence cast to `KConfigVar` lies below its operand's
// sort and is rejected as any such cast is, whether or not the target has a projection.
#[test]
fn cast_of_a_k_sequence_to_a_sort_below_k_without_a_projection_is_rejected() {
    let definition = generate_sort_projections(&lowered(indoc! {r#"
        module MAIN
          syntax KItem ::= KConfigVar
          syntax K ::= KItem
        endmodule
    "#}))
    .expect("sort projections should generate");
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let sequence = cast_to("KConfigVar", Term::Sequence(Vec::new()));

    let error = injector
        .inject(&sequence, &Sort::new("KConfigVar"))
        .unwrap_err();

    assert!(
        matches!(&error, SortInjectionError::CastBelowOperand(mismatch)
            if mismatch.found == Sort::new("K") && mismatch.required == Sort::new("KConfigVar")),
        "{error}"
    );
}

fn semantic_bound_definition(source: &str) -> ResolvedDefinition {
    ResolvedDefinition::resolve(&lowered(source)).unwrap()
}

/// The resolved definition of `source`, whose declared subsorts contradict the position `K` fixes
/// for one of its kernel sorts.
///
/// No rule grammar has an order of the sorts of such a view, so rule-bubble resolution rejects it
/// with the cycle; it has no bubble to resolve, so its lowered definition is resolved directly to
/// read the injector's bound over the declared relation.
fn kernel_contradicting_definition(source: &str) -> ResolvedDefinition {
    let parsed = k_rust::outer::parse("injections.k", source).expect("definition should parse");
    let definition = k_rust::outer::lower(&parsed, "MAIN").expect("definition should lower");
    assert!(
        matches!(
            resolve_rule_bubbles(&definition),
            Err(RuleError::Parse(error))
                if matches!(error.error, ParseError::CircularSubsorts { .. })
        ),
        "the view contradicts a kernel sort position"
    );
    ResolvedDefinition::resolve(&definition).unwrap()
}

fn semantic_bound_injector() -> ResolvedDefinition {
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax MInt{8}
          syntax KItem ::= MInt{8}
          syntax K
          syntax K ::= KItem
          syntax KBott
          syntax KItem ::= KBott
          syntax KList
          syntax KList ::= K
        endmodule
    "#});
    ResolvedDefinition::resolve(&definition).unwrap()
}

fn rewrite_tokens(left: Sort, right: Sort) -> Term {
    Term::Rewrite {
        left: Box::new(Term::Token {
            token: "left".into(),
            sort: left,
        }),
        right: Box::new(Term::Token {
            token: "right".into(),
            sort: right,
        }),
    }
}

#[test]
fn semantic_bound_resolves_unfixed_parametric_entry_through_declared_instantiations() {
    let definition = semantic_bound_injector();
    let injector = SortInjector::new(&definition, "MAIN").unwrap();
    let unresolved = Sort::with_parameters(
        "MInt",
        vec![Sort::with_parameters("#SortParam", vec![Sort::new("Q")])],
    );
    let rewrite = rewrite_tokens(unresolved.clone(), unresolved);

    assert_eq!(
        injector.term_sort(&rewrite, None).unwrap(),
        Sort::with_parameters("MInt", vec![Sort::new("8")])
    );
}

#[test]
fn semantic_bound_filters_concrete_seed_bounds_through_declared_instantiations() {
    let definition = semantic_bound_definition(indoc! {r#"
        module MAIN
          syntax Int
          syntax Bool
          syntax Box{Int}
          syntax Box{Bool}
          syntax Seed
          syntax Good ::= Seed
          syntax Good ::= Box{Int}
          syntax Decoy ::= Seed
          syntax K ::= Good
          syntax K ::= Decoy
        endmodule
    "#});
    let injector = SortInjector::new(&definition, "MAIN").unwrap();
    let unresolved = Sort::with_parameters(
        "Box",
        vec![Sort::with_parameters("#SortParam", vec![Sort::new("Q")])],
    );
    let rewrite = rewrite_tokens(unresolved, Sort::new("Seed"));

    assert_eq!(
        injector.term_sort(&rewrite, None).unwrap(),
        Sort::new("Good")
    );
}

#[test]
fn semantic_bound_excludes_kbott_and_lower_parser_sorts() {
    let definition = semantic_bound_injector();
    let injector = SortInjector::new(&definition, "MAIN").unwrap();
    let rewrite = rewrite_tokens(Sort::new("KBott"), Sort::new("KBott"));

    assert_eq!(
        injector.term_sort(&rewrite, None).unwrap(),
        Sort::new("KItem")
    );
}

#[test]
fn semantic_bound_excludes_a_strict_lower_parser_sort() {
    let definition = kernel_contradicting_definition(indoc! {r#"
        module MAIN
          syntax A
          syntax B
          syntax ParserLow ::= A
          syntax ParserLow ::= B
          syntax KBott ::= ParserLow
          syntax KItem ::= KBott
          syntax K ::= KItem
        endmodule
    "#});
    let injector = SortInjector::new(&definition, "MAIN").unwrap();
    let rewrite = rewrite_tokens(Sort::new("A"), Sort::new("B"));

    assert_eq!(
        injector.term_sort(&rewrite, None).unwrap(),
        Sort::new("KItem")
    );
}

#[test]
fn semantic_bound_rejects_sorts_above_k() {
    let definition = semantic_bound_injector();
    let injector = SortInjector::new(&definition, "MAIN").unwrap();
    let rewrite = rewrite_tokens(Sort::new("KList"), Sort::new("KList"));

    assert!(matches!(
        injector.term_sort(&rewrite, None),
        Err(SortInjectionError::IncompatibleSorts { .. })
    ));
}

#[test]
fn semantic_bound_rejects_a_distinct_common_bound_above_k() {
    let definition = kernel_contradicting_definition(indoc! {r#"
        module MAIN
          syntax A
          syntax B
          syntax K
          syntax Above ::= A
          syntax Above ::= B
          syntax Above ::= K
        endmodule
    "#});
    let injector = SortInjector::new(&definition, "MAIN").unwrap();
    let rewrite = rewrite_tokens(Sort::new("A"), Sort::new("B"));

    assert!(matches!(
        injector.term_sort(&rewrite, None),
        Err(SortInjectionError::IncompatibleSorts { .. })
    ));
}

#[test]
fn semantic_bound_retains_a_relation_free_singleton() {
    let definition = semantic_bound_definition(indoc! {r#"
        module MAIN
          syntax A
        endmodule
    "#});
    let injector = SortInjector::new(&definition, "MAIN").unwrap();
    let rewrite = rewrite_tokens(Sort::new("A"), Sort::new("A"));

    assert_eq!(injector.term_sort(&rewrite, None).unwrap(), Sort::new("A"));
}

#[test]
fn semantic_bound_retains_a_unique_semantic_bound() {
    let definition = semantic_bound_definition(indoc! {r#"
        module MAIN
          syntax A
          syntax B
          syntax C ::= A
          syntax C ::= B
        endmodule
    "#});
    let injector = SortInjector::new(&definition, "MAIN").unwrap();
    let rewrite = rewrite_tokens(Sort::new("A"), Sort::new("B"));

    assert_eq!(injector.term_sort(&rewrite, None).unwrap(), Sort::new("C"));
}

#[test]
fn semantic_bound_rejects_ambiguous_minima() {
    let definition = semantic_bound_definition(indoc! {r#"
        module MAIN
          syntax A
          syntax B
          syntax C ::= A
          syntax C ::= B
          syntax D ::= A
          syntax D ::= B
        endmodule
    "#});
    let injector = SortInjector::new(&definition, "MAIN").unwrap();
    let rewrite = rewrite_tokens(Sort::new("A"), Sort::new("B"));

    assert!(matches!(
        injector.term_sort(&rewrite, None),
        Err(SortInjectionError::IncompatibleSorts { .. })
    ));
}

#[test]
fn semantic_bound_rejects_absent_common_bound() {
    let definition = semantic_bound_definition(indoc! {r#"
        module MAIN
          syntax A
          syntax B
        endmodule
    "#});
    let injector = SortInjector::new(&definition, "MAIN").unwrap();
    let rewrite = rewrite_tokens(Sort::new("A"), Sort::new("B"));

    assert!(matches!(
        injector.term_sort(&rewrite, None),
        Err(SortInjectionError::IncompatibleSorts { .. })
    ));
}

#[test]
fn semantic_bound_preserves_the_expected_sort_ceiling() {
    let definition = semantic_bound_definition(indoc! {r#"
        module MAIN
          syntax A
          syntax B
          syntax C ::= A
          syntax C ::= B
          syntax D ::= C
        endmodule
    "#});
    let injector = SortInjector::new(&definition, "MAIN").unwrap();
    let rewrite = rewrite_tokens(Sort::new("A"), Sort::new("B"));

    assert_eq!(
        injector.term_sort(&rewrite, Some(&Sort::new("D"))).unwrap(),
        Sort::new("C")
    );
    assert!(matches!(
        injector.term_sort(&rewrite, Some(&Sort::new("A"))),
        Err(SortInjectionError::IncompatibleSorts { .. })
    ));
}

#[test]
// `List:get` and `Map:lookup` give a `KItem`, which may be no `Int`, so a semantic cast of their
// result to `Int`, which computes nothing, is rejected rather than read through `project:Int`.
fn semantic_casts_below_a_collection_hook_result_are_rejected() {
    let mut definition = lowered(indoc! {r#"
        module MAIN
          syntax Bool ::= "true" [token]
          syntax Int ::= r"[0-9]+" [token]
          syntax List
          syntax Map
          syntax KItem ::= List "[" Int "]" [function, hook(LIST.get), symbol(List:get)]
          syntax KItem ::= Map "[" Int "]" [function, hook(MAP.lookup), symbol(Map:lookup)]
        endmodule
    "#});
    let truth = || Term::Token {
        token: "true".into(),
        sort: Sort::new("Bool"),
    };
    let get = |label: &str, collection_sort: &str| {
        Term::apply(
            "#SemanticCastToInt",
            vec![Term::apply(
                label,
                vec![
                    Term::Variable {
                        name: "COLLECTION".into(),
                        sort: Some(Sort::new(collection_sort)),
                    },
                    Term::Token {
                        token: "0".into(),
                        sort: Sort::new("Int"),
                    },
                ],
            )],
        )
    };
    let module = definition
        .modules
        .iter_mut()
        .find(|module| module.name == definition.main_module)
        .unwrap();
    module.local_sentences.extend(
        [
            Sentence::Rule {
                body: get("List:get", "List"),
                requires: truth(),
                ensures: truth(),
                attributes: Attributes::default(),
            },
            Sentence::Rule {
                body: get("Map:lookup", "Map"),
                requires: truth(),
                ensures: truth(),
                attributes: Attributes::default(),
            },
        ]
        .into_iter()
        .map(std::sync::Arc::new),
    );

    let definition = k_rust::kompile::resolve_semantic_casts(&definition).unwrap();
    let definition = k_rust::kompile::subsort_kitem(&definition).unwrap();
    let definition = generate_sort_projections(&definition).unwrap();
    let error = add_sort_injections_to_definition(&definition).unwrap_err();
    assert!(
        matches!(&error, SortInjectionError::Sentence { error, .. }
            if matches!(&**error, SortInjectionError::CastBelowOperand(mismatch)
                if mismatch.found == Sort::new("KItem") && mismatch.required == Sort::new("Int"))),
        "{error:?}"
    );
}

#[test]
// A semantic cast on an application sorts as the application's own sort when it is an upcast,
// and is rejected when its target lies below that sort.
fn a_semantic_cast_application_sorts_as_its_operand_or_is_rejected() {
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax List
          syntax KItem ::= List "[" Int "]" [function, symbol(List:get)]
          syntax Int ::= "size" "(" List ")" [function, symbol(size)]
        endmodule
    "#});
    let definition = k_rust::kompile::subsort_kitem(&definition).unwrap();
    let definition = generate_sort_projections(&definition).unwrap();
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let list = || Term::Variable {
        name: "L".into(),
        sort: Some(Sort::new("List")),
    };
    let cast = |term: Term, sort: &str| {
        term.with_metadata(TermMetadata {
            sort: Some(Sort::new(sort)),
            ..TermMetadata::default()
        })
    };
    let get = || {
        Term::apply(
            "List:get",
            vec![
                list(),
                Term::Token {
                    token: "0".into(),
                    sort: Sort::new("Int"),
                },
            ],
        )
    };
    let below = cast(get(), "Int");
    let upcast = cast(Term::apply("size", vec![list()]), "KItem");
    let exact = cast(get(), "KItem");

    // (term, its sort, the term injected at that sort, the term injected at KItem)
    let cases = [
        (&upcast, "Int", "size(L)", "inj{Int,KItem}(size(L))"),
        (
            &exact,
            "KItem",
            "`List:get`(L,#token(\"0\",\"Int\"))",
            "`List:get`(L,#token(\"0\",\"Int\"))",
        ),
    ];
    for (term, sort, at_sort, at_kitem) in cases {
        let actual = injector.term_sort(term, None).unwrap();
        assert_eq!(actual, Sort::new(sort), "{term}");
        assert_eq!(injector.inject(term, &actual).unwrap().to_string(), at_sort);
        assert_eq!(
            injector
                .inject(term, &Sort::new("KItem"))
                .unwrap()
                .to_string(),
            at_kitem
        );
    }

    // A cast below its operand's sort is rejected wherever it stands, also as a rewrite side.
    let is_below = |error: &SortInjectionError| {
        matches!(error, SortInjectionError::CastBelowOperand(mismatch)
            if mismatch.found == Sort::new("KItem") && mismatch.required == Sort::new("Int"))
    };
    let error = injector.term_sort(&below, None).unwrap_err();
    assert!(is_below(&error), "{error}");
    let error = injector.inject(&below, &Sort::new("KItem")).unwrap_err();
    assert!(is_below(&error), "{error}");
    let rewrite = Term::Rewrite {
        left: Box::new(Term::apply("size", vec![list()])),
        right: Box::new(below.clone()),
    };
    let error = injector.term_sort(&rewrite, None).unwrap_err();
    assert!(is_below(&error), "{error}");
}

injection_snapshot!(
    injects_sequence_items_through_kitem,
    r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]

          rule 1 ~> 2 => 2 ~> 1
        endmodule
    "#
);

#[cfg(feature = "z3-inference")]
injection_snapshot!(
    substitutes_parametric_production_signatures,
    r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax Num ::= "one" [symbol(one)]
          syntax Exp ::= Int | Num
          syntax Box ::= "box(" Exp ")" [symbol(box)]
          syntax {S} S ::= "same(" S ")" [symbol(same)]

          rule box(same(one)) => box(one)
        endmodule
    "#
);

#[test]
fn rejects_value_building_schema_instances_at_token_sorts() {
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax Exp ::= Int
          syntax Box ::= "box(" Exp ")" [symbol(box)]
          syntax {S} S ::= "same(" S ")" [symbol(same)]
          rule box(same(1)) => box(1)
        endmodule
    "#});
    let error = add_sort_injections_to_definition(&definition).unwrap_err();
    let SortInjectionError::Sentence {
        source,
        line,
        error,
        ..
    } = error
    else {
        panic!("expected a located sentence error");
    };
    assert_eq!(source.as_deref(), Some("injections.k"));
    assert_eq!(line, Some(6));
    let SortInjectionError::InstanceAtFixedSort(instance) = *error else {
        panic!("expected a fixed-sort instance error");
    };
    assert_eq!(instance.label, "same");
    assert_eq!(instance.sort, Sort::new("Int"));
    assert!(instance.term.contains("same"));
}

#[test]
fn rejects_anywhere_schema_instances_at_fixed_sorts() {
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax {S} S ::= "same(" S ")" [symbol(same)]
          rule same(1) => 1 [anywhere]
        endmodule
    "#});
    let error = add_sort_injections_to_definition(&definition).unwrap_err();
    assert!(matches!(error,
        SortInjectionError::Sentence { error, .. }
            if matches!(*error, SortInjectionError::InstanceAtFixedSort(ref instance)
                if instance.label == "same" && instance.sort == Sort::new("Int"))
    ));
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let term = Term::apply(
        "same",
        vec![Term::Token {
            token: "2".into(),
            sort: Sort::new("Int"),
        }],
    );
    assert_eq!(injector.term_sort(&term, None).unwrap(), Sort::new("Int"));
    assert!(matches!(injector.inject_at_top(&term),
        Err(SortInjectionError::InstanceAtFixedSort(instance))
            if instance.label == "same" && instance.sort == Sort::new("Int")
    ));
}

#[test]
fn accepts_function_schema_instances_at_fixed_sorts() {
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax Bool ::= "true" [token]
          syntax {S} S ::= sel(Bool, S, S) [function, symbol(sel)]
          rule sel(true, X, _) => X
          rule sel(true, 1, 2) => 1
        endmodule
    "#});
    let injected = add_sort_injections_to_definition(&definition).unwrap();
    let mut instances = Vec::new();
    for sentence in &injected.main_module().unwrap().local_sentences {
        if let Sentence::Rule { body, .. } = &**sentence {
            body.visit_preorder(&mut |term| {
                if let Term::Apply { label, .. } = term.unannotated()
                    && label.name == "sel"
                {
                    instances.push(label.parameters.clone());
                }
            });
        }
    }
    assert!(instances.contains(&vec![Sort::new("Int")]));
}

#[test]
fn accepts_value_building_schema_instances_at_k_and_free_sorts() {
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax Foo ::= "g" [symbol(g)]
          syntax {S} S ::= wrap(S) [symbol(wrap)]
          rule wrap(X:K) => X:K
          rule wrap(g) => g
        endmodule
    "#});
    let injected = add_sort_injections_to_definition(&definition).unwrap();
    let mut instances = Vec::new();
    for sentence in &injected.main_module().unwrap().local_sentences {
        if let Sentence::Rule { body, .. } = &**sentence {
            body.visit_preorder(&mut |term| {
                if let Term::Apply { label, .. } = term.unannotated()
                    && label.name == "wrap"
                {
                    instances.push(label.parameters.clone());
                }
            });
        }
    }
    assert_eq!(
        instances,
        vec![vec![Sort::new("K")], vec![Sort::new("Foo")]]
    );
}

injection_snapshot!(
    preserves_semantic_cast_variable_context,
    r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax Exp ::= Int
          syntax Exp ::= Exp "+" Exp [symbol(_+_)]

          rule X:Exp + 0 => X:Exp
        endmodule
    "#
);

injection_snapshot!(
    injects_semantically_cast_tokens_from_their_intrinsic_sort,
    r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]

          rule 1:KItem => 2:KItem
        endmodule
    "#
);

injection_snapshot!(
    handles_parser_generated_outer_casts,
    r#"
        module MAIN
          syntax Id ::= r"[a-z]" [token]
          syntax Exp ::= Id

          rule X:Exp => {X}:>Exp
        endmodule
    "#
);

injection_snapshot!(
    uses_resolved_overloaded_productions,
    r#"
        module MAIN
          syntax A ::= "a" [symbol(a)]
          syntax B ::= "b" [symbol(b)]
          syntax Result ::= "left" A [symbol(pick)]
                          | "right" B [symbol(pick)]
          syntax Value ::= A | B | Result
          syntax Wrapper ::= "wrap" Value [symbol(wrap)]

          rule wrap left a => wrap right b
        endmodule
    "#
);

injection_snapshot!(
    wraps_cell_sorts_with_set_elements,
    r#"
        module MAIN
          syntax Cell ::= "cell" [symbol(cell)]
          syntax Cells [hook(SET.Set)]
          syntax Cells ::= Cell
                         | "CellItem" "(" Cell ")" [symbol(CellItem), hook(SET.element)]
                         | Cells Cells [symbol(_Cells_), hook(SET.concat), comm, idem, element(CellItem), wrapElement(cell)]
          syntax Parent ::= "parent" Cells [symbol(parent)]

          rule parent cell => parent cell
        endmodule
    "#
);

injection_snapshot!(
    wraps_cell_sorts_with_map_keys_and_elements,
    r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax Entry ::= "entry" Int [symbol(entry)]
          syntax Entries [hook(MAP.Map)]
          syntax Entries ::= Entry
                           | "EntryItem" "(" Int "," Entry ")" [symbol(EntryItem), hook(MAP.element)]
                           | Entries Entries [symbol(_Entries_), hook(MAP.concat), comm, element(EntryItem), wrapElement(entry)]
          syntax Parent ::= "parent" Entries [symbol(parent)]

          rule parent entry 1 => parent entry 2
        endmodule
    "#
);

#[test]
fn lifts_nested_rewrites_before_adding_injections() {
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax Exp ::= Int
          syntax Exp ::= "pair" "(" Exp "," Exp ")" [symbol(pair)]
        endmodule
    "#});
    let token = |value: &str| Term::Token {
        token: value.into(),
        sort: Sort::new("Int"),
    };
    let body = Term::apply(
        "pair",
        vec![
            Term::Rewrite {
                left: Box::new(token("1")),
                right: Box::new(token("2")),
            },
            token("3"),
        ],
    );
    let truth = Term::Token {
        token: "true".into(),
        sort: Sort::new("Bool"),
    };
    let sentence = Sentence::Rule {
        body,
        requires: truth.clone(),
        ensures: truth,
        attributes: Attributes::default(),
    };
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let injected = SortInjector::new(&resolved, "MAIN")
        .unwrap()
        .inject_sentence(&sentence)
        .unwrap();
    let Sentence::Rule { body, .. } = injected else {
        unreachable!()
    };
    assert_eq!(
        body.to_string(),
        "pair(inj{Int,Exp}(#token(\"1\",\"Int\")),inj{Int,Exp}(#token(\"3\",\"Int\")))=>pair(inj{Int,Exp}(#token(\"2\",\"Int\")),inj{Int,Exp}(#token(\"3\",\"Int\")))"
    );
}

#[test]
fn definition_sort_injections_carry_generation_receipts() {
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax Exp ::= Int
                       | "pair" "(" Exp "," Exp ")" [symbol(pair)]
          rule pair(1, 3) => pair(2, 3) [label(injected)]
        endmodule
    "#});
    let injected = add_sort_injections_to_definition(&definition).unwrap();
    let receipt = injected
        .main_module()
        .unwrap()
        .local_sentences
        .iter()
        .find_map(|sentence| {
            (sentence.attributes().get_str("label") == Some("injected"))
                .then(|| sentence.attributes().get(ORIGIN_ATTRIBUTE))
                .flatten()
        })
        .expect("the injected rule should carry a receipt");

    assert_eq!(receipt["pass"], GeneratingPass::AddSortInjections.as_str());
}

#[test]
fn kitem_to_k_uses_a_sequence_without_an_injection() {
    let definition = lowered("module MAIN\nendmodule");
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let term = Term::InjectedLabel(Label::new("label"));
    let injected = SortInjector::new(&resolved, "MAIN")
        .unwrap()
        .inject(&term, &Sort::new("K"))
        .unwrap();

    assert!(matches!(
        injected,
        Term::Sequence(ref items)
            if matches!(items.as_slice(), [Term::InjectedLabel(label)] if label.name == "label")
    ));
}

#[test]
fn application_cast_context_does_not_replace_its_production_sort() {
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax KItem ::= "project" [symbol(project)]
          syntax Cell ::= "cell" K [symbol(cell)]
        endmodule
    "#});
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let projected = Term::apply("project", vec![]).with_metadata(TermMetadata {
        sort: Some(Sort::new("K")),
        ..TermMetadata::default()
    });
    let term = Term::apply("cell", vec![projected]);
    let injected = SortInjector::new(&resolved, "MAIN")
        .unwrap()
        .inject_at_top(&term)
        .unwrap();

    let Term::Apply { arguments, .. } = injected.unannotated() else {
        panic!("expected cell application");
    };
    assert!(matches!(
        arguments.as_slice(),
        [Term::Sequence(items)]
            if matches!(items.as_slice(), [item]
                if matches!(item.unannotated(), Term::Apply { label, .. } if label.name == "project"))
    ));
}

#[test]
fn synthetic_unsorted_variables_use_expected_sort_then_k() {
    let definition = lowered("module MAIN\n  syntax Exp\nendmodule");
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let variable = Term::variable("X");

    assert_eq!(injector.term_sort(&variable, None).unwrap(), Sort::new("K"));
    assert_eq!(
        injector
            .term_sort(&variable, Some(&Sort::new("Exp")))
            .unwrap(),
        Sort::new("Exp")
    );
    assert!(matches!(
        &injector.inject(&variable, &Sort::new("Exp")).unwrap(),
        Term::Variable { name, sort: Some(sort) } if name == "X" && *sort == Sort::new("Exp")
    ));
    assert!(matches!(
        &injector.inject_at_top(&variable).unwrap(),
        Term::Variable { name, sort: Some(sort) } if name == "X" && *sort == Sort::new("K")
    ));
}

#[test]
fn synthetic_application_sort_metadata_below_the_natural_sort_is_rejected() {
    let definition = generate_sort_projections(&lowered(indoc! {r#"
        module MAIN
          syntax Int ::= "int" [symbol(int)]
          syntax KItem ::= Int
                         | "item" [symbol(item)]
          syntax Other ::= "other" [symbol(other)]
        endmodule
    "#}))
    .unwrap();
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let metadata = |sort| TermMetadata {
        sort: Some(Sort::new(sort)),
        ..TermMetadata::default()
    };

    let exact = Term::apply("item", vec![]).with_metadata(metadata("KItem"));
    let upcast = Term::apply("int", vec![]).with_metadata(metadata("KItem"));
    let downcast = Term::apply("item", vec![]).with_metadata(metadata("Int"));
    let unrelated = Term::apply("item", vec![]).with_metadata(metadata("Other"));

    let exact = injector.inject_at_top(&exact).unwrap().to_string();
    let upcast = injector
        .inject(&upcast, &Sort::new("KItem"))
        .unwrap()
        .to_string();
    assert_eq!(exact, "item(.KList)");
    assert_eq!(upcast, "inj{Int,KItem}(int(.KList))");
    // A sort below the application's computes nothing that places it there: it is rejected,
    // whether the order declares it below (`Int`) or only the implicit `KItem` subsorts place it
    // there (`Other`).
    for (term, target) in [(downcast, "Int"), (unrelated, "Other")] {
        let error = injector.inject_at_top(&term).unwrap_err();
        assert!(
            matches!(&error, SortInjectionError::CastBelowOperand(mismatch)
                if mismatch.found == Sort::new("KItem") && mismatch.required == Sort::new(target)),
            "{error}"
        );
    }
}

#[test]
fn flattens_nested_sequences_during_final_injection() {
    let definition = lowered("module MAIN\nendmodule");
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let term = Term::Sequence(vec![
        Term::Sequence(vec![Term::InjectedLabel(Label::new("first"))]),
        Term::Variable {
            name: "REST".into(),
            sort: Some(Sort::new("K")),
        },
    ]);
    let injected = SortInjector::new(&resolved, "MAIN")
        .unwrap()
        .inject(&term, &Sort::new("K"))
        .unwrap();

    assert!(matches!(
        injected,
        Term::Sequence(ref items) if items.len() == 2
    ));
}

#[test]
fn definition_injection_uses_the_selected_modules_visible_syntax() {
    let truth = Term::Token {
        token: "true".into(),
        sort: Sort::new("Bool"),
    };
    let definition = Definition {
        main_module: "MAIN".into(),
        modules: vec![
            FlatModule {
                name: "BASE".into(),
                imports: vec![],
                local_sentences: vec![Arc::new(Sentence::Rule {
                    body: Term::Rewrite {
                        left: Box::new(Term::apply("consumerOnly", vec![])),
                        right: Box::new(Term::apply("consumerOnly", vec![])),
                    },
                    requires: truth.clone(),
                    ensures: truth,
                    attributes: Attributes::default(),
                })],
                attributes: Attributes::default(),
            },
            FlatModule {
                name: "MAIN".into(),
                imports: vec![FlatImport {
                    name: "BASE".into(),
                    public: true,
                }],
                local_sentences: vec![Arc::new(Sentence::Production {
                    label: Some(Label::new("consumerOnly")),
                    parameters: vec![],
                    sort: Sort::new("KItem"),
                    items: Vec::<ProductionItem>::new(),
                    attributes: Attributes::default(),
                })],
                attributes: Attributes::default(),
            },
        ],
        attributes: Attributes::default(),
    };

    let injected = add_sort_injections_to_definition(&definition).unwrap();
    let Sentence::Rule { body, .. } = &*injected.modules[0].local_sentences[0] else {
        panic!("expected imported rule");
    };
    assert_eq!(
        body.to_string(),
        "consumerOnly(.KList)=>consumerOnly(.KList)"
    );
}

#[test]
fn definition_injection_ignores_modules_outside_the_main_import_closure() {
    let truth = Term::Token {
        token: "true".into(),
        sort: Sort::new("Bool"),
    };
    let unrelated_module = FlatModule {
        name: "UNRELATED".into(),
        imports: vec![],
        local_sentences: vec![Arc::new(Sentence::Rule {
            body: Term::Rewrite {
                left: Box::new(Term::apply("unrelated", vec![])),
                right: Box::new(Term::apply("unrelated", vec![])),
            },
            requires: truth.clone(),
            ensures: truth,
            attributes: Attributes::default(),
        })],
        attributes: Attributes::default(),
    };
    let definition = Definition {
        main_module: "MAIN".into(),
        modules: vec![
            FlatModule {
                name: "MAIN".into(),
                imports: vec![],
                local_sentences: vec![],
                attributes: Attributes::default(),
            },
            unrelated_module.clone(),
        ],
        attributes: Attributes::default(),
    };

    let injected = add_sort_injections_to_definition(&definition).unwrap();

    assert_eq!(injected.modules[1], unrelated_module);
}

#[test]
fn definition_injection_errors_name_the_source_sentence() {
    let truth = Term::Token {
        token: "true".into(),
        sort: Sort::new("Bool"),
    };
    let mut attributes = Attributes::default();
    attributes.insert(SOURCE_ATTRIBUTE, json!("fixture.k"));
    attributes.insert(LOCATION_ATTRIBUTE, json!([17, 3, 17, 18]));
    let definition = Definition {
        main_module: "MAIN".into(),
        modules: vec![FlatModule {
            name: "MAIN".into(),
            imports: vec![],
            local_sentences: vec![Arc::new(Sentence::Rule {
                body: Term::Rewrite {
                    left: Box::new(Term::apply("missing", vec![])),
                    right: Box::new(Term::apply("missing", vec![])),
                },
                requires: truth.clone(),
                ensures: truth,
                attributes,
            })],
            attributes: Attributes::default(),
        }],
        attributes: Attributes::default(),
    };

    let error = add_sort_injections_to_definition(&definition).unwrap_err();

    assert_eq!(
        error.to_string(),
        "fixture.k:17: cannot find a production for KLabel \"missing\""
    );
}

#[test]
fn definition_injection_errors_name_the_generating_pass() {
    // `Foo < KItem < K` is declared because this lowered definition has no prelude: the
    // rewrite `foo(X:Foo) => .K` needs a least upper bound of Foo and K, so that the only
    // rejection left is the Foo at foo's Int position.
    let before = lowered(indoc! {r#"
        module MAIN
          syntax Foo ::= "foo" "(" Int ")" [symbol(foo)]
          syntax Int ::= r"[0-9]+" [token]
          syntax KItem ::= Foo
          syntax K ::= KItem
        endmodule
    "#});
    let mut after = before.clone();
    let truth = Term::Token {
        token: "true".into(),
        sort: Sort::new("Bool"),
    };
    after
        .modules
        .iter_mut()
        .find(|module| module.name == "MAIN")
        .unwrap()
        .local_sentences
        .push(Arc::new(Sentence::Rule {
            body: Term::Rewrite {
                left: Box::new(Term::apply(
                    "foo",
                    vec![Term::Variable {
                        name: "X".into(),
                        sort: Some(Sort::new("Foo")),
                    }],
                )),
                right: Box::new(Term::Sequence(Vec::new())),
            },
            requires: truth.clone(),
            ensures: truth,
            attributes: Attributes::default(),
        }));
    let generated = k_rust::provenance::record_generated_origins(
        &before,
        after,
        GeneratingPass::GenerateSortPredicateRules,
    );

    let error = add_sort_injections_to_definition(&generated).unwrap_err();

    assert!(matches!(error, SortInjectionError::Sentence { .. }));
    let message = error.to_string();
    assert!(
        message.contains("term X has sort Foo, which is not a subsort of the sort Int"),
        "{message}"
    );
    assert!(
        message.contains("(origin: generate-sort-predicate-rules)"),
        "{message}"
    );
}

// A loaded rule edited in place and relinked, as an embedder that mutates `LoadedDefinition`
// does, and the same edited rule given to `load_structured` in place of its bubble: the compiler
// must reject every term whose sort does not fit its position, whatever path produced it.
mod edited_loaded_rules {
    use k_rust::builtin;
    use k_rust::definition::{AttributeKey, Definition, Sentence};
    use k_rust::kast::{Sort, Term};
    use k_rust::kompile::{
        CompilationBackend, CompileError, CompileOptions, compile_loaded_definition,
    };
    use k_rust::outer::{
        LoadOptions, LoadedDefinition, ResolvedSource, load_for_compilation, load_structured,
    };

    const COUNTER: &str = include_str!("../fixtures/sort-check/counter.k");
    const PRELUDE: &str = include_str!("../fixtures/sort-check/portable-prelude.k");
    const BACKENDS: [CompilationBackend; 2] = [CompilationBackend::Rust, CompilationBackend::Llvm];

    fn options(backend: CompilationBackend) -> LoadOptions {
        LoadOptions {
            implicit_sources: vec![
                builtin::embedded("kast.md").unwrap(),
                ResolvedSource::new("portable-prelude.k", PRELUDE.to_owned()),
            ],
            excluded_module_attributes: vec![backend.excluded_module_attribute().to_owned()],
            ..LoadOptions::default()
        }
    }

    fn load(backend: CompilationBackend) -> LoadedDefinition {
        let mut resolver = |_: &str, required: &str| {
            builtin::embedded(required).ok_or_else(|| required.to_owned())
        };
        load_for_compilation(
            ResolvedSource::new("counter.k", COUNTER.to_owned()),
            "COUNTER",
            None,
            &mut resolver,
            &options(backend),
        )
        .unwrap_or_else(|error| panic!("{error}"))
        .0
    }

    fn labelled<'a>(definition: &'a mut Definition, label: &str) -> &'a mut Sentence {
        let module = definition
            .modules
            .iter_mut()
            .find(|module| module.name == "COUNTER")
            .unwrap();
        let sentence = module
            .local_sentences
            .iter_mut()
            .find(|sentence| sentence.attributes().string(AttributeKey::Label) == Some(label))
            .unwrap();
        k_rust::definition::sentence_mut(sentence)
    }

    /// The subterm at `path`: 0 body, 1 requires; then rewrite sides and application arguments.
    fn at<'a>(sentence: &'a mut Sentence, path: &[usize]) -> &'a mut Term {
        let Sentence::Rule { body, requires, .. } = sentence else {
            panic!("expected a rule")
        };
        let mut term = if path[0] == 0 { body } else { requires };
        for step in &path[1..] {
            while let Term::Annotated { term: inner, .. } = term {
                term = inner;
            }
            term = match term {
                Term::Rewrite { left, right } => {
                    if *step == 0 {
                        left
                    } else {
                        right
                    }
                }
                Term::Apply { arguments, .. } => &mut arguments[*step],
                other => panic!("no child {step} in {other}"),
            };
        }
        term
    }

    fn token(value: &str, sort: &str) -> Term {
        Term::Token {
            token: value.into(),
            sort: Sort::new(sort),
        }
    }

    fn cast(sort: &str, term: Term) -> Term {
        Term::apply(format!("#SemanticCastTo{sort}"), vec![term])
    }

    fn compile(loaded: &LoadedDefinition, backend: CompilationBackend) -> Result<(), CompileError> {
        compile_loaded_definition(
            loaded,
            CompileOptions {
                backend,
                ..CompileOptions::default()
            },
        )
        .map(|_| ())
    }

    fn relinked(base: &LoadedDefinition, definition: Definition) -> LoadedDefinition {
        base.with_definition(definition)
            .expect("edited definition is at the loaded stage")
    }

    /// The edited `increment` rule spliced into the outer-lowered source in place of its bubble.
    fn structured(edited: Sentence, backend: CompilationBackend) -> LoadedDefinition {
        let parsed = k_rust::outer::parse("counter.k", COUNTER).unwrap();
        let mut definition = k_rust::outer::lower(&parsed, "COUNTER").unwrap();
        let module = definition
            .modules
            .iter_mut()
            .find(|module| module.name == "COUNTER")
            .unwrap();
        let bubble = module
            .local_sentences
            .iter_mut()
            .find(|sentence| {
                matches!(&***sentence, Sentence::Bubble { contents, .. }
                    if contents.contains("counter(N, s(L))"))
            })
            .expect("the increment bubble");
        *k_rust::definition::sentence_mut(bubble) = edited;
        load_structured(definition, &options(backend)).unwrap_or_else(|error| panic!("{error}"))
    }

    /// Compile `increment` with `replacement` at `path` through both entry paths and backends.
    fn outcomes(
        path: &[usize],
        replacement: &Term,
    ) -> Vec<(CompilationBackend, &'static str, Result<(), CompileError>)> {
        let mut outcomes = Vec::new();
        for backend in BACKENDS {
            let base = load(backend);
            let mut definition = base.definition().clone();
            let sentence = labelled(&mut definition, "COUNTER.increment");
            *at(sentence, path) = replacement.clone();
            let edited = sentence.clone();
            outcomes.push((
                backend,
                "relinked",
                compile(&relinked(&base, definition), backend),
            ));
            outcomes.push((
                backend,
                "load_structured",
                compile(&structured(edited, backend), backend),
            ));
        }
        outcomes
    }

    fn assert_rejected(path: &[usize], replacement: Term, reason: &str) {
        for (backend, entry, outcome) in outcomes(path, &replacement) {
            let error = outcome.expect_err(&format!(
                "{backend} {entry} compiled the ill-sorted {replacement}"
            ));
            assert_eq!(
                error.stage, "add sort injections",
                "{backend} {entry}: {error}"
            );
            assert!(
                error.message.contains("counter.k:16: ") && error.message.contains(reason),
                "{backend} {entry}: {error}"
            );
        }
    }

    fn assert_compiles(path: &[usize], replacement: Term) {
        for (backend, entry, outcome) in outcomes(path, &replacement) {
            outcome.unwrap_or_else(|error| {
                panic!("{backend} {entry} rejected {replacement}: {error}")
            });
        }
    }

    const NOT_A_SUBSORT: &str = "which is not a subsort of the sort";

    #[test]
    fn a_bool_token_at_a_nat_argument_is_rejected() {
        assert_rejected(
            &[0, 1, 0],
            token("true", "Bool"),
            &format!("has sort Bool, {NOT_A_SUBSORT} Nat"),
        );
    }

    #[test]
    fn a_requires_clause_of_a_user_sort_is_rejected() {
        assert_rejected(
            &[1],
            Term::apply("z", vec![]),
            &format!("has sort Nat, {NOT_A_SUBSORT} Bool"),
        );
    }

    #[test]
    fn an_int_requires_clause_is_rejected() {
        assert_rejected(
            &[1],
            token("1", "Int"),
            &format!("has sort Int, {NOT_A_SUBSORT} Bool"),
        );
    }

    #[test]
    fn an_application_requires_clause_of_another_sort_is_rejected() {
        let counter = Term::apply(
            "counter",
            vec![Term::apply("z", vec![]), Term::apply("z", vec![])],
        );
        assert_rejected(
            &[1],
            counter,
            &format!("has sort Counter, {NOT_A_SUBSORT} Bool"),
        );
    }

    #[test]
    fn a_counter_term_at_a_nat_argument_is_rejected() {
        let base = load(CompilationBackend::Rust);
        let mut definition = base.definition().clone();
        let left = at(labelled(&mut definition, "COUNTER.increment"), &[0, 0]).clone();
        assert_rejected(
            &[0, 1, 0],
            left,
            &format!("has sort Counter, {NOT_A_SUBSORT} Nat"),
        );
    }

    #[test]
    fn a_cast_to_a_sort_incomparable_with_its_operand_is_rejected() {
        assert_rejected(
            &[0, 1, 0],
            cast("Nat", token("true", "Bool")),
            "to sort Nat is not comparable with its sort Bool",
        );
    }

    // The cast alone makes the condition ill-sorted: `Nat` and `Bool` are incomparable, even though
    // the condition position accepts the operand's own sort.
    #[test]
    fn an_incomparable_cast_as_a_requires_clause_is_rejected() {
        assert_rejected(
            &[1],
            cast("Nat", token("true", "Bool")),
            "to sort Nat is not comparable with its sort Bool",
        );
    }

    #[test]
    fn the_unedited_definition_compiles() {
        for backend in BACKENDS {
            compile(&load(backend), backend).unwrap_or_else(|error| panic!("{backend}: {error}"));
        }
    }

    // `Counter` and `Bool` are both below `KItem`, their least upper bound, so the rewrite is well
    // sorted at `KItem`.
    #[test]
    fn a_rewrite_between_sibling_sorts_compiles_at_their_upper_bound() {
        assert_compiles(&[0, 1], token("true", "Bool"));
    }

    #[test]
    fn an_upcast_and_an_exact_cast_compile() {
        assert_compiles(&[0, 1, 0], cast("Nat", Term::apply("z", vec![])));
        assert_compiles(&[1], cast("KItem", token("true", "Bool")));
    }
}

/// The instance a cast on a parametric application selects, through the public compilation and
/// typing paths. The cast target is the position the solver sees for its operand.
mod cast_instances {
    use k_rust::builtin;
    use k_rust::definition::{AttributeKey, Sentence};
    use k_rust::kast::{Sort, Term};
    use k_rust::kompile::{
        CompilationBackend, CompileError, CompileOptions, SentenceTyping, SentenceTypingError,
        SortInjectionError, compile_loaded_definition, sentence_typing,
    };
    use k_rust::outer::{
        LoadError, LoadOptions, LoadedDefinition, ResolvedSource, load_for_compilation,
    };

    const PRELUDE: &str = include_str!("../fixtures/sort-check/portable-prelude.k");

    /// A fixture whose main module has a rule labelled `holder` with a rewrite body.
    struct Fixture {
        file: &'static str,
        source: &'static str,
        module: &'static str,
    }

    const CAST: Fixture = Fixture {
        file: "cast-instance.k",
        source: include_str!("../fixtures/sort-check/cast-instance.k"),
        module: "CAST-INSTANCE",
    };

    const NESTED_RESULT: Fixture = Fixture {
        file: "nested-result-instance.k",
        source: include_str!("../fixtures/sort-check/nested-result-instance.k"),
        module: "NESTED-RESULT-INSTANCE",
    };

    const RESULT: Fixture = Fixture {
        file: "result-instance.k",
        source: include_str!("../fixtures/sort-check/result-instance.k"),
        module: "RESULT-INSTANCE",
    };

    fn load(fixture: &Fixture) -> LoadedDefinition {
        try_load(fixture).unwrap_or_else(|error| panic!("{error}"))
    }

    /// [`load`], keeping the load error.
    fn try_load(fixture: &Fixture) -> Result<LoadedDefinition, LoadError> {
        let mut resolver = |_: &str, required: &str| {
            builtin::embedded(required).ok_or_else(|| required.to_owned())
        };
        load_for_compilation(
            ResolvedSource::new(fixture.file, fixture.source.to_owned()),
            fixture.module,
            None,
            &mut resolver,
            &LoadOptions {
                implicit_sources: vec![
                    builtin::embedded("kast.md").unwrap(),
                    ResolvedSource::new("portable-prelude.k", PRELUDE.to_owned()),
                ],
                excluded_module_attributes: vec![
                    CompilationBackend::Rust
                        .excluded_module_attribute()
                        .to_owned(),
                ],
                ..LoadOptions::default()
            },
        )
        .map(|(loaded, _)| loaded)
    }

    /// The `holder` rule with `right` as its right side, relinked into the loaded definition, with
    /// the edited sentence.
    fn with_right_side(fixture: &Fixture, right: Term) -> (LoadedDefinition, Sentence) {
        let base = load(fixture);
        let mut definition = base.definition().clone();
        let module = definition
            .modules
            .iter_mut()
            .find(|module| module.name == fixture.module)
            .unwrap();
        let holder = format!("{}.holder", fixture.module);
        let slot = module
            .local_sentences
            .iter_mut()
            .find(|sentence| {
                sentence.attributes().string(AttributeKey::Label) == Some(holder.as_str())
            })
            .unwrap();
        let sentence = k_rust::definition::sentence_mut(slot);
        let Sentence::Rule { body, .. } = sentence else {
            panic!("expected a rule")
        };
        let mut term: &mut Term = body;
        while let Term::Annotated { term: inner, .. } = term {
            term = inner;
        }
        let Term::Rewrite { right: slot, .. } = term else {
            panic!("expected a rewrite, found {term}")
        };
        **slot = right;
        let edited = sentence.clone();
        let loaded = base
            .with_definition(definition)
            .expect("edited definition is at the loaded stage");
        (loaded, edited)
    }

    fn cast(sort: &str, term: Term) -> Term {
        Term::apply(format!("#SemanticCastTo{sort}"), vec![term])
    }

    fn applied(label: &str) -> Term {
        Term::apply(
            label,
            vec![Term::Variable {
                name: "Z".into(),
                sort: Some(Sort::new("A")),
            }],
        )
    }

    type Outcome = (
        Result<String, CompileError>,
        Result<SentenceTyping, SentenceTypingError>,
    );

    fn compiled_in(fixture: &Fixture, right: Term) -> Outcome {
        let (loaded, edited) = with_right_side(fixture, right);
        // Without layout whitespace, so a pattern the printer breaks across lines is one string.
        let kore = compile_loaded_definition(&loaded, CompileOptions::default())
            .map(|artifacts| artifacts.definition_kore.split_whitespace().collect());
        let typing = sentence_typing(loaded.resolved(), fixture.module, &edited);
        (kore, typing)
    }

    fn compiled(right: Term) -> Outcome {
        compiled_in(&CAST, right)
    }

    /// The sort the typing view requires of `Z`, the argument of the cast application.
    fn argument_requirement(typing: &SentenceTyping) -> Option<Sort> {
        typing
            .positions
            .get(&[0, 1, 0, 0])
            .unwrap_or_else(|| panic!("no argument position in {:#?}", typing.positions))
            .required
            .clone()
    }

    // `wrap(Z:A)` has the least instance `MInt{A}`, which is not below `Wide`; the larger instance
    // `MInt{B}` is. The cast places the application at `Wide`, so the solver takes the least
    // instance that fits both the argument and that position, and `Z` is injected into `B`.
    #[test]
    fn a_cast_selects_a_larger_instance_when_only_it_fits() {
        let (kore, typing) = compiled(cast("Wide", applied("wrap")));
        let kore = kore.unwrap_or_else(|error| panic!("{error}"));
        assert!(
            kore.contains("Lblwrap{SortB{}}(inj{SortA{},SortB{}}(VarZ:SortA{}))"),
            "{kore}"
        );
        let typing = typing.unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(argument_requirement(&typing), Some(Sort::new("B")));
    }

    // Every instance is below `KItem`, so the least one, `MInt{A}`, is chosen and `Z` needs no
    // injection.
    #[test]
    fn a_cast_the_least_instance_fits_keeps_it() {
        let (kore, typing) = compiled(cast("KItem", applied("wrap")));
        let kore = kore.unwrap_or_else(|error| panic!("{error}"));
        assert!(kore.contains("Lblwrap{SortA{}}(VarZ:SortA{})"), "{kore}");
        let typing = typing.unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(argument_requirement(&typing), Some(Sort::new("A")));
    }

    // Both `MInt{B}` and `MInt{C}` fit the argument and `Both`, and neither is below the other.
    #[test]
    fn a_cast_two_incomparable_instances_fit_is_ambiguous() {
        let (kore, typing) = compiled(cast("Both", applied("wrap")));
        let error = kore.expect_err("the instance is ambiguous");
        assert_eq!(error.stage, "add sort injections", "{error}");
        assert!(
            error.message.contains("cast-instance.k:28: ")
                && error
                    .message
                    .contains("several incomparable least instantiations"),
            "{error}"
        );
        let error = typing.expect_err("the instance is ambiguous");
        assert!(
            matches!(
                &error,
                SentenceTypingError::Sort {
                    error: SortInjectionError::AmbiguousInstance(ambiguity),
                    ..
                } if ambiguity.candidates.len() == 2
            ),
            "{error}"
        );
    }

    // No instance of `id(Z:A)` has a result at or below `T` or `Low`, so the least instance that
    // fits the argument, `id{A}`, is kept and the cast decides: `T` is incomparable with `A`,
    // and `Low` is strictly below `A`, so `id{A}(Z)` may be no `Low`; both are rejected.
    #[test]
    fn a_cast_no_instance_fits_is_decided_on_the_least_argument_instance() {
        let (kore, typing) = compiled(cast("T", applied("id")));
        let error = kore.expect_err("T is incomparable with A");
        assert_eq!(error.stage, "add sort injections", "{error}");
        assert!(
            error.message.contains("cast-instance.k:28: ")
                && error
                    .message
                    .contains("to sort T is not comparable with its sort A"),
            "{error}"
        );
        let error = typing.expect_err("T is incomparable with A");
        assert!(
            matches!(
                &error,
                SentenceTypingError::Sort {
                    error: SortInjectionError::IncomparableCast(mismatch),
                    ..
                } if mismatch.found == Sort::new("A") && mismatch.required == Sort::new("T")
            ),
            "{error}"
        );

        let (kore, typing) = compiled(cast("Low", applied("id")));
        let error = kore.expect_err("Low is below A");
        assert_eq!(error.stage, "add sort injections", "{error}");
        assert!(
            error.message.contains("cast-instance.k:28: ")
                && error
                    .message
                    .contains("to sort Low lies strictly below its sort A"),
            "{error}"
        );
        let error = typing.expect_err("Low is below A");
        assert!(
            matches!(
                &error,
                SentenceTypingError::Sort {
                    error: SortInjectionError::CastBelowOperand(mismatch),
                    ..
                } if mismatch.found == Sort::new("A") && mismatch.required == Sort::new("Low")
            ),
            "{error}"
        );
    }

    // `mk`'s parameter occurs only in its result, so the instances whose result fits the position
    // are its candidates and the least by result is chosen: `MInt{A}` and `MInt{B}` both fit
    // `Wide`, and `MInt{A} < MInt{B}` although the values `A` and `B` are unrelated.
    #[test]
    fn a_result_only_parameter_takes_the_least_instance_that_fits() {
        let (kore, typing) = compiled_in(&RESULT, cast("Wide", Term::apply("mk", vec![])));
        let kore = kore.unwrap_or_else(|error| panic!("{error}"));
        assert!(
            kore.contains("kseq{}(inj{SortMInt{SortA{}},SortKItem{}}(Lblmk{SortA{}}())"),
            "{kore}"
        );
        typing.unwrap_or_else(|error| panic!("{error}"));

        // Only `MInt{A}` fits `Narrow`: the single candidate completes the assignment directly.
        let (kore, typing) = compiled_in(&RESULT, cast("Narrow", Term::apply("mk", vec![])));
        let kore = kore.unwrap_or_else(|error| panic!("{error}"));
        assert!(
            kore.contains("kseq{}(inj{SortMInt{SortA{}},SortKItem{}}(Lblmk{SortA{}}())"),
            "{kore}"
        );
        typing.unwrap_or_else(|error| panic!("{error}"));
    }

    // `mk2`'s `W` is fixed by its argument and its `V` occurs only in the result; they are solved
    // as independent groups, and `V` is the least instance whose result fits `Wide`.
    #[test]
    fn a_result_only_parameter_is_solved_beside_an_argument_parameter() {
        let (kore, typing) = compiled_in(
            &RESULT,
            cast("Wide", Term::apply("mk2", vec![Term::apply("kb", vec![])])),
        );
        let kore = kore.unwrap_or_else(|error| panic!("{error}"));
        assert!(
            kore.contains(
                "kseq{}(inj{SortMInt{SortA{}},SortKItem{}}(Lblmk2{SortB{},SortA{}}(Lblkb{}()))"
            ),
            "{kore}"
        );
        typing.unwrap_or_else(|error| panic!("{error}"));
    }

    // `MInt{C}` and `MInt{D}` both fit `Pair` and neither is below the other.
    #[test]
    fn a_result_only_parameter_with_incomparable_fitting_instances_is_ambiguous() {
        let (kore, typing) = compiled_in(&RESULT, cast("Pair", Term::apply("mk", vec![])));
        let error = kore.expect_err("the instance is ambiguous");
        assert_eq!(error.stage, "add sort injections", "{error}");
        assert!(
            error
                .message
                .contains("the position Pair fits the result MInt{W}"),
            "{error}"
        );
        let error = typing.expect_err("the instance is ambiguous");
        let SentenceTypingError::Sort {
            error: SortInjectionError::AmbiguousInstance(ambiguity),
            ..
        } = &error
        else {
            panic!("{error}")
        };
        let mint = |width: &str| Sort::with_parameters("MInt", vec![Sort::new(width)]);
        assert_eq!(
            ambiguity.candidates,
            vec![vec![mint("C")], vec![mint("D")]],
            "{error}"
        );
    }

    // `wrap`'s parameter is its result and its argument sort, so its argument is placed at the
    // cast `B`; `inner`'s parameter is its result too, so `B` constrains it in turn and selects
    // `inner{B}` over the least argument instance `inner{A}`.
    #[test]
    fn an_enclosing_result_parameter_places_its_argument_at_the_position() {
        let inner = Term::apply("inner", vec![Term::apply("ka", vec![])]);
        let (kore, typing) =
            compiled_in(&RESULT, cast("B", Term::apply("wrap", vec![inner.clone()])));
        let kore = kore.unwrap_or_else(|error| panic!("{error}"));
        assert!(
            kore.contains(
                "Lblwrap{SortB{}}(Lblinner{SortB{}}(inj{SortMInt{SortA{}},SortMInt{SortB{}}}(Lblka{}())))"
            ),
            "{kore}"
        );
        typing.unwrap_or_else(|error| panic!("{error}"));

        let (kore, _) = compiled_in(&RESULT, Term::apply("wrap", vec![inner]));
        let kore = kore.unwrap_or_else(|error| panic!("{error}"));
        assert!(
            kore.contains("Lblwrap{SortA{}}(Lblinner{SortA{}}(Lblka{}()))"),
            "{kore}"
        );
    }

    // A nested parametric sort names no instance of the one parametric sort a definition may
    // use, whose instances are read at depth one, so the fixture's `MInt{MInt{B}}` declaration and
    // `{W} MInt{MInt{W}}` result are rejected where the definition is loaded.
    #[test]
    fn a_nested_parametric_result_is_rejected_at_load() {
        let Err(LoadError::SourceDiagnostics(diagnostics)) = try_load(&NESTED_RESULT) else {
            panic!("the nested parametric sorts of the fixture must be rejected at load");
        };
        let messages = diagnostics
            .iter()
            .map(|diagnostic| diagnostic.message.as_str())
            .collect::<Vec<_>>();
        for expected in [
            "Nested parametric sorts are currently unsupported: MInt{MInt{W}}",
            "Nested parametric sorts are currently unsupported: MInt{MInt{B}}",
        ] {
            assert!(messages.contains(&expected), "{expected}: {messages:#?}");
        }
    }

    // While `outer` is solved, its argument `inner2` sits at `MInt{S}` with `S` unsolved, so
    // `inner2`'s instance is left open. `outer` takes the least instance whose result fits the
    // cast, `MInt{A} < MInt{B}`, and `inner2` is then placed at the instantiated argument sort
    // `MInt{A}` and takes `A` from it, although `outer`'s result is not a bare parameter.
    #[test]
    fn an_unconstrained_inner_instance_is_fixed_through_the_outer_instance() {
        let (kore, typing) = compiled_in(
            &RESULT,
            cast(
                "MInt{B}",
                Term::apply("outer", vec![Term::apply("inner2", vec![])]),
            ),
        );
        let kore = kore.unwrap_or_else(|error| panic!("{error}"));
        assert!(
            kore.contains("Lblouter{SortA{}}(Lblinner2{SortA{}}())"),
            "{kore}"
        );
        typing.unwrap_or_else(|error| panic!("{error}"));
    }
}

/// External KAST may contain inj syntax, but every retained pair and its operand must be licensed.
#[test]
fn retained_injections_require_licensed_pairs_and_exact_operands() {
    let definition = lowered(
        r#"module MAIN
      syntax A ::= "a" [symbol(a)]
      syntax B ::= "b" [symbol(b)]
      syntax KList ::= K
    endmodule"#,
    );
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let converter = k_rust::kompile::TermConverter::new(&resolved, "MAIN").unwrap();
    let inj = |source: Sort, target: Sort, operand: Term| Term::Apply {
        label: Label::with_parameters("inj", vec![source, target]),
        arguments: vec![operand],
    };
    let variable = |sort: Sort| Term::Variable {
        name: "X".into(),
        sort: Some(sort),
    };
    let a = Sort::new("A");
    let item = Sort::new("KItem");
    let k = Sort::new("K");
    for term in [
        inj(k.clone(), item.clone(), Term::Sequence(vec![])),
        inj(item.clone(), k.clone(), variable(item.clone())),
        inj(a.clone(), a.clone(), Term::apply("a", vec![])),
        inj(a.clone(), item.clone(), Term::apply("b", vec![])),
        inj(a.clone(), Sort::new("B"), Term::apply("a", vec![])),
        inj(
            Sort::with_parameters("MInt", vec![a.clone()]),
            Sort::with_parameters("MInt", vec![Sort::new("B")]),
            variable(Sort::with_parameters("MInt", vec![a.clone()])),
        ),
    ] {
        assert!(injector.term_sort(&term, None).is_err(), "{term}");
        assert!(injector.inject_at_top(&term).is_err(), "{term}");
        assert!(converter.convert(&term).is_err(), "{term}");
    }
    for term in [
        inj(a.clone(), item.clone(), Term::apply("a", vec![])),
        inj(k.clone(), Sort::new("KList"), Term::Sequence(vec![])),
        inj(
            Sort::with_parameters("MInt", vec![a.clone()]),
            item.clone(),
            variable(Sort::with_parameters("MInt", vec![a])),
        ),
    ] {
        let injected = injector.inject_at_top(&term).unwrap();
        assert_eq!(injected, term);
        converter.convert(&injected).unwrap();
    }
    for label in [
        Label::with_parameters("inj", vec![k, item]),
        Label::with_parameters("inj", vec![Sort::new("A"), Sort::new("A")]),
        Label::with_parameters(
            "inj",
            vec![Sort::new("A"), Sort::new("KItem"), Sort::new("B")],
        ),
    ] {
        assert!(converter.convert_label(&label).is_err(), "{label}");
    }
}

#[test]
fn retained_injections_require_exact_builtin_arity() {
    let definition = lowered("module MAIN\nendmodule");
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let injector = SortInjector::new(&resolved, "MAIN").unwrap();
    let converter = k_rust::kompile::TermConverter::new(&resolved, "MAIN").unwrap();
    for (parameters, arguments) in [
        (vec![Sort::new("Int"), Sort::new("KItem")], vec![]),
        (
            vec![Sort::new("Int"), Sort::new("KItem")],
            vec![Term::Sequence(vec![]), Term::Sequence(vec![])],
        ),
        (
            vec![Sort::new("Int"), Sort::new("KItem"), Sort::new("K")],
            vec![Term::Variable {
                name: "X".into(),
                sort: Some(Sort::new("Int")),
            }],
        ),
    ] {
        let term = Term::Apply {
            label: Label::with_parameters("inj", parameters),
            arguments,
        };
        assert!(injector.inject_at_top(&term).is_err(), "{term}");
        assert!(converter.convert(&term).is_err(), "{term}");
    }
}

/// Conversion must check the operand that it emits, rather than treating a cast annotation
/// as evidence that an unchanged variable or K sequence already has the cast sort.
#[test]
fn retained_injection_operand_validation_ignores_unmaterialized_casts() {
    let definition = lowered(
        "module MAIN\n syntax A ::= \"a\" [symbol(a)]\n syntax B ::= \"b\" [symbol(b)]\nendmodule",
    );
    let resolved = ResolvedDefinition::resolve(&definition).unwrap();
    let converter = k_rust::kompile::TermConverter::new(&resolved, "MAIN").unwrap();
    for operand in [
        Term::Variable {
            name: "X".into(),
            sort: Some(Sort::new("B")),
        },
        Term::Sequence(vec![]),
    ] {
        let operand = operand.with_metadata(TermMetadata {
            sort: Some(Sort::new("A")),
            ..TermMetadata::default()
        });
        let term = Term::Apply {
            label: Label::with_parameters("inj", vec![Sort::new("A"), Sort::new("KItem")]),
            arguments: vec![operand],
        };
        assert!(converter.convert(&term).is_err(), "{term}");
    }
}

/// The number of applications on the path from `term` through first arguments, counted
/// without recursion.
fn first_argument_depth(term: &Term) -> usize {
    let mut depth = 0;
    let mut term = term;
    while let Term::Apply { arguments, .. } = term.unannotated() {
        depth += 1;
        let Some(first) = arguments.first() else {
            break;
        };
        term = first;
    }
    depth
}

/// Sort injection, the sort inference it makes, the check of a sentence's sort variables and the
/// conversion of an injected term to KORE each descend once per level of the term, and nothing
/// bounds that depth; a term of any depth is processed on a small stack. A chain of 100,000
/// applications of a constructor is injected and converted as a standalone term, and injected as
/// the right-hand side of a rule, on a thread of 1 MiB; a chain of 100,000 applications of a
/// parametric production, whose sort is inferred from its argument's at every level, on a
/// thread of 64 KiB.
#[test]
fn terms_of_any_depth_are_injected_and_converted_on_a_small_stack() {
    const DEPTH: usize = 100_000;
    let chain = |label: &str, depth: usize| {
        (0..depth).fold(Term::apply("z", Vec::new()), |term, _| {
            Term::apply(label, vec![term])
        })
    };
    let definition = lowered(indoc! {r#"
        module MAIN
          syntax Bool ::= "true" [token]
          syntax Nat ::= "z" [symbol(z)] | s(Nat) [symbol(s)]
          syntax {S} S ::= wrap(S) [symbol(wrap)]
          syntax KItem ::= "go" [symbol(go)] | done(Nat) [symbol(done)]
        endmodule
    "#});
    let truth = || Term::Token {
        token: "true".into(),
        sort: Sort::new("Bool"),
    };
    let deep_rule = Sentence::Rule {
        body: Term::Rewrite {
            left: Box::new(Term::apply("go", Vec::new())),
            right: Box::new(Term::apply("done", vec![chain("s", DEPTH)])),
        },
        requires: truth(),
        ensures: truth(),
        attributes: Attributes::default(),
    };
    let (constructors, parametric) = (chain("s", DEPTH), chain("wrap", DEPTH));
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            let resolved = ResolvedDefinition::resolve(&definition).unwrap();
            let injector = SortInjector::new(&resolved, "MAIN").unwrap();
            let injected = injector.inject_at_top(&constructors).unwrap();
            assert_eq!(first_argument_depth(&injected), DEPTH + 1);
            term_to_kore_from_resolved(&resolved, "MAIN", &injected).unwrap();
            let Sentence::Rule { body, .. } = injector.inject_sentence(&deep_rule).unwrap() else {
                unreachable!("injection keeps the sentence kind")
            };
            let Term::Rewrite { right, .. } = body.unannotated() else {
                panic!("the rule body stays a rewrite")
            };
            assert!(first_argument_depth(right) > DEPTH);
            std::thread::scope(|scope| {
                std::thread::Builder::new()
                    .stack_size(64 << 10)
                    .spawn_scoped(scope, || {
                        let injector = SortInjector::new(&resolved, "MAIN").unwrap();
                        let injected = injector.inject_at_top(&parametric).unwrap();
                        assert!(first_argument_depth(&injected) > DEPTH);
                        term_to_kore_from_resolved(&resolved, "MAIN", &injected).unwrap();
                    })
                    .expect("the worker should spawn")
                    .join()
                    .expect("the parametric chain should be injected");
            });
        })
        .expect("the worker should spawn")
        .join()
        .expect("the worker should finish");
}

/// An `anywhere` rule and a rule whose top rewrite's left side is a function application state
/// that the left side equals the right side at the left side's sort, so the right side must lie at
/// or below it. Source text with another right side is refused by the parser; a structured edit
/// (`LoadedDefinition::with_definition`) is refused by injection with the same requirement.
mod equation_right_sides {
    use k_rust::builtin;
    use k_rust::definition::{AttributeKey, Sentence};
    use k_rust::kast::Term;
    use k_rust::kompile::{
        CompilationBackend, CompileError, CompileOptions, SentenceTyper, SentenceTypingError,
        compile_loaded_definition,
    };
    use k_rust::outer::{LoadOptions, LoadedDefinition, ResolvedSource, load_for_compilation};

    /// Module EQ with `head` (the declarations of `A`'s production), `B ::= b(Int)`, `A2 ::=
    /// a2(Int)` below `A`, `lattice`, and the rules `edited` (labelled `e`), `bb: b(X) => b(X)`
    /// and `aa2: a2(X) => a2(X)`, whose right sides an edit splices into `e`.
    fn source(head: &str, lattice: &str, edited: &str) -> String {
        format!(
            "module EQ-SYNTAX
  imports INT-SYNTAX
  syntax Pgm ::= go(Int) [symbol(go)]
endmodule

module EQ
  imports EQ-SYNTAX
  imports INT
  {head}
  syntax A2 ::= a2(Int) [symbol(a2)]
  syntax A ::= A2
  syntax B ::= b(Int) [symbol(b)]
  {lattice}
  configuration <k> $PGM:Pgm </k>
  rule [go]: go(X) => a2(X)
  rule [e]: {edited}
  rule [bb]: b(X) => b(X)
  rule [aa2]: a2(X) => a2(X)
endmodule
"
        )
    }

    fn load(name: &str, text: &str) -> LoadedDefinition {
        let mut resolver = |_: &str, required: &str| {
            builtin::embedded(required).ok_or_else(|| required.to_owned())
        };
        load_for_compilation(
            ResolvedSource::new(name, text.to_owned()),
            "EQ",
            None,
            &mut resolver,
            &LoadOptions {
                implicit_sources: vec![builtin::embedded("prelude.md").unwrap()],
                excluded_module_attributes: vec![
                    CompilationBackend::Rust
                        .excluded_module_attribute()
                        .to_owned(),
                ],
                ..LoadOptions::default()
            },
        )
        .unwrap_or_else(|error| panic!("{name}: {error}"))
        .0
    }

    fn labelled<'a>(loaded: &'a LoadedDefinition, label: &str) -> &'a Sentence {
        loaded
            .definition()
            .modules
            .iter()
            .flat_map(|module| module.local_sentences.iter())
            .map(|sentence| &**sentence)
            .find(|sentence| sentence.attributes().string(AttributeKey::Label) == Some(label))
            .unwrap_or_else(|| panic!("no sentence {label}"))
    }

    fn right_side(sentence: &Sentence) -> Term {
        let Sentence::Rule { body, .. } = sentence else {
            panic!("a rule")
        };
        let Term::Rewrite { right, .. } = body.unannotated() else {
            panic!("a top rewrite: {body}")
        };
        right.as_ref().clone()
    }

    /// `loaded` with the right side of rule `e` replaced by the right side of rule `from`.
    fn spliced(loaded: &LoadedDefinition, from: &str) -> LoadedDefinition {
        fn set_right(term: &mut Term, right: Term) {
            match term {
                Term::Annotated { term, .. } => set_right(term, right),
                Term::Rewrite { right: slot, .. } => **slot = right,
                other => panic!("not a rewrite: {other}"),
            }
        }
        let right = right_side(labelled(loaded, from));
        let mut definition = loaded.definition().clone();
        let slot = definition
            .modules
            .iter_mut()
            .flat_map(|module| module.local_sentences.iter_mut())
            .find(|sentence| sentence.attributes().string(AttributeKey::Label) == Some("EQ.e"))
            .unwrap();
        let Sentence::Rule { body, .. } = k_rust::definition::sentence_mut(slot) else {
            panic!("a rule")
        };
        set_right(body, right);
        loaded
            .with_definition(definition)
            .expect("the edit stays at the loaded stage")
    }

    fn compiled(loaded: &LoadedDefinition) -> Result<String, CompileError> {
        compile_loaded_definition(loaded, CompileOptions::default())
            .map(|artifacts| artifacts.definition_kore)
    }

    /// The axiom labelled `EQ.e`, without its attributes (they hold the edited rule's original
    /// source location).
    fn equation(kore: &str) -> &str {
        let at = kore.find("label{}(\"EQ.e\")").expect("the axiom of e");
        let start = kore[..at].rfind("axiom{").expect("an axiom");
        let end = start + kore[start..].find("\n    [").expect("its attributes");
        &kore[start..end]
    }

    const CONSTRUCTOR: &str = "syntax A ::= a(Int) [symbol(a)]";
    const FUNCTION: &str = "syntax A ::= a(Int) [symbol(a), function]";
    const SUPERSORT: &str = "syntax C ::= A | B";

    /// The edits whose right side `b(X)` is of `B`, not at or below the left side's `A`: an
    /// `anywhere` rule over a constructor or a function, under a common supersort `C` or none,
    /// and a function rule. Each is refused at injection, at the rule's location.
    #[test]
    fn an_equation_whose_right_side_is_not_below_its_left_side_is_refused() {
        for (name, head, lattice, rule) in [
            (
                "anywhere constructor",
                CONSTRUCTOR,
                SUPERSORT,
                "a(X) => a2(X) [anywhere]",
            ),
            (
                "anywhere function",
                FUNCTION,
                SUPERSORT,
                "a(X) => a2(X) [anywhere]",
            ),
            (
                "anywhere without a common supersort",
                CONSTRUCTOR,
                "",
                "a(X) => a2(X) [anywhere]",
            ),
            ("function rule", FUNCTION, SUPERSORT, "a(X) => a2(X)"),
        ] {
            let loaded = load("eq.k", &source(head, lattice, rule));
            assert!(compiled(&loaded).is_ok(), "{name}: the text compiles");
            let edited = spliced(&loaded, "EQ.bb");
            let error = compiled(&edited).expect_err(name);
            assert_eq!(error.stage, "add sort injections", "{name}: {error}");
            assert!(
                error.message.contains("eq.k:16:")
                    && error.message.contains(
                        "has sort B, which is not a subsort of the sort A its position requires"
                    ),
                "{name}: {error}"
            );
            // Compilation's view returns the same error.
            let typer = SentenceTyper::for_compilation(edited.resolved()).unwrap();
            let Err(SentenceTypingError::Sort { error: typed, .. }) =
                typer.typing_in(labelled(&edited, "EQ.e"), "EQ")
            else {
                panic!("{name}: the view types the edit")
            };
            assert!(
                error.message.contains(&typed.to_string()),
                "{name}: {error}\n{typed}"
            );
        }
    }

    /// The same edits with a right side below the left side's sort (`a2(X)` of `A2`, below `A`)
    /// compile to the equation the text compiles to, and their view types.
    #[test]
    fn an_equation_whose_right_side_is_below_its_left_side_compiles_as_its_text() {
        for (name, head, rule) in [
            (
                "anywhere constructor",
                CONSTRUCTOR,
                "a(X) => RIGHT [anywhere]",
            ),
            ("anywhere function", FUNCTION, "a(X) => RIGHT [anywhere]"),
            ("function rule", FUNCTION, "a(X) => RIGHT"),
        ] {
            let text = |right: &str| source(head, SUPERSORT, &rule.replace("RIGHT", right));
            // The edit splices `aa2`'s right side `a2(X)` into the rule written `a(X) => a(X)`.
            let edited = spliced(&load("eq.k", &text("a(X)")), "EQ.aa2");
            let kore = compiled(&edited).unwrap_or_else(|error| panic!("{name}: {error}"));
            let written = compiled(&load("eq.k", &text("a2(X)")))
                .unwrap_or_else(|error| panic!("{name}: {error}"));
            assert_eq!(equation(&kore), equation(&written), "{name}");
            let typer = SentenceTyper::for_compilation(edited.resolved()).unwrap();
            typer
                .typing_in(labelled(&edited, "EQ.e"), "EQ")
                .unwrap_or_else(|error| panic!("{name}: {error}"));
        }
    }

    /// Macro and simplification sentences are not checked: a macro's right side is checked by
    /// injection where it is expanded, and a structured simplification compiles as written. A
    /// rule headed by a macro-like production is a macro rule, `anywhere` or not, and the view
    /// decides on its propagated macro attribute, as compilation does. Each edit splices `b(X)`
    /// into a rule that would otherwise state an equation at `A`.
    #[test]
    fn macro_and_simplification_right_sides_are_compiled_as_before() {
        for (name, head, rule) in [
            ("simplification", FUNCTION, "a(X) => a2(X) [simplification]"),
            (
                "anywhere macro",
                "syntax A ::= a(Int) [symbol(a), macro]",
                "a(X) => a2(X) [anywhere]",
            ),
            (
                "anywhere alias",
                "syntax A ::= a(Int) [symbol(a), alias]",
                "a(X) => a2(X) [anywhere]",
            ),
        ] {
            let loaded = load("eq.k", &source(head, SUPERSORT, rule));
            let edited = spliced(&loaded, "EQ.bb");
            compiled(&edited).unwrap_or_else(|error| panic!("{name}: {error}"));
            let typer = SentenceTyper::for_compilation(edited.resolved()).unwrap();
            typer
                .typing_in(labelled(&edited, "EQ.e"), "EQ")
                .unwrap_or_else(|error| panic!("{name}: the view types the edit: {error}"));
        }
    }

    /// Injection checks an equation after macro expansion: a right side `mac(X)` whose macro is
    /// declared at `C` but expands to `a2(X)`, below `A`, compiles to a well-sorted equation, and
    /// the view, which does not expand macros, does not refuse it.
    #[test]
    fn an_equation_whose_right_side_is_a_macro_is_checked_after_expansion() {
        let macro_declarations = "syntax C ::= mac(Int) [symbol(mac), macro]
  rule mac(X) => a2(X)
  syntax C ::= fc(Int) [symbol(fc), function]
  rule [fcr]: fc(X) => mac(X)";
        for (name, head, rule) in [
            ("function rule", FUNCTION, "a(X) => a2(X)"),
            (
                "anywhere constructor",
                CONSTRUCTOR,
                "a(X) => a2(X) [anywhere]",
            ),
        ] {
            let head = format!("{head}\n  {macro_declarations}");
            let loaded = load("eq.k", &source(&head, SUPERSORT, rule));
            let edited = spliced(&loaded, "EQ.fcr");
            compiled(&edited).unwrap_or_else(|error| panic!("{name}: {error}"));
            let typer = SentenceTyper::for_compilation(edited.resolved()).unwrap();
            typer
                .typing_in(labelled(&edited, "EQ.e"), "EQ")
                .unwrap_or_else(|error| panic!("{name}: the view types the edit: {error}"));
        }
    }
}
